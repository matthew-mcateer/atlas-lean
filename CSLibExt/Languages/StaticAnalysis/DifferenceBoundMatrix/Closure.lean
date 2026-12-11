/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.ShortestPath.FloydWarshall
public import CSLibExt.Languages.StaticAnalysis.DifferenceBoundMatrix
import Cslib.Foundations.Data.List.IsChainFromTo
import Mathlib.Data.Set.Basic

/-!
# Semantic closure of integer difference-bound matrices

The Floyd–Warshall return matrix over `WithTop Int` is a semantic closure operator for
integer difference-bound matrices: closing a matrix preserves its domain, the set of
valuations satisfying all difference bounds. Preservation holds for every matrix, including
inconsistent ones whose domain is empty. A negative diagonal entry in the closure certifies
that the domain is empty.

Background, not stated by the declarations here: Floyd–Warshall normalizes each diagonal
entry to `min (m i i) 0`, which preserves the domain since `s i - s i = 0`, and negative
diagonals are never reset to zero before the emptiness check. Completeness (every negative
cycle yields a negative diagonal), potential construction from a clean diagonal, and the
resulting emptiness equivalence are follow-up work, not proved here.

## References

- Antoine Miné, *The Octagon Abstract Domain*, Proceedings of the Eighth Working Conference
  on Reverse Engineering (WCRE 2001), IEEE, 2001, pp. 310–319, doi:10.1109/WCRE.2001.957836,
  Sections III.A–D and V.B (including Theorem 3).
- Thomas H. Cormen, Charles E. Leiserson, Ronald L. Rivest, and Clifford Stein,
  *Introduction to Algorithms*, 4th ed., MIT Press, 2022, §23.2.
- Archive of Formal Proofs, *Difference_Bound_Matrices* entry, `DBM_Basics` theory
  (`FW_zone_equiv`, `cyc_free_obtains_valuation`, `FW_detects_empty_zone`):
  https://isa-afp.org/entries/Difference_Bound_Matrices.html
-/

namespace Cslib.StaticAnalysis

open Cslib.Algorithms.Lean.FloydWarshall

/-- **Semantic closure of an integer difference-bound matrix.** For a square matrix `m` of
bounds in `WithTop Int` over `Fin n`, its closure `dbmClose m` is the distance matrix computed
by Floyd–Warshall from `m`. Closing preserves the represented domain (see `dbmDomain_close`),
for consistent and inconsistent matrices alike. (Miné, *The Octagon Abstract Domain*,
Section V.B; AFP `Difference_Bound_Matrices`, `DBM_Basics`.) -/
@[expose] public def dbmClose {n : Nat} (m : Matrix (Fin n) (Fin n) (WithTop Int)) :
    Matrix (Fin n) (Fin n) (WithTop Int) :=
  (floydWarshall m).ret

/-- Difference bounds compose along weighted paths: a valuation satisfying every entry of `m`
satisfies every path weight. -/
private theorem weightedPath_le_of_mem {n : Nat}
    {m : Matrix (Fin n) (Fin n) (WithTop Int)} {s : Fin n → Int}
    (hs : s ∈ dbmDomain m) {src tgt : Fin n} {p : List (Fin n)}
    (hp : IsWeightedPath m src tgt p) :
    (↑(s tgt - s src) : WithTop Int) ≤ pathWeight m p := by
  induction hp using List.IsChainFromTo.head_induction_on with
  | h_refl =>
      rw [sub_self, WithTop.coe_zero]
      simp [pathWeight]
  | @h_head a b c chain hab hc ih =>
      obtain ⟨u, rest, rfl⟩ := List.exists_cons_of_ne_nil hc.ne_nil
      have hhead : u = b := hc.head_eq
      rw [hhead] at ih ⊢
      have hab' : m a b ≠ ⊤ := hab
      obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hab'
      have hle : s b - s a ≤ d := mem_dbmDomain_iff.mp hs a b d hd.symm
      have hsplit : s c - s a = (s c - s b) + (s b - s a) := by omega
      calc (↑(s c - s a) : WithTop Int)
          = (↑(s c - s b) : WithTop Int) + ↑(s b - s a) := by
            rw [hsplit, WithTop.coe_add]
        _ ≤ pathWeight m (b :: rest) + ↑d :=
            add_le_add ih (WithTop.coe_le_coe.mpr hle)
        _ = (↑d : WithTop Int) + pathWeight m (b :: rest) := add_comm _ _
        _ = m a b + pathWeight m (b :: rest) := by rw [hd]

/-- **Semantic closure preserves the domain.** For every square integer difference-bound
matrix `m` over `Fin n`, the closure `dbmClose m` represents the same valuations as `m`. No
consistency hypothesis is needed: inconsistent matrices keep their empty domain. (Miné,
*The Octagon Abstract Domain*, Section V.B, Theorem 3; AFP `Difference_Bound_Matrices`,
`FW_zone_equiv`.) -/
public theorem dbmDomain_close {n : Nat} (m : Matrix (Fin n) (Fin n) (WithTop Int)) :
    dbmDomain (dbmClose m) = dbmDomain m := by
  apply Set.Subset.antisymm
  · apply dbmDomain_mono
    intro i j
    exact floydWarshall_ret_le m i j
  · intro s hs
    rw [mem_dbmDomain]
    intro i j
    by_cases htop : dbmClose m i j = ⊤
    · rw [htop]
      exact le_top
    · obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp htop
      obtain ⟨p, hp, hwp⟩ := floydWarshall_distance_realized m i j d hd.symm
      rw [← hd, ← hwp]
      exact weightedPath_le_of_mem hs hp

/-- **A negative closure diagonal certifies an empty domain.** If the semantic closure of an
integer difference-bound matrix has a negative diagonal entry, no valuation satisfies the
matrix. The converse is not proved here. -/
public theorem dbmDomain_eq_empty_of_hasNegativeDiagonal {n : Nat}
    {m : Matrix (Fin n) (Fin n) (WithTop Int)}
    (hneg : hasNegativeDiagonal (dbmClose m) = true) :
    dbmDomain m = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  intro s hs
  obtain ⟨v, hv⟩ := (hasNegativeDiagonal_eq_true_iff (dbmClose m)).mp hneg
  have hne : dbmClose m v v ≠ ⊤ := ne_top_of_lt hv
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.mp hne
  obtain ⟨p, hp, hwp⟩ := floydWarshall_distance_realized m v v d hd.symm
  have hle := weightedPath_le_of_mem hs hp
  rw [hwp, sub_self] at hle
  have hlt : (↑d : WithTop Int) < 0 := by
    rw [hd]
    exact hv
  have hcontra := lt_of_le_of_lt hle hlt
  simp only [WithTop.coe_zero, lt_irrefl] at hcontra

end Cslib.StaticAnalysis
