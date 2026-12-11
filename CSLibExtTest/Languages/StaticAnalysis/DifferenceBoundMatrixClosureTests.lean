/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.StaticAnalysis.DifferenceBoundMatrix.Closure
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import all CSLibExt.Algorithms.Lean.Graph.ShortestPath.FloydWarshall.Basic

namespace Cslib.StaticAnalysis

open Cslib.Algorithms.Lean.FloydWarshall

-- With no variables, every matrix is vacuously satisfiable.
example (m : Matrix (Fin 0) (Fin 0) (WithTop Int)) :
    ∃ s : Fin 0 → Int, s ∈ dbmDomain m := by
  refine ⟨Fin.elim0, ?_⟩
  rw [mem_dbmDomain]
  intro i
  exact Fin.elim0 i

-- With no variables, the satisfying valuation is unique.
example (s t : Fin 0 → Int) : s = t := by
  funext i
  exact Fin.elim0 i

private def emptyDBM : Matrix (Fin 0) (Fin 0) (WithTop Int) :=
  fun i _ => Fin.elim0 i

-- The empty closure has no diagonal to flag.
example : hasNegativeDiagonal (dbmClose emptyDBM) = false := by decide

private def posSingleton : Matrix (Fin 1) (Fin 1) (WithTop Int) :=
  fun _ _ => ↑5

-- A positive singleton diagonal is satisfiable and keeps a clean closure diagonal.
example : hasNegativeDiagonal (dbmClose posSingleton) = false := by decide

example : ∃ s : Fin 1 → Int, s ∈ dbmDomain posSingleton := by
  refine ⟨fun _ => 0, ?_⟩
  rw [mem_dbmDomain]
  intro i j
  fin_cases i; fin_cases j; decide

private def negSingleton : Matrix (Fin 1) (Fin 1) (WithTop Int) :=
  fun _ _ => ↑(-3)

-- A negative singleton diagonal is detected and certifies an empty domain.
example : hasNegativeDiagonal (dbmClose negSingleton) = true := by decide

example : dbmDomain negSingleton = ∅ :=
  dbmDomain_eq_empty_of_hasNegativeDiagonal (by decide)

-- Contradictory constraints s1 - s0 ≤ 1 and s0 - s1 ≤ -3 next to a disconnected node.
private def contraDisconnected : Matrix (Fin 3) (Fin 3) (WithTop Int) :=
  fun i j =>
    match i.val, j.val with
    | 0, 1 => ↑1
    | 1, 0 => ↑(-3)
    | _, _ => ⊤

example : hasNegativeDiagonal (dbmClose contraDisconnected) = true := by decide

example : dbmDomain contraDisconnected = ∅ :=
  dbmDomain_eq_empty_of_hasNegativeDiagonal (by decide)

-- A zero cycle s1 - s0 ≤ 2 and s0 - s1 ≤ -2 stays satisfiable with a clean diagonal.
private def zeroCycle : Matrix (Fin 2) (Fin 2) (WithTop Int) :=
  fun i j =>
    match i.val, j.val with
    | 0, 1 => ↑2
    | 1, 0 => ↑(-2)
    | _, _ => ⊤

example : hasNegativeDiagonal (dbmClose zeroCycle) = false := by decide

example : ∃ s : Fin 2 → Int, s ∈ dbmDomain zeroCycle := by
  refine ⟨fun i => if i = 0 then 0 else 2, ?_⟩
  rw [mem_dbmDomain]
  intro i j
  fin_cases i <;> fin_cases j <;> decide

-- A satisfiable chain s1 - s0 ≤ 4 and s2 - s1 ≤ -2.
private def chain : Matrix (Fin 3) (Fin 3) (WithTop Int) :=
  fun i j =>
    match i.val, j.val with
    | 0, 1 => ↑4
    | 1, 2 => ↑(-2)
    | _, _ => ⊤

-- The chain is satisfiable.
example : ∃ s : Fin 3 → Int, s ∈ dbmDomain chain := by
  refine ⟨fun i => if i = 0 then 0 else if i = 1 then 4 else 2, ?_⟩
  rw [mem_dbmDomain]
  intro i j
  fin_cases i <;> fin_cases j <;> decide

-- The closure computes the entailed bound s2 - s0 ≤ 2.
example : dbmClose chain 0 2 = ↑2 := by decide

-- The chain entails s2 - s0 ≤ 2 through the semantic preservation theorem.
example (s : Fin 3 → Int) (hs : s ∈ dbmDomain chain) : s 2 - s 0 ≤ 2 := by
  have hs' : s ∈ dbmDomain (dbmClose chain) := by
    rw [dbmDomain_close]
    exact hs
  exact mem_dbmDomain_iff.mp hs' 0 2 2 (by decide : dbmClose chain 0 2 = ↑2)

end Cslib.StaticAnalysis
