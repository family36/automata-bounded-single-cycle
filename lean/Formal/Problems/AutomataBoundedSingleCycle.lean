import Mathlib

/-!
# d_min(n, 2) ≥ 4 for n ≥ 4 and d_min(4, 2) = d_min(5, 2) = 4
(problems/automata-bounded-single-cycle, Goal ② / Partial Result P1)

Human-owned statement file. Approved by the human author on 2026-12-12 based on
`problems/automata-bounded-single-cycle/explanation.md` §5 and the independent
`skeptic` review (`work/skeptic_dirA_report.md`, Verdict: ACCEPT).
LLM agents that prove the statement must not edit this file after creation.

Correspondence with `problems/automata-bounded-single-cycle/problem.md`
(Aracena, Bridoux, Gadouleau, Guillon, Perrot, Richard, Theyssier, arXiv:2511.11174v1 /
Natural Computing 25(1):6, 2026; Zapata-Cortés & Aracena, arXiv:2501.03175v3, 2026):
* states `{0, 1}ⁿ` are `Fin n → Bool`;
* `DependsOn F i j` holds iff flipping coordinate `j` alone can change coordinate `i` of `F`
  (self-loops `i = j` are counted in `inDeg`, matching §2 p. 3 of arXiv:2511.11174v1);
* `F ∈ F(n, 2, d)` corresponds to `∀ i : Fin n, inDeg F i ≤ d`;
* `IsHamiltonian F` holds iff the permutation `F` acts transitively on `State n`
  (equivalently, its dynamics consists of a single cycle of length `2^n`).
-/

namespace Formal.Problems.AutomataBoundedSingleCycle

open Classical

/-- The state space `{0, 1}ⁿ`. -/
abbrev State (n : ℕ) := Fin n → Bool

/-- Coordinate `i` of `F` depends essentially on input `j` (self-loops `i = j` included). -/
def DependsOn {n : ℕ} (F : State n → State n) (i j : Fin n) : Prop :=
  ∃ x : State n, F (Function.update x j (!x j)) i ≠ F x i

/-- In-degree of vertex `i` in the interaction graph `G(F)` (self-loops counted). -/
noncomputable def inDeg {n : ℕ} (F : State n → State n) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun j => DependsOn F i j)).card

/-- A bijection `F` is Hamiltonian iff its dynamics consists of a single cycle of length `2^n`. -/
def IsHamiltonian {n : ℕ} (F : Equiv.Perm (State n)) : Prop :=
  ∃ x₀ : State n, ∀ y : State n, ∃ k : ℕ, (F ^ k) x₀ = y

/-- Goal ② (Partial Result P1):
1. For every `n ≥ 4`, every bijection `F ∈ F(n, 2, 3)` is an even permutation and not Hamiltonian
   (so `d_min(n, 2) ≥ 4`).
2. For `n = 4` and `n = 5`, Hamiltonian bijections of degree at most 4 exist
   (giving exact values `d_min(4, 2) = d_min(5, 2) = 4`). -/
def MainStatement : Prop :=
  (∀ n : ℕ, 4 ≤ n →
    ∀ F : Equiv.Perm (State n),
      (∀ i : Fin n, inDeg F i ≤ 3) →
        Equiv.Perm.sign F = 1 ∧ ¬ IsHamiltonian F) ∧
  (∃ F : Equiv.Perm (State 4), (∀ i : Fin 4, inDeg F i ≤ 4) ∧ IsHamiltonian F) ∧
  (∃ F : Equiv.Perm (State 5), (∀ i : Fin 5, inDeg F i ≤ 4) ∧ IsHamiltonian F)

end Formal.Problems.AutomataBoundedSingleCycle
