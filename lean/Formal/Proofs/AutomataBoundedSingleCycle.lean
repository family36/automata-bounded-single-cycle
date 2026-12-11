import Formal.Problems.AutomataBoundedSingleCycle
import Formal.Proofs.ABSC.PureTypeI
import Formal.Proofs.ABSC.Witnesses

/-!
# Formal Proof of `Formal.Problems.AutomataBoundedSingleCycle.MainStatement`

Assembles the complete proof of Goal ② (Partial Result P1):
1. For every `n ≥ 4`, every bijection `F ∈ F(n, 2, 3)` (`∀ i, inDeg F i ≤ 3`) is an even
   permutation (`Equiv.Perm.sign F = 1`) and therefore NOT Hamiltonian (`¬ IsHamiltonian F`).
2. For `n = 4` and `n = 5`, Hamiltonian bijections of in-degree ≤ 4 exist (`Witnesses.lean`),
   yielding exact values `d_min(4, 2) = d_min(5, 2) = 4`.

Uses ONLY standard Lean 4 axioms (`propext`, `Classical.choice`, `Quot.sound`), zero `sorry`,
and zero `native_decide`.
-/

namespace Formal.Proofs.AutomataBoundedSingleCycle

open Formal.Problems.AutomataBoundedSingleCycle
open Formal.Proofs.ABSC
open Finset

/-- Translating `DependsOn F i j` on `State n` (`Fin n → Bool`) to `EssDep` on `Vec n` (`Fin n → ZMod 2`)
via `stateEquivVec n`. -/
private theorem dependsOn_iff_essDep {n : ℕ} (F : Equiv.Perm (State n)) (i j : Fin n) :
    Formal.Problems.AutomataBoundedSingleCycle.DependsOn F i j ↔
      EssDep (fun v : Vec n => (stateEquivVec n).permCongr F v i) j := by
  let e := stateEquivVec n
  have hcoord : ∀ (s : State n), e s i = boolEquivZMod2 (s i) := fun _ => rfl
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨e x, ?_⟩
    change e (F (e.symm (e x + basisVec j))) i ≠ e (F (e.symm (e x))) i
    rw [← stateEquivVec_update_not x j, e.symm_apply_apply, e.symm_apply_apply, hcoord, hcoord]
    intro heq
    exact hx (boolEquivZMod2.injective heq)
  · rintro ⟨v, hv⟩
    refine ⟨e.symm v, ?_⟩
    intro heq
    apply hv
    change e (F (e.symm (v + basisVec j))) i = e (F (e.symm v)) i
    have hupd : v + basisVec j = e (Function.update (e.symm v) j (!(e.symm v j))) := by
      rw [stateEquivVec_update_not (e.symm v) j, e.apply_symm_apply]
    rw [hupd, e.symm_apply_apply, hcoord, hcoord, heq]

/-- For every `n ≥ 4` and every `F ∈ F(n, 2, 3)`, `F` is an even permutation and not Hamiltonian. -/
theorem even_and_not_hamiltonian_of_inDeg_le_three (n : ℕ) (hn : 4 ≤ n)
    (F : Equiv.Perm (State n))
    (hdeg : ∀ i : Fin n, inDeg F i ≤ 3) :
    Equiv.Perm.sign F = 1 ∧ ¬ IsHamiltonian F := by
  let e := stateEquivVec n
  let Fv : Equiv.Perm (Vec n) := e.permCongr F
  have hdegv : ∀ i : Fin n, (essSupport (fun v => Fv v i)).card ≤ 3 := by
    intro i
    have hcard_eq : (essSupport (fun v => Fv v i)).card = inDeg F i := by
      simp only [essSupport, inDeg]
      congr 1; ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (dependsOn_iff_essDep F i j).symm
    rw [hcard_eq]
    exact hdeg i
  have hsignv : Equiv.Perm.sign Fv = 1 := sign_eq_one_of_deg_le_three hn Fv hdegv
  have hsignF : Equiv.Perm.sign F = 1 := by
    rw [← Equiv.Perm.sign_permCongr e F]
    exact hsignv
  exact ⟨hsignF, not_isHamiltonian_of_sign_eq_one (by omega) F hsignF⟩

/-- Complete formal proof of `Formal.Problems.AutomataBoundedSingleCycle.MainStatement`. -/
theorem main : Formal.Problems.AutomataBoundedSingleCycle.MainStatement :=
  ⟨even_and_not_hamiltonian_of_inDeg_le_three, exists_hamiltonian_n4, exists_hamiltonian_n5⟩

end Formal.Proofs.AutomataBoundedSingleCycle
