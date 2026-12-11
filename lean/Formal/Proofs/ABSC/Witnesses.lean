import Formal.Problems.AutomataBoundedSingleCycle

/-!
# Explicit Hamiltonian Degree-4 Witnesses for `n = 4` and `n = 5`

Proves the two existential conjuncts of `MainStatement`:
* `exists_hamiltonian_n4`: binary counter mod 16 in `F(4, 2, 4)`.
* `exists_hamiltonian_n5`: Florian Bridoux (2024) witness (reported in Zapata-Cortés & Aracena,
  arXiv:2501.03175v3, p. 7, Footnote 1) in `F(5, 2, 4)` (every coordinate has zero self-loop,
  so `inDeg ≤ 4` follows immediately from `¬ DependsOn F i i`).
-/

namespace Formal.Proofs.ABSC

open Formal.Problems.AutomataBoundedSingleCycle
open Classical

/-! ### `n = 4`: Binary counter mod 16 -/

private def state4ToFin (x : State 4) : Fin 16 :=
  ⟨(if x 0 then 1 else 0) + (if x 1 then 2 else 0) +
   (if x 2 then 4 else 0) + (if x 3 then 8 else 0), by
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> decide⟩

private def finToState4 (m : Fin 16) : State 4 :=
  fun i => (m.val >>> i.val) % 2 == 1

private theorem state4_equiv_left : Function.LeftInverse finToState4 state4ToFin := by
  intro x
  funext i
  fin_cases i <;>
    simp [finToState4, state4ToFin] <;>
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> rfl

private theorem state4_equiv_right : Function.RightInverse finToState4 state4ToFin := by
  intro m
  fin_cases m <;> rfl

private def equivState4 : State 4 ≃ Fin 16 :=
  ⟨state4ToFin, finToState4, state4_equiv_left, state4_equiv_right⟩

private def counter4Perm : Equiv.Perm (State 4) :=
  equivState4.trans ((Equiv.addRight (1 : Fin 16)).trans equivState4.symm)

theorem exists_hamiltonian_n4 :
    ∃ F : Equiv.Perm (State 4), (∀ i : Fin 4, inDeg F i ≤ 4) ∧ IsHamiltonian F := by
  refine ⟨counter4Perm, ?_, ?_⟩
  · intro i
    unfold inDeg
    calc (Finset.univ.filter (fun j => DependsOn (⇑counter4Perm) i j)).card
        ≤ (Finset.univ : Finset (Fin 4)).card := Finset.card_filter_le _ _
      _ = 4 := by simp
  · refine ⟨finToState4 0, fun y => ⟨(state4ToFin y).val, ?_⟩⟩
    have hpow : ∀ k : ℕ, (counter4Perm ^ k) (finToState4 0) = finToState4 ⟨k % 16, Nat.mod_lt _ (by omega)⟩ := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        change finToState4 (state4ToFin (finToState4 ⟨k % 16, Nat.mod_lt _ (by omega)⟩) + 1) =
          finToState4 ⟨(k + 1) % 16, Nat.mod_lt _ (by omega)⟩
        rw [state4_equiv_right]
        congr 1
        ext
        simp [Fin.val_add]
    rw [hpow]
    have hmod : (state4ToFin y).val % 16 = (state4ToFin y).val := Nat.mod_eq_of_lt (state4ToFin y).isLt
    have hfin : (⟨(state4ToFin y).val % 16, Nat.mod_lt _ (by omega)⟩ : Fin 16) = state4ToFin y :=
      Fin.ext hmod
    rw [hfin, state4_equiv_left]

/-! ### `n = 5`: Bridoux (2024) witness with zero self-loops -/

private def state5ToFin (x : State 5) : Fin 32 :=
  ⟨(if x 0 then 1 else 0) + (if x 1 then 2 else 0) +
   (if x 2 then 4 else 0) + (if x 3 then 8 else 0) +
   (if x 4 then 16 else 0), by
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> cases x 4 <;> decide⟩

private def finToState5 (m : Fin 32) : State 5 :=
  fun i => (m.val >>> i.val) % 2 == 1

private theorem state5_equiv_left : Function.LeftInverse finToState5 state5ToFin := by
  intro x
  funext i
  fin_cases i <;>
    simp [finToState5, state5ToFin] <;>
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> cases x 4 <;> rfl

private theorem state5_equiv_right : Function.RightInverse finToState5 state5ToFin := by
  intro m
  fin_cases m <;> rfl

private def equivState5 : State 5 ≃ Fin 32 :=
  ⟨state5ToFin, finToState5, state5_equiv_left, state5_equiv_right⟩

private def bridouxFun (x : State 5) : State 5 :=
  let x1 := x 0
  let x2 := x 1
  let x3 := x 2
  let x4 := x 3
  let x5 := x 4
  fun i =>
    match i with
    | ⟨0, _⟩ => ((!x2) && (!x3)) || ((!x4) && x5) || ((!x3) && x4 && (!x5))
    | ⟨1, _⟩ => ((!x1) && (!x3)) || (x1 && x3 && x4) || ((!x1) && (!x4) && x5) ||
                ((!x1) && x4 && (!x5)) || (x3 && x4 && (!x5))
    | ⟨2, _⟩ => ((!x1) && (!x2) && x4) || (x1 && x2 && x5) || ((!x1) && (!x2) && x5) ||
                (x1 && (!x2) && (!x5)) || ((!x2) && x4 && (!x5)) ||
                ((!x1) && x2 && (!x4) && (!x5))
    | ⟨3, _⟩ => ((!x1) && x2 && x3) || (x1 && (!x2) && x3) || ((!x1) && x2 && (!x5)) ||
                (x1 && (!x2) && (!x5)) || (x1 && (!x3) && (!x5)) || (x2 && (!x3) && (!x5)) ||
                ((!x1) && (!x2) && (!x3) && x5)
    | ⟨4, _⟩ => (x2 && x3) || (x1 && x2 && x4) || ((!x1) && x2 && (!x4)) ||
                (x1 && (!x3) && x4) || ((!x2) && (!x3) && x4)

/-- Fast bit-level representation of `bridouxFun` on `Fin 32` for instant kernel reduction. -/
private def bridouxFast (m : Fin 32) : Fin 32 :=
  let x1 := (m.val &&& 1) != 0
  let x2 := (m.val &&& 2) != 0
  let x3 := (m.val &&& 4) != 0
  let x4 := (m.val &&& 8) != 0
  let x5 := (m.val &&& 16) != 0
  let f1 := ((!x2) && (!x3)) || ((!x4) && x5) || ((!x3) && x4 && (!x5))
  let f2 := ((!x1) && (!x3)) || (x1 && x3 && x4) || ((!x1) && (!x4) && x5) ||
            ((!x1) && x4 && (!x5)) || (x3 && x4 && (!x5))
  let f3 := ((!x1) && (!x2) && x4) || (x1 && x2 && x5) || ((!x1) && (!x2) && x5) ||
            (x1 && (!x2) && (!x5)) || ((!x2) && x4 && (!x5)) ||
            ((!x1) && x2 && (!x4) && (!x5))
  let f4 := ((!x1) && x2 && x3) || (x1 && (!x2) && x3) || ((!x1) && x2 && (!x5)) ||
            (x1 && (!x2) && (!x5)) || (x1 && (!x3) && (!x5)) || (x2 && (!x3) && (!x5)) ||
            ((!x1) && (!x2) && (!x3) && x5)
  let f5 := (x2 && x3) || (x1 && x2 && x4) || ((!x1) && x2 && (!x4)) ||
            (x1 && (!x3) && x4) || ((!x2) && (!x3) && x4)
  ⟨(if f1 then 1 else 0) + (if f2 then 2 else 0) + (if f3 then 4 else 0) +
   (if f4 then 8 else 0) + (if f5 then 16 else 0), by
    cases f1 <;> cases f2 <;> cases f3 <;> cases f4 <;> cases f5 <;> decide⟩

private theorem bridouxFast_eq (m : Fin 32) :
    state5ToFin (bridouxFun (finToState5 m)) = bridouxFast m := by
  fin_cases m <;> rfl

private def bridouxOrbFin (k : Fin 32) : Fin 32 :=
  match k.val with
  | 0 => 0 | 1 => 3 | 2 => 8 | 3 => 23 | 4 => 21 | 5 => 9 | 6 => 29 | 7 => 10
  | 8 => 11 | 9 => 25 | 10 => 17 | 11 => 1 | 12 => 13 | 13 => 14 | 14 => 26 | 15 => 2
  | 16 => 30 | 17 => 24 | 18 => 31 | 19 => 22 | 20 => 27 | 21 => 20 | 22 => 7 | 23 => 16
  | 24 => 15 | 25 => 18 | 26 => 19 | 27 => 5 | 28 => 12 | 29 => 6 | 30 => 28 | _ => 4

private def bridouxPos (m : Fin 32) : Fin 32 :=
  match m.val with
  | 0 => 0 | 1 => 11 | 2 => 15 | 3 => 1 | 4 => 31 | 5 => 27 | 6 => 29 | 7 => 22
  | 8 => 2 | 9 => 5 | 10 => 7 | 11 => 8 | 12 => 28 | 13 => 12 | 14 => 13 | 15 => 24
  | 16 => 23 | 17 => 10 | 18 => 25 | 19 => 26 | 20 => 21 | 21 => 4 | 22 => 19 | 23 => 3
  | 24 => 17 | 25 => 9 | 26 => 14 | 27 => 20 | 28 => 30 | 29 => 6 | 30 => 16 | _ => 18

private theorem bridouxFast_step (k : Fin 32) :
    bridouxFast (bridouxOrbFin k) = bridouxOrbFin (k + 1) := by
  fin_cases k <;> rfl

private theorem bridouxOrbFin_pos (m : Fin 32) :
    bridouxOrbFin (bridouxPos m) = m := by
  fin_cases m <;> rfl

private theorem bridouxFast_bij : Function.Bijective bridouxFast := by
  have hsurj : Function.Surjective bridouxFast := by
    intro y
    refine ⟨bridouxOrbFin (bridouxPos y - 1), ?_⟩
    rw [bridouxFast_step, sub_add_cancel, bridouxOrbFin_pos]
  exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩

private noncomputable def bridouxPerm : Equiv.Perm (State 5) :=
  equivState5.trans ((Equiv.ofBijective bridouxFast bridouxFast_bij).trans equivState5.symm)

private theorem bridouxPerm_apply (x : State 5) : bridouxPerm x = bridouxFun x := by
  change finToState5 (bridouxFast (state5ToFin x)) = bridouxFun x
  rw [← bridouxFast_eq (state5ToFin x), state5_equiv_left, state5_equiv_left]

private theorem bridouxFun_no_self_loop (i : Fin 5) : ¬ DependsOn bridouxFun i i := by
  rintro ⟨x, hx⟩
  fin_cases i <;> simp [bridouxFun, Function.update] at hx

theorem exists_hamiltonian_n5 :
    ∃ F : Equiv.Perm (State 5), (∀ i : Fin 5, inDeg F i ≤ 4) ∧ IsHamiltonian F := by
  refine ⟨bridouxPerm, ?_, ?_⟩
  · intro i
    unfold inDeg
    have hsub : Finset.univ.filter (fun j => DependsOn (⇑bridouxPerm) i j) ⊆ Finset.univ.erase i := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro hji
      subst hji
      have hdep : Formal.Problems.AutomataBoundedSingleCycle.DependsOn bridouxFun j j := by
        obtain ⟨x, hx⟩ := hj
        exact ⟨x, by simpa [bridouxPerm_apply] using hx⟩
      exact bridouxFun_no_self_loop j hdep
    calc (Finset.univ.filter (fun j => DependsOn (⇑bridouxPerm) i j)).card
        ≤ (Finset.univ.erase i).card := Finset.card_le_card hsub
      _ = 4 := by simp
  · refine ⟨finToState5 0, fun y => ⟨(bridouxPos (state5ToFin y)).val, ?_⟩⟩
    have hpow : ∀ k : ℕ, (bridouxPerm ^ k) (finToState5 0) =
        finToState5 (bridouxOrbFin ⟨k % 32, Nat.mod_lt _ (by omega)⟩) := by
      intro k
      induction k with
      | zero => simp [bridouxOrbFin]
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        change finToState5 (bridouxFast (state5ToFin (finToState5
          (bridouxOrbFin ⟨k % 32, Nat.mod_lt _ (by omega)⟩)))) =
          finToState5 (bridouxOrbFin ⟨(k + 1) % 32, Nat.mod_lt _ (by omega)⟩)
        rw [state5_equiv_right, bridouxFast_step]
        congr 1; congr 1; ext; simp [Fin.val_add]
    rw [hpow]
    have hfin : (⟨(bridouxPos (state5ToFin y)).val % 32, Nat.mod_lt _ (by omega)⟩ : Fin 32) =
        bridouxPos (state5ToFin y) := Fin.ext (Nat.mod_eq_of_lt (bridouxPos _).isLt)
    rw [hfin, bridouxOrbFin_pos, state5_equiv_left]

end Formal.Proofs.ABSC
