import Formal.Problems.AutomataBoundedSingleCycle

/-!
# Basic Infrastructure for `AutomataBoundedSingleCycle` (Lemma 0.1 & Hamiltonian Sign)

Sets up the `Vec n := Fin n → ZMod 2` encoding of `State n := Fin n → Bool`, proves the
universal involution sign formula, proves Lemma 0.1 (translations, linear equivalences,
Reed–Muller parity for quadratic functions on `m ≥ 3` variables), and proves that any
Hamiltonian permutation on `State n` (`n ≥ 1`) has sign `-1`.
-/

namespace Formal.Proofs.ABSC

open Formal.Problems.AutomataBoundedSingleCycle
open Finset

/-! ### `ZMod 2` vector space encoding -/

abbrev Vec (n : ℕ) := Fin n → ZMod 2

def boolToZMod2 : Bool → ZMod 2
  | false => 0
  | true => 1

def zmod2ToBool (a : ZMod 2) : Bool := decide (a = 1)

def boolEquivZMod2 : Bool ≃ ZMod 2 where
  toFun := boolToZMod2
  invFun := zmod2ToBool
  left_inv := by intro b; cases b <;> rfl
  right_inv := by intro a; fin_cases a <;> rfl

def stateEquivVec (n : ℕ) : State n ≃ Vec n :=
  Equiv.piCongrRight (fun _ => boolEquivZMod2)

def basisVec {n : ℕ} (k : Fin n) : Vec n := Pi.single k 1

theorem zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl

theorem zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · left; rfl
  · right; rfl

theorem boolToZMod2_not (b : Bool) : boolToZMod2 (!b) = boolToZMod2 b + 1 := by
  cases b <;> rfl

theorem stateEquivVec_update_not {n : ℕ} (x : State n) (j : Fin n) :
    stateEquivVec n (Function.update x j (!x j)) = stateEquivVec n x + basisVec j := by
  funext i
  by_cases h : i = j
  · subst h
    simp [stateEquivVec, boolEquivZMod2, basisVec, boolToZMod2_not]
  · simp [stateEquivVec, boolEquivZMod2, basisVec, h]

theorem vec_add_basisVec_self {n : ℕ} (x : Vec n) (k : Fin n) :
    x + basisVec k + basisVec k = x := by
  funext i
  simp only [Pi.add_apply, add_assoc]
  rw [zmod2_add_self, add_zero]

/-! ### Hamiltonian permutations are odd (`sign = -1`) for `n ≥ 1` -/

theorem sign_eq_neg_one_of_isHamiltonian {n : ℕ} (hn : 1 ≤ n)
    (F : Equiv.Perm (State n)) (hH : IsHamiltonian F) :
    Equiv.Perm.sign F = -1 := by
  obtain ⟨x₀, hx₀⟩ := hH
  have hcard : Fintype.card (State n) = 2 ^ n := by
    simp [State]
  have h2 : 2 ≤ Fintype.card (State n) := by
    rw [hcard]
    have : 2 ^ 1 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    simpa using this
  -- Every element is in the SameCycle orbit of `x₀`, and `F` has no fixed points.
  have hsame : ∀ x y : State n, F.SameCycle x y := by
    intro x y
    obtain ⟨kx, hkx⟩ := hx₀ x
    obtain ⟨ky, hky⟩ := hx₀ y
    have h1 : F.SameCycle x₀ x := ⟨(kx : ℤ), by simpa [zpow_natCast] using hkx⟩
    have h2' : F.SameCycle x₀ y := ⟨(ky : ℤ), by simpa [zpow_natCast] using hky⟩
    exact h1.symm.trans h2'
  have hnofix : ∀ x : State n, F x ≠ x := by
    intro x hfx
    obtain ⟨y, hy⟩ : ∃ y : State n, y ≠ x := Fintype.exists_ne_of_one_lt_card (by omega) x
    obtain ⟨k, hk⟩ := hsame x y
    have hfixpow : ∀ m : ℤ, (F ^ m) x = x := by
      intro m
      induction m using Int.induction_on with
      | zero => simp
      | succ m ih =>
        rw [zpow_add, zpow_one, Equiv.Perm.mul_apply, hfx, ih]
      | pred m ih =>
        rw [zpow_sub, zpow_one, Equiv.Perm.mul_apply]
        have hinv : F⁻¹ x = x := (F.inv_eq_iff_eq).2 hfx.symm
        rw [hinv, ih]
    exact hy (hk.symm.trans (hfixpow k))
  have hcyc : F.IsCycle := by
    refine ⟨x₀, hnofix x₀, ?_⟩
    intro y _
    exact hsame x₀ y
  have hsupp : F.support = Finset.univ := by
    ext x
    simp [Equiv.Perm.mem_support, hnofix x]
  rw [hcyc.sign, hsupp, Finset.card_univ, hcard]
  have heven : Even (2 ^ n) := Even.pow_of_ne_zero even_two (by omega)
  rw [heven.neg_one_pow]

theorem not_isHamiltonian_of_sign_eq_one {n : ℕ} (hn : 1 ≤ n)
    (F : Equiv.Perm (State n)) (hsign : Equiv.Perm.sign F = 1) :
    ¬ IsHamiltonian F := by
  intro hH
  have hneg := sign_eq_neg_one_of_isHamiltonian hn F hH
  rw [hsign] at hneg
  exact absurd hneg (by decide)

/-! ### Universal sign formula for involutions -/

/-- An involution `σ` (`∀ x, σ (σ x) = x`) on a finite type has even support size `2k`
and `sign σ = (-1)^k`. -/
theorem sign_involution {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (hinv : ∀ x, σ (σ x) = x) :
    2 ∣ σ.support.card ∧ Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (σ.support.card / 2) := by
  -- Induction on `σ.support.card`
  suffices h : ∀ k : ℕ, ∀ τ : Equiv.Perm α, (∀ x, τ (τ x) = x) → τ.support.card = k →
      2 ∣ k ∧ Equiv.Perm.sign τ = (-1 : ℤˣ) ^ (k / 2) from h _ σ hinv rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro τ hτ hcard
    by_cases h0 : k = 0
    · subst h0
      have h1 : τ = 1 := Equiv.Perm.support_eq_empty_iff.mp (Finset.card_eq_zero.mp hcard)
      subst h1
      simp
    · have hne : τ.support.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨a, ha⟩ := hne
      have hab : τ a ≠ a := Equiv.Perm.mem_support.mp ha
      let b := τ a
      have hba : τ b = a := hτ a
      have hmem_b : b ∈ τ.support := by
        rw [Equiv.Perm.mem_support]; intro h; exact hab (hba.symm.trans h).symm
      let τ' : Equiv.Perm α := Equiv.swap a b * τ
      have hτ'_apply : ∀ x, τ' x = if x = a then a else if x = b then b else τ x := by
        intro x
        simp only [τ', Equiv.Perm.mul_apply]
        by_cases hxa : x = a
        · subst hxa; simp [b, Equiv.swap_apply_right]
        · by_cases hxb : x = b
          · subst hxb; simp [hxa, hba, Equiv.swap_apply_left]
          · have hτxa : τ x ≠ a := fun h => hxb (by rw [← hτ x, h])
            have hτxb : τ x ≠ b := fun h => hxa (by rw [← hτ x, h, hba])
            simp [hxa, hxb, Equiv.swap_apply_of_ne_of_ne hτxa hτxb]
      have hτ'_inv : ∀ x, τ' (τ' x) = x := by
        intro x
        by_cases hxa : x = a
        · subst hxa; simp [hτ'_apply]
        · by_cases hxb : x = b
          · subst hxb; simp [hτ'_apply, hxa]
          · have hτxa : τ x ≠ a := fun h => hxb (by rw [← hτ x, h])
            have hτxb : τ x ≠ b := fun h => hxa (by rw [← hτ x, h, hba])
            rw [hτ'_apply x, if_neg hxa, if_neg hxb, hτ'_apply (τ x), if_neg hτxa, if_neg hτxb, hτ x]
      have hsupp' : τ'.support = (τ.support.erase a).erase b := by
        ext x
        simp only [Equiv.Perm.mem_support, Finset.mem_erase, hτ'_apply]
        by_cases hxa : x = a
        · simp [hxa]
        · by_cases hxb : x = b
          · subst hxb; simp [hxa]
          · simp [hxa, hxb]
      have hcard' : τ'.support.card + 2 = k := by
        rw [hsupp']
        have hb_in : b ∈ τ.support.erase a := Finset.mem_erase.mpr ⟨hab, hmem_b⟩
        have h1 := Finset.card_erase_add_one hb_in
        have h2 := Finset.card_erase_add_one ha
        omega
      have ⟨hdvd', hsign'⟩ := ih τ'.support.card (by omega) τ' hτ'_inv rfl
      have hsign_eq : Equiv.Perm.sign τ = (-1 : ℤˣ) * Equiv.Perm.sign τ' := by
        have hτ_eq : τ = Equiv.swap a b * τ' := by
          simp [τ', ← mul_assoc]
        rw [hτ_eq, map_mul, Equiv.Perm.sign_swap hab.symm]
      refine ⟨?_, ?_⟩
      · obtain ⟨m, hm⟩ := hdvd'
        exact ⟨m + 1, by omega⟩
      · rw [hsign_eq, hsign']
        have hdiv : k / 2 = τ'.support.card / 2 + 1 := by omega
        rw [hdiv, pow_succ']

/-- Convenience corollary: an involution with `4 ∣ support.card` is even (`sign = 1`). -/
theorem sign_involution_eq_one_of_four_dvd {α : Type*} [Fintype α] [DecidableEq α]
    (σ : Equiv.Perm α) (hinv : ∀ x, σ (σ x) = x) (h4 : 4 ∣ σ.support.card) :
    Equiv.Perm.sign σ = 1 := by
  have ⟨_, hs⟩ := sign_involution σ hinv
  rw [hs]
  obtain ⟨m, hm⟩ := h4
  have hdiv : σ.support.card / 2 = 2 * m := by omega
  rw [hdiv, pow_mul]
  simp

/-! ### Lemma 0.1(1) and 0.1(2): Translations and Linear Equivalences are Even -/

/-- Lemma 0.1(1): For `n ≥ 2`, every translation `x ↦ x + c` on `Vec n` is even. -/
theorem sign_addRight_vec {n : ℕ} (hn : 2 ≤ n) (c : Vec n) :
    Equiv.Perm.sign (Equiv.addRight c) = 1 := by
  by_cases hc : c = 0
  · subst hc
    have : (Equiv.addRight (0 : Vec n)) = 1 := by ext x; simp
    rw [this, map_one]
  · apply sign_involution_eq_one_of_four_dvd
    · intro x; funext i; simp [add_assoc, zmod2_add_self]
    · have hsupp : (Equiv.addRight c).support = Finset.univ := by
        ext x; simp [Equiv.Perm.mem_support, hc]
      rw [hsupp, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      have : 2 ^ 2 ∣ 2 ^ n := Nat.pow_dvd_pow 2 hn
      simpa using this

/-- Elementary transvection `x ↦ x + (x j) • basisVec i` (`i ≠ j`) on `Vec n`. -/
def transvectionPerm {n : ℕ} {i j : Fin n} (hij : i ≠ j) : Equiv.Perm (Vec n) where
  toFun x := Function.update x i (x i + x j)
  invFun x := Function.update x i (x i + x j)
  left_inv x := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [Function.update_of_ne hij.symm, add_assoc, zmod2_add_self]
    · simp [hki]
  right_inv x := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [Function.update_of_ne hij.symm, add_assoc, zmod2_add_self]
    · simp [hki]

theorem sign_transvectionPerm {n : ℕ} (hn : 3 ≤ n) {i j : Fin n} (hij : i ≠ j) :
    Equiv.Perm.sign (transvectionPerm hij) = 1 := by
  apply sign_involution_eq_one_of_four_dvd
  · intro x; exact (transvectionPerm hij).left_inv x
  · have hsupp : (transvectionPerm hij).support = Finset.univ.filter (fun x : Vec n => x j = 1) := by
      ext x
      simp only [Equiv.Perm.mem_support, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        rcases zmod2_eq_zero_or_one (x j) with h0 | h1
        · exfalso; apply hx; funext k
          by_cases hki : k = i
          · subst hki; simp [transvectionPerm, h0]
          · simp [transvectionPerm, hki]
        · exact h1
      · intro h1 hx
        have h := congrFun hx i
        simp [transvectionPerm, h1] at h
    rw [hsupp]
    -- Bijection between `{x : Vec n // x j = 1}` and `{k : Fin n // k ≠ j} → ZMod 2`
    have hcard : (Finset.univ.filter (fun x : Vec n => x j = 1)).card = 2 ^ (n - 1) := by
      let e : {x : Vec n // x j = 1} ≃ ({k : Fin n // k ≠ j} → ZMod 2) :=
        { toFun := fun x k => x.1 k.1
          invFun := fun y => ⟨fun k => if h : k = j then 1 else y ⟨k, h⟩, by simp⟩
          left_inv := fun ⟨x, hx⟩ => by
            ext k; by_cases h : k = j
            · subst h; simpa using hx.symm
            · simp [h]
          right_inv := fun y => by ext ⟨k, hk⟩; simp [hk] }
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fun, ZMod.card,
          Fintype.card_subtype_compl, Fintype.card_fin]
      have h1 : Fintype.card {x : Fin n // x = j} = 1 := Fintype.card_unique
      rw [h1]
    rw [hcard]
    have : 2 ^ 2 ∣ 2 ^ (n - 1) := Nat.pow_dvd_pow 2 (by omega)
    simpa using this

/-- Coordinate swap `(x_i, x_j) ↦ (x_j, x_i)` on `Vec n` is even for `n ≥ 3`. -/
theorem sign_coordSwap_vec {n : ℕ} (hn : 3 ≤ n) (i j : Fin n) :
    Equiv.Perm.sign (Equiv.piCongrLeft' (fun _ : Fin n => ZMod 2) (Equiv.swap i j)) = 1 := by
  by_cases hij : i = j
  · subst hij
    have : (Equiv.piCongrLeft' (fun _ : Fin n => ZMod 2) (Equiv.swap i i)) = 1 := by
      ext x k; simp
    rw [this, map_one]
  · -- Coordinate swap = transvection(i,j) * transvection(j,i) * transvection(i,j)
    have hdecomp :
        Equiv.piCongrLeft' (fun _ : Fin n => ZMod 2) (Equiv.swap i j) =
          transvectionPerm hij * transvectionPerm (Ne.symm hij) * transvectionPerm hij := by
      ext x k
      simp only [Equiv.Perm.mul_apply, Equiv.piCongrLeft'_apply, transvectionPerm]
      by_cases hki : k = i
      · subst hki
        simp [Equiv.swap_apply_left, Function.update_of_ne (Ne.symm hij), Function.update_of_ne hij]
        have : x k + x j + (x j + (x k + x j)) = x j := by
          generalize x k = a; generalize x j = b; fin_cases a <;> fin_cases b <;> rfl
        exact this.symm
      · by_cases hkj : k = j
        · subst hkj
          simp [Equiv.swap_apply_right, Function.update_of_ne hij, hki]
          have : x k + (x i + x k) = x i := by
            generalize x i = a; generalize x k = b; fin_cases a <;> fin_cases b <;> rfl
          exact this.symm
        · simp [Equiv.swap_apply_of_ne_of_ne hki hkj, hki, hkj]
    rw [hdecomp, map_mul, map_mul,
        sign_transvectionPerm hn hij, sign_transvectionPerm hn (Ne.symm hij)]
    simp

/-- Every coordinate permutation `π : Equiv.Perm (Fin n)` induces an even permutation on `Vec n`
for `n ≥ 3`. -/
theorem sign_coordPerm_vec {n : ℕ} (hn : 3 ≤ n) (π : Equiv.Perm (Fin n)) :
    Equiv.Perm.sign (Equiv.piCongrLeft' (fun _ : Fin n => ZMod 2) π) = 1 := by
  induction π using Equiv.Perm.swap_induction_on with
  | one =>
    have : (Equiv.piCongrLeft' (fun _ : Fin n => ZMod 2) (1 : Equiv.Perm (Fin n))) = 1 := by
      ext x k; rfl
    rw [this, map_one]
  | swap_mul f x y hxy ih =>
    have hmul :
        Equiv.piCongrLeft' (fun _ : Fin n => ZMod 2) (Equiv.swap x y * f) =
          Equiv.piCongrLeft' (fun _ : Fin n => ZMod 2) (Equiv.swap x y) *
          Equiv.piCongrLeft' (fun _ : Fin n => ZMod 2) f := by
      ext v k
      simp only [Equiv.Perm.mul_apply, Equiv.piCongrLeft'_apply]
      rfl
    rw [hmul, map_mul, sign_coordSwap_vec hn x y, ih, one_mul]

/-- Linear transvection as a `LinearEquiv` on `Vec n`. -/
def transvectionLin {n : ℕ} {i j : Fin n} (hij : i ≠ j) : Vec n ≃ₗ[ZMod 2] Vec n where
  toFun := transvectionPerm hij
  invFun := transvectionPerm hij
  left_inv := (transvectionPerm hij).left_inv
  right_inv := (transvectionPerm hij).right_inv
  map_add' x y := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [transvectionPerm]; ring
    · simp [transvectionPerm, hki]
  map_smul' r x := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [transvectionPerm]; ring
    · simp [transvectionPerm, hki]

/-- Coordinate swap as a `LinearEquiv` on `Vec n`. -/
def coordSwapLin {n : ℕ} (i j : Fin n) : Vec n ≃ₗ[ZMod 2] Vec n where
  toFun := Equiv.piCongrLeft' (fun _ : Fin n => ZMod 2) (Equiv.swap i j)
  invFun := Equiv.piCongrLeft' (fun _ : Fin n => ZMod 2) (Equiv.swap i j)
  left_inv x := by ext k; simp
  right_inv x := by ext k; simp
  map_add' x y := by ext k; simp
  map_smul' r x := by ext k; simp

theorem vec_eq_sum_basisVec {n : ℕ} (x : Vec n) :
    x = ∑ i : Fin n, x i • basisVec i := by
  funext j
  simp [basisVec, Pi.single_apply]

/-- Lemma 0.1(2): For `n ≥ 3`, every invertible `ZMod 2`-linear map on `Vec n` is even
(proved directly by column-by-column Gaussian elimination using even transvections & swaps). -/
theorem sign_linearEquiv_vec {n : ℕ} (hn : 3 ≤ n) (L : Vec n ≃ₗ[ZMod 2] Vec n) :
    Equiv.Perm.sign L.toEquiv = 1 := by
  -- Prove by induction on `m ≤ n`: there exists `P : Vec n ≃ₗ[ZMod 2] Vec n` with `sign P = 1`
  -- such that `(P.trans L)`... wait: `L.trans P` (i.e. `P ∘ L`) fixes `basisVec i` for all `i < m`!
  suffices h : ∀ m : ℕ, m ≤ n →
      ∃ P : Vec n ≃ₗ[ZMod 2] Vec n,
        Equiv.Perm.sign P.toEquiv = 1 ∧
        ∀ i : Fin n, i.val < m → P (L (basisVec i)) = basisVec i by
    obtain ⟨P, hPsign, hPfix⟩ := h n le_rfl
    have hPL_eq : ∀ x : Vec n, P (L x) = x := by
      intro x
      conv_lhs => rw [vec_eq_sum_basisVec x]
      rw [map_sum, map_sum]
      conv_rhs => rw [vec_eq_sum_basisVec x]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul, map_smul, hPfix i i.isLt]
    have hperm : P.toEquiv * L.toEquiv = 1 := by
      ext x i; exact congrFun (hPL_eq x) i
    have hmul : Equiv.Perm.sign P.toEquiv * Equiv.Perm.sign L.toEquiv = 1 := by
      rw [← map_mul, hperm, map_one]
    rw [hPsign, one_mul] at hmul
    exact hmul
  intro m
  induction m with
  | zero =>
    intro _
    exact ⟨LinearEquiv.refl (ZMod 2) (Vec n), by
      have : (LinearEquiv.refl (ZMod 2) (Vec n)).toEquiv = 1 := rfl
      rw [this, map_one], fun i hi => absurd hi (by omega)⟩
  | succ m ih =>
    intro hm
    obtain ⟨P, hPsign, hPfix⟩ := ih (by omega)
    let k : Fin n := ⟨m, by omega⟩
    let v : Vec n := P (L (basisVec k))
    -- There must exist `p : Fin n` with `m ≤ p.val` and `v p = 1`
    have hex_p : ∃ p : Fin n, m ≤ p.val ∧ v p = 1 := by
      by_contra hno
      push_neg at hno
      have hv_zero_ge : ∀ p : Fin n, m ≤ p.val → v p = 0 := by
        intro p hp
        rcases zmod2_eq_zero_or_one (v p) with h0 | h1
        · exact h0
        · exact absurd h1 (hno p hp)
      let w : Vec n := ∑ i ∈ Finset.univ.filter (fun i : Fin n => i.val < m), v i • basisVec i
      have hPLw : P (L w) = v := by
        simp only [w, map_sum, map_smul]
        funext j
        rw [Finset.sum_apply]
        by_cases hj : j.val < m
        · rw [Finset.sum_eq_single j]
          · rw [hPfix j hj]; simp [basisVec]
          · intro i hi hij
            have him : i.val < m := (Finset.mem_filter.mp hi).2
            rw [hPfix i him]; simp [basisVec, Ne.symm hij]
          · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) hnot
        · rw [hv_zero_ge j (by omega)]
          apply Finset.sum_eq_zero
          intro i hi
          have him : i.val < m := (Finset.mem_filter.mp hi).2
          have hij : i ≠ j := fun h => hj (h ▸ him)
          rw [hPfix i him]; simp [basisVec, Ne.symm hij]
      have hwk : w = basisVec k := L.injective (P.injective hPLw)
      have h0 : w k = 0 := by
        simp only [w, Finset.sum_apply]
        apply Finset.sum_eq_zero
        intro i hi
        have him : i.val < m := (Finset.mem_filter.mp hi).2
        have hik : i ≠ k := fun h => by have := congrArg Fin.val h; simp [k] at this; omega
        simp [basisVec, Ne.symm hik]
      have h1 : (basisVec k) k = 1 := by simp [basisVec]
      rw [← hwk, h0] at h1
      exact absurd h1 (by decide)
    obtain ⟨p, hpm, hvp⟩ := hex_p
    -- Step 1: Swap coordinates `k` and `p` so `(S v) k = 1` while fixing `basisVec i` for `i < m`
    let S : Vec n ≃ₗ[ZMod 2] Vec n := coordSwapLin k p
    have hSsign : Equiv.Perm.sign S.toEquiv = 1 := by
      have hS_eq : S.toEquiv = Equiv.piCongrLeft' (fun _ : Fin n => ZMod 2) (Equiv.swap k p) := by
        ext x j; rfl
      rw [hS_eq]
      exact sign_coordSwap_vec hn k p
    have hSfix : ∀ i : Fin n, i.val < m → S (basisVec i) = basisVec i := by
      intro i hi
      funext j
      have hik : i ≠ k := fun h => by have := congrArg Fin.val h; simp [k] at this; omega
      have hip : i ≠ p := fun h => by have := congrArg Fin.val h; omega
      have hsw : Equiv.swap k p j = i ↔ j = i := by
        constructor
        · intro h
          have := congrArg (Equiv.swap k p) h
          rw [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne hik hip] at this
          exact this
        · intro h; subst h; exact Equiv.swap_apply_of_ne_of_ne hik hip
      change Pi.single (M := fun _ : Fin n => ZMod 2) i (1 : ZMod 2) ((Equiv.swap k p).symm j) =
             Pi.single (M := fun _ : Fin n => ZMod 2) i (1 : ZMod 2) j
      simp only [Equiv.symm_swap, Pi.single_apply, if_congr hsw rfl rfl]
    let v1 : Vec n := S v
    have hv1k : v1 k = 1 := by
      simp [v1, S, coordSwapLin, hvp]
    -- Step 2: Eliminate all `i ≠ k` with `v1 i = 1` using transvections `transvectionLin (i ≠ k)`
    -- Build `E : Vec n ≃ₗ[ZMod 2] Vec n` by folding over a Finset `s ⊆ univ.erase k`!
    have helim : ∀ s : Finset (Fin n), k ∉ s →
        ∃ E : Vec n ≃ₗ[ZMod 2] Vec n,
          Equiv.Perm.sign E.toEquiv = 1 ∧
          (∀ j : Fin n, j ≠ k → E (basisVec j) = basisVec j) ∧
          (E v1) k = 1 ∧
          (∀ i ∈ s, (E v1) i = 0) ∧
          (∀ i ∉ s, (E v1) i = v1 i) := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _
        exact ⟨LinearEquiv.refl (ZMod 2) (Vec n),
          by change Equiv.Perm.sign (1 : Equiv.Perm (Vec n)) = 1; simp,
          fun _ _ => rfl, hv1k, by simp, fun _ _ => rfl⟩
      | insert a s has ih =>
        intro hknot
        have hak : a ≠ k := fun h => hknot (h ▸ Finset.mem_insert_self a s)
        have hks : k ∉ s := fun h => hknot (Finset.mem_insert_of_mem h)
        obtain ⟨E, hEsign, hEfix, hEk, hEs, hEout⟩ := ih hks
        rcases zmod2_eq_zero_or_one ((E v1) a) with ha0 | ha1
        · refine ⟨E, hEsign, hEfix, hEk, ?_, ?_⟩
          · intro i hi
            rcases Finset.mem_insert.mp hi with rfl | his
            · exact ha0
            · exact hEs i his
          · intro i hi
            exact hEout i (fun his => hi (Finset.mem_insert_of_mem his))
        · let T : Vec n ≃ₗ[ZMod 2] Vec n := transvectionLin hak
          refine ⟨E.trans T, ?_, ?_, ?_, ?_, ?_⟩
          · have : (E.trans T).toEquiv = T.toEquiv * E.toEquiv := rfl
            rw [this, map_mul, hEsign, mul_one]
            exact sign_transvectionPerm hn hak
          · intro j hjk
            simp only [LinearEquiv.trans_apply, hEfix j hjk]
            funext r
            by_cases hra : r = a
            · subst hra
              simp [T, transvectionLin, transvectionPerm, basisVec, Pi.single_apply, Ne.symm hjk]
            · simp [T, transvectionLin, transvectionPerm, hra]
          · simp only [LinearEquiv.trans_apply, T, transvectionLin, transvectionPerm,
                       LinearEquiv.coe_mk, Equiv.coe_fn_mk]
            simp [Ne.symm hak, hEk]
          · intro i hi
            simp only [LinearEquiv.trans_apply, T, transvectionLin, transvectionPerm,
                       LinearEquiv.coe_mk, Equiv.coe_fn_mk]
            rcases Finset.mem_insert.mp hi with rfl | his
            · simp [ha1, hEk]; decide
            · have hia : i ≠ a := fun h => has (h ▸ his)
              simp [hia, hEs i his]
          · intro i hi
            have hia : i ≠ a := fun h => hi (h ▸ Finset.mem_insert_self a s)
            have his : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
            simp only [LinearEquiv.trans_apply, T, transvectionLin, transvectionPerm,
                       LinearEquiv.coe_mk, Equiv.coe_fn_mk]
            simp [hia, hEout i his]
    obtain ⟨E, hEsign, hEfix, hEk, hEs, _⟩ := helim (Finset.univ.erase k) (by simp)
    refine ⟨P.trans (S.trans E), ?_, ?_⟩
    · have hmul : (P.trans (S.trans E)).toEquiv = E.toEquiv * S.toEquiv * P.toEquiv := by
        ext x; rfl
      rw [hmul, map_mul, map_mul, hEsign, hSsign, hPsign]; simp
    · intro i hi
      simp only [LinearEquiv.trans_apply]
      by_cases him : i.val < m
      · have hik : i ≠ k := fun h => by have := congrArg Fin.val h; simp [k] at this; omega
        rw [hPfix i him, hSfix i him, hEfix i hik]
      · have hik : i = k := Fin.ext (by simp [k]; omega)
        subst hik
        funext j
        by_cases hjk : j = k
        · subst hjk; simpa [v1, v, basisVec] using hEk
        · have hjmem : j ∈ Finset.univ.erase k := Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ _⟩
          simpa [v1, v, basisVec, Pi.single_apply, hjk] using hEs j hjmem

/-! ### Sum-mod-2 pairing lemma & Lemma 0.1(3) (Reed–Muller parity for quadratic functions) -/

theorem sum_vec_eq_zero_of_indep {n : ℕ} (g : Vec n → ZMod 2) (r : Fin n)
    (hind : ∀ x : Vec n, g (x + basisVec r) = g x) :
    ∑ x : Vec n, g x = 0 := by
  let S0 := Finset.univ.filter (fun x : Vec n => x r = 0)
  let S1 := Finset.univ.filter (fun x : Vec n => x r = 1)
  have hpart : (Finset.univ : Finset (Vec n)) = S0 ∪ S1 := by
    ext x
    simp only [S0, S1, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact zmod2_eq_zero_or_one (x r)
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_filter]
    intro x _ h0 h1; rw [h0] at h1; exact absurd h1 (by decide)
  rw [hpart, Finset.sum_union hdisj]
  have hbij : ∑ x ∈ S1, g x = ∑ x ∈ S0, g x := by
    refine Finset.sum_bij (fun x _ => x + basisVec r) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      simp [basisVec, hx]; decide
    · intro x₁ _ x₂ _ h
      have := congrArg (· + basisVec r) h
      simpa [vec_add_basisVec_self] using this
    · intro y hy
      refine ⟨y + basisVec r, ?_, vec_add_basisVec_self y r⟩
      simp only [S0, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      simp [basisVec, hy]
    · intro x _; exact (hind x).symm
  rw [hbij, zmod2_add_self]

theorem even_card_filter_eq_one_iff_sum_eq_zero {α : Type*} [Fintype α] [DecidableEq α]
    (g : α → ZMod 2) :
    Even (Finset.univ.filter (fun x : α => g x = 1)).card ↔ ∑ x : α, g x = 0 := by
  have hsum : (∑ x : α, g x) = ((Finset.univ.filter (fun x : α => g x = 1)).card : ZMod 2) := by
    have : ∀ x : α, g x = if g x = 1 then 1 else 0 := by
      intro x; rcases zmod2_eq_zero_or_one (g x) with h | h <;> simp [h]
    conv_lhs => rw [Finset.sum_congr rfl (fun x _ => this x)]
    rw [Finset.sum_boole]
  rw [hsum, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

/-- A Boolean function `g : Vec n → ZMod 2` is *quadratic* (algebraic degree `≤ 2`) if it can
be written as a constant plus linear terms plus pairwise products. -/
def IsQuad {n : ℕ} (g : Vec n → ZMod 2) : Prop :=
  ∃ (c : ZMod 2) (a : Fin n → ZMod 2) (b : Fin n → Fin n → ZMod 2),
    ∀ x : Vec n, g x = c + (∑ i : Fin n, a i * x i) +
      (∑ i : Fin n, ∑ j : Fin n, b i j * x i * x j)

/-- Lemma 0.1(3) for quadratic functions: if `m ≥ 3` and `IsQuad g`, then `∑ x, g x = 0`
(equivalently, `wt(g)` is even). -/
theorem sum_eq_zero_of_isQuad {m : ℕ} (hm : 3 ≤ m) {g : Vec m → ZMod 2} (hq : IsQuad g) :
    ∑ x : Vec m, g x = 0 := by
  obtain ⟨c, a, b, hg⟩ := hq
  simp_rw [hg, Finset.sum_add_distrib]
  have hc : (∑ _x : Vec m, c) = 0 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    have : 2 ∣ 2 ^ m := by
      simpa using Nat.pow_dvd_pow 2 (show 1 ≤ m by omega)
    obtain ⟨k, hk⟩ := this
    rw [hk, nsmul_eq_mul, Nat.cast_mul]
    have h20 : (2 : ZMod 2) = 0 := by decide
    simp [h20]
  have ha : (∑ x : Vec m, ∑ i : Fin m, a i * x i) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    obtain ⟨r, hri⟩ : ∃ r : Fin m, r ≠ i := by
      by_cases h0 : (⟨0, by omega⟩ : Fin m) = i
      · exact ⟨⟨1, by omega⟩, by intro h; rw [← h0] at h; exact absurd (congrArg Fin.val h) (by simp)⟩
      · exact ⟨⟨0, by omega⟩, h0⟩
    exact sum_vec_eq_zero_of_indep (fun x => a i * x i) r (fun x => by simp [basisVec, Ne.symm hri])
  have hb : (∑ x : Vec m, ∑ i : Fin m, ∑ j : Fin m, b i j * x i * x j) = 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro i _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    -- Pick `r : Fin m` distinct from both `i` and `j` (possible since `m ≥ 3`)
    have hlt : ({i, j} : Finset (Fin m)).card < (Finset.univ : Finset (Fin m)).card := by
      calc ({i, j} : Finset (Fin m)).card ≤ 2 := Finset.card_le_two
        _ < m := by omega
        _ = (Finset.univ : Finset (Fin m)).card := by simp
    obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    exact sum_vec_eq_zero_of_indep (fun x => b i j * x i * x j) r
      (fun x => by simp [basisVec, Pi.single_apply, Ne.symm hr.1, Ne.symm hr.2])
  rw [hc, ha, hb, add_zero, add_zero]

theorem even_wt_of_isQuad {m : ℕ} (hm : 3 ≤ m) {g : Vec m → ZMod 2} (hq : IsQuad g) :
    Even (Finset.univ.filter (fun x : Vec m => g x = 1)).card :=
  (even_card_filter_eq_one_iff_sum_eq_zero g).mpr (sum_eq_zero_of_isQuad hm hq)

end Formal.Proofs.ABSC
