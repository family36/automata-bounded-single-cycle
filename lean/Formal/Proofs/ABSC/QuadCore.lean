import Formal.Proofs.ABSC.Basic

/-!
# Quadratic Calculus, Dickson Balancedness Criterion, Lemma 0.2, Theorem A+, and Corollary A1

Formalizes §§2–3 of `proof_dirA_complete.md`:
* `bilin`, `rowVec`, `IsQuad` closure lemmas;
* `not_balanced_of_quad_ker_zero` (Dickson balancedness criterion via 5-line Walsh squaring);
* `isQuad_of_balanced_le3` and `classify_balanced_3var` (Lemma 0.2);
* `sign_eq_one_of_rank_le_one` (Theorem A+);
* `sign_eq_one_of_not_strictly_3reg` (Corollary A1).
-/

namespace Formal.Proofs.ABSC

open Finset

/-! ### Bilinear derivative & quadratic calculus over `ZMod 2` -/

def bilin {n : ℕ} (f : Vec n → ZMod 2) (v x : Vec n) : ZMod 2 :=
  f (x + v) + f x + f v + f 0

def rowVec {n : ℕ} (f : Vec n → ZMod 2) (k : Fin n) : Vec n :=
  fun j => bilin f (basisVec k) (basisVec j)

def dot {n : ℕ} (u v : Vec n) : ZMod 2 :=
  ∑ i : Fin n, u i * v i

theorem zmod2_mul_self (a : ZMod 2) : a * a = a := by fin_cases a <;> rfl

theorem bilin_symm {n : ℕ} (f : Vec n → ZMod 2) (u v : Vec n) :
    bilin f u v = bilin f v u := by
  simp only [bilin, add_comm u v]
  ring

theorem bilin_zero_right {n : ℕ} (f : Vec n → ZMod 2) (v : Vec n) :
    bilin f v 0 = 0 := by
  simp only [bilin, zero_add]
  have h1 := zmod2_add_self (f v)
  have h2 := zmod2_add_self (f 0)
  calc f v + f 0 + f v + f 0 = (f v + f v) + (f 0 + f 0) := by ring
    _ = 0 := by rw [h1, h2, add_zero]

theorem bilin_self {n : ℕ} (f : Vec n → ZMod 2) (v : Vec n) :
    bilin f v v = 0 := by
  have hv : v + v = 0 := by funext i; exact zmod2_add_self (v i)
  simp only [bilin, hv]
  have h1 := zmod2_add_self (f v)
  have h2 := zmod2_add_self (f 0)
  calc f 0 + f v + f v + f 0 = (f v + f v) + (f 0 + f 0) := by ring
    _ = 0 := by rw [h1, h2, add_zero]

theorem isQuad_bilin_formula {n : ℕ} {f : Vec n → ZMod 2}
    (c : ZMod 2) (a : Fin n → ZMod 2) (b : Fin n → Fin n → ZMod 2)
    (hf : ∀ x : Vec n, f x = c + (∑ i : Fin n, a i * x i) +
      (∑ i : Fin n, ∑ j : Fin n, b i j * x i * x j)) :
    ∀ u v : Vec n, bilin f u v =
      ∑ i : Fin n, ∑ j : Fin n, (b i j + b j i) * u i * v j := by
  intro u v
  simp only [bilin, hf, Pi.add_apply, Pi.zero_apply, mul_zero, sum_const_zero, add_zero]
  have h2 : ∀ z : ZMod 2, z + z = 0 := zmod2_add_self
  have hlin : (∑ i : Fin n, a i * (v i + u i)) + (∑ i : Fin n, a i * v i) + (∑ i : Fin n, a i * u i) = 0 := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_eq_zero; intro i _
    calc a i * (v i + u i) + a i * v i + a i * u i
        = (a i * v i + a i * v i) + (a i * u i + a i * u i) := by ring
      _ = 0 := by rw [h2, h2, add_zero]
  have hq :
      (∑ i : Fin n, ∑ j : Fin n, b i j * (v i + u i) * (v j + u j)) +
      (∑ i : Fin n, ∑ j : Fin n, b i j * v i * v j) +
      (∑ i : Fin n, ∑ j : Fin n, b i j * u i * u j) =
      ∑ i : Fin n, ∑ j : Fin n, (b i j + b j i) * u i * v j := by
    have hstep1 :
        (∑ i : Fin n, ∑ j : Fin n, b i j * (v i + u i) * (v j + u j)) +
        (∑ i : Fin n, ∑ j : Fin n, b i j * v i * v j) +
        (∑ i : Fin n, ∑ j : Fin n, b i j * u i * u j) =
        (∑ i : Fin n, ∑ j : Fin n, b i j * u i * v j) +
        (∑ i : Fin n, ∑ j : Fin n, b i j * v i * u j) := by
      simp_rw [← sum_add_distrib]
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      calc b i j * (v i + u i) * (v j + u j) + b i j * v i * v j + b i j * u i * u j
          = (b i j * v i * v j + b i j * v i * v j) + (b i j * u i * u j + b i j * u i * u j) +
            (b i j * u i * v j + b i j * v i * u j) := by ring
        _ = b i j * u i * v j + b i j * v i * u j := by rw [h2, h2, add_zero, zero_add]
    rw [hstep1]
    have hswap : (∑ i : Fin n, ∑ j : Fin n, b i j * v i * u j) =
        ∑ i : Fin n, ∑ j : Fin n, b j i * u i * v j := by
      rw [sum_comm]
      apply sum_congr rfl; intro i _
      apply sum_congr rfl; intro j _
      ring
    rw [hswap, ← sum_add_distrib]
    apply sum_congr rfl; intro i _
    rw [← sum_add_distrib]
    apply sum_congr rfl; intro j _
    ring
  calc (c + ∑ i, a i * (v i + u i) + ∑ i, ∑ j, b i j * (v i + u i) * (v j + u j)) +
       (c + ∑ i, a i * v i + ∑ i, ∑ j, b i j * v i * v j) +
       (c + ∑ i, a i * u i + ∑ i, ∑ j, b i j * u i * u j) + c
      = (c + c) + (c + c) +
        ((∑ i, a i * (v i + u i)) + (∑ i, a i * v i) + (∑ i, a i * u i)) +
        ((∑ i, ∑ j, b i j * (v i + u i) * (v j + u j)) +
         (∑ i, ∑ j, b i j * v i * v j) +
         (∑ i, ∑ j, b i j * u i * u j)) := by ring
    _ = ∑ i, ∑ j, (b i j + b j i) * u i * v j := by rw [h2, hlin, hq]; ring

theorem isQuad_bilin_add_right {n : ℕ} {f : Vec n → ZMod 2} (hf : IsQuad f) (u x y : Vec n) :
    bilin f u (x + y) = bilin f u x + bilin f u y := by
  obtain ⟨c, a, b, h⟩ := hf
  simp only [isQuad_bilin_formula c a b h, Pi.add_apply, mul_add, sum_add_distrib]

theorem isQuad_bilin_add_left {n : ℕ} {f : Vec n → ZMod 2} (hf : IsQuad f) (u v x : Vec n) :
    bilin f (u + v) x = bilin f u x + bilin f v x := by
  rw [bilin_symm f (u + v) x, isQuad_bilin_add_right hf, bilin_symm f x u, bilin_symm f x v]

theorem isQuad_bilin_smul_right {n : ℕ} {f : Vec n → ZMod 2} (_hf : IsQuad f) (u : Vec n)
    (r : ZMod 2) (x : Vec n) : bilin f u (r • x) = r * bilin f u x := by
  rcases zmod2_eq_zero_or_one r with rfl | rfl
  · simp [bilin_zero_right]
  · simp

theorem isQuad_bilin_eq_dot_rowVec {n : ℕ} {f : Vec n → ZMod 2} (hf : IsQuad f)
    (k : Fin n) (x : Vec n) :
    bilin f (basisVec k) x = dot (rowVec f k) x := by
  obtain ⟨c, a, b, h⟩ := hf
  have hfor := isQuad_bilin_formula c a b h
  simp only [dot, rowVec, hfor, basisVec, Pi.single_apply]
  have h1 : ∀ j : Fin n,
      (∑ i : Fin n, ∑ l : Fin n, (b i l + b l i) * (if i = k then (1 : ZMod 2) else 0) *
        (if l = j then (1 : ZMod 2) else 0)) = b k j + b j k := by
    intro j
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj; simp [hlj]
      · simp
    · intro i _ hik; apply Finset.sum_eq_zero; intro l _; simp [hik]
    · simp
  simp_rw [h1]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik; apply Finset.sum_eq_zero; intro j _; simp [hik]
  · simp

theorem isQuad_add {n : ℕ} {f g : Vec n → ZMod 2} (hf : IsQuad f) (hg : IsQuad g) :
    IsQuad (fun x => f x + g x) := by
  obtain ⟨c1, a1, b1, h1⟩ := hf
  obtain ⟨c2, a2, b2, h2⟩ := hg
  refine ⟨c1 + c2, fun i => a1 i + a2 i, fun i j => b1 i j + b2 i j, fun x => ?_⟩
  simp only [h1, h2, add_mul, sum_add_distrib]
  ring

theorem isQuad_const {n : ℕ} (c : ZMod 2) : IsQuad (fun _ : Vec n => c) :=
  ⟨c, 0, fun _ _ => 0, fun _ => by simp⟩

theorem isQuad_coord {n : ℕ} (i : Fin n) : IsQuad (fun x : Vec n => x i) :=
  ⟨0, Pi.single i 1, fun _ _ => 0, fun x => by
    simp only [zero_add, zero_mul, sum_const_zero, add_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro b _ hbi; simp [hbi]
    · simp⟩

theorem isQuad_mul_coord {n : ℕ} (i j : Fin n) : IsQuad (fun x : Vec n => x i * x j) :=
  ⟨0, 0, fun p q => if p = i ∧ q = j then 1 else 0, fun x => by
    simp only [zero_add, Pi.zero_apply, zero_mul, sum_const_zero]
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro q _ hqj; simp [hqj]
      · simp
    · intro p _ hpi; apply Finset.sum_eq_zero; intro q _; simp [hpi]
    · simp⟩

theorem isQuad_comp_linear {n m : ℕ} {f : Vec n → ZMod 2} (hf : IsQuad f)
    (L : Vec m →ₗ[ZMod 2] Vec n) : IsQuad (fun x => f (L x)) := by
  obtain ⟨c, a, b, h⟩ := hf
  -- Write `L x i = ∑ r, M i r * x r` where `M i r = L (basisVec r) i`
  let M : Fin n → Fin m → ZMod 2 := fun i r => L (basisVec r) i
  have hLx : ∀ x : Vec m, ∀ i : Fin n, L x i = ∑ r : Fin m, M i r * x r := by
    intro x i
    conv_lhs => rw [vec_eq_sum_basisVec x, map_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl; intro r _
    simp [M, mul_comm]
  refine ⟨c,
    fun r => ∑ i : Fin n, a i * M i r,
    fun r s => ∑ i : Fin n, ∑ j : Fin n, b i j * M i r * M j s,
    fun x => ?_⟩
  dsimp only
  rw [h (L x)]
  have h1 : (∑ i : Fin n, a i * L x i) = ∑ r : Fin m, (∑ i : Fin n, a i * M i r) * x r := by
    simp_rw [hLx, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro r _
    apply Finset.sum_congr rfl; intro i _; ring
  have h2 : (∑ i : Fin n, ∑ j : Fin n, b i j * L x i * L x j) =
      ∑ r : Fin m, ∑ s : Fin m, (∑ i : Fin n, ∑ j : Fin n, b i j * M i r * M j s) * x r * x s := by
    have hL : ∀ i j : Fin n, b i j * L x i * L x j =
        ∑ r : Fin m, ∑ s : Fin m, b i j * M i r * M j s * x r * x s := by
      intro i j
      rw [hLx x i, Finset.mul_sum, hLx x j, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro r _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro s _; ring
    have hR : ∀ r s : Fin m, (∑ i : Fin n, ∑ j : Fin n, b i j * M i r * M j s) * x r * x s =
        ∑ i : Fin n, ∑ j : Fin n, b i j * M i r * M j s * x r * x s := by
      intro r s
      rw [Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.sum_mul, Finset.sum_mul]
    simp_rw [hL, hR]
    -- Reorder `∑ i, ∑ j, ∑ r, ∑ s` to `∑ r, ∑ s, ∑ i, ∑ j`
    calc (∑ i : Fin n, ∑ j : Fin n, ∑ r : Fin m, ∑ s : Fin m, b i j * M i r * M j s * x r * x s)
        = ∑ i : Fin n, ∑ r : Fin m, ∑ j : Fin n, ∑ s : Fin m, b i j * M i r * M j s * x r * x s := by
            apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
      _ = ∑ r : Fin m, ∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin m, b i j * M i r * M j s * x r * x s :=
            Finset.sum_comm
      _ = ∑ r : Fin m, ∑ i : Fin n, ∑ s : Fin m, ∑ j : Fin n, b i j * M i r * M j s * x r * x s := by
            apply Finset.sum_congr rfl; intro r _
            apply Finset.sum_congr rfl; intro i _; exact Finset.sum_comm
      _ = ∑ r : Fin m, ∑ s : Fin m, ∑ i : Fin n, ∑ j : Fin n, b i j * M i r * M j s * x r * x s := by
            apply Finset.sum_congr rfl; intro r _; exact Finset.sum_comm
  rw [h1, h2]

/-! ### Balancedness & Dickson's Criterion (5-line Walsh Squaring Proof) -/

def Balanced {n : ℕ} (f : Vec n → ZMod 2) : Prop :=
  (Finset.univ.filter (fun x : Vec n => f x = 1)).card = 2 ^ (n - 1)

def chiInt (a : ZMod 2) : ℤ := if a = 1 then -1 else 1

theorem chiInt_add (a b : ZMod 2) : chiInt (a + b) = chiInt a * chiInt b := by
  fin_cases a <;> fin_cases b <;> rfl

theorem balanced_iff_sum_chiInt_eq_zero {n : ℕ} (hn : 1 ≤ n) (f : Vec n → ZMod 2) :
    Balanced f ↔ ∑ x : Vec n, chiInt (f x) = 0 := by
  let S1 := Finset.univ.filter (fun x : Vec n => f x = 1)
  let S0 := Finset.univ.filter (fun x : Vec n => f x = 0)
  have hpart : (Finset.univ : Finset (Vec n)) = S0 ∪ S1 := by
    ext x; simp only [S0, S1, mem_univ, mem_union, mem_filter, true_and, true_iff]
    exact zmod2_eq_zero_or_one (f x)
  have hdisj : Disjoint S0 S1 := by
    rw [disjoint_filter]; intro x _ h0 h1; rw [h0] at h1; exact absurd h1 (by decide)
  have hsum : (∑ x : Vec n, chiInt (f x)) = (S0.card : ℤ) - (S1.card : ℤ) := by
    rw [hpart, sum_union hdisj]
    have h0 : ∑ x ∈ S0, chiInt (f x) = (S0.card : ℤ) := by
      have : ∀ x ∈ S0, chiInt (f x) = 1 := fun x hx => by
        simp only [S0, mem_filter] at hx; simp [chiInt, hx.2]
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul, mul_one]
    have h1 : ∑ x ∈ S1, chiInt (f x) = -(S1.card : ℤ) := by
      have : ∀ x ∈ S1, chiInt (f x) = -1 := fun x hx => by
        simp only [S1, mem_filter] at hx; simp [chiInt, hx.2]
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul]; ring
    rw [h0, h1]; ring
  have htot : S0.card + S1.card = 2 ^ n := by
    rw [← card_union_of_disjoint hdisj, ← hpart, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have h2n : 2 ^ n = 2 * 2 ^ (n - 1) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ']
  rw [Balanced, hsum]
  constructor
  · intro hS1
    change S1.card = 2 ^ (n - 1) at hS1
    have hS0 : S0.card = 2 ^ (n - 1) := by omega
    rw [hS0, hS1]; ring
  · intro hz
    have hEq : S0.card = S1.card := by omega
    change S1.card = 2 ^ (n - 1)
    omega

/-- **Dickson Balancedness Criterion (5-line Walsh squaring)**:
If `g : Vec n → ZMod 2` is quadratic and `g w + g 0 = 0` for every `w` in the kernel of `bilin g`,
then `g` is NOT balanced. -/
theorem not_balanced_of_quad_ker_zero {n : ℕ} (hn : 1 ≤ n) {g : Vec n → ZMod 2}
    (hg : IsQuad g) (hker : ∀ w : Vec n, (∀ x : Vec n, bilin g w x = 0) → g w + g 0 = 0) :
    ¬ Balanced g := by
  rw [balanced_iff_sum_chiInt_eq_zero hn]
  intro hzero
  have hsq : (∑ x : Vec n, chiInt (g x)) ^ 2 =
      (2 ^ n : ℤ) * ((Finset.univ.filter (fun w : Vec n => ∀ x : Vec n, bilin g w x = 0)).card : ℤ) := by
    rw [sq, sum_mul_sum]
    -- Reindex `(x, y)` to `(x, w)` with `y = x + w`
    have hreidx : (∑ x : Vec n, ∑ y : Vec n, chiInt (g x) * chiInt (g y)) =
        ∑ w : Vec n, ∑ x : Vec n, chiInt (g (x + w) + g x) := by
      rw [sum_comm]
      -- First swap to sum over `x`, reindex `y = x + w`, then swap back!
      rw [sum_comm]
      trans (∑ x : Vec n, ∑ w : Vec n, chiInt (g (x + w) + g x))
      · apply sum_congr rfl; intro x _
        refine sum_bij (fun y _ => y + x) (fun _ _ => mem_univ _) ?_ ?_ ?_
        · intro y1 _ y2 _ h
          have := congrArg (· + x) h
          funext i
          have hi := congrFun this i
          simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero] at hi
          exact hi
        · intro w _
          refine ⟨x + w, mem_univ _, ?_⟩
          funext i; simp only [Pi.add_apply]
          calc x i + w i + x i = (x i + x i) + w i := by ring
            _ = w i := by rw [zmod2_add_self, zero_add]
        · intro y _
          have hy : x + (y + x) = y := by
            funext i; simp only [Pi.add_apply]
            calc x i + (y i + x i) = (x i + x i) + y i := by ring
              _ = y i := by rw [zmod2_add_self, zero_add]
          rw [hy, chiInt_add, mul_comm]
      · rw [sum_comm]
    rw [hreidx]
    -- For each `w`, `g (x + w) + g x = (g w + g 0) + bilin g w x`!
    have hterm : ∀ w : Vec n,
        (∑ x : Vec n, chiInt (g (x + w) + g x)) =
          if ∀ x : Vec n, bilin g w x = 0 then (2 ^ n : ℤ) else 0 := by
      intro w
      have hdecomp : ∀ x : Vec n, g (x + w) + g x = (g w + g 0) + bilin g w x := by
        intro x; simp only [bilin]
        have h1 := zmod2_add_self (g w)
        have h2 := zmod2_add_self (g 0)
        calc g (x + w) + g x = g (x + w) + g x + (g w + g w) + (g 0 + g 0) := by rw [h1, h2]; ring
          _ = (g w + g 0) + (g (x + w) + g x + g w + g 0) := by ring
      have hmul : ∀ x : Vec n, chiInt (g (x + w) + g x) = chiInt (g w + g 0) * chiInt (bilin g w x) :=
        fun x => by rw [hdecomp x, chiInt_add]
      simp_rw [hmul, ← mul_sum]
      split_ifs with hw
      · rw [hker w hw]
        have h1 : ∀ x : Vec n, chiInt (bilin g w x) = 1 := fun x => by simp [hw x, chiInt]
        rw [sum_congr rfl (fun x _ => h1 x), sum_const, card_univ, Fintype.card_fun, ZMod.card,
            Fintype.card_fin, nsmul_eq_mul, mul_one]
        simp only [chiInt, show (0 : ZMod 2) ≠ 1 by decide, ↓reduceIte, one_mul]
        norm_cast
      · push Not at hw
        obtain ⟨x0, hx0⟩ := hw
        have hx01 : bilin g w x0 = 1 := by
          rcases zmod2_eq_zero_or_one (bilin g w x0) with h | h; exact absurd h hx0; exact h
        -- Pairing `x` with `x + x0` negates the inner sum, so it is 0!
        have hneg : (∑ x : Vec n, chiInt (bilin g w x)) = -(∑ x : Vec n, chiInt (bilin g w x)) := by
          trans (∑ x : Vec n, chiInt (bilin g w (x + x0)))
          · refine sum_bij (fun x _ => x + x0) (fun _ _ => mem_univ _) ?_ ?_ ?_
            · intro x1 _ x2 _ h
              have := congrArg (· + x0) h
              funext i; have hi := congrFun this i
              simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero] at hi; exact hi
            · intro y _
              refine ⟨y + x0, mem_univ _, ?_⟩
              funext i; simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
            · intro x _
              congr 2; funext i; simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
          · have : ∀ x : Vec n, chiInt (bilin g w (x + x0)) = -chiInt (bilin g w x) := fun x => by
              rw [isQuad_bilin_add_right hg, chiInt_add, hx01]
              simp [chiInt]
            simp_rw [this, sum_neg_distrib]
        have hsum0 : (∑ x : Vec n, chiInt (bilin g w x)) = 0 := by omega
        rw [hsum0, mul_zero]
    simp_rw [hterm]
    rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
  rw [hzero] at hsq
  have h0_mem : (0 : Vec n) ∈ Finset.univ.filter (fun w : Vec n => ∀ x : Vec n, bilin g w x = 0) := by
    simp only [mem_filter, mem_univ, true_and]
    intro x; rw [bilin_symm, bilin_zero_right]
  have hpos : 0 < (Finset.univ.filter (fun w : Vec n => ∀ x : Vec n, bilin g w x = 0)).card :=
    Finset.card_pos.mpr ⟨0, h0_mem⟩
  have h2pos : (0 : ℤ) < (2 ^ n : ℤ) := by positivity
  nlinarith

/-! ### Essential Support, Balancedness of Permutations, and Lemma 0.2 -/

def DependsOnVec {n : ℕ} (f : Vec n → ZMod 2) (S : Finset (Fin n)) : Prop :=
  ∀ x y : Vec n, (∀ i ∈ S, x i = y i) → f x = f y

def EssDep {n : ℕ} (f : Vec n → ZMod 2) (k : Fin n) : Prop :=
  ∃ x : Vec n, f (x + basisVec k) ≠ f x

open Classical in
noncomputable def essSupport {n : ℕ} (f : Vec n → ZMod 2) : Finset (Fin n) :=
  Finset.univ.filter (fun k => EssDep f k)

theorem mem_essSupport {n : ℕ} (f : Vec n → ZMod 2) (k : Fin n) :
    k ∈ essSupport f ↔ EssDep f k := by
  simp [essSupport]

theorem essSupport_subset_of_dependsOnVec {n : ℕ} {f : Vec n → ZMod 2} {S : Finset (Fin n)}
    (hdep : DependsOnVec f S) : essSupport f ⊆ S := by
  intro k hk
  rw [mem_essSupport] at hk
  obtain ⟨x, hx⟩ := hk
  by_contra hkS
  apply hx
  apply hdep
  intro i hi
  have hik : i ≠ k := fun h => hkS (h ▸ hi)
  simp [basisVec, hik]

theorem dependsOnVec_essSupport {n : ℕ} (f : Vec n → ZMod 2) :
    DependsOnVec f (essSupport f) := by
  intro x y hxy
  suffices ∀ d : ℕ, ∀ x y : Vec n, (∀ i ∈ essSupport f, x i = y i) →
      (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card = d → f x = f y by
    exact this _ x y hxy rfl
  intro d
  induction d with
  | zero =>
    intro x y _ hcard
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hcard
    have hEq : x = y := by
      funext i; by_contra hne; exact hcard (Finset.mem_univ i) hne
    rw [hEq]
  | succ d ih =>
    intro x y hxy hcard
    have hne : (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨k, hk⟩ := hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hk_not : k ∉ essSupport f := fun h => hk (hxy k h)
    have hfk : f (x + basisVec k) = f x := by
      by_contra h
      exact hk_not ((mem_essSupport f k).mpr ⟨x, h⟩)
    rw [← hfk]
    apply ih (x + basisVec k) y
    · intro i hi
      have hik : i ≠ k := fun h => hk_not (h ▸ hi)
      simp [basisVec, hik, hxy i hi]
    · have hxk_eq : (x + basisVec k) k = y k := by
        simp only [Pi.add_apply, basisVec, Pi.single_eq_same]
        rcases zmod2_eq_zero_or_one (x k) with hx0 | hx0 <;>
        rcases zmod2_eq_zero_or_one (y k) with hy0 | hy0 <;> simp_all <;> decide
      have herase : Finset.univ.filter (fun i : Fin n => (x + basisVec k) i ≠ y i) =
          (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).erase k := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
        by_cases hik : i = k
        · subst hik; simp [hxk_eq]
        · simp [basisVec, hik]
      rw [herase, Finset.card_erase_of_mem (by simp [hk]), hcard]
      omega

theorem rowVec_eq_zero_of_not_mem_essSupport {n : ℕ} {f : Vec n → ZMod 2} {k : Fin n}
    (hk : k ∉ essSupport f) : rowVec f k = 0 := by
  have hno : ∀ x : Vec n, f (x + basisVec k) = f x := by
    intro x; by_contra h; exact hk ((mem_essSupport f k).mpr ⟨x, h⟩)
  funext j
  simp only [rowVec, bilin, Pi.zero_apply]
  have h0k : f (basisVec k) = f 0 := by simpa using hno 0
  rw [hno (basisVec j), h0k]
  have h1 := zmod2_add_self (f (basisVec j))
  have h2 := zmod2_add_self (f 0)
  calc f (basisVec j) + f (basisVec j) + f 0 + f 0
      = (f (basisVec j) + f (basisVec j)) + (f 0 + f 0) := by ring
    _ = 0 := by rw [h1, h2, add_zero]

theorem rowVec_apply_eq_zero_of_not_mem_essSupport {n : ℕ} {f : Vec n → ZMod 2} {k j : Fin n}
    (hk : k ∉ essSupport f) : rowVec f j k = 0 := by
  rw [rowVec, bilin_symm]
  exact congrFun (rowVec_eq_zero_of_not_mem_essSupport hk) j

theorem balanced_dot_of_ne_zero {n : ℕ} (hn : 1 ≤ n) {c : Vec n} (hc : c ≠ 0) :
    Balanced (fun x : Vec n => dot c x) := by
  rw [balanced_iff_sum_chiInt_eq_zero hn]
  have hex : ∃ k : Fin n, c k = 1 := by
    by_contra h; push Not at h
    apply hc; funext k
    rcases zmod2_eq_zero_or_one (c k) with h0 | h1; exact h0; exact absurd h1 (h k)
  obtain ⟨k, hk⟩ := hex
  have hneg : (∑ x : Vec n, chiInt (dot c x)) = -(∑ x : Vec n, chiInt (dot c x)) := by
    trans (∑ x : Vec n, chiInt (dot c (x + basisVec k)))
    · refine sum_bij (fun x _ => x + basisVec k) (fun _ _ => mem_univ _) ?_ ?_ ?_
      · intro x1 _ x2 _ h
        have := congrArg (· + basisVec k) h
        funext i; have hi := congrFun this i
        simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero] at hi; exact hi
      · intro y _; refine ⟨y + basisVec k, mem_univ _, ?_⟩
        funext i; simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
      · intro x _; congr 2; funext i; simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
    · have hstep : ∀ x : Vec n, chiInt (dot c (x + basisVec k)) = -chiInt (dot c x) := by
        intro x
        have hdot : dot c (x + basisVec k) = dot c x + 1 := by
          simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]
          congr 1
          rw [Finset.sum_eq_single k]
          · simp [basisVec, hk]
          · intro i _ hik; simp [basisVec, hik]
          · simp
        rw [hdot, chiInt_add]; simp [chiInt]
      simp_rw [hstep, sum_neg_distrib]
  omega

theorem balanced_comp_perm {n : ℕ} {f : Vec n → ZMod 2} (hbal : Balanced f)
    (F : Equiv.Perm (Vec n)) : Balanced (fun x => f (F x)) := by
  rw [Balanced] at hbal ⊢
  rw [← hbal]
  refine Finset.card_bij (fun x _ => F x) ?_ ?_ ?_
  · intro x hx; simpa using hx
  · intro x1 _ x2 _ h; exact F.injective h
  · intro y hy; exact ⟨F.symm y, by simpa using hy, by simp⟩

theorem balanced_dot_of_perm {n : ℕ} (hn : 1 ≤ n) (F : Equiv.Perm (Vec n))
    {c : Vec n} (hc : c ≠ 0) : Balanced (fun x => dot c (F x)) :=
  balanced_comp_perm (balanced_dot_of_ne_zero hn hc) F

theorem balanced_coord_of_perm {n : ℕ} (hn : 1 ≤ n) (F : Equiv.Perm (Vec n)) (i : Fin n) :
    Balanced (fun x => F x i) := by
  have hne : basisVec i ≠ (0 : Vec n) := by
    intro h; have := congrFun h i; simp [basisVec] at this
  have h := balanced_dot_of_perm hn F hne
  have heq : (fun x => dot (basisVec i) (F x)) = fun x => F x i := by
    funext x; simp only [dot]
    rw [Finset.sum_eq_single i]
    · simp [basisVec]
    · intro j _ hji; simp [basisVec, hji]
    · simp
  rwa [heq] at h

theorem balanced_add_coord_of_perm {n : ℕ} (hn : 1 ≤ n) (F : Equiv.Perm (Vec n))
    {i j : Fin n} (hij : i ≠ j) : Balanced (fun x => F x i + F x j) := by
  have hne : basisVec i + basisVec j ≠ (0 : Vec n) := by
    intro h; have := congrFun h i; simp [basisVec, hij] at this
  have h := balanced_dot_of_perm hn F hne
  have heq : (fun x => dot (basisVec i + basisVec j) (F x)) = fun x => F x i + F x j := by
    funext x; simp only [dot, Pi.add_apply, add_mul, sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp [basisVec]
      · intro b _ hbi; simp [basisVec, hbi]
      · simp
    · rw [Finset.sum_eq_single j]
      · simp [basisVec]
      · intro b _ hbj; simp [basisVec, hbj]
      · simp
  rwa [heq] at h

/-! ### Exact 3-variable ANF & Lemma 0.2 -/

private theorem vec3_anf (g : Vec 3 → ZMod 2) (v : Vec 3) :
    g v =
      g 0 +
      (g (basisVec 0) + g 0) * v 0 +
      (g (basisVec 1) + g 0) * v 1 +
      (g (basisVec 2) + g 0) * v 2 +
      (g (basisVec 0 + basisVec 1) + g (basisVec 0) + g (basisVec 1) + g 0) * v 0 * v 1 +
      (g (basisVec 0 + basisVec 2) + g (basisVec 0) + g (basisVec 2) + g 0) * v 0 * v 2 +
      (g (basisVec 1 + basisVec 2) + g (basisVec 1) + g (basisVec 2) + g 0) * v 1 * v 2 +
      (∑ u : Vec 3, g u) * v 0 * v 1 * v 2 := by
  -- Express `∑ u : Vec 3, g u` explicitly as the sum of the 8 values of `g`
  let e0 : Vec 3 := basisVec 0
  let e1 : Vec 3 := basisVec 1
  let e2 : Vec 3 := basisVec 2
  have hv_eq : v = v 0 • e0 + v 1 • e1 + v 2 • e2 := by
    funext i; fin_cases i <;> simp [e0, e1, e2, basisVec]
  have hsum8 : (∑ u : Vec 3, g u) =
      g 0 + g e0 + g e1 + g e2 + g (e0 + e1) + g (e0 + e2) + g (e1 + e2) + g (e0 + e1 + e2) := by
    have huniv : (Finset.univ : Finset (Vec 3)) =
        {0, e0, e1, e2, e0 + e1, e0 + e2, e1 + e2, e0 + e1 + e2} := by
      ext u; simp only [mem_univ, mem_insert, mem_singleton, true_iff]
      have hu : u = u 0 • e0 + u 1 • e1 + u 2 • e2 := by
        funext i; fin_cases i <;> simp [e0, e1, e2, basisVec]
      rcases zmod2_eq_zero_or_one (u 0) with h0 | h0 <;>
      rcases zmod2_eq_zero_or_one (u 1) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (u 2) with h2 | h2
      · left; rw [hu, h0, h1, h2]; simp
      · right; right; right; left; rw [hu, h0, h1, h2]; simp
      · right; right; left; rw [hu, h0, h1, h2]; simp
      · right; right; right; right; right; right; left; rw [hu, h0, h1, h2]; simp
      · right; left; rw [hu, h0, h1, h2]; simp
      · right; right; right; right; right; left; rw [hu, h0, h1, h2]; simp
      · right; right; right; right; left; rw [hu, h0, h1, h2]; simp
      · right; right; right; right; right; right; right; rw [hu, h0, h1, h2]; simp
    have hpw : ∀ (a b : Vec 3), a ≠ b → True := fun _ _ _ => trivial
    rw [huniv]
    -- Use `Finset.sum_insert` with decidable distinctness on `Vec 3`
    have hd : ∀ (a b : Vec 3), (a 0 ≠ b 0 ∨ a 1 ≠ b 1 ∨ a 2 ≠ b 2) → a ≠ b := by
      intro a b h hab; subst hab; rcases h with h | h | h <;> exact h rfl
    have h01 : (0 : Vec 3) ∉ ({e0, e1, e2, e0 + e1, e0 + e2, e1 + e2, e0 + e1 + e2} : Finset (Vec 3)) := by decide
    have h02 : e0 ∉ ({e1, e2, e0 + e1, e0 + e2, e1 + e2, e0 + e1 + e2} : Finset (Vec 3)) := by decide
    have h03 : e1 ∉ ({e2, e0 + e1, e0 + e2, e1 + e2, e0 + e1 + e2} : Finset (Vec 3)) := by decide
    have h04 : e2 ∉ ({e0 + e1, e0 + e2, e1 + e2, e0 + e1 + e2} : Finset (Vec 3)) := by decide
    have h05 : e0 + e1 ∉ ({e0 + e2, e1 + e2, e0 + e1 + e2} : Finset (Vec 3)) := by decide
    have h06 : e0 + e2 ∉ ({e1 + e2, e0 + e1 + e2} : Finset (Vec 3)) := by decide
    have h07 : e1 + e2 ∉ ({e0 + e1 + e2} : Finset (Vec 3)) := by decide
    rw [sum_insert h01, sum_insert h02, sum_insert h03, sum_insert h04,
        sum_insert h05, sum_insert h06, sum_insert h07, sum_singleton]
    ring
  have h2 : ∀ z : ZMod 2, z + z = 0 := zmod2_add_self
  rcases zmod2_eq_zero_or_one (v 0) with h0 | h0 <;>
  rcases zmod2_eq_zero_or_one (v 1) with h1 | h1 <;>
  rcases zmod2_eq_zero_or_one (v 2) with h2v | h2v
  · have hv0 : v = 0 := by rw [hv_eq, h0, h1, h2v]; simp
    rw [h0, h1, h2v, hv0]; simp
  · have hv0 : v = e2 := by rw [hv_eq, h0, h1, h2v]; simp
    rw [h0, h1, h2v, hv0]; simp only [mul_zero, zero_mul, mul_one, add_zero, zero_add]
    calc g e2 = g e2 + (g 0 + g 0) := by rw [h2, add_zero]
      _ = g 0 + (g e2 + g 0) := by ring
  · have hv0 : v = e1 := by rw [hv_eq, h0, h1, h2v]; simp
    rw [h0, h1, h2v, hv0]; simp only [mul_zero, zero_mul, mul_one, add_zero, zero_add]
    calc g e1 = g e1 + (g 0 + g 0) := by rw [h2, add_zero]
      _ = g 0 + (g e1 + g 0) := by ring
  · have hv0 : v = e1 + e2 := by rw [hv_eq, h0, h1, h2v]; simp
    rw [h0, h1, h2v, hv0]; simp only [mul_zero, zero_mul, mul_one, add_zero, zero_add]
    calc g (e1 + e2) = g (e1 + e2) + (g e1 + g e1) + (g e2 + g e2) + ((g 0 + g 0) + (g 0 + g 0)) := by
          simp [h2]
      _ = g 0 + (g e1 + g 0) + (g e2 + g 0) + (g (e1 + e2) + g e1 + g e2 + g 0) := by ring
  · have hv0 : v = e0 := by rw [hv_eq, h0, h1, h2v]; simp
    rw [h0, h1, h2v, hv0]; simp only [mul_zero, zero_mul, mul_one, add_zero, zero_add]
    calc g e0 = g e0 + (g 0 + g 0) := by rw [h2, add_zero]
      _ = g 0 + (g e0 + g 0) := by ring
  · have hv0 : v = e0 + e2 := by rw [hv_eq, h0, h1, h2v]; simp
    rw [h0, h1, h2v, hv0]; simp only [mul_zero, zero_mul, mul_one, add_zero, zero_add]
    calc g (e0 + e2) = g (e0 + e2) + (g e0 + g e0) + (g e2 + g e2) + ((g 0 + g 0) + (g 0 + g 0)) := by
          simp [h2]
      _ = g 0 + (g e0 + g 0) + (g e2 + g 0) + (g (e0 + e2) + g e0 + g e2 + g 0) := by ring
  · have hv0 : v = e0 + e1 := by rw [hv_eq, h0, h1, h2v]; simp
    rw [h0, h1, h2v, hv0]; simp only [mul_zero, zero_mul, mul_one, add_zero, zero_add]
    calc g (e0 + e1) = g (e0 + e1) + (g e0 + g e0) + (g e1 + g e1) + ((g 0 + g 0) + (g 0 + g 0)) := by
          simp [h2]
      _ = g 0 + (g e0 + g 0) + (g e1 + g 0) + (g (e0 + e1) + g e0 + g e1 + g 0) := by ring
  · have hv0 : v = e0 + e1 + e2 := by rw [hv_eq, h0, h1, h2v]; simp
    rw [h0, h1, h2v, hv0, hsum8]; simp only [mul_one]
    calc g (e0 + e1 + e2)
        = g (e0 + e1 + e2) + ((g 0 + g 0) + (g 0 + g 0)) + ((g 0 + g 0) + (g 0 + g 0)) +
          ((g e0 + g e0) + (g e0 + g e0)) + ((g e1 + g e1) + (g e1 + g e1)) +
          ((g e2 + g e2) + (g e2 + g e2)) + (g (e0 + e1) + g (e0 + e1)) +
          (g (e0 + e2) + g (e0 + e2)) + (g (e1 + e2) + g (e1 + e2)) := by simp [h2]
      _ = g 0 + (g e0 + g 0) + (g e1 + g 0) + (g e2 + g 0) +
          (g (e0 + e1) + g e0 + g e1 + g 0) +
          (g (e0 + e2) + g e0 + g e2 + g 0) +
          (g (e1 + e2) + g e1 + g e2 + g 0) +
          (g 0 + g e0 + g e1 + g e2 + g (e0 + e1) + g (e0 + e2) + g (e1 + e2) + g (e0 + e1 + e2)) := by ring

theorem isQuad_of_balanced_vec3 (g : Vec 3 → ZMod 2) (hbal : Balanced g) : IsQuad g := by
  have hsum0 : (∑ u : Vec 3, g u) = 0 := by
    rw [← even_card_filter_eq_one_iff_sum_eq_zero]
    rw [Balanced] at hbal
    rw [hbal]
    exact ⟨2, by norm_num⟩
  refine ⟨g 0,
    fun i => if i = 0 then g (basisVec 0) + g 0
      else if i = 1 then g (basisVec 1) + g 0
      else g (basisVec 2) + g 0,
    fun i j =>
      if i = 0 ∧ j = 1 then g (basisVec 0 + basisVec 1) + g (basisVec 0) + g (basisVec 1) + g 0
      else if i = 0 ∧ j = 2 then g (basisVec 0 + basisVec 2) + g (basisVec 0) + g (basisVec 2) + g 0
      else if i = 1 ∧ j = 2 then g (basisVec 1 + basisVec 2) + g (basisVec 1) + g (basisVec 2) + g 0
      else 0,
    fun v => ?_⟩
  rw [vec3_anf g v, hsum0]
  simp only [Fin.sum_univ_three, zero_mul, add_zero,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    and_self, and_false, false_and, ↓reduceIte, zero_add]
  ring

theorem exists_triple_covering {n : ℕ} (hn : 3 ≤ n) (S : Finset (Fin n)) (hS : S.card ≤ 3) :
    ∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ S ⊆ {a, b, c} := by
  suffices ∀ k : ℕ, ∀ T : Finset (Fin n), T.card + k = 3 → ∃ U : Finset (Fin n), U.card = 3 ∧ T ⊆ U by
    obtain ⟨U, hU3, hSU⟩ := this (3 - S.card) S (by omega)
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hU3
    exact ⟨a, b, c, hab, hac, hbc, hSU⟩
  intro k
  induction k with
  | zero => intro T hT; exact ⟨T, by omega, Subset.rfl⟩
  | succ k ih =>
    intro T hT
    have hlt : T.card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨x, _, hxT⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    obtain ⟨U, hU3, hTU⟩ := ih (insert x T) (by rw [Finset.card_insert_of_notMem hxT]; omega)
    exact ⟨U, hU3, Subset.trans (Finset.subset_insert x T) hTU⟩

/-- **Lemma 0.2 (Part 1)**: Any balanced Boolean function on `Vec n` (`n ≥ 3`) depending on at most 3
variables is quadratic (`IsQuad`). -/
theorem isQuad_of_balanced_le3 {n : ℕ} (hn : 3 ≤ n) {f : Vec n → ZMod 2}
    (hbal : Balanced f) {S : Finset (Fin n)} (hS : S.card ≤ 3) (hdep : DependsOnVec f S) :
    IsQuad f := by
  obtain ⟨a, b, c, hab, hac, hbc, hSsub⟩ := exists_triple_covering hn S hS
  let proj : Vec n →ₗ[ZMod 2] Vec 3 :=
    { toFun := fun x => ![x a, x b, x c]
      map_add' := fun x y => by funext i; fin_cases i <;> simp
      map_smul' := fun r x => by funext i; fin_cases i <;> simp }
  let emb : Vec 3 → Vec n := fun v => v 0 • basisVec a + v 1 • basisVec b + v 2 • basisVec c
  let g : Vec 3 → ZMod 2 := fun v => f (emb v)
  have hcomp : ∀ x : Vec n, f x = g (proj x) := by
    intro x
    apply hdep
    intro i hi
    have hi' := hSsub hi
    simp only [mem_insert, mem_singleton] at hi'
    rcases hi' with rfl | rfl | rfl
    · simp [emb, proj, basisVec, hab, hac]
    · simp [emb, proj, basisVec, hab.symm, hbc]
    · simp [emb, proj, basisVec, hac.symm, hbc.symm]
  have hbal_g : Balanced g := by
    rw [balanced_iff_sum_chiInt_eq_zero (by omega)] at hbal ⊢
    -- Compute `∑ x : Vec n, chiInt (f x)` by fibers of `proj`; each fiber has size `2^(n - 3)`!
    let rest : Finset (Fin n) := Finset.univ \ {a, b, c}
    let eSplit : Vec n ≃ Vec 3 × (rest → ZMod 2) :=
      { toFun := fun x => (proj x, fun r => x r.1)
        invFun := fun p i =>
          if i = a then p.1 0
          else if i = b then p.1 1
          else if i = c then p.1 2
          else if hi : i ∈ rest then p.2 ⟨i, hi⟩ else 0
        left_inv := fun x => by
          funext i
          by_cases hia : i = a
          · subst hia; simp [proj]
          · by_cases hib : i = b
            · subst hib; simp [proj, hia]
            · by_cases hic : i = c
              · subst hic; simp [proj, hia, hib]
              · have hr : i ∈ rest := by simp [rest, hia, hib, hic]
                simp [hia, hib, hic, hr]
        right_inv := fun ⟨v, w⟩ => by
          ext i
          · fin_cases i
            · simp [proj]
            · simp [proj, hab.symm]
            · simp [proj, hac.symm, hbc.symm]
          · obtain ⟨r, hr⟩ := i
            have hnot : r ≠ a ∧ r ≠ b ∧ r ≠ c := by simpa [rest] using hr
            simp [hnot.1, hnot.2.1, hnot.2.2, hr] }
    have hsum_eq : (∑ x : Vec n, chiInt (f x)) =
        (Fintype.card (rest → ZMod 2) : ℤ) * (∑ v : Vec 3, chiInt (g v)) := by
      have h1 : (∑ x : Vec n, chiInt (f x)) = ∑ p : Vec 3 × (rest → ZMod 2), chiInt (g p.1) := by
        refine Fintype.sum_equiv eSplit _ _ (fun x => ?_)
        rw [hcomp x]; rfl
      rw [h1, Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    rw [hsum_eq] at hbal
    have hcard_pos : (0 : ℤ) < (Fintype.card (rest → ZMod 2) : ℤ) := by
      have : 0 < Fintype.card (rest → ZMod 2) := Fintype.card_pos
      exact_mod_cast this
    rcases mul_eq_zero.mp hbal with h0 | h0
    · linarith
    · exact h0
  have hqg : IsQuad g := isQuad_of_balanced_vec3 g hbal_g
  have hqf := isQuad_comp_linear hqg proj
  have hfun : (fun x => g (proj x)) = f := funext (fun x => (hcomp x).symm)
  rwa [hfun] at hqf

/-- The 4 types of balanced 3-variable Boolean functions depending essentially on `{a, b, c}`. -/
inductive FuncType3 (n : ℕ) (f : Vec n → ZMod 2) (a b c : Fin n) : Prop where
  | lin3
      (hrow : ∀ k : Fin n, rowVec f k = 0)
      (hlin : ∀ k ∈ ({a, b, c} : Finset (Fin n)), ∀ x : Vec n, f (x + basisVec k) = f x + 1)
  | typeI (linVar q1 q2 : Fin n)
      (hperm : ({linVar, q1, q2} : Finset (Fin n)) = {a, b, c})
      (hdist : linVar ≠ q1 ∧ linVar ≠ q2 ∧ q1 ≠ q2)
      (hrow_lin : rowVec f linVar = 0)
      (hrow_q1 : rowVec f q1 = basisVec q2)
      (hrow_q2 : rowVec f q2 = basisVec q1)
      (hrow_out : ∀ r : Fin n, r ∉ ({a, b, c} : Finset (Fin n)) → rowVec f r = 0)
      (hderiv : ∀ x : Vec n, f (x + basisVec linVar) = f x + 1)
      (hform : ∃ α β γ : ZMod 2, ∀ x : Vec n, f x = x linVar + (x q1 + α) * (x q2 + β) + γ)
  | mux (center l1 l2 : Fin n)
      (hperm : ({center, l1, l2} : Finset (Fin n)) = {a, b, c})
      (hdist : center ≠ l1 ∧ center ≠ l2 ∧ l1 ≠ l2)
      (hrow_c : rowVec f center = basisVec l1 + basisVec l2)
      (hrow_l1 : rowVec f l1 = basisVec center)
      (hrow_l2 : rowVec f l2 = basisVec center)
      (hrow_out : ∀ r : Fin n, r ∉ ({a, b, c} : Finset (Fin n)) → rowVec f r = 0)
      (hderiv : ∀ x : Vec n, f (x + (basisVec l1 + basisVec l2)) = f x + 1)
  | maj
      (hrow_a : rowVec f a = basisVec b + basisVec c)
      (hrow_b : rowVec f b = basisVec a + basisVec c)
      (hrow_c : rowVec f c = basisVec a + basisVec b)
      (hrow_out : ∀ r : Fin n, r ∉ ({a, b, c} : Finset (Fin n)) → rowVec f r = 0)
      (hderiv : ∀ x : Vec n, f (x + (basisVec a + basisVec b + basisVec c)) = f x + 1)

/-- **Lemma 0.2 (Part 2)**: Complete 4-type classification of balanced Boolean functions with
essential support `{a, b, c}` (`a, b, c` distinct). -/
theorem classify_balanced_3var {n : ℕ} (hn : 3 ≤ n) {f : Vec n → ZMod 2}
    (hbal : Balanced f) {a b c : Fin n} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hess : essSupport f = {a, b, c}) :
    FuncType3 n f a b c := by
  have hdep : DependsOnVec f {a, b, c} := hess ▸ dependsOnVec_essSupport f
  have hquad : IsQuad f := isQuad_of_balanced_le3 hn hbal (by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
        Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]) hdep
  -- Pull back to explicit quadratic formula on `x a, x b, x c`
  let c0 := f 0
  let ea : Vec n := basisVec a
  let eb : Vec n := basisVec b
  let ec : Vec n := basisVec c
  let la := f ea + c0
  let lb := f eb + c0
  let lc := f ec + c0
  let qab := bilin f ea eb
  let qac := bilin f ea ec
  let qbc := bilin f eb ec
  -- Prove exact formula `f x = c0 + la*xa + lb*xb + lc*xc + qab*xa*xb + qac*xa*xc + qbc*xb*xc`
  have hform_f : ∀ x : Vec n,
      f x = c0 + la * x a + lb * x b + lc * x c +
        qab * x a * x b + qac * x a * x c + qbc * x b * x c := by
    intro x
    have hx_eq : f x = f (x a • ea + x b • eb + x c • ec) := by
      apply hdep; intro i hi
      simp only [mem_insert, mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · simp [ea, eb, ec, basisVec, hab, hac]
      · simp [ea, eb, ec, basisVec, hab.symm, hbc]
      · simp [ea, eb, ec, basisVec, hac.symm, hbc.symm]
    rw [hx_eq]
    have hbil : ∀ u v : Vec n, f (u + v) = f u + f v + c0 + bilin f u v := by
      intro u v; simp only [bilin, c0]
      have h1 := zmod2_add_self (f u); have h2 := zmod2_add_self (f v); have h3 := zmod2_add_self (f 0)
      calc f (u + v) = f (v + u) + (f v + f v) + (f u + f u) + (f 0 + f 0) := by
            rw [add_comm u v, h1, h2, h3]; ring
        _ = f u + f v + f 0 + (f (v + u) + f v + f u + f 0) := by ring
    have hbil_sm : ∀ (r s : ZMod 2) (u v : Vec n), bilin f (r • u) (s • v) = r * s * bilin f u v := by
      intro r s u v
      rw [isQuad_bilin_smul_right hquad, bilin_symm, isQuad_bilin_smul_right hquad, bilin_symm]; ring
    rw [hbil (x a • ea + x b • eb) (x c • ec), hbil (x a • ea) (x b • eb),
        isQuad_bilin_add_left hquad, hbil_sm, hbil_sm, hbil_sm]
    have hsm : ∀ (r : ZMod 2) (e : Vec n), f (r • e) = c0 + (f e + c0) * r := by
      intro r e; rcases zmod2_eq_zero_or_one r with rfl | rfl
      · simp [c0]
      · simp only [one_smul, mul_one]
        have h2 := zmod2_add_self c0
        calc f e = f e + (c0 + c0) := by rw [h2, add_zero]
          _ = c0 + (f e + c0) := by ring
    rw [hsm (x a) ea, hsm (x b) eb, hsm (x c) ec]
    have h2 := zmod2_add_self c0
    simp only [la, lb, lc, qab, qac, qbc]
    calc (c0 + (f ea + c0) * x a) + (c0 + (f eb + c0) * x b) + c0 + x a * x b * bilin f ea eb +
          (c0 + (f ec + c0) * x c) + c0 +
          (x a * x c * bilin f ea ec + x b * x c * bilin f eb ec)
        = c0 + ((c0 + c0) + (c0 + c0)) + (f ea + c0) * x a + (f eb + c0) * x b + (f ec + c0) * x c +
          bilin f ea eb * x a * x b + bilin f ea ec * x a * x c + bilin f eb ec * x b * x c := by ring
      _ = c0 + (f ea + c0) * x a + (f eb + c0) * x b + (f ec + c0) * x c +
          bilin f ea eb * x a * x b + bilin f ea ec * x a * x c + bilin f eb ec * x b * x c := by
          rw [h2, add_zero, add_zero]
  -- Helper: compute `rowVec f k` in terms of `qab, qac, qbc`
  have hrow_out : ∀ r : Fin n, r ∉ ({a, b, c} : Finset (Fin n)) → rowVec f r = 0 := by
    intro r hr; exact rowVec_eq_zero_of_not_mem_essSupport (hess ▸ hr)
  have hrow_a : rowVec f a = qab • eb + qac • ec := by
    funext j
    by_cases hja : j = a
    · subst hja; simp [rowVec, bilin_self, eb, ec, basisVec, hab, hac]
    · by_cases hjb : j = b
      · subst hjb; simp [rowVec, qab, ea, eb, ec, basisVec, hbc.symm]
      · by_cases hjc : j = c
        · subst hjc; simp [rowVec, qac, ea, eb, ec, basisVec, hbc]
        · have hjout : j ∉ essSupport f := by rw [hess]; simp [hja, hjb, hjc]
          rw [rowVec_apply_eq_zero_of_not_mem_essSupport hjout]
          simp [eb, ec, basisVec, hjb, hjc]
  have hrow_b : rowVec f b = qab • ea + qbc • ec := by
    funext j
    by_cases hja : j = a
    · subst hja; simp [rowVec, bilin_symm, qab, ea, eb, ec, basisVec, hac]
    · by_cases hjb : j = b
      · subst hjb; simp [rowVec, bilin_self, ea, ec, basisVec, hab.symm, hbc]
      · by_cases hjc : j = c
        · subst hjc; simp [rowVec, qbc, ea, eb, ec, basisVec, hac.symm]
        · have hjout : j ∉ essSupport f := by rw [hess]; simp [hja, hjb, hjc]
          rw [rowVec_apply_eq_zero_of_not_mem_essSupport hjout]
          simp [ea, ec, basisVec, hja, hjc]
  have hrow_c : rowVec f c = qac • ea + qbc • eb := by
    funext j
    by_cases hja : j = a
    · subst hja; simp [rowVec, bilin_symm, qac, ea, eb, ec, basisVec, hab]
    · by_cases hjb : j = b
      · subst hjb; simp [rowVec, bilin_symm, qbc, ea, eb, ec, basisVec, hab.symm]
      · by_cases hjc : j = c
        · subst hjc; simp [rowVec, bilin_self, ea, eb, basisVec, hac.symm, hbc.symm]
        · have hjout : j ∉ essSupport f := by rw [hess]; simp [hja, hjb, hjc]
          rw [rowVec_apply_eq_zero_of_not_mem_essSupport hjout]
          simp [ea, eb, basisVec, hja, hjb]
  -- Helper: compute `f (x + u) + f x` for any `u`
  have hEss_a : EssDep f a := (mem_essSupport f a).mp (by rw [hess]; simp)
  have hEss_b : EssDep f b := (mem_essSupport f b).mp (by rw [hess]; simp)
  have hEss_c : EssDep f c := (mem_essSupport f c).mp (by rw [hess]; simp)
  have h2 : ∀ z : ZMod 2, z + z = 0 := zmod2_add_self
  -- Helper for `bilin f w x` directly from `hform_f`
  have hbil_w : ∀ w x : Vec n, bilin f w x =
      qab * (w a * x b + w b * x a) + qac * (w a * x c + w c * x a) + qbc * (w b * x c + w c * x b) := by
    intro w x
    simp only [bilin, hform_f, Pi.add_apply, Pi.zero_apply, mul_zero, add_zero]
    calc (c0 + la * (x a + w a) + lb * (x b + w b) + lc * (x c + w c) +
            qab * (x a + w a) * (x b + w b) + qac * (x a + w a) * (x c + w c) +
            qbc * (x b + w b) * (x c + w c)) +
          (c0 + la * x a + lb * x b + lc * x c + qab * x a * x b + qac * x a * x c + qbc * x b * x c) +
          (c0 + la * w a + lb * w b + lc * w c + qab * w a * w b + qac * w a * w c + qbc * w b * w c) + c0
        = ((c0 + c0) + (c0 + c0)) +
          (la * x a + la * x a) + (la * w a + la * w a) +
          (lb * x b + lb * x b) + (lb * w b + lb * w b) +
          (lc * x c + lc * x c) + (lc * w c + lc * w c) +
          (qab * x a * x b + qab * x a * x b) + (qab * w a * w b + qab * w a * w b) +
          (qac * x a * x c + qac * x a * x c) + (qac * w a * w c + qac * w a * w c) +
          (qbc * x b * x c + qbc * x b * x c) + (qbc * w b * w c + qbc * w b * w c) +
          (qab * (w a * x b + w b * x a) + qac * (w a * x c + w c * x a) + qbc * (w b * x c + w c * x b)) := by ring
      _ = qab * (w a * x b + w b * x a) + qac * (w a * x c + w c * x a) + qbc * (w b * x c + w c * x b) := by
          simp [h2]
  -- Case split on the 8 values of `(qab, qac, qbc)`!
  rcases zmod2_eq_zero_or_one qab with hqab | hqab <;>
  rcases zmod2_eq_zero_or_one qac with hqac | hqac <;>
  rcases zmod2_eq_zero_or_one qbc with hqbc | hqbc
  · -- (0, 0, 0): Lin3
    have hla : la = 1 := by
      rcases zmod2_eq_zero_or_one la with h | h; swap; exact h
      exfalso; obtain ⟨x, hx⟩ := hEss_a; apply hx
      simp [hform_f, h, hqab, hqac, hqbc, basisVec, hab.symm, hac.symm]
    have hlb : lb = 1 := by
      rcases zmod2_eq_zero_or_one lb with h | h; swap; exact h
      exfalso; obtain ⟨x, hx⟩ := hEss_b; apply hx
      simp [hform_f, h, hqab, hqac, hqbc, basisVec, hab, hbc.symm]
    have hlc : lc = 1 := by
      rcases zmod2_eq_zero_or_one lc with h | h; swap; exact h
      exfalso; obtain ⟨x, hx⟩ := hEss_c; apply hx
      simp [hform_f, h, hqab, hqac, hqbc, basisVec, hac, hbc]
    refine FuncType3.lin3 ?_ ?_
    · intro k
      by_cases hka : k = a
      · subst hka; simp [hrow_a, hqab, hqac]
      · by_cases hkb : k = b
        · subst hkb; simp [hrow_b, hqab, hqbc]
        · by_cases hkc : k = c
          · subst hkc; simp [hrow_c, hqac, hqbc]
          · exact hrow_out k (by simp [hka, hkb, hkc])
    · intro k hk x
      simp only [mem_insert, mem_singleton] at hk
      rcases hk with rfl | rfl | rfl
      · simp [hform_f, hla, hqab, hqac, hqbc, basisVec, hab.symm, hac.symm]; ring
      · simp [hform_f, hlb, hqab, hqac, hqbc, basisVec, hab, hbc.symm]; ring
      · simp [hform_f, hlc, hqab, hqac, hqbc, basisVec, hac, hbc]; ring
  · -- (0, 0, 1): TypeI (linVar = a, q1 = b, q2 = c)
    have hla : la = 1 := by
      rcases zmod2_eq_zero_or_one la with h | h; swap; exact h
      exfalso; obtain ⟨x, hx⟩ := hEss_a; apply hx
      simp [hform_f, h, hqab, hqac, hqbc, basisVec, hab.symm, hac.symm]
    refine FuncType3.typeI a b c rfl ⟨hab, hac, hbc⟩
      (by simp [hrow_a, hqab, hqac]) (by simp [hrow_b, hqab, hqbc, ec])
      (by simp [hrow_c, hqac, hqbc, eb]) hrow_out ?_ ?_
    · intro x; simp [hform_f, hla, hqab, hqac, hqbc, basisVec, hab.symm, hac.symm]; ring
    · refine ⟨lc, lb, c0 + lc * lb, fun x => ?_⟩
      rw [hform_f x, hla, hqab, hqac, hqbc]
      have hll := h2 (lc * lb)
      calc c0 + 1 * x a + lb * x b + lc * x c + 0 * x a * x b + 0 * x a * x c + 1 * x b * x c
          = c0 + (lc * lb + lc * lb) + x a + lb * x b + lc * x c + x b * x c := by rw [hll]; ring
        _ = x a + (x b + lc) * (x c + lb) + (c0 + lc * lb) := by ring
  · -- (0, 1, 0): TypeI (linVar = b, q1 = a, q2 = c)
    have hlb : lb = 1 := by
      rcases zmod2_eq_zero_or_one lb with h | h; swap; exact h
      exfalso; obtain ⟨x, hx⟩ := hEss_b; apply hx
      simp [hform_f, h, hqab, hqac, hqbc, basisVec, hab, hbc.symm]
    refine FuncType3.typeI b a c (by ext i; simp; tauto) ⟨hab.symm, hbc, hac⟩
      (by simp [hrow_b, hqab, hqbc]) (by simp [hrow_a, hqab, hqac, ec])
      (by simp [hrow_c, hqac, hqbc, ea]) hrow_out ?_ ?_
    · intro x; simp [hform_f, hlb, hqab, hqac, hqbc, basisVec, hab, hbc.symm]; ring
    · refine ⟨lc, la, c0 + lc * la, fun x => ?_⟩
      rw [hform_f x, hlb, hqab, hqac, hqbc]
      have hll := h2 (lc * la)
      calc c0 + la * x a + 1 * x b + lc * x c + 0 * x a * x b + 1 * x a * x c + 0 * x b * x c
          = c0 + (lc * la + lc * la) + x b + la * x a + lc * x c + x a * x c := by rw [hll]; ring
        _ = x b + (x a + lc) * (x c + la) + (c0 + lc * la) := by ring
  · -- (0, 1, 1): MUX (center = c, leaves = a, b)
    have hlab : la + lb = 1 := by
      rcases zmod2_eq_zero_or_one (la + lb) with h | h; swap; exact h
      exfalso
      apply not_balanced_of_quad_ker_zero (by omega) hquad _ hbal
      intro w hw
      have hwa : w c = 0 := by
        have := hw ea; rw [hbil_w, hqab, hqac, hqbc] at this
        simpa [ea, basisVec, hab, hac] using this
      have hwb : w a = w b := by
        have := hw ec; rw [hbil_w, hqab, hqac, hqbc] at this
        simp only [ec, basisVec, Pi.single_eq_same, Pi.single_eq_of_ne hac, Pi.single_eq_of_ne hbc,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at this
        rcases zmod2_eq_zero_or_one (w a) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (w b) with h2' | h2' <;> simp_all
      rw [hform_f w, hform_f 0, hwa, hwb, hqab, hqac, hqbc]
      simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero]
      calc c0 + la * w b + lb * w b + c0 = (c0 + c0) + (la + lb) * w b := by ring
        _ = 0 := by rw [h2, h]; ring
    refine FuncType3.mux c a b (by ext i; simp; tauto) ⟨hac.symm, hbc.symm, hab⟩
      (by simp [hrow_c, hqac, hqbc, ea, eb]) (by simp [hrow_a, hqab, hqac, ec])
      (by simp [hrow_b, hqab, hqbc, ec]) hrow_out ?_
    intro x
    simp only [hform_f, Pi.add_apply, basisVec, Pi.single_eq_same,
      Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hab.symm,
      Pi.single_eq_of_ne hac.symm, Pi.single_eq_of_ne hbc.symm,
      hqab, hqac, hqbc, zero_mul, mul_zero, add_zero, zero_add, one_mul]
    have hxc := h2 (x c)
    calc c0 + la * (x a + 1) + lb * (x b + 1) + lc * x c + (x a + 1) * x c + (x b + 1) * x c
        = (c0 + la * x a + lb * x b + lc * x c + x a * x c + x b * x c) + (la + lb) + (x c + x c) := by ring
      _ = (c0 + la * x a + lb * x b + lc * x c + x a * x c + x b * x c) + 1 := by rw [hlab, hxc, add_zero]
  · -- (1, 0, 0): TypeI (linVar = c, q1 = a, q2 = b)
    have hlc : lc = 1 := by
      rcases zmod2_eq_zero_or_one lc with h | h; swap; exact h
      exfalso; obtain ⟨x, hx⟩ := hEss_c; apply hx
      simp [hform_f, h, hqab, hqac, hqbc, basisVec, hac, hbc]
    refine FuncType3.typeI c a b (by ext i; simp; tauto) ⟨hac.symm, hbc.symm, hab⟩
      (by simp [hrow_c, hqac, hqbc]) (by simp [hrow_a, hqab, hqac, eb])
      (by simp [hrow_b, hqab, hqbc, ea]) hrow_out ?_ ?_
    · intro x; simp [hform_f, hlc, hqab, hqac, hqbc, basisVec, hac, hbc]; ring
    · refine ⟨lb, la, c0 + lb * la, fun x => ?_⟩
      rw [hform_f x, hlc, hqab, hqac, hqbc]
      have hll := h2 (lb * la)
      calc c0 + la * x a + lb * x b + 1 * x c + 1 * x a * x b + 0 * x a * x c + 0 * x b * x c
          = c0 + (lb * la + lb * la) + x c + la * x a + lb * x b + x a * x b := by rw [hll]; ring
        _ = x c + (x a + lb) * (x b + la) + (c0 + lb * la) := by ring
  · -- (1, 0, 1): MUX (center = b, leaves = a, c)
    have hlac : la + lc = 1 := by
      rcases zmod2_eq_zero_or_one (la + lc) with h | h; swap; exact h
      exfalso
      apply not_balanced_of_quad_ker_zero (by omega) hquad _ hbal
      intro w hw
      have hwb : w b = 0 := by
        have := hw ea; rw [hbil_w, hqab, hqac, hqbc] at this
        simpa [ea, basisVec, hab, hac] using this
      have hwa : w a = w c := by
        have := hw eb; rw [hbil_w, hqab, hqac, hqbc] at this
        simp only [eb, basisVec, Pi.single_eq_same, Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hbc.symm,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at this
        rcases zmod2_eq_zero_or_one (w a) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (w c) with h2' | h2' <;> simp_all
      rw [hform_f w, hform_f 0, hwb, hwa, hqab, hqac, hqbc]
      simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero]
      calc c0 + la * w c + lc * w c + c0 = (c0 + c0) + (la + lc) * w c := by ring
        _ = 0 := by rw [h2, h]; ring
    refine FuncType3.mux b a c (by ext i; simp; tauto) ⟨hab.symm, hbc, hac⟩
      (by simp [hrow_b, hqab, hqbc, ea, ec]) (by simp [hrow_a, hqab, hqac, eb])
      (by simp [hrow_c, hqac, hqbc, eb]) hrow_out ?_
    intro x
    simp only [hform_f, Pi.add_apply, basisVec, Pi.single_eq_same,
      Pi.single_eq_of_ne hab.symm, Pi.single_eq_of_ne hac,
      Pi.single_eq_of_ne hac.symm, Pi.single_eq_of_ne hbc,
      hqab, hqac, hqbc, zero_mul, mul_zero, add_zero, zero_add, one_mul]
    have hxb := h2 (x b)
    calc c0 + la * (x a + 1) + lb * x b + lc * (x c + 1) + (x a + 1) * x b + x b * (x c + 1)
        = (c0 + la * x a + lb * x b + lc * x c + x a * x b + x b * x c) + (la + lc) + (x b + x b) := by ring
      _ = (c0 + la * x a + lb * x b + lc * x c + x a * x b + x b * x c) + 1 := by rw [hlac, hxb, add_zero]
  · -- (1, 1, 0): MUX (center = a, leaves = b, c)
    have hlbc : lb + lc = 1 := by
      rcases zmod2_eq_zero_or_one (lb + lc) with h | h; swap; exact h
      exfalso
      apply not_balanced_of_quad_ker_zero (by omega) hquad _ hbal
      intro w hw
      have hwa : w a = 0 := by
        have := hw eb; rw [hbil_w, hqab, hqac, hqbc] at this
        simpa [eb, basisVec, hab.symm, hbc] using this
      have hwb : w b = w c := by
        have := hw ea; rw [hbil_w, hqab, hqac, hqbc] at this
        simp only [ea, basisVec, Pi.single_eq_same, Pi.single_eq_of_ne hab.symm, Pi.single_eq_of_ne hac.symm,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at this
        rcases zmod2_eq_zero_or_one (w b) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (w c) with h2' | h2' <;> simp_all
      rw [hform_f w, hform_f 0, hwa, hwb, hqab, hqac, hqbc]
      simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero]
      calc c0 + lb * w c + lc * w c + c0 = (c0 + c0) + (lb + lc) * w c := by ring
        _ = 0 := by rw [h2, h]; ring
    refine FuncType3.mux a b c rfl ⟨hab, hac, hbc⟩
      (by simp [hrow_a, hqab, hqac, eb, ec]) (by simp [hrow_b, hqab, hqbc, ea])
      (by simp [hrow_c, hqac, hqbc, ea]) hrow_out ?_
    intro x
    simp only [hform_f, Pi.add_apply, basisVec, Pi.single_eq_same,
      Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hac,
      Pi.single_eq_of_ne hbc, Pi.single_eq_of_ne hbc.symm,
      hqab, hqac, hqbc, zero_mul, mul_zero, add_zero, zero_add, one_mul]
    have hxa := h2 (x a)
    calc c0 + la * x a + lb * (x b + 1) + lc * (x c + 1) + x a * (x b + 1) + x a * (x c + 1)
        = (c0 + la * x a + lb * x b + lc * x c + x a * x b + x a * x c) + (lb + lc) + (x a + x a) := by ring
      _ = (c0 + la * x a + lb * x b + lc * x c + x a * x b + x a * x c) + 1 := by rw [hlbc, hxa, add_zero]
  · -- (1, 1, 1): Maj
    have hsum_l : la + lb + lc = 0 := by
      rcases zmod2_eq_zero_or_one (la + lb + lc) with h | h; exact h
      exfalso
      apply not_balanced_of_quad_ker_zero (by omega) hquad _ hbal
      intro w hw
      have hwab : w b = w c := by
        have := hw ea; rw [hbil_w, hqab, hqac, hqbc] at this
        simp only [ea, basisVec, Pi.single_eq_same, Pi.single_eq_of_ne hab.symm, Pi.single_eq_of_ne hac.symm,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at this
        rcases zmod2_eq_zero_or_one (w b) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (w c) with h2' | h2' <;> simp_all
      have hwac : w a = w c := by
        have := hw eb; rw [hbil_w, hqab, hqac, hqbc] at this
        simp only [eb, basisVec, Pi.single_eq_same, Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hbc.symm,
          mul_zero, zero_mul, add_zero, zero_add, mul_one, one_mul] at this
        rcases zmod2_eq_zero_or_one (w a) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (w c) with h2' | h2' <;> simp_all
      rw [hform_f w, hform_f 0, hwac, hwab, hqab, hqac, hqbc]
      simp only [Pi.zero_apply, mul_zero, zero_mul, add_zero, one_mul]
      have hmul := zmod2_mul_self (w c)
      calc c0 + la * w c + lb * w c + lc * w c + w c * w c + w c * w c + w c * w c + c0
          = (c0 + c0) + (la + lb + lc + 1) * w c + (w c * w c + w c * w c) := by
              rw [hmul]; ring
        _ = 0 := by
              rw [h2 c0, h, show (1 : ZMod 2) + 1 = 0 by decide, zero_mul, h2 (w c * w c), zero_add, add_zero]
    refine FuncType3.maj
      (by simp [hrow_a, hqab, hqac, eb, ec]) (by simp [hrow_b, hqab, hqbc, ea, ec])
      (by simp [hrow_c, hqac, hqbc, ea, eb]) hrow_out ?_
    intro x
    simp only [hform_f, Pi.add_apply, basisVec, Pi.single_eq_same,
      Pi.single_eq_of_ne hab, Pi.single_eq_of_ne hab.symm,
      Pi.single_eq_of_ne hac, Pi.single_eq_of_ne hac.symm,
      Pi.single_eq_of_ne hbc, Pi.single_eq_of_ne hbc.symm,
      hqab, hqac, hqbc, zero_mul, mul_zero, add_zero, zero_add, one_mul]
    have hxa := h2 (x a); have hxb := h2 (x b); have hxc := h2 (x c)
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    calc c0 + la * (x a + 1) + lb * (x b + 1) + lc * (x c + 1) +
          (x a + 1) * (x b + 1) + (x a + 1) * (x c + 1) + (x b + 1) * (x c + 1)
        = (c0 + la * x a + lb * x b + lc * x c + x a * x b + x a * x c + x b * x c) +
          (la + lb + lc) + (x a + x a) + (x b + x b) + (x c + x c) + (1 + 1) + 1 := by ring
      _ = (c0 + la * x a + lb * x b + lc * x c + x a * x b + x a * x c + x b * x c) + 1 := by
          rw [hsum_l, hxa, hxb, hxc, h11]; ring

/-! ### Elementary `GL_n(F_2)` Basis-Mapping Helpers -/

/-- For any nonzero `v : Vec (m + 1)`, there is an invertible linear map `M` with `M e_0 = v`. -/
theorem exists_linearEquiv_map_basis0 {m : ℕ} {v : Vec (m + 1)} (hv : v ≠ 0) :
    ∃ M : Vec (m + 1) ≃ₗ[ZMod 2] Vec (m + 1), M (basisVec 0) = v := by
  have hex : ∃ i0 : Fin (m + 1), v i0 = 1 := by
    by_contra h; push Not at h; apply hv; funext i
    rcases zmod2_eq_zero_or_one (v i) with h0 | h1; exact h0; exact absurd h1 (h i)
  obtain ⟨i0, hi0⟩ := hex
  let sw : Vec (m + 1) ≃ₗ[ZMod 2] Vec (m + 1) := coordSwapLin 0 i0
  let v' : Vec (m + 1) := sw v
  have hv'0 : v' 0 = 1 := by simp [v', sw, coordSwapLin, Equiv.swap_apply_left, hi0]
  let d : Vec (m + 1) := v' + basisVec 0
  have hd0 : d 0 = 0 := by simp [d, hv'0, basisVec]; decide
  let S : Vec (m + 1) ≃ₗ[ZMod 2] Vec (m + 1) :=
    { toFun := fun x => x + x 0 • d
      invFun := fun x => x + x 0 • d
      map_add' := fun x y => by funext i; simp [add_mul]; ring
      map_smul' := fun r x => by funext i; simp [mul_add]; ring
      left_inv := fun x => by
        funext i
        have h0 : (x + x 0 • d) 0 = x 0 := by simp [hd0]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0]
        calc x i + x 0 * d i + x 0 * d i = x i + (x 0 * d i + x 0 * d i) := by ring
          _ = x i := by rw [zmod2_add_self, add_zero]
      right_inv := fun x => by
        funext i
        have h0 : (x + x 0 • d) 0 = x 0 := by simp [hd0]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h0]
        calc x i + x 0 * d i + x 0 * d i = x i + (x 0 * d i + x 0 * d i) := by ring
          _ = x i := by rw [zmod2_add_self, add_zero] }
  refine ⟨S.trans sw.symm, ?_⟩
  have hS0 : S (basisVec 0) = v' := by
    funext i
    have hb0 : (basisVec (n := m + 1) 0) 0 = 1 := by simp [basisVec]
    change basisVec 0 i + (basisVec 0 0) * (v' i + basisVec 0 i) = v' i
    rw [hb0, one_mul]
    calc basisVec 0 i + (v' i + basisVec 0 i)
        = v' i + (basisVec 0 i + basisVec 0 i) := by ring
      _ = v' i := by rw [zmod2_add_self, add_zero]
  simp [hS0, v']

/-- For linearly independent `u, w : Vec (m + 2)` (`u ≠ 0`, `w ≠ 0`, `w ≠ u`), there is an
invertible linear map `L` with `L u = e_0` and `L w = e_1`. -/
theorem exists_linearEquiv_map_basis01 {m : ℕ} {u w : Vec (m + 2)}
    (hu : u ≠ 0) (hw : w ≠ 0) (hwu : w ≠ u) :
    ∃ L : Vec (m + 2) ≃ₗ[ZMod 2] Vec (m + 2), L u = basisVec 0 ∧ L w = basisVec 1 := by
  obtain ⟨L1inv, hL1inv⟩ := exists_linearEquiv_map_basis0 hu
  let L1 : Vec (m + 2) ≃ₗ[ZMod 2] Vec (m + 2) := L1inv.symm
  have hL1u : L1 u = basisVec 0 := by simp [L1, ← hL1inv]
  let w1 : Vec (m + 2) := L1 w
  have hw1_ne0 : w1 ≠ 0 := by intro h; exact hw (L1.injective (by simp [w1, h]))
  have hw1_neu : w1 ≠ basisVec 0 := by intro h; exact hwu (L1.injective (h.trans hL1u.symm))
  have hex : ∃ j : Fin (m + 2), j ≠ 0 ∧ w1 j = 1 := by
    by_contra h; push Not at h
    have hrest : ∀ j : Fin (m + 2), j ≠ 0 → w1 j = 0 := by
      intro j hj; rcases zmod2_eq_zero_or_one (w1 j) with h0 | h1; exact h0; exact absurd h1 (h j hj)
    rcases zmod2_eq_zero_or_one (w1 0) with h0 | h1
    · apply hw1_ne0; funext j
      by_cases hj : j = 0
      · subst hj; exact h0
      · exact hrest j hj
    · apply hw1_neu; funext j
      by_cases hj : j = 0
      · subst hj; simp [h1, basisVec]
      · simp [hrest j hj, basisVec, hj]
  obtain ⟨j, hj0, hw1j⟩ := hex
  let sw : Vec (m + 2) ≃ₗ[ZMod 2] Vec (m + 2) := coordSwapLin 1 j
  have hsw0 : sw (basisVec 0) = basisVec 0 := by
    have h01 : (0 : Fin (m + 2)) ≠ 1 := Fin.zero_ne_one
    have hswap0 : Equiv.swap (1 : Fin (m + 2)) j 0 = 0 := Equiv.swap_apply_of_ne_of_ne h01 hj0.symm
    funext i
    change (basisVec 0) (Equiv.swap (1 : Fin (m + 2)) j i) = basisVec 0 i
    by_cases hi : i = 0
    · subst hi; rw [hswap0]
    · have hne : Equiv.swap (1 : Fin (m + 2)) j i ≠ 0 := by
        intro h; exact hi ((Equiv.swap (1 : Fin (m + 2)) j).injective (h.trans hswap0.symm))
      simp [basisVec, Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hne]
  let w2 : Vec (m + 2) := sw w1
  have hw2_1 : w2 1 = 1 := by simp [w2, sw, coordSwapLin, Equiv.swap_apply_left, hw1j]
  let d : Vec (m + 2) := w2 + basisVec 1
  have hd1 : d 1 = 0 := by simp [d, hw2_1, basisVec]; decide
  let S : Vec (m + 2) ≃ₗ[ZMod 2] Vec (m + 2) :=
    { toFun := fun x => x + x 1 • d
      invFun := fun x => x + x 1 • d
      map_add' := fun x y => by funext i; simp [add_mul]; ring
      map_smul' := fun r x => by funext i; simp [mul_add]; ring
      left_inv := fun x => by
        funext i; have h1 : (x + x 1 • d) 1 = x 1 := by simp [hd1]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1]
        calc x i + x 1 * d i + x 1 * d i = x i + (x 1 * d i + x 1 * d i) := by ring
          _ = x i := by rw [zmod2_add_self, add_zero]
      right_inv := fun x => by
        funext i; have h1 : (x + x 1 • d) 1 = x 1 := by simp [hd1]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1]
        calc x i + x 1 * d i + x 1 * d i = x i + (x 1 * d i + x 1 * d i) := by ring
          _ = x i := by rw [zmod2_add_self, add_zero] }
  refine ⟨L1.trans (sw.trans S), ?_, ?_⟩
  · simp only [LinearEquiv.trans_apply, hL1u, hsw0]
    funext i; simp [S, basisVec, Ne.symm (Fin.zero_ne_one (n := m + 2))]
  · simp only [LinearEquiv.trans_apply]
    change S w2 = basisVec 1
    funext i; simp only [S, d, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, hw2_1, one_mul]
    calc w2 i + (w2 i + basisVec 1 i) = (w2 i + w2 i) + basisVec 1 i := by ring
      _ = basisVec 1 i := by rw [zmod2_add_self, zero_add]

/-! ### Theorem A+ (Rank-≤ 1 Differential Parity Theorem) & Corollary A1 -/

theorem isQuad_comp_linear_out {n : ℕ} {F : Vec n → Vec n}
    (hquad : ∀ i : Fin n, IsQuad (fun x => F x i))
    (L : Vec n →ₗ[ZMod 2] Vec n) (i : Fin n) :
    IsQuad (fun x => L (F x) i) := by
  have hL : ∀ y : Vec n, L y i = ∑ j : Fin n, L (basisVec j) i * y j := by
    intro y
    conv_lhs => rw [vec_eq_sum_basisVec y, map_sum, Finset.sum_apply]
    apply Finset.sum_congr rfl; intro j _; simp [mul_comm]
  have heq : (fun x => L (F x) i) = fun x => ∑ j : Fin n, L (basisVec j) i * F x j :=
    funext (fun x => hL (F x))
  rw [heq]
  suffices ∀ s : Finset (Fin n), IsQuad (fun x => ∑ j ∈ s, L (basisVec j) i * F x j) from this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using isQuad_const (n := n) 0
  | insert j s hjs ih =>
    have hterm : IsQuad (fun x => L (basisVec j) i * F x j) := by
      rcases zmod2_eq_zero_or_one (L (basisVec j) i) with h | h
      · simpa [h] using isQuad_const (n := n) 0
      · simpa [h] using hquad j
    have hadd := isQuad_add hterm ih
    convert hadd using 1
    funext x; rw [Finset.sum_insert hjs]

/-- **Theorem A+**: For `n ≥ 4`, any quadratic bijection `F` on `Vec n` admitting a nonzero
`v` with `rank(B_F(v, ·)) ≤ 1` is an **even** permutation (`sign F = 1`). -/
theorem sign_eq_one_of_rank_le_one {n : ℕ} (hn : 4 ≤ n)
    (F : Equiv.Perm (Vec n))
    (hquad : ∀ i : Fin n, IsQuad (fun x => F x i))
    (v : Vec n) (hv : v ≠ 0)
    (w : Vec n) (μ : Vec n → ZMod 2)
    (hrank : ∀ x : Vec n, ∀ i : Fin n, bilin (fun y => F y i) v x = μ x * w i) :
    Equiv.Perm.sign F = 1 := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ m' =>
      -- Now `n = m' + 2` with `2 ≤ m'`, so `m := m' + 1 ≥ 3` and `m + 1 = m' + 2 ≥ 4`!
      let u : Vec (m' + 2) := fun i => F v i + F 0 i
      have hu_ne : u ≠ 0 := by
        intro h
        have hEq : F v = F 0 := by
          funext i; have hi := congrFun h i; simp only [u, Pi.zero_apply] at hi
          rcases zmod2_eq_zero_or_one (F v i) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (F 0 i) with h2 | h2 <;> simp_all
        exact hv (F.injective hEq)
      have hdiff : ∀ x : Vec (m' + 2), ∀ i : Fin (m' + 2),
          F (x + v) i + F x i = u i + μ x * w i := by
        intro x i
        have hb := hrank x i
        simp only [bilin] at hb
        have h1 := zmod2_add_self (F v i)
        have h2 := zmod2_add_self (F 0 i)
        calc F (x + v) i + F x i
            = (F v i + F 0 i) + (F (x + v) i + F x i + F v i + F 0 i) := by
                rw [show (F v i + F 0 i) + (F (x + v) i + F x i + F v i + F 0 i) =
                  F (x + v) i + F x i + (F v i + F v i) + (F 0 i + F 0 i) by ring, h1, h2]; ring
          _ = u i + μ x * w i := by rw [hb]
      have hne_u : ∀ x : Vec (m' + 2), μ x • w ≠ u := by
        intro x hEq
        have hFx : F (x + v) = F x := by
          funext i
          have hd := hdiff x i
          have hi := congrFun hEq i
          simp only [Pi.smul_apply, smul_eq_mul] at hi
          rw [hi, zmod2_add_self] at hd
          rcases zmod2_eq_zero_or_one (F (x + v) i) with h1 | h1 <;>
          rcases zmod2_eq_zero_or_one (F x i) with h2 | h2 <;> simp_all
        have := F.injective hFx
        have h0 := congrFun this
        apply hv; funext i; have hi := h0 i; simp only [Pi.add_apply] at hi
        rcases zmod2_eq_zero_or_one (x i) with h1 | h1 <;>
        rcases zmod2_eq_zero_or_one (v i) with h2 | h2 <;> simp_all
      obtain ⟨M, hM0⟩ := exists_linearEquiv_map_basis0 hv
      -- Build `L` with `L u = basisVec 0` and `∀ x, L (μ x • w) ∈ span {basisVec 1}`
      have hL_ex : ∃ L : Vec (m' + 2) ≃ₗ[ZMod 2] Vec (m' + 2),
          L u = basisVec 0 ∧ ∃ c1 : ZMod 2, ∀ x : Vec (m' + 2), L (μ x • w) = (c1 * μ x) • basisVec 1 := by
        by_cases hw0 : w = 0
        · obtain ⟨Linv, hLinv⟩ := exists_linearEquiv_map_basis0 hu_ne
          refine ⟨Linv.symm, by simp [← hLinv], 0, fun x => by simp [hw0]⟩
        · by_cases hwu : w = u
          · obtain ⟨Linv, hLinv⟩ := exists_linearEquiv_map_basis0 hu_ne
            refine ⟨Linv.symm, by simp [← hLinv], 0, fun x => ?_⟩
            have hμ0 : μ x = 0 := by
              rcases zmod2_eq_zero_or_one (μ x) with h | h; exact h
              exfalso; exact hne_u x (by simp [h, hwu])
            simp [hμ0]
          · obtain ⟨L, hLu, hLw⟩ := exists_linearEquiv_map_basis01 hu_ne hw0 hwu
            exact ⟨L, hLu, 1, fun x => by simp [map_smul, hLw]⟩
      obtain ⟨L, hLu, c1, hLw⟩ := hL_ex
      -- Define `F' := L ∘ F ∘ M`
      let F' : Equiv.Perm (Vec (m' + 2)) := M.toEquiv.trans (F.trans L.toEquiv)
      have hF'_apply : ∀ x, F' x = L (F (M x)) := fun _ => rfl
      have hsignF' : Equiv.Perm.sign F' = Equiv.Perm.sign F := by
        have hF'_mul : F' = L.toEquiv * (F * M.toEquiv) := by
          ext x; simp [F', Equiv.Perm.mul_apply]
        rw [hF'_mul, map_mul, map_mul,
            sign_linearEquiv_vec (by omega) L, sign_linearEquiv_vec (by omega) M, one_mul, mul_one]
      rw [← hsignF']
      have hquadF' : ∀ i : Fin (m' + 2), IsQuad (fun x => F' x i) := by
        intro i
        have h1 : IsQuad (fun y => L (F y) i) := isQuad_comp_linear_out hquad L.toLinearMap i
        exact isQuad_comp_linear h1 M.toLinearMap
      -- Compute `F' (x + e_0) + F' x = e_0 + ℓ0 x • e_1`
      let ℓ0 : Vec (m' + 2) → ZMod 2 := fun x => c1 * μ (M x)
      have hF'_diff : ∀ x : Vec (m' + 2),
          F' (x + basisVec 0) + F' x = basisVec 0 + ℓ0 x • basisVec 1 := by
        intro x
        have h1 : F (M (x + basisVec 0)) + F (M x) = u + μ (M x) • w := by
          rw [map_add, hM0]; funext i; exact hdiff (M x) i
        have h2 := congrArg L h1
        rw [map_add L, map_add L, hLu, hLw (M x)] at h2
        exact h2
      let g : Vec (m' + 1) → ZMod 2 := fun x' => F' (Fin.cons 0 x') 0
      let ℓ : Vec (m' + 1) → ZMod 2 := fun x' => ℓ0 (Fin.cons 0 x')
      have hquad_g : IsQuad g := by
        let cons0L : Vec (m' + 1) →ₗ[ZMod 2] Vec (m' + 2) :=
          { toFun := fun x' => Fin.cons 0 x'
            map_add' := fun x' y' => by funext i; refine Fin.cases (by simp) (fun _ => by simp) i
            map_smul' := fun r x' => by funext i; refine Fin.cases (by simp) (fun _ => by simp) i }
        exact isQuad_comp_linear (hquadF' 0) cons0L
      have hℓ_affine : ∀ x' y' : Vec (m' + 1), ℓ (x' + y') = ℓ x' + ℓ y' + ℓ 0 := by
        have hℓ0_eq : ∀ x : Vec (m' + 2), ℓ0 x = bilin (fun y => F' y 1) (basisVec 0) x + ℓ0 0 := by
          intro x
          have h1 := congrFun (hF'_diff x) 1
          have h0 := congrFun (hF'_diff 0) 1
          have h10 : (1 : Fin (m' + 2)) ≠ 0 := Ne.symm Fin.zero_ne_one
          have hb01 : (basisVec (n := m' + 2) 0) 1 = 0 := by simp [basisVec, h10]
          have hb11 : (basisVec (n := m' + 2) 1) 1 = 1 := by simp [basisVec]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb01, hb11, zero_add, mul_one] at h1 h0
          simp only [bilin, ← h1, ← h0, zero_add]
          have ha := zmod2_add_self (F' (basisVec 0) 1)
          have hb := zmod2_add_self (F' 0 1)
          have hrew : (F' (x + basisVec 0) 1 + F' x 1 + F' (basisVec 0) 1 + F' 0 1) +
              (F' (basisVec 0) 1 + F' 0 1) =
              F' (x + basisVec 0) 1 + F' x 1 + (F' (basisVec 0) 1 + F' (basisVec 0) 1) +
              (F' 0 1 + F' 0 1) := by ring
          rw [hrew, ha, hb]; ring
        intro x' y'
        have hcons_add : (Fin.cons 0 (x' + y') : Vec (m' + 2)) = Fin.cons 0 x' + Fin.cons 0 y' := by
          funext i; refine Fin.cases (by simp) (fun _ => by simp) i
        have hcons_zero : (Fin.cons 0 (0 : Vec (m' + 1)) : Vec (m' + 2)) = 0 := by
          funext i; refine Fin.cases (by simp) (fun _ => by simp) i
        dsimp only [ℓ]
        rw [hcons_add, hcons_zero]
        have he1 := hℓ0_eq (Fin.cons 0 x' + Fin.cons 0 y')
        have he2 := hℓ0_eq (Fin.cons 0 x')
        have he3 := hℓ0_eq (Fin.cons 0 y')
        rw [he1, he2, he3, isQuad_bilin_add_right (hquadF' 1)]
        have h2 := zmod2_add_self (ℓ0 0)
        have hrew : bilin (fun y => F' y 1) (basisVec 0) (Fin.cons 0 x') + ℓ0 0 +
            (bilin (fun y => F' y 1) (basisVec 0) (Fin.cons 0 y') + ℓ0 0) + ℓ0 0 =
            bilin (fun y => F' y 1) (basisVec 0) (Fin.cons 0 x') +
            bilin (fun y => F' y 1) (basisVec 0) (Fin.cons 0 y') + ℓ0 0 + (ℓ0 0 + ℓ0 0) := by ring
        rw [hrew, h2, add_zero]
      -- Formula for `F' (Fin.cons 1 x')` in terms of `F' (Fin.cons 0 x')`
      have hF'_cons1 : ∀ x' : Vec (m' + 1),
          F' (Fin.cons 1 x') = F' (Fin.cons 0 x') + basisVec 0 + ℓ x' • basisVec 1 := by
        intro x'
        have h1 : (Fin.cons 1 x' : Vec (m' + 2)) = Fin.cons 0 x' + basisVec 0 := by
          funext i; refine Fin.cases (by simp [basisVec]) (fun k => by simp [basisVec]) i
        rw [h1]
        have hd := hF'_diff (Fin.cons 0 x')
        funext i
        have hi := congrFun hd i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ℓ] at hi ⊢
        calc F' (Fin.cons 0 x' + basisVec 0) i
            = (F' (Fin.cons 0 x' + basisVec 0) i + F' (Fin.cons 0 x') i) + F' (Fin.cons 0 x') i := by
                rw [show (F' (Fin.cons 0 x' + basisVec 0) i + F' (Fin.cons 0 x') i) + F' (Fin.cons 0 x') i =
                  F' (Fin.cons 0 x' + basisVec 0) i + (F' (Fin.cons 0 x') i + F' (Fin.cons 0 x') i) by ring,
                  zmod2_add_self, add_zero]
          _ = F' (Fin.cons 0 x') i + basisVec 0 i + ℓ0 (Fin.cons 0 x') * basisVec 1 i := by rw [hi]; ring
      -- Step 1: Involution `T (x0, x') = (x0 + g x', x')` is even
      let T : Equiv.Perm (Vec (m' + 2)) :=
        { toFun := fun x => Fin.cons (x 0 + g (fun i => x i.succ)) (fun i => x i.succ)
          invFun := fun x => Fin.cons (x 0 + g (fun i => x i.succ)) (fun i => x i.succ)
          left_inv := fun x => by
            funext i; refine Fin.cases ?_ (fun _ => by simp) i
            simp only [Fin.cons_zero, Fin.cons_succ, add_assoc, zmod2_add_self, add_zero]
          right_inv := fun x => by
            funext i; refine Fin.cases ?_ (fun _ => by simp) i
            simp only [Fin.cons_zero, Fin.cons_succ, add_assoc, zmod2_add_self, add_zero] }
      have hT_inv : ∀ x, T (T x) = x := T.left_inv
      have hT_supp : T.support.card = 2 * (Finset.univ.filter (fun x' : Vec (m' + 1) => g x' = 1)).card := by
        let Sg := Finset.univ.filter (fun x' : Vec (m' + 1) => g x' = 1)
        have hmem : ∀ x : Vec (m' + 2), x ∈ T.support ↔ (fun i => x i.succ) ∈ Sg := by
          intro x
          simp only [Equiv.Perm.mem_support, Sg, mem_filter, mem_univ, true_and]
          constructor
          · intro hne
            rcases zmod2_eq_zero_or_one (g (fun i => x i.succ)) with h0 | h1
            · exfalso; apply hne; funext i
              refine Fin.cases ?_ (fun _ => by simp [T]) i
              simp [T, h0]
            · exact h1
          · intro h1 heq
            have h0 := congrArg (fun v => v 0) heq
            simp only [T, Equiv.coe_fn_mk, Fin.cons_zero, h1] at h0
            rcases zmod2_eq_zero_or_one (x 0) with hx | hx <;> rw [hx] at h0 <;> revert h0 <;> decide
        have hcard : T.support.card = ((Finset.univ : Finset (ZMod 2)) ×ˢ Sg).card := by
          refine Finset.card_bij (fun x _ => (x 0, fun i => x i.succ)) ?_ ?_ ?_
          · intro x hx; exact mem_product.mpr ⟨mem_univ _, (hmem x).mp hx⟩
          · intro x1 _ x2 _ h
            have h0 := (Prod.mk.inj h).1; have h1 := (Prod.mk.inj h).2
            funext i; refine Fin.cases h0 (fun k => congrFun h1 k) i
          · rintro ⟨b, x'⟩ hp
            refine ⟨Fin.cons b x', (hmem (Fin.cons b x')).mpr ?_, by simp⟩
            simpa using (mem_product.mp hp).2
        rw [hcard, card_product, card_univ, ZMod.card]
      have h4T : 4 ∣ T.support.card := by
        rw [hT_supp]
        obtain ⟨k, hk⟩ := even_wt_of_isQuad (by omega : 3 ≤ m' + 1) hquad_g
        exact ⟨k, by omega⟩
      have hsignT : Equiv.Perm.sign T = 1 := sign_involution_eq_one_of_four_dvd T hT_inv h4T
      -- Step 2: `Ft := F' * T` fixes coordinate `0`!
      let Ft : Equiv.Perm (Vec (m' + 2)) := F' * T
      have hFt_0 : ∀ x : Vec (m' + 2), Ft x 0 = x 0 := by
        intro x
        let x' : Vec (m' + 1) := fun i => x i.succ
        change F' (Fin.cons (x 0 + g x') x') 0 = x 0
        rcases zmod2_eq_zero_or_one (x 0 + g x') with h0 | h1
        · rw [h0]
          change g x' = x 0
          rcases zmod2_eq_zero_or_one (x 0) with hx | hx <;>
          rcases zmod2_eq_zero_or_one (g x') with hg | hg <;> simp_all
        · rw [h1, hF'_cons1]
          have hb10 : (basisVec (n := m' + 2) 1) 0 = 0 := by simp [basisVec]
          have hb00 : (basisVec (n := m' + 2) 0) 0 = 1 := by simp [basisVec]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hb00, hb10, mul_zero, add_zero]
          change g x' + 1 = x 0
          have hsub : ∀ a b : ZMod 2, a + b = 1 → b + 1 = a := by decide
          exact hsub (x 0) (g x') h1
      -- Extract `H0, H1 : Equiv.Perm (Vec (m' + 1))`
      have hH_bij : ∀ b : ZMod 2, Function.Bijective (fun x' : Vec (m' + 1) => fun i : Fin (m' + 1) => Ft (Fin.cons b x') i.succ) := by
        intro b
        have hinj : Function.Injective (fun x' : Vec (m' + 1) => fun i : Fin (m' + 1) => Ft (Fin.cons b x') i.succ) := by
          intro x1 x2 h
          have hFt_eq : Ft (Fin.cons b x1) = Ft (Fin.cons b x2) := by
            funext i; refine Fin.cases ?_ (fun k => congrFun h k) i
            rw [hFt_0, hFt_0]; simp
          have hcons := Ft.injective hFt_eq
          funext k; simpa using congrFun hcons k.succ
        exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
      let H0 : Equiv.Perm (Vec (m' + 1)) := Equiv.ofBijective _ (hH_bij 0)
      let H1 : Equiv.Perm (Vec (m' + 1)) := Equiv.ofBijective _ (hH_bij 1)
      -- Express `Ft = e.symm.permCongr (H0.sumCongr H1)` so `sign Ft = sign H0 * sign H1`
      let e : Vec (m' + 2) ≃ Vec (m' + 1) ⊕ Vec (m' + 1) :=
        { toFun := fun x => if x 0 = 0 then Sum.inl (fun i => x i.succ) else Sum.inr (fun i => x i.succ)
          invFun := Sum.elim (fun x' => (Fin.cons 0 x' : Vec (m' + 2))) (fun x' => (Fin.cons 1 x' : Vec (m' + 2)))
          left_inv := fun x => by
            rcases zmod2_eq_zero_or_one (x 0) with hx0 | hx0
            · simp only [hx0, ↓reduceIte, Sum.elim_inl]
              funext i; refine Fin.cases (by simpa using hx0.symm) (fun _ => rfl) i
            · simp only [hx0, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, Sum.elim_inr]
              funext i; refine Fin.cases (by simpa using hx0.symm) (fun _ => rfl) i
          right_inv := fun s => by
            rcases s with x' | x'
            · simp
            · simp [show (1 : ZMod 2) ≠ 0 by decide] }
      have hFt_eq : Ft = e.symm.permCongr (Equiv.Perm.sumCongr H0 H1) := by
        ext x i
        let x' : Vec (m' + 1) := fun j => x j.succ
        have hx_cons : x = Fin.cons (x 0) x' := by funext j; refine Fin.cases rfl (fun _ => rfl) j
        rcases zmod2_eq_zero_or_one (x 0) with hx0 | hx0
        · rw [hx_cons, hx0]
          simp only [Equiv.permCongr_apply, e, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
            Fin.cons_zero, ↓reduceIte, Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.elim_inl]
          refine Fin.cases ?_ (fun k => by simp [H0]) i
          rw [hFt_0]; simp
        · rw [hx_cons, hx0]
          simp only [Equiv.permCongr_apply, e, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk,
            Fin.cons_zero, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, Equiv.Perm.sumCongr_apply,
            Sum.map_inr, Sum.elim_inr]
          refine Fin.cases ?_ (fun k => by simp [H1]) i
          rw [hFt_0]; simp
      have hsignFt : Equiv.Perm.sign Ft = Equiv.Perm.sign H0 * Equiv.Perm.sign H1 := by
        rw [hFt_eq, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
      -- Step 3: `U := H1 * H0⁻¹` satisfies `U y' = y' + ℓ (H0⁻¹ y') • basisVec 0`
      have hH1_eq : ∀ x' : Vec (m' + 1), H1 x' = H0 x' + ℓ x' • basisVec 0 := by
        intro x'
        funext k
        change F' (Fin.cons (1 + g x') x') k.succ = F' (Fin.cons (0 + g x') x') k.succ + (ℓ x' • basisVec 0) k
        simp only [zero_add]
        rcases zmod2_eq_zero_or_one (g x') with hg | hg
        · rw [hg, add_zero, hF'_cons1]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec,
            Pi.single_eq_of_ne (Fin.succ_ne_zero k), add_zero]
          by_cases hk0 : k = 0
          · subst hk0; simp
          · have hk1 : k.succ ≠ (1 : Fin (m' + 2)) := by
              intro h; apply hk0; exact Fin.succ_injective _ h
            simp [Pi.single_eq_of_ne hk0, Pi.single_eq_of_ne hk1]
        · rw [hg, show (1 : ZMod 2) + 1 = 0 by decide, hF'_cons1]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, basisVec,
            Pi.single_eq_of_ne (Fin.succ_ne_zero k), add_zero]
          by_cases hk0 : k = 0
          · subst hk0; simp only [Fin.succ_zero_eq_one, Pi.single_eq_same, mul_one]
            calc F' (Fin.cons 0 x') 1 = F' (Fin.cons 0 x') 1 + (ℓ x' + ℓ x') := by rw [zmod2_add_self, add_zero]
              _ = F' (Fin.cons 0 x') 1 + ℓ x' + ℓ x' := by ring
          · have hk1 : k.succ ≠ (1 : Fin (m' + 2)) := by
              intro h; apply hk0; exact Fin.succ_injective _ h
            simp [Pi.single_eq_of_ne hk0, Pi.single_eq_of_ne hk1]
      let U : Equiv.Perm (Vec (m' + 1)) := H1 * H0⁻¹
      have hU_apply : ∀ y' : Vec (m' + 1), U y' = y' + ℓ (H0.symm y') • basisVec 0 := by
        intro y'
        change H1 (H0.symm y') = y' + ℓ (H0.symm y') • basisVec 0
        rw [hH1_eq, Equiv.apply_symm_apply]
      have hU_tail : ∀ y' : Vec (m' + 1), ∀ k : Fin (m' + 1), k ≠ 0 → U y' k = y' k := by
        intro y' k hk; rw [hU_apply]; simp [basisVec, hk]
      have hU_inv : ∀ y' : Vec (m' + 1), U (U y') = y' := by
        intro y'
        funext k
        by_cases hk0 : k = 0
        · subst hk0
          by_cases hfix : U y' 0 = y' 0
          · have hUy : U y' = y' := by
              funext j
              by_cases hj : j = 0
              · subst hj; exact hfix
              · exact hU_tail y' j hj
            rw [hUy, hfix]
          · by_contra hne
            have h1 : U (U y') 0 = U y' 0 := by
              rcases zmod2_eq_zero_or_one (y' 0) with a | a <;>
              rcases zmod2_eq_zero_or_one (U y' 0) with b | b <;>
              rcases zmod2_eq_zero_or_one (U (U y') 0) with c | c <;> simp_all
            have hUUy : U (U y') = U y' := by
              funext j; by_cases hj : j = 0
              · subst hj; exact h1
              · rw [hU_tail (U y') j hj]
            exact hfix (congrArg (fun v => v 0) (U.injective hUUy))
        · rw [hU_tail (U y') k hk0, hU_tail y' k hk0]
      have hU_supp : U.support.card = (Finset.univ.filter (fun x' : Vec (m' + 1) => ℓ x' = 1)).card := by
        refine Finset.card_bij (fun y' _ => H0.symm y') ?_ ?_ ?_
        · intro y' hy'
          simp only [Equiv.Perm.mem_support] at hy'
          simp only [mem_filter, mem_univ, true_and]
          rcases zmod2_eq_zero_or_one (ℓ (H0.symm y')) with h0 | h1
          · exfalso; apply hy'; rw [hU_apply, h0]; simp
          · exact h1
        · intro y1 _ y2 _ h; exact H0.symm.injective h
        · intro x' hx'
          simp only [mem_filter, mem_univ, true_and] at hx'
          refine ⟨H0 x', ?_, by simp⟩
          simp only [Equiv.Perm.mem_support]
          intro heq
          have h0 := congrArg (fun v => v 0) heq
          rw [hU_apply] at h0
          simp only [Equiv.symm_apply_apply, hx', one_smul, Pi.add_apply, basisVec, Pi.single_eq_same] at h0
          rcases zmod2_eq_zero_or_one (H0 x' 0) with h | h <;> rw [h] at h0 <;> revert h0 <;> decide
      have h4U : 4 ∣ U.support.card := by
        rw [hU_supp]
        -- `ℓ` is affine on `Vec (m' + 1)` with `m' + 1 ≥ 3`, so its weight is `0`, `2^(m'+1)`, or `2^m'`, all divisible by 4!
        let lin : Vec (m' + 1) → ZMod 2 := fun x' => ℓ x' + ℓ 0
        have hlin_add : ∀ x' y', lin (x' + y') = lin x' + lin y' := by
          intro x' y'; simp only [lin, hℓ_affine]; ring
        by_cases hlin0 : ∀ x', lin x' = 0
        · have hconst : ∀ x', ℓ x' = ℓ 0 := by
            intro x'; have h := hlin0 x'; simp only [lin] at h
            rcases zmod2_eq_zero_or_one (ℓ x') with a | a <;>
            rcases zmod2_eq_zero_or_one (ℓ 0) with b | b <;> simp_all
          rcases zmod2_eq_zero_or_one (ℓ 0) with hc | hc
          · have hempty : Finset.univ.filter (fun x' : Vec (m' + 1) => ℓ x' = 1) = ∅ := by
              rw [filter_eq_empty_iff]; intro x' _; rw [hconst x', hc]; decide
            rw [hempty, card_empty]; exact dvd_zero 4
          · have hall : Finset.univ.filter (fun x' : Vec (m' + 1) => ℓ x' = 1) = Finset.univ := by
              ext x'; simp [hconst x', hc]
            rw [hall, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
            exact ⟨2 ^ (m' - 1), by
              calc 2 ^ (m' + 1) = 2 ^ (2 + (m' - 1)) := by congr 1; omega
                _ = 4 * 2 ^ (m' - 1) := by rw [pow_add]; norm_num⟩
        · push Not at hlin0
          obtain ⟨v0, hv0⟩ := hlin0
          have hv01 : lin v0 = 1 := by
            rcases zmod2_eq_zero_or_one (lin v0) with h | h; exact absurd h hv0; exact h
          have hflip : ∀ x', ℓ (x' + v0) = ℓ x' + 1 := by
            intro x'
            have h := hlin_add x' v0
            simp only [lin, hv01] at h
            have hcan : ∀ a b c : ZMod 2, a + c = b + c + 1 → a = b + 1 := by decide
            exact hcan (ℓ (x' + v0)) (ℓ x') (ℓ 0) h
          -- `x' ↦ x' + v0` bijects `{ℓ = 1}` with `{ℓ = 0}`, so card = `2^m'` (divisible by 4 since `m' ≥ 2`)
          have hbal_l : (Finset.univ.filter (fun x' : Vec (m' + 1) => ℓ x' = 1)).card = 2 ^ m' := by
            have h01 : (Finset.univ.filter (fun x' : Vec (m' + 1) => ℓ x' = 1)).card =
                (Finset.univ.filter (fun x' : Vec (m' + 1) => ℓ x' = 0)).card := by
              refine Finset.card_bij (fun x' _ => x' + v0) ?_ ?_ ?_
              · intro x' hx'; simp only [mem_filter, mem_univ, true_and] at hx' ⊢
                rw [hflip, hx']; decide
              · intro x1 _ x2 _ h
                have := congrArg (· + v0) h
                funext i; have hi := congrFun this i
                simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero] at hi; exact hi
              · intro y' hy'; simp only [mem_filter, mem_univ, true_and] at hy'
                refine ⟨y' + v0, ?_, ?_⟩
                · simp only [mem_filter, mem_univ, true_and]; rw [hflip, hy', zero_add]
                · funext i; simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
            have hpart : (Finset.univ.filter (fun x' : Vec (m' + 1) => ℓ x' = 0)).card +
                (Finset.univ.filter (fun x' : Vec (m' + 1) => ℓ x' = 1)).card = 2 ^ (m' + 1) := by
              have hdisj : Disjoint (Finset.univ.filter (fun x' : Vec (m' + 1) => ℓ x' = 0))
                  (Finset.univ.filter (fun x' : Vec (m' + 1) => ℓ x' = 1)) := by
                rw [disjoint_filter]; intro x' _ h0 h1; rw [h0] at h1; exact absurd h1 (by decide)
              rw [← card_union_of_disjoint hdisj]
              have hu : Finset.univ.filter (fun x' : Vec (m' + 1) => ℓ x' = 0) ∪
                  Finset.univ.filter (fun x' : Vec (m' + 1) => ℓ x' = 1) = Finset.univ := by
                ext x'; simp [zmod2_eq_zero_or_one (ℓ x')]
              rw [hu, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
            have hpow : 2 ^ (m' + 1) = 2 * 2 ^ m' := by rw [pow_succ']
            omega
          rw [hbal_l]
          exact ⟨2 ^ (m' - 2), by
            calc 2 ^ m' = 2 ^ (2 + (m' - 2)) := by congr 1; omega
              _ = 4 * 2 ^ (m' - 2) := by rw [pow_add]; norm_num⟩
      have hsignU : Equiv.Perm.sign U = 1 := sign_involution_eq_one_of_four_dvd U hU_inv h4U
      have hsignH : Equiv.Perm.sign H0 * Equiv.Perm.sign H1 = 1 := by
        have h1 : Equiv.Perm.sign U = Equiv.Perm.sign H1 * (Equiv.Perm.sign H0)⁻¹ := by
          simp [U, map_mul]
        rw [hsignU] at h1
        -- In `ℤˣ`, `a⁻¹ = a`!
        have hinv : (Equiv.Perm.sign H0)⁻¹ = Equiv.Perm.sign H0 := Int.units_inv_eq_self _
        rw [hinv, mul_comm] at h1
        exact h1.symm
      have hF'_eq : Equiv.Perm.sign F' = Equiv.Perm.sign Ft := by
        simp [Ft, map_mul, hsignT]
      rw [hF'_eq, hsignFt, hsignH]

/-- The set of coordinates `i` depending essentially on variable `k`. -/
noncomputable def depCoords {n : ℕ} (F : Vec n → Vec n) (k : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun i => k ∈ essSupport (fun x => F x i))

/-- A bijection `F` is **strictly 3-regular** if every coordinate has `|S_i| = 3` and every
variable has `|I_k| = 3`. -/
def Strictly3Reg {n : ℕ} (F : Vec n → Vec n) : Prop :=
  (∀ i : Fin n, (essSupport (fun x => F x i)).card = 3) ∧
  (∀ k : Fin n, (depCoords F k).card = 3)

/-- **Corollary A1**: If `F` is a bijection on `Vec n` (`n ≥ 4`) with all `|S_i| ≤ 3` and `F` is
NOT strictly 3-regular, then `sign F = 1`. -/
theorem sign_eq_one_of_not_strictly_3reg {n : ℕ} (hn : 4 ≤ n)
    (F : Equiv.Perm (Vec n))
    (hdeg : ∀ i : Fin n, (essSupport (fun x => F x i)).card ≤ 3)
    (hnot : ¬ Strictly3Reg F) :
    Equiv.Perm.sign F = 1 := by
  have hquad : ∀ i : Fin n, IsQuad (fun x => F x i) := fun i =>
    isQuad_of_balanced_le3 (by omega) (balanced_coord_of_perm (by omega) F i) (hdeg i)
      (dependsOnVec_essSupport _)
  -- Double counting: `∑ k, |I_k| = ∑ i, |S_i| ≤ 3n`
  have hdouble : (∑ k : Fin n, (depCoords F k).card) = ∑ i : Fin n, (essSupport (fun x => F x i)).card := by
    simp only [depCoords, Finset.card_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro i _
    rw [← Finset.card_filter]
    congr 1; ext k; simp
  have hsum_le : (∑ k : Fin n, (depCoords F k).card) ≤ 3 * n := by
    rw [hdouble]
    calc (∑ i : Fin n, (essSupport (fun x => F x i)).card)
        ≤ ∑ _i : Fin n, 3 := Finset.sum_le_sum (fun i _ => hdeg i)
      _ = 3 * n := by simp [mul_comm]
  -- There must exist `k` with `|I_k| ≤ 2`!
  have hex_k : ∃ k : Fin n, (depCoords F k).card ≤ 2 := by
    by_contra hall; push Not at hall
    have hge3 : ∀ k : Fin n, 3 ≤ (depCoords F k).card := fun k => by have := hall k; omega
    have hsum_ge : 3 * n ≤ ∑ k : Fin n, (depCoords F k).card := by
      calc 3 * n = ∑ _k : Fin n, 3 := by simp [mul_comm]
        _ ≤ ∑ k : Fin n, (depCoords F k).card := Finset.sum_le_sum (fun k _ => hge3 k)
    have hsum_eq : (∑ k : Fin n, (depCoords F k).card) = 3 * n := le_antisymm hsum_le hsum_ge
    have hIk3 : ∀ k : Fin n, (depCoords F k).card = 3 := by
      intro k; by_contra hne
      have hgt : 3 < (depCoords F k).card := by have := hge3 k; omega
      have hstrict : ∑ _j : Fin n, 3 < ∑ j : Fin n, (depCoords F j).card :=
        Finset.sum_lt_sum (fun j _ => hge3 j) ⟨k, mem_univ k, hgt⟩
      simp [mul_comm] at hstrict; omega
    have hSi3 : ∀ i : Fin n, (essSupport (fun x => F x i)).card = 3 := by
      intro i; by_contra hne
      have hlt : (essSupport (fun x => F x i)).card < 3 := by have := hdeg i; omega
      have hstrict : (∑ j : Fin n, (essSupport (fun x => F x j)).card) < ∑ _j : Fin n, 3 :=
        Finset.sum_lt_sum (fun j _ => hdeg j) ⟨i, mem_univ i, hlt⟩
      simp [mul_comm] at hstrict; omega
    exact hnot ⟨hSi3, hIk3⟩
  obtain ⟨k, hk_card⟩ := hex_k
  -- Every `i ∉ depCoords F k` has `bilin (F · i) e_k x = 0` AND `F (e_k) i + F 0 i = 0`!
  -- And `u := F e_k + F 0 ≠ 0` is never equal to `B_F(e_k, x)`. Since `u` and `Im(B_F(e_k, ·))`
  -- both lie in the `≤ 2`-dimensional coordinate subspace `depCoords F k`, `|Im| ≤ 2`, so rank ≤ 1!
  let u : Vec n := fun i => F (basisVec k) i + F 0 i
  have hu_supp : ∀ i : Fin n, i ∉ depCoords F k → u i = 0 := by
    intro i hi
    simp only [depCoords, mem_filter, mem_univ, true_and, mem_essSupport, EssDep] at hi
    push Not at hi
    have h0 := hi 0
    simp only [zero_add] at h0
    simp [u, h0, zmod2_add_self]
  have hbil_supp : ∀ x : Vec n, ∀ i : Fin n, i ∉ depCoords F k → bilin (fun y => F y i) (basisVec k) x = 0 := by
    intro x i hi
    have hnot : k ∉ essSupport (fun y => F y i) := by simpa [depCoords] using hi
    rw [isQuad_bilin_eq_dot_rowVec (hquad i), rowVec_eq_zero_of_not_mem_essSupport hnot]
    simp [dot]
  have hu_ne : u ≠ 0 := by
    intro h
    have hEq : F (basisVec k) = F 0 := by
      funext i; have hi := congrFun h i; simp only [u, Pi.zero_apply] at hi
      rcases zmod2_eq_zero_or_one (F (basisVec k) i) with h1 | h1 <;>
      rcases zmod2_eq_zero_or_one (F 0 i) with h2 | h2 <;> simp_all
    have := F.injective hEq
    have := congrFun this k; simp [basisVec] at this
  have hne_u : ∀ x : Vec n, (fun i => bilin (fun y => F y i) (basisVec k) x) ≠ u := by
    intro x hEq
    have hFx : F (x + basisVec k) = F x := by
      funext i
      have hi := congrFun hEq i
      simp only [bilin, u] at hi
      rcases zmod2_eq_zero_or_one (F (x + basisVec k) i) with a | a <;>
      rcases zmod2_eq_zero_or_one (F x i) with b | b <;>
      rcases zmod2_eq_zero_or_one (F (basisVec k) i) with c | c <;>
      rcases zmod2_eq_zero_or_one (F 0 i) with d | d <;> simp_all
    have := F.injective hFx
    have h0 := congrFun this k
    simp only [Pi.add_apply, basisVec, Pi.single_eq_same] at h0
    rcases zmod2_eq_zero_or_one (x k) with h | h <;> rw [h] at h0 <;> revert h0 <;> decide
  -- Since `|depCoords F k| ≤ 2`, the coordinate subspace has at most 4 elements, and `Im(B_F(e_k, ·))`
  -- is a linear subspace not containing `u` (which is in the same subspace), so `|Im| ≤ 2`!
  -- Concretely: pick `w` = any nonzero element of `Im` (or `0` if `Im = {0}`)!
  by_cases him0 : ∀ x : Vec n, (fun i => bilin (fun y => F y i) (basisVec k) x) = 0
  · exact sign_eq_one_of_rank_le_one hn F hquad (basisVec k) (by
      intro h; have := congrFun h k; simp [basisVec] at this) 0 (fun _ => 0)
      (fun x i => by simpa using congrFun (him0 x) i)
  · push Not at him0
    obtain ⟨x0, hx0⟩ := him0
    let w : Vec n := fun i => bilin (fun y => F y i) (basisVec k) x0
    have hw_ne0 : w ≠ 0 := hx0
    have hw_neu : w ≠ u := hne_u x0
    have hw_supp : ∀ i, i ∉ depCoords F k → w i = 0 := hbil_supp x0
    -- Every `b_x := bilin F e_k x` must equal `0` or `w`!
    -- Because `{0, w, u, w + u}` are 4 distinct vectors all supported on `depCoords F k` (size ≤ 2)!
    have him_sub : ∀ x : Vec n,
        (fun i => bilin (fun y => F y i) (basisVec k) x) = 0 ∨
        (fun i => bilin (fun y => F y i) (basisVec k) x) = w := by
      intro x
      let bx : Vec n := fun i => bilin (fun y => F y i) (basisVec k) x
      have hbx_supp : ∀ i, i ∉ depCoords F k → bx i = 0 := hbil_supp x
      have hbx_neu : bx ≠ u := hne_u x
      have hbx_neuw : bx ≠ w + u := by
        intro hEq
        have hadd : (fun i => bilin (fun y => F y i) (basisVec k) (x + x0)) = u := by
          funext i
          rw [isQuad_bilin_add_right (hquad i)]
          change bx i + w i = u i
          rw [hEq]; simp only [Pi.add_apply]
          calc w i + u i + w i = (w i + w i) + u i := by ring
            _ = u i := by rw [zmod2_add_self, zero_add]
        exact hne_u (x + x0) hadd
      -- `S_sub := {v | ∀ i ∉ depCoords F k, v i = 0}` has cardinality `2^(|depCoords F k|) ≤ 4`,
      -- and `{0, w, u, w + u}` are 4 distinct elements of `S_sub`, so `bx ∈ {0, w, u, w + u}`!
      let Ssub : Finset (Vec n) := Finset.univ.filter (fun v => ∀ i ∉ depCoords F k, v i = 0)
      have hSsub_card : Ssub.card ≤ 4 := by
        have hbij : Ssub.card = Fintype.card (depCoords F k → ZMod 2) := by
          rw [← Finset.card_univ]
          refine Finset.card_bij (fun v _ => fun i : depCoords F k => v i.1) ?_ ?_ ?_
          · intro _ _; exact mem_univ _
          · intro v1 hv1 v2 hv2 h
            simp only [Ssub, mem_filter, mem_univ, true_and] at hv1 hv2
            funext i
            by_cases hi : i ∈ depCoords F k
            · exact congrFun h ⟨i, hi⟩
            · rw [hv1 i hi, hv2 i hi]
          · intro f _
            refine ⟨fun i => if hi : i ∈ depCoords F k then f ⟨i, hi⟩ else 0, ?_, ?_⟩
            · simp only [Ssub, mem_filter, mem_univ, true_and]
              intro i hi; simp [hi]
            · funext ⟨i, hi⟩; simp [hi]
        rw [hbij, Fintype.card_fun, ZMod.card, Fintype.card_coe]
        calc 2 ^ (depCoords F k).card ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) hk_card
          _ = 4 := by norm_num
      have hwu_ne0 : w + u ≠ 0 := by
        intro h; apply hw_neu; funext i; have hi := congrFun h i; simp only [Pi.add_apply, Pi.zero_apply] at hi
        rcases zmod2_eq_zero_or_one (w i) with a | a <;>
        rcases zmod2_eq_zero_or_one (u i) with b | b <;> simp_all
      have hwu_new : w + u ≠ w := by
        intro h; apply hu_ne; funext i; have hi := congrFun h i; simp only [Pi.add_apply] at hi
        rcases zmod2_eq_zero_or_one (w i) with a | a <;>
        rcases zmod2_eq_zero_or_one (u i) with b | b <;> simp_all
      have hwu_neu : w + u ≠ u := by
        intro h; apply hw_ne0; funext i; have hi := congrFun h i; simp only [Pi.add_apply] at hi
        rcases zmod2_eq_zero_or_one (w i) with a | a <;>
        rcases zmod2_eq_zero_or_one (u i) with b | b <;> simp_all
      let F4 : Finset (Vec n) := {0, w, u, w + u}
      have hF4_card : F4.card = 4 := by
        rw [card_insert_of_notMem (by simp [hw_ne0.symm, hu_ne.symm, hwu_ne0.symm]),
            card_insert_of_notMem (by simp [hw_neu, hwu_new.symm]),
            card_insert_of_notMem (by simp [hwu_neu.symm]), card_singleton]
      have hF4_sub : F4 ⊆ Ssub := by
        intro v hv
        simp only [F4, mem_insert, mem_singleton] at hv
        simp only [Ssub, mem_filter, mem_univ, true_and]
        rcases hv with rfl | rfl | rfl | rfl
        · intro _ _; rfl
        · exact hw_supp
        · exact hu_supp
        · intro i hi; simp [hw_supp i hi, hu_supp i hi]
      have hF4_eq : F4 = Ssub := Finset.eq_of_subset_of_card_le hF4_sub (by omega)
      have hbx_mem : bx ∈ F4 := by
        rw [hF4_eq]; simp only [Ssub, mem_filter, mem_univ, true_and]; exact hbx_supp
      simp only [F4, mem_insert, mem_singleton] at hbx_mem
      rcases hbx_mem with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hbx_neu
      · exact absurd h hbx_neuw
    let μ : Vec n → ZMod 2 := fun x => if (fun i => bilin (fun y => F y i) (basisVec k) x) = 0 then 0 else 1
    refine sign_eq_one_of_rank_le_one hn F hquad (basisVec k) (by
      intro h; have := congrFun h k; simp [basisVec] at this) w μ (fun x i => ?_)
    rcases him_sub x with h0 | hw
    · simp only [μ, h0, ↓reduceIte, zero_mul]; exact congrFun h0 i
    · simp only [μ, hw, hw_ne0, ↓reduceIte, one_mul]; exact congrFun hw i

end Formal.Proofs.ABSC
