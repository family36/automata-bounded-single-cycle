import Formal.Proofs.ABSC.Basic

/-!
# Theorem D* (Active-Cycle Characterization of Single-AND Bijections), Corollary D1, and Lemma (R1)

Completely self-contained formalization of §6 of `proof_dirA_complete.md`:
* `SingleANDMap n`: maps `f_i(x) = x_i + 1_{C_i}(x)` where each `C_i` is either `∅` or a subcube
  `{x | ∀ j ∈ T_i, x j = a_i j}` with `i ∉ T_i`.
* `singleAND_bijective_iff_acyclic` (Theorem D*): `Function.Bijective F ↔ ∀ z, Acyclic (G_act z)`.
* `singleAND_restrict_bijective` (Corollary D1): restricting `x_k = b` and dropping coord `k`
  preserves bijectivity and shrinks `|T_i|`.
* `sign_eq_mul_restrict` (Lemma R1): for `n ≥ 4`, if `IsQuad (f_0 ∘ fix_0)` and both restrictions
  `H_0, H_1` are bijective, then `sign F = sign H_0 * sign H_1`.
-/

namespace Formal.Proofs.ABSC

open Finset

/-! ### Single-AND maps and active dependency digraphs -/

/-- A Single-AND map on `Vec n`: coordinate `i` flips `x i` iff `x ∈ C_i`.
Here `enabled i = false` represents `C_i = ∅` (with `supp i = ∅`), and `enabled i = true`
represents `C_i = {x | ∀ j ∈ supp i, x j = val i j}` with `i ∉ supp i`. -/
structure SingleAND (n : ℕ) where
  enabled : Fin n → Bool
  supp : Fin n → Finset (Fin n)
  val : Fin n → Fin n → ZMod 2
  no_self : ∀ i, i ∉ supp i
  empty_supp_of_disabled : ∀ i, enabled i = false → supp i = ∅

namespace SingleAND

def inCube {n : ℕ} (M : SingleAND n) (i : Fin n) (x : Vec n) : Prop :=
  M.enabled i = true ∧ ∀ j ∈ M.supp i, x j = M.val i j

noncomputable instance {n : ℕ} (M : SingleAND n) (i : Fin n) (x : Vec n) :
    Decidable (M.inCube i x) := Classical.dec _

noncomputable def indCube {n : ℕ} (M : SingleAND n) (i : Fin n) (x : Vec n) : ZMod 2 :=
  if M.inCube i x then 1 else 0

noncomputable def toFun {n : ℕ} (M : SingleAND n) (x : Vec n) : Vec n :=
  fun i => x i + M.indCube i x

/-- `ActiveNoCycle M z` says there is NO nonempty subset `J ⊆ A(z)` in which every `i ∈ J`
has an out-neighbor `j ∈ M.supp i ∩ J` (equivalently, `G_act(z)` is acyclic). -/
def ActiveNoCycle {n : ℕ} (M : SingleAND n) (z : Vec n) : Prop :=
  ∀ J : Finset (Fin n), J.Nonempty → (∀ i ∈ J, M.inCube i z) →
    ∃ i ∈ J, ∀ j ∈ J, j ∉ M.supp i

/-- Dual formulation needed for the `(⇐)` direction: if `G_act(z)` has no directed cycle
(i.e. `ActiveNoCycle M z`), then every nonempty `J ⊆ A(z)` also has a vertex `r ∈ J` with
**in-degree 0** in `J` (`∀ i ∈ J, r ∉ M.supp i`). -/
theorem exists_inDeg_zero_of_activeNoCycle {n : ℕ} (M : SingleAND n) (z : Vec n)
    (hacyc : M.ActiveNoCycle z) :
    ∀ J : Finset (Fin n), J.Nonempty → (∀ i ∈ J, M.inCube i z) →
      ∃ r ∈ J, ∀ i ∈ J, r ∉ M.supp i := by
  intro J hJne hJact
  by_contra hno
  push Not at hno
  -- Every `r ∈ J` has a predecessor `pred r ∈ J` with `r ∈ M.supp (pred r)`.
  choose pred hpred_mem hpred_edge using hno
  -- Iterate `pred` starting from some `v₀ ∈ J`; by finiteness it repeats, forming a cycle `K ⊆ J`
  -- where every vertex in `K` has an out-neighbor in `K`!
  obtain ⟨v₀, hv₀⟩ := hJne
  let f : ℕ → Fin n := fun k => Nat.rec v₀ (fun _ v => if hv : v ∈ J then pred v hv else v₀) k
  have hf_mem : ∀ k, f k ∈ J := by
    intro k
    induction k with
    | zero => exact hv₀
    | succ k ih => simp only [f, ih, ↓reduceDIte]; exact hpred_mem _ ih
  have hf_edge : ∀ k, f k ∈ M.supp (f (k + 1)) := by
    intro k
    have hk := hf_mem k
    simp only [f, hk, ↓reduceDIte]
    exact hpred_edge _ hk
  -- Pigeonhole on `f : Fin (n + 1) → Fin n`
  have hnotinj : ¬ Function.Injective (fun k : Fin (n + 1) => f k.val) := by
    intro hinj
    have := Fintype.card_le_of_injective _ hinj
    simp at this
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨a, b, hab_eq, hab_ne⟩ := hnotinj
  wlog hlt : a.val < b.val generalizing a b
  · exact this b a hab_eq.symm hab_ne.symm (by omega)
  let K : Finset (Fin n) := (Finset.Ico a.val b.val).image f
  have hK_sub : K ⊆ J := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨k, _, rfl⟩ := hx
    exact hf_mem k
  have hK_ne : K.Nonempty := ⟨f a.val, Finset.mem_image.mpr ⟨a.val, Finset.mem_Ico.mpr ⟨le_rfl, hlt⟩, rfl⟩⟩
  have hK_act : ∀ i ∈ K, M.inCube i z := fun i hi => hJact i (hK_sub hi)
  obtain ⟨u, huK, hu_out⟩ := hacyc K hK_ne hK_act
  rw [Finset.mem_image] at huK
  obtain ⟨k, hk_ico, rfl⟩ := huK
  rw [Finset.mem_Ico] at hk_ico
  -- `k ∈ [a, b)`. Consider `k' = if k = a then b - 1 else k - 1`: then `f k' ∈ K` and `f k' ∈ M.supp (f k)`!
  by_cases hka : k = a.val
  · subst hka
    have hpred_in : f (b.val - 1) ∈ K :=
      Finset.mem_image.mpr ⟨b.val - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
    have hedge : f (b.val - 1) ∈ M.supp (f b.val) := by
      have : b.val - 1 + 1 = b.val := by omega
      rw [← this]; exact hf_edge (b.val - 1)
    rw [← hab_eq] at hedge
    exact hu_out (f (b.val - 1)) hpred_in hedge
  · have hpred_in : f (k - 1) ∈ K :=
      Finset.mem_image.mpr ⟨k - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩
    have hedge : f (k - 1) ∈ M.supp (f k) := by
      have : k - 1 + 1 = k := by omega
      rw [← this]; exact hf_edge (k - 1)
    exact hu_out (f (k - 1)) hpred_in hedge

/-- Theorem D* (`⇒`): If `M.toFun` is injective, then `M.ActiveNoCycle z` holds for every `z`. -/
theorem activeNoCycle_of_injective {n : ℕ} (M : SingleAND n) (hinj : Function.Injective M.toFun) :
    ∀ z : Vec n, M.ActiveNoCycle z := by
  intro z J hJne hJact
  by_contra hcyc
  push Not at hcyc
  -- Define `W = {w | ∀ j ∈ J, w j = z j + 1}` and `Y = {y | ∀ i ∈ J, y i = z i + 1}`
  let W : Finset (Vec n) := Finset.univ.filter (fun w => ∀ j ∈ J, w j = z j + 1)
  let Y : Finset (Vec n) := Finset.univ.filter (fun y => ∀ i ∈ J, y i = z i + 1)
  have hWY_card : W.card = Y.card := rfl
  have hz_not_W : z ∉ W := by
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    obtain ⟨j, hj⟩ := hJne
    have hzj := h j hj
    rcases zmod2_eq_zero_or_one (z j) with h0 | h0 <;> rw [h0] at hzj <;> revert hzj <;> decide
  have hmaps : ∀ w ∈ insert z W, M.toFun w ∈ Y := by
    intro w hw
    simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Finset.mem_insert] at hw
    rcases hw with rfl | hwW
    · intro i hi
      simp [toFun, indCube, hJact i hi]
    · simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hwW
      intro i hi
      obtain ⟨j, hjJ, hjS⟩ := hcyc i hi
      have hnot : ¬ M.inCube i w := by
        intro hinc
        have hwj := hinc.2 j hjS
        have hzj := (hJact i hi).2 j hjS
        have hdiff := hwW j hjJ
        rw [hwj, hzj] at hdiff
        rcases zmod2_eq_zero_or_one (M.val i j) with h0 | h0 <;> rw [h0] at hdiff <;> revert hdiff <;> decide
      simp [toFun, indCube, hnot, hwW i hi]
  have hcard_le : (insert z W).card ≤ Y.card := by
    have him : (insert z W).image M.toFun ⊆ Y := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨w, hw, rfl⟩ := hy
      exact hmaps w hw
    calc (insert z W).card
        = ((insert z W).image M.toFun).card := (Finset.card_image_of_injective _ hinj).symm
      _ ≤ Y.card := Finset.card_le_card him
  rw [Finset.card_insert_of_notMem hz_not_W, hWY_card] at hcard_le
  omega

/-- Helper for expanding `∏ i ∈ s, (a i + b i)` as a sum over subsets of `s`. -/
private theorem prod_add_eq_sum_powerset {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (a b : ι → R) :
    ∏ i ∈ s, (a i + b i) = ∑ t ∈ s.powerset, (∏ i ∈ s \ t, a i) * (∏ i ∈ t, b i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, ih, Finset.powerset_insert, Finset.sum_union]
    · rw [add_mul, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro t ht
        have hxt : x ∉ t := fun h => hx (Finset.mem_powerset.mp ht h)
        have hsdiff : insert x s \ t = insert x (s \ t) := Finset.insert_sdiff_of_notMem _ hxt
        rw [hsdiff, Finset.prod_insert (by simp [hx]), mul_assoc]
      · rw [Finset.sum_image (by
          intro t₁ ht₁ t₂ ht₂ h
          have h1 : x ∉ t₁ := fun h' => hx (Finset.mem_powerset.mp ht₁ h')
          have h2 : x ∉ t₂ := fun h' => hx (Finset.mem_powerset.mp ht₂ h')
          have := congrArg (fun u => u.erase x) h
          simpa [Finset.erase_insert h1, Finset.erase_insert h2] using this)]
        apply Finset.sum_congr rfl
        intro t ht
        have hxt : x ∉ t := fun h => hx (Finset.mem_powerset.mp ht h)
        have hsdiff : insert x s \ insert x t = s \ t := by
          ext y; simp only [Finset.mem_sdiff, Finset.mem_insert]
          by_cases hyx : y = x
          · subst hyx; simp [hx]
          · simp [hyx]
        rw [hsdiff, Finset.prod_insert hxt]
        ring
    · rw [Finset.disjoint_left]
      intro t ht1 ht2
      rw [Finset.mem_image] at ht2
      obtain ⟨t', _, rfl⟩ := ht2
      exact hx (Finset.mem_powerset.mp ht1 (Finset.mem_insert_self x t'))

/-- Theorem D* (`⇐`): If `M.ActiveNoCycle z` holds for every `z`, then `M.toFun` is bijective! -/
theorem bijective_of_activeNoCycle {n : ℕ} (M : SingleAND n)
    (hacyc : ∀ z : Vec n, M.ActiveNoCycle z) :
    Function.Bijective M.toFun := by
  suffices hsurj : Function.Surjective M.toFun by
    exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  intro y
  -- Show `|F⁻¹(y)| ≡ 1 (mod 2)` by computing `∑ x : Vec n, ∏ i, (M.toFun x i + y i + 1) = 1`
  let c : Vec n := fun i => y i + 1
  have hprod_eq : ∀ x : Vec n,
      (∏ i : Fin n, (M.toFun x i + c i)) = if M.toFun x = y then 1 else 0 := by
    intro x
    by_cases hxy : M.toFun x = y
    · simp only [hxy, ↓reduceIte]
      apply Finset.prod_eq_one
      intro i _
      simp only [c, ← add_assoc, zmod2_add_self, zero_add]
    · simp only [hxy, ↓reduceIte]
      have hex : ∃ i : Fin n, M.toFun x i ≠ y i := by
        by_contra h; push Not at h; exact hxy (funext h)
      obtain ⟨i, hi⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      have h1 : M.toFun x i + y i = 1 := by
        rcases zmod2_eq_zero_or_one (M.toFun x i) with h0 | h0 <;>
        rcases zmod2_eq_zero_or_one (y i) with h2 | h2 <;>
        simp_all
      simp only [c, ← add_assoc, h1]; decide
  have hsum_one : (∑ x : Vec n, ∏ i : Fin n, (M.toFun x i + c i)) = 1 := by
    -- Expand `∏ i, ((x i + c i) + indCube i x)` over `J ⊆ univ`, then `∏ i ∈ univ \ J, (x i + c i)` over `Z ⊆ univ \ J`
    have hexp : ∀ x : Vec n,
        (∏ i : Fin n, (M.toFun x i + c i)) =
          ∑ J ∈ (Finset.univ : Finset (Fin n)).powerset,
            ∑ Z ∈ (Finset.univ \ J).powerset,
              (∏ i ∈ Z, c i) * ((∏ i ∈ (Finset.univ \ J) \ Z, x i) * (∏ i ∈ J, M.indCube i x)) := by
      intro x
      have hrew : (∏ i : Fin n, (M.toFun x i + c i)) =
          ∏ i ∈ (Finset.univ : Finset (Fin n)), ((x i + c i) + M.indCube i x) := by
        apply Finset.prod_congr rfl
        intro i _; simp only [toFun]; ring
      rw [hrew, prod_add_eq_sum_powerset]
      apply Finset.sum_congr rfl
      intro J _
      rw [prod_add_eq_sum_powerset (Finset.univ \ J) x c, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro Z _
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    -- Every `J ≠ ∅` gives inner sum `0`!
    have hJ_nonzero : ∀ J ∈ (Finset.univ : Finset (Fin n)).powerset, J ≠ ∅ →
        (∑ x : Vec n, ∑ Z ∈ (Finset.univ \ J).powerset,
          (∏ i ∈ Z, c i) * ((∏ i ∈ (Finset.univ \ J) \ Z, x i) * (∏ i ∈ J, M.indCube i x))) = 0 := by
      intro J _ hJne
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro Z _
      rw [← Finset.mul_sum]
      suffices hinner : (∑ x : Vec n, (∏ i ∈ (Finset.univ \ J) \ Z, x i) * (∏ i ∈ J, M.indCube i x)) = 0 by
        rw [hinner, mul_zero]
      by_cases hcap : ∃ z : Vec n, ∀ i ∈ J, M.inCube i z
      · obtain ⟨z, hz⟩ := hcap
        obtain ⟨r, hrJ, hr_indeg⟩ :=
          exists_inDeg_zero_of_activeNoCycle M z (hacyc z) J (Finset.nonempty_iff_ne_empty.mpr hJne) hz
        refine sum_vec_eq_zero_of_indep _ r ?_
        intro x
        congr 1
        · apply Finset.prod_congr rfl
          intro i hi
          have hir : i ≠ r := by
            intro h; subst h
            simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hi
            exact hi.1 hrJ
          simp [basisVec, hir]
        · apply Finset.prod_congr rfl
          intro i hi
          have hr_not_supp : r ∉ M.supp i := hr_indeg i hi
          have hiff : M.inCube i (x + basisVec r) ↔ M.inCube i x := by
            simp only [inCube, and_congr_right_iff]
            intro _
            apply forall₂_congr
            intro j hj
            have hjr : j ≠ r := fun h => hr_not_supp (h ▸ hj)
            simp [basisVec, hjr]
          simp [indCube, hiff]
      · push Not at hcap
        apply Finset.sum_eq_zero
        intro x _
        obtain ⟨i, hiJ, hnot⟩ := hcap x
        have hzero : (∏ i ∈ J, M.indCube i x) = 0 :=
          Finset.prod_eq_zero hiJ (by simp [indCube, hnot])
        rw [hzero, mul_zero]
    rw [Finset.sum_eq_single ∅ (fun J hJ hne => hJ_nonzero J hJ hne) (by simp)]
    simp only [Finset.sdiff_empty, Finset.prod_empty, mul_one]
    rw [Finset.sum_comm]
    -- Now every `Z ≠ ∅` gives inner sum `0`!
    have hZ_nonzero : ∀ Z ∈ (Finset.univ : Finset (Fin n)).powerset, Z ≠ ∅ →
        (∑ x : Vec n, (∏ i ∈ Z, c i) * (∏ i ∈ Finset.univ \ Z, x i)) = 0 := by
      intro Z _ hZne
      rw [← Finset.mul_sum]
      obtain ⟨r, hrZ⟩ := Finset.nonempty_iff_ne_empty.mpr hZne
      suffices hinner : (∑ x : Vec n, ∏ i ∈ Finset.univ \ Z, x i) = 0 by rw [hinner, mul_zero]
      refine sum_vec_eq_zero_of_indep _ r ?_
      intro x
      apply Finset.prod_congr rfl
      intro i hi
      have hir : i ≠ r := fun h => (Finset.mem_sdiff.mp hi).2 (h ▸ hrZ)
      simp [basisVec, hir]
    rw [Finset.sum_eq_single ∅ (fun Z hZ hne => hZ_nonzero Z hZ hne) (by simp)]
    simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty]
    -- `∑ x : Vec n, ∏ i : Fin n, x i = 1` (only `x = 1` contributes `1`)
    rw [Finset.sum_eq_single (fun _ : Fin n => (1 : ZMod 2))]
    · simp
    · intro x _ hxne
      have hex : ∃ i : Fin n, x i ≠ 1 := by
        by_contra h; push Not at h; exact hxne (funext h)
      obtain ⟨i, hi⟩ := hex
      have h0 : x i = 0 := by rcases zmod2_eq_zero_or_one (x i) with h | h; exact h; exact absurd h hi
      exact Finset.prod_eq_zero (Finset.mem_univ i) h0
    · simp
  -- Since `∑ x, (if M.toFun x = y then 1 else 0) = 1 ≠ 0`, there must exist `x` with `M.toFun x = y`!
  simp_rw [hprod_eq] at hsum_one
  by_contra hno
  push Not at hno
  have h0 : (∑ x : Vec n, if M.toFun x = y then (1 : ZMod 2) else 0) = 0 :=
    Finset.sum_eq_zero (fun x _ => by simp [hno x])
  rw [h0] at hsum_one
  exact absurd hsum_one (by decide)

/-- **Theorem D***: A Single-AND map is bijective iff `G_act(z)` is acyclic for all `z`. -/
theorem bijective_iff_activeNoCycle {n : ℕ} (M : SingleAND n) :
    Function.Bijective M.toFun ↔ ∀ z : Vec n, M.ActiveNoCycle z :=
  ⟨fun h => M.activeNoCycle_of_injective h.1, M.bijective_of_activeNoCycle⟩

/-! ### Corollary D1: Restriction along `x_0 = b` preserves Single-AND bijectivity -/

/-- Restrict a Single-AND map on `Vec (n + 1)` by fixing coordinate `0` to `b : ZMod 2`
and dropping coordinate `0`. -/
noncomputable def restrict0 {n : ℕ} (M : SingleAND (n + 1)) (b : ZMod 2) : SingleAND n where
  enabled i :=
    M.enabled i.succ &&
      (if (0 : Fin (n + 1)) ∈ M.supp i.succ then decide (b = M.val i.succ 0) else true)
  supp i :=
    if M.enabled i.succ = true ∧
        ((0 : Fin (n + 1)) ∈ M.supp i.succ → b = M.val i.succ 0)
    then Finset.univ.filter (fun j : Fin n => j.succ ∈ M.supp i.succ)
    else ∅
  val i j := M.val i.succ j.succ
  no_self i := by
    split_ifs <;> simp [M.no_self i.succ]
  empty_supp_of_disabled i hdis := by
    split_ifs with h
    · exfalso
      rcases h with ⟨hen, h0⟩
      by_cases hmem : (0 : Fin (n + 1)) ∈ M.supp i.succ
      · simp [hen, hmem, h0 hmem] at hdis
      · simp [hen, hmem] at hdis
    · rfl

theorem restrict0_inCube_iff {n : ℕ} (M : SingleAND (n + 1)) (b : ZMod 2)
    (i : Fin n) (x' : Vec n) :
    (M.restrict0 b).inCube i x' ↔ M.inCube i.succ (Fin.cons b x') := by
  simp only [inCube, restrict0]
  constructor
  · rintro ⟨hen, hval⟩
    by_cases h0 : (0 : Fin (n + 1)) ∈ M.supp i.succ
    · simp only [Bool.and_eq_true, h0, ↓reduceIte, decide_eq_true_eq] at hen
      refine ⟨hen.1, ?_⟩
      intro j
      refine Fin.cases ?_ ?_ j
      · intro _; simpa using hen.2
      · intro k hk
        have hv := hval k (by simp [hen.1, hen.2, hk])
        simpa using hv
    · simp only [Bool.and_eq_true, h0, ↓reduceIte, and_true] at hen
      refine ⟨hen, ?_⟩
      intro j
      refine Fin.cases ?_ ?_ j
      · intro hj; exact absurd hj h0
      · intro k hk
        have hv := hval k (by simp [hen, h0, hk])
        simpa using hv
  · rintro ⟨hen, hval⟩
    have h0_imp : (0 : Fin (n + 1)) ∈ M.supp i.succ → b = M.val i.succ 0 := by
      intro h0; simpa using hval 0 h0
    refine ⟨?_, ?_⟩
    · by_cases h0 : (0 : Fin (n + 1)) ∈ M.supp i.succ
      · simp [hen, h0, h0_imp h0]
      · simp [hen, h0]
    · intro j hj
      have hj' : j.succ ∈ M.supp i.succ := by
        split_ifs at hj with hc
        · exact (Finset.mem_filter.mp hj).2
        · exact absurd ⟨hen, h0_imp⟩ hc
      simpa using hval j.succ hj'

theorem restrict0_toFun {n : ℕ} (M : SingleAND (n + 1)) (b : ZMod 2) (x' : Vec n) (i : Fin n) :
    (M.restrict0 b).toFun x' i = M.toFun (Fin.cons b x') i.succ := by
  simp [toFun, indCube, restrict0_inCube_iff]

theorem restrict0_supp_card_le {n : ℕ} (M : SingleAND (n + 1)) (b : ZMod 2) (i : Fin n) :
    ((M.restrict0 b).supp i).card ≤ (M.supp i.succ).card := by
  simp only [restrict0]
  split_ifs
  · calc (Finset.univ.filter (fun j : Fin n => j.succ ∈ M.supp i.succ)).card
        = ((Finset.univ.filter (fun j : Fin n => j.succ ∈ M.supp i.succ)).image Fin.succ).card :=
            (Finset.card_image_of_injective _ (Fin.succ_injective n)).symm
      _ ≤ (M.supp i.succ).card := Finset.card_le_card (by
            intro k hk; rw [Finset.mem_image] at hk; obtain ⟨j, hj, rfl⟩ := hk
            exact (Finset.mem_filter.mp hj).2)
  · simp

/-- **Corollary D1**: If `M` is a Single-AND bijection on `Vec (n + 1)`, then `M.restrict0 b`
is a Single-AND bijection on `Vec n` for each `b : ZMod 2`. -/
theorem restrict0_bijective {n : ℕ} (M : SingleAND (n + 1))
    (hbij : Function.Bijective M.toFun) (b : ZMod 2) :
    Function.Bijective (M.restrict0 b).toFun := by
  rw [bijective_iff_activeNoCycle] at hbij ⊢
  intro z' J hJne hJact
  let z : Vec (n + 1) := Fin.cons b z'
  let J' : Finset (Fin (n + 1)) := J.image Fin.succ
  have hJ'_ne : J'.Nonempty := hJne.image Fin.succ
  have hJ'_act : ∀ i ∈ J', M.inCube i z := by
    intro i hi
    rw [Finset.mem_image] at hi
    obtain ⟨k, hk, rfl⟩ := hi
    exact (M.restrict0_inCube_iff b k z').mp (hJact k hk)
  obtain ⟨u, huJ', hu_out⟩ := hbij z J' hJ'_ne hJ'_act
  rw [Finset.mem_image] at huJ'
  obtain ⟨k, hkJ, rfl⟩ := huJ'
  refine ⟨k, hkJ, ?_⟩
  intro j hjJ hjS
  have hjS' : j.succ ∈ M.supp k.succ := by
    simp only [restrict0] at hjS
    split_ifs at hjS
    · exact (Finset.mem_filter.mp hjS).2
    · simp at hjS
  exact hu_out j.succ (Finset.mem_image_of_mem Fin.succ hjJ) hjS'

end SingleAND

/-! ### Lemma (R1): Sign Formula under Single-Variable Fixing -/

/-- **Lemma (R1)**: For `n ≥ 3` (so `n + 1 ≥ 4`), let `F : Equiv.Perm (Vec (n + 1))` have
quadratic `0`-th coordinate restricted to `x_0 = 0`, and suppose both `H_0, H_1 : Equiv.Perm (Vec n)`
agree with the restrictions of coordinates `1..n` of `F` at `x_0 = 0, 1`. Then
`sign F = sign H_0 * sign H_1`. -/
theorem sign_eq_mul_restrict0 {n : ℕ} (hn : 3 ≤ n)
    (F : Equiv.Perm (Vec (n + 1)))
    (H0 H1 : Equiv.Perm (Vec n))
    (hH0 : ∀ x' : Vec n, ∀ i : Fin n, F (Fin.cons 0 x') i.succ = H0 x' i)
    (hH1 : ∀ x' : Vec n, ∀ i : Fin n, F (Fin.cons 1 x') i.succ = H1 x' i)
    (hquad0 : IsQuad (fun x' : Vec n => F (Fin.cons 0 x') 0)) :
    Equiv.Perm.sign F = Equiv.Perm.sign H0 * Equiv.Perm.sign H1 := by
  -- Construct `G : Equiv.Perm (Vec (n + 1))` via `e : Vec (n + 1) ≃ Vec n ⊕ Vec n`
  -- so that `G = e.symm.permCongr (Equiv.Perm.sumCongr H0 H1)`!
  let e : Vec (n + 1) ≃ Vec n ⊕ Vec n :=
    { toFun := fun x => if x 0 = 0 then Sum.inl (fun i => x i.succ) else Sum.inr (fun i => x i.succ)
      invFun := Sum.elim (fun x' => (Fin.cons 0 x' : Vec (n + 1))) (fun x' => (Fin.cons 1 x' : Vec (n + 1)))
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
  let G : Equiv.Perm (Vec (n + 1)) := e.symm.permCongr (Equiv.Perm.sumCongr H0 H1)
  have hsignG : Equiv.Perm.sign G = Equiv.Perm.sign H0 * Equiv.Perm.sign H1 := by
    rw [Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
  -- Now set `T := F * G⁻¹`; show `T` is an involution fixing tail coordinates `1..n`
  -- with support of size `2 * wt(F (cons 0 ·) 0)` (divisible by `4` since `wt` is even by Lemma 0.1(3))!
  let T : Equiv.Perm (Vec (n + 1)) := F * G⁻¹
  have hGinv_cons0 : ∀ x' : Vec n, G⁻¹ (Fin.cons 0 x') = Fin.cons 0 (H0.symm x') := by
    intro x'
    change G.symm (Fin.cons 0 x') = Fin.cons 0 (H0.symm x')
    rw [Equiv.symm_apply_eq]
    simp [G, Equiv.permCongr_apply, e]
  have hGinv_cons1 : ∀ x' : Vec n, G⁻¹ (Fin.cons 1 x') = Fin.cons 1 (H1.symm x') := by
    intro x'
    change G.symm (Fin.cons 1 x') = Fin.cons 1 (H1.symm x')
    rw [Equiv.symm_apply_eq]
    simp [G, Equiv.permCongr_apply, e, show (1 : ZMod 2) ≠ 0 by decide]
  have hT_tail : ∀ y : Vec (n + 1), ∀ i : Fin n, T y i.succ = y i.succ := by
    intro y i
    let y' : Vec n := fun j => y j.succ
    have hy_cons : y = Fin.cons (y 0) y' := by funext j; refine Fin.cases rfl (fun _ => rfl) j
    rcases zmod2_eq_zero_or_one (y 0) with hy0 | hy0
    · rw [hy_cons, hy0]
      simp only [T, Equiv.Perm.mul_apply, hGinv_cons0, hH0, Equiv.apply_symm_apply, Fin.cons_succ]
    · rw [hy_cons, hy0]
      simp only [T, Equiv.Perm.mul_apply, hGinv_cons1, hH1, Equiv.apply_symm_apply, Fin.cons_succ]
  have hT_inv : ∀ y : Vec (n + 1), T (T y) = y := by
    intro y
    -- Since `T` fixes tail `y 1..n` and is injective on the 2-element fiber `{cons 0 y', cons 1 y'}`,
    -- any permutation of a 2-element set is an involution!
    let y' : Vec n := fun i => y i.succ
    have hTy_tail : ∀ i : Fin n, T y i.succ = y' i := fun i => hT_tail y i
    have hTTy_tail : ∀ i : Fin n, T (T y) i.succ = y' i := fun i => (hT_tail (T y) i).trans (hTy_tail i)
    funext i
    refine Fin.cases ?_ ?_ i
    · by_cases hfix : T y 0 = y 0
      · have hTy_eq : T y = y := by
          funext j; refine Fin.cases hfix (fun k => hTy_tail k) j
        rw [hTy_eq, hfix]
      · -- `T y 0 ≠ y 0`, so `T y 0 = y 0 + 1`; if `T (T y) 0 ≠ y 0`, then `T (T y) 0 = T y 0`,
        -- giving `T (T y) = T y`, contradicting injectivity of `T`!
        by_contra hne
        have h1 : T (T y) 0 = T y 0 := by
          rcases zmod2_eq_zero_or_one (y 0) with hy0 | hy0 <;>
          rcases zmod2_eq_zero_or_one (T y 0) with hty0 | hty0 <;>
          rcases zmod2_eq_zero_or_one (T (T y) 0) with htty0 | htty0 <;>
          simp_all
        have hTTy_eq : T (T y) = T y := by
          funext j; refine Fin.cases h1 (fun k => (hTTy_tail k).trans (hTy_tail k).symm) j
        exact hfix (congrArg (fun v => v 0) (T.injective hTTy_eq))
    · intro k; exact hTTy_tail k
  -- Support of `T` has cardinality `2 * #{y' | F (cons 0 (H0⁻¹ y')) 0 = 1} = 2 * wt(F (cons 0 ·) 0)`
  have hT_supp_card : T.support.card = 2 * (Finset.univ.filter (fun x' : Vec n => F (Fin.cons 0 x') 0 = 1)).card := by
    let S := Finset.univ.filter (fun y' : Vec n => F (Fin.cons 0 (H0.symm y')) 0 = 1)
    have hS_eq : S.card = (Finset.univ.filter (fun x' : Vec n => F (Fin.cons 0 x') 0 = 1)).card := by
      refine Finset.card_bij (fun y' _ => H0.symm y') ?_ ?_ ?_
      · intro y' hy'; simpa [S] using hy'
      · intro y₁ _ y₂ _ h; exact H0.symm.injective h
      · intro x' hx'
        refine ⟨H0 x', ?_, by simp⟩
        simpa [S] using hx'
    rw [← hS_eq]
    -- Every `y ∈ T.support` satisfies `(fun i => y i.succ) ∈ S`, and conversely both `cons 0 y'` and `cons 1 y'`
    -- are in `T.support` whenever `y' ∈ S`!
    have hmem_iff : ∀ y : Vec (n + 1), y ∈ T.support ↔ (fun i => y i.succ) ∈ S := by
      intro y
      let y' : Vec n := fun i => y i.succ
      have h0_apply : T (Fin.cons 0 y') 0 = F (Fin.cons 0 (H0.symm y')) 0 := by
        simp [T, Equiv.Perm.mul_apply, hGinv_cons0]
      have h0_mem : Fin.cons 0 y' ∈ T.support ↔ y' ∈ S := by
        simp only [Equiv.Perm.mem_support, S, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · intro hne
          have h0ne : T (Fin.cons 0 y') 0 ≠ 0 := by
            intro h0; apply hne; funext j
            refine Fin.cases (by simpa using h0) (fun k => by simpa using hT_tail (Fin.cons 0 y') k) j
          rw [h0_apply] at h0ne
          rcases zmod2_eq_zero_or_one (F (Fin.cons 0 (H0.symm y')) 0) with h | h
          · exact absurd h h0ne
          · exact h
        · intro h1 heq
          have h0 := congrArg (fun v => v 0) heq
          simp only [h0_apply, h1, Fin.cons_zero] at h0
          exact absurd h0 (by decide)
      have hy_cons : y = Fin.cons (y 0) y' := by
        funext j; refine Fin.cases rfl (fun _ => rfl) j
      rcases zmod2_eq_zero_or_one (y 0) with hy0 | hy0
      · rw [hy_cons, hy0]; exact h0_mem
      · rw [hy_cons, hy0]
        simp only [Fin.cons_succ]
        -- `T (cons 0 y') = cons 1 y'` iff `cons 0 y' ∈ T.support` iff `cons 1 y' ∈ T.support`!
        rw [← h0_mem]
        simp only [Equiv.Perm.mem_support]
        constructor
        · intro h1 h0
          have hT0 : T (Fin.cons 0 y') = Fin.cons 0 y' := h0
          have h10 : T (Fin.cons 1 y') 0 ≠ 0 := by
            intro hc
            have heq : T (Fin.cons 1 y') = T (Fin.cons 0 y') := by
              rw [hT0]; funext j; refine Fin.cases hc (fun k => by simpa using hT_tail (Fin.cons 1 y') k) j
            have h0 := congrArg (fun v => v 0) (T.injective heq)
            simp only [Fin.cons_zero] at h0
            exact absurd h0 (by decide)
          have h11 : T (Fin.cons 1 y') 0 = 1 := by
            rcases zmod2_eq_zero_or_one (T (Fin.cons 1 y') 0) with h | h
            · exact absurd h h10
            · exact h
          apply h1; funext j
          refine Fin.cases h11 (fun k => by simpa using hT_tail (Fin.cons 1 y') k) j
        · intro h0 h1
          have h01 : T (Fin.cons 0 y') 0 ≠ 1 := by
            intro hc
            have heq : T (Fin.cons 0 y') = T (Fin.cons 1 y') := by
              rw [h1]; funext j; refine Fin.cases hc (fun k => by simpa using hT_tail (Fin.cons 0 y') k) j
            have h0 := congrArg (fun v => v 0) (T.injective heq)
            simp only [Fin.cons_zero] at h0
            exact absurd h0 (by decide)
          have h00 : T (Fin.cons 0 y') 0 = 0 := by
            rcases zmod2_eq_zero_or_one (T (Fin.cons 0 y') 0) with h | h
            · exact h
            · exact absurd h h01
          apply h0; funext j
          refine Fin.cases h00 (fun k => by simpa using hT_tail (Fin.cons 0 y') k) j
    -- Bijection `T.support ≃ ZMod 2 × S`
    have hcard_prod : T.support.card = ((Finset.univ : Finset (ZMod 2)) ×ˢ S).card := by
      refine Finset.card_bij (fun y _ => (y 0, fun i => y i.succ)) ?_ ?_ ?_
      · intro y hy; exact Finset.mem_product.mpr ⟨Finset.mem_univ _, (hmem_iff y).mp hy⟩
      · intro y₁ _ y₂ _ h
        have h0 := (Prod.mk.inj h).1
        have h1 := (Prod.mk.inj h).2
        funext j; refine Fin.cases h0 (fun k => congrFun h1 k) j
      · rintro ⟨b, y'⟩ hby'
        refine ⟨Fin.cons b y', (hmem_iff (Fin.cons b y')).mpr ?_, by simp⟩
        simpa using (Finset.mem_product.mp hby').2
    rw [hcard_prod, Finset.card_product, Finset.card_univ, ZMod.card]
  have h4 : 4 ∣ T.support.card := by
    rw [hT_supp_card]
    obtain ⟨m, hm⟩ := even_wt_of_isQuad hn hquad0
    exact ⟨m, by omega⟩
  have hsignT : Equiv.Perm.sign T = 1 := sign_involution_eq_one_of_four_dvd T hT_inv h4
  have hF_eq : F = T * G := by simp [T]
  rw [hF_eq, map_mul, hsignT, one_mul, hsignG]

end Formal.Proofs.ABSC
