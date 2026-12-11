import Formal.Proofs.ABSC.QuadCore

/-!
# Theorem A++ (Exact Rank-2 Differential Parity Formula) and Theorem B (Shared-Variable Pairing)

Formalizes §4 of `proof_dirA_complete.md`:
* `HasRankLeOne` and `InRowSpan`;
* `perm_vec2_shift_dichotomy`: classification of all 24 permutations in `Equiv.Perm (Vec 2)` by
  shift signature `(4)`, `(1,1,1,1)` [even] vs `(2,2)` [odd];
* `sign_eq_one_iff_even_N4` (Theorem A++);
* `sign_eq_one_of_shared_var` (Theorem B).
-/

namespace Formal.Proofs.ABSC

open Finset

/-! ### Predicates for (H1) and `V_k` -/

def HasRankLeOne {n : ℕ} (F : Vec n → Vec n) (v : Vec n) : Prop :=
  ∃ w : Vec n, ∃ μ : Vec n → ZMod 2, ∀ x : Vec n, ∀ i : Fin n,
    bilin (fun y => F y i) v x = μ x * w i

def InRowSpan {n : ℕ} (F : Vec n → Vec n) (k : Fin n) (w : Vec n) : Prop :=
  ∃ c : Fin n → ZMod 2, w = ∑ i : Fin n, c i • rowVec (fun x => F x i) k

theorem sign_eq_one_of_hasRankLeOne {n : ℕ} (hn : 4 ≤ n)
    (F : Equiv.Perm (Vec n)) (hquad : ∀ i : Fin n, IsQuad (fun x => F x i))
    {v : Vec n} (hv : v ≠ 0) (hr : HasRankLeOne F v) :
    Equiv.Perm.sign F = 1 := by
  obtain ⟨w, μ, hrank⟩ := hr
  exact sign_eq_one_of_rank_le_one hn F hquad v hv w μ hrank

/-- Tiny fast `ZMod 2` helpers (avoid slow `simp_all` in large contexts). -/
theorem zmod2_eq_of_add_eq_zero {a b : ZMod 2} (h : a + b = 0) : a = b := by
  have h' : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
  exact h' a b h

theorem zmod2_eq_of_add_cancel {a b c : ZMod 2} (h : a + c = b + c) : a = b := by
  have h' : ∀ x y z : ZMod 2, x + z = y + z → x = y := by decide
  exact h' a b c h

theorem zmod2_eq_of_add_eq_one {a b : ZMod 2} (h : a + b = 1) : b + 1 = a := by
  have h' : ∀ x y : ZMod 2, x + y = 1 → y + 1 = x := by decide
  exact h' a b h

private theorem fin_val_two {m : ℕ} : ((2 : Fin (m + 3))).val = 2 :=
  Nat.mod_eq_of_lt (by omega : 2 < m + 3)

private theorem fin_zero_ne_two {m : ℕ} : (0 : Fin (m + 3)) ≠ 2 := by
  intro h; have := congrArg Fin.val h; rw [Fin.val_zero, fin_val_two] at this; omega

private theorem fin_one_ne_two {m : ℕ} : (1 : Fin (m + 3)) ≠ 2 := by
  intro h; have := congrArg Fin.val h; rw [Fin.val_one, fin_val_two] at this; omega

/-- Fixed-point-free involution on a `Finset` implies even cardinality. -/
theorem even_card_of_fpf_invol {α : Type*} [DecidableEq α] (s : Finset α) (f : α → α)
    (hmem : ∀ x ∈ s, f x ∈ s) (hinv : ∀ x ∈ s, f (f x) = x) (hne : ∀ x ∈ s, f x ≠ x) :
    Even s.card := by
  suffices ∀ m : ℕ, ∀ t : Finset α, t.card = m →
      (∀ x ∈ t, f x ∈ t) → (∀ x ∈ t, f (f x) = x) → (∀ x ∈ t, f x ≠ x) → Even t.card from
    this s.card s rfl hmem hinv hne
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro t hm hmt hinvt hnet
    by_cases hemp : t = ∅
    · subst hemp; simp
    · obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
      have hfx : f x ∈ t := hmt x hx
      have hne_x : f x ≠ x := hnet x hx
      let t' := (t.erase x).erase (f x)
      have hfx_er : f x ∈ t.erase x := mem_erase.mpr ⟨hne_x, hfx⟩
      have hcard' : t'.card + 2 = t.card := by
        have h1 : (t.erase x).card + 1 = t.card := card_erase_add_one hx
        have h2 : t'.card + 1 = (t.erase x).card := card_erase_add_one hfx_er
        omega
      have ht'_sub : t' ⊆ t := Subset.trans (erase_subset _ _) (erase_subset _ _)
      have hmt' : ∀ y ∈ t', f y ∈ t' := by
        intro y hy
        have hyt : y ∈ t := ht'_sub hy
        have hy_nfx : y ≠ f x := (mem_erase.mp hy).1
        have hy_nx : y ≠ x := (mem_erase.mp (mem_erase.mp hy).2).1
        refine mem_erase.mpr ⟨?_, mem_erase.mpr ⟨?_, hmt y hyt⟩⟩
        · intro h; apply hy_nx; have := congrArg f h; rw [hinvt y hyt, hinvt x hx] at this; exact this
        · intro h; apply hy_nfx; have := congrArg f h; rw [hinvt y hyt] at this; exact this
      have hev' : Even t'.card := ih t'.card (by omega) t' rfl hmt'
        (fun y hy => hinvt y (ht'_sub hy)) (fun y hy => hnet y (ht'_sub hy))
      obtain ⟨r, hr⟩ := hev'
      exact ⟨r + 1, by omega⟩

/-! ### Shift-Signature Dichotomy on `Equiv.Perm (Vec 2)` -/

def shift2 (τ : Equiv.Perm (Vec 2)) (z : Vec 2) : Vec 2 := τ z + z
def isConstShift (τ : Equiv.Perm (Vec 2)) : Prop := ∀ z1 z2 : Vec 2, shift2 τ z1 = shift2 τ z2
def isInjShift (τ : Equiv.Perm (Vec 2)) : Prop := Function.Injective (shift2 τ)

theorem vec2_card : Fintype.card (Vec 2) = 4 := by
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num

theorem vec2_add_self (v : Vec 2) : v + v = 0 := by
  funext i; exact zmod2_add_self (v i)

/-- Every permutation `τ` of `Vec 2` satisfies the exact shift-signature dichotomy:
1. `sign τ = 1 ↔ isConstShift τ ∨ isInjShift τ`
2. `¬ (isConstShift τ ∧ isInjShift τ)`
3. `Even #{z | shift2 τ z = 0} ↔ ¬ isInjShift τ`. -/
theorem perm_vec2_shift_dichotomy (τ : Equiv.Perm (Vec 2)) :
    (Equiv.Perm.sign τ = 1 ↔ isConstShift τ ∨ isInjShift τ) ∧
    (¬ (isConstShift τ ∧ isInjShift τ)) ∧
    (Even (Finset.univ.filter (fun z : Vec 2 => shift2 τ z = 0)).card ↔ ¬ isInjShift τ) := by
  have hfix_iff : ∀ z : Vec 2, shift2 τ z = 0 ↔ τ z = z := by
    intro z; simp only [shift2]
    constructor
    · intro h; funext i; exact zmod2_eq_of_add_eq_zero (congrFun h i)
    · intro h; rw [h, vec2_add_self]
  let Fset := Finset.univ.filter (fun z : Vec 2 => shift2 τ z = 0)
  have hF_eq : Fset = Finset.univ.filter (fun z : Vec 2 => τ z = z) := by
    ext z; simp [Fset, hfix_iff]
  have hnotboth : ¬ (isConstShift τ ∧ isInjShift τ) := by
    rintro ⟨hc, hi⟩
    have h01 : (0 : Vec 2) ≠ basisVec 0 := by decide
    exact h01 (hi (hc 0 (basisVec 0)))
  have hk_le : Fset.card ≤ 4 := by
    calc Fset.card ≤ (Finset.univ : Finset (Vec 2)).card := card_le_univ _
      _ = 4 := vec2_card
  have hk_ne3 : Fset.card ≠ 3 := by
    intro h3
    have hcomp : (Finset.univ \ Fset).card = 1 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, vec2_card, h3]
    obtain ⟨a, ha⟩ := card_eq_one.mp hcomp
    have ha_not : a ∉ Fset := (mem_sdiff.mp (by rw [ha]; simp)).2
    have hτa_not : τ a ∉ Fset := by
      intro hmem
      have hfix : τ (τ a) = τ a := by rw [hF_eq] at hmem; exact (mem_filter.mp hmem).2
      exact ha_not (by rw [hF_eq]; exact mem_filter.mpr ⟨mem_univ _, τ.injective hfix⟩)
    have hτa_mem : τ a ∈ Finset.univ \ Fset := mem_sdiff.mpr ⟨mem_univ _, hτa_not⟩
    rw [ha, mem_singleton] at hτa_mem
    exact ha_not (by rw [hF_eq]; exact mem_filter.mpr ⟨mem_univ _, hτa_mem⟩)
  have hcases : Fset.card = 4 ∨ Fset.card = 2 ∨ Fset.card = 1 ∨ Fset.card = 0 := by omega
  rcases hcases with h4 | h2 | h1 | h0
  · -- k = 4: identity!
    have hF_univ : Fset = Finset.univ := eq_univ_of_card Fset (by rw [h4, vec2_card])
    have hτ1 : τ = 1 := by
      ext z; have hz : z ∈ Fset := by rw [hF_univ]; exact mem_univ z
      rw [hF_eq] at hz; exact congrFun (mem_filter.mp hz).2 _
    have hc : isConstShift τ := fun z1 z2 => by simp [shift2, hτ1, vec2_add_self]
    have hni : ¬ isInjShift τ := fun hi => hnotboth ⟨hc, hi⟩
    refine ⟨?_, hnotboth, ?_⟩
    · exact ⟨fun _ => Or.inl hc, fun _ => by simp [hτ1]⟩
    · change Even Fset.card ↔ ¬ isInjShift τ
      rw [h4]; exact ⟨fun _ => hni, fun _ => ⟨2, rfl⟩⟩
  · -- k = 2: single transposition `swap a b`
    have hcomp : (Finset.univ \ Fset).card = 2 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, vec2_card, h2]
    obtain ⟨a, b, hab, hpair⟩ := card_eq_two.mp hcomp
    have ha_not : a ∉ Fset := (mem_sdiff.mp (by rw [hpair]; simp)).2
    have hb_not : b ∉ Fset := (mem_sdiff.mp (by rw [hpair]; simp)).2
    have hτa_mem : τ a ∈ ({a, b} : Finset (Vec 2)) := by
      rw [← hpair, mem_sdiff]; refine ⟨mem_univ _, fun hm => ?_⟩
      rw [hF_eq] at hm; exact ha_not (by rw [hF_eq]; exact mem_filter.mpr ⟨mem_univ _, τ.injective (mem_filter.mp hm).2⟩)
    have hτa_ne : τ a ≠ a := fun h => ha_not (by rw [hF_eq]; exact mem_filter.mpr ⟨mem_univ _, h⟩)
    have hτa : τ a = b := by simp only [mem_insert, mem_singleton] at hτa_mem; exact hτa_mem.resolve_left hτa_ne
    have hτb_mem : τ b ∈ ({a, b} : Finset (Vec 2)) := by
      rw [← hpair, mem_sdiff]; refine ⟨mem_univ _, fun hm => ?_⟩
      rw [hF_eq] at hm; exact hb_not (by rw [hF_eq]; exact mem_filter.mpr ⟨mem_univ _, τ.injective (mem_filter.mp hm).2⟩)
    have hτb_ne : τ b ≠ b := fun h => hb_not (by rw [hF_eq]; exact mem_filter.mpr ⟨mem_univ _, h⟩)
    have hτb : τ b = a := by simp only [mem_insert, mem_singleton] at hτb_mem; exact hτb_mem.resolve_right hτb_ne
    have hτ_eq : τ = Equiv.swap a b := by
      ext z i
      by_cases hza : z = a
      · subst hza; simp [hτa]
      · by_cases hzb : z = b
        · subst hzb; simp [hτb]
        · have hzF : z ∈ Fset := by
            by_contra hnot
            have : z ∈ ({a, b} : Finset (Vec 2)) := by rw [← hpair]; exact mem_sdiff.mpr ⟨mem_univ _, hnot⟩
            simp [hza, hzb] at this
          rw [hF_eq] at hzF
          simp [(mem_filter.mp hzF).2, Equiv.swap_apply_of_ne_of_ne hza hzb]
    have hsign : Equiv.Perm.sign τ = -1 := by rw [hτ_eq, Equiv.Perm.sign_swap hab]
    have hnc : ¬ isConstShift τ := by
      intro hc
      obtain ⟨c, hcF⟩ := card_pos.mp (by omega : 0 < Fset.card)
      have hsc : shift2 τ c = 0 := (mem_filter.mp hcF).2
      have hsa : shift2 τ a = 0 := (hc a c).trans hsc
      exact ha_not (mem_filter.mpr ⟨mem_univ _, hsa⟩)
    have hni : ¬ isInjShift τ := by
      intro hi
      have hEq : shift2 τ a = shift2 τ b := by simp [shift2, hτa, hτb, add_comm]
      exact hab (hi hEq)
    refine ⟨?_, hnotboth, ?_⟩
    · simp [hsign, hnc, hni]
    · change Even Fset.card ↔ ¬ isInjShift τ
      rw [h2]; exact ⟨fun _ => hni, fun _ => ⟨1, rfl⟩⟩
  · -- k = 1: 3-cycle!
    obtain ⟨d, hd⟩ := card_eq_one.mp h1
    have hcomp : (Finset.univ \ Fset).card = 3 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, vec2_card, h1]
    obtain ⟨a, b, c, hab, hac, hbc, htrip⟩ := card_eq_three.mp hcomp
    have hd_fix : τ d = d := by
      have : d ∈ Fset := by rw [hd]; simp
      rw [hF_eq] at this; exact (mem_filter.mp this).2
    have hnot_fix : ∀ x ∈ ({a, b, c} : Finset (Vec 2)), τ x ≠ x := by
      intro x hx hfx
      have hxF : x ∈ Fset := by rw [hF_eq]; exact mem_filter.mpr ⟨mem_univ _, hfx⟩
      exact (mem_sdiff.mp (htrip.symm ▸ hx)).2 hxF
    have hmaps3 : ∀ x ∈ ({a, b, c} : Finset (Vec 2)), τ x ∈ ({a, b, c} : Finset (Vec 2)) := by
      intro x hx
      rw [← htrip, mem_sdiff]; refine ⟨mem_univ _, fun h => ?_⟩
      rw [hd, mem_singleton] at h
      have hxd : x = d := τ.injective (h.trans hd_fix.symm)
      exact hnot_fix x hx (hxd ▸ hd_fix)
    have hτa_mem := hmaps3 a (by simp)
    have hτa_ne := hnot_fix a (by simp)
    simp only [mem_insert, mem_singleton] at hτa_mem
    have hτa_bc : τ a = b ∨ τ a = c := hτa_mem.resolve_left hτa_ne
    have h3cyc : ∀ x y z : Vec 2, x ≠ y → x ≠ z → y ≠ z →
        ({x, y, z} : Finset (Vec 2)) = Finset.univ \ Fset →
        τ x = y → τ y = z → τ z = x →
        Equiv.Perm.sign τ = 1 ∧ isInjShift τ := by
      intro x y z hxy hxz hyz hset h1' h2' h3'
      have hτ_eq : τ = Equiv.swap x y * Equiv.swap y z := by
        ext u i
        by_cases hux : u = x
        · subst hux; rw [h1', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hxy hxz, Equiv.swap_apply_left]
        · by_cases huy : u = y
          · subst huy; rw [h2', Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hxz.symm hyz.symm]
          · by_cases huz : u = z
            · subst huz; rw [h3', Equiv.Perm.mul_apply, Equiv.swap_apply_right, Equiv.swap_apply_right]
            · have huF : u ∈ Fset := by
                by_contra hn; have : u ∈ ({x, y, z} : Finset (Vec 2)) := by
                  rw [hset]; exact mem_sdiff.mpr ⟨mem_univ _, hn⟩
                simp [hux, huy, huz] at this
              rw [hF_eq] at huF
              rw [(mem_filter.mp huF).2, Equiv.Perm.mul_apply,
                Equiv.swap_apply_of_ne_of_ne huy huz, Equiv.swap_apply_of_ne_of_ne hux huy]
      have hsign : Equiv.Perm.sign τ = 1 := by
        rw [hτ_eq, map_mul, Equiv.Perm.sign_swap hxy, Equiv.Perm.sign_swap hyz]; decide
      have hinj : isInjShift τ := by
        intro u v huv
        have hsd : shift2 τ d = 0 := by simp [shift2, hd_fix, vec2_add_self]
        have hsx : shift2 τ x = y + x := by simp [shift2, h1']
        have hsy : shift2 τ y = z + y := by simp [shift2, h2']
        have hsz : shift2 τ z = x + z := by simp [shift2, h3']
        have hall : ∀ u : Vec 2, u = d ∨ u = x ∨ u = y ∨ u = z := by
          intro u
          by_cases huF : u ∈ Fset
          · left; rw [hd, mem_singleton] at huF; exact huF
          · right; have : u ∈ ({x, y, z} : Finset (Vec 2)) := by
              rw [hset]; exact mem_sdiff.mpr ⟨mem_univ _, huF⟩
            simpa using this
        have hne0 : ∀ p q : Vec 2, p ≠ q → p + q ≠ 0 := fun p q hpq h =>
          hpq (funext fun i => zmod2_eq_of_add_eq_zero (congrFun h i))
        have hcancel : ∀ p q r : Vec 2, p + q = r + q → p = r := fun p q r h =>
          funext fun i => zmod2_eq_of_add_cancel (congrFun h i)
        rcases hall u with hu | hu | hu | hu <;> rcases hall v with hv | hv | hv | hv <;> rw [hu, hv] at huv ⊢
        · rw [hsd, hsx] at huv; exact absurd huv.symm (hne0 y x hxy.symm)
        · rw [hsd, hsy] at huv; exact absurd huv.symm (hne0 z y hyz.symm)
        · rw [hsd, hsz] at huv; exact absurd huv.symm (hne0 x z hxz)
        · rw [hsx, hsd] at huv; exact absurd huv (hne0 y x hxy.symm)
        · rw [hsx, hsy, add_comm y x] at huv; exact absurd (hcancel x y z huv) hxz
        · rw [hsx, hsz, add_comm x z] at huv; exact absurd (hcancel y x z huv) hyz
        · rw [hsy, hsd] at huv; exact absurd huv (hne0 z y hyz.symm)
        · rw [hsy, hsx, add_comm y x] at huv; exact absurd (hcancel z y x huv) hxz.symm
        · rw [hsy, hsz, add_comm z y] at huv; exact absurd (hcancel y z x huv) hxy.symm
        · rw [hsz, hsd] at huv; exact absurd huv (hne0 x z hxz)
        · rw [hsz, hsx, add_comm x z] at huv; exact absurd (hcancel z x y huv) hyz.symm
        · rw [hsz, hsy, add_comm z y] at huv; exact absurd (hcancel x z y huv) hxy
      exact ⟨hsign, hinj⟩
    have ⟨hsign, hinj⟩ : Equiv.Perm.sign τ = 1 ∧ isInjShift τ := by
      rcases hτa_bc with hτa | hτa
      · have hτb_mem := hmaps3 b (by simp)
        have hτb_ne := hnot_fix b (by simp)
        have hτb : τ b = c := by
          simp only [mem_insert, mem_singleton] at hτb_mem
          rcases hτb_mem with hba | hbb | hbc'
          · exfalso
            have hτc_mem := hmaps3 c (by simp)
            have hτc_ne := hnot_fix c (by simp)
            simp only [mem_insert, mem_singleton] at hτc_mem
            rcases hτc_mem with hc1 | hc2 | hc3
            · exact hbc (τ.injective (hba.trans hc1.symm))
            · exact hac (τ.injective (hτa.trans hc2.symm))
            · exact hτc_ne hc3
          · exact absurd hbb hτb_ne
          · exact hbc'
        have hτc : τ c = a := by
          have hτc_mem := hmaps3 c (by simp)
          have hτc_ne := hnot_fix c (by simp)
          simp only [mem_insert, mem_singleton] at hτc_mem
          rcases hτc_mem with hc1 | hc2 | hc3
          · exact hc1
          · exact absurd (τ.injective (hτa.trans hc2.symm)) hac
          · exact absurd hc3 hτc_ne
        exact h3cyc a b c hab hac hbc htrip.symm hτa hτb hτc
      · have hτc : τ c = b := by
          have hτc_mem := hmaps3 c (by simp)
          have hτc_ne := hnot_fix c (by simp)
          simp only [mem_insert, mem_singleton] at hτc_mem
          rcases hτc_mem with hc1 | hc2 | hc3
          · exfalso
            have hτb_mem := hmaps3 b (by simp)
            have hτb_ne := hnot_fix b (by simp)
            simp only [mem_insert, mem_singleton] at hτb_mem
            rcases hτb_mem with hb1 | hb2 | hb3
            · exact hbc (τ.injective (hb1.trans hc1.symm))
            · exact hτb_ne hb2
            · exact hab (τ.injective (hτa.trans hb3.symm))
          · exact hc2
          · exact absurd hc3 hτc_ne
        have hτb : τ b = a := by
          have hτb_mem := hmaps3 b (by simp)
          have hτb_ne := hnot_fix b (by simp)
          simp only [mem_insert, mem_singleton] at hτb_mem
          rcases hτb_mem with hb1 | hb2 | hb3
          · exact hb1
          · exact absurd hb2 hτb_ne
          · exact absurd (τ.injective (hτa.trans hb3.symm)) hab
        exact h3cyc a c b hac hab hbc.symm (by rw [htrip]; ext u; simp; tauto) hτa hτc hτb
    refine ⟨?_, hnotboth, ?_⟩
    · simp [hsign, hinj]
    · change Even Fset.card ↔ ¬ isInjShift τ
      rw [h1]; exact ⟨fun h => by obtain ⟨r, hr⟩ := h; omega, fun hn => absurd hinj hn⟩
  · -- k = 0: fixed-point-free involution (translation, even) or 4-cycle (odd)!
    have hnofix : ∀ z : Vec 2, τ z ≠ z := by
      intro z h
      have hzF : z ∈ Fset := by rw [hF_eq]; exact mem_filter.mpr ⟨mem_univ _, h⟩
      rw [card_eq_zero] at h0; rw [h0] at hzF; exact notMem_empty z hzF
    have hni : ¬ isInjShift τ := by
      intro hi
      have him : Finset.univ.image (shift2 τ) ⊆ Finset.univ.erase (0 : Vec 2) := by
        intro y hy
        rw [mem_image] at hy; obtain ⟨z, _, rfl⟩ := hy
        refine mem_erase.mpr ⟨fun h => hnofix z ((hfix_iff z).mp h), mem_univ _⟩
      have hcard := card_le_card him
      rw [card_image_of_injective _ hi, card_erase_of_mem (mem_univ _), card_univ, vec2_card] at hcard
      omega
    by_cases hinv : ∀ z : Vec 2, τ (τ z) = z
    · let c := τ 0
      have hc0 : c ≠ 0 := hnofix 0
      have hτc : τ c = 0 := hinv 0
      have htrans : ∀ z : Vec 2, τ z = z + c := by
        intro z
        by_cases hz0 : z = 0
        · subst hz0; simp [c]
        · by_cases hzc : z = c
          · subst hzc; simp [hτc, vec2_add_self]
          · have hτz0 : τ z ≠ 0 := fun h => hzc (τ.injective (h.trans hτc.symm))
            have hτzc : τ z ≠ c := fun h => hz0 (τ.injective h)
            have hτzz : τ z ≠ z := hnofix z
            have hzc_ne0 : z + c ≠ 0 := fun h => hzc (funext fun i => zmod2_eq_of_add_eq_zero (congrFun h i))
            have hzc_nec : z + c ≠ c := fun h => hz0 (funext fun i => add_eq_right.mp (congrFun h i))
            have hzc_nez : z + c ≠ z := fun h => hc0 (funext fun i => add_eq_left.mp (congrFun h i))
            have huniv4 : ({0, c, z, z + c} : Finset (Vec 2)) = Finset.univ := by
              apply eq_univ_of_card
              rw [card_insert_of_notMem (by simp [hc0.symm, Ne.symm hz0, hzc_ne0.symm]),
                  card_insert_of_notMem (by simp [Ne.symm hzc, hzc_nec.symm]),
                  card_insert_of_notMem (by simp [hzc_nez.symm]), card_singleton, vec2_card]
            have hmem : τ z ∈ ({0, c, z, z + c} : Finset (Vec 2)) := by rw [huniv4]; exact mem_univ _
            simp only [mem_insert, mem_singleton] at hmem
            rcases hmem with h | h | h | h
            · exact absurd h hτz0
            · exact absurd h hτzc
            · exact absurd h hτzz
            · exact h
      have hc_shift : isConstShift τ := fun z1 z2 => by
        simp only [shift2, htrans]
        funext i; simp only [Pi.add_apply]
        calc z1 i + c i + z1 i = (z1 i + z1 i) + c i := by ring
          _ = (z2 i + z2 i) + c i := by rw [zmod2_add_self, zmod2_add_self]
          _ = z2 i + c i + z2 i := by ring
      have h4supp : 4 ∣ τ.support.card := by
        have hsupp : τ.support = Finset.univ := by ext z; simp [Equiv.Perm.mem_support, hnofix z]
        rw [hsupp, card_univ, vec2_card]
      have hsign : Equiv.Perm.sign τ = 1 := sign_involution_eq_one_of_four_dvd τ hinv h4supp
      refine ⟨?_, hnotboth, ?_⟩
      · simp [hsign, hc_shift]
      · change Even Fset.card ↔ ¬ isInjShift τ
        rw [h0]; exact ⟨fun _ => hni, fun _ => ⟨0, rfl⟩⟩
    · -- 4-cycle: `∃ a, τ (τ a) ≠ a`!
      push Not at hinv
      obtain ⟨a, ha2⟩ := hinv
      let b := τ a; let c := τ b; let d := τ c
      have hab : a ≠ b := (hnofix a).symm
      have hbc : b ≠ c := (hnofix b).symm
      have hac : a ≠ c := ha2.symm
      have hcd : c ≠ d := (hnofix c).symm
      have hbd : b ≠ d := fun h => hac (τ.injective h)
      have had : a ≠ d := by
        intro h
        have h3 : ({a, b, c} : Finset (Vec 2)).card = 3 := by
          rw [card_insert_of_notMem (by simp [hab, hac]),
              card_insert_of_notMem (by simp [hbc]), card_singleton]
        have hlt : ({a, b, c} : Finset (Vec 2)).card < (Finset.univ : Finset (Vec 2)).card := by
          rw [h3, card_univ, vec2_card]; omega
        obtain ⟨e, _, he⟩ := exists_mem_notMem_of_card_lt_card hlt
        have he_ne : e ≠ a ∧ e ≠ b ∧ e ≠ c := by simpa using he
        have hτe_ne : τ e ≠ a ∧ τ e ≠ b ∧ τ e ≠ c := by
          refine ⟨fun h1 => he_ne.2.2 (τ.injective (h1.trans h)),
                  fun h1 => he_ne.1 (τ.injective h1),
                  fun h1 => he_ne.2.1 (τ.injective h1)⟩
        have huniv4 : ({a, b, c, e} : Finset (Vec 2)) = Finset.univ := by
          apply eq_univ_of_card
          rw [card_insert_of_notMem (by simp [hab, hac, he_ne.1.symm]),
              card_insert_of_notMem (by simp [hbc, he_ne.2.1.symm]),
              card_insert_of_notMem (by simp [he_ne.2.2.symm]), card_singleton, vec2_card]
        have hmem : τ e ∈ ({a, b, c, e} : Finset (Vec 2)) := by rw [huniv4]; exact mem_univ _
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h1 | h1 | h1 | h1
        · exact hτe_ne.1 h1
        · exact hτe_ne.2.1 h1
        · exact hτe_ne.2.2 h1
        · exact hnofix e h1
      have huniv4 : ({a, b, c, d} : Finset (Vec 2)) = Finset.univ := by
        apply eq_univ_of_card
        rw [card_insert_of_notMem (by simp [hab, hac, had]),
            card_insert_of_notMem (by simp [hbc, hbd]),
            card_insert_of_notMem (by simp [hcd]), card_singleton, vec2_card]
      have hτd : τ d = a := by
        have hmem : τ d ∈ ({a, b, c, d} : Finset (Vec 2)) := by rw [huniv4]; exact mem_univ _
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with h1 | h1 | h1 | h1
        · exact h1
        · exact absurd (τ.injective h1) had.symm
        · exact absurd (τ.injective h1) hbd.symm
        · exact absurd h1 (hnofix d)
      have hnc : ¬ isConstShift τ := by
        intro hc
        have h1 : τ b + b = b + a := by simpa [shift2, b] using hc b a
        have h2 : τ b = a := funext fun i => zmod2_eq_of_add_cancel (by
          have hi := congrFun h1 i; simp only [Pi.add_apply] at hi; rw [add_comm (b i) (a i)] at hi; exact hi)
        exact ha2 h2
      have hτ_eq : τ = Equiv.swap a b * (Equiv.swap b c * Equiv.swap c d) := by
        ext u i
        have hmem : u ∈ ({a, b, c, d} : Finset (Vec 2)) := by rw [huniv4]; exact mem_univ _
        simp only [mem_insert, mem_singleton] at hmem
        rcases hmem with rfl | rfl | rfl | rfl
        · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_of_ne_of_ne hab hac,
            Equiv.swap_apply_left]
        · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            Equiv.swap_apply_of_ne_of_ne hbc hbd, Equiv.swap_apply_left,
            Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
        · rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbd.symm hcd.symm,
            Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm]
        · rw [hτd, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
            Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right]
      have hsign : Equiv.Perm.sign τ = -1 := by
        rw [hτ_eq, map_mul, map_mul, Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hbc,
            Equiv.Perm.sign_swap hcd]; decide
      refine ⟨?_, hnotboth, ?_⟩
      · simp [hsign, hnc, hni]
      · change Even Fset.card ↔ ¬ isInjShift τ
        rw [h0]; exact ⟨fun _ => hni, fun _ => ⟨0, rfl⟩⟩

/-! ### Fiberwise Sign Decomposition for Permutations Fixing Tail Coordinates -/

theorem sign_fiberwise_vec2 {m : ℕ} (U : Equiv.Perm (Vec (m + 2)))
    (hfix : ∀ y : Vec (m + 2), ∀ j : Fin m, U y j.succ.succ = y j.succ.succ) :
    let fiberPerm : Vec m → Equiv.Perm (Vec 2) := fun y'' =>
      let toF : Vec 2 → Vec 2 := fun z =>
        let y : Vec (m + 2) := Fin.cons (z 0) (Fin.cons (z 1) y'')
        fun i => if i = 0 then U y 0 else U y 1
      have hinj : Function.Injective toF := by
        intro z1 z2 h
        have hUeq : U (Fin.cons (z1 0) (Fin.cons (z1 1) y'')) =
            U (Fin.cons (z2 0) (Fin.cons (z2 1) y'')) := by
          funext k
          refine Fin.cases ?_ (fun k1 => Fin.cases ?_ (fun j => ?_) k1) k
          · simpa [toF] using congrFun h 0
          · simpa [toF] using congrFun h 1
          · rw [hfix, hfix]; simp
        have hcons := U.injective hUeq
        funext i; fin_cases i
        · simpa using congrFun hcons 0
        · simpa using congrFun hcons 1
      Equiv.ofBijective toF ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
    Equiv.Perm.sign U = ∏ y'' : Vec m, Equiv.Perm.sign (fiberPerm y'') := by
  intro fiberPerm
  let e : Vec (m + 2) ≃ Vec m × Vec 2 :=
    { toFun := fun y => (fun j => y j.succ.succ, fun i => if i = 0 then y 0 else y 1)
      invFun := fun p => Fin.cons (p.2 0) (Fin.cons (p.2 1) p.1)
      left_inv := fun y => by
        funext k; refine Fin.cases (by simp) (fun k1 => Fin.cases (by simp) (fun j => by simp) k1) k
      right_inv := fun ⟨y'', z⟩ => by
        ext i
        · simp
        · fin_cases i <;> simp }
  let Up : Equiv.Perm (Vec m × Vec 2) := e.permCongr U
  have hsignU : Equiv.Perm.sign U = Equiv.Perm.sign Up := (Equiv.Perm.sign_permCongr e U).symm
  rw [hsignU]
  have hUp_apply : ∀ p : Vec m × Vec 2, Up p = (p.1, fiberPerm p.1 p.2) := by
    rintro ⟨y'', z⟩
    ext i
    · simp only [Up, Equiv.permCongr_apply, e, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      simpa using hfix (Fin.cons (z 0) (Fin.cons (z 1) y'')) i
    · rfl
  let singleFiber (y'' : Vec m) (τ : Equiv.Perm (Vec 2)) : Equiv.Perm (Vec m × Vec 2) :=
    { toFun := fun p => if p.1 = y'' then (p.1, τ p.2) else p
      invFun := fun p => if p.1 = y'' then (p.1, τ.symm p.2) else p
      left_inv := fun ⟨a, z⟩ => by by_cases h : a = y'' <;> simp [h]
      right_inv := fun ⟨a, z⟩ => by by_cases h : a = y'' <;> simp [h] }
  have hsign_single : ∀ (y'' : Vec m) (τ : Equiv.Perm (Vec 2)),
      Equiv.Perm.sign (singleFiber y'' τ) = Equiv.Perm.sign τ := by
    intro y'' τ
    let eS : Vec m × Vec 2 ≃ Vec 2 ⊕ {p : Vec m × Vec 2 // p.1 ≠ y''} :=
      { toFun := fun p => if h : p.1 = y'' then Sum.inl p.2 else Sum.inr ⟨p, h⟩
        invFun := Sum.elim (fun z => (y'', z)) (fun q => q.1)
        left_inv := fun ⟨a, z⟩ => by by_cases h : a = y'' <;> simp [h]
        right_inv := fun s => by rcases s with z | ⟨⟨a, z⟩, h⟩; simp; simp [h] }
    have hconj : singleFiber y'' τ = eS.symm.permCongr (Equiv.Perm.sumCongr τ 1) := by
      ext ⟨a, z⟩
      · by_cases h : a = y'' <;> simp [singleFiber, Equiv.permCongr_apply, eS, h]
      · by_cases h : a = y'' <;> simp [singleFiber, Equiv.permCongr_apply, eS, h]
    rw [hconj, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr, map_one, mul_one]
  let mkOn (S : Finset (Vec m)) : Equiv.Perm (Vec m × Vec 2) :=
    { toFun := fun p => if p.1 ∈ S then (p.1, fiberPerm p.1 p.2) else p
      invFun := fun p => if p.1 ∈ S then (p.1, (fiberPerm p.1).symm p.2) else p
      left_inv := fun ⟨a, z⟩ => by by_cases h : a ∈ S <;> simp [h]
      right_inv := fun ⟨a, z⟩ => by by_cases h : a ∈ S <;> simp [h] }
  have hmk_sign : ∀ S : Finset (Vec m),
      Equiv.Perm.sign (mkOn S) = ∏ y'' ∈ S, Equiv.Perm.sign (fiberPerm y'') := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have h1 : mkOn ∅ = 1 := by ext ⟨a, z⟩ <;> simp [mkOn]
      simp [h1]
    | insert y'' S hyS ih =>
      have hmul : mkOn (insert y'' S) = singleFiber y'' (fiberPerm y'') * mkOn S := by
        ext ⟨a, z⟩
        · by_cases ha : a = y''
          · subst ha; simp [mkOn, singleFiber, Equiv.Perm.mul_apply, hyS]
          · by_cases haS : a ∈ S <;> simp [mkOn, singleFiber, Equiv.Perm.mul_apply, ha, haS]
        · by_cases ha : a = y''
          · subst ha; simp [mkOn, singleFiber, Equiv.Perm.mul_apply, hyS]
          · by_cases haS : a ∈ S <;> simp [mkOn, singleFiber, Equiv.Perm.mul_apply, ha, haS]
      rw [hmul, map_mul, hsign_single, ih, Finset.prod_insert hyS]
  have hUp_eq : Up = mkOn Finset.univ := by
    ext ⟨a, z⟩
    · simp [hUp_apply, mkOn]
    · simp [hUp_apply, mkOn]
  rw [hUp_eq, hmk_sign]

/-! ### Theorem A++ (Exact Rank-2 Differential Parity Formula) -/

/-- Coordinates outside `depCoords F k`. -/
abbrev OutsideCoords {n : ℕ} (F : Vec n → Vec n) (k : Fin n) :=
  {i : Fin n // i ∉ depCoords F k}

/-- The fiber `S(y'')` of coordinates outside `I_k` at fixed `x k = 0`. -/
noncomputable def fiberOutside {n : ℕ} (F : Vec n → Vec n) (k : Fin n)
    (y'' : OutsideCoords F k → ZMod 2) : Finset (Vec n) :=
  Finset.univ.filter (fun x : Vec n => x k = 0 ∧ ∀ i : OutsideCoords F k, F x i.1 = y'' i)

/-- The set `C_4(k)` of outputs `y''` on which every `w ∈ V_k` has constant dot product on `S(y'')`. -/
noncomputable def constFibers {n : ℕ} (F : Vec n → Vec n) (k : Fin n) :
    Finset (OutsideCoords F k → ZMod 2) :=
  letI := Classical.decPred (fun y'' : OutsideCoords F k → ZMod 2 =>
    ∀ x1 ∈ fiberOutside F k y'', ∀ x2 ∈ fiberOutside F k y'',
      ∀ w : Vec n, InRowSpan F k w → dot w x1 = dot w x2)
  Finset.univ.filter (fun y'' =>
    ∀ x1 ∈ fiberOutside F k y'', ∀ x2 ∈ fiberOutside F k y'',
      ∀ w : Vec n, InRowSpan F k w → dot w x1 = dot w x2)

/-- **Theorem A++**: For `n ≥ 4`, a strictly 3-regular bijection `F` on `Vec n`, and `k : Fin n`
with `¬ HasRankLeOne F (basisVec k)`, `sign F = 1 ↔ Even (constFibers F k).card`. -/
theorem sign_eq_one_iff_even_N4 {n : ℕ} (hn : 4 ≤ n)
    (F : Equiv.Perm (Vec n))
    (hreg : Strictly3Reg F)
    (k : Fin n)
    (hrank2 : ¬ HasRankLeOne F (basisVec k)) :
    Equiv.Perm.sign F = 1 ↔ Even (constFibers F k).card := by
  have hquad : ∀ i : Fin n, IsQuad (fun x => F x i) := fun i =>
    isQuad_of_balanced_le3 (by omega) (balanced_coord_of_perm (by omega) F i) (by rw [hreg.1 i])
      (dependsOnVec_essSupport _)
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  have hm1 : 1 ≤ m := by omega
  let Ik := depCoords F k
  have hIk3 : Ik.card = 3 := hreg.2 k
  obtain ⟨i0, i1, i2, hi01, hi02, hi12, hIk_eq⟩ := Finset.card_eq_three.mp hIk3
  let u : Vec (m + 3) := fun i => F (basisVec k) i + F 0 i
  let Bk : Vec (m + 3) → Vec (m + 3) := fun x i => bilin (fun y => F y i) (basisVec k) x
  have hu_supp : ∀ i, i ∉ Ik → u i = 0 := by
    intro i hi
    have hnot : k ∉ essSupport (fun y => F y i) := by simpa [Ik, depCoords] using hi
    have hno : F (basisVec k) i = F 0 i := by
      by_contra h; exact hnot ((mem_essSupport _ k).mpr ⟨0, by simpa using h⟩)
    simp [u, hno, zmod2_add_self]
  have hBk_supp : ∀ x i, i ∉ Ik → Bk x i = 0 := by
    intro x i hi
    have hnot : k ∉ essSupport (fun y => F y i) := by simpa [Ik, depCoords] using hi
    rw [show Bk x i = bilin (fun y => F y i) (basisVec k) x from rfl,
        isQuad_bilin_eq_dot_rowVec (hquad i), rowVec_eq_zero_of_not_mem_essSupport hnot]
    simp [dot]
  have hu_ne : u ≠ 0 := by
    intro h
    have hEq : F (basisVec k) = F 0 := funext fun i => zmod2_eq_of_add_eq_zero (congrFun h i)
    have := congrFun (F.injective hEq) k; simp [basisVec] at this
  have hBk_neu : ∀ x, Bk x ≠ u := by
    intro x hEq
    have hFx : F (x + basisVec k) = F x := by
      funext i
      have hi := congrFun hEq i
      have h4 : ∀ a b c d : ZMod 2, a + b + c + d = c + d → a = b := by decide
      exact h4 _ _ _ _ hi
    have h0 := congrFun (F.injective hFx) k
    simp only [Pi.add_apply, basisVec, Pi.single_eq_same] at h0
    rcases zmod2_eq_zero_or_one (x k) with h | h <;> rw [h] at h0 <;> revert h0 <;> decide
  have hBk_add : ∀ x y, Bk (x + y) = Bk x + Bk y := fun x y => by
    funext i; exact isQuad_bilin_add_right (hquad i) (basisVec k) x y
  have hex_w12 : ∃ w1 w2 : Vec (m + 3),
      (∃ x1, Bk x1 = w1) ∧ (∃ x2, Bk x2 = w2) ∧
      w1 ≠ 0 ∧ w2 ≠ 0 ∧ w1 ≠ w2 ∧
      (∀ x, Bk x = 0 ∨ Bk x = w1 ∨ Bk x = w2 ∨ Bk x = w1 + w2) := by
    have hex1 : ∃ x1, Bk x1 ≠ 0 := by
      by_contra hall; push Not at hall
      exact hrank2 ⟨0, fun _ => 0, fun x i => by simpa [Bk] using congrFun (hall x) i⟩
    obtain ⟨x1, hx1⟩ := hex1
    let w1 := Bk x1
    have hex2 : ∃ x2, Bk x2 ≠ 0 ∧ Bk x2 ≠ w1 := by
      by_contra hall; push Not at hall
      let μ : Vec (m + 3) → ZMod 2 := fun x => if Bk x = 0 then 0 else 1
      apply hrank2; refine ⟨w1, μ, fun x i => ?_⟩
      by_cases hx0 : Bk x = 0
      · simp only [μ, hx0, ↓reduceIte, zero_mul]; exact congrFun hx0 i
      · have hxw : Bk x = w1 := hall x hx0
        simp only [μ, hx0, ↓reduceIte, one_mul]; exact congrFun hxw i
    obtain ⟨x2, hx20, hx21⟩ := hex2
    let w2 := Bk x2
    refine ⟨w1, w2, ⟨x1, rfl⟩, ⟨x2, rfl⟩, hx1, hx20, hx21.symm, ?_⟩
    have hnot_coset : ∀ (x : Vec (m + 3)) (c1 c2 : ZMod 2), Bk x ≠ u + c1 • w1 + c2 • w2 := by
      intro x c1 c2 hEq
      have hsm : ∀ (c : ZMod 2) (z : Vec (m + 3)), Bk (c • z) = c • Bk z := by
        intro c z; rcases zmod2_eq_zero_or_one c with rfl | rfl
        · funext i; simp [Bk, bilin_zero_right]
        · simp
      have hsum : Bk (x + c1 • x1 + c2 • x2) = u := by
        rw [hBk_add, hBk_add, hsm, hsm]
        change Bk x + c1 • w1 + c2 • w2 = u
        rw [hEq]; funext i; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        calc u i + c1 * w1 i + c2 * w2 i + c1 * w1 i + c2 * w2 i
            = u i + (c1 * w1 i + c1 * w1 i) + (c2 * w2 i + c2 * w2 i) := by ring
          _ = u i := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
      exact hBk_neu _ hsum
    have hindep : ∀ a b c : ZMod 2, a • u + b • w1 + c • w2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
      intro a b c h
      rcases zmod2_eq_zero_or_one a with rfl | rfl
      · rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · exact ⟨rfl, rfl, rfl⟩
        · simp at h; exact absurd h hx20
        · simp at h; exact absurd h hx1
        · simp only [zero_smul, zero_add, one_smul] at h
          exfalso; exact hx21.symm (funext fun i => zmod2_eq_of_add_eq_zero (congrFun h i))
      · exfalso; apply hnot_coset 0 b c
        have hBk0 : Bk 0 = 0 := by funext i; simp [Bk, bilin_zero_right]
        rw [hBk0]; symm; simpa using h
    let Ssub : Finset (Vec (m + 3)) := Finset.univ.filter (fun v => ∀ i ∉ Ik, v i = 0)
    have hSsub_card : Ssub.card = 8 := by
      have hbij : Ssub.card = Fintype.card (Ik → ZMod 2) := by
        rw [← card_univ]
        refine card_bij (fun v _ => fun i : Ik => v i.1) (fun _ _ => mem_univ _) ?_ ?_
        · intro v1 hv1 v2 hv2 h
          simp only [Ssub, mem_filter, mem_univ, true_and] at hv1 hv2
          funext i; by_cases hi : i ∈ Ik; exact congrFun h ⟨i, hi⟩; rw [hv1 i hi, hv2 i hi]
        · intro f _
          refine ⟨fun i => if hi : i ∈ Ik then f ⟨i, hi⟩ else 0, ?_, ?_⟩
          · simp only [Ssub, mem_filter, mem_univ, true_and]; intro i hi; simp [hi]
          · funext ⟨i, hi⟩; simp [hi]
      rw [hbij, Fintype.card_fun, ZMod.card, Fintype.card_coe, hIk3]; norm_num
    let comb : Vec 3 → Vec (m + 3) := fun t => t 0 • u + t 1 • w1 + t 2 • w2
    have hcomb_inj : Function.Injective comb := by
      intro t1 t2 h
      have h0 : (t1 0 + t2 0) • u + (t1 1 + t2 1) • w1 + (t1 2 + t2 2) • w2 = 0 := by
        funext i; have hi := congrFun h i; simp only [comb, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
        calc (t1 0 + t2 0) * u i + (t1 1 + t2 1) * w1 i + (t1 2 + t2 2) * w2 i
            = (t1 0 * u i + t1 1 * w1 i + t1 2 * w2 i) + (t2 0 * u i + t2 1 * w1 i + t2 2 * w2 i) := by ring
          _ = 0 := by rw [hi, zmod2_add_self]
      obtain ⟨h00, h01, h02⟩ := hindep _ _ _ h0
      funext j; fin_cases j
      · exact zmod2_eq_of_add_eq_zero h00
      · exact zmod2_eq_of_add_eq_zero h01
      · exact zmod2_eq_of_add_eq_zero h02
    have hcomb_im : Finset.univ.image comb = Ssub := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro v hv; rw [mem_image] at hv; obtain ⟨t, _, rfl⟩ := hv
        simp only [Ssub, mem_filter, mem_univ, true_and]
        intro i hi; simp [comb, w1, w2, hu_supp i hi, hBk_supp x1 i hi, hBk_supp x2 i hi]
      · rw [card_image_of_injective _ hcomb_inj, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin, hSsub_card]; norm_num
    intro x
    have hx_mem : Bk x ∈ Finset.univ.image comb := by
      rw [hcomb_im]; simp only [Ssub, mem_filter, mem_univ, true_and]; exact hBk_supp x
    rw [mem_image] at hx_mem; obtain ⟨t, _, ht⟩ := hx_mem
    rcases zmod2_eq_zero_or_one (t 0) with ht0 | ht0
    · rcases zmod2_eq_zero_or_one (t 1) with ht1 | ht1 <;>
      rcases zmod2_eq_zero_or_one (t 2) with ht2 | ht2
      · left; rw [← ht]; simp [comb, ht0, ht1, ht2]
      · right; right; left; rw [← ht]; simp [comb, ht0, ht1, ht2]
      · right; left; rw [← ht]; simp [comb, ht0, ht1, ht2]
      · right; right; right; rw [← ht]; simp [comb, ht0, ht1, ht2]
    · exfalso; exact hnot_coset x (t 1) (t 2) (by rw [← ht]; simp [comb, ht0])
  obtain ⟨w1, w2, ⟨x1, hx1_eq⟩, ⟨x2, hx2_eq⟩, hw1_ne, hw2_ne, hw12_ne, hBk_im⟩ := hex_w12
  have hP_ex : ∃ P : Equiv.Perm (Fin (m + 3)),
      P i0 = 0 ∧ P i1 = 1 ∧ P i2 = 2 := by
    let p0 := Equiv.swap i0 (0 : Fin (m + 3))
    let j1 := p0 i1
    have hj1_ne0 : j1 ≠ 0 := by
      intro h; exact hi01 (p0.injective (h.trans (Equiv.swap_apply_left i0 0).symm)).symm
    let p1 := Equiv.swap j1 (1 : Fin (m + 3))
    let j2 := p1 (p0 i2)
    have hj2_ne0 : j2 ≠ 0 := by
      have hp10 : p1 0 = 0 := Equiv.swap_apply_of_ne_of_ne hj1_ne0.symm Fin.zero_ne_one
      intro h
      have h0 : p0 i2 = 0 := p1.injective (h.trans hp10.symm)
      exact hi02 (p0.injective (h0.trans (Equiv.swap_apply_left i0 0).symm)).symm
    have hj2_ne1 : j2 ≠ 1 := by
      intro h
      have h1 : p0 i2 = j1 := p1.injective (h.trans (Equiv.swap_apply_left j1 1).symm)
      exact hi12 (p0.injective h1).symm
    let p2 := Equiv.swap j2 (2 : Fin (m + 3))
    refine ⟨p0.trans (p1.trans p2), ?_, ?_, ?_⟩
    · have hp0 : p0 i0 = 0 := Equiv.swap_apply_left i0 0
      have hp1 : p1 0 = 0 := Equiv.swap_apply_of_ne_of_ne hj1_ne0.symm Fin.zero_ne_one
      have hp2 : p2 0 = 0 := Equiv.swap_apply_of_ne_of_ne hj2_ne0.symm fin_zero_ne_two
      simp [hp0, hp1, hp2]
    · have hp1 : p1 j1 = 1 := Equiv.swap_apply_left j1 1
      have hp2 : p2 1 = 1 := Equiv.swap_apply_of_ne_of_ne hj2_ne1.symm fin_one_ne_two
      simp [j1, hp1, hp2]
    · simp [j2, p2]
  obtain ⟨P, hP0, hP1, hP2⟩ := hP_ex
  have hP_Ik : ∀ i : Fin (m + 3), i ∈ Ik ↔ (P i).val < 3 := by
    intro i
    rw [hIk_eq]; simp only [mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · rw [hP0]; norm_num
      · rw [hP1]; norm_num
      · rw [hP2, fin_val_two]; omega
    · intro hlt
      have hcases : P i = 0 ∨ P i = 1 ∨ P i = 2 := by
        rcases hval : (P i).val with _ | _ | _ | k'
        · left; exact Fin.ext hval
        · right; left; exact Fin.ext hval
        · right; right; exact Fin.ext hval
        · omega
      rcases hcases with h | h | h
      · left; exact P.injective (h.trans hP0.symm)
      · right; left; exact P.injective (h.trans hP1.symm)
      · right; right; exact P.injective (h.trans hP2.symm)
  let Lperm : Vec (m + 3) ≃ₗ[ZMod 2] Vec (m + 3) :=
    { toFun := fun v j => v (P.symm j)
      invFun := fun v i => v (P i)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun v => by funext i; simp
      right_inv := fun v => by funext j; simp }
  let u3 : Vec 3 := fun j => (Lperm u) ⟨j.val, by omega⟩
  let w13 : Vec 3 := fun j => (Lperm w1) ⟨j.val, by omega⟩
  let w23 : Vec 3 := fun j => (Lperm w2) ⟨j.val, by omega⟩
  have hLperm_zero : ∀ v : Vec (m + 3), (∀ i ∉ Ik, v i = 0) →
      ∀ j : Fin (m + 3), 3 ≤ j.val → Lperm v j = 0 := by
    intro v hv j hj
    apply hv; intro hmem; have := (hP_Ik (P.symm j)).mp hmem; simp at this; omega
  have hAinv_inj : Function.Injective (fun t : Vec 3 => t 0 • u3 + t 1 • w13 + t 2 • w23) := by
    intro t1 t2 h
    have hfull : (t1 0 + t2 0) • u + (t1 1 + t2 1) • w1 + (t1 2 + t2 2) • w2 = 0 := by
      apply Lperm.injective
      rw [map_zero, map_add, map_add, map_smul, map_smul, map_smul]
      funext j
      by_cases hj : j.val < 3
      · have h3 := congrFun h ⟨j.val, hj⟩
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u3, w13, w23] at h3
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
        have heq : (⟨j.val, by omega⟩ : Fin (m + 3)) = j := Fin.ext rfl
        rw [heq] at h3
        calc (t1 0 + t2 0) * Lperm u j + (t1 1 + t2 1) * Lperm w1 j + (t1 2 + t2 2) * Lperm w2 j
            = (t1 0 * Lperm u j + t1 1 * Lperm w1 j + t1 2 * Lperm w2 j) +
              (t2 0 * Lperm u j + t2 1 * Lperm w1 j + t2 2 * Lperm w2 j) := by ring
          _ = 0 := by rw [h3, zmod2_add_self]
      · have hj3 : 3 ≤ j.val := by omega
        simp [hLperm_zero u hu_supp j hj3, hLperm_zero w1 (hx1_eq ▸ hBk_supp x1) j hj3,
              hLperm_zero w2 (hx2_eq ▸ hBk_supp x2) j hj3]
    have h0 : ∀ a b c : ZMod 2, a • u + b • w1 + c • w2 = 0 → a = 0 ∧ b = 0 ∧ c = 0 := by
      intro a b c habc
      rcases zmod2_eq_zero_or_one a with rfl | rfl
      · rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one c with rfl | rfl
        · exact ⟨rfl, rfl, rfl⟩
        · simp at habc; exact absurd habc hw2_ne
        · simp at habc; exact absurd habc hw1_ne
        · simp only [zero_smul, zero_add, one_smul] at habc
          exfalso; exact hw12_ne (funext fun i => zmod2_eq_of_add_eq_zero (congrFun habc i))
      · exfalso
        have hsm : ∀ (c : ZMod 2) (z : Vec (m + 3)), Bk (c • z) = c • Bk z := by
          intro c z; rcases zmod2_eq_zero_or_one c with rfl | rfl
          · funext i; simp [Bk, bilin_zero_right]
          · simp
        have hsum : Bk (b • x1 + c • x2) = u := by
          rw [hBk_add, hsm, hsm, hx1_eq, hx2_eq]
          funext i; have hi := congrFun habc i
          simp only [one_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
          have h3 : ∀ p q r : ZMod 2, p + q + r = 0 → q + r = p := by decide
          exact h3 _ _ _ hi
        exact hBk_neu _ hsum
    obtain ⟨h00, h01, h02⟩ := h0 _ _ _ hfull
    funext j; fin_cases j
    · exact zmod2_eq_of_add_eq_zero h00
    · exact zmod2_eq_of_add_eq_zero h01
    · exact zmod2_eq_of_add_eq_zero h02
  let AinvLM : Vec 3 →ₗ[ZMod 2] Vec 3 :=
    { toFun := fun t => t 0 • u3 + t 1 • w13 + t 2 • w23
      map_add' := fun t1 t2 => by funext j; simp [add_mul]; ring
      map_smul' := fun r t => by funext j; simp [mul_add]; ring }
  let A : Vec 3 ≃ₗ[ZMod 2] Vec 3 :=
    (LinearEquiv.ofBijective AinvLM ⟨hAinv_inj, Finite.injective_iff_surjective.mp hAinv_inj⟩).symm
  have hAu : A u3 = basisVec 0 := by
    apply A.symm.injective; rw [A.symm_apply_apply]
    symm; change AinvLM (basisVec 0) = u3; simp [AinvLM, basisVec]
  have hAw1 : A w13 = basisVec 1 := by
    apply A.symm.injective; rw [A.symm_apply_apply]
    symm; change AinvLM (basisVec 1) = w13; simp [AinvLM, basisVec]
  have hAw2 : A w23 = basisVec 2 := by
    apply A.symm.injective; rw [A.symm_apply_apply]
    symm; change AinvLM (basisVec 2) = w23; simp [AinvLM, basisVec]
  let L3 : Vec (m + 3) ≃ₗ[ZMod 2] Vec (m + 3) :=
    { toFun := fun v j => if hj : j.val < 3 then A (fun r : Fin 3 => v ⟨r.val, by omega⟩) ⟨j.val, hj⟩ else v j
      invFun := fun v j => if hj : j.val < 3 then A.symm (fun r : Fin 3 => v ⟨r.val, by omega⟩) ⟨j.val, hj⟩ else v j
      map_add' := fun v1 v2 => by
        funext j
        by_cases hj : j.val < 3
        · simp only [Pi.add_apply, hj, ↓reduceDIte]
          change A ((fun r : Fin 3 => v1 ⟨r.val, by omega⟩) + (fun r : Fin 3 => v2 ⟨r.val, by omega⟩)) ⟨j.val, hj⟩ = _
          rw [map_add]; rfl
        · simp only [Pi.add_apply, hj, ↓reduceDIte]
      map_smul' := fun r v => by
        funext j
        by_cases hj : j.val < 3
        · simp [hj]
          change A (r • (fun s : Fin 3 => v ⟨s.val, by omega⟩)) ⟨j.val, hj⟩ = _
          rw [map_smul]; rfl
        · simp [hj]
      left_inv := fun v => by
        funext j
        by_cases hj : j.val < 3
        · simp only [hj, ↓reduceDIte]
          have heq : (fun r : Fin 3 => if hr : r.val < 3 then A (fun s : Fin 3 => v ⟨s.val, by omega⟩) ⟨r.val, hr⟩ else v ⟨r.val, by omega⟩) =
              A (fun s : Fin 3 => v ⟨s.val, by omega⟩) := by funext r; simp [r.isLt]
          rw [heq, A.symm_apply_apply]
        · simp only [hj, ↓reduceDIte]
      right_inv := fun v => by
        funext j
        by_cases hj : j.val < 3
        · simp only [hj, ↓reduceDIte]
          have heq : (fun r : Fin 3 => if hr : r.val < 3 then A.symm (fun s : Fin 3 => v ⟨s.val, by omega⟩) ⟨r.val, hr⟩ else v ⟨r.val, by omega⟩) =
              A.symm (fun s : Fin 3 => v ⟨s.val, by omega⟩) := by funext r; simp [r.isLt]
          rw [heq, A.apply_symm_apply]
        · simp only [hj, ↓reduceDIte] }
  let L : Vec (m + 3) ≃ₗ[ZMod 2] Vec (m + 3) := Lperm.trans L3
  let M : Vec (m + 3) ≃ₗ[ZMod 2] Vec (m + 3) := coordSwapLin 0 k
  have hM0 : M (basisVec 0) = basisVec k := by
    funext i; change (basisVec (n := m + 3) 0) (Equiv.swap 0 k i) = basisVec k i
    by_cases hik : i = k
    · subst hik; simp [basisVec, Equiv.swap_apply_right]
    · have hne : Equiv.swap (0 : Fin (m + 3)) k i ≠ 0 := by
        intro h; exact hik ((Equiv.swap (0 : Fin (m + 3)) k).injective (h.trans (Equiv.swap_apply_right 0 k).symm))
      simp [basisVec, Pi.single_eq_of_ne hik, Pi.single_eq_of_ne hne]
  have hLu : L u = basisVec 0 := by
    funext j; simp only [L, LinearEquiv.trans_apply, L3, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hj
    · change A u3 ⟨j.val, hj⟩ = basisVec 0 j
      rw [hAu]; simp only [basisVec, Pi.single_apply]
      by_cases h0 : j = 0
      · subst h0; simp
      · have hne : (⟨j.val, hj⟩ : Fin 3) ≠ 0 := fun h => h0 (Fin.ext (by simpa using congrArg Fin.val h))
        simp [h0, hne]
    · have hj0 : j ≠ 0 := fun h => hj (by rw [h]; norm_num)
      rw [hLperm_zero u hu_supp j (by omega)]; simp [basisVec, hj0]
  have hLw1 : L w1 = basisVec 1 := by
    funext j; simp only [L, LinearEquiv.trans_apply, L3, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hj
    · change A w13 ⟨j.val, hj⟩ = basisVec 1 j
      rw [hAw1]; simp only [basisVec, Pi.single_apply]
      by_cases h1 : j = 1
      · subst h1; simp
      · have hne : (⟨j.val, hj⟩ : Fin 3) ≠ 1 := fun h => h1 (Fin.ext (by simpa using congrArg Fin.val h))
        simp [h1, hne]
    · have hj1 : j ≠ 1 := fun h => hj (by rw [h]; norm_num)
      rw [hLperm_zero w1 (hx1_eq ▸ hBk_supp x1) j (by omega)]; simp [basisVec, hj1]
  have hLw2 : L w2 = basisVec 2 := by
    funext j; simp only [L, LinearEquiv.trans_apply, L3, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs with hj
    · change A w23 ⟨j.val, hj⟩ = basisVec 2 j
      rw [hAw2]; simp only [basisVec, Pi.single_apply]
      by_cases h2 : j = 2
      · subst h2
        have h2eq : (⟨(2 : Fin (m + 3)).val, hj⟩ : Fin 3) = 2 := Fin.ext fin_val_two
        rw [h2eq]; simp
      · have hne : (⟨j.val, hj⟩ : Fin 3) ≠ 2 := fun h =>
          h2 (Fin.ext (by have := congrArg Fin.val h; rw [fin_val_two]; simpa using this))
        simp [h2, hne]
    · have hj2 : j ≠ 2 := fun h => hj (by rw [h, fin_val_two]; omega)
      rw [hLperm_zero w2 (hx2_eq ▸ hBk_supp x2) j (by omega)]; simp [basisVec, hj2]
  let F' : Equiv.Perm (Vec (m + 3)) := M.toEquiv.trans (F.trans L.toEquiv)
  have hsignF' : Equiv.Perm.sign F' = Equiv.Perm.sign F := by
    have hmul : F' = L.toEquiv * (F * M.toEquiv) := by ext x; simp [F', Equiv.Perm.mul_apply]
    rw [hmul, map_mul, map_mul, sign_linearEquiv_vec (by omega) L, sign_linearEquiv_vec (by omega) M,
        one_mul, mul_one]
  rw [← hsignF']
  have hquadF' : ∀ i : Fin (m + 3), IsQuad (fun x => F' x i) := fun i =>
    isQuad_comp_linear (isQuad_comp_linear_out hquad L.toLinearMap i) M.toLinearMap
  let ℓ1 : Vec (m + 2) → ZMod 2 := fun x' => bilin (fun y => F' y 1) (basisVec 0) (Fin.cons 0 x')
  let ℓ2 : Vec (m + 2) → ZMod 2 := fun x' => bilin (fun y => F' y 2) (basisVec 0) (Fin.cons 0 x')
  have hF'_diff : ∀ x : Vec (m + 3),
      F' (x + basisVec 0) + F' x = basisVec 0 + L (Bk (M x)) := by
    intro x
    have h1 : F (M (x + basisVec 0)) + F (M x) = u + Bk (M x) := by
      rw [map_add, hM0]; funext i
      simp only [Pi.add_apply, u, Bk, bilin]
      have ha := zmod2_add_self (F (basisVec k) i); have hb := zmod2_add_self (F 0 i)
      calc F (M x + basisVec k) i + F (M x) i
          = F (M x + basisVec k) i + F (M x) i + (F (basisVec k) i + F (basisVec k) i) + (F 0 i + F 0 i) := by
              rw [ha, hb]; ring
        _ = (F (basisVec k) i + F 0 i) + (F (M x + basisVec k) i + F (M x) i + F (basisVec k) i + F 0 i) := by ring
    have h2 := congrArg L h1
    rw [map_add L, map_add L, hLu] at h2
    exact h2
  have hLBk_im : ∀ x : Vec (m + 3),
      L (Bk (M x)) = 0 ∨ L (Bk (M x)) = basisVec 1 ∨ L (Bk (M x)) = basisVec 2 ∨
      L (Bk (M x)) = basisVec 1 + basisVec 2 := by
    intro x
    rcases hBk_im (M x) with h | h | h | h
    · left; simp [h]
    · right; left; rw [h, hLw1]
    · right; right; left; rw [h, hLw2]
    · right; right; right; rw [h, map_add, hLw1, hLw2]
  have hLBk_0 : ∀ x : Vec (m + 3), L (Bk (M x)) 0 = 0 := by
    intro x
    have h01 : (0 : Fin (m + 3)) ≠ 1 := Fin.zero_ne_one
    rcases hLBk_im x with h | h | h | h <;> simp [h, basisVec, h01, fin_zero_ne_two]
  have hLBk_tail : ∀ x : Vec (m + 3), ∀ j : Fin m, L (Bk (M x)) j.succ.succ.succ = 0 := by
    intro x j
    have hj1 : j.succ.succ.succ ≠ (1 : Fin (m + 3)) := by intro h; have := congrArg Fin.val h; simp at this
    have hj2 : j.succ.succ.succ ≠ (2 : Fin (m + 3)) := by
      intro h; have := congrArg Fin.val h; rw [fin_val_two] at this; simp at this
    rcases hLBk_im x with h | h | h | h <;> simp [h, basisVec, hj1, hj2]
  have hLBk_12 : ∀ x' : Vec (m + 2),
      L (Bk (M (Fin.cons 0 x'))) 1 = ℓ1 x' ∧ L (Bk (M (Fin.cons 0 x'))) 2 = ℓ2 x' := by
    intro x'
    have h0_eq : L (Bk (M 0)) = 0 := by
      rw [map_zero]
      have : Bk 0 = 0 := by funext i; simp [Bk, bilin_zero_right]
      simp [this]
    have h10 : (1 : Fin (m + 3)) ≠ 0 := Ne.symm Fin.zero_ne_one
    have hb01 : (basisVec (n := m + 3) 0) 1 = 0 := by simp [basisVec, h10]
    have hb02 : (basisVec (n := m + 3) 0) 2 = 0 := by simp [basisVec, fin_zero_ne_two.symm]
    constructor
    · have h1 := congrFun (hF'_diff (Fin.cons 0 x')) 1
      have h0 := congrFun (hF'_diff 0) 1
      simp only [Pi.add_apply, hb01, zero_add, h0_eq, Pi.zero_apply] at h1 h0
      simp only [ℓ1, bilin]
      rw [h1, add_assoc, h0, add_zero]
    · have h1 := congrFun (hF'_diff (Fin.cons 0 x')) 2
      have h0 := congrFun (hF'_diff 0) 2
      simp only [Pi.add_apply, hb02, zero_add, h0_eq, Pi.zero_apply] at h1 h0
      simp only [ℓ2, bilin]
      rw [h1, add_assoc, h0, add_zero]
  have hF'_cons1 : ∀ x' : Vec (m + 2),
      F' (Fin.cons 1 x') = F' (Fin.cons 0 x') + basisVec 0 + L (Bk (M (Fin.cons 0 x'))) := by
    intro x'
    have h1 : (Fin.cons 1 x' : Vec (m + 3)) = Fin.cons 0 x' + basisVec 0 := by
      funext i; refine Fin.cases (by simp [basisVec]) (fun _ => by simp [basisVec]) i
    rw [h1]
    have hd := hF'_diff (Fin.cons 0 x')
    funext i; have hi := congrFun hd i; simp only [Pi.add_apply] at hi ⊢
    calc F' (Fin.cons 0 x' + basisVec 0) i
        = (F' (Fin.cons 0 x' + basisVec 0) i + F' (Fin.cons 0 x') i) + F' (Fin.cons 0 x') i := by
            rw [show (F' (Fin.cons 0 x' + basisVec 0) i + F' (Fin.cons 0 x') i) + F' (Fin.cons 0 x') i =
              F' (Fin.cons 0 x' + basisVec 0) i + (F' (Fin.cons 0 x') i + F' (Fin.cons 0 x') i) by ring,
              zmod2_add_self, add_zero]
      _ = F' (Fin.cons 0 x') i + basisVec 0 i + L (Bk (M (Fin.cons 0 x'))) i := by rw [hi]; ring
  let g : Vec (m + 2) → ZMod 2 := fun x' => F' (Fin.cons 0 x') 0
  have hquad_g : IsQuad g := by
    let cons0L : Vec (m + 2) →ₗ[ZMod 2] Vec (m + 3) :=
      { toFun := fun x' => Fin.cons 0 x'
        map_add' := fun _ _ => by funext i; refine Fin.cases (by simp) (fun _ => by simp) i
        map_smul' := fun _ _ => by funext i; refine Fin.cases (by simp) (fun _ => by simp) i }
    exact isQuad_comp_linear (hquadF' 0) cons0L
  let T : Equiv.Perm (Vec (m + 3)) :=
    { toFun := fun x => Fin.cons (x 0 + g (fun i => x i.succ)) (fun i => x i.succ)
      invFun := fun x => Fin.cons (x 0 + g (fun i => x i.succ)) (fun i => x i.succ)
      left_inv := fun x => by
        funext i; refine Fin.cases ?_ (fun _ => by simp) i
        simp only [Fin.cons_zero, Fin.cons_succ, add_assoc, zmod2_add_self, add_zero]
      right_inv := fun x => by
        funext i; refine Fin.cases ?_ (fun _ => by simp) i
        simp only [Fin.cons_zero, Fin.cons_succ, add_assoc, zmod2_add_self, add_zero] }
  have hsignT : Equiv.Perm.sign T = 1 := by
    apply sign_involution_eq_one_of_four_dvd T T.left_inv
    let Sg := Finset.univ.filter (fun x' : Vec (m + 2) => g x' = 1)
    have hmem : ∀ x : Vec (m + 3), x ∈ T.support ↔ (fun i => x i.succ) ∈ Sg := by
      intro x; simp only [Equiv.Perm.mem_support, Sg, mem_filter, mem_univ, true_and]
      constructor
      · intro hne; rcases zmod2_eq_zero_or_one (g (fun i => x i.succ)) with h0 | h1
        · exfalso; apply hne; funext i; refine Fin.cases (by simp [T, h0]) (fun _ => by simp [T]) i
        · exact h1
      · intro h1 heq; have h0 := congrArg (fun v => v 0) heq; simp only [T, Equiv.coe_fn_mk, Fin.cons_zero, h1] at h0
        rcases zmod2_eq_zero_or_one (x 0) with hx | hx <;> rw [hx] at h0 <;> revert h0 <;> decide
    have hcard : T.support.card = ((Finset.univ : Finset (ZMod 2)) ×ˢ Sg).card := by
      refine card_bij (fun x _ => (x 0, fun i => x i.succ)) ?_ ?_ ?_
      · intro x hx; exact mem_product.mpr ⟨mem_univ _, (hmem x).mp hx⟩
      · intro x1 _ x2 _ h
        funext i; refine Fin.cases (Prod.mk.inj h).1 (fun j => congrFun (Prod.mk.inj h).2 j) i
      · rintro ⟨b, x'⟩ hp; refine ⟨Fin.cons b x', (hmem (Fin.cons b x')).mpr ?_, by simp⟩
        simpa using (mem_product.mp hp).2
    rw [hcard, card_product, card_univ, ZMod.card]
    obtain ⟨r, hr⟩ := even_wt_of_isQuad (by omega : 3 ≤ m + 2) hquad_g
    change 4 ∣ 2 * (Finset.univ.filter (fun x' : Vec (m + 2) => g x' = 1)).card
    rw [hr]; exact ⟨r, by omega⟩
  let Ft : Equiv.Perm (Vec (m + 3)) := F' * T
  have hFt_0 : ∀ x : Vec (m + 3), Ft x 0 = x 0 := by
    intro x; let x' : Vec (m + 2) := fun i => x i.succ
    change F' (Fin.cons (x 0 + g x') x') 0 = x 0
    rcases zmod2_eq_zero_or_one (x 0 + g x') with h0 | h1
    · rw [h0]; change g x' = x 0; exact (zmod2_eq_of_add_eq_zero h0).symm
    · rw [h1, hF'_cons1]
      have hb00 : (basisVec (n := m + 3) 0) 0 = 1 := by simp [basisVec]
      simp only [Pi.add_apply, hb00, hLBk_0, add_zero]
      change g x' + 1 = x 0; exact zmod2_eq_of_add_eq_one h1
  have hH_bij : ∀ b : ZMod 2, Function.Bijective (fun x' : Vec (m + 2) => fun i : Fin (m + 2) => Ft (Fin.cons b x') i.succ) := by
    intro b
    have hinj : Function.Injective (fun x' : Vec (m + 2) => fun i : Fin (m + 2) => Ft (Fin.cons b x') i.succ) := by
      intro a1 a2 h
      have hEq : Ft (Fin.cons b a1) = Ft (Fin.cons b a2) := by
        funext i; refine Fin.cases (by rw [hFt_0, hFt_0]; simp) (fun j => congrFun h j) i
      funext j; simpa using congrFun (Ft.injective hEq) j.succ
    exact ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  let H0 : Equiv.Perm (Vec (m + 2)) := Equiv.ofBijective _ (hH_bij 0)
  let H1 : Equiv.Perm (Vec (m + 2)) := Equiv.ofBijective _ (hH_bij 1)
  let eSum : Vec (m + 3) ≃ Vec (m + 2) ⊕ Vec (m + 2) :=
    { toFun := fun x => if x 0 = 0 then Sum.inl (fun i => x i.succ) else Sum.inr (fun i => x i.succ)
      invFun := Sum.elim (fun x' => (Fin.cons 0 x' : Vec (m + 3))) (fun x' => (Fin.cons 1 x' : Vec (m + 3)))
      left_inv := fun x => by
        rcases zmod2_eq_zero_or_one (x 0) with hx0 | hx0
        · simp only [hx0, ↓reduceIte, Sum.elim_inl]
          funext i; refine Fin.cases (by simpa using hx0.symm) (fun _ => rfl) i
        · simp only [hx0, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, Sum.elim_inr]
          funext i; refine Fin.cases (by simpa using hx0.symm) (fun _ => rfl) i
      right_inv := fun s => by rcases s with x' | x' <;> simp [show (1 : ZMod 2) ≠ 0 by decide] }
  have hFt_eq : Ft = eSum.symm.permCongr (Equiv.Perm.sumCongr H0 H1) := by
    ext x i
    let x' : Vec (m + 2) := fun j => x j.succ
    have hx_cons : x = Fin.cons (x 0) x' := by funext j; refine Fin.cases rfl (fun _ => rfl) j
    rcases zmod2_eq_zero_or_one (x 0) with hx0 | hx0
    · rw [hx_cons, hx0]
      simp only [Equiv.permCongr_apply, eSum, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Fin.cons_zero,
        ↓reduceIte, Equiv.Perm.sumCongr_apply, Sum.map_inl, Sum.elim_inl]
      refine Fin.cases (by rw [hFt_0]; simp) (fun j => by simp [H0]) i
    · rw [hx_cons, hx0]
      simp only [Equiv.permCongr_apply, eSum, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Fin.cons_zero,
        show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, Equiv.Perm.sumCongr_apply, Sum.map_inr, Sum.elim_inr]
      refine Fin.cases (by rw [hFt_0]; simp) (fun j => by simp [H1]) i
  let U : Equiv.Perm (Vec (m + 2)) := H1 * H0⁻¹
  have hsignF'_U : Equiv.Perm.sign F' = Equiv.Perm.sign U := by
    have h1 : Equiv.Perm.sign F' = Equiv.Perm.sign Ft := by simp [Ft, map_mul, hsignT]
    have h2 : Equiv.Perm.sign Ft = Equiv.Perm.sign H0 * Equiv.Perm.sign H1 := by
      rw [hFt_eq, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr]
    have h3 : Equiv.Perm.sign U = Equiv.Perm.sign H1 * (Equiv.Perm.sign H0)⁻¹ := by simp [U, map_mul]
    rw [h1, h2, h3, Int.units_inv_eq_self, mul_comm]
  rw [hsignF'_U]
  have hH1_eq : ∀ x' : Vec (m + 2), ∀ i : Fin (m + 2),
      H1 x' i = H0 x' i + L (Bk (M (Fin.cons 0 x'))) i.succ := by
    intro x' i
    change F' (Fin.cons (1 + g x') x') i.succ =
      F' (Fin.cons (0 + g x') x') i.succ + L (Bk (M (Fin.cons 0 x'))) i.succ
    simp only [zero_add]
    rcases zmod2_eq_zero_or_one (g x') with hg | hg
    · rw [hg, add_zero, hF'_cons1]
      simp only [Pi.add_apply, basisVec, Pi.single_eq_of_ne (Fin.succ_ne_zero i), add_zero]
    · rw [hg, show (1 : ZMod 2) + 1 = 0 by decide, hF'_cons1]
      simp only [Pi.add_apply, basisVec, Pi.single_eq_of_ne (Fin.succ_ne_zero i), add_zero]
      calc F' (Fin.cons 0 x') i.succ
          = F' (Fin.cons 0 x') i.succ + (L (Bk (M (Fin.cons 0 x'))) i.succ + L (Bk (M (Fin.cons 0 x'))) i.succ) := by
              rw [zmod2_add_self, add_zero]
        _ = F' (Fin.cons 0 x') i.succ + L (Bk (M (Fin.cons 0 x'))) i.succ + L (Bk (M (Fin.cons 0 x'))) i.succ := by ring
  have hU_apply : ∀ y' : Vec (m + 2), ∀ i : Fin (m + 2),
      U y' i = y' i + L (Bk (M (Fin.cons 0 (H0.symm y')))) i.succ := by
    intro y' i; change H1 (H0.symm y') i = _; rw [hH1_eq, Equiv.apply_symm_apply]
  have hU_fix : ∀ y' : Vec (m + 2), ∀ j : Fin m, U y' j.succ.succ = y' j.succ.succ := by
    intro y' j; rw [hU_apply, hLBk_tail, add_zero]
  have hsignU_prod := sign_fiberwise_vec2 U hU_fix
  dsimp only at hsignU_prod
  let fiberPerm : Vec m → Equiv.Perm (Vec 2) := fun y'' =>
    let toF : Vec 2 → Vec 2 := fun z =>
      let y : Vec (m + 2) := Fin.cons (z 0) (Fin.cons (z 1) y'')
      fun i => if i = 0 then U y 0 else U y 1
    have hinj : Function.Injective toF := by
      intro z1 z2 h
      have hUeq : U (Fin.cons (z1 0) (Fin.cons (z1 1) y'')) =
          U (Fin.cons (z2 0) (Fin.cons (z2 1) y'')) := by
        funext r
        refine Fin.cases ?_ (fun r1 => Fin.cases ?_ (fun j => ?_) r1) r
        · simpa [toF] using congrFun h 0
        · simpa [toF] using congrFun h 1
        · rw [hU_fix, hU_fix]; simp
      have hcons := U.injective hUeq
      funext i; fin_cases i
      · simpa using congrFun hcons 0
      · simpa using congrFun hcons 1
    Equiv.ofBijective toF ⟨hinj, Finite.injective_iff_surjective.mp hinj⟩
  change Equiv.Perm.sign U = ∏ y'' : Vec m, Equiv.Perm.sign (fiberPerm y'') at hsignU_prod
  have hshift_eq : ∀ (y'' : Vec m) (z : Vec 2),
      shift2 (fiberPerm y'') z =
        let x' := H0.symm (Fin.cons (z 0) (Fin.cons (z 1) y''))
        fun i : Fin 2 => if i = 0 then ℓ1 x' else ℓ2 x' := by
    intro y'' z; funext i
    let y : Vec (m + 2) := Fin.cons (z 0) (Fin.cons (z 1) y'')
    fin_cases i
    · change U y 0 + z 0 = ℓ1 (H0.symm y)
      rw [hU_apply y 0]
      simp only [y, Fin.cons_zero, Fin.succ_zero_eq_one, (hLBk_12 _).1]
      calc z 0 + ℓ1 (H0.symm (Fin.cons (z 0) (Fin.cons (z 1) y''))) + z 0
          = (z 0 + z 0) + ℓ1 (H0.symm (Fin.cons (z 0) (Fin.cons (z 1) y''))) := by ring
        _ = ℓ1 (H0.symm (Fin.cons (z 0) (Fin.cons (z 1) y''))) := by rw [zmod2_add_self, zero_add]
    · change U y 1 + z 1 = ℓ2 (H0.symm y)
      rw [hU_apply y 1]
      simp only [y, Fin.cons_succ, Fin.cons_zero,
        show (1 : Fin (m + 2)).succ = (2 : Fin (m + 3)) from rfl, (hLBk_12 _).2]
      calc z 1 + ℓ2 (H0.symm (Fin.cons (z 0) (Fin.cons (z 1) y''))) + z 1
          = (z 1 + z 1) + ℓ2 (H0.symm (Fin.cons (z 0) (Fin.cons (z 1) y''))) := by ring
        _ = ℓ2 (H0.symm (Fin.cons (z 0) (Fin.cons (z 1) y''))) := by rw [zmod2_add_self, zero_add]
  let ellPair : Vec (m + 2) →ₗ[ZMod 2] Vec 2 :=
    { toFun := fun x' i => if i = 0 then ℓ1 x' else ℓ2 x'
      map_add' := fun a b => by
        have hca : (Fin.cons 0 (a + b) : Vec (m + 3)) = Fin.cons 0 a + Fin.cons 0 b := by
          funext i; refine Fin.cases (by simp) (fun _ => by simp) i
        funext i; fin_cases i
        · simp [ℓ1, hca, isQuad_bilin_add_right (hquadF' 1)]
        · simp [ℓ2, hca, isQuad_bilin_add_right (hquadF' 2)]
      map_smul' := fun r a => by
        have hcs : (Fin.cons 0 (r • a) : Vec (m + 3)) = r • Fin.cons 0 a := by
          funext i; refine Fin.cases (by simp) (fun _ => by simp) i
        funext i; fin_cases i
        · simp [ℓ1, hcs, isQuad_bilin_smul_right (hquadF' 1)]
        · simp [ℓ2, hcs, isQuad_bilin_smul_right (hquadF' 2)] }
  have hell_surj : Function.Surjective ellPair := by
    have hdrop : ∀ z : Vec (m + 3),
        let x' : Vec (m + 2) := fun i => (M.symm z) i.succ
        L (Bk (M (Fin.cons 0 x'))) = L (Bk z) := by
      intro z x'
      have hz : M.symm z = Fin.cons 0 x' + (M.symm z 0) • basisVec 0 := by
        funext i; refine Fin.cases (by simp [basisVec]) (fun j => by simp [x', basisVec]) i
      have hMz : z = M (Fin.cons 0 x') + (M.symm z 0) • basisVec k := by
        have := congrArg M hz; rw [M.apply_symm_apply, map_add, map_smul, hM0] at this; exact this
      have hBk_eq : Bk z = Bk (M (Fin.cons 0 x')) := by
        rw [hMz, hBk_add]
        funext i; simp only [Bk, Pi.add_apply]
        rw [isQuad_bilin_smul_right (hquad i), bilin_self, mul_zero, add_zero]
      rw [hBk_eq]
    let p1 : Vec (m + 2) := fun i => (M.symm x1) i.succ
    let p2 : Vec (m + 2) := fun i => (M.symm x2) i.succ
    have hp1 : ellPair p1 = basisVec 0 := by
      funext i; fin_cases i
      · change ℓ1 p1 = 1
        rw [← (hLBk_12 p1).1, hdrop x1, hx1_eq, hLw1]; simp [basisVec]
      · change ℓ2 p1 = 0
        rw [← (hLBk_12 p1).2, hdrop x1, hx1_eq, hLw1]; simp [basisVec, fin_one_ne_two.symm]
    have hp2 : ellPair p2 = basisVec 1 := by
      funext i; fin_cases i
      · change ℓ1 p2 = 0
        rw [← (hLBk_12 p2).1, hdrop x2, hx2_eq, hLw2]; simp [basisVec, fin_one_ne_two]
      · change ℓ2 p2 = 1
        rw [← (hLBk_12 p2).2, hdrop x2, hx2_eq, hLw2]; simp [basisVec]
    intro v
    refine ⟨v 0 • p1 + v 1 • p2, ?_⟩
    rw [map_add, map_smul, map_smul, hp1, hp2]
    funext i; fin_cases i <;> simp [basisVec]
  have hker_even : Even (Finset.univ.filter (fun x' : Vec (m + 2) => ellPair x' = 0)).card := by
    let K := (Finset.univ.filter (fun x' : Vec (m + 2) => ellPair x' = 0)).card
    have hfib : ∀ v : Vec 2, (Finset.univ.filter (fun x' : Vec (m + 2) => ellPair x' = v)).card = K := by
      intro v; obtain ⟨x0, hx0⟩ := hell_surj v
      refine card_bij (fun x' _ => x' + x0) ?_ ?_ ?_
      · intro x' hx'; simp only [mem_filter, mem_univ, true_and] at hx' ⊢
        rw [map_add, hx', hx0, vec2_add_self]
      · intro a _ b _ h; funext i; have hi := congrFun (congrArg (· + x0) h) i
        simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero] at hi; exact hi
      · intro y' hy'; simp only [mem_filter, mem_univ, true_and] at hy'
        refine ⟨y' + x0, ?_, ?_⟩
        · simp only [mem_filter, mem_univ, true_and]; rw [map_add, hy', hx0, zero_add]
        · funext i; simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero]
    have hsum : ∑ v : Vec 2, (Finset.univ.filter (fun x' : Vec (m + 2) => ellPair x' = v)).card = 2 ^ (m + 2) := by
      rw [← card_eq_sum_card_fiberwise (f := ellPair) (s := Finset.univ) (t := Finset.univ) (fun _ _ => mem_univ _)]
      rw [card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    simp_rw [hfib, sum_const, card_univ, vec2_card, smul_eq_mul] at hsum
    have hK_eq : K = 2 ^ m := by
      have : 2 ^ (m + 2) = 4 * 2 ^ m := by rw [pow_add]; ring
      omega
    change Even K; rw [hK_eq]
    exact ⟨2 ^ (m - 1), by calc 2 ^ m = 2 ^ ((m - 1) + 1) := by congr 1; omega
      _ = 2 ^ (m - 1) + 2 ^ (m - 1) := by rw [pow_succ, mul_two]⟩
  have hsum_zero : (Finset.univ.filter (fun x' : Vec (m + 2) => ellPair x' = 0)).card =
      ∑ y'' : Vec m, (Finset.univ.filter (fun z : Vec 2 => shift2 (fiberPerm y'') z = 0)).card := by
    let e2 : Vec (m + 2) ≃ Vec m × Vec 2 :=
      { toFun := fun y => (fun j => y j.succ.succ, fun i => if i = 0 then y 0 else y 1)
        invFun := fun p => Fin.cons (p.2 0) (Fin.cons (p.2 1) p.1)
        left_inv := fun y => by
          funext r; refine Fin.cases (by simp) (fun r1 => Fin.cases (by simp) (fun _ => by simp) r1) r
        right_inv := fun ⟨y'', z⟩ => by ext i; simp; fin_cases i <;> simp }
    have hcard_prod : (Finset.univ.filter (fun x' : Vec (m + 2) => ellPair x' = 0)).card =
        (Finset.univ.filter (fun p : Vec m × Vec 2 => shift2 (fiberPerm p.1) p.2 = 0)).card := by
      refine card_bij (fun x' _ => e2 (H0 x')) ?_ ?_ ?_
      · intro x' hx'; simp only [mem_filter, mem_univ, true_and] at hx' ⊢
        rw [hshift_eq]
        have hinv : Fin.cons ((e2 (H0 x')).2 0) (Fin.cons ((e2 (H0 x')).2 1) (e2 (H0 x')).1) = H0 x' :=
          e2.left_inv (H0 x')
        simpa [hinv, ellPair] using hx'
      · intro a _ b _ h; exact H0.injective (e2.injective h)
      · intro p hp; simp only [mem_filter, mem_univ, true_and] at hp
        refine ⟨H0.symm (e2.symm p), ?_, by simp⟩
        simp only [mem_filter, mem_univ, true_and]
        rw [hshift_eq] at hp
        simpa [e2, ellPair] using hp
    rw [hcard_prod, Finset.card_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro y'' _; rw [Finset.card_filter]
  letI : DecidablePred (fun y'' : Vec m => isConstShift (fiberPerm y'')) := Classical.decPred _
  letI : DecidablePred (fun y'' : Vec m => isInjShift (fiberPerm y'')) := Classical.decPred _
  let S4 : Finset (Vec m) := Finset.univ.filter (fun y'' => isConstShift (fiberPerm y''))
  let S1 : Finset (Vec m) := Finset.univ.filter (fun y'' => isInjShift (fiberPerm y''))
  let S2 : Finset (Vec m) := Finset.univ.filter (fun y'' => Equiv.Perm.sign (fiberPerm y'') = -1)
  have hS1_even : Even S1.card := by
    have hmod : (∑ y'' : Vec m, (Finset.univ.filter (fun z : Vec 2 => shift2 (fiberPerm y'') z = 0)).card) % 2 =
        S1.card % 2 := by
      have hterm : ∀ y'' : Vec m,
          ((Finset.univ.filter (fun z : Vec 2 => shift2 (fiberPerm y'') z = 0)).card) % 2 =
            if y'' ∈ S1 then 1 else 0 := by
        intro y''
        have hdic := (perm_vec2_shift_dichotomy (fiberPerm y'')).2.2
        by_cases hy : y'' ∈ S1
        · simp only [hy, ↓reduceIte]
          have hnotEv : ¬ Even (Finset.univ.filter (fun z : Vec 2 => shift2 (fiberPerm y'') z = 0)).card := by
            rw [hdic]; intro hn; exact hn (mem_filter.mp hy).2
          rw [Nat.even_iff] at hnotEv; omega
        · simp only [hy, ↓reduceIte]
          have hEv : Even (Finset.univ.filter (fun z : Vec 2 => shift2 (fiberPerm y'') z = 0)).card := by
            rw [hdic]; intro hi; exact hy (mem_filter.mpr ⟨mem_univ _, hi⟩)
          exact Nat.even_iff.mp hEv
      have h1 : (∑ y'' : Vec m, (Finset.univ.filter (fun z : Vec 2 => shift2 (fiberPerm y'') z = 0)).card) % 2 =
          (∑ y'' : Vec m, if y'' ∈ S1 then (1 : ℕ) else 0) % 2 := by
        rw [Finset.sum_nat_mod]
        congr 1; apply Finset.sum_congr rfl; intro y'' _; exact hterm y''
      rw [h1]; simp
    rw [Nat.even_iff, ← hmod, ← hsum_zero]
    exact Nat.even_iff.mp hker_even
  have hpart : S4.card + S1.card + S2.card = 2 ^ m := by
    have hdisj41 : Disjoint S4 S1 := by
      rw [disjoint_filter]; intro y'' _ h4 h1
      exact (perm_vec2_shift_dichotomy (fiberPerm y'')).2.1 ⟨h4, h1⟩
    have hdisj412 : Disjoint (S4 ∪ S1) S2 := by
      rw [disjoint_left]; intro y'' h41 h2
      have hsign1 : Equiv.Perm.sign (fiberPerm y'') = 1 := by
        rw [(perm_vec2_shift_dichotomy (fiberPerm y'')).1]
        rcases mem_union.mp h41 with h4 | h1
        · exact Or.inl (mem_filter.mp h4).2
        · exact Or.inr (mem_filter.mp h1).2
      have hsignm1 : Equiv.Perm.sign (fiberPerm y'') = -1 := (mem_filter.mp h2).2
      rw [hsign1] at hsignm1; exact absurd hsignm1 (by decide)
    have hunion : (S4 ∪ S1) ∪ S2 = Finset.univ := by
      ext y''; simp only [mem_union, mem_univ, iff_true]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (fiberPerm y'')) with h1 | hm1
      · left; rw [(perm_vec2_shift_dichotomy (fiberPerm y'')).1] at h1
        rcases h1 with hc | hi
        · exact Or.inl (mem_filter.mpr ⟨mem_univ _, hc⟩)
        · exact Or.inr (mem_filter.mpr ⟨mem_univ _, hi⟩)
      · right; exact mem_filter.mpr ⟨mem_univ _, hm1⟩
    rw [← card_union_of_disjoint hdisj41, ← card_union_of_disjoint hdisj412, hunion,
        card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  have hsignU_iff : Equiv.Perm.sign U = 1 ↔ Even S2.card := by
    rw [hsignU_prod]
    have hprod : (∏ y'' : Vec m, Equiv.Perm.sign (fiberPerm y'')) = (-1 : ℤˣ) ^ S2.card := by
      have hrew : ∀ y'' : Vec m, Equiv.Perm.sign (fiberPerm y'') = if y'' ∈ S2 then (-1 : ℤˣ) else 1 := by
        intro y''
        rcases Int.units_eq_one_or (Equiv.Perm.sign (fiberPerm y'')) with h1 | hm1
        · have hnot : y'' ∉ S2 := by
            intro hm; have := (mem_filter.mp hm).2; rw [h1] at this; exact absurd this (by decide)
          simp [h1, hnot]
        · have hmem : y'' ∈ S2 := mem_filter.mpr ⟨mem_univ _, hm1⟩
          simp [hm1, hmem]
      simp_rw [hrew, prod_ite, prod_const_one, mul_one, prod_const, Finset.filter_mem_eq_inter, Finset.univ_inter]
    rw [hprod]
    constructor
    · intro h
      by_contra hodd; rw [Nat.not_even_iff_odd] at hodd
      obtain ⟨r, hr⟩ := hodd; rw [hr, pow_succ, pow_mul] at h; simp at h
    · rintro ⟨r, hr⟩; rw [hr, ← two_mul, pow_mul]; simp
  have hS2_iff_S4 : Even S2.card ↔ Even S4.card := by
    have h2m_even : Even (2 ^ m) := ⟨2 ^ (m - 1), by
      calc 2 ^ m = 2 ^ ((m - 1) + 1) := by congr 1; omega
        _ = 2 ^ (m - 1) + 2 ^ (m - 1) := by rw [pow_succ, mul_two]⟩
    obtain ⟨a, ha⟩ := hS1_even
    obtain ⟨b, hb⟩ := h2m_even
    constructor
    · rintro ⟨c, hc⟩; exact ⟨b - a - c, by omega⟩
    · rintro ⟨c, hc⟩; exact ⟨b - a - c, by omega⟩
  rw [hsignU_iff, hS2_iff_S4]
  suffices hcard_eq : S4.card = (constFibers F k).card by rw [hcard_eq]
  have hPsymm_out : ∀ j : Fin m, P.symm j.succ.succ.succ ∉ Ik := by
    intro j hm; have := (hP_Ik (P.symm j.succ.succ.succ)).mp hm
    simp only [Equiv.apply_symm_apply, Fin.val_succ] at this; omega
  let toRest : Vec m → (OutsideCoords F k → ZMod 2) := fun y'' i =>
    have hge : 3 ≤ (P i.1).val := by have := (hP_Ik i.1).not.mp i.2; omega
    y'' ⟨(P i.1).val - 3, by have := (P i.1).isLt; omega⟩
  have htoRest_bij : Function.Bijective toRest := by
    have hinj : Function.Injective toRest := by
      intro y1 y2 h; funext j
      have hi := congrFun h ⟨P.symm j.succ.succ.succ, hPsymm_out j⟩
      simp only [toRest, Equiv.apply_symm_apply, Fin.val_succ] at hi
      have hidx : (⟨j.val + 1 + 1 + 1 - 3, by have := j.isLt; omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
      simpa [hidx] using hi
    have hcard_out : Fintype.card (OutsideCoords F k) = m := by
      have heq : (Finset.univ.filter (fun i : Fin (m + 3) => i ∉ Ik)).card = m := by
        have hrew : Finset.univ.filter (fun i : Fin (m + 3) => i ∉ Ik) = Finset.univ \ Ik := by
          ext i; simp
        rw [hrew, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hIk3]
        omega
      simpa [OutsideCoords, Fintype.card_subtype] using heq
    have hcard : Fintype.card (Vec m) = Fintype.card (OutsideCoords F k → ZMod 2) := by
      rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, hcard_out]
    exact ⟨hinj, (Fintype.bijective_iff_injective_and_card toRest).mpr ⟨hinj, hcard⟩ |>.2⟩
  have hF'_tail_eq : ∀ (x : Vec (m + 3)) (j : Fin m),
      F' x j.succ.succ.succ = F (M x) (P.symm j.succ.succ.succ) := by
    intro x j
    simp only [F', Equiv.trans_apply, LinearEquiv.coe_toEquiv, L, LinearEquiv.trans_apply, L3,
      LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Lperm]
    have hnotlt : ¬ (j.succ.succ.succ : Fin (m + 3)).val < 3 := by simp
    simp [hnotlt]
  have hH0_tail_eq : ∀ (x' : Vec (m + 2)) (j : Fin m),
      H0 x' j.succ.succ = F (M (Fin.cons 0 x')) (P.symm j.succ.succ.succ) := by
    intro x' j
    change F' (Fin.cons (0 + g x') x') j.succ.succ.succ = _
    simp only [zero_add]
    rcases zmod2_eq_zero_or_one (g x') with hg | hg
    · rw [hg, hF'_tail_eq]
    · rw [hg, hF'_cons1]
      simp only [Pi.add_apply, basisVec, Pi.single_eq_of_ne (Fin.succ_ne_zero _), add_zero, hLBk_tail]
      exact hF'_tail_eq (Fin.cons 0 x') j
  have hfib_equiv : ∀ (y'' : Vec m) (x : Vec (m + 3)),
      x ∈ fiberOutside F k (toRest y'') ↔
        ∃ z : Vec 2, x = M (Fin.cons 0 (H0.symm (Fin.cons (z 0) (Fin.cons (z 1) y'')))) := by
    intro y'' x
    constructor
    · intro hx
      simp only [fiberOutside, mem_filter, mem_univ, true_and] at hx
      let x' : Vec (m + 2) := fun i => (M.symm x) i.succ
      have hMx0 : M.symm x 0 = 0 := by
        have : M.symm x 0 = x k := by simp [M, coordSwapLin, Equiv.swap_apply_left]
        rw [this, hx.1]
      have hx_eq : x = M (Fin.cons 0 x') := by
        apply M.symm.injective; rw [M.symm_apply_apply]
        funext i; refine Fin.cases hMx0 (fun _ => rfl) i
      refine ⟨fun i => if i = 0 then H0 x' 0 else H0 x' 1, ?_⟩
      rw [hx_eq]; congr 2
      apply H0.injective; rw [H0.apply_symm_apply]
      funext r
      refine Fin.cases (by simp) (fun r1 => Fin.cases (by simp) (fun j => ?_) r1) r
      simp only [Fin.cons_succ]
      rw [hH0_tail_eq, ← hx_eq]
      have hval := hx.2 ⟨P.symm j.succ.succ.succ, hPsymm_out j⟩
      simp only [toRest, Equiv.apply_symm_apply, Fin.val_succ] at hval
      have hidx : (⟨j.val + 1 + 1 + 1 - 3, by have := j.isLt; omega⟩ : Fin m) = j := Fin.ext (by dsimp; omega)
      simpa [hidx] using hval
    · rintro ⟨z, rfl⟩
      simp only [fiberOutside, mem_filter, mem_univ, true_and]
      constructor
      · have hMk : M (Fin.cons 0 (H0.symm (Fin.cons (z 0) (Fin.cons (z 1) y''))) : Vec (m + 3)) k =
            (Fin.cons 0 (H0.symm (Fin.cons (z 0) (Fin.cons (z 1) y''))) : Vec (m + 3)) 0 := by
          simp [M, coordSwapLin, Equiv.swap_apply_right]
        rw [hMk]; simp
      · intro ⟨i, hi⟩
        have hge : 3 ≤ (P i).val := by have := (hP_Ik i).not.mp hi; omega
        let j : Fin m := ⟨(P i).val - 3, by have := (P i).isLt; omega⟩
        have hPj : P.symm j.succ.succ.succ = i := by
          apply P.injective; rw [P.apply_symm_apply]; exact Fin.ext (by simp [j]; omega)
        change F (M (Fin.cons 0 (H0.symm (Fin.cons (z 0) (Fin.cons (z 1) y''))))) i = toRest y'' ⟨i, hi⟩
        conv_lhs => rw [← hPj]
        rw [← hH0_tail_eq, H0.apply_symm_apply]
        simp only [Fin.cons_succ]; rfl
  have hmem_S4 : ∀ y'' : Vec m, y'' ∈ S4 ↔ toRest y'' ∈ constFibers F k := by
    intro y''
    rw [show y'' ∈ S4 ↔ isConstShift (fiberPerm y'') by simp [S4]]
    simp only [constFibers, mem_filter, mem_univ, true_and, isConstShift]
    have hdot_iff : ∀ a b : Vec (m + 2),
        ellPair a = ellPair b ↔ ∀ w : Vec (m + 3), InRowSpan F k w → dot w (M (Fin.cons 0 a)) = dot w (M (Fin.cons 0 b)) := by
      intro a b
      have h1 : ellPair a = ellPair b ↔ Bk (M (Fin.cons 0 a)) = Bk (M (Fin.cons 0 b)) := by
        constructor
        · intro h; apply L.injective
          have h1e : ℓ1 a = ℓ1 b := by simpa [ellPair] using congrFun h 0
          have h2e : ℓ2 a = ℓ2 b := by simpa [ellPair] using congrFun h 1
          have hL1 : L (Bk (M (Fin.cons 0 a))) 1 = L (Bk (M (Fin.cons 0 b))) 1 := by
            rw [(hLBk_12 a).1, (hLBk_12 b).1, h1e]
          have hL2 : L (Bk (M (Fin.cons 0 a))) 2 = L (Bk (M (Fin.cons 0 b))) 2 := by
            rw [(hLBk_12 a).2, (hLBk_12 b).2, h2e]
          have h12 : (1 : Fin (m + 3)) ≠ 2 := fin_one_ne_two
          rcases hLBk_im (Fin.cons 0 a) with ha | ha | ha | ha <;>
          rcases hLBk_im (Fin.cons 0 b) with hb | hb | hb | hb <;>
          rw [ha, hb] at hL1 hL2 ⊢
          all_goals
            simp only [Pi.zero_apply, Pi.add_apply, basisVec, Pi.single_eq_same,
              Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h12.symm, add_zero, zero_add] at hL1 hL2
          all_goals try rfl
          all_goals try exact absurd hL1 (by decide)
          all_goals try exact absurd hL2 (by decide)
        · intro h; funext i; fin_cases i
          · change ℓ1 a = ℓ1 b; rw [← (hLBk_12 a).1, ← (hLBk_12 b).1, h]
          · change ℓ2 a = ℓ2 b; rw [← (hLBk_12 a).2, ← (hLBk_12 b).2, h]
      rw [h1]
      constructor
      · intro hBk w hw
        obtain ⟨c, rfl⟩ := hw
        have hdot_sum : ∀ z : Vec (m + 3),
            dot (∑ i : Fin (m + 3), c i • rowVec (fun y => F y i) k) z =
            ∑ i : Fin (m + 3), c i * Bk z i := by
          intro z
          simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          have hbi : Bk z i = dot (rowVec (fun y => F y i) k) z :=
            isQuad_bilin_eq_dot_rowVec (hquad i) k z
          rw [hbi, dot, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro j _; ring
        rw [hdot_sum, hdot_sum, hBk]
      · intro hdot; funext i
        rw [show Bk (M (Fin.cons 0 a)) i = dot (rowVec (fun y => F y i) k) (M (Fin.cons 0 a)) from
              isQuad_bilin_eq_dot_rowVec (hquad i) k _,
            show Bk (M (Fin.cons 0 b)) i = dot (rowVec (fun y => F y i) k) (M (Fin.cons 0 b)) from
              isQuad_bilin_eq_dot_rowVec (hquad i) k _]
        apply hdot
        refine ⟨Pi.single i 1, ?_⟩
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hji]
        · simp
    constructor
    · intro hconst x1 hx1 x2 hx2 w hw
      obtain ⟨z1, rfl⟩ := (hfib_equiv y'' x1).mp hx1
      obtain ⟨z2, rfl⟩ := (hfib_equiv y'' x2).mp hx2
      have hsh := hconst z1 z2
      rw [hshift_eq, hshift_eq] at hsh
      exact (hdot_iff _ _).mp hsh w hw
    · intro hconst z1 z2
      rw [hshift_eq, hshift_eq]
      exact (hdot_iff _ _).mpr (hconst _ ((hfib_equiv y'' _).mpr ⟨z1, rfl⟩) _ ((hfib_equiv y'' _).mpr ⟨z2, rfl⟩))
  refine card_bij (fun y'' _ => toRest y'') ?_ ?_ ?_
  · intro y'' hy''; exact (hmem_S4 y'').mp hy''
  · intro y1 _ y2 _ h; exact htoRest_bij.1 h
  · intro r hr; obtain ⟨y'', rfl⟩ := htoRest_bij.2 r
    exact ⟨y'', (hmem_S4 y'').mpr hr, rfl⟩

/-! ### Theorem B (Shared-Variable Pairing Theorem) -/

/-- **Theorem B**: For `n ≥ 4`, a strictly 3-regular bijection `F` on `Vec n`, `k : Fin n` with
`¬ HasRankLeOne F (basisVec k)`, and `a ≠ k` such that `basisVec a ∈ V_k` and
`|(depCoords F a) \ (depCoords F k)| ≤ 1`, `sign F = 1`. -/
theorem sign_eq_one_of_shared_var {n : ℕ} (hn : 4 ≤ n)
    (F : Equiv.Perm (Vec n))
    (hreg : Strictly3Reg F)
    (k a : Fin n) (hak : a ≠ k)
    (hrank2 : ¬ HasRankLeOne F (basisVec k))
    (hea : InRowSpan F k (basisVec a))
    (hshared : ((depCoords F a) \ (depCoords F k)).card ≤ 1) :
    Equiv.Perm.sign F = 1 := by
  rw [sign_eq_one_iff_even_N4 hn F hreg k hrank2]
  have hfib_card : ∀ y'' : OutsideCoords F k → ZMod 2, (fiberOutside F k y'').card = 4 := by
    intro y''
    let full := Finset.univ.filter (fun x : Vec n => ∀ i : OutsideCoords F k, F x i.1 = y'' i)
    have hfull_card : full.card = 8 := by
      have hbij : full.card = Fintype.card (depCoords F k → ZMod 2) := by
        rw [← card_univ]
        refine card_bij (fun x _ => fun i : depCoords F k => F x i.1) (fun _ _ => mem_univ _) ?_ ?_
        · intro x1 hx1 x2 hx2 h
          simp only [full, mem_filter, mem_univ, true_and] at hx1 hx2
          apply F.injective; funext i
          by_cases hi : i ∈ depCoords F k
          · exact congrFun h ⟨i, hi⟩
          · rw [hx1 ⟨i, hi⟩, hx2 ⟨i, hi⟩]
        · intro f _
          let y : Vec n := fun i => if hi : i ∈ depCoords F k then f ⟨i, hi⟩ else y'' ⟨i, hi⟩
          refine ⟨F.symm y, ?_, ?_⟩
          · simp only [full, mem_filter, mem_univ, true_and]
            intro ⟨i, hi⟩; simp [y, hi]
          · funext ⟨i, hi⟩; simp [y, hi]
      rw [hbij, Fintype.card_fun, ZMod.card, Fintype.card_coe, hreg.2 k]; norm_num
    let f0 := full.filter (fun x => x k = 0)
    let f1 := full.filter (fun x => x k = 1)
    have hf0_eq : f0 = fiberOutside F k y'' := by ext x; simp [f0, full, fiberOutside]; tauto
    have h01 : f0.card = f1.card := by
      refine card_bij (fun x _ => x + basisVec k) ?_ ?_ ?_
      · intro x hx; simp only [f0, f1, full, mem_filter, mem_univ, true_and] at hx ⊢
        refine ⟨?_, by simp [basisVec, hx.2]⟩
        intro ⟨i, hi⟩
        have hnot : k ∉ essSupport (fun z => F z i) := by simpa [depCoords] using hi
        have hno : F (x + basisVec k) i = F x i := by
          by_contra h; exact hnot ((mem_essSupport _ k).mpr ⟨x, h⟩)
        rw [hno]; exact hx.1 ⟨i, hi⟩
      · intro a _ b _ h; funext i; have hi := congrFun (congrArg (· + basisVec k) h) i
        simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero] at hi; exact hi
      · intro x hx; simp only [f0, f1, full, mem_filter, mem_univ, true_and] at hx
        refine ⟨x + basisVec k, ?_, by funext i; simp [add_assoc, zmod2_add_self]⟩
        simp only [f0, full, mem_filter, mem_univ, true_and]
        refine ⟨?_, by simp [basisVec, hx.2]; decide⟩
        intro ⟨i, hi⟩
        have hnot : k ∉ essSupport (fun z => F z i) := by simpa [depCoords] using hi
        have hno : F (x + basisVec k) i = F x i := by
          by_contra h; exact hnot ((mem_essSupport _ k).mpr ⟨x, h⟩)
        rw [hno]; exact hx.1 ⟨i, hi⟩
    have hdisj : Disjoint f0 f1 := by
      rw [disjoint_filter]; intro x _ h0 h1; rw [h0] at h1; exact absurd h1 (by decide)
    have hunion : f0 ∪ f1 = full := by
      ext x; simp only [f0, f1, mem_union, mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases zmod2_eq_zero_or_one (x k) with h0 | h1
        · exact Or.inl ⟨h, h0⟩
        · exact Or.inr ⟨h, h1⟩
    have htot : f0.card + f1.card = 8 := by rw [← card_union_of_disjoint hdisj, hunion, hfull_card]
    rw [← hf0_eq]; omega
  have hdot_ea : ∀ x : Vec n, dot (basisVec a) x = x a := by
    intro x; simp only [dot]
    rw [Finset.sum_eq_single a]
    · simp [basisVec]
    · intro i _ hia; simp [basisVec, hia]
    · simp
  have hcases : ((depCoords F a) \ (depCoords F k)).card = 0 ∨
      ((depCoords F a) \ (depCoords F k)).card = 1 := by omega
  rcases hcases with h0 | h1
  · have hempty : constFibers F k = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro y'' hy''
      simp only [constFibers, mem_filter, mem_univ, true_and] at hy''
      obtain ⟨x1, hx1⟩ := card_pos.mp (by rw [hfib_card y'']; omega)
      have hx2 : x1 + basisVec a ∈ fiberOutside F k y'' := by
        simp only [fiberOutside, mem_filter, mem_univ, true_and] at hx1 ⊢
        refine ⟨by simp [basisVec, hak.symm, hx1.1], ?_⟩
        intro ⟨i, hi⟩
        have ha_not : a ∉ essSupport (fun z => F z i) := by
          intro hm
          have hmem : i ∈ (depCoords F a) \ (depCoords F k) :=
            mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hm⟩, hi⟩
          rw [card_eq_zero] at h0; rw [h0] at hmem; exact notMem_empty i hmem
        have hno : F (x1 + basisVec a) i = F x1 i := by
          by_contra h; exact ha_not ((mem_essSupport _ a).mpr ⟨x1, h⟩)
        rw [hno]; exact hx1.2 ⟨i, hi⟩
      have heq := hy'' x1 hx1 (x1 + basisVec a) hx2 (basisVec a) hea
      rw [hdot_ea, hdot_ea] at heq
      simp only [Pi.add_apply, basisVec, Pi.single_eq_same] at heq
      rcases zmod2_eq_zero_or_one (x1 a) with h | h <;> rw [h] at heq <;> revert heq <;> decide
    rw [hempty, card_empty]; exact ⟨0, rfl⟩
  · obtain ⟨r, hr_eq⟩ := card_eq_one.mp h1
    have hr_not : r ∉ depCoords F k := (mem_sdiff.mp (by rw [hr_eq]; simp)).2
    let flip : (OutsideCoords F k → ZMod 2) → (OutsideCoords F k → ZMod 2) :=
      fun y'' i => if i.1 = r then y'' i + 1 else y'' i
    refine even_card_of_fpf_invol (constFibers F k) flip ?_ ?_ ?_
    · intro y'' hy''
      simp only [constFibers, mem_filter, mem_univ, true_and] at hy'' ⊢
      have hmaps : ∀ x ∈ fiberOutside F k y'', x + basisVec a ∈ fiberOutside F k (flip y'') := by
        intro x hx_mem
        have hx := (mem_filter.mp hx_mem).2
        simp only [fiberOutside, mem_filter, mem_univ, true_and]
        refine ⟨by simp [basisVec, hak.symm, hx.1], ?_⟩
        intro ⟨i, hi⟩
        by_cases hir : i = r
        · subst i
          simp only [flip, ↓reduceIte]
          have hne_r : F (x + basisVec a) r ≠ y'' ⟨r, hi⟩ := by
            intro heq_r
            have hx2 : x + basisVec a ∈ fiberOutside F k y'' := by
              simp only [fiberOutside, mem_filter, mem_univ, true_and]
              refine ⟨by simp [basisVec, hak.symm, hx.1], ?_⟩
              intro ⟨j, hj⟩
              by_cases hjr : j = r
              · subst j; exact heq_r
              · have ha_not : a ∉ essSupport (fun z => F z j) := by
                  intro hm
                  have : j ∈ ({r} : Finset (Fin n)) := by
                    rw [← hr_eq]; exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hm⟩, hj⟩
                  exact hjr (mem_singleton.mp this)
                have hno : F (x + basisVec a) j = F x j := by
                  by_contra h; exact ha_not ((mem_essSupport _ a).mpr ⟨x, h⟩)
                rw [hno]; exact hx.2 ⟨j, hj⟩
            have hconst := hy'' x hx_mem (x + basisVec a) hx2 (basisVec a) hea
            rw [hdot_ea, hdot_ea] at hconst
            simp only [Pi.add_apply, basisVec, Pi.single_eq_same] at hconst
            rcases zmod2_eq_zero_or_one (x a) with h | h <;> rw [h] at hconst <;> revert hconst <;> decide
          have hflip_ne : ∀ p q : ZMod 2, p ≠ q → p = q + 1 := by decide
          exact hflip_ne _ _ hne_r
        · simp only [flip, hir, ↓reduceIte]
          have ha_not : a ∉ essSupport (fun z => F z i) := by
            intro hm
            have : i ∈ ({r} : Finset (Fin n)) := by
              rw [← hr_eq]; exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _, hm⟩, hi⟩
            exact hir (mem_singleton.mp this)
          have hno : F (x + basisVec a) i = F x i := by
            by_contra h; exact ha_not ((mem_essSupport _ a).mpr ⟨x, h⟩)
          rw [hno]; exact hx.2 ⟨i, hi⟩
      have hinj_a : Function.Injective (fun x : Vec n => x + basisVec a) := by
        intro x1 x2 h; funext i; have hi := congrFun (congrArg (· + basisVec a) h) i
        simp only [Pi.add_apply, add_assoc, zmod2_add_self, add_zero] at hi; exact hi
      have hfib_img : (fiberOutside F k y'').image (· + basisVec a) = fiberOutside F k (flip y'') := by
        refine eq_of_subset_of_card_le ?_ ?_
        · intro z hz; rw [mem_image] at hz; obtain ⟨x, hx, rfl⟩ := hz; exact hmaps x hx
        · rw [card_image_of_injective _ hinj_a, hfib_card, hfib_card]
      intro z1 hz1 z2 hz2 w hw
      rw [← hfib_img, mem_image] at hz1 hz2
      obtain ⟨x1, hx1, rfl⟩ := hz1
      obtain ⟨x2, hx2, rfl⟩ := hz2
      have hadd : ∀ x : Vec n, dot w (x + basisVec a) = dot w x + dot w (basisVec a) := fun x => by
        simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]
      rw [hadd, hadd, hy'' x1 hx1 x2 hx2 w hw]
    · intro y'' _
      funext i; by_cases hir : i.1 = r
      · simp [flip, hir, add_assoc, show (1 : ZMod 2) + 1 = 0 by decide]
      · simp [flip, hir]
    · intro y'' _ h
      have hi := congrFun h ⟨r, hr_not⟩
      simp only [flip, ↓reduceIte] at hi
      rcases zmod2_eq_zero_or_one (y'' ⟨r, hr_not⟩) with h0 | h0 <;> rw [h0] at hi <;> revert hi <;> decide

end Formal.Proofs.ABSC
