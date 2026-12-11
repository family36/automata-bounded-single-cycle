import Formal.Proofs.ABSC.RankTwo
import Formal.Proofs.ABSC.SingleAND

/-!
# Theorem C (Pure Type-I Reduction) and Corollary D2 (Evenness of All Arity-≤ 2 Single-AND Bijections)

Formalizes §§5–7 of `proof_dirA_complete.md`:
* `Irreducible3Reg F`: strictly 3-regular bijection satisfying (H1) and (H2);
* `no_repeated_triple_of_irreducible`: distinct coordinates have distinct supports (`S_i ≠ S_j`);
* `lemma_C1`: local vertex classification (Linear-incidence vs All-`Maj` `N_Maj*`);
* `lemma_C2`: 5-case pairwise unconditional non-balancedness via Dickson;
* `theorem_C`: every irreducible strictly 3-regular bijection is 100% `Type I` with bijective `π`;
* `corollary_D2`: every Single-AND bijection with `|T_i| ≤ 2` on `Vec n` (`n ≥ 4`) has `sign = 1`;
* `sign_eq_one_of_deg_le_three`: the general-`n` theorem on `Vec n` (`n ≥ 4`).
-/

namespace Formal.Proofs.ABSC

open Finset

/-! ### Irreducible strictly 3-regular bijections -/

/-- A strictly 3-regular bijection `F` satisfying (H1) (Theorem A+ does not apply)
and (H2) (Theorem B does not apply). -/
def Irreducible3Reg {n : ℕ} (F : Vec n → Vec n) : Prop :=
  Strictly3Reg F ∧
  (∀ v : Vec n, v ≠ 0 → ¬ HasRankLeOne F v) ∧
  (∀ k a : Fin n, a ≠ k → InRowSpan F k (basisVec a) →
    2 ≤ ((depCoords F a) \ (depCoords F k)).card)

/-- Under (H2), if `basisVec a ∈ V_k` (`a ≠ k`), then `a` appears in at most ONE coordinate of `I_k`. -/
theorem inter_depCoords_eq_of_H2 {n : ℕ} {F : Vec n → Vec n} (hirr : Irreducible3Reg F)
    {k a i j : Fin n} (hak : a ≠ k) (hea : InRowSpan F k (basisVec a))
    (hi_k : i ∈ depCoords F k) (hj_k : j ∈ depCoords F k)
    (hi_a : i ∈ depCoords F a) (hj_a : j ∈ depCoords F a) : i = j := by
  by_contra hij
  have hsub : ({i, j} : Finset (Fin n)) ⊆ depCoords F a ∩ depCoords F k := by
    intro s hs; simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact mem_inter.mpr ⟨hi_a, hi_k⟩
    · exact mem_inter.mpr ⟨hj_a, hj_k⟩
  have hge2 : 2 ≤ (depCoords F a ∩ depCoords F k).card := by
    calc 2 = ({i, j} : Finset (Fin n)).card := (card_pair hij).symm
      _ ≤ (depCoords F a ∩ depCoords F k).card := card_le_card hsub
  have hsum := Finset.card_sdiff_add_card_inter (depCoords F a) (depCoords F k)
  have h3 := hirr.1.2 a
  have hH2 := hirr.2.2 k a hak hea
  omega

/-- Helper: `rowVec (F · r) k` always lies in `InRowSpan F k`. -/
theorem rowVec_inRowSpan {n : ℕ} (F : Vec n → Vec n) (k r : Fin n) :
    InRowSpan F k (rowVec (fun x => F x r) k) := by
  refine ⟨Pi.single r 1, ?_⟩
  rw [Finset.sum_eq_single r]
  · simp
  · intro s _ hsr; simp [hsr]
  · simp

/-- Helper: `InRowSpan F k` is closed under addition. -/
theorem inRowSpan_add {n : ℕ} {F : Vec n → Vec n} {k : Fin n} {u v : Vec n}
    (hu : InRowSpan F k u) (hv : InRowSpan F k v) : InRowSpan F k (u + v) := by
  obtain ⟨c1, rfl⟩ := hu
  obtain ⟨c2, rfl⟩ := hv
  refine ⟨fun i => c1 i + c2 i, ?_⟩
  simp_rw [add_smul, Finset.sum_add_distrib]

/-- Helper: `rowVec` of `f` has `0` at every `j ∉ essSupport f` and at `k` itself. -/
theorem rowVec_self_zero {n : ℕ} (f : Vec n → ZMod 2) (k : Fin n) :
    rowVec f k k = 0 := bilin_self f (basisVec k)

/-- Helper: `bilin (f_1 + f_2) w x = bilin f_1 w x + bilin f_2 w x`. -/
theorem bilin_add_fun {n : ℕ} (f1 f2 : Vec n → ZMod 2) (w x : Vec n) :
    bilin (fun z => f1 z + f2 z) w x = bilin f1 w x + bilin f2 w x := by
  simp only [bilin]; ring

/-- Helper: `dot (basisVec a) x = x a`. -/
theorem dot_basisVec_left {n : ℕ} (a : Fin n) (x : Vec n) : dot (basisVec a) x = x a := by
  simp only [dot]
  rw [Finset.sum_eq_single a]
  · simp [basisVec]
  · intro i _ hia; simp [basisVec, hia]
  · simp

/-- Helper: `dot (u + v) x = dot u x + dot v x`. -/
theorem dot_add_left {n : ℕ} (u v x : Vec n) : dot (u + v) x = dot u x + dot v x := by
  simp only [dot, Pi.add_apply, add_mul, sum_add_distrib]

/-- Helper: if `∀ r, rowVec f r = 0` and `IsQuad f`, then `∀ u x, bilin f u x = 0`. -/
theorem bilin_eq_zero_of_rowVec_zero {n : ℕ} {f : Vec n → ZMod 2} (hf : IsQuad f)
    (hrow : ∀ r : Fin n, rowVec f r = 0) (u x : Vec n) : bilin f u x = 0 := by
  rw [vec_eq_sum_basisVec u]
  suffices ∀ s : Finset (Fin n), bilin f (∑ r ∈ s, u r • basisVec r) x = 0 from this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp [bilin_symm, bilin_zero_right]
  | insert r s hrs ih =>
    rw [sum_insert hrs, isQuad_bilin_add_left hf, ih, add_zero,
        bilin_symm, isQuad_bilin_smul_right hf, bilin_symm,
        isQuad_bilin_eq_dot_rowVec hf, hrow r]; simp [dot]

/-- Helper: for any quadratic `F`, if `∀ i, rowVec (F · i) k` lies in `{0, w}` (same `w` for all `i`),
then `HasRankLeOne F (basisVec k)`. -/
theorem hasRankLeOne_of_rowVec_subset_pair {n : ℕ} {F : Vec n → Vec n}
    (hquad : ∀ i : Fin n, IsQuad (fun x => F x i))
    (v w : Vec n)
    (hrow : ∀ i : Fin n, (fun x => bilin (fun y => F y i) v x) = 0 ∨
      (fun x => bilin (fun y => F y i) v x) = fun x => dot w x) :
    HasRankLeOne F v := by
  let vecW : Vec n := fun i => if (fun x => bilin (fun y => F y i) v x) = 0 then 0 else 1
  refine ⟨vecW, fun x => dot w x, fun x i => ?_⟩
  rcases hrow i with h0 | hw
  · simp only [vecW, h0, ↓reduceIte, mul_zero]; rfl
  · by_cases hzero : (fun x => bilin (fun y => F y i) v x) = 0
    · simp only [vecW, hzero, ↓reduceIte, mul_zero]; rfl
    · simp only [vecW, hzero, ↓reduceIte, mul_one]; exact congrFun hw x

/-- Helper: if `bilin (F · i) v x` lies in `span {w}` for all `x` and all `i`... wait:
more specifically, if every coordinate `i` has `bilin (F · i) v x = c_i * dot u x` for a single `u`,
then `HasRankLeOne F v`! -/
theorem hasRankLeOne_of_common_functional {n : ℕ} {F : Vec n → Vec n}
    (v u : Vec n) (c : Fin n → ZMod 2)
    (h : ∀ x : Vec n, ∀ i : Fin n, bilin (fun y => F y i) v x = dot u x * c i) :
    HasRankLeOne F v :=
  ⟨c, fun x => dot u x, h⟩

/-- Helper: `rowVec` gives `bilin` for any vector `v`! -/
theorem bilin_eq_sum_dot_rowVec {n : ℕ} {f : Vec n → ZMod 2} (hf : IsQuad f) (v x : Vec n) :
    bilin f v x = ∑ k : Fin n, v k * dot (rowVec f k) x := by
  conv_lhs => rw [vec_eq_sum_basisVec v]
  suffices ∀ s : Finset (Fin n),
      bilin f (∑ k ∈ s, v k • basisVec k) x = ∑ k ∈ s, v k * dot (rowVec f k) x from
    this Finset.univ
  intro s; induction s using Finset.induction_on with
  | empty => simp [bilin_symm, bilin_zero_right]
  | insert k s hks ih =>
    rw [sum_insert hks, sum_insert hks, isQuad_bilin_add_left hf, ih,
        bilin_symm, isQuad_bilin_smul_right hf, bilin_symm, isQuad_bilin_eq_dot_rowVec hf]

/-- For an irreducible strictly 3-regular bijection, no two distinct coordinates share the same support!
(Extracted from the exact proof of Corollary B1.) -/
theorem no_repeated_triple_of_irreducible {n : ℕ} (hn : 4 ≤ n)
    (F : Equiv.Perm (Vec n)) (hirr : Irreducible3Reg F)
    {i j : Fin n} (hij : i ≠ j) :
    essSupport (fun x => F x i) ≠ essSupport (fun x => F x j) := by
  intro hS
  have hquad : ∀ r : Fin n, IsQuad (fun x => F x r) := fun r =>
    isQuad_of_balanced_le3 (by omega) (balanced_coord_of_perm (by omega) F r) (by rw [hirr.1.1 r])
      (dependsOnVec_essSupport _)
  obtain ⟨a, b, c, hab, hac, hbc, hSi_eq⟩ := Finset.card_eq_three.mp (hirr.1.1 i)
  have hSj_eq : essSupport (fun x => F x j) = {a, b, c} := hS.symm.trans hSi_eq
  have hnot_wt1 : ∀ (r k u : Fin n), k ∈ ({a, b, c} : Finset (Fin n)) → u ∈ ({a, b, c} : Finset (Fin n)) →
      u ≠ k → rowVec (fun x => F x r) k = basisVec u → False := by
    intro r k u hk hu huk hrow
    have hIn : InRowSpan F k (basisVec u) := hrow ▸ rowVec_inRowSpan F k r
    have heq := inter_depCoords_eq_of_H2 hirr huk hIn
      (mem_filter.mpr ⟨mem_univ _, by rw [hSi_eq]; exact hk⟩) (mem_filter.mpr ⟨mem_univ _, by rw [hSj_eq]; exact hk⟩)
      (mem_filter.mpr ⟨mem_univ _, by rw [hSi_eq]; exact hu⟩) (mem_filter.mpr ⟨mem_univ _, by rw [hSj_eq]; exact hu⟩)
    exact hij heq
  have hti := classify_balanced_3var (by omega) (balanced_coord_of_perm (by omega) F i) hab hac hbc hSi_eq
  have htj := classify_balanced_3var (by omega) (balanced_coord_of_perm (by omega) F j) hab hac hbc hSj_eq
  rcases hti with ⟨hi_row, hi_lin⟩ | ⟨li, q1i, q2i, hi_perm, hi_dist, _, hi_rq1, _, _, _, _⟩ |
      ⟨ci, l1i, l2i, hi_perm, hi_dist, _, hi_rl1, _, _, _⟩ | ⟨hi_ra, hi_rb, hi_rc, hi_rout, hi_der⟩
  · rcases htj with ⟨hj_row, hj_lin⟩ | ⟨lj, q1j, q2j, hj_perm, hj_dist, _, hj_rq1, _, _, _, _⟩ |
        ⟨cj, l1j, l2j, hj_perm, hj_dist, _, hj_rl1, _, _, _⟩ | ⟨hj_ra, hj_rb, hj_rc, hj_rout, hj_der⟩
    · -- Both Lin3
      let g : Vec n → ZMod 2 := fun x => F x i + F x j
      have hg_bal : Balanced g := balanced_add_coord_of_perm (by omega) F hij
      have hg_no : ∀ k ∈ ({a, b, c} : Finset (Fin n)), ∀ z : Vec n, g (z + basisVec k) = g z := by
        intro k hk z; simp only [g, hi_lin k hk z, hj_lin k hk z]
        calc F z i + 1 + (F z j + 1) = F z i + F z j + (1 + 1) := by ring
          _ = F z i + F z j := by rw [show (1 : ZMod 2) + 1 = 0 by decide, add_zero]
      have hg_const : ∀ x : Vec n, g x = g 0 := by
        intro x
        have h1 := dependsOnVec_essSupport (fun z => F z i) x (x a • basisVec a + x b • basisVec b + x c • basisVec c)
        have h2 := dependsOnVec_essSupport (fun z => F z j) x (x a • basisVec a + x b • basisVec b + x c • basisVec c)
        have hagr : ∀ r ∈ ({a, b, c} : Finset (Fin n)),
            x r = (x a • basisVec a + x b • basisVec b + x c • basisVec c) r := by
          intro r hr; simp only [mem_insert, mem_singleton] at hr
          rcases hr with rfl | rfl | rfl
          · simp [basisVec, hab, hac]
          · simp [basisVec, hab.symm, hbc]
          · simp [basisVec, hac.symm, hbc.symm]
        have h0 : g x = g (x a • basisVec a + x b • basisVec b + x c • basisVec c) := by
          simp [g, h1 (by rw [hSi_eq]; exact hagr), h2 (by rw [hSj_eq]; exact hagr)]
        rw [h0]
        have hg_a : g (basisVec a) = g 0 := by simpa using hg_no a (by simp) 0
        have hg_b : g (basisVec b) = g 0 := by simpa using hg_no b (by simp) 0
        have hg_c : g (basisVec c) = g 0 := by simpa using hg_no c (by simp) 0
        rcases zmod2_eq_zero_or_one (x c) with hc | hc <;>
        rcases zmod2_eq_zero_or_one (x b) with hb | hb <;>
        rcases zmod2_eq_zero_or_one (x a) with ha | ha <;>
        simp [ha, hb, hc, hg_no a (by simp), hg_no b (by simp), hg_no c (by simp), hg_a, hg_b, hg_c]
      apply not_balanced_of_quad_ker_zero (by omega) (isQuad_add (hquad i) (hquad j)) _ hg_bal
      intro w _; change g w + g 0 = 0; rw [hg_const w, zmod2_add_self]
    · exact hnot_wt1 j q1j q2j (by rw [← hj_perm]; simp) (by rw [← hj_perm]; simp) hj_dist.2.2.symm hj_rq1
    · exact hnot_wt1 j l1j cj (by rw [← hj_perm]; simp) (by rw [← hj_perm]; simp) hj_dist.1 hj_rl1
    · -- Lin3 + Maj
      let g : Vec n → ZMod 2 := fun x => F x i + F x j
      have hg_bal : Balanced g := balanced_add_coord_of_perm (by omega) F hij
      have hbil_g : ∀ w x, bilin g w x = bilin (fun z => F z j) w x := fun w x => by
        rw [bilin_add_fun, bilin_eq_zero_of_rowVec_zero (hquad i) hi_row, zero_add]
      apply not_balanced_of_quad_ker_zero (by omega) (isQuad_add (hquad i) (hquad j)) _ hg_bal
      intro w hw
      have hwbc : w b = w c := by
        have h := hw (basisVec a); rw [hbil_g, bilin_symm, isQuad_bilin_eq_dot_rowVec (hquad j), hj_ra,
          dot_add_left, dot_basisVec_left, dot_basisVec_left] at h
        exact zmod2_eq_of_add_eq_zero h
      have hwac : w a = w c := by
        have h := hw (basisVec b); rw [hbil_g, bilin_symm, isQuad_bilin_eq_dot_rowVec (hquad j), hj_rb,
          dot_add_left, dot_basisVec_left, dot_basisVec_left] at h
        exact zmod2_eq_of_add_eq_zero h
      have hagr : ∀ r ∈ ({a, b, c} : Finset (Fin n)), w r = (w c • (basisVec a + basisVec b + basisVec c)) r := by
        intro r hr; simp only [mem_insert, mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · simp [hwac, basisVec, hab, hac]
        · simp [hwbc, basisVec, hab.symm, hbc]
        · simp [basisVec, hac.symm, hbc.symm]
      have hgw : g w = g (w c • (basisVec a + basisVec b + basisVec c)) := by
        simp [g, dependsOnVec_essSupport (fun z => F z i) w _ (by rw [hSi_eq]; exact hagr),
                 dependsOnVec_essSupport (fun z => F z j) w _ (by rw [hSj_eq]; exact hagr)]
      change g w + g 0 = 0
      rw [hgw]; rcases zmod2_eq_zero_or_one (w c) with hwc | hwc
      · simp [hwc, zmod2_add_self]
      · simp only [hwc, one_smul, g]
        have hi0 : F (basisVec a + basisVec b + basisVec c) i = F 0 i + 1 := by
          rw [hi_lin c (by simp), hi_lin b (by simp), show basisVec a = 0 + basisVec a by simp, hi_lin a (by simp)]
          calc F 0 i + 1 + 1 + 1 = F 0 i + (1 + 1) + 1 := by ring
            _ = F 0 i + 1 := by rw [show (1 : ZMod 2) + 1 = 0 by decide, add_zero]
        have hj0 : F (basisVec a + basisVec b + basisVec c) j = F 0 j + 1 := by simpa using hj_der 0
        rw [hi0, hj0]
        calc F 0 i + 1 + (F 0 j + 1) + (F 0 i + F 0 j)
            = (F 0 i + F 0 i) + (F 0 j + F 0 j) + (1 + 1) := by ring
          _ = 0 := by rw [zmod2_add_self, zmod2_add_self, show (1 : ZMod 2) + 1 = 0 by decide]; ring
  · exact hnot_wt1 i q1i q2i (by rw [← hi_perm]; simp) (by rw [← hi_perm]; simp) hi_dist.2.2.symm hi_rq1
  · exact hnot_wt1 i l1i ci (by rw [← hi_perm]; simp) (by rw [← hi_perm]; simp) hi_dist.1 hi_rl1
  · rcases htj with ⟨hj_row, hj_lin⟩ | ⟨lj, q1j, q2j, hj_perm, hj_dist, _, hj_rq1, _, _, _, _⟩ |
        ⟨cj, l1j, l2j, hj_perm, hj_dist, _, hj_rl1, _, _, _⟩ | ⟨hj_ra, hj_rb, hj_rc, hj_rout, hj_der⟩
    · -- Maj + Lin3
      let g : Vec n → ZMod 2 := fun x => F x i + F x j
      have hg_bal : Balanced g := balanced_add_coord_of_perm (by omega) F hij
      have hbil_g : ∀ w x, bilin g w x = bilin (fun z => F z i) w x := fun w x => by
        rw [bilin_add_fun, bilin_eq_zero_of_rowVec_zero (hquad j) hj_row, add_zero]
      apply not_balanced_of_quad_ker_zero (by omega) (isQuad_add (hquad i) (hquad j)) _ hg_bal
      intro w hw
      have hwbc : w b = w c := by
        have h := hw (basisVec a); rw [hbil_g, bilin_symm, isQuad_bilin_eq_dot_rowVec (hquad i), hi_ra,
          dot_add_left, dot_basisVec_left, dot_basisVec_left] at h
        exact zmod2_eq_of_add_eq_zero h
      have hwac : w a = w c := by
        have h := hw (basisVec b); rw [hbil_g, bilin_symm, isQuad_bilin_eq_dot_rowVec (hquad i), hi_rb,
          dot_add_left, dot_basisVec_left, dot_basisVec_left] at h
        exact zmod2_eq_of_add_eq_zero h
      have hagr : ∀ r ∈ ({a, b, c} : Finset (Fin n)), w r = (w c • (basisVec a + basisVec b + basisVec c)) r := by
        intro r hr; simp only [mem_insert, mem_singleton] at hr
        rcases hr with rfl | rfl | rfl
        · simp [hwac, basisVec, hab, hac]
        · simp [hwbc, basisVec, hab.symm, hbc]
        · simp [basisVec, hac.symm, hbc.symm]
      have hgw : g w = g (w c • (basisVec a + basisVec b + basisVec c)) := by
        simp [g, dependsOnVec_essSupport (fun z => F z i) w _ (by rw [hSi_eq]; exact hagr),
                 dependsOnVec_essSupport (fun z => F z j) w _ (by rw [hSj_eq]; exact hagr)]
      change g w + g 0 = 0
      rw [hgw]; rcases zmod2_eq_zero_or_one (w c) with hwc | hwc
      · simp [hwc, zmod2_add_self]
      · simp only [hwc, one_smul, g]
        have hj0 : F (basisVec a + basisVec b + basisVec c) j = F 0 j + 1 := by
          rw [hj_lin c (by simp), hj_lin b (by simp), show basisVec a = 0 + basisVec a by simp, hj_lin a (by simp)]
          calc F 0 j + 1 + 1 + 1 = F 0 j + (1 + 1) + 1 := by ring
            _ = F 0 j + 1 := by rw [show (1 : ZMod 2) + 1 = 0 by decide, add_zero]
        have hi0 : F (basisVec a + basisVec b + basisVec c) i = F 0 i + 1 := by simpa using hi_der 0
        rw [hi0, hj0]
        calc F 0 i + 1 + (F 0 j + 1) + (F 0 i + F 0 j)
            = (F 0 i + F 0 i) + (F 0 j + F 0 j) + (1 + 1) := by ring
          _ = 0 := by rw [zmod2_add_self, zmod2_add_self, show (1 : ZMod 2) + 1 = 0 by decide]; ring
    · exact hnot_wt1 j q1j q2j (by rw [← hj_perm]; simp) (by rw [← hj_perm]; simp) hj_dist.2.2.symm hj_rq1
    · exact hnot_wt1 j l1j cj (by rw [← hj_perm]; simp) (by rw [← hj_perm]; simp) hj_dist.1 hj_rl1
    · -- Both Maj: gives `HasRankLeOne F (basisVec k)` for some `k ∈ {a, b, c}`!
      -- Same short argument as Corollary B1!
      let g : Vec n → ZMod 2 := fun x => F x i + F x j
      have hg_quad : IsQuad g := isQuad_add (hquad i) (hquad j)
      have hg_bil0 : ∀ u x : Vec n, bilin g u x = 0 := by
        apply bilin_eq_zero_of_rowVec_zero hg_quad
        intro r
        have hadd : rowVec g r = rowVec (fun z => F z i) r + rowVec (fun z => F z j) r := by
          funext s; simp only [rowVec, bilin, g, Pi.add_apply]; ring
        rw [hadd]
        by_cases hra : r = a; · subst hra; rw [hi_ra, hj_ra]; funext s; exact zmod2_add_self _
        by_cases hrb : r = b; · subst hrb; rw [hi_rb, hj_rb]; funext s; exact zmod2_add_self _
        by_cases hrc : r = c; · subst hrc; rw [hi_rc, hj_rc]; funext s; exact zmod2_add_self _
        rw [hi_rout r (by simp [hra, hrb, hrc]), hj_rout r (by simp [hra, hrb, hrc]), add_zero]
      have hg_aff : ∀ u x : Vec n, g (x + u) + g x = g u + g 0 := by
        intro u x; have h := hg_bil0 u x; simp only [bilin] at h
        exact zmod2_eq_of_add_eq_zero (by rw [show (g (x + u) + g x) + (g u + g 0) = g (x + u) + g x + g u + g 0 by ring]; exact h)
      have hsum_abc : (g (basisVec a) + g 0) + (g (basisVec b) + g 0) + (g (basisVec c) + g 0) = 0 := by
        have h1 : g (basisVec a + basisVec b + basisVec c) + g 0 = 0 := by
          have hi0 : F (basisVec a + basisVec b + basisVec c) i = F 0 i + 1 := by simpa using hi_der 0
          have hj0 : F (basisVec a + basisVec b + basisVec c) j = F 0 j + 1 := by simpa using hj_der 0
          simp only [g, hi0, hj0]
          calc F 0 i + 1 + (F 0 j + 1) + (F 0 i + F 0 j)
              = (F 0 i + F 0 i) + (F 0 j + F 0 j) + (1 + 1) := by ring
            _ = 0 := by rw [zmod2_add_self, zmod2_add_self, show (1 : ZMod 2) + 1 = 0 by decide]; ring
        rw [← hg_aff (basisVec c) (basisVec a + basisVec b), ← hg_aff (basisVec b) (basisVec a)]
        calc g (basisVec a) + g 0 + (g (basisVec a + basisVec b) + g (basisVec a)) +
              (g (basisVec a + basisVec b + basisVec c) + g (basisVec a + basisVec b))
            = (g (basisVec a + basisVec b + basisVec c) + g 0) +
              (g (basisVec a) + g (basisVec a)) +
              (g (basisVec a + basisVec b) + g (basisVec a + basisVec b)) := by ring
          _ = 0 := by simp [h1, zmod2_add_self]
      have hex_k : ∃ k ∈ ({a, b, c} : Finset (Fin n)), g (basisVec k) + g 0 = 0 := by
        rcases zmod2_eq_zero_or_one (g (basisVec a) + g 0) with ha | ha; · exact ⟨a, by simp, ha⟩
        rcases zmod2_eq_zero_or_one (g (basisVec b) + g 0) with hb | hb; · exact ⟨b, by simp, hb⟩
        refine ⟨c, by simp, ?_⟩
        rw [ha, hb] at hsum_abc
        have haux : ∀ z : ZMod 2, 1 + 1 + z = 0 → z = 0 := by decide
        exact haux _ hsum_abc
      obtain ⟨k, hk, hgk0⟩ := hex_k
      have hDeq : ∀ x : Vec n, F (x + basisVec k) i + F x i = F (x + basisVec k) j + F x j := by
        intro x; have h := (hg_aff (basisVec k) x).trans hgk0; simp only [g] at h
        exact zmod2_eq_of_add_eq_zero (by rw [show (F (x + basisVec k) i + F x i) + (F (x + basisVec k) j + F x j) =
          F (x + basisVec k) i + F (x + basisVec k) j + (F x i + F x j) by ring]; exact h)
      have hi_Ik : i ∈ depCoords F k := by simp [depCoords, hSi_eq, hk]
      have hj_Ik : j ∈ depCoords F k := by simp [depCoords, hSj_eq, hk]
      have hrem : (depCoords F k \ {i, j}).card = 1 := by
        have hsub : ({i, j} : Finset (Fin n)) ⊆ depCoords F k := by
          intro s hs; simp only [mem_insert, mem_singleton] at hs; rcases hs with rfl | rfl; exact hi_Ik; exact hj_Ik
        rw [card_sdiff_of_subset hsub, hirr.1.2 k, card_pair hij]
      obtain ⟨r, hr_eq⟩ := card_eq_one.mp hrem
      have hr_in : r ∈ depCoords F k := (mem_sdiff.mp (by rw [hr_eq]; simp)).1
      have hr_ne_i : r ≠ i := by intro h; have : r ∉ ({i, j} : Finset (Fin n)) := (mem_sdiff.mp (by rw [hr_eq]; simp)).2; simp [h] at this
      have hr_ne_j : r ≠ j := by intro h; have : r ∉ ({i, j} : Finset (Fin n)) := (mem_sdiff.mp (by rw [hr_eq]; simp)).2; simp [h] at this
      have hIk_eq : depCoords F k = {i, j, r} := by
        ext s; constructor
        · intro hs; by_cases hsi : s = i; simp [hsi]; by_cases hsj : s = j; simp [hsj]
          have : s ∈ ({r} : Finset (Fin n)) := by rw [← hr_eq]; exact mem_sdiff.mpr ⟨hs, by simp [hsi, hsj]⟩
          simp [mem_singleton.mp this]
        · intro hs; simp only [mem_insert, mem_singleton] at hs
          rcases hs with rfl | rfl | rfl; exact hi_Ik; exact hj_Ik; exact hr_in
      -- Since `D_i = D_j` and `(D_i, D_j, D_r) ≠ (0,0,0)` everywhere, `rowVec f_r k` must equal `0` or `rowVec f_i k`!
      -- Equivalently `rowVec f_r k = 0` or `rowVec f_r k = rowVec f_i k`, because `D_i x = 0 → D_r x = 1`!
      -- Even shorter: `∀ x, bilin (F · s) e_k x` is a scalar multiple of `dot (rowVec f_i k) x`?
      -- Wait: `D_r x = 1` whenever `D_i x = 0` means the affine function `D_r` is constant `1` on the affine
      -- hyperplane `D_i = 0`, so the linear part of `D_r` is either `0` or equal to the linear part of `D_i`!!
      -- PROOF IN 5 LINES: `D_i x = dot wi x + ci`, `D_r x = dot wr x + cr`. For any `x` with `dot wi x = 0`:
      -- pick `x0` with `dot wi x0 = ci` (exists since `wi = rowVec f_i k ≠ 0`!), then `D_i x0 = 0` AND
      -- `D_i (x0 + x) = 0`, so `D_r x0 = 1 = D_r (x0 + x)`, giving `dot wr x = 0`!!
      -- Hence `ker(dot wi) ⊆ ker(dot wr)`, so `wr = 0` or `wr = wi`!!
      let wi := rowVec (fun z => F z i) k
      let wr := rowVec (fun z => F z r) k
      have hwi_ne : wi ≠ 0 := by
        simp only [mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl | rfl
        · intro h; have := congrFun h b; simp [wi, hi_ra, basisVec, hbc] at this
        · intro h; have := congrFun h a; simp [wi, hi_rb, basisVec, hac] at this
        · intro h; have := congrFun h a; simp [wi, hi_rc, basisVec, hab] at this
      have hDi_eq : ∀ x : Vec n, F (x + basisVec k) i + F x i = dot wi x + (F (basisVec k) i + F 0 i) := by
        intro x
        have hb := isQuad_bilin_eq_dot_rowVec (hquad i) k x
        simp only [bilin] at hb; rw [← hb]
        have h1 := zmod2_add_self (F (basisVec k) i); have h2 := zmod2_add_self (F 0 i)
        calc F (x + basisVec k) i + F x i
            = F (x + basisVec k) i + F x i + (F (basisVec k) i + F (basisVec k) i) + (F 0 i + F 0 i) := by
                rw [h1, h2]; ring
          _ = (F (x + basisVec k) i + F x i + F (basisVec k) i + F 0 i) + (F (basisVec k) i + F 0 i) := by ring
      have hDr_eq : ∀ x : Vec n, F (x + basisVec k) r + F x r = dot wr x + (F (basisVec k) r + F 0 r) := by
        intro x
        have hb := isQuad_bilin_eq_dot_rowVec (hquad r) k x
        simp only [bilin] at hb; rw [← hb]
        have h1 := zmod2_add_self (F (basisVec k) r); have h2 := zmod2_add_self (F 0 r)
        calc F (x + basisVec k) r + F x r
            = F (x + basisVec k) r + F x r + (F (basisVec k) r + F (basisVec k) r) + (F 0 r + F 0 r) := by
                rw [h1, h2]; ring
          _ = (F (x + basisVec k) r + F x r + F (basisVec k) r + F 0 r) + (F (basisVec k) r + F 0 r) := by ring
      have hDr_one_of_Di_zero : ∀ x : Vec n, F (x + basisVec k) i + F x i = 0 → F (x + basisVec k) r + F x r = 1 := by
        intro x h0
        rcases zmod2_eq_zero_or_one (F (x + basisVec k) r + F x r) with hr0 | hr1; swap; exact hr1
        exfalso
        have hFx : F (x + basisVec k) = F x := by
          funext s
          have hzero : F (x + basisVec k) s + F x s = 0 := by
            by_cases hsi : s = i; · subst hsi; exact h0
            by_cases hsj : s = j; · subst hsj; rw [← hDeq x]; exact h0
            by_cases hsr : s = r; · subst hsr; exact hr0
            have hnot : k ∉ essSupport (fun z => F z s) := by
              have : s ∉ depCoords F k := by rw [hIk_eq]; simp [hsi, hsj, hsr]
              simpa [depCoords] using this
            have hno : F (x + basisVec k) s = F x s := by
              by_contra h; exact hnot ((mem_essSupport _ k).mpr ⟨x, h⟩)
            rw [hno, zmod2_add_self]
          exact zmod2_eq_of_add_eq_zero hzero
        have hkx := congrFun (F.injective hFx) k; simp only [Pi.add_apply, basisVec, Pi.single_eq_same] at hkx
        rcases zmod2_eq_zero_or_one (x k) with p | p <;> rw [p] at hkx <;> revert hkx <;> decide
      -- Pick `x0` with `dot wi x0 = F (basisVec k) i + F 0 i`
      have hex_x0 : ∃ x0 : Vec n, dot wi x0 = F (basisVec k) i + F 0 i := by
        have hexp : ∃ p : Fin n, wi p = 1 := by
          by_contra h; push Not at h; apply hwi_ne; funext p
          rcases zmod2_eq_zero_or_one (wi p) with h0 | h1; exact h0; exact absurd h1 (h p)
        obtain ⟨p, hp⟩ := hexp
        refine ⟨(F (basisVec k) i + F 0 i) • basisVec p, ?_⟩
        simp only [dot, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single p]
        · simp [hp, basisVec]
        · intro q _ hqp; simp [basisVec, hqp]
        · simp
      obtain ⟨x0, hx0⟩ := hex_x0
      have hker_sub : ∀ x : Vec n, dot wi x = 0 → dot wr x = 0 := by
        intro x hwx
        have h1 : F (x0 + basisVec k) i + F x0 i = 0 := by rw [hDi_eq, hx0, zmod2_add_self]
        have h2 : F ((x0 + x) + basisVec k) i + F (x0 + x) i = 0 := by
          rw [hDi_eq]; have : dot wi (x0 + x) = dot wi x0 + dot wi x := by
            simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]
          rw [this, hx0, hwx, add_zero, zmod2_add_self]
        have hr1 := hDr_one_of_Di_zero x0 h1
        have hr2 := hDr_one_of_Di_zero (x0 + x) h2
        rw [hDr_eq] at hr1 hr2
        have : dot wr (x0 + x) = dot wr x0 + dot wr x := by
          simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]
        rw [this] at hr2
        have haux : ∀ p q s : ZMod 2, p + s = 1 → p + q + s = 1 → q = 0 := by decide
        exact haux _ _ _ hr1 hr2
      -- `ker(dot wi) ⊆ ker(dot wr)` implies `wr = 0 ∨ wr = wi`!
      have hwr_eq : wr = 0 ∨ wr = wi := by
        have hexp : ∃ p : Fin n, wi p = 1 := by
          by_contra h; push Not at h; apply hwi_ne; funext p
          rcases zmod2_eq_zero_or_one (wi p) with h0 | h1; exact h0; exact absurd h1 (h p)
        obtain ⟨p, hp⟩ := hexp
        rcases zmod2_eq_zero_or_one (wr p) with hwrp | hwrp
        · left; funext q
          rcases zmod2_eq_zero_or_one (wi q) with hwiq | hwiq
          · have hdot0 : dot wi (basisVec q) = 0 := by
              rw [dot]; rw [Finset.sum_eq_single q]; simp [basisVec, hwiq]; intro s _ hsq; simp [basisVec, hsq]; simp
            have := hker_sub (basisVec q) hdot0
            rw [dot] at this; rw [Finset.sum_eq_single q] at this
            · simpa [basisVec] using this
            · intro s _ hsq; simp [basisVec, hsq]
            · simp
          · have hdot0 : dot wi (basisVec q + basisVec p) = 0 := by
              simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]
              have h1 : (∑ s : Fin n, wi s * basisVec q s) = wi q := by
                rw [Finset.sum_eq_single q]; simp [basisVec]; intro s _ hsq; simp [basisVec, hsq]; simp
              have h2 : (∑ s : Fin n, wi s * basisVec p s) = wi p := by
                rw [Finset.sum_eq_single p]; simp [basisVec]; intro s _ hsp; simp [basisVec, hsp]; simp
              rw [h1, h2, hwiq, hp]; decide
            have := hker_sub (basisVec q + basisVec p) hdot0
            simp only [dot, Pi.add_apply, mul_add, sum_add_distrib] at this
            have h1 : (∑ s : Fin n, wr s * basisVec q s) = wr q := by
              rw [Finset.sum_eq_single q]; simp [basisVec]; intro s _ hsq; simp [basisVec, hsq]; simp
            have h2 : (∑ s : Fin n, wr s * basisVec p s) = wr p := by
              rw [Finset.sum_eq_single p]; simp [basisVec]; intro s _ hsp; simp [basisVec, hsp]; simp
            rw [h1, h2, hwrp, add_zero] at this; exact this
        · right; funext q
          rcases zmod2_eq_zero_or_one (wi q) with hwiq | hwiq
          · have hdot0 : dot wi (basisVec q) = 0 := by
              rw [dot]; rw [Finset.sum_eq_single q]; simp [basisVec, hwiq]; intro s _ hsq; simp [basisVec, hsq]; simp
            have := hker_sub (basisVec q) hdot0
            rw [dot] at this; rw [Finset.sum_eq_single q] at this
            · simpa [basisVec, hwiq] using this
            · intro s _ hsq; simp [basisVec, hsq]
            · simp
          · have hdot0 : dot wi (basisVec q + basisVec p) = 0 := by
              simp only [dot, Pi.add_apply, mul_add, sum_add_distrib]
              have h1 : (∑ s : Fin n, wi s * basisVec q s) = wi q := by
                rw [Finset.sum_eq_single q]; simp [basisVec]; intro s _ hsq; simp [basisVec, hsq]; simp
              have h2 : (∑ s : Fin n, wi s * basisVec p s) = wi p := by
                rw [Finset.sum_eq_single p]; simp [basisVec]; intro s _ hsp; simp [basisVec, hsp]; simp
              rw [h1, h2, hwiq, hp]; decide
            have := hker_sub (basisVec q + basisVec p) hdot0
            simp only [dot, Pi.add_apply, mul_add, sum_add_distrib] at this
            have h1 : (∑ s : Fin n, wr s * basisVec q s) = wr q := by
              rw [Finset.sum_eq_single q]; simp [basisVec]; intro s _ hsq; simp [basisVec, hsq]; simp
            have h2 : (∑ s : Fin n, wr s * basisVec p s) = wr p := by
              rw [Finset.sum_eq_single p]; simp [basisVec]; intro s _ hsp; simp [basisVec, hsp]; simp
            rw [h1, h2, hwrp] at this
            rw [hwiq]
            have haux : ∀ z : ZMod 2, z + 1 = 0 → z = 1 := by decide
            exact haux _ this
      -- Every coordinate `s` has `rowVec (F · s) k ∈ {0, wi}`, so `HasRankLeOne F (basisVec k)`, contradicting `(H1)`!
      have hr1 : HasRankLeOne F (basisVec k) := by
        apply hasRankLeOne_of_rowVec_subset_pair hquad (basisVec k) wi
        intro s
        by_cases hsi : s = i
        · subst hsi; right; funext x; exact isQuad_bilin_eq_dot_rowVec (hquad s) k x
        · by_cases hsj : s = j
          · rw [hsj]; right; funext x
            rw [isQuad_bilin_eq_dot_rowVec (hquad j) k x]
            have hrow_eq : rowVec (fun z => F z j) k = wi := by
              dsimp only [wi]
              simp only [mem_insert, mem_singleton] at hk
              rcases hk with rfl | rfl | rfl
              · rw [hj_ra, hi_ra]
              · rw [hj_rb, hi_rb]
              · rw [hj_rc, hi_rc]
            rw [hrow_eq]
          · by_cases hsr : s = r
            · rw [hsr]
              rcases hwr_eq with h0 | hw
              · left; funext x; rw [isQuad_bilin_eq_dot_rowVec (hquad r) k x]; change dot wr x = 0; rw [h0]; simp [dot]
              · right; funext x; rw [isQuad_bilin_eq_dot_rowVec (hquad r) k x]; change dot wr x = dot wi x; rw [hw]
            · left; funext x
              have hnot : k ∉ essSupport (fun z => F z s) := by
                have : s ∉ depCoords F k := by rw [hIk_eq]; simp [hsi, hsj, hsr]
                simpa [depCoords] using this
              rw [isQuad_bilin_eq_dot_rowVec (hquad s) k x, rowVec_eq_zero_of_not_mem_essSupport hnot]
              simp [dot]
      exact hirr.2.1 (basisVec k) (by intro h; have := congrFun h k; simp [basisVec] at this) hr1

/-! ### Canonical 4-Type Predicates & Special Sets -/

def isLin3 {n : ℕ} (f : Vec n → ZMod 2) : Prop :=
  ∀ k : Fin n, rowVec f k = 0

def isTypeI {n : ℕ} (f : Vec n → ZMod 2) : Prop :=
  ∃ c p q : Fin n, c ≠ p ∧ c ≠ q ∧ p ≠ q ∧ essSupport f = {c, p, q} ∧
    rowVec f c = 0 ∧ rowVec f p = basisVec q ∧ rowVec f q = basisVec p ∧
    (∀ r, r ∉ ({c, p, q} : Finset (Fin n)) → rowVec f r = 0) ∧
    (∀ x, f (x + basisVec c) = f x + 1) ∧
    (∃ α β γ : ZMod 2, ∀ x, f x = x c + (x p + α) * (x q + β) + γ)

def isMUX {n : ℕ} (f : Vec n → ZMod 2) : Prop :=
  ∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ essSupport f = {a, b, c} ∧
    rowVec f a = basisVec b + basisVec c ∧ rowVec f b = basisVec a ∧ rowVec f c = basisVec a ∧
    (∀ r, r ∉ ({a, b, c} : Finset (Fin n)) → rowVec f r = 0) ∧
    (∀ x, f (x + (basisVec b + basisVec c)) = f x + 1)

def isMaj {n : ℕ} (f : Vec n → ZMod 2) : Prop :=
  ∃ a b c : Fin n, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ essSupport f = {a, b, c} ∧
    rowVec f a = basisVec b + basisVec c ∧ rowVec f b = basisVec a + basisVec c ∧
    rowVec f c = basisVec a + basisVec b ∧
    (∀ r, r ∉ ({a, b, c} : Finset (Fin n)) → rowVec f r = 0) ∧
    (∀ x, f (x + (basisVec a + basisVec b + basisVec c)) = f x + 1)

theorem classify_four_types {n : ℕ} (hn : 3 ≤ n) {f : Vec n → ZMod 2}
    (hbal : Balanced f) (hcard : (essSupport f).card = 3) :
    isLin3 f ∨ isTypeI f ∨ isMUX f ∨ isMaj f := by
  obtain ⟨a, b, c, hab, hac, hbc, hess⟩ := Finset.card_eq_three.mp hcard
  rcases classify_balanced_3var hn hbal hab hac hbc hess with
    ⟨hrow, _⟩ |
    ⟨lv, q1, q2, hperm, hdist, hrl, hrq1, hrq2, hrout, hder, hform⟩ |
    ⟨ct, l1, l2, hperm, hdist, hrc, hrl1, hrl2, hrout, hder⟩ |
    ⟨hra, hrb, hrc, hrout, hder⟩
  · exact Or.inl hrow
  · exact Or.inr (Or.inl ⟨lv, q1, q2, hdist.1, hdist.2.1, hdist.2.2, hess.trans hperm.symm,
      hrl, hrq1, hrq2, fun r hr => hrout r (hperm ▸ hr), hder, hform⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨ct, l1, l2, hdist.1, hdist.2.1, hdist.2.2, hess.trans hperm.symm,
      hrc, hrl1, hrl2, fun r hr => hrout r (hperm ▸ hr), hder⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨a, b, c, hab, hac, hbc, hess, hra, hrb, hrc, hrout, hder⟩))

open Classical in
/-- The special variable set `σ(f)` for coordinates of type `Type I`, `MUX`, or `Maj`. -/
noncomputable def specialSet {n : ℕ} (f : Vec n → ZMod 2) : Finset (Fin n) :=
  if isTypeI f then (essSupport f).filter (fun k => rowVec f k = 0)
  else if isMUX f then (essSupport f).filter (fun k => ∃ a : Fin n, rowVec f k = basisVec a)
  else if isMaj f then essSupport f
  else ∅

theorem basisVec_ne_zero {n : ℕ} (a : Fin n) : basisVec a ≠ (0 : Vec n) := by
  intro h; have := congrFun h a; simp [basisVec] at this

theorem basisVec_add_ne_zero {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    basisVec a + basisVec b ≠ (0 : Vec n) := by
  intro h; have := congrFun h a; simp [basisVec, hab] at this

theorem basisVec_add_ne_basisVec {n : ℕ} {a b c : Fin n} (hab : a ≠ b) :
    basisVec a + basisVec b ≠ basisVec c := by
  intro h
  by_cases hca : c = a
  · subst hca; have := congrFun h b; simp [basisVec, hab.symm] at this
  · have := congrFun h a; simp [basisVec, hab, Ne.symm hca] at this

theorem not_isLin3_of_isTypeI {n : ℕ} {f : Vec n → ZMod 2} (h : isTypeI f) : ¬ isLin3 f := by
  obtain ⟨_, p, q, _, _, _, _, _, hrp, _, _, _, _⟩ := h
  intro hl; exact basisVec_ne_zero q (hrp.symm.trans (hl p))

theorem not_isLin3_of_isMUX {n : ℕ} {f : Vec n → ZMod 2} (h : isMUX f) : ¬ isLin3 f := by
  obtain ⟨a, b, _, _, _, _, _, _, hrb, _, _, _⟩ := h
  intro hl; exact basisVec_ne_zero a (hrb.symm.trans (hl b))

theorem not_isLin3_of_isMaj {n : ℕ} {f : Vec n → ZMod 2} (h : isMaj f) : ¬ isLin3 f := by
  obtain ⟨a, b, c, _, _, hbc, _, hra, _, _, _, _⟩ := h
  intro hl; exact basisVec_add_ne_zero hbc (hra.symm.trans (hl a))

theorem not_isTypeI_of_isMUX {n : ℕ} {f : Vec n → ZMod 2} (h : isMUX f) : ¬ isTypeI f := by
  obtain ⟨a, b, c, hab, hac, hbc, hess, hra, hrb, hrc, _, _⟩ := h
  rintro ⟨lv, _, _, _, _, _, hess2, hrl, _, _, _, _, _⟩
  have hmem : lv ∈ ({a, b, c} : Finset (Fin n)) := by rw [← hess, hess2]; simp
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact basisVec_add_ne_zero hbc (hra.symm.trans hrl)
  · exact basisVec_ne_zero a (hrb.symm.trans hrl)
  · exact basisVec_ne_zero a (hrc.symm.trans hrl)

theorem not_isTypeI_of_isMaj {n : ℕ} {f : Vec n → ZMod 2} (h : isMaj f) : ¬ isTypeI f := by
  obtain ⟨a, b, c, hab, hac, hbc, hess, hra, hrb, hrc, _, _⟩ := h
  rintro ⟨lv, _, _, _, _, _, hess2, hrl, _, _, _, _, _⟩
  have hmem : lv ∈ ({a, b, c} : Finset (Fin n)) := by rw [← hess, hess2]; simp
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact basisVec_add_ne_zero hbc (hra.symm.trans hrl)
  · exact basisVec_add_ne_zero hac (hrb.symm.trans hrl)
  · exact basisVec_add_ne_zero hab (hrc.symm.trans hrl)

theorem not_isMUX_of_isMaj {n : ℕ} {f : Vec n → ZMod 2} (h : isMaj f) : ¬ isMUX f := by
  obtain ⟨a, b, c, hab, hac, hbc, hess, hra, hrb, hrc, _, _⟩ := h
  rintro ⟨ct, l1, _, _, _, _, hess2, _, hrl1, _, _, _⟩
  have hmem : l1 ∈ ({a, b, c} : Finset (Fin n)) := by rw [← hess, hess2]; simp
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl
  · exact basisVec_add_ne_basisVec hbc (hra.symm.trans hrl1)
  · exact basisVec_add_ne_basisVec hac (hrb.symm.trans hrl1)
  · exact basisVec_add_ne_basisVec hab (hrc.symm.trans hrl1)

theorem specialSet_of_isTypeI {n : ℕ} {f : Vec n → ZMod 2} {c p q : Fin n}
    (hcp : c ≠ p) (hcq : c ≠ q) (hpq : p ≠ q) (hess : essSupport f = {c, p, q})
    (hrc : rowVec f c = 0) (hrp : rowVec f p = basisVec q) (hrq : rowVec f q = basisVec p)
    (hT : isTypeI f) :
    specialSet f = {c} := by
  simp only [specialSet, hT, ↓reduceIte, hess]
  ext k; simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, hk⟩
    · rfl
    · exact absurd (hrp.symm.trans hk) (basisVec_ne_zero q)
    · exact absurd (hrq.symm.trans hk) (basisVec_ne_zero p)
  · rintro rfl; exact ⟨Or.inl rfl, hrc⟩

theorem specialSet_of_isMUX {n : ℕ} {f : Vec n → ZMod 2} {a b c : Fin n}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hess : essSupport f = {a, b, c})
    (hra : rowVec f a = basisVec b + basisVec c) (hrb : rowVec f b = basisVec a)
    (hrc : rowVec f c = basisVec a) (hM : isMUX f) :
    specialSet f = {b, c} := by
  have hnT := not_isTypeI_of_isMUX hM
  simp only [specialSet, hnT, hM, ↓reduceIte, hess]
  ext k; simp only [mem_filter, mem_insert, mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl, ⟨u, hu⟩⟩
    · exact absurd (hra.symm.trans hu) (basisVec_add_ne_basisVec hbc)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inl rfl), a, hrb⟩
    · exact ⟨Or.inr (Or.inr rfl), a, hrc⟩

theorem specialSet_of_isMaj {n : ℕ} {f : Vec n → ZMod 2} (hM : isMaj f) :
    specialSet f = essSupport f := by
  have hnT := not_isTypeI_of_isMaj hM
  have hnM := not_isMUX_of_isMaj hM
  simp [specialSet, hnT, hnM, hM]

/-! ### Lemma C.1 (Local Classification at Every Variable) -/

private theorem finset_pair_comm {α : Type*} [DecidableEq α] (a b : α) :
    ({a, b} : Finset α) = {b, a} := by
  ext s; simp only [mem_insert, mem_singleton]; exact or_comm

private theorem finset_triple_acb {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {a, c, b} := by
  ext s; simp only [mem_insert, mem_singleton]
  exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩

private theorem finset_triple_bac {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, a, c} := by
  ext s; simp only [mem_insert, mem_singleton]
  exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩

private theorem finset_triple_cab {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {c, a, b} := by
  ext s; simp only [mem_insert, mem_singleton]
  exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩

private theorem finset_triple_bca {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {b, c, a} := by
  ext s; simp only [mem_insert, mem_singleton]
  exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩

private theorem finset_triple_cba {α : Type*} [DecidableEq α] (a b c : α) :
    ({a, b, c} : Finset α) = {c, b, a} := by
  ext s; simp only [mem_insert, mem_singleton]
  exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩

private theorem exists_orth_vec3 : ∀ x : Vec 3, ∃ c : Vec 3, c ≠ 0 ∧ dot c x = 0 := by decide

private theorem exists_orth2_vec3 :
    ∀ x y : Vec 3, ∃ c : Vec 3, c ≠ 0 ∧ dot c x = 0 ∧ dot c y = 0 := by decide

set_option maxHeartbeats 400000 in
/-- At every variable `k` of an irreducible strictly 3-regular bijection, either:
1. Exactly one `i ∈ I_k` has `rowVec (F · i) k = 0` (Linear-incidence type), OR
2. All three coordinates in `I_k` are `Maj` on `{k, u, v}, {k, v, w}, {k, w, u}` (`k ∈ N_Maj*`). -/
theorem lemma_C1 {n : ℕ} (hn : 4 ≤ n) (F : Equiv.Perm (Vec n)) (hirr : Irreducible3Reg F)
    (k : Fin n) :
    ((depCoords F k).filter (fun i => rowVec (fun x => F x i) k = 0)).card = 1 ∨
    (∃ i1 i2 i3 u v w : Fin n,
      i1 ≠ i2 ∧ i1 ≠ i3 ∧ i2 ≠ i3 ∧
      u ≠ k ∧ v ≠ k ∧ w ≠ k ∧ u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      depCoords F k = {i1, i2, i3} ∧
      isMaj (fun x => F x i1) ∧ essSupport (fun x => F x i1) = {k, u, v} ∧
      isMaj (fun x => F x i2) ∧ essSupport (fun x => F x i2) = {k, v, w} ∧
      isMaj (fun x => F x i3) ∧ essSupport (fun x => F x i3) = {k, w, u}) := by
  have hquad : ∀ i : Fin n, IsQuad (fun x => F x i) := fun i =>
    isQuad_of_balanced_le3 (by omega) (balanced_coord_of_perm (by omega) F i) (by rw [hirr.1.1 i])
      (dependsOnVec_essSupport _)
  obtain ⟨i1, i2, i3, h12, h13, h23, hIk⟩ := Finset.card_eq_three.mp (hirr.1.2 k)
  let w1 := rowVec (fun x => F x i1) k
  let w2 := rowVec (fun x => F x i2) k
  let w3 := rowVec (fun x => F x i3) k
  -- Helper: at most one of `w1, w2, w3` can be `0` (otherwise `HasRankLeOne F (basisVec k)`)!
  have hnot_two_zero : ∀ a b c : Fin n, depCoords F k = {a, b, c} →
      rowVec (fun x => F x a) k = 0 → rowVec (fun x => F x b) k = 0 → False := by
    intro a b c hset ha hb
    apply hirr.2.1 (basisVec k) (basisVec_ne_zero k)
    apply hasRankLeOne_of_rowVec_subset_pair hquad (basisVec k) (rowVec (fun x => F x c) k)
    intro s
    by_cases hsc : s = c
    · subst hsc; right; funext x; exact isQuad_bilin_eq_dot_rowVec (hquad s) k x
    · left; funext x; rw [isQuad_bilin_eq_dot_rowVec (hquad s) k x]
      by_cases hsa : s = a; · subst hsa; rw [ha]; simp [dot]
      by_cases hsb : s = b; · subst hsb; rw [hb]; simp [dot]
      have hnot : k ∉ essSupport (fun z => F z s) := by
        have : s ∉ depCoords F k := by rw [hset]; simp [hsa, hsb, hsc]
        simpa [depCoords] using this
      rw [rowVec_eq_zero_of_not_mem_essSupport hnot]; simp [dot]
  -- If any of `w1, w2, w3` is `0`, then by `hnot_two_zero`, EXACTLY one is `0`!
  by_cases hz : w1 = 0 ∨ w2 = 0 ∨ w3 = 0
  · left
    rcases hz with h1 | h2 | h3
    · have h2ne : w2 ≠ 0 := fun h => hnot_two_zero i1 i2 i3 hIk h1 h
      have h3ne : w3 ≠ 0 := fun h => hnot_two_zero i1 i3 i2 (hIk.trans (finset_triple_acb _ _ _)) h1 h
      have hf : (depCoords F k).filter (fun i => rowVec (fun x => F x i) k = 0) = {i1} := by
        rw [hIk]; ext s; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hs⟩; rfl; exact absurd hs h2ne; exact absurd hs h3ne
        · rintro rfl; exact ⟨Or.inl rfl, h1⟩
      rw [hf, card_singleton]
    · have h1ne : w1 ≠ 0 := fun h => hnot_two_zero i1 i2 i3 hIk h h2
      have h3ne : w3 ≠ 0 := fun h => hnot_two_zero i2 i3 i1 (hIk.trans (finset_triple_bca _ _ _)) h2 h
      have hf : (depCoords F k).filter (fun i => rowVec (fun x => F x i) k = 0) = {i2} := by
        rw [hIk]; ext s; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hs⟩; exact absurd hs h1ne; rfl; exact absurd hs h3ne
        · rintro rfl; exact ⟨Or.inr (Or.inl rfl), h2⟩
      rw [hf, card_singleton]
    · have h1ne : w1 ≠ 0 := fun h => hnot_two_zero i1 i3 i2 (hIk.trans (finset_triple_acb _ _ _)) h h3
      have h2ne : w2 ≠ 0 := fun h => hnot_two_zero i2 i3 i1 (hIk.trans (finset_triple_bca _ _ _)) h h3
      have hf : (depCoords F k).filter (fun i => rowVec (fun x => F x i) k = 0) = {i3} := by
        rw [hIk]; ext s; simp only [mem_filter, mem_insert, mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hs⟩; exact absurd hs h1ne; exact absurd hs h2ne; rfl
        · rintro rfl; exact ⟨Or.inr (Or.inr rfl), h3⟩
      rw [hf, card_singleton]
  -- Otherwise all three `w1, w2, w3` are nonzero!
  push Not at hz
  obtain ⟨hw1, hw2, hw3⟩ := hz
  -- Since `F` is injective, `w1, w2, w3` are linearly dependent over `ZMod 2`:
  -- otherwise `x ↦ (dot w1 x, dot w2 x, dot w3 x)` would be surjective onto `Vec 3`, hitting `u = (D_{e_k} f_i(0))`, contradiction!
  have hdep3 : w1 = w2 ∨ w1 = w3 ∨ w2 = w3 ∨ w1 + w2 + w3 = 0 := by
    by_contra hno; push Not at hno
    obtain ⟨hn12, hn13, hn23, hn123⟩ := hno
    -- Show linear map `φ x := ![dot w1 x, dot w2 x, dot w3 x]` is surjective onto `Vec 3`!
    -- Equivalently its dual (rows `w1, w2, w3`) is linearly independent, so `φ` has rank 3 = surjective!
    -- Direct finite proof: if `φ` is NOT surjective, its image is a proper subspace of `Vec 3`, so some
    -- nonzero `(c1, c2, c3) : Vec 3` annihilates `Im(φ)`, i.e. `∀ x, c1*dot w1 x + c2*dot w2 x + c3*dot w3 x = 0`,
    -- giving `c1•w1 + c2•w2 + c3•w3 = 0`!
    let φ : Vec n →ₗ[ZMod 2] Vec 3 :=
      { toFun := fun x r => if r = 0 then dot w1 x else if r = 1 then dot w2 x else dot w3 x
        map_add' := fun x y => by funext r; fin_cases r <;> simp [dot, mul_add, sum_add_distrib]
        map_smul' := fun c x => by funext r; fin_cases r <;> simp [dot, Finset.mul_sum]; all_goals (apply Finset.sum_congr rfl; intro j _; ring) }
    have hnot_surj : ¬ Function.Surjective φ := by
      intro hsurj
      let u3 : Vec 3 := fun r =>
        if r = 0 then F (basisVec k) i1 + F 0 i1
        else if r = 1 then F (basisVec k) i2 + F 0 i2
        else F (basisVec k) i3 + F 0 i3
      obtain ⟨x, hx⟩ := hsurj u3
      have hFx : F (x + basisVec k) = F x := by
        funext s
        have hzero : F (x + basisVec k) s + F x s = 0 := by
          have hb : ∀ r : Fin n, F (x + basisVec k) r + F x r =
              dot (rowVec (fun z => F z r) k) x + (F (basisVec k) r + F 0 r) := by
            intro r
            have := isQuad_bilin_eq_dot_rowVec (hquad r) k x; simp only [bilin] at this; rw [← this]
            have h1 := zmod2_add_self (F (basisVec k) r); have h2 := zmod2_add_self (F 0 r)
            calc F (x + basisVec k) r + F x r
                = F (x + basisVec k) r + F x r + (F (basisVec k) r + F (basisVec k) r) + (F 0 r + F 0 r) := by
                    rw [h1, h2]; ring
              _ = (F (x + basisVec k) r + F x r + F (basisVec k) r + F 0 r) + (F (basisVec k) r + F 0 r) := by ring
          by_cases hs1 : s = i1
          · subst hs1; rw [hb]; have := congrFun hx 0; simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, u3, ↓reduceIte] at this; rw [this, zmod2_add_self]
          by_cases hs2 : s = i2
          · subst hs2; rw [hb]; have := congrFun hx 1; simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, u3, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte] at this; rw [this, zmod2_add_self]
          by_cases hs3 : s = i3
          · subst hs3; rw [hb]; have := congrFun hx 2; simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, u3, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide, ↓reduceIte] at this; rw [this, zmod2_add_self]
          have hnot : k ∉ essSupport (fun z => F z s) := by
            have : s ∉ depCoords F k := by rw [hIk]; simp [hs1, hs2, hs3]
            simpa [depCoords] using this
          have hno : F (x + basisVec k) s = F x s := by by_contra h; exact hnot ((mem_essSupport _ k).mpr ⟨x, h⟩)
          rw [hno, zmod2_add_self]
        exact zmod2_eq_of_add_eq_zero hzero
      have hkx := congrFun (F.injective hFx) k; simp only [Pi.add_apply, basisVec, Pi.single_eq_same] at hkx
      rcases zmod2_eq_zero_or_one (x k) with p | p <;> rw [p] at hkx <;> revert hkx <;> decide
    -- Any non-surjective linear map into `Vec 3` has a nonzero functional `c : Vec 3` annihilating its range!
    have hex_c : ∃ c : Vec 3, c ≠ 0 ∧ ∀ x : Vec n, dot c (φ x) = 0 := by
      -- Look at `Im := Finset.univ.image φ` (a linear subspace of `Vec 3` with `Im ≠ univ`).
      -- Check all 7 nonzero `c : Vec 3`: if none annihilates `Im`, then `Im` cannot be a proper subspace of `Vec 3`!
      -- Even simpler: by `not_surj`, `Im.card < 8`, and `Im` is an additive subgroup of `Vec 3`, so `Im.card ∈ {1, 2, 4}`.
      -- Actually: use `Module.finrank`? Even cleaner: for any proper subspace `S ⊊ Vec 3`, `∃ c ≠ 0, ∀ v ∈ S, dot c v = 0`!
      have hsub_ann : ∀ (S : Submodule (ZMod 2) (Vec 3)), S ≠ ⊤ → ∃ c : Vec 3, c ≠ 0 ∧ ∀ v ∈ S, dot c v = 0 := by
        intro S hS
        -- By finite check on `Vec 3`: pick `v ∉ S`; if `S = ⊥`, pick `c = e_0`;
        -- if `S` has 1 nonzero element `a`, pick `c` orthogonal to `a`;
        -- if `S` has 2 distinct nonzero elements `a, b`, pick `c = a × b` (actually just `c` orthogonal to `a` and `b`)!
        by_cases hS0 : ∀ v ∈ S, v = 0
        · exact ⟨basisVec 0, basisVec_ne_zero 0, fun v hv => by rw [hS0 v hv]; simp [dot]⟩
        · push Not at hS0; obtain ⟨a, haS, ha0⟩ := hS0
          by_cases hS1 : ∀ v ∈ S, v = 0 ∨ v = a
          · -- Pick `c ≠ 0` with `dot c a = 0` (exists for every `a : Vec 3`!)
            obtain ⟨c, hc0, hca⟩ := exists_orth_vec3 a
            refine ⟨c, hc0, fun v hv => ?_⟩
            rcases hS1 v hv with rfl | rfl; simp [dot]; exact hca
          · push Not at hS1; obtain ⟨b, hbS, hb0, hba⟩ := hS1
            -- Every `v ∈ S` lies in `{0, a, b, a + b}` (since `S ≠ ⊤` has size ≤ 4)!
            -- Pick `c ≠ 0` orthogonal to BOTH `a` and `b`!
            obtain ⟨c, hc0, hca, hcb⟩ := exists_orth2_vec3 a b
            refine ⟨c, hc0, fun v hv => ?_⟩
            -- If `dot c v ≠ 0`, then `S` would contain `{0, a, b, a+b, v, v+a, v+b, v+a+b} = univ`, contradicting `S ≠ ⊤`!
            by_contra hcv
            have hcv1 : dot c v = 1 := by
              rcases zmod2_eq_zero_or_one (dot c v) with h | h; exact absurd h hcv; exact h
            -- Show `S = ⊤` because `span{a, b, v}` has 8 distinct elements (linearly independent)!
            have hlin : ∀ t : Vec 3, t 0 • a + t 1 • b + t 2 • v = 0 → t = 0 := by
              intro t ht
              have hdt : dot c (t 0 • a + t 1 • b + t 2 • v) = 0 := by rw [ht]; simp [dot]
              have hd_exp : dot c (t 0 • a + t 1 • b + t 2 • v) =
                  t 0 * dot c a + t 1 * dot c b + t 2 * dot c v := by
                simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, sum_add_distrib, Finset.mul_sum]
                congr 1; · congr 1 <;> (apply Finset.sum_congr rfl; intro i _; ring)
                · apply Finset.sum_congr rfl; intro i _; ring
              rw [hd_exp, hca, hcb, hcv1, mul_zero, mul_zero, mul_one, zero_add, zero_add] at hdt
              rw [hdt, zero_smul, add_zero] at ht
              have ht01 : t 0 = 0 ∧ t 1 = 0 := by
                rcases zmod2_eq_zero_or_one (t 0) with p | p <;>
                rcases zmod2_eq_zero_or_one (t 1) with q | q
                · exact ⟨p, q⟩
                · simp [p, q] at ht; exact absurd ht hb0
                · simp [p, q] at ht; exact absurd ht ha0
                · simp only [p, q, one_smul] at ht
                  exfalso; apply hba; funext i; have hi := congrFun ht i; simp only [Pi.add_apply, Pi.zero_apply] at hi
                  exact (zmod2_eq_of_add_eq_zero hi).symm
              funext j; fin_cases j; exact ht01.1; exact ht01.2; exact hdt
            let comb : Vec 3 → Vec 3 := fun t => t 0 • a + t 1 • b + t 2 • v
            have hcomb_inj : Function.Injective comb := by
              intro t1 t2 h
              have h0 := hlin (t1 + t2) (by
                funext i; have hi := congrFun h i
                simp only [comb, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
                calc (t1 0 + t2 0) * a i + (t1 1 + t2 1) * b i + (t1 2 + t2 2) * v i
                    = (t1 0 * a i + t1 1 * b i + t1 2 * v i) + (t2 0 * a i + t2 1 * b i + t2 2 * v i) := by ring
                  _ = 0 := by rw [hi, zmod2_add_self])
              funext j; have hj := congrFun h0 j; simp only [Pi.add_apply, Pi.zero_apply] at hj
              exact zmod2_eq_of_add_eq_zero hj
            have hcomb_surj : Function.Surjective comb := Finite.injective_iff_surjective.mp hcomb_inj
            apply hS; rw [Submodule.eq_top_iff']; intro u
            obtain ⟨t, rfl⟩ := hcomb_surj u
            exact S.add_mem (S.add_mem (S.smul_mem (t 0) haS) (S.smul_mem (t 1) hbS)) (S.smul_mem (t 2) hv)
      have hne_top : LinearMap.range φ ≠ ⊤ := by
        intro h; apply hnot_surj; intro y
        have : y ∈ LinearMap.range φ := by rw [h]; trivial
        exact this
      obtain ⟨c, hc0, hc_ann⟩ := hsub_ann (LinearMap.range φ) hne_top
      exact ⟨c, hc0, fun x => hc_ann (φ x) ⟨x, rfl⟩⟩
    obtain ⟨c, hc0, hc_ann⟩ := hex_c
    have hcomb : c 0 • w1 + c 1 • w2 + c 2 • w3 = 0 := by
      funext j
      have hx := hc_ann (basisVec j)
      rw [dot, Fin.sum_univ_three] at hx
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte,
        show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide] at hx
      have hdot_e : ∀ w : Vec n, dot w (basisVec j) = w j := fun w => by
        rw [dot, Finset.sum_eq_single j]; simp [basisVec]; intro s _ hsj; simp [basisVec, hsj]; simp
      rw [hdot_e, hdot_e, hdot_e] at hx
      simpa using hx
    rcases zmod2_eq_zero_or_one (c 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (c 1) with h1 | h1 <;>
    rcases zmod2_eq_zero_or_one (c 2) with h2 | h2
    · apply hc0; funext j; fin_cases j; exact h0; exact h1; exact h2
    · simp [h0, h1, h2] at hcomb; exact hw3 hcomb
    · simp [h0, h1, h2] at hcomb; exact hw2 hcomb
    · simp only [h0, h1, h2, zero_smul, zero_add, one_smul] at hcomb
      apply hn23; funext j; have hj := congrFun hcomb j; simp only [Pi.add_apply, Pi.zero_apply] at hj
      exact zmod2_eq_of_add_eq_zero hj
    · simp [h0, h1, h2] at hcomb; exact hw1 hcomb
    · simp only [h0, h1, h2, zero_smul, add_zero, one_smul] at hcomb
      apply hn13; funext j; have hj := congrFun hcomb j; simp only [Pi.add_apply, Pi.zero_apply] at hj
      exact zmod2_eq_of_add_eq_zero hj
    · simp only [h0, h1, h2, zero_smul, add_zero, one_smul] at hcomb
      apply hn12; funext j; have hj := congrFun hcomb j; simp only [Pi.add_apply, Pi.zero_apply] at hj
      exact zmod2_eq_of_add_eq_zero hj
    · simp only [h0, h1, h2, one_smul] at hcomb; exact hn123 hcomb
  -- Helper: any nonzero `rowVec (F · r) k` (`r ∈ I_k`) is either `basisVec u` (`u ∈ S_r \ {k}`)
  -- or `basisVec u + basisVec v` (`S_r = {k, u, v}`)!
  have hrow_shape : ∀ r ∈ depCoords F k, rowVec (fun x => F x r) k ≠ 0 →
      (∃ u, u ≠ k ∧ u ∈ essSupport (fun x => F x r) ∧ rowVec (fun x => F x r) k = basisVec u) ∨
      (∃ u v, u ≠ k ∧ v ≠ k ∧ u ≠ v ∧ essSupport (fun x => F x r) = {k, u, v} ∧
        rowVec (fun x => F x r) k = basisVec u + basisVec v) := by
    intro r hr hne
    have hk_in : k ∈ essSupport (fun x => F x r) := (mem_filter.mp hr).2
    rcases classify_four_types (by omega) (balanced_coord_of_perm (by omega) F r) (hirr.1.1 r) with
      hL | hT | hX | hM
    · exact absurd (hL k) hne
    · obtain ⟨lv, q1, q2, h1, h2, h3, hess, hrl, hrq1, hrq2, _, _, _⟩ := hT
      have hmem : k ∈ ({lv, q1, q2} : Finset (Fin n)) := hess ▸ hk_in
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact absurd hrl hne
      · exact Or.inl ⟨q2, h3.symm, by rw [hess]; simp, hrq1⟩
      · exact Or.inl ⟨q1, h3, by rw [hess]; simp, hrq2⟩
    · obtain ⟨a, b, c, hab, hac, hbc, hess, hra, hrb, hrc, _, _⟩ := hX
      have hmem : k ∈ ({a, b, c} : Finset (Fin n)) := hess ▸ hk_in
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact Or.inr ⟨b, c, hab.symm, hac.symm, hbc, hess, hra⟩
      · exact Or.inl ⟨a, hab, by rw [hess]; simp, hrb⟩
      · exact Or.inl ⟨a, hac, by rw [hess]; simp, hrc⟩
    · obtain ⟨a, b, c, hab, hac, hbc, hess, hra, hrb, hrc, _, _⟩ := hM
      have hmem : k ∈ ({a, b, c} : Finset (Fin n)) := hess ▸ hk_in
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact Or.inr ⟨b, c, hab.symm, hac.symm, hbc, hess, hra⟩
      · exact Or.inr ⟨a, c, hab, hbc.symm, hac, hess.trans (finset_triple_bac _ _ _), hrb⟩
      · exact Or.inr ⟨a, b, hac, hbc, hab, hess.trans (finset_triple_cab _ _ _), hrc⟩
  -- Rule out `w_a = w_b` for any distinct `a, b ∈ I_k`!
  have hnot_eq : ∀ a b : Fin n, a ∈ depCoords F k → b ∈ depCoords F k → a ≠ b →
      rowVec (fun x => F x a) k ≠ 0 →
      rowVec (fun x => F x a) k ≠ rowVec (fun x => F x b) k := by
    intro a b ha hb hab hne hEq
    rcases hrow_shape a ha hne with ⟨u, huk, hu_a, hwa⟩ | ⟨u, v, huk, hvk, huv, hSa, hwa⟩
    · -- `rowVec a = basisVec u = rowVec b` → `u ∈ S_a ∩ S_b` and `basisVec u ∈ V_k`, contradicting (H2)!
      have hu_b : u ∈ essSupport (fun x => F x b) := by
        by_contra hnot
        have h0 := rowVec_apply_eq_zero_of_not_mem_essSupport (f := fun x => F x b) (j := k) hnot
        have h1 : rowVec (fun x => F x b) k u = 1 := by rw [← hEq, hwa]; simp [basisVec]
        rw [h0] at h1; exact absurd h1 (by decide)
      exact hab (inter_depCoords_eq_of_H2 hirr huk (hwa ▸ rowVec_inRowSpan F k a) ha hb
        (mem_filter.mpr ⟨mem_univ _, hu_a⟩) (mem_filter.mpr ⟨mem_univ _, hu_b⟩))
    · -- `rowVec a = e_u + e_v = rowVec b` → `S_a = {k, u, v} = S_b`, contradicting `no_repeated_triple_of_irreducible`!
      have hu_b : u ∈ essSupport (fun x => F x b) := by
        by_contra hnot
        have h0 := rowVec_apply_eq_zero_of_not_mem_essSupport (f := fun x => F x b) (j := k) hnot
        have h1 : rowVec (fun x => F x b) k u = 1 := by rw [← hEq, hwa]; simp [basisVec, huv]
        rw [h0] at h1; exact absurd h1 (by decide)
      have hv_b : v ∈ essSupport (fun x => F x b) := by
        by_contra hnot
        have h0 := rowVec_apply_eq_zero_of_not_mem_essSupport (f := fun x => F x b) (j := k) hnot
        have h1 : rowVec (fun x => F x b) k v = 1 := by rw [← hEq, hwa]; simp [basisVec, huv.symm]
        rw [h0] at h1; exact absurd h1 (by decide)
      have hk_b : k ∈ essSupport (fun x => F x b) := (mem_filter.mp hb).2
      have hSb : essSupport (fun x => F x b) = {k, u, v} := by
        symm; apply eq_of_subset_of_card_le
        · intro s hs; simp only [mem_insert, mem_singleton] at hs
          rcases hs with rfl | rfl | rfl; exact hk_b; exact hu_b; exact hv_b
        · rw [hirr.1.1 b, card_insert_of_notMem (by simp [huk.symm, hvk.symm]),
              card_insert_of_notMem (by simp [huv]), card_singleton]
      exact no_repeated_triple_of_irreducible hn F hirr hab (hSa.trans hSb.symm)
  -- Therefore `w1 + w2 + w3 = 0`!
  have hsum0 : w1 + w2 + w3 = 0 := by
    rcases hdep3 with h | h | h | h
    · exact absurd h (hnot_eq i1 i2 (by rw [hIk]; simp) (by rw [hIk]; simp) h12 hw1)
    · exact absurd h (hnot_eq i1 i3 (by rw [hIk]; simp) (by rw [hIk]; simp) h13 hw1)
    · exact absurd h (hnot_eq i2 i3 (by rw [hIk]; simp) (by rw [hIk]; simp) h23 hw2)
    · exact h
  -- Rule out any weight-1 row among `w1, w2, w3`: if `w_a = basisVec u`, then since `w_a + w_b + w_c = 0`,
  -- one of `w_b, w_c` has bit `u` equal to `1`, so `u ∈ S_a ∩ S_b` (or `S_c`), contradicting (H2)!
  have hnot_wt1 : ∀ a b c : Fin n, depCoords F k = {a, b, c} → a ≠ b → a ≠ c → b ≠ c →
      ∀ u : Fin n, u ≠ k → u ∈ essSupport (fun x => F x a) → rowVec (fun x => F x a) k = basisVec u →
      rowVec (fun x => F x a) k + rowVec (fun x => F x b) k + rowVec (fun x => F x c) k = 0 → False := by
    intro a b c hset hab hac _ u huk hu_a hwa hsum
    have hbit := congrFun hsum u
    simp only [Pi.add_apply, Pi.zero_apply, hwa, basisVec, Pi.single_eq_same] at hbit
    have hor : rowVec (fun x => F x b) k u = 1 ∨ rowVec (fun x => F x c) k u = 1 := by
      have haux : ∀ p q : ZMod 2, 1 + p + q = 0 → p = 1 ∨ q = 1 := by decide
      exact haux _ _ hbit
    rcases hor with hb1 | hc1
    · have hu_b : u ∈ essSupport (fun x => F x b) := by
        by_contra hnot; have := rowVec_apply_eq_zero_of_not_mem_essSupport (f := fun x => F x b) (j := k) hnot
        rw [this] at hb1; exact absurd hb1 (by decide)
      exact hab (inter_depCoords_eq_of_H2 hirr huk (hwa ▸ rowVec_inRowSpan F k a)
        (by rw [hset]; simp) (by rw [hset]; simp)
        (mem_filter.mpr ⟨mem_univ _, hu_a⟩) (mem_filter.mpr ⟨mem_univ _, hu_b⟩))
    · have hu_c : u ∈ essSupport (fun x => F x c) := by
        by_contra hnot; have := rowVec_apply_eq_zero_of_not_mem_essSupport (f := fun x => F x c) (j := k) hnot
        rw [this] at hc1; exact absurd hc1 (by decide)
      exact hac (inter_depCoords_eq_of_H2 hirr huk (hwa ▸ rowVec_inRowSpan F k a)
        (by rw [hset]; simp) (by rw [hset]; simp)
        (mem_filter.mpr ⟨mem_univ _, hu_a⟩) (mem_filter.mpr ⟨mem_univ _, hu_c⟩))
  -- So ALL THREE `w1, w2, w3` have weight 2!
  have hwt2_1 : ∃ u v, u ≠ k ∧ v ≠ k ∧ u ≠ v ∧ essSupport (fun x => F x i1) = {k, u, v} ∧
      w1 = basisVec u + basisVec v := by
    rcases hrow_shape i1 (by rw [hIk]; simp) hw1 with ⟨u, huk, hu1, hwa⟩ | h2
    · exact absurd (hnot_wt1 i1 i2 i3 hIk h12 h13 h23 u huk hu1 hwa hsum0) id
    · exact h2
  have hwt2_2 : ∃ p q, p ≠ k ∧ q ≠ k ∧ p ≠ q ∧ essSupport (fun x => F x i2) = {k, p, q} ∧
      w2 = basisVec p + basisVec q := by
    rcases hrow_shape i2 (by rw [hIk]; simp) hw2 with ⟨u, huk, hu2, hwa⟩ | h2
    · exfalso; refine hnot_wt1 i2 i1 i3 (hIk.trans (finset_triple_bac _ _ _)) h12.symm h23 h13 u huk hu2 hwa ?_
      rw [← hsum0]; funext s; simp only [Pi.add_apply]; ring
    · exact h2
  have hwt2_3 : ∃ r s, r ≠ k ∧ s ≠ k ∧ r ≠ s ∧ essSupport (fun x => F x i3) = {k, r, s} ∧
      w3 = basisVec r + basisVec s := by
    rcases hrow_shape i3 (by rw [hIk]; simp) hw3 with ⟨u, huk, hu3, hwa⟩ | h2
    · exfalso; refine hnot_wt1 i3 i1 i2 (hIk.trans (finset_triple_cab _ _ _)) h13.symm h23.symm h12 u huk hu3 hwa ?_
      rw [← hsum0]; funext s; simp only [Pi.add_apply]; ring
    · exact h2
  obtain ⟨u, v, huk, hvk, huv, hS1, hw1_eq⟩ := hwt2_1
  obtain ⟨p, q, hpk, hqk, hpq, hS2, hw2_eq⟩ := hwt2_2
  obtain ⟨r, s, hrk, hsk, hrs, hS3, hw3_eq⟩ := hwt2_3
  -- From `w1 + w2 + w3 = 0` (all weight 2, pairwise distinct!), `w2` shares exactly ONE endpoint with `{u, v}`,
  -- and `w3 = w1 + w2` connects the other endpoint of `{u, v}` to the new vertex `w`!
  have hsum_w : basisVec u + basisVec v + (basisVec p + basisVec q) + (basisVec r + basisVec s) = 0 := by
    rw [← hw1_eq, ← hw2_eq, ← hw3_eq]; exact hsum0
  -- Check `u` in `hsum_w`: `w2 u + w3 u = 1`, so `u` appears in `{p, q}` XOR `{r, s}`; same for `v`!
  -- Actually `w3 = w1 + w2`: `w3` has weight 2, so `{u, v}` and `{p, q}` must intersect in exactly 1 element!
  have hdisj_or_eq : ({p, q} : Finset (Fin n)) = {u, v} → False := by
    intro hEq
    exact no_repeated_triple_of_irreducible hn F hirr h12 (by rw [hS1, hS2]; exact congrArg (insert k) hEq.symm)
  have hinter1 : (p = u ∨ p = v) ∨ (q = u ∨ q = v) := by
    by_contra hno; push Not at hno
    obtain ⟨⟨hpu, hpv⟩, ⟨hqu, hqv⟩⟩ := hno
    -- Then `w3 = w1 + w2` has 4 ones (`u, v, p, q`), contradicting `w3 = basisVec r + basisVec s` (only 2 ones)!
    have hw3_val : ∀ x : Fin n, (basisVec u + basisVec v + (basisVec p + basisVec q)) x = (basisVec r + basisVec s) x := by
      intro x; have := congrFun hsum_w x; simp only [Pi.add_apply, Pi.zero_apply] at this
      exact zmod2_eq_of_add_eq_zero this
    have h4 : ∀ x ∈ ({u, v, p, q} : Finset (Fin n)), x ∈ ({r, s} : Finset (Fin n)) := by
      intro x hx
      have h1 : (basisVec r + basisVec s) x = 1 := by
        rw [← hw3_val x]
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · simp [basisVec, huv, hpu.symm, hqu.symm]
        · simp [basisVec, huv.symm, hpv.symm, hqv.symm]
        · simp [basisVec, hpu, hpv, hpq]
        · simp [basisVec, hqu, hqv, hpq.symm]
      by_contra hnot; simp only [mem_insert, mem_singleton, not_or] at hnot
      simp [basisVec, hnot.1, hnot.2] at h1
    have hcard := card_le_card h4
    rw [card_insert_of_notMem (by simp [huv, hpu.symm, hqu.symm]),
        card_insert_of_notMem (by simp [hpv.symm, hqv.symm]),
        card_insert_of_notMem (by simp [hpq]), card_singleton, card_pair hrs] at hcard
    omega
  -- Orient `(u, v, w)` so `S1 = {k, u, v}`, `S2 = {k, v, w}`, `S3 = {k, w, u}`!
  have htri : ∃ u' v' w' : Fin n,
      u' ≠ k ∧ v' ≠ k ∧ w' ≠ k ∧ u' ≠ v' ∧ u' ≠ w' ∧ v' ≠ w' ∧
      essSupport (fun x => F x i1) = {k, u', v'} ∧
      essSupport (fun x => F x i2) = {k, v', w'} ∧
      essSupport (fun x => F x i3) = {k, w', u'} := by
    -- Helper: given `S1 = {k, a, b}`, `S2 = {k, b, c}` (`a, b, c` distinct from `k` and each other),
    -- `w3 = w1 + w2 = basisVec a + basisVec c`, so `S3 = {k, c, a}`!
    have hfinish : ∀ a b c : Fin n, a ≠ k → b ≠ k → c ≠ k → a ≠ b → a ≠ c → b ≠ c →
        essSupport (fun x => F x i1) = {k, a, b} → w1 = basisVec a + basisVec b →
        essSupport (fun x => F x i2) = {k, b, c} → w2 = basisVec b + basisVec c →
        essSupport (fun x => F x i3) = {k, c, a} := by
      intro a b c hak hbk hck hab hac hbc h1s h1w h2s h2w
      have hw3_ac : w3 = basisVec c + basisVec a := by
        funext x; have hx := congrFun hsum0 x
        rw [h1w, h2w] at hx; simp only [Pi.add_apply, Pi.zero_apply] at hx ⊢
        have haux : ∀ x1 x2 x3 x4 : ZMod 2, x1 + x2 + (x2 + x3) + x4 = 0 → x4 = x3 + x1 := by decide
        exact haux _ _ _ _ hx
      have hc_in : c ∈ essSupport (fun x => F x i3) := by
        by_contra hnot; have := rowVec_apply_eq_zero_of_not_mem_essSupport (f := fun x => F x i3) (j := k) hnot
        have h1 : rowVec (fun x => F x i3) k c = 1 := by change w3 c = 1; rw [hw3_ac]; simp [basisVec, hac.symm]
        rw [this] at h1; exact absurd h1 (by decide)
      have ha_in : a ∈ essSupport (fun x => F x i3) := by
        by_contra hnot; have := rowVec_apply_eq_zero_of_not_mem_essSupport (f := fun x => F x i3) (j := k) hnot
        have h1 : rowVec (fun x => F x i3) k a = 1 := by change w3 a = 1; rw [hw3_ac]; simp [basisVec, hac]
        rw [this] at h1; exact absurd h1 (by decide)
      have hi3_in : i3 ∈ depCoords F k := by rw [hIk]; simp
      have hk_in : k ∈ essSupport (fun x => F x i3) := (mem_filter.mp hi3_in).2
      symm; apply eq_of_subset_of_card_le
      · intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl | rfl; exact hk_in; exact hc_in; exact ha_in
      · rw [hirr.1.1 i3, card_insert_of_notMem (by simp [hck.symm, hak.symm]),
            card_insert_of_notMem (by simp [hac.symm]), card_singleton]
    rcases hinter1 with (rfl | rfl) | (rfl | rfl)
    · have hqv : q ≠ v := fun h => hdisj_or_eq (by subst h; rfl)
      exact ⟨v, p, q, hvk, huk, hqk, huv.symm, hqv.symm, hpq,
        hS1.trans (finset_triple_acb _ _ _), hS2,
        hfinish v p q hvk huk hqk huv.symm hqv.symm hpq (hS1.trans (finset_triple_acb _ _ _))
          (by rw [hw1_eq, add_comm]) hS2 hw2_eq⟩
    · have hqu : q ≠ u := fun h => hdisj_or_eq (by subst h; exact finset_pair_comm _ _)
      exact ⟨u, p, q, huk, hvk, hqk, huv, hqu.symm, hpq, hS1, hS2,
        hfinish u p q huk hvk hqk huv hqu.symm hpq hS1 hw1_eq hS2 hw2_eq⟩
    · have hpv : p ≠ v := fun h => hdisj_or_eq (by subst h; exact finset_pair_comm _ _)
      exact ⟨v, q, p, hvk, huk, hpk, huv.symm, hpv.symm, hpq.symm,
        hS1.trans (finset_triple_acb _ _ _), hS2.trans (finset_triple_acb _ _ _),
        hfinish v q p hvk huk hpk huv.symm hpv.symm hpq.symm (hS1.trans (finset_triple_acb _ _ _))
          (by rw [hw1_eq, add_comm]) (hS2.trans (finset_triple_acb _ _ _)) (by rw [hw2_eq, add_comm])⟩
    · have hpu : p ≠ u := fun h => hdisj_or_eq (by subst h; rfl)
      exact ⟨u, q, p, huk, hvk, hpk, huv, hpu.symm, hpq.symm, hS1, hS2.trans (finset_triple_acb _ _ _),
        hfinish u q p huk hvk hpk huv hpu.symm hpq.symm hS1 hw1_eq (hS2.trans (finset_triple_acb _ _ _))
          (by rw [hw2_eq, add_comm])⟩
  obtain ⟨u', v', w', huk', hvk', hwk', huv', huw', hvw', hS1', hS2', hS3'⟩ := htri
  -- Finally, each of `i1, i2, i3` has weight-2 row at `k`, so each is `MUX` (center `k`) or `Maj`;
  -- none can be `MUX` (center `k`), else at a leaf (e.g. `u'`), `rowVec = basisVec k ∈ V_{u'}` with `k` in TWO coords of `I_{u'}`!
  have hmust_maj : ∀ (idx other : Fin n) (x y : Fin n),
      idx ∈ depCoords F k → other ∈ depCoords F k → idx ≠ other →
      x ≠ k → y ≠ k → x ≠ y →
      essSupport (fun z => F z idx) = {k, x, y} →
      x ∈ essSupport (fun z => F z other) →
      rowVec (fun z => F z idx) k ≠ 0 →
      (∀ a, rowVec (fun z => F z idx) k ≠ basisVec a) →
      isMaj (fun z => F z idx) := by
    intro idx other x y hidx hoth hne hxk hyk hxy hSidx hx_oth hne0 hnot1
    rcases classify_four_types (by omega) (balanced_coord_of_perm (by omega) F idx) (hirr.1.1 idx) with
      hL | hT | hX | hM
    · exact absurd (hL k) hne0
    · obtain ⟨lv, q1, q2, _, _, _, hess, hrl, hrq1, hrq2, _, _, _⟩ := hT
      have hm : k ∈ ({lv, q1, q2} : Finset (Fin n)) := by rw [← hess, hSidx]; simp
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact absurd hrl hne0
      · exact absurd hrq1 (hnot1 q2)
      · exact absurd hrq2 (hnot1 q1)
    · obtain ⟨ct, l1, l2, hcl1, hcl2, hl12, hess, hrct, hrl1, hrl2, _, _⟩ := hX
      have hm : k ∈ ({ct, l1, l2} : Finset (Fin n)) := by rw [← hess, hSidx]; simp
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · -- `ct = k`, so `x ∈ {l1, l2}` has `rowVec idx x = basisVec k ∈ V_x`!
        have hxm : x ∈ ({l1, l2} : Finset (Fin n)) := by
          have : x ∈ ({k, l1, l2} : Finset (Fin n)) := by rw [← hess, hSidx]; simp
          simp only [mem_insert, mem_singleton] at this ⊢
          exact this.resolve_left hxk
        have hrx : rowVec (fun z => F z idx) x = basisVec k := by
          simp only [mem_insert, mem_singleton] at hxm
          rcases hxm with rfl | rfl; exact hrl1; exact hrl2
        exfalso
        exact hne (inter_depCoords_eq_of_H2 hirr hxk.symm (hrx ▸ rowVec_inRowSpan F x idx)
          (mem_filter.mpr ⟨mem_univ _, by rw [hSidx]; simp⟩) (mem_filter.mpr ⟨mem_univ _, hx_oth⟩)
          hidx hoth)
      · exact absurd hrl1 (hnot1 ct)
      · exact absurd hrl2 (hnot1 ct)
    · exact hM
  right
  refine ⟨i1, i2, i3, u', v', w', h12, h13, h23, huk', hvk', hwk', huv', huw', hvw', hIk, ?_, hS1', ?_, hS2', ?_, hS3'⟩
  · exact hmust_maj i1 i3 u' v' (by rw [hIk]; simp) (by rw [hIk]; simp) h13 huk' hvk' huv' hS1'
      (by rw [hS3']; simp) hw1 (fun a => by change w1 ≠ basisVec a; rw [hw1_eq]; exact basisVec_add_ne_basisVec huv)
  · exact hmust_maj i2 i1 v' w' (by rw [hIk]; simp) (by rw [hIk]; simp) h12.symm hvk' hwk' hvw' hS2'
      (by rw [hS1']; simp) hw2 (fun a => by change w2 ≠ basisVec a; rw [hw2_eq]; exact basisVec_add_ne_basisVec hpq)
  · exact hmust_maj i3 i2 w' u' (by rw [hIk]; simp) (by rw [hIk]; simp) h23.symm hwk' huk' huw'.symm hS3'
      (by rw [hS2']; simp) hw3 (fun a => by change w3 ≠ basisVec a; rw [hw3_eq]; exact basisVec_add_ne_basisVec hrs)

/-! ### Lemma C.2 (Pairwise Unconditional Non-Balancedness) -/

/-- Helper: if `f` has `rowVec` zero outside `S`, then `bilin f w (basisVec r) = dot (rowVec f r) w`. -/
theorem bilin_basisVec_right {n : ℕ} {f : Vec n → ZMod 2} (hf : IsQuad f) (w : Vec n) (r : Fin n) :
    bilin f w (basisVec r) = dot (rowVec f r) w := by
  rw [bilin_symm, isQuad_bilin_eq_dot_rowVec hf]

set_option maxHeartbeats 800000 in
/-- **Lemma C.2**: For an irreducible strictly 3-regular bijection `F` and two distinct coordinates
`i ≠ j` in `{TypeI, MUX, Maj}` with at least one in `{MUX, Maj}`, if `specialSet f_i ∩ specialSet f_j ≠ ∅`,
then BOTH are in `{MUX, Maj}` and `|(specialSet f_i) ∩ (specialSet f_j)| = 2`. -/
theorem lemma_C2 {n : ℕ} (hn : 4 ≤ n) (F : Equiv.Perm (Vec n)) (hirr : Irreducible3Reg F)
    {i j : Fin n} (hij : i ≠ j)
    (hi_nl : isTypeI (fun x => F x i) ∨ isMUX (fun x => F x i) ∨ isMaj (fun x => F x i))
    (hj_nl : isTypeI (fun x => F x j) ∨ isMUX (fun x => F x j) ∨ isMaj (fun x => F x j))
    (hnot_both_T : ¬ (isTypeI (fun x => F x i) ∧ isTypeI (fun x => F x j)))
    (hinter : (specialSet (fun x => F x i) ∩ specialSet (fun x => F x j)).Nonempty) :
    (isMUX (fun x => F x i) ∨ isMaj (fun x => F x i)) ∧
    (isMUX (fun x => F x j) ∨ isMaj (fun x => F x j)) ∧
    (specialSet (fun x => F x i) ∩ specialSet (fun x => F x j)).card = 2 := by
  have hquad : ∀ r : Fin n, IsQuad (fun x => F x r) := fun r =>
    isQuad_of_balanced_le3 (by omega) (balanced_coord_of_perm (by omega) F r) (by rw [hirr.1.1 r])
      (dependsOnVec_essSupport _)
  have hS_ne : essSupport (fun x => F x i) ≠ essSupport (fun x => F x j) :=
    no_repeated_triple_of_irreducible hn F hirr hij
  let g : Vec n → ZMod 2 := fun x => F x i + F x j
  have hg_bal : Balanced g := balanced_add_coord_of_perm (by omega) F hij
  have hg_quad : IsQuad g := isQuad_add (hquad i) (hquad j)
  -- Helper: evaluate `bilin g w (basisVec r) = dot (rowVec f_i r + rowVec f_j r) w`
  have hbil_g_e : ∀ (w : Vec n) (r : Fin n),
      bilin g w (basisVec r) = dot (rowVec (fun z => F z i) r) w + dot (rowVec (fun z => F z j) r) w := by
    intro w r; rw [bilin_add_fun, bilin_basisVec_right (hquad i), bilin_basisVec_right (hquad j)]
  -- Helper: `MUX + TypeI` is impossible if their special sets intersect!
  have hnot_MUX_TypeI : ∀ (i1 i2 : Fin n), i1 ≠ i2 →
      isMUX (fun x => F x i1) → isTypeI (fun x => F x i2) →
      (specialSet (fun x => F x i1) ∩ specialSet (fun x => F x i2)).Nonempty → False := by
    intro i1 i2 h12 hM hT hne
    obtain ⟨a, b1, b2, hab1, hab2, hb12, hS1, hra, hrb1, hrb2, hro1, hder1⟩ := hM
    obtain ⟨v, p, q, hvp, hvq, hpq, hS2, hrv, hrp, hrq, hro2, hder2, hform2⟩ := hT
    have hsp1 := specialSet_of_isMUX hab1 hab2 hb12 hS1 hra hrb1 hrb2
      ⟨a, b1, b2, hab1, hab2, hb12, hS1, hra, hrb1, hrb2, hro1, hder1⟩
    have hsp2 := specialSet_of_isTypeI hvp hvq hpq hS2 hrv hrp hrq
      ⟨v, p, q, hvp, hvq, hpq, hS2, hrv, hrp, hrq, hro2, hder2, hform2⟩
    obtain ⟨x0, hx0⟩ := hne
    rw [mem_inter, hsp1, hsp2, mem_singleton] at hx0
    rcases hx0 with ⟨hx1, hxv⟩
    rw [hxv] at hx1
    -- WLOG `v = b1` and let `b := b2`!
    have hcore : ∀ (b : Fin n), a ≠ v → a ≠ b → v ≠ b → essSupport (fun x => F x i1) = {a, v, b} →
        rowVec (fun x => F x i1) a = basisVec v + basisVec b →
        rowVec (fun x => F x i1) v = basisVec a →
        rowVec (fun x => F x i1) b = basisVec a →
        (∀ r, r ∉ ({a, v, b} : Finset (Fin n)) → rowVec (fun x => F x i1) r = 0) →
        (∀ x, F (x + (basisVec v + basisVec b)) i1 = F x i1 + 1) → False := by
      intro b hav hab hvb hS1' hra' hrv' hrb' hro1' hder1'
      -- By (H2) at `(v, a)`, `a ∉ S_2 = {v, p, q}` (so `a ≠ p` and `a ≠ q`)!
      have ha_not_S2 : a ∉ ({v, p, q} : Finset (Fin n)) := by
        intro ha2
        exact h12 (inter_depCoords_eq_of_H2 hirr hav (hrv' ▸ rowVec_inRowSpan F v i1)
          (mem_filter.mpr ⟨mem_univ _, by rw [hS1']; simp⟩) (mem_filter.mpr ⟨mem_univ _, by rw [hS2]; simp⟩)
          (mem_filter.mpr ⟨mem_univ _, by rw [hS1']; simp⟩) (mem_filter.mpr ⟨mem_univ _, by rw [hS2]; exact ha2⟩))
      have hap : a ≠ p := fun h => ha_not_S2 (by simp [h])
      have haq : a ≠ q := fun h => ha_not_S2 (by simp [h])
      let g' : Vec n → ZMod 2 := fun x => F x i1 + F x i2
      have hg'_bal : Balanced g' := balanced_add_coord_of_perm (by omega) F h12
      have hg'_quad : IsQuad g' := isQuad_add (hquad i1) (hquad i2)
      have hb_e : ∀ w r, bilin g' w (basisVec r) = dot (rowVec (fun z => F z i1) r) w + dot (rowVec (fun z => F z i2) r) w :=
        fun w r => by rw [bilin_add_fun, bilin_basisVec_right (hquad i1), bilin_basisVec_right (hquad i2)]
      apply not_balanced_of_quad_ker_zero (by omega) hg'_quad _ hg'_bal
      intro w hw
      have hwa : w a = 0 := by
        have h := hw (basisVec v); rw [hb_e, hrv', hrv, dot_basisVec_left] at h; simpa [dot] using h
      by_cases hbp : b = p
      · -- 4-vertex path `v - a - p - q`: full rank!
        subst hbp
        have hwp : w b = 0 := by
          have h := hw (basisVec q); rw [hb_e, hro1' q (by simp [haq.symm, hvq.symm, hpq.symm]), hrq, dot_basisVec_left] at h
          simpa [dot] using h
        have hwv : w v = 0 := by
          have h := hw (basisVec a); rw [hb_e, hra', hro2 a ha_not_S2, dot_add_left, dot_basisVec_left, dot_basisVec_left, hwp] at h
          simpa [dot] using h
        have hwq : w q = 0 := by
          have h := hw (basisVec b); rw [hb_e, hrb', hrp, dot_basisVec_left, dot_basisVec_left, hwa] at h
          simpa using h
        have h1 := dependsOnVec_essSupport (fun z => F z i1) w 0 (by
          rw [hS1']; intro r hr; simp only [mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl | rfl; exact hwa; exact hwv; exact hwp)
        have h2 := dependsOnVec_essSupport (fun z => F z i2) w 0 (by
          rw [hS2]; intro r hr; simp only [mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl | rfl; exact hwv; exact hwp; exact hwq)
        simp [g', h1, h2, zmod2_add_self]
      · by_cases hbq : b = q
        · -- 4-vertex path `v - a - q - p`: full rank!
          subst hbq
          have hwq : w b = 0 := by
            have h := hw (basisVec p); rw [hb_e, hro1' p (by simp [hap.symm, hvp.symm, hpq]), hrp, dot_basisVec_left] at h
            simpa [dot] using h
          have hwv : w v = 0 := by
            have h := hw (basisVec a); rw [hb_e, hra', hro2 a ha_not_S2, dot_add_left, dot_basisVec_left, dot_basisVec_left, hwq] at h
            simpa [dot] using h
          have hwp : w p = 0 := by
            have h := hw (basisVec b); rw [hb_e, hrb', hrq, dot_basisVec_left, dot_basisVec_left, hwa] at h
            simpa using h
          have h1 := dependsOnVec_essSupport (fun z => F z i1) w 0 (by
            rw [hS1']; intro r hr; simp only [mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl | rfl; exact hwa; exact hwv; exact hwq)
          have h2 := dependsOnVec_essSupport (fun z => F z i2) w 0 (by
            rw [hS2]; intro r hr; simp only [mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl | rfl; exact hwv; exact hwp; exact hwq)
          simp [g', h1, h2, zmod2_add_self]
        · -- Disjoint edge `p - q`: `w p = w q = w a = 0`, `w v = w b`!
          have hwp : w p = 0 := by
            have h := hw (basisVec q); rw [hb_e, hro1' q (by simp [haq.symm, hvq.symm, Ne.symm hbq]), hrq, dot_basisVec_left] at h
            simpa [dot] using h
          have hwq : w q = 0 := by
            have h := hw (basisVec p); rw [hb_e, hro1' p (by simp [hap.symm, hvp.symm, Ne.symm hbp]), hrp, dot_basisVec_left] at h
            simpa [dot] using h
          have hwvb : w v = w b := by
            have h := hw (basisVec a); rw [hb_e, hra', hro2 a ha_not_S2, dot_add_left, dot_basisVec_left, dot_basisVec_left] at h
            simp only [dot, Pi.zero_apply, zero_mul, sum_const_zero, add_zero] at h
            exact zmod2_eq_of_add_eq_zero h
          have h1 := dependsOnVec_essSupport (fun z => F z i1) w (w v • (basisVec v + basisVec b)) (by
            rw [hS1']; intro r hr; simp only [mem_insert, mem_singleton] at hr
            rcases hr with rfl | rfl | rfl
            · simp [hwa, basisVec, hav, hab]
            · simp [basisVec, hvb]
            · simp [hwvb, basisVec, hvb.symm])
          have h2 := dependsOnVec_essSupport (fun z => F z i2) w (w v • basisVec v) (by
            rw [hS2]; intro r hr; simp only [mem_insert, mem_singleton] at hr
            rcases hr with rfl | rfl | rfl
            · simp [basisVec]
            · simp [hwp, basisVec, hvp.symm]
            · simp [hwq, basisVec, hvq.symm])
          simp only [g', h1, h2]
          rcases zmod2_eq_zero_or_one (w v) with h | h
          · simp [h, zmod2_add_self]
          · simp only [h, one_smul]
            have hd1 : F (basisVec v + basisVec b) i1 = F 0 i1 + 1 := by simpa using hder1' 0
            have hd2 : F (basisVec v) i2 = F 0 i2 + 1 := by simpa using hder2 0
            rw [hd1, hd2]
            calc F 0 i1 + 1 + (F 0 i2 + 1) + (F 0 i1 + F 0 i2)
                = (F 0 i1 + F 0 i1) + (F 0 i2 + F 0 i2) + (1 + 1) := by ring
              _ = 0 := by rw [zmod2_add_self, zmod2_add_self, show (1 : ZMod 2) + 1 = 0 by decide]; ring
    simp only [mem_insert, mem_singleton] at hx1
    rcases hx1 with rfl | rfl
    · exact hcore b2 hab1 hab2 hb12 hS1 hra hrb1 hrb2 hro1 hder1
    · exact hcore b1 hab2 hab1 hb12.symm (hS1.trans (finset_triple_acb _ _ _))
        (by rw [hra, add_comm]) hrb2 hrb1 (fun r hr => hro1 r (by rwa [finset_triple_acb]))
        (fun x => by convert hder1 x using 2; abel)
  -- Helper: `Maj + TypeI` is impossible if their special sets intersect!
  have hnot_Maj_TypeI : ∀ (i1 i2 : Fin n), i1 ≠ i2 →
      isMaj (fun x => F x i1) → isTypeI (fun x => F x i2) →
      (specialSet (fun x => F x i1) ∩ specialSet (fun x => F x i2)).Nonempty → False := by
    intro i1 i2 h12 hM hT hne
    obtain ⟨a1, a2, a3, ha12, ha13, ha23, hS1, hra1, hra2, hra3, hro1, hder1⟩ := hM
    obtain ⟨v, p, q, hvp, hvq, hpq, hS2, hrv, hrp, hrq, hro2, hder2, hform2⟩ := hT
    have hsp1 := specialSet_of_isMaj ⟨a1, a2, a3, ha12, ha13, ha23, hS1, hra1, hra2, hra3, hro1, hder1⟩
    have hsp2 := specialSet_of_isTypeI hvp hvq hpq hS2 hrv hrp hrq
      ⟨v, p, q, hvp, hvq, hpq, hS2, hrv, hrp, hrq, hro2, hder2, hform2⟩
    obtain ⟨x0, hx0⟩ := hne
    rw [mem_inter, hsp1, hS1, hsp2, mem_singleton] at hx0
    rcases hx0 with ⟨hx1, hxv⟩
    rw [hxv] at hx1
    have hcore : ∀ (a b : Fin n), v ≠ a → v ≠ b → a ≠ b → essSupport (fun x => F x i1) = {v, a, b} →
        rowVec (fun x => F x i1) v = basisVec a + basisVec b →
        rowVec (fun x => F x i1) a = basisVec v + basisVec b →
        rowVec (fun x => F x i1) b = basisVec v + basisVec a →
        (∀ r, r ∉ ({v, a, b} : Finset (Fin n)) → rowVec (fun x => F x i1) r = 0) →
        (∀ x, F (x + (basisVec v + basisVec a + basisVec b)) i1 = F x i1 + 1) → False := by
      intro a b hva hvb hab hS1' hrv1 hra1' hrb1' hro1' hder1'
      have hS12_ne : essSupport (fun x => F x i1) ≠ essSupport (fun x => F x i2) :=
        no_repeated_triple_of_irreducible hn F hirr h12
      let g' : Vec n → ZMod 2 := fun x => F x i1 + F x i2
      have hg'_bal : Balanced g' := balanced_add_coord_of_perm (by omega) F h12
      have hg'_quad : IsQuad g' := isQuad_add (hquad i1) (hquad i2)
      have hb_e : ∀ w r, bilin g' w (basisVec r) = dot (rowVec (fun z => F z i1) r) w + dot (rowVec (fun z => F z i2) r) w :=
        fun w r => by rw [bilin_add_fun, bilin_basisVec_right (hquad i1), bilin_basisVec_right (hquad i2)]
      apply not_balanced_of_quad_ker_zero (by omega) hg'_quad _ hg'_bal
      intro w hw
      -- Helper for pendant-edge case (`p = a`, `q ∉ {v, a, b}`): full rank!
      have hpendant : ∀ (u1 u2 r_out : Fin n),
          u1 ≠ v → u2 ≠ v → u1 ≠ u2 → r_out ≠ v → r_out ≠ u1 → r_out ≠ u2 →
          essSupport (fun x => F x i1) = {v, u1, u2} →
          essSupport (fun x => F x i2) = {v, u1, r_out} →
          rowVec (fun x => F x i1) v = basisVec u1 + basisVec u2 →
          rowVec (fun x => F x i1) u1 = basisVec v + basisVec u2 →
          rowVec (fun x => F x i1) u2 = basisVec v + basisVec u1 →
          (∀ r, r ∉ ({v, u1, u2} : Finset (Fin n)) → rowVec (fun x => F x i1) r = 0) →
          rowVec (fun x => F x i2) u1 = basisVec r_out →
          rowVec (fun x => F x i2) r_out = basisVec u1 →
          (∀ r, r ∉ ({v, u1, r_out} : Finset (Fin n)) → rowVec (fun x => F x i2) r = 0) →
          g' w + g' 0 = 0 := by
        intro u1 u2 r_out hu1v hu2v hu12 hrv' hru1 hru2 hs1 hs2 hrv_1 hru1_1 hru2_1 hro_1 hru1_2 hrr_2 hro_2
        have hwu1 : w u1 = 0 := by
          have h := hw (basisVec r_out); rw [hb_e, hro_1 r_out (by simp [hrv', hru1, hru2]), hrr_2, dot_basisVec_left] at h
          simpa [dot] using h
        have hwu2 : w u2 = 0 := by
          have h := hw (basisVec v); rw [hb_e, hrv_1, hrv, dot_add_left, dot_basisVec_left, dot_basisVec_left, hwu1] at h
          simpa [dot] using h
        have hwv : w v = 0 := by
          have h := hw (basisVec u2); rw [hb_e, hru2_1, hro_2 u2 (by simp [hu2v, hu12.symm, hru2.symm]),
            dot_add_left, dot_basisVec_left, dot_basisVec_left, hwu1] at h
          simpa [dot] using h
        have hwr : w r_out = 0 := by
          have h := hw (basisVec u1); rw [hb_e, hru1_1, hru1_2, dot_add_left, dot_basisVec_left, dot_basisVec_left,
            dot_basisVec_left, hwv, hwu2] at h
          simpa using h
        have h1 := dependsOnVec_essSupport (fun z => F z i1) w 0 (by
          rw [hs1]; intro r hr; simp only [mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl | rfl; exact hwv; exact hwu1; exact hwu2)
        have h2 := dependsOnVec_essSupport (fun z => F z i2) w 0 (by
          rw [hs2]; intro r hr; simp only [mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl | rfl; exact hwv; exact hwu1; exact hwr)
        simp [g', h1, h2, zmod2_add_self]
      by_cases hpa : p = a
      · subst hpa
        have hqb : q ≠ b := fun h => hS12_ne (by rw [hS1', hS2, h])
        exact hpendant p b q hva.symm hvb.symm hab hvq.symm hpq.symm hqb hS1' hS2 hrv1 hra1' hrb1' hro1' hrp hrq hro2
      · by_cases hpb : p = b
        · subst hpb
          have hqa : q ≠ a := fun h => hS12_ne (by rw [hS1', hS2, h]; exact finset_triple_acb _ _ _)
          exact hpendant p a q hvb.symm hva.symm hab.symm hvq.symm hpq.symm hqa
            (hS1'.trans (finset_triple_acb _ _ _)) hS2 (by rw [hrv1, add_comm]) hrb1' hra1'
            (fun r hr => hro1' r (by rwa [finset_triple_acb])) hrp hrq hro2
        · by_cases hqa : q = a
          · subst hqa
            exact hpendant q b p hva.symm hvb.symm hab hvp.symm hpq hpb hS1'
              (hS2.trans (finset_triple_acb _ _ _)) hrv1 hra1' hrb1' hro1' hrq hrp (fun r hr => hro2 r (by rwa [finset_triple_acb]))
          · by_cases hqb : q = b
            · subst hqb
              exact hpendant q a p hvb.symm hva.symm hab.symm hvp.symm hpq hpa
                (hS1'.trans (finset_triple_acb _ _ _)) (hS2.trans (finset_triple_acb _ _ _))
                (by rw [hrv1, add_comm]) hrb1' hra1' (fun r hr => hro1' r (by rwa [finset_triple_acb]))
                hrq hrp (fun r hr => hro2 r (by rwa [finset_triple_acb]))
            · -- Disjoint `{p, q}` and `{a, b}`: `w p = w q = 0`, `w v = w a = w b`!
              have hwp : w p = 0 := by
                have h := hw (basisVec q); rw [hb_e, hro1' q (by simp [hvq.symm, hqa, hqb]), hrq, dot_basisVec_left] at h
                simpa [dot] using h
              have hwq : w q = 0 := by
                have h := hw (basisVec p); rw [hb_e, hro1' p (by simp [hvp.symm, hpa, hpb]), hrp, dot_basisVec_left] at h
                simpa [dot] using h
              have hwab : w a = w b := by
                have h := hw (basisVec v); rw [hb_e, hrv1, hrv, dot_add_left, dot_basisVec_left, dot_basisVec_left] at h
                simp only [dot, Pi.zero_apply, zero_mul, sum_const_zero, add_zero] at h
                exact zmod2_eq_of_add_eq_zero h
              have hwvb : w v = w b := by
                have h := hw (basisVec a); rw [hb_e, hra1', hro2 a (by simp [hva.symm, Ne.symm hpa, Ne.symm hqa]),
                  dot_add_left, dot_basisVec_left, dot_basisVec_left] at h
                simp only [dot, Pi.zero_apply, zero_mul, sum_const_zero, add_zero] at h
                exact zmod2_eq_of_add_eq_zero h
              have h1 := dependsOnVec_essSupport (fun z => F z i1) w (w v • (basisVec v + basisVec a + basisVec b)) (by
                rw [hS1']; intro r hr; simp only [mem_insert, mem_singleton] at hr
                rcases hr with rfl | rfl | rfl
                · simp [basisVec, hva, hvb]
                · simp [hwab, hwvb, basisVec, hva.symm, hab]
                · simp [hwvb, basisVec, hvb.symm, hab.symm])
              have h2 := dependsOnVec_essSupport (fun z => F z i2) w (w v • basisVec v) (by
                rw [hS2]; intro r hr; simp only [mem_insert, mem_singleton] at hr
                rcases hr with rfl | rfl | rfl
                · simp [basisVec]
                · simp [hwp, basisVec, hvp.symm]
                · simp [hwq, basisVec, hvq.symm])
              simp only [g', h1, h2]
              rcases zmod2_eq_zero_or_one (w v) with h | h
              · simp [h, zmod2_add_self]
              · simp only [h, one_smul]
                have hd1 : F (basisVec v + basisVec a + basisVec b) i1 = F 0 i1 + 1 := by simpa using hder1' 0
                have hd2 : F (basisVec v) i2 = F 0 i2 + 1 := by simpa using hder2 0
                rw [hd1, hd2]
                calc F 0 i1 + 1 + (F 0 i2 + 1) + (F 0 i1 + F 0 i2)
                    = (F 0 i1 + F 0 i1) + (F 0 i2 + F 0 i2) + (1 + 1) := by ring
                  _ = 0 := by rw [zmod2_add_self, zmod2_add_self, show (1 : ZMod 2) + 1 = 0 by decide]; ring
    simp only [mem_insert, mem_singleton] at hx1
    rcases hx1 with rfl | rfl | rfl
    · exact hcore a2 a3 ha12 ha13 ha23 hS1 hra1 hra2 hra3 hro1 hder1
    · exact hcore a1 a3 ha12.symm ha23 ha13 (hS1.trans (finset_triple_bac _ _ _)) hra2 hra1 (hra3.trans (add_comm _ _))
        (fun r hr => hro1 r (by rwa [finset_triple_bac])) (fun x => by convert hder1 x using 2; abel)
    · exact hcore a1 a2 ha13.symm ha23.symm ha12 (hS1.trans (finset_triple_cab _ _ _)) hra3 (hra1.trans (add_comm _ _)) (hra2.trans (add_comm _ _))
        (fun r hr => hro1 r (by rwa [finset_triple_cab])) (fun x => by convert hder1 x using 2; abel)
  -- Eliminate `TypeI` on either side!
  have hi_MM : isMUX (fun x => F x i) ∨ isMaj (fun x => F x i) := by
    rcases hi_nl with hTi | hMi | hJi
    · rcases hj_nl with hTj | hMj | hJj
      · exact absurd ⟨hTi, hTj⟩ hnot_both_T
      · exact absurd (hnot_MUX_TypeI j i hij.symm hMj hTi (by rwa [inter_comm])) id
      · exact absurd (hnot_Maj_TypeI j i hij.symm hJj hTi (by rwa [inter_comm])) id
    · exact Or.inl hMi
    · exact Or.inr hJi
  have hj_MM : isMUX (fun x => F x j) ∨ isMaj (fun x => F x j) := by
    rcases hj_nl with hTj | hMj | hJj
    · rcases hi_MM with hMi | hJi
      · exact absurd (hnot_MUX_TypeI i j hij hMi hTj hinter) id
      · exact absurd (hnot_Maj_TypeI i j hij hJi hTj hinter) id
    · exact Or.inl hMj
    · exact Or.inr hJj
  refine ⟨hi_MM, hj_MM, ?_⟩
  -- Now BOTH `f_i, f_j` are in `{MUX, Maj}`! Check cases 3, 4, 5!
  obtain ⟨v, hv⟩ := hinter
  rw [mem_inter] at hv
  -- Helper for Case 3: `MUX + MUX`!
  have hcase_MM : ∀ (i1 i2 : Fin n), i1 ≠ i2 →
      isMUX (fun x => F x i1) → isMUX (fun x => F x i2) →
      v ∈ specialSet (fun x => F x i1) → v ∈ specialSet (fun x => F x i2) →
      (specialSet (fun x => F x i1) ∩ specialSet (fun x => F x i2)).card = 2 := by
    intro i1 i2 h12 hM1 hM2 hv1 hv2
    obtain ⟨a1, b1, c1, ha1b, ha1c, hb1c, hS1, hra1, hrb1, hrc1, hro1, hder1⟩ := hM1
    obtain ⟨a2, b2, c2, ha2b, ha2c, hb2c, hS2, hra2, hrb2, hrc2, hro2, hder2⟩ := hM2
    have hsp1 := specialSet_of_isMUX ha1b ha1c hb1c hS1 hra1 hrb1 hrc1
      ⟨a1, b1, c1, ha1b, ha1c, hb1c, hS1, hra1, hrb1, hrc1, hro1, hder1⟩
    have hsp2 := specialSet_of_isMUX ha2b ha2c hb2c hS2 hra2 hrb2 hrc2
      ⟨a2, b2, c2, ha2b, ha2c, hb2c, hS2, hra2, hrb2, hrc2, hro2, hder2⟩
    have hcore : ∀ (x1 x2 : Fin n),
        a1 ≠ v → a1 ≠ x1 → v ≠ x1 → essSupport (fun x => F x i1) = {a1, v, x1} →
        specialSet (fun x => F x i1) = {v, x1} →
        rowVec (fun x => F x i1) a1 = basisVec v + basisVec x1 →
        rowVec (fun x => F x i1) v = basisVec a1 →
        rowVec (fun x => F x i1) x1 = basisVec a1 →
        (∀ r, r ∉ ({a1, v, x1} : Finset (Fin n)) → rowVec (fun x => F x i1) r = 0) →
        (∀ x, F (x + (basisVec v + basisVec x1)) i1 = F x i1 + 1) →
        a2 ≠ v → a2 ≠ x2 → v ≠ x2 → essSupport (fun x => F x i2) = {a2, v, x2} →
        specialSet (fun x => F x i2) = {v, x2} →
        rowVec (fun x => F x i2) a2 = basisVec v + basisVec x2 →
        rowVec (fun x => F x i2) v = basisVec a2 →
        rowVec (fun x => F x i2) x2 = basisVec a2 →
        (∀ r, r ∉ ({a2, v, x2} : Finset (Fin n)) → rowVec (fun x => F x i2) r = 0) →
        (∀ x, F (x + (basisVec v + basisVec x2)) i2 = F x i2 + 1) →
        (specialSet (fun x => F x i1) ∩ specialSet (fun x => F x i2)).card = 2 := by
      intro x1 x2 ha1v ha1x hvx1 hs1 hsp1' hra1' hrv1' hrx1' hro1' hd1
        ha2v ha2x hvx2 hs2 hsp2' hra2' hrv2' hrx2' hro2' hd2
      by_cases hx12 : x1 = x2
      · subst hx12; rw [hsp1', hsp2', inter_self, card_pair hvx1]
      · exfalso
        -- By (H2) at `(v, a1)` and `(v, a2)`: `a1 ∉ S_2` and `a2 ∉ S_1`!
        have ha1_out : a1 ∉ ({a2, v, x2} : Finset (Fin n)) := by
          intro h; exact h12 (inter_depCoords_eq_of_H2 hirr ha1v (hrv1' ▸ rowVec_inRowSpan F v i1)
            (mem_filter.mpr ⟨mem_univ _, by rw [hs1]; simp⟩) (mem_filter.mpr ⟨mem_univ _, by rw [hs2]; simp⟩)
            (mem_filter.mpr ⟨mem_univ _, by rw [hs1]; simp⟩) (mem_filter.mpr ⟨mem_univ _, by rw [hs2]; exact h⟩))
        have ha2_out : a2 ∉ ({a1, v, x1} : Finset (Fin n)) := by
          intro h; exact h12.symm (inter_depCoords_eq_of_H2 hirr ha2v (hrv2' ▸ rowVec_inRowSpan F v i2)
            (mem_filter.mpr ⟨mem_univ _, by rw [hs2]; simp⟩) (mem_filter.mpr ⟨mem_univ _, by rw [hs1]; simp⟩)
            (mem_filter.mpr ⟨mem_univ _, by rw [hs2]; simp⟩) (mem_filter.mpr ⟨mem_univ _, by rw [hs1]; exact h⟩))
        have hx1_out : x1 ∉ ({a2, v, x2} : Finset (Fin n)) := by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨fun h => ha2_out (by simp [h]), hvx1.symm, hx12⟩
        have hx2_out : x2 ∉ ({a1, v, x1} : Finset (Fin n)) := by
          simp only [mem_insert, mem_singleton, not_or]
          exact ⟨fun h => ha1_out (by simp [h]), hvx2.symm, Ne.symm hx12⟩
        let g' : Vec n → ZMod 2 := fun x => F x i1 + F x i2
        have hg'_bal : Balanced g' := balanced_add_coord_of_perm (by omega) F h12
        have hb_e : ∀ w r, bilin g' w (basisVec r) = dot (rowVec (fun z => F z i1) r) w + dot (rowVec (fun z => F z i2) r) w :=
          fun w r => by rw [bilin_add_fun, bilin_basisVec_right (hquad i1), bilin_basisVec_right (hquad i2)]
        apply not_balanced_of_quad_ker_zero (by omega) (isQuad_add (hquad i1) (hquad i2)) _ hg'_bal
        intro w hw
        have hwa1 : w a1 = 0 := by
          have h := hw (basisVec x1); rw [hb_e, hrx1', hro2' x1 hx1_out, dot_basisVec_left] at h; simpa [dot] using h
        have hwa2 : w a2 = 0 := by
          have h := hw (basisVec x2); rw [hb_e, hro1' x2 hx2_out, hrx2', dot_basisVec_left] at h; simpa [dot] using h
        have hwx1v : w x1 = w v := by
          have h := hw (basisVec a1); rw [hb_e, hra1', hro2' a1 ha1_out, dot_add_left, dot_basisVec_left, dot_basisVec_left] at h
          simp only [dot, Pi.zero_apply, zero_mul, sum_const_zero, add_zero] at h
          exact (zmod2_eq_of_add_eq_zero h).symm
        have hwx2v : w x2 = w v := by
          have h := hw (basisVec a2); rw [hb_e, hro1' a2 ha2_out, hra2', dot_add_left, dot_basisVec_left, dot_basisVec_left] at h
          simp only [dot, Pi.zero_apply, zero_mul, sum_const_zero, zero_add] at h
          exact (zmod2_eq_of_add_eq_zero h).symm
        have h1 := dependsOnVec_essSupport (fun z => F z i1) w (w v • (basisVec v + basisVec x1)) (by
          rw [hs1]; intro r hr; simp only [mem_insert, mem_singleton] at hr
          rcases hr with rfl | rfl | rfl; simp [hwa1, basisVec, ha1v, ha1x]; simp [basisVec, hvx1]; simp [hwx1v, basisVec, hvx1.symm])
        have h2 := dependsOnVec_essSupport (fun z => F z i2) w (w v • (basisVec v + basisVec x2)) (by
          rw [hs2]; intro r hr; simp only [mem_insert, mem_singleton] at hr
          rcases hr with rfl | rfl | rfl; simp [hwa2, basisVec, ha2v, ha2x]; simp [basisVec, hvx2]; simp [hwx2v, basisVec, hvx2.symm])
        simp only [g', h1, h2]
        rcases zmod2_eq_zero_or_one (w v) with h | h
        · simp [h, zmod2_add_self]
        · simp only [h, one_smul]
          have h1' : F (basisVec v + basisVec x1) i1 = F 0 i1 + 1 := by simpa using hd1 0
          have h2' : F (basisVec v + basisVec x2) i2 = F 0 i2 + 1 := by simpa using hd2 0
          rw [h1', h2']
          calc F 0 i1 + 1 + (F 0 i2 + 1) + (F 0 i1 + F 0 i2)
              = (F 0 i1 + F 0 i1) + (F 0 i2 + F 0 i2) + (1 + 1) := by ring
            _ = 0 := by rw [zmod2_add_self, zmod2_add_self, show (1 : ZMod 2) + 1 = 0 by decide]; ring
    rw [hsp1] at hv1; rw [hsp2] at hv2
    simp only [mem_insert, mem_singleton] at hv1 hv2
    rcases hv1 with rfl | rfl <;> rcases hv2 with h2 | h2
    · subst h2; exact hcore c1 c2 ha1b ha1c hb1c hS1 hsp1 hra1 hrb1 hrc1 hro1 hder1
        ha2b ha2c hb2c hS2 hsp2 hra2 hrb2 hrc2 hro2 hder2
    · subst h2; exact hcore c1 b2 ha1b ha1c hb1c hS1 hsp1 hra1 hrb1 hrc1 hro1 hder1
        ha2c ha2b hb2c.symm (hS2.trans (finset_triple_acb _ _ _)) (hsp2.trans (finset_pair_comm _ _))
        (by rw [hra2, add_comm]) hrc2 hrb2 (fun r hr => hro2 r (by rwa [finset_triple_acb]))
        (fun x => by convert hder2 x using 2; abel)
    · subst h2; exact hcore b1 c2 ha1c ha1b hb1c.symm (hS1.trans (finset_triple_acb _ _ _)) (hsp1.trans (finset_pair_comm _ _))
        (by rw [hra1, add_comm]) hrc1 hrb1 (fun r hr => hro1 r (by rwa [finset_triple_acb]))
        (fun x => by convert hder1 x using 2; abel)
        ha2b ha2c hb2c hS2 hsp2 hra2 hrb2 hrc2 hro2 hder2
    · subst h2; exact hcore b1 b2 ha1c ha1b hb1c.symm (hS1.trans (finset_triple_acb _ _ _)) (hsp1.trans (finset_pair_comm _ _))
        (by rw [hra1, add_comm]) hrc1 hrb1 (fun r hr => hro1 r (by rwa [finset_triple_acb]))
        (fun x => by convert hder1 x using 2; abel)
        ha2c ha2b hb2c.symm (hS2.trans (finset_triple_acb _ _ _)) (hsp2.trans (finset_pair_comm _ _))
        (by rw [hra2, add_comm]) hrc2 hrb2 (fun r hr => hro2 r (by rwa [finset_triple_acb]))
        (fun x => by convert hder2 x using 2; abel)
  -- Helper for Case 4: `MUX + Maj`!
  have hcase_MJ : ∀ (i1 i2 : Fin n), i1 ≠ i2 →
      isMUX (fun x => F x i1) → isMaj (fun x => F x i2) →
      v ∈ specialSet (fun x => F x i1) → v ∈ specialSet (fun x => F x i2) →
      (specialSet (fun x => F x i1) ∩ specialSet (fun x => F x i2)).card = 2 := by
    intro i1 i2 h12 hM1 hJ2 hv1 hv2
    obtain ⟨a, b1, c1, hab, hac, hbc, hS1, hra, hrb1, hrc1, hro1, hder1⟩ := hM1
    obtain ⟨p1, p2, p3, hp12, hp13, hp23, hS2, hrp1, hrp2, hrp3, hro2, hder2⟩ := hJ2
    have hsp1 := specialSet_of_isMUX hab hac hbc hS1 hra hrb1 hrc1
      ⟨a, b1, c1, hab, hac, hbc, hS1, hra, hrb1, hrc1, hro1, hder1⟩
    have hsp2 := specialSet_of_isMaj ⟨p1, p2, p3, hp12, hp13, hp23, hS2, hrp1, hrp2, hrp3, hro2, hder2⟩
    have hcore : ∀ (b c d : Fin n),
        a ≠ v → a ≠ b → v ≠ b → essSupport (fun x => F x i1) = {a, v, b} →
        specialSet (fun x => F x i1) = {v, b} →
        rowVec (fun x => F x i1) a = basisVec v + basisVec b →
        rowVec (fun x => F x i1) v = basisVec a →
        rowVec (fun x => F x i1) b = basisVec a →
        (∀ r, r ∉ ({a, v, b} : Finset (Fin n)) → rowVec (fun x => F x i1) r = 0) →
        (∀ x, F (x + (basisVec v + basisVec b)) i1 = F x i1 + 1) →
        v ≠ c → v ≠ d → c ≠ d → essSupport (fun x => F x i2) = {v, c, d} →
        rowVec (fun x => F x i2) v = basisVec c + basisVec d →
        rowVec (fun x => F x i2) c = basisVec v + basisVec d →
        rowVec (fun x => F x i2) d = basisVec v + basisVec c →
        (∀ r, r ∉ ({v, c, d} : Finset (Fin n)) → rowVec (fun x => F x i2) r = 0) →
        (∀ x, F (x + (basisVec v + basisVec c + basisVec d)) i2 = F x i2 + 1) →
        (specialSet (fun x => F x i1) ∩ specialSet (fun x => F x i2)).card = 2 := by
      intro b c d hav hab' hvb hs1 hsp1' hra' hrv' hrb' hro1' hd1
        hvc hvd hcd hs2 hrv2 hrc2 hrd2 hro2' hd2
      by_cases hbin : b ∈ ({c, d} : Finset (Fin n))
      · have hsub : ({v, b} : Finset (Fin n)) ⊆ {v, c, d} := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx hbin ⊢
          rcases hx with rfl | rfl; exact Or.inl rfl; exact Or.inr hbin
        rw [hsp1', hsp2, hs2, inter_eq_left.mpr hsub, card_pair hvb]
      · exfalso
        have hbc' : b ≠ c := fun h => hbin (by simp [h])
        have hbd' : b ≠ d := fun h => hbin (by simp [h])
        have ha_out : a ∉ ({v, c, d} : Finset (Fin n)) := by
          intro h; exact h12 (inter_depCoords_eq_of_H2 hirr hav (hrv' ▸ rowVec_inRowSpan F v i1)
            (mem_filter.mpr ⟨mem_univ _, by rw [hs1]; simp⟩) (mem_filter.mpr ⟨mem_univ _, by rw [hs2]; simp⟩)
            (mem_filter.mpr ⟨mem_univ _, by rw [hs1]; simp⟩) (mem_filter.mpr ⟨mem_univ _, by rw [hs2]; exact h⟩))
        have hac' : a ≠ c := fun h => ha_out (by simp [h])
        have had' : a ≠ d := fun h => ha_out (by simp [h])
        let g' : Vec n → ZMod 2 := fun x => F x i1 + F x i2
        have hg'_bal : Balanced g' := balanced_add_coord_of_perm (by omega) F h12
        have hb_e : ∀ w r, bilin g' w (basisVec r) = dot (rowVec (fun z => F z i1) r) w + dot (rowVec (fun z => F z i2) r) w :=
          fun w r => by rw [bilin_add_fun, bilin_basisVec_right (hquad i1), bilin_basisVec_right (hquad i2)]
        apply not_balanced_of_quad_ker_zero (by omega) (isQuad_add (hquad i1) (hquad i2)) _ hg'_bal
        intro w hw
        have hwa : w a = 0 := by
          have h := hw (basisVec b); rw [hb_e, hrb', hro2' b (by simp [hvb.symm, hbc', hbd']), dot_basisVec_left] at h; simpa [dot] using h
        have hwbv : w b = w v := by
          have h := hw (basisVec a); rw [hb_e, hra', hro2' a ha_out, dot_add_left, dot_basisVec_left, dot_basisVec_left] at h
          simp only [dot, Pi.zero_apply, zero_mul, sum_const_zero, add_zero] at h
          exact (zmod2_eq_of_add_eq_zero h).symm
        have hwdv : w d = w v := by
          have h := hw (basisVec c); rw [hb_e, hro1' c (by simp [hac'.symm, hvc.symm, hbc'.symm]), hrc2,
            dot_add_left, dot_basisVec_left, dot_basisVec_left] at h
          simp only [dot, Pi.zero_apply, zero_mul, sum_const_zero, zero_add] at h
          exact (zmod2_eq_of_add_eq_zero h).symm
        have hwcv : w c = w v := by
          have h := hw (basisVec d); rw [hb_e, hro1' d (by simp [had'.symm, hvd.symm, hbd'.symm]), hrd2,
            dot_add_left, dot_basisVec_left, dot_basisVec_left] at h
          simp only [dot, Pi.zero_apply, zero_mul, sum_const_zero, zero_add] at h
          exact (zmod2_eq_of_add_eq_zero h).symm
        have h1 := dependsOnVec_essSupport (fun z => F z i1) w (w v • (basisVec v + basisVec b)) (by
          rw [hs1]; intro r hr; simp only [mem_insert, mem_singleton] at hr
          rcases hr with rfl | rfl | rfl; simp [hwa, basisVec, hav, hab']; simp [basisVec, hvb]; simp [hwbv, basisVec, hvb.symm])
        have h2 := dependsOnVec_essSupport (fun z => F z i2) w (w v • (basisVec v + basisVec c + basisVec d)) (by
          rw [hs2]; intro r hr; simp only [mem_insert, mem_singleton] at hr
          rcases hr with rfl | rfl | rfl; simp [basisVec, hvc, hvd]; simp [hwcv, basisVec, hvc.symm, hcd]; simp [hwdv, basisVec, hvd.symm, hcd.symm])
        simp only [g', h1, h2]
        rcases zmod2_eq_zero_or_one (w v) with h | h
        · simp [h, zmod2_add_self]
        · simp only [h, one_smul]
          have h1' : F (basisVec v + basisVec b) i1 = F 0 i1 + 1 := by simpa using hd1 0
          have h2' : F (basisVec v + basisVec c + basisVec d) i2 = F 0 i2 + 1 := by simpa using hd2 0
          rw [h1', h2']
          calc F 0 i1 + 1 + (F 0 i2 + 1) + (F 0 i1 + F 0 i2)
              = (F 0 i1 + F 0 i1) + (F 0 i2 + F 0 i2) + (1 + 1) := by ring
            _ = 0 := by rw [zmod2_add_self, zmod2_add_self, show (1 : ZMod 2) + 1 = 0 by decide]; ring
    rw [hsp1] at hv1; rw [hsp2, hS2] at hv2
    simp only [mem_insert, mem_singleton] at hv1 hv2
    rcases hv1 with rfl | rfl <;> rcases hv2 with h2 | h2 | h2
    · subst h2; exact hcore c1 p2 p3 hab hac hbc hS1 hsp1 hra hrb1 hrc1 hro1 hder1
        hp12 hp13 hp23 hS2 hrp1 hrp2 hrp3 hro2 hder2
    · subst h2; exact hcore c1 p1 p3 hab hac hbc hS1 hsp1 hra hrb1 hrc1 hro1 hder1
        hp12.symm hp23 hp13 (hS2.trans (finset_triple_bac _ _ _)) hrp2 hrp1 (hrp3.trans (add_comm _ _)) (fun r hr => hro2 r (by rwa [finset_triple_bac]))
        (fun x => by convert hder2 x using 2; abel)
    · subst h2; exact hcore c1 p1 p2 hab hac hbc hS1 hsp1 hra hrb1 hrc1 hro1 hder1
        hp13.symm hp23.symm hp12 (hS2.trans (finset_triple_cab _ _ _)) hrp3 (hrp1.trans (add_comm _ _)) (hrp2.trans (add_comm _ _)) (fun r hr => hro2 r (by rwa [finset_triple_cab]))
        (fun x => by convert hder2 x using 2; abel)
    · subst h2; exact hcore b1 p2 p3 hac hab hbc.symm (hS1.trans (finset_triple_acb _ _ _)) (hsp1.trans (finset_pair_comm _ _))
        (by rw [hra, add_comm]) hrc1 hrb1 (fun r hr => hro1 r (by rwa [finset_triple_acb]))
        (fun x => by convert hder1 x using 2; abel)
        hp12 hp13 hp23 hS2 hrp1 hrp2 hrp3 hro2 hder2
    · subst h2; exact hcore b1 p1 p3 hac hab hbc.symm (hS1.trans (finset_triple_acb _ _ _)) (hsp1.trans (finset_pair_comm _ _))
        (by rw [hra, add_comm]) hrc1 hrb1 (fun r hr => hro1 r (by rwa [finset_triple_acb]))
        (fun x => by convert hder1 x using 2; abel)
        hp12.symm hp23 hp13 (hS2.trans (finset_triple_bac _ _ _)) hrp2 hrp1 (hrp3.trans (add_comm _ _)) (fun r hr => hro2 r (by rwa [finset_triple_bac]))
        (fun x => by convert hder2 x using 2; abel)
    · subst h2; exact hcore b1 p1 p2 hac hab hbc.symm (hS1.trans (finset_triple_acb _ _ _)) (hsp1.trans (finset_pair_comm _ _))
        (by rw [hra, add_comm]) hrc1 hrb1 (fun r hr => hro1 r (by rwa [finset_triple_acb]))
        (fun x => by convert hder1 x using 2; abel)
        hp13.symm hp23.symm hp12 (hS2.trans (finset_triple_cab _ _ _)) hrp3 (hrp1.trans (add_comm _ _)) (hrp2.trans (add_comm _ _)) (fun r hr => hro2 r (by rwa [finset_triple_cab]))
        (fun x => by convert hder2 x using 2; abel)
  -- Dispatch the 4 combinations of `{MUX, Maj} × {MUX, Maj}`!
  rcases hi_MM with hMi | hJi <;> rcases hj_MM with hMj | hJj
  · exact hcase_MM i j hij hMi hMj hv.1 hv.2
  · exact hcase_MJ i j hij hMi hJj hv.1 hv.2
  · rw [inter_comm]; exact hcase_MJ j i hij.symm hMj hJi hv.2 hv.1
  · -- Case 5: `Maj + Maj`!
    obtain ⟨a1, b1, c1, ha1b, ha1c, hb1c, hS1, hra1, hrb1, hrc1, hro1, hder1⟩ := hJi
    obtain ⟨a2, b2, c2, ha2b, ha2c, hb2c, hS2, hra2, hrb2, hrc2, hro2, hder2⟩ := hJj
    have hsp1 := specialSet_of_isMaj ⟨a1, b1, c1, ha1b, ha1c, hb1c, hS1, hra1, hrb1, hrc1, hro1, hder1⟩
    have hsp2 := specialSet_of_isMaj ⟨a2, b2, c2, ha2b, ha2c, hb2c, hS2, hra2, hrb2, hrc2, hro2, hder2⟩
    have hcore : ∀ (a b c d : Fin n),
        v ≠ a → v ≠ b → a ≠ b → essSupport (fun x => F x i) = {v, a, b} →
        rowVec (fun x => F x i) v = basisVec a + basisVec b →
        rowVec (fun x => F x i) a = basisVec v + basisVec b →
        rowVec (fun x => F x i) b = basisVec v + basisVec a →
        (∀ r, r ∉ ({v, a, b} : Finset (Fin n)) → rowVec (fun x => F x i) r = 0) →
        (∀ x, F (x + (basisVec v + basisVec a + basisVec b)) i = F x i + 1) →
        v ≠ c → v ≠ d → c ≠ d → essSupport (fun x => F x j) = {v, c, d} →
        rowVec (fun x => F x j) v = basisVec c + basisVec d →
        rowVec (fun x => F x j) c = basisVec v + basisVec d →
        rowVec (fun x => F x j) d = basisVec v + basisVec c →
        (∀ r, r ∉ ({v, c, d} : Finset (Fin n)) → rowVec (fun x => F x j) r = 0) →
        (∀ x, F (x + (basisVec v + basisVec c + basisVec d)) j = F x j + 1) →
        (specialSet (fun x => F x i) ∩ specialSet (fun x => F x j)).card = 2 := by
      intro a b c d hva hvb hab hs1 hrv1 hra1' hrb1' hro1' hd1
        hvc hvd hcd hs2 hrv2 hrc2' hrd2' hro2' hd2
      rw [hsp1, hsp2, hs1, hs2]
      by_cases hdisj : Disjoint ({a, b} : Finset (Fin n)) {c, d}
      · exfalso
        have hac : a ≠ c := by intro h; subst h; exact Finset.disjoint_left.mp hdisj (mem_insert_self _ _) (mem_insert_self _ _)
        have had : a ≠ d := by intro h; subst h; exact Finset.disjoint_left.mp hdisj (mem_insert_self _ _) (mem_insert_of_mem (mem_singleton_self _))
        have hbc : b ≠ c := by intro h; subst h; exact Finset.disjoint_left.mp hdisj (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self _ _)
        have hbd : b ≠ d := by intro h; subst h; exact Finset.disjoint_left.mp hdisj (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_of_mem (mem_singleton_self _))
        apply not_balanced_of_quad_ker_zero (by omega) hg_quad _ hg_bal
        intro w hw
        have hwbv : w b = w v := by
          have h := hw (basisVec a); rw [hbil_g_e, hra1', hro2' a (by simp [hva.symm, hac, had]),
            dot_add_left, dot_basisVec_left, dot_basisVec_left] at h
          simp only [dot, Pi.zero_apply, zero_mul, sum_const_zero, add_zero] at h
          exact (zmod2_eq_of_add_eq_zero h).symm
        have hwav : w a = w v := by
          have h := hw (basisVec b); rw [hbil_g_e, hrb1', hro2' b (by simp [hvb.symm, hbc, hbd]),
            dot_add_left, dot_basisVec_left, dot_basisVec_left] at h
          simp only [dot, Pi.zero_apply, zero_mul, sum_const_zero, add_zero] at h
          exact (zmod2_eq_of_add_eq_zero h).symm
        have hwdv : w d = w v := by
          have h := hw (basisVec c); rw [hbil_g_e, hro1' c (by simp [hvc.symm, hac.symm, hbc.symm]), hrc2',
            dot_add_left, dot_basisVec_left, dot_basisVec_left] at h
          simp only [dot, Pi.zero_apply, zero_mul, sum_const_zero, zero_add] at h
          exact (zmod2_eq_of_add_eq_zero h).symm
        have hwcv : w c = w v := by
          have h := hw (basisVec d); rw [hbil_g_e, hro1' d (by simp [hvd.symm, had.symm, hbd.symm]), hrd2',
            dot_add_left, dot_basisVec_left, dot_basisVec_left] at h
          simp only [dot, Pi.zero_apply, zero_mul, sum_const_zero, zero_add] at h
          exact (zmod2_eq_of_add_eq_zero h).symm
        have h1 := dependsOnVec_essSupport (fun z => F z i) w (w v • (basisVec v + basisVec a + basisVec b)) (by
          rw [hs1]; intro r hr; simp only [mem_insert, mem_singleton] at hr
          rcases hr with rfl | rfl | rfl; simp [basisVec, hva, hvb]; simp [hwav, basisVec, hva.symm, hab]; simp [hwbv, basisVec, hvb.symm, hab.symm])
        have h2 := dependsOnVec_essSupport (fun z => F z j) w (w v • (basisVec v + basisVec c + basisVec d)) (by
          rw [hs2]; intro r hr; simp only [mem_insert, mem_singleton] at hr
          rcases hr with rfl | rfl | rfl; simp [basisVec, hvc, hvd]; simp [hwcv, basisVec, hvc.symm, hcd]; simp [hwdv, basisVec, hvd.symm, hcd.symm])
        simp only [g, h1, h2]
        rcases zmod2_eq_zero_or_one (w v) with h | h
        · simp [h, zmod2_add_self]
        · simp only [h, one_smul]
          have h1' : F (basisVec v + basisVec a + basisVec b) i = F 0 i + 1 := by simpa using hd1 0
          have h2' : F (basisVec v + basisVec c + basisVec d) j = F 0 j + 1 := by simpa using hd2 0
          rw [h1', h2']
          calc F 0 i + 1 + (F 0 j + 1) + (F 0 i + F 0 j)
              = (F 0 i + F 0 i) + (F 0 j + F 0 j) + (1 + 1) := by ring
            _ = 0 := by rw [zmod2_add_self, zmod2_add_self, show (1 : ZMod 2) + 1 = 0 by decide]; ring
      · -- Not disjoint, and `{v, a, b} ≠ {v, c, d}`, so intersection has size EXACTLY 2!
        have hne_s : ({v, a, b} : Finset (Fin n)) ≠ {v, c, d} := by rw [← hs1, ← hs2]; exact hS_ne
        have hle2 : (({v, a, b} : Finset (Fin n)) ∩ {v, c, d}).card ≤ 2 := by
          by_contra hgt
          have hge3 : 3 ≤ (({v, a, b} : Finset (Fin n)) ∩ {v, c, d}).card := by omega
          have hcard3 : ({v, a, b} : Finset (Fin n)).card = 3 := by rw [← hs1, hirr.1.1 i]
          have hcard3' : ({v, c, d} : Finset (Fin n)).card = 3 := by rw [← hs2, hirr.1.1 j]
          have heq1 : ({v, a, b} : Finset (Fin n)) ∩ {v, c, d} = {v, a, b} :=
            eq_of_subset_of_card_le inter_subset_left (by omega)
          have heq2 : ({v, a, b} : Finset (Fin n)) ∩ {v, c, d} = {v, c, d} :=
            eq_of_subset_of_card_le inter_subset_right (by omega)
          exact hne_s (heq1.symm.trans heq2)
        rw [Finset.not_disjoint_iff] at hdisj
        obtain ⟨u, hu1, hu2⟩ := hdisj
        have huv : u ≠ v := by simp only [mem_insert, mem_singleton] at hu1; rcases hu1 with rfl | rfl; exact hva.symm; exact hvb.symm
        have hsub : ({v, u} : Finset (Fin n)) ⊆ ({v, a, b} : Finset (Fin n)) ∩ {v, c, d} := by
          intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl
          · simp
          · exact mem_inter.mpr ⟨by simp [hu1], by simp [hu2]⟩
        have hge2 : 2 ≤ (({v, a, b} : Finset (Fin n)) ∩ {v, c, d}).card := by
          calc 2 = ({v, u} : Finset (Fin n)).card := (card_pair huv.symm).symm
            _ ≤ _ := card_le_card hsub
        omega
    rw [hsp1, hS1] at hv; rw [hsp2, hS2] at hv
    have hv1 := hv.1; have hv2 := hv.2
    simp only [mem_insert, mem_singleton] at hv1 hv2
    rcases hv1 with rfl | rfl | rfl <;> rcases hv2 with h2 | h2 | h2
    · subst h2; exact hcore b1 c1 b2 c2 ha1b ha1c hb1c hS1 hra1 hrb1 hrc1 hro1 hder1
        ha2b ha2c hb2c hS2 hra2 hrb2 hrc2 hro2 hder2
    · subst h2; exact hcore b1 c1 a2 c2 ha1b ha1c hb1c hS1 hra1 hrb1 hrc1 hro1 hder1
        ha2b.symm hb2c ha2c (hS2.trans (finset_triple_bac _ _ _)) hrb2 hra2 (hrc2.trans (add_comm _ _)) (fun r hr => hro2 r (by rwa [finset_triple_bac]))
        (fun x => by convert hder2 x using 2; abel)
    · subst h2; exact hcore b1 c1 a2 b2 ha1b ha1c hb1c hS1 hra1 hrb1 hrc1 hro1 hder1
        ha2c.symm hb2c.symm ha2b (hS2.trans (finset_triple_cab _ _ _)) hrc2 (hra2.trans (add_comm _ _)) (hrb2.trans (add_comm _ _)) (fun r hr => hro2 r (by rwa [finset_triple_cab]))
        (fun x => by convert hder2 x using 2; abel)
    · subst h2; exact hcore a1 c1 b2 c2 ha1b.symm hb1c ha1c (hS1.trans (finset_triple_bac _ _ _)) hrb1 hra1 (hrc1.trans (add_comm _ _)) (fun r hr => hro1 r (by rwa [finset_triple_bac]))
        (fun x => by convert hder1 x using 2; abel)
        ha2b ha2c hb2c hS2 hra2 hrb2 hrc2 hro2 hder2
    · subst h2; exact hcore a1 c1 a2 c2 ha1b.symm hb1c ha1c (hS1.trans (finset_triple_bac _ _ _)) hrb1 hra1 (hrc1.trans (add_comm _ _)) (fun r hr => hro1 r (by rwa [finset_triple_bac]))
        (fun x => by convert hder1 x using 2; abel)
        ha2b.symm hb2c ha2c (hS2.trans (finset_triple_bac _ _ _)) hrb2 hra2 (hrc2.trans (add_comm _ _)) (fun r hr => hro2 r (by rwa [finset_triple_bac]))
        (fun x => by convert hder2 x using 2; abel)
    · subst h2; exact hcore a1 c1 a2 b2 ha1b.symm hb1c ha1c (hS1.trans (finset_triple_bac _ _ _)) hrb1 hra1 (hrc1.trans (add_comm _ _)) (fun r hr => hro1 r (by rwa [finset_triple_bac]))
        (fun x => by convert hder1 x using 2; abel)
        ha2c.symm hb2c.symm ha2b (hS2.trans (finset_triple_cab _ _ _)) hrc2 (hra2.trans (add_comm _ _)) (hrb2.trans (add_comm _ _)) (fun r hr => hro2 r (by rwa [finset_triple_cab]))
        (fun x => by convert hder2 x using 2; abel)
    · subst h2; exact hcore a1 b1 b2 c2 ha1c.symm hb1c.symm ha1b (hS1.trans (finset_triple_cab _ _ _)) hrc1 (hra1.trans (add_comm _ _)) (hrb1.trans (add_comm _ _)) (fun r hr => hro1 r (by rwa [finset_triple_cab]))
        (fun x => by convert hder1 x using 2; abel)
        ha2b ha2c hb2c hS2 hra2 hrb2 hrc2 hro2 hder2
    · subst h2; exact hcore a1 b1 a2 c2 ha1c.symm hb1c.symm ha1b (hS1.trans (finset_triple_cab _ _ _)) hrc1 (hra1.trans (add_comm _ _)) (hrb1.trans (add_comm _ _)) (fun r hr => hro1 r (by rwa [finset_triple_cab]))
        (fun x => by convert hder1 x using 2; abel)
        ha2b.symm hb2c ha2c (hS2.trans (finset_triple_bac _ _ _)) hrb2 hra2 (hrc2.trans (add_comm _ _)) (fun r hr => hro2 r (by rwa [finset_triple_bac]))
        (fun x => by convert hder2 x using 2; abel)
    · subst h2; exact hcore a1 b1 a2 b2 ha1c.symm hb1c.symm ha1b (hS1.trans (finset_triple_cab _ _ _)) hrc1 (hra1.trans (add_comm _ _)) (hrb1.trans (add_comm _ _)) (fun r hr => hro1 r (by rwa [finset_triple_cab]))
        (fun x => by convert hder1 x using 2; abel)
        ha2c.symm hb2c.symm ha2b (hS2.trans (finset_triple_cab _ _ _)) hrc2 (hra2.trans (add_comm _ _)) (hrb2.trans (add_comm _ _)) (fun r hr => hro2 r (by rwa [finset_triple_cab]))
        (fun x => by convert hder2 x using 2; abel)

/-! ### Theorem C (Pure Type-I Reduction — All `n ≥ 4`) -/

/-- Step 1 of Theorem C: `N_Maj* = ∅`, so EVERY variable `k` has EXACTLY ONE linear incidence. -/
private theorem theorem_C_lin_inc_one {n : ℕ} (hn : 4 ≤ n) (F : Equiv.Perm (Vec n))
    (hirr : Irreducible3Reg F) (k : Fin n) :
    ((depCoords F k).filter (fun i => rowVec (fun x => F x i) k = 0)).card = 1 := by
  have hquad : ∀ i : Fin n, IsQuad (fun x => F x i) := fun i =>
    isQuad_of_balanced_le3 (by omega) (balanced_coord_of_perm (by omega) F i) (by rw [hirr.1.1 i])
      (dependsOnVec_essSupport _)
  rcases lemma_C1 hn F hirr k with h1 |
      ⟨i1, i2, i3, u, v, w, h12, h13, h23, huk, hvk, hwk, huv, huw, hvw, hIk, hM1, hS1, hM2, hS2, hM3, hS3⟩
  · exact h1
  ·
      exfalso
      -- Consider `v* := e_k + e_u + e_v + e_w ≠ 0`; show `bilin (F · r) v* x = 0` for ALL `r` and ALL `x`!
      let vstar : Vec n := basisVec k + basisVec u + basisVec v + basisVec w
      have hvstar_ne : vstar ≠ 0 := by
        intro h; have := congrFun h k; simp [vstar, basisVec, huk.symm, hvk.symm, hwk.symm] at this
      -- Helper: for any `Maj` coordinate `r` whose support `{a, b, c} ⊆ {k, u, v, w}`, `bilin (F · r) v* x = 0`!
      have hMaj_zero : ∀ r : Fin n, isMaj (fun x => F x r) →
          essSupport (fun x => F x r) ⊆ {k, u, v, w} →
          ∀ x : Vec n, bilin (fun y => F y r) vstar x = 0 := by
        intro r hMr hsub x
        obtain ⟨a, b, c, hab, hac, hbc, hess, hra, hrb, hrc, hro, _⟩ := hMr
        rw [bilin_eq_sum_dot_rowVec (hquad r)]
        -- Only `a, b, c` have nonzero `rowVec`, and all three are in `{k, u, v, w}`, so `vstar` is `1` at `a, b, c`!
        have hv1 : ∀ t ∈ ({k, u, v, w} : Finset (Fin n)), vstar t = 1 := by
          intro t ht; simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl
          · simp [vstar, basisVec, huk.symm, hvk.symm, hwk.symm]
          · simp [vstar, basisVec, huk, huv, huw]
          · simp [vstar, basisVec, hvk, huv.symm, hvw]
          · simp [vstar, basisVec, hwk, huw.symm, hvw.symm]
        have ha1 : vstar a = 1 := hv1 a (hsub (by rw [hess]; simp))
        have hb1 : vstar b = 1 := hv1 b (hsub (by rw [hess]; simp))
        have hc1 : vstar c = 1 := hv1 c (hsub (by rw [hess]; simp))
        have hsum3 : (∑ t : Fin n, vstar t * dot (rowVec (fun y => F y r) t) x) =
            ∑ t ∈ ({a, b, c} : Finset (Fin n)), vstar t * dot (rowVec (fun y => F y r) t) x := by
          symm; refine sum_subset (subset_univ _) (fun t _ ht => ?_)
          rw [hro t ht]; simp [dot]
        rw [hsum3, sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton,
            ha1, hb1, hc1, hra, hrb, hrc]
        simp only [one_mul, dot_add_left, dot_basisVec_left]
        calc x b + x c + (x a + x c + (x a + x b))
            = (x a + x a) + (x b + x b) + (x c + x c) := by ring
          _ = 0 := by simp [zmod2_add_self]
      -- For every coordinate `r : Fin n`, `bilin (F · r) v* x = 0`!
      have hall0 : ∀ r : Fin n, ∀ x : Vec n, bilin (fun y => F y r) vstar x = 0 := by
        intro r x
        by_cases hr1 : r = i1; · subst hr1; exact hMaj_zero r hM1 (by rw [hS1]; intro t ht; simp only [mem_insert, mem_singleton] at ht ⊢; rcases ht with rfl | rfl | rfl <;> simp) x
        by_cases hr2 : r = i2; · subst hr2; exact hMaj_zero r hM2 (by rw [hS2]; intro t ht; simp only [mem_insert, mem_singleton] at ht ⊢; rcases ht with rfl | rfl | rfl <;> simp) x
        by_cases hr3 : r = i3; · subst hr3; exact hMaj_zero r hM3 (by rw [hS3]; intro t ht; simp only [mem_insert, mem_singleton] at ht ⊢; rcases ht with rfl | rfl | rfl <;> simp) x
        -- `r ∉ {i1, i2, i3} = I_k`, so `k ∉ S_r`!
        have hk_not : k ∉ essSupport (fun y => F y r) := by
          have : r ∉ depCoords F k := by rw [hIk]; simp [hr1, hr2, hr3]
          simpa [depCoords] using this
        -- Check whether `S_r` meets `{u, v, w}`!
        by_cases hmeet : u ∈ essSupport (fun y => F y r) ∨ v ∈ essSupport (fun y => F y r) ∨ w ∈ essSupport (fun y => F y r)
        · -- Pick `t ∈ {u, v, w} ∩ S_r`; `t` already has TWO `Maj` incidences in `{i1, i2, i3}`!
          have hcase_t : ∀ (t t1 t2 : Fin n) (ja jb : Fin n),
              t ≠ k → t1 ≠ k → t2 ≠ k → t ≠ t1 → t ≠ t2 → t1 ≠ t2 →
              ({t, t1, t2} : Finset (Fin n)) = {u, v, w} →
              ja ∈ ({i1, i2, i3} : Finset (Fin n)) → jb ∈ ({i1, i2, i3} : Finset (Fin n)) → ja ≠ jb →
              isMaj (fun y => F y ja) → essSupport (fun y => F y ja) = {k, t, t1} →
              isMaj (fun y => F y jb) → essSupport (fun y => F y jb) = {k, t, t2} →
              t ∈ essSupport (fun y => F y r) →
              bilin (fun y => F y r) vstar x = 0 := by
            intro t t1 t2 ja jb htk ht1k ht2k htt1 htt2 ht12 hperm ja_in jb_in hab hMa hSa hMb hSb ht_r
            have hr_ne_ja : r ≠ ja := by
              intro h; subst h; simp only [mem_insert, mem_singleton] at ja_in; rcases ja_in with rfl | rfl | rfl <;> contradiction
            have hr_ne_jb : r ≠ jb := by
              intro h; subst h; simp only [mem_insert, mem_singleton] at jb_in; rcases jb_in with rfl | rfl | rfl <;> contradiction
            have hIt : depCoords F t = {ja, jb, r} := by
              symm; apply eq_of_subset_of_card_le
              · intro s hs; simp only [mem_insert, mem_singleton] at hs
                rcases hs with rfl | rfl | rfl
                · exact mem_filter.mpr ⟨mem_univ _, by rw [hSa]; simp⟩
                · exact mem_filter.mpr ⟨mem_univ _, by rw [hSb]; simp⟩
                · exact mem_filter.mpr ⟨mem_univ _, ht_r⟩
              · rw [hirr.1.2 t, card_insert_of_notMem (by simp [hab, hr_ne_ja.symm]),
                    card_insert_of_notMem (by simp [hr_ne_jb.symm]), card_singleton]
            rcases lemma_C1 hn F hirr t with hlin1 | ⟨q1, q2, q3, x1, x2, x3, _, _, _, _, _, _, _, _, _, hIt', hMq1, hSq1, hMq2, hSq2, hMq3, hSq3⟩
            · -- `t` has linear-incidence type: since `ja, jb` are `Maj` (`rowVec ≠ 0`), `rowVec r t = 0`!
              have hja_ne0 : rowVec (fun y => F y ja) t ≠ 0 := by
                obtain ⟨a, b, c, h1, h2, h3, hs, hra, hrb, hrc, _, _⟩ := hMa
                have hm : t ∈ ({a, b, c} : Finset (Fin n)) := by rw [← hs, hSa]; simp
                simp only [mem_insert, mem_singleton] at hm
                rcases hm with rfl | rfl | rfl
                · rw [hra]; exact basisVec_add_ne_zero h3
                · rw [hrb]; exact basisVec_add_ne_zero h2
                · rw [hrc]; exact basisVec_add_ne_zero h1
              have hjb_ne0 : rowVec (fun y => F y jb) t ≠ 0 := by
                obtain ⟨a, b, c, h1, h2, h3, hs, hra, hrb, hrc, _, _⟩ := hMb
                have hm : t ∈ ({a, b, c} : Finset (Fin n)) := by rw [← hs, hSb]; simp
                simp only [mem_insert, mem_singleton] at hm
                rcases hm with rfl | rfl | rfl
                · rw [hra]; exact basisVec_add_ne_zero h3
                · rw [hrb]; exact basisVec_add_ne_zero h2
                · rw [hrc]; exact basisVec_add_ne_zero h1
              obtain ⟨s0, hs0⟩ := card_eq_one.mp hlin1
              have hs0_mem : s0 ∈ (depCoords F t).filter (fun i => rowVec (fun y => F y i) t = 0) := by rw [hs0]; simp
              rw [mem_filter, hIt] at hs0_mem
              simp only [mem_insert, mem_singleton] at hs0_mem
              have hs0_r : s0 = r := by
                rcases hs0_mem.1 with rfl | rfl | rfl
                · exact absurd hs0_mem.2 hja_ne0
                · exact absurd hs0_mem.2 hjb_ne0
                · rfl
              have hr_row0 : rowVec (fun y => F y r) t = 0 := hs0_r ▸ hs0_mem.2
              -- Since `rowVec r t = 0`, `f_r` is either `Lin3` or `TypeI` (with linear var `t`).
              -- `TypeI` with linear var `t` contradicts Lemma C.2 with `ja` (which is `Maj` containing `t`)!
              rcases classify_four_types (by omega) (balanced_coord_of_perm (by omega) F r) (hirr.1.1 r) with
                hLr | hTr | hXr | hMr
              · exact bilin_eq_zero_of_rowVec_zero (hquad r) hLr vstar x
              · exfalso
                have ht_sp_r : t ∈ specialSet (fun y => F y r) := by
                  obtain ⟨lv, p, q, h1, h2, h3, hs, hrl, hrp, hrq, hro, hd, hf⟩ := hTr
                  have hsp := specialSet_of_isTypeI h1 h2 h3 hs hrl hrp hrq ⟨lv, p, q, h1, h2, h3, hs, hrl, hrp, hrq, hro, hd, hf⟩
                  have hm : t ∈ ({lv, p, q} : Finset (Fin n)) := hs ▸ ht_r
                  simp only [mem_insert, mem_singleton] at hm
                  rcases hm with rfl | rfl | rfl
                  · rw [hsp]; simp
                  · exact absurd (hrp.symm.trans hr_row0) (basisVec_ne_zero q)
                  · exact absurd (hrq.symm.trans hr_row0) (basisVec_ne_zero p)
                have ht_sp_ja : t ∈ specialSet (fun y => F y ja) := by
                  rw [specialSet_of_isMaj hMa, hSa]; simp
                have hC2 := lemma_C2 hn F hirr hr_ne_ja (Or.inl hTr) (Or.inr (Or.inr hMa))
                  (fun h => not_isTypeI_of_isMaj hMa h.2) ⟨t, mem_inter.mpr ⟨ht_sp_r, ht_sp_ja⟩⟩
                rcases hC2.1 with hX | hJ
                · exact not_isTypeI_of_isMUX hX hTr
                · exact not_isTypeI_of_isMaj hJ hTr
              · exfalso; obtain ⟨a, b, c, h1, h2, h3, hs, hra, hrb, hrc, _, _⟩ := hXr
                have hm : t ∈ ({a, b, c} : Finset (Fin n)) := hs ▸ ht_r
                simp only [mem_insert, mem_singleton] at hm
                rcases hm with rfl | rfl | rfl
                · exact basisVec_add_ne_zero h3 (hra.symm.trans hr_row0)
                · exact basisVec_ne_zero a (hrb.symm.trans hr_row0)
                · exact basisVec_ne_zero a (hrc.symm.trans hr_row0)
              · exfalso; obtain ⟨a, b, c, h1, h2, h3, hs, hra, hrb, hrc, _, _⟩ := hMr
                have hm : t ∈ ({a, b, c} : Finset (Fin n)) := hs ▸ ht_r
                simp only [mem_insert, mem_singleton] at hm
                rcases hm with rfl | rfl | rfl
                · exact basisVec_add_ne_zero h3 (hra.symm.trans hr_row0)
                · exact basisVec_add_ne_zero h2 (hrb.symm.trans hr_row0)
                · exact basisVec_add_ne_zero h1 (hrc.symm.trans hr_row0)
            · -- `t ∈ N_Maj*`: `r ∈ {q1, q2, q3}` is `Maj` and its support `⊆ {t, x1, x2, x3}`;
              -- since `ja, jb ∈ {q1, q2, q3}` have supports `{t, k, t1}` and `{t, k, t2}`, `{x1, x2, x3} = {k, t1, t2}`!
              -- So `S_r ⊆ {t, k, t1, t2} = {k, u, v, w}`!
              have hU_eq : ({x1, x2, x3} : Finset (Fin n)) = {k, t1, t2} := by
                have hja_q : ja ∈ ({q1, q2, q3} : Finset (Fin n)) := by rw [← hIt', hIt]; simp
                have hjb_q : jb ∈ ({q1, q2, q3} : Finset (Fin n)) := by rw [← hIt', hIt]; simp
                have hsub_t : ∀ s ∈ ({q1, q2, q3} : Finset (Fin n)), essSupport (fun y => F y s) ⊆ {t, x1, x2, x3} := by
                  intro s hs; simp only [mem_insert, mem_singleton] at hs
                  rcases hs with rfl | rfl | rfl
                  · rw [hSq1]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp
                  · rw [hSq2]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp
                  · rw [hSq3]; intro z hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp
                have hsub3 : ({k, t1, t2} : Finset (Fin n)) ⊆ {x1, x2, x3} := by
                  intro z hz; simp only [mem_insert, mem_singleton] at hz
                  have hz_in : z ∈ ({t, x1, x2, x3} : Finset (Fin n)) := by
                    rcases hz with rfl | rfl | rfl
                    · exact hsub_t ja hja_q (by rw [hSa]; simp)
                    · exact hsub_t ja hja_q (by rw [hSa]; simp)
                    · exact hsub_t jb hjb_q (by rw [hSb]; simp)
                  have hz_net : z ≠ t := by rcases hz with rfl | rfl | rfl; exact htk.symm; exact htt1.symm; exact htt2.symm
                  simp only [mem_insert, mem_singleton] at hz_in ⊢; exact hz_in.resolve_left hz_net
                symm; apply eq_of_subset_of_card_le hsub3
                have hcard_r : ({k, t1, t2} : Finset (Fin n)).card = 3 := by
                  rw [card_insert_of_notMem (by simp [ht1k.symm, ht2k.symm]),
                      card_insert_of_notMem (by simp [ht12]), card_singleton]
                have hcard_l : ({x1, x2, x3} : Finset (Fin n)).card ≤ 3 := by
                  calc ({x1, x2, x3} : Finset (Fin n)).card ≤ ({x2, x3} : Finset (Fin n)).card + 1 := card_insert_le _ _
                    _ ≤ ({x3} : Finset (Fin n)).card + 1 + 1 := by linarith [card_insert_le x2 ({x3} : Finset (Fin n))]
                    _ = 3 := by simp
                omega
              have hr_q : r ∈ ({q1, q2, q3} : Finset (Fin n)) := by rw [← hIt', hIt]; simp
              have hMr : isMaj (fun y => F y r) := by
                simp only [mem_insert, mem_singleton] at hr_q
                rcases hr_q with rfl | rfl | rfl; exact hMq1; exact hMq2; exact hMq3
              have hSr_sub : essSupport (fun y => F y r) ⊆ {k, u, v, w} := by
                intro z hz
                have hz1 : z ∈ ({t, x1, x2, x3} : Finset (Fin n)) := by
                  simp only [mem_insert, mem_singleton] at hr_q
                  rcases hr_q with rfl | rfl | rfl
                  · rw [hSq1] at hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp
                  · rw [hSq2] at hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp
                  · rw [hSq3] at hz; simp only [mem_insert, mem_singleton] at hz ⊢; rcases hz with rfl | rfl | rfl <;> simp
                have hz2 : z ∈ ({t, k, t1, t2} : Finset (Fin n)) := by
                  simp only [mem_insert, mem_singleton] at hz1 ⊢
                  rcases hz1 with rfl | hrest
                  · exact Or.inl rfl
                  · right; have : z ∈ ({x1, x2, x3} : Finset (Fin n)) := by simp [hrest]
                    rw [hU_eq] at this; simpa using this
                simp only [mem_insert, mem_singleton] at hz2 ⊢
                rcases hz2 with rfl | rfl | rfl | rfl
                · right; have : z ∈ ({u, v, w} : Finset (Fin n)) := by rw [← hperm]; simp
                  simpa using this
                · exact Or.inl rfl
                · right; have : z ∈ ({u, v, w} : Finset (Fin n)) := by rw [← hperm]; simp
                  simpa using this
                · right; have : z ∈ ({u, v, w} : Finset (Fin n)) := by rw [← hperm]; simp
                  simpa using this
              exact hMaj_zero r hMr hSr_sub x
          rcases hmeet with hu_r | hv_r | hw_r
          · exact hcase_t u v w i1 i3 huk hvk hwk huv huw hvw rfl (by simp) (by simp) h13
              hM1 hS1 hM3 (hS3.trans (finset_triple_acb _ _ _)) hu_r
          · exact hcase_t v u w i1 i2 hvk huk hwk huv.symm hvw huw (finset_triple_bac _ _ _) (by simp) (by simp) h12
              hM1 (hS1.trans (finset_triple_acb _ _ _)) hM2 hS2 hv_r
          · exact hcase_t w v u i2 i3 hwk hvk huk hvw.symm huw.symm huv.symm (finset_triple_cba _ _ _) (by simp) (by simp) h23
              hM2 (hS2.trans (finset_triple_acb _ _ _)) hM3 hS3 hw_r
        · -- `S_r` is disjoint from `{k, u, v, w}`, so `bilin (F · r) vstar x = 0`!
          push Not at hmeet
          rw [bilin_eq_sum_dot_rowVec (hquad r)]
          apply Finset.sum_eq_zero; intro t _
          by_cases htk : t = k; · subst htk; rw [rowVec_eq_zero_of_not_mem_essSupport hk_not]; simp [dot]
          by_cases htu : t = u; · subst htu; rw [rowVec_eq_zero_of_not_mem_essSupport hmeet.1]; simp [dot]
          by_cases htv : t = v; · subst htv; rw [rowVec_eq_zero_of_not_mem_essSupport hmeet.2.1]; simp [dot]
          by_cases htw : t = w; · subst htw; rw [rowVec_eq_zero_of_not_mem_essSupport hmeet.2.2]; simp [dot]
          have hv0 : vstar t = 0 := by simp [vstar, basisVec, htk, htu, htv, htw]
          rw [hv0, zero_mul]
      exact hirr.2.1 vstar hvstar_ne ⟨0, fun _ => 0, fun x r => by simp [hall0 r x]⟩

/-- **Theorem C**: Every irreducible strictly 3-regular bijection on `Vec n` (`n ≥ 4`) is 100%
`Type I`, with a bijection `π : Equiv.Perm (Fin n)` assigning each coordinate its unique linear variable. -/
theorem theorem_C {n : ℕ} (hn : 4 ≤ n) (F : Equiv.Perm (Vec n)) (hirr : Irreducible3Reg F) :
    ∃ π : Equiv.Perm (Fin n), ∀ i : Fin n,
      ∃ p q : Fin n, ∃ α β γ : ZMod 2,
        π i ≠ p ∧ π i ≠ q ∧ p ≠ q ∧
        ∀ x : Vec n, F x i = x (π i) + (x p + α) * (x q + β) + γ := by
  have hquad : ∀ i : Fin n, IsQuad (fun x => F x i) := fun i =>
    isQuad_of_balanced_le3 (by omega) (balanced_coord_of_perm (by omega) F i) (by rw [hirr.1.1 i])
      (dependsOnVec_essSupport _)
  have hlin_inc_one : ∀ k : Fin n,
      ((depCoords F k).filter (fun i => rowVec (fun x => F x i) k = 0)).card = 1 :=
    theorem_C_lin_inc_one hn F hirr
  -- Step 2: Double counting linear incidences!
  classical
  let S_Lin3 := Finset.univ.filter (fun i : Fin n => isLin3 (fun x => F x i))
  let S_TypeI := Finset.univ.filter (fun i : Fin n => isTypeI (fun x => F x i))
  let S_MUX := Finset.univ.filter (fun i : Fin n => isMUX (fun x => F x i))
  let S_Maj := Finset.univ.filter (fun i : Fin n => isMaj (fun x => F x i))
  have hpart_n : S_Lin3.card + S_TypeI.card + S_MUX.card + S_Maj.card = n := by
    have hd1 : Disjoint S_Lin3 S_TypeI := by rw [disjoint_filter]; intro i _ h1 h2; exact not_isLin3_of_isTypeI h2 h1
    have hd2 : Disjoint (S_Lin3 ∪ S_TypeI) S_MUX := by
      rw [disjoint_left]; intro i h12 h3
      have hM : isMUX (fun x => F x i) := (mem_filter.mp h3).2
      rcases mem_union.mp h12 with h1 | h2
      · exact not_isLin3_of_isMUX hM (mem_filter.mp h1).2
      · exact not_isTypeI_of_isMUX hM (mem_filter.mp h2).2
    have hd3 : Disjoint ((S_Lin3 ∪ S_TypeI) ∪ S_MUX) S_Maj := by
      rw [disjoint_left]; intro i h123 h4
      have hJ : isMaj (fun x => F x i) := (mem_filter.mp h4).2
      rcases mem_union.mp h123 with h12 | h3
      · rcases mem_union.mp h12 with h1 | h2
        · exact not_isLin3_of_isMaj hJ (mem_filter.mp h1).2
        · exact not_isTypeI_of_isMaj hJ (mem_filter.mp h2).2
      · exact not_isMUX_of_isMaj hJ (mem_filter.mp h3).2
    have hunion : ((S_Lin3 ∪ S_TypeI) ∪ S_MUX) ∪ S_Maj = Finset.univ := by
      ext i; simp only [mem_union, mem_univ, iff_true]
      rcases classify_four_types (by omega) (balanced_coord_of_perm (by omega) F i) (hirr.1.1 i) with
        h | h | h | h
      · exact Or.inl (Or.inl (Or.inl (mem_filter.mpr ⟨mem_univ _, h⟩)))
      · exact Or.inl (Or.inl (Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩)))
      · exact Or.inl (Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩))
      · exact Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩)
    rw [← card_union_of_disjoint hd1, ← card_union_of_disjoint hd2, ← card_union_of_disjoint hd3,
        hunion, card_univ, Fintype.card_fin]
  -- Count pairs `(i, k)` with `k ∈ essSupport (F · i) ∧ rowVec (F · i) k = 0` in two ways!
  have hlin_count : 3 * S_Lin3.card + S_TypeI.card = n := by
    have hby_k : ∑ k : Fin n, ((depCoords F k).filter (fun i => rowVec (fun x => F x i) k = 0)).card = n := by
      simp_rw [hlin_inc_one, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    have hswap : (∑ k : Fin n, ((depCoords F k).filter (fun i => rowVec (fun x => F x i) k = 0)).card) =
        ∑ i : Fin n, ((essSupport (fun x => F x i)).filter (fun k => rowVec (fun x => F x i) k = 0)).card := by
      have hlhs : (∑ k : Fin n, ((depCoords F k).filter (fun i => rowVec (fun x => F x i) k = 0)).card) =
          ∑ k : Fin n, ∑ i : Fin n, if k ∈ essSupport (fun x => F x i) ∧ rowVec (fun x => F x i) k = 0 then 1 else 0 := by
        apply sum_congr rfl; intro k _
        rw [Finset.card_filter, depCoords, Finset.sum_filter]
        apply sum_congr rfl; intro i _
        by_cases h1 : k ∈ essSupport (fun x => F x i) <;> by_cases h2 : rowVec (fun x => F x i) k = 0 <;> simp [h1, h2]
      have hrhs : (∑ i : Fin n, ((essSupport (fun x => F x i)).filter (fun k => rowVec (fun x => F x i) k = 0)).card) =
          ∑ i : Fin n, ∑ k : Fin n, if k ∈ essSupport (fun x => F x i) ∧ rowVec (fun x => F x i) k = 0 then 1 else 0 := by
        apply sum_congr rfl; intro i _
        have hfilt : (essSupport (fun x => F x i)).filter (fun k => rowVec (fun x => F x i) k = 0) =
            Finset.univ.filter (fun k => k ∈ essSupport (fun x => F x i) ∧ rowVec (fun x => F x i) k = 0) := by
          ext k; simp
        rw [hfilt, Finset.card_filter]
      rw [hlhs, hrhs, Finset.sum_comm]
    have hby_i : ∀ i : Fin n,
        ((essSupport (fun x => F x i)).filter (fun k => rowVec (fun x => F x i) k = 0)).card =
          if i ∈ S_Lin3 then 3 else if i ∈ S_TypeI then 1 else 0 := by
      intro i
      rcases classify_four_types (by omega) (balanced_coord_of_perm (by omega) F i) (hirr.1.1 i) with
        hL | hT | hX | hJ
      · have hm : i ∈ S_Lin3 := mem_filter.mpr ⟨mem_univ _, hL⟩
        simp only [hm, ↓reduceIte]
        have hf : (essSupport (fun x => F x i)).filter (fun k => rowVec (fun x => F x i) k = 0) =
            essSupport (fun x => F x i) := filter_true_of_mem (fun k _ => hL k)
        rw [hf, hirr.1.1 i]
      · have hnL : i ∉ S_Lin3 := fun h => not_isLin3_of_isTypeI hT (mem_filter.mp h).2
        have hm : i ∈ S_TypeI := mem_filter.mpr ⟨mem_univ _, hT⟩
        simp only [hnL, hm, ↓reduceIte]
        obtain ⟨c, p, q, h1, h2, h3, hs, hrc, hrp, hrq, _, _, _⟩ := hT
        have hf : (essSupport (fun x => F x i)).filter (fun k => rowVec (fun x => F x i) k = 0) = {c} := by
          rw [hs]; ext k; simp only [mem_filter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hk⟩; rfl
            exact absurd (hrp.symm.trans hk) (basisVec_ne_zero q)
            exact absurd (hrq.symm.trans hk) (basisVec_ne_zero p)
          · rintro rfl; exact ⟨Or.inl rfl, hrc⟩
        rw [hf, card_singleton]
      · have hnL : i ∉ S_Lin3 := fun h => not_isLin3_of_isMUX hX (mem_filter.mp h).2
        have hnT : i ∉ S_TypeI := fun h => not_isTypeI_of_isMUX hX (mem_filter.mp h).2
        simp only [hnL, hnT, ↓reduceIte]
        rw [card_eq_zero, filter_eq_empty_iff]
        obtain ⟨a, b, c, h1, h2, h3, hs, hra, hrb, hrc, _, _⟩ := hX
        intro k hk; rw [hs] at hk; simp only [mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl | rfl
        · rw [hra]; exact basisVec_add_ne_zero h3
        · rw [hrb]; exact basisVec_ne_zero a
        · rw [hrc]; exact basisVec_ne_zero a
      · have hnL : i ∉ S_Lin3 := fun h => not_isLin3_of_isMaj hJ (mem_filter.mp h).2
        have hnT : i ∉ S_TypeI := fun h => not_isTypeI_of_isMaj hJ (mem_filter.mp h).2
        simp only [hnL, hnT, ↓reduceIte]
        rw [card_eq_zero, filter_eq_empty_iff]
        obtain ⟨a, b, c, h1, h2, h3, hs, hra, hrb, hrc, _, _⟩ := hJ
        intro k hk; rw [hs] at hk; simp only [mem_insert, mem_singleton] at hk
        rcases hk with rfl | rfl | rfl
        · rw [hra]; exact basisVec_add_ne_zero h3
        · rw [hrb]; exact basisVec_add_ne_zero h2
        · rw [hrc]; exact basisVec_add_ne_zero h1
    conv_rhs => rw [← hby_k, hswap]
    simp_rw [hby_i]
    have hsum_split : (∑ i : Fin n, if i ∈ S_Lin3 then 3 else if i ∈ S_TypeI then 1 else 0) =
        (∑ i : Fin n, if i ∈ S_Lin3 then 3 else 0) + (∑ i : Fin n, if i ∈ S_TypeI then 1 else 0) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl; intro i _
      by_cases h1 : i ∈ S_Lin3
      · have h2 : i ∉ S_TypeI := fun h => not_isLin3_of_isTypeI (mem_filter.mp h).2 (mem_filter.mp h1).2
        simp [h1, h2]
      · by_cases h2 : i ∈ S_TypeI <;> simp [h1, h2]
    rw [hsum_split]
    simp [Finset.sum_ite_mem, mul_comm]
  -- Step 3: Disjointness of `specialSet` for `S_MUX ∪ S_Maj` inside `L_Lin3`!
  let L_Lin3 : Finset (Fin n) := Finset.univ.filter (fun k => ∃ i ∈ S_Lin3, k ∈ essSupport (fun x => F x i))
  have hL_card : L_Lin3.card ≤ 3 * S_Lin3.card := by
    have hsub : L_Lin3 ⊆ S_Lin3.biUnion (fun i => essSupport (fun x => F x i)) := by
      intro k hk; rw [mem_biUnion]; exact (mem_filter.mp hk).2
    calc L_Lin3.card ≤ (S_Lin3.biUnion (fun i => essSupport (fun x => F x i))).card := card_le_card hsub
      _ ≤ ∑ i ∈ S_Lin3, (essSupport (fun x => F x i)).card := card_biUnion_le
      _ = ∑ _i ∈ S_Lin3, 3 := sum_congr rfl (fun i _ => hirr.1.1 i)
      _ = 3 * S_Lin3.card := by simp [mul_comm]
  -- Every `i ∈ S_MUX ∪ S_Maj` has `specialSet (F · i) ⊆ L_Lin3`!
  have hsp_sub_L : ∀ i ∈ S_MUX ∪ S_Maj, specialSet (fun x => F x i) ⊆ L_Lin3 := by
    intro i hi v hv
    have hi_MM : isMUX (fun x => F x i) ∨ isMaj (fun x => F x i) := by
      rcases mem_union.mp hi with h | h; exact Or.inl (mem_filter.mp h).2; exact Or.inr (mem_filter.mp h).2
    obtain ⟨j, hj_eq⟩ := card_eq_one.mp (hlin_inc_one v)
    have hj_mem : j ∈ (depCoords F v).filter (fun s => rowVec (fun x => F x s) v = 0) := by rw [hj_eq]; simp
    rw [mem_filter] at hj_mem
    have hv_j : v ∈ essSupport (fun x => F x j) := (mem_filter.mp hj_mem.1).2
    have hrow_j : rowVec (fun x => F x j) v = 0 := hj_mem.2
    -- Since `rowVec (F · j) v = 0`, `f_j` is either `Lin3` or `TypeI` (with linear var `v`);
    -- `TypeI` is forbidden by Lemma C.2 with `f_i`!
    rcases classify_four_types (by omega) (balanced_coord_of_perm (by omega) F j) (hirr.1.1 j) with
      hLj | hTj | hXj | hJj
    · exact mem_filter.mpr ⟨mem_univ _, j, mem_filter.mpr ⟨mem_univ _, hLj⟩, hv_j⟩
    · exfalso
      have hij : i ≠ j := by
        intro h; subst h; rcases hi_MM with hX | hJ
        · exact not_isTypeI_of_isMUX hX hTj
        · exact not_isTypeI_of_isMaj hJ hTj
      have hv_sp_j : v ∈ specialSet (fun x => F x j) := by
        obtain ⟨c, p, q, h1, h2, h3, hs, hrc, hrp, hrq, hro, hd, hf⟩ := hTj
        have hsp := specialSet_of_isTypeI h1 h2 h3 hs hrc hrp hrq ⟨c, p, q, h1, h2, h3, hs, hrc, hrp, hrq, hro, hd, hf⟩
        have hm : v ∈ ({c, p, q} : Finset (Fin n)) := hs ▸ hv_j
        simp only [mem_insert, mem_singleton] at hm
        rcases hm with rfl | rfl | rfl
        · rw [hsp]; simp
        · exact absurd (hrp.symm.trans hrow_j) (basisVec_ne_zero q)
        · exact absurd (hrq.symm.trans hrow_j) (basisVec_ne_zero p)
      have hC2 := lemma_C2 hn F hirr hij (Or.inr hi_MM) (Or.inl hTj)
        (fun h => by rcases hi_MM with hX | hJ; exact not_isTypeI_of_isMUX hX h.1; exact not_isTypeI_of_isMaj hJ h.1)
        ⟨v, mem_inter.mpr ⟨hv, hv_sp_j⟩⟩
      rcases hC2.2.1 with hX | hJ
      · exact not_isTypeI_of_isMUX hX hTj
      · exact not_isTypeI_of_isMaj hJ hTj
    · exfalso; obtain ⟨a, b, c, h1, h2, h3, hs, hra, hrb, hrc, _, _⟩ := hXj
      have hm : v ∈ ({a, b, c} : Finset (Fin n)) := hs ▸ hv_j
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact basisVec_add_ne_zero h3 (hra.symm.trans hrow_j)
      · exact basisVec_ne_zero a (hrb.symm.trans hrow_j)
      · exact basisVec_ne_zero a (hrc.symm.trans hrow_j)
    · exfalso; obtain ⟨a, b, c, h1, h2, h3, hs, hra, hrb, hrc, _, _⟩ := hJj
      have hm : v ∈ ({a, b, c} : Finset (Fin n)) := hs ▸ hv_j
      simp only [mem_insert, mem_singleton] at hm
      rcases hm with rfl | rfl | rfl
      · exact basisVec_add_ne_zero h3 (hra.symm.trans hrow_j)
      · exact basisVec_add_ne_zero h2 (hrb.symm.trans hrow_j)
      · exact basisVec_add_ne_zero h1 (hrc.symm.trans hrow_j)
  -- Special sets of distinct `i1 ≠ i2` in `S_MUX ∪ S_Maj` are PAIRWISE DISJOINT!
  have hsp_disj : Set.PairwiseDisjoint (↑(S_MUX ∪ S_Maj) : Set (Fin n)) (fun i => specialSet (fun x => F x i)) := by
    intro i1 hi1 i2 hi2 h12
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v0 hv01 hv02
    have h1_MM : isMUX (fun x => F x i1) ∨ isMaj (fun x => F x i1) := by
      rcases mem_union.mp hi1 with h | h; exact Or.inl (mem_filter.mp h).2; exact Or.inr (mem_filter.mp h).2
    have h2_MM : isMUX (fun x => F x i2) ∨ isMaj (fun x => F x i2) := by
      rcases mem_union.mp hi2 with h | h; exact Or.inl (mem_filter.mp h).2; exact Or.inr (mem_filter.mp h).2
    have hC2 := lemma_C2 hn F hirr h12 (Or.inr h1_MM) (Or.inr h2_MM)
      (fun h => by rcases h1_MM with hX | hJ; exact not_isTypeI_of_isMUX hX h.1; exact not_isTypeI_of_isMaj hJ h.1)
      ⟨v0, mem_inter.mpr ⟨hv01, hv02⟩⟩
    obtain ⟨v, w, hvw, hvw_eq⟩ := card_eq_two.mp hC2.2.2
    have hv_in1 : v ∈ specialSet (fun x => F x i1) := (mem_inter.mp (by rw [hvw_eq]; simp)).1
    have hw_in1 : w ∈ specialSet (fun x => F x i1) := (mem_inter.mp (by rw [hvw_eq]; simp)).1
    have hv_in2 : v ∈ specialSet (fun x => F x i2) := (mem_inter.mp (by rw [hvw_eq]; simp)).2
    have hw_in2 : w ∈ specialSet (fun x => F x i2) := (mem_inter.mp (by rw [hvw_eq]; simp)).2
    -- Helper: for any `i ∈ S_MUX ∪ S_Maj` with `{v, w} ⊆ specialSet (F · i)`:
    -- 1. `v, w ∈ essSupport (F · i)` and `rowVec (F · i) v ≠ 0, rowVec (F · i) w ≠ 0`
    -- 2. `rowVec (F · i) v + rowVec (F · i) w ∈ {0, basisVec v + basisVec w}`!
    have hsum_row_MM : ∀ (r : Fin n),
        (isMUX (fun x => F x r) ∨ isMaj (fun x => F x r)) →
        v ∈ specialSet (fun x => F x r) → w ∈ specialSet (fun x => F x r) →
        v ∈ essSupport (fun x => F x r) ∧ w ∈ essSupport (fun x => F x r) ∧
        rowVec (fun x => F x r) v ≠ 0 ∧ rowVec (fun x => F x r) w ≠ 0 ∧
        (rowVec (fun x => F x r) v + rowVec (fun x => F x r) w = 0 ∨
         rowVec (fun x => F x r) v + rowVec (fun x => F x r) w = basisVec v + basisVec w) := by
      intro r hr hv_r hw_r
      rcases hr with hX | hJ
      · obtain ⟨a, b, c, hab, hac, hbc, hs, hra, hrb, hrc, hro, hd⟩ := hX
        have hsp := specialSet_of_isMUX hab hac hbc hs hra hrb hrc ⟨a, b, c, hab, hac, hbc, hs, hra, hrb, hrc, hro, hd⟩
        rw [hsp] at hv_r hw_r; simp only [mem_insert, mem_singleton] at hv_r hw_r
        rcases hv_r with rfl | rfl <;> rcases hw_r with rfl | rfl
        · exact absurd rfl hvw
        · refine ⟨by rw [hs]; simp, by rw [hs]; simp, by rw [hrb]; exact basisVec_ne_zero a,
            by rw [hrc]; exact basisVec_ne_zero a, Or.inl (by rw [hrb, hrc]; funext s; exact zmod2_add_self _)⟩
        · refine ⟨by rw [hs]; simp, by rw [hs]; simp, by rw [hrc]; exact basisVec_ne_zero a,
            by rw [hrb]; exact basisVec_ne_zero a, Or.inl (by rw [hrc, hrb]; funext s; exact zmod2_add_self _)⟩
        · exact absurd rfl hvw
      · obtain ⟨a, b, c, hab, hac, hbc, hs, hra, hrb, hrc, hro, hd⟩ := hJ
        have hsp := specialSet_of_isMaj ⟨a, b, c, hab, hac, hbc, hs, hra, hrb, hrc, hro, hd⟩
        rw [hsp, hs] at hv_r hw_r; simp only [mem_insert, mem_singleton] at hv_r hw_r
        have hadd3 : ∀ p q t : Fin n, (basisVec q + basisVec t) + (basisVec p + basisVec t) = basisVec p + basisVec q := by
          intro p q t; funext s; simp only [Pi.add_apply]
          calc basisVec q s + basisVec t s + (basisVec p s + basisVec t s)
              = basisVec p s + basisVec q s + (basisVec t s + basisVec t s) := by ring
            _ = basisVec p s + basisVec q s := by rw [zmod2_add_self, add_zero]
        rcases hv_r with rfl | rfl | rfl <;> rcases hw_r with rfl | rfl | rfl
        · exact absurd rfl hvw
        · refine ⟨by rw [hs]; simp, by rw [hs]; simp, by rw [hra]; exact basisVec_add_ne_zero hbc,
            by rw [hrb]; exact basisVec_add_ne_zero hac, Or.inr (by
              rw [hra, hrb]; funext s; simp only [Pi.add_apply]
              have h : ∀ x y z : ZMod 2, y + z + (x + z) = x + y := by decide
              exact h _ _ _)⟩
        · refine ⟨by rw [hs]; simp, by rw [hs]; simp, by rw [hra]; exact basisVec_add_ne_zero hbc,
            by rw [hrc]; exact basisVec_add_ne_zero hab, Or.inr (by
              rw [hra, hrc]; funext s; simp only [Pi.add_apply]
              have h : ∀ x y z : ZMod 2, y + z + (x + y) = x + z := by decide
              exact h _ _ _)⟩
        · refine ⟨by rw [hs]; simp, by rw [hs]; simp, by rw [hrb]; exact basisVec_add_ne_zero hac,
            by rw [hra]; exact basisVec_add_ne_zero hbc, Or.inr (by
              rw [hrb, hra]; funext s; simp only [Pi.add_apply]
              have h : ∀ x y z : ZMod 2, x + z + (y + z) = y + x := by decide
              exact h _ _ _)⟩
        · exact absurd rfl hvw
        · refine ⟨by rw [hs]; simp, by rw [hs]; simp, by rw [hrb]; exact basisVec_add_ne_zero hac,
            by rw [hrc]; exact basisVec_add_ne_zero hab, Or.inr (by
              rw [hrb, hrc]; funext s; simp only [Pi.add_apply]
              have h : ∀ x y z : ZMod 2, x + z + (x + y) = y + z := by decide
              exact h _ _ _)⟩
        · refine ⟨by rw [hs]; simp, by rw [hs]; simp, by rw [hrc]; exact basisVec_add_ne_zero hab,
            by rw [hra]; exact basisVec_add_ne_zero hbc, Or.inr (by
              rw [hrc, hra]; funext s; simp only [Pi.add_apply]
              have h : ∀ x y z : ZMod 2, x + y + (y + z) = z + x := by decide
              exact h _ _ _)⟩
        · refine ⟨by rw [hs]; simp, by rw [hs]; simp, by rw [hrc]; exact basisVec_add_ne_zero hab,
            by rw [hrb]; exact basisVec_add_ne_zero hac, Or.inr (by
              rw [hrc, hrb]; funext s; simp only [Pi.add_apply]
              have h : ∀ x y z : ZMod 2, x + y + (x + z) = z + y := by decide
              exact h _ _ _)⟩
        · exact absurd rfl hvw
    obtain ⟨hv1_s, hw1_s, hv1_ne, hw1_ne, hrow1_vw⟩ := hsum_row_MM i1 h1_MM hv_in1 hw_in1
    obtain ⟨hv2_s, hw2_s, hv2_ne, hw2_ne, hrow2_vw⟩ := hsum_row_MM i2 h2_MM hv_in2 hw_in2
    -- Every coordinate `r ∉ {i1, i2}` has `rowVec r v = 0` AND `rowVec r w = 0`!
    -- (Because `v` has 3 incidences: `i1, i2` (nonlinear) and its unique linear incidence (rowVec = 0); same for `w`!)
    have hout_zero : ∀ r : Fin n, r ≠ i1 → r ≠ i2 →
        rowVec (fun x => F x r) v = 0 ∧ rowVec (fun x => F x r) w = 0 := by
      intro r hr1 hr2
      have hfor : ∀ (t : Fin n), t ∈ essSupport (fun x => F x i1) → t ∈ essSupport (fun x => F x i2) →
          rowVec (fun x => F x i1) t ≠ 0 → rowVec (fun x => F x i2) t ≠ 0 →
          rowVec (fun x => F x r) t = 0 := by
        intro t ht1 ht2 hne1 hne2
        by_cases htr : t ∈ essSupport (fun x => F x r)
        · have hIt : depCoords F t = {i1, i2, r} := by
            symm; apply eq_of_subset_of_card_le
            · intro s hs; simp only [mem_insert, mem_singleton] at hs
              rcases hs with rfl | rfl | rfl
              · exact mem_filter.mpr ⟨mem_univ _, ht1⟩
              · exact mem_filter.mpr ⟨mem_univ _, ht2⟩
              · exact mem_filter.mpr ⟨mem_univ _, htr⟩
            · rw [hirr.1.2 t, card_insert_of_notMem (by simp [h12, hr1.symm]),
                  card_insert_of_notMem (by simp [hr2.symm]), card_singleton]
          obtain ⟨s0, hs0⟩ := card_eq_one.mp (hlin_inc_one t)
          have hm : s0 ∈ (depCoords F t).filter (fun s => rowVec (fun x => F x s) t = 0) := by rw [hs0]; simp
          rw [mem_filter, hIt] at hm
          simp only [mem_insert, mem_singleton] at hm
          rcases hm.1 with rfl | rfl | rfl
          · exact absurd hm.2 hne1
          · exact absurd hm.2 hne2
          · exact hm.2
        · exact rowVec_eq_zero_of_not_mem_essSupport htr
      exact ⟨hfor v hv1_s hv2_s hv1_ne hv2_ne, hfor w hw1_s hw2_s hw1_ne hw2_ne⟩
    -- Therefore EVERY coordinate `r` has `bilin (F · r) (e_v + e_w) x ∈ {0, dot (e_v + e_w) x}`!
    -- Contradicts (H1) at `e_v + e_w ≠ 0`!
    apply hirr.2.1 (basisVec v + basisVec w) (basisVec_add_ne_zero hvw)
    apply hasRankLeOne_of_rowVec_subset_pair hquad (basisVec v + basisVec w) (basisVec v + basisVec w)
    intro r
    have hbil_vw : ∀ x : Vec n, bilin (fun y => F y r) (basisVec v + basisVec w) x =
        dot (rowVec (fun y => F y r) v + rowVec (fun y => F y r) w) x := by
      intro x
      rw [isQuad_bilin_add_left (hquad r), isQuad_bilin_eq_dot_rowVec (hquad r),
          isQuad_bilin_eq_dot_rowVec (hquad r), dot_add_left]
    by_cases hr1 : r = i1
    · subst hr1; rcases hrow1_vw with h0 | hvw'
      · left; funext x; rw [hbil_vw, h0]; simp [dot]
      · right; funext x; rw [hbil_vw, hvw']
    · by_cases hr2 : r = i2
      · subst hr2; rcases hrow2_vw with h0 | hvw'
        · left; funext x; rw [hbil_vw, h0]; simp [dot]
        · right; funext x; rw [hbil_vw, hvw']
      · left; funext x; rw [hbil_vw, (hout_zero r hr1 hr2).1, (hout_zero r hr1 hr2).2, add_zero]; simp [dot]
  -- Counting inequality: `2 * N_MUX + 3 * N_Maj ≤ L_Lin3.card ≤ 3 * N_Lin3`!
  have hcount_ineq : 2 * S_MUX.card + 3 * S_Maj.card ≤ 3 * S_Lin3.card := by
    have hsub_L : (S_MUX ∪ S_Maj).biUnion (fun i => specialSet (fun x => F x i)) ⊆ L_Lin3 := by
      intro v hv; rw [mem_biUnion] at hv; obtain ⟨i, hi, hvi⟩ := hv; exact hsp_sub_L i hi hvi
    have hcard_bi : ((S_MUX ∪ S_Maj).biUnion (fun i => specialSet (fun x => F x i))).card =
        ∑ i ∈ S_MUX ∪ S_Maj, (specialSet (fun x => F x i)).card := card_biUnion hsp_disj
    have hdisj_MM : Disjoint S_MUX S_Maj := by
      rw [disjoint_filter]; intro i _ hX hJ; exact not_isMUX_of_isMaj hJ hX
    have hsum_MM : (∑ i ∈ S_MUX ∪ S_Maj, (specialSet (fun x => F x i)).card) =
        2 * S_MUX.card + 3 * S_Maj.card := by
      rw [sum_union hdisj_MM]
      have h1 : ∑ i ∈ S_MUX, (specialSet (fun x => F x i)).card = 2 * S_MUX.card := by
        have h2 : ∀ i ∈ S_MUX, (specialSet (fun x => F x i)).card = 2 := by
          intro i hi; obtain ⟨a, b, c, h1, h2, h3, hs, hra, hrb, hrc, hro, hd⟩ := (mem_filter.mp hi).2
          rw [specialSet_of_isMUX h1 h2 h3 hs hra hrb hrc ⟨a, b, c, h1, h2, h3, hs, hra, hrb, hrc, hro, hd⟩, card_pair h3]
        rw [sum_congr rfl h2, sum_const, smul_eq_mul, mul_comm]
      have h2 : ∑ i ∈ S_Maj, (specialSet (fun x => F x i)).card = 3 * S_Maj.card := by
        have h3 : ∀ i ∈ S_Maj, (specialSet (fun x => F x i)).card = 3 := by
          intro i hi; rw [specialSet_of_isMaj (mem_filter.mp hi).2, hirr.1.1 i]
        rw [sum_congr rfl h3, sum_const, smul_eq_mul, mul_comm]
      rw [h1, h2]
    calc 2 * S_MUX.card + 3 * S_Maj.card
        = ((S_MUX ∪ S_Maj).biUnion (fun i => specialSet (fun x => F x i))).card := by rw [hcard_bi, hsum_MM]
      _ ≤ L_Lin3.card := card_le_card hsub_L
      _ ≤ 3 * S_Lin3.card := hL_card
  -- Arithmetic kills `S_MUX`, `S_Maj`, `S_Lin3`: every coordinate is `Type I`!
  have hall_zero : S_Lin3.card = 0 ∧ S_MUX.card = 0 ∧ S_Maj.card = 0 := by omega
  have hall_TypeI : ∀ i : Fin n, isTypeI (fun x => F x i) := by
    intro i
    rcases classify_four_types (by omega) (balanced_coord_of_perm (by omega) F i) (hirr.1.1 i) with
      h | h | h | h
    · exfalso; have : i ∈ S_Lin3 := mem_filter.mpr ⟨mem_univ _, h⟩
      exact notMem_empty i ((card_eq_zero.mp hall_zero.1) ▸ this)
    · exact h
    · exfalso; have : i ∈ S_MUX := mem_filter.mpr ⟨mem_univ _, h⟩
      exact notMem_empty i ((card_eq_zero.mp hall_zero.2.1) ▸ this)
    · exfalso; have : i ∈ S_Maj := mem_filter.mpr ⟨mem_univ _, h⟩
      exact notMem_empty i ((card_eq_zero.mp hall_zero.2.2) ▸ this)
  -- Extract unique linear variable `π i` for each `i : Fin n` and show `π` is a bijection!
  have hpi_ex : ∀ i : Fin n, ∃ c p q : Fin n, ∃ α β γ : ZMod 2,
      c ≠ p ∧ c ≠ q ∧ p ≠ q ∧
      c ∈ essSupport (fun x => F x i) ∧ rowVec (fun x => F x i) c = 0 ∧
      ∀ x : Vec n, F x i = x c + (x p + α) * (x q + β) + γ := by
    intro i
    obtain ⟨c, p, q, h1, h2, h3, hs, hrc, _, _, _, _, α, β, γ, hf⟩ := hall_TypeI i
    exact ⟨c, p, q, α, β, γ, h1, h2, h3, by rw [hs]; simp, hrc, hf⟩
  choose π p q α β γ h1 h2 h3 hmem hrow hform using hpi_ex
  have hpi_inj : Function.Injective π := by
    intro i j hij
    obtain ⟨s0, hs0⟩ := card_eq_one.mp (hlin_inc_one (π i))
    have hi_in : i ∈ ({s0} : Finset (Fin n)) := by
      rw [← hs0]; exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hmem i⟩, hrow i⟩
    have hj_in : j ∈ ({s0} : Finset (Fin n)) := by
      rw [← hs0, hij]; exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hmem j⟩, hrow j⟩
    exact (mem_singleton.mp hi_in).trans (mem_singleton.mp hj_in).symm
  exact ⟨Equiv.ofBijective π ⟨hpi_inj, Finite.injective_iff_surjective.mp hpi_inj⟩,
    fun i => ⟨p i, q i, α i, β i, γ i, h1 i, h2 i, h3 i, hform i⟩⟩

/-! ### Corollary D2 (Evenness of All Arity-≤ 2 Single-AND Bijections) -/

/-- Helper: `SingleAND` map with `|supp i| ≤ 2` has `IsQuad (fun x => M.toFun x i)`. -/
theorem singleAND_isQuad_of_card_le_two {n : ℕ} (M : SingleAND n) (i : Fin n)
    (hcard : (M.supp i).card ≤ 2) :
    IsQuad (fun x => M.toFun x i) := by
  have hind : IsQuad (fun x => M.indCube i x) := by
    by_cases hen : M.enabled i = true
    · have hcases : (M.supp i).card = 0 ∨ (M.supp i).card = 1 ∨ (M.supp i).card = 2 := by omega
      rcases hcases with h0 | h1 | h2
      · have hemp : M.supp i = ∅ := card_eq_zero.mp h0
        have heq : (fun x => M.indCube i x) = fun _ => 1 := by
          funext x; simp [SingleAND.indCube, SingleAND.inCube, hen, hemp]
        rw [heq]; exact isQuad_const 1
      · obtain ⟨p, hp⟩ := card_eq_one.mp h1
        have heq : (fun x => M.indCube i x) = fun x => x p + (M.val i p + 1) := by
          funext x; simp only [SingleAND.indCube, SingleAND.inCube, hen, hp, true_and, mem_singleton, forall_eq]
          rcases zmod2_eq_zero_or_one (x p) with a | a <;>
          rcases zmod2_eq_zero_or_one (M.val i p) with b | b <;> simp [a, b] <;> decide
        rw [heq]; exact isQuad_add (isQuad_coord p) (isQuad_const _)
      · obtain ⟨p, q, hpq, hpq_eq⟩ := card_eq_two.mp h2
        have heq : (fun x => M.indCube i x) = fun x =>
            (M.val i p + 1) * (M.val i q + 1) + (M.val i q + 1) * x p + (M.val i p + 1) * x q + x p * x q := by
          funext x
          have hiff : M.inCube i x ↔ x p = M.val i p ∧ x q = M.val i q := by
            simp [SingleAND.inCube, hen, hpq_eq]
          simp only [SingleAND.indCube, hiff]
          rcases zmod2_eq_zero_or_one (x p) with a | a <;>
          rcases zmod2_eq_zero_or_one (x q) with b | b <;>
          rcases zmod2_eq_zero_or_one (M.val i p) with c | c <;>
          rcases zmod2_eq_zero_or_one (M.val i q) with d | d <;> simp [a, b, c, d] <;> decide
        rw [heq]
        have hmul_const : ∀ (c : ZMod 2) (k : Fin n), IsQuad (fun x : Vec n => c * x k) := by
          intro c k; rcases zmod2_eq_zero_or_one c with rfl | rfl
          · simpa using isQuad_const (n := n) 0
          · simpa using isQuad_coord (n := n) k
        exact isQuad_add (isQuad_add (isQuad_add (isQuad_const _) (hmul_const _ p)) (hmul_const _ q))
          (isQuad_mul_coord p q)
    · have heq : (fun x => M.indCube i x) = fun _ => 0 := by
        funext x; simp [SingleAND.indCube, SingleAND.inCube, hen]
      rw [heq]; exact isQuad_const 0
  exact isQuad_add (isQuad_coord i) hind

/-- **Corollary D2**: For every `n ≥ 4`, every Single-AND bijection `M` on `Vec n` with
`∀ i, (M.supp i).card ≤ 2` is an **even** permutation (`sign = 1`). -/
theorem corollary_D2 : ∀ (n : ℕ), 4 ≤ n → ∀ (M : SingleAND n) (hbij : Function.Bijective M.toFun),
    (∀ i : Fin n, (M.supp i).card ≤ 2) →
    Equiv.Perm.sign (Equiv.ofBijective M.toFun hbij) = 1 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    -- Base case `n = 4`: purely algebraic (Theorem A+ / Corollary A1 / Theorem B), zero computer search!
    intro M hbij hcard2
    let F : Equiv.Perm (Vec 4) := Equiv.ofBijective M.toFun hbij
    have hF_apply : ∀ x, F x = M.toFun x := fun _ => rfl
    have hdeg3 : ∀ i : Fin 4, (essSupport (fun x => F x i)).card ≤ 3 := by
      intro i
      have hdep : DependsOnVec (fun x => F x i) (insert i (M.supp i)) := by
        intro x y hxy
        have hxi : x i = y i := hxy i (mem_insert_self i _)
        have hinc : M.inCube i x ↔ M.inCube i y := by
          simp only [SingleAND.inCube, and_congr_right_iff]; intro _
          apply forall₂_congr; intro j hj; rw [hxy j (mem_insert_of_mem hj)]
        simp [F, SingleAND.toFun, SingleAND.indCube, hxi, hinc]
      calc (essSupport (fun x => F x i)).card ≤ (insert i (M.supp i)).card :=
            card_le_card (essSupport_subset_of_dependsOnVec hdep)
        _ ≤ (M.supp i).card + 1 := card_insert_le _ _
        _ ≤ 3 := by have := hcard2 i; omega
    by_cases hreg : Strictly3Reg F
    · have hquad : ∀ i : Fin 4, IsQuad (fun x => F x i) := fun i => singleAND_isQuad_of_card_le_two M i (hcard2 i)
      by_cases hA : ∃ v : Vec 4, v ≠ 0 ∧ HasRankLeOne F v
      · obtain ⟨v, hv, hr⟩ := hA; exact sign_eq_one_of_hasRankLeOne (by omega) F hquad hv hr
      push Not at hA
      -- Every `i : Fin 4` has `(M.supp i).card = 2`, `M.enabled i = true`, and `essSupport (F · i) = insert i (M.supp i)`!
      have hsupp_eq : ∀ i : Fin 4, (M.supp i).card = 2 ∧ M.enabled i = true ∧
          essSupport (fun x => F x i) = insert i (M.supp i) := by
        intro i
        have hdep : DependsOnVec (fun x => F x i) (insert i (M.supp i)) := by
          intro x y hxy
          have hxi : x i = y i := hxy i (mem_insert_self i _)
          have hinc : M.inCube i x ↔ M.inCube i y := by
            simp only [SingleAND.inCube, and_congr_right_iff]; intro _
            apply forall₂_congr; intro j hj; rw [hxy j (mem_insert_of_mem hj)]
          simp [F, SingleAND.toFun, SingleAND.indCube, hxi, hinc]
        have hsub := essSupport_subset_of_dependsOnVec hdep
        have hcard_ins : (insert i (M.supp i)).card = (M.supp i).card + 1 := card_insert_of_notMem (M.no_self i)
        have h3 := hreg.1 i
        have hc_le : 3 ≤ (M.supp i).card + 1 := by rw [← hcard_ins, ← h3]; exact card_le_card hsub
        have hc2 : (M.supp i).card = 2 := by have := hcard2 i; omega
        have hen : M.enabled i = true := by
          by_contra h; have hdis : M.enabled i = false := by cases h' : M.enabled i; rfl; exact absurd h' h
          have := M.empty_supp_of_disabled i hdis; rw [this] at hc2; simp at hc2
        have heq := eq_of_subset_of_card_le hsub (by rw [hcard_ins, hc2, h3])
        exact ⟨hc2, hen, heq⟩
      -- Compute `rowVec (F · i)` for each `i`: `rowVec i i = 0`, and if `M.supp i = {p, q}` then `rowVec i p = basisVec q`!
      have hrow_M : ∀ i p q : Fin 4, p ≠ q → M.supp i = {p, q} →
          rowVec (fun x => F x i) i = 0 ∧
          rowVec (fun x => F x i) p = basisVec q ∧
          rowVec (fun x => F x i) q = basisVec p := by
        intro i p q hpq hs
        have hen := (hsupp_eq i).2.1
        have hform : ∀ x : Vec 4, F x i = x i + (x p + M.val i p + 1) * (x q + M.val i q + 1) := by
          intro x
          have hiff : M.inCube i x ↔ x p = M.val i p ∧ x q = M.val i q := by simp [SingleAND.inCube, hen, hs]
          simp only [F, Equiv.ofBijective_apply, SingleAND.toFun, SingleAND.indCube, hiff]
          rcases zmod2_eq_zero_or_one (x p) with a | a <;>
          rcases zmod2_eq_zero_or_one (x q) with b | b <;>
          rcases zmod2_eq_zero_or_one (M.val i p) with c | c <;>
          rcases zmod2_eq_zero_or_one (M.val i q) with d | d <;> simp [a, b, c, d] <;> decide
        have hpi : p ≠ i := fun h => M.no_self i (by rw [hs, ← h]; simp)
        have hqi : q ≠ i := fun h => M.no_self i (by rw [hs, ← h]; simp)
        have hbil_i : ∀ u v : Vec 4, bilin (fun x => F x i) u v = u p * v q + u q * v p := by
          intro u v; simp only [bilin, hform, Pi.add_apply, Pi.zero_apply, zero_add]
          have haux : ∀ ui vi up vp uq vq mp mq : ZMod 2,
              (vi + ui + (vp + up + mp + 1) * (vq + uq + mq + 1)) +
              (vi + (vp + mp + 1) * (vq + mq + 1)) +
              (ui + (up + mp + 1) * (uq + mq + 1)) +
              (mp + 1) * (mq + 1) = up * vq + uq * vp := by decide
          exact haux _ _ _ _ _ _ _ _
        refine ⟨?_, ?_, ?_⟩
        · funext r; simp only [rowVec, hbil_i, basisVec, Pi.single_eq_of_ne hpi, Pi.single_eq_of_ne hqi]; simp
        · funext r; simp only [rowVec, hbil_i, basisVec, Pi.single_eq_same, Pi.single_eq_of_ne hpq.symm, one_mul, zero_mul, add_zero]
          by_cases hrq : r = q
          · subst hrq; simp
          · simp [hrq, Ne.symm hrq]
        · funext r; simp only [rowVec, hbil_i, basisVec, Pi.single_eq_same, Pi.single_eq_of_ne hpq, one_mul, zero_mul, zero_add]
          by_cases hrp : r = p
          · subst hrp; simp
          · simp [hrp, Ne.symm hrp]
      -- In `Fin 4`, `0` lies in `depCoords F 0` (card 3): `0 ∈ S_0` and `0 ∈ M.supp j1 ∩ M.supp j2` for two distinct `j1, j2 ≠ 0`!
      have h0_in_I0 : (0 : Fin 4) ∈ depCoords F 0 := by simp [depCoords, (hsupp_eq 0).2.2]
      have hrem2 : (depCoords F 0 \ {0}).card = 2 := by
        rw [card_sdiff_of_subset (singleton_subset_iff.mpr h0_in_I0), hreg.2 0, card_singleton]
      obtain ⟨j1, j2, hj12, hj_eq⟩ := card_eq_two.mp hrem2
      have hj1_ne0 : j1 ≠ 0 := by intro h; have : j1 ∉ ({0} : Finset (Fin 4)) := (mem_sdiff.mp (by rw [hj_eq]; simp)).2; simp [h] at this
      have hj2_ne0 : j2 ≠ 0 := by intro h; have : j2 ∉ ({0} : Finset (Fin 4)) := (mem_sdiff.mp (by rw [hj_eq]; simp)).2; simp [h] at this
      have h0_j1 : (0 : Fin 4) ∈ M.supp j1 := by
        have hj1_in : j1 ∈ depCoords F 0 := (mem_sdiff.mp (by rw [hj_eq]; simp : j1 ∈ depCoords F 0 \ {0})).1
        have hm : (0 : Fin 4) ∈ essSupport (fun x => F x j1) := (mem_filter.mp hj1_in).2
        rw [(hsupp_eq j1).2.2, mem_insert] at hm; exact hm.resolve_left hj1_ne0.symm
      have h0_j2 : (0 : Fin 4) ∈ M.supp j2 := by
        have hj2_in : j2 ∈ depCoords F 0 := (mem_sdiff.mp (by rw [hj_eq]; simp : j2 ∈ depCoords F 0 \ {0})).1
        have hm : (0 : Fin 4) ∈ essSupport (fun x => F x j2) := (mem_filter.mp hj2_in).2
        rw [(hsupp_eq j2).2.2, mem_insert] at hm; exact hm.resolve_left hj2_ne0.symm
      -- Write `M.supp j1 = {0, a1}` and `M.supp j2 = {0, a2}` (`a1, a2 ≠ 0`)!
      obtain ⟨a1, ha1_eq⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset (singleton_subset_iff.mpr h0_j1), (hsupp_eq j1).1, card_singleton] : (M.supp j1 \ {0}).card = 1)
      obtain ⟨a2, ha2_eq⟩ := card_eq_one.mp (by rw [card_sdiff_of_subset (singleton_subset_iff.mpr h0_j2), (hsupp_eq j2).1, card_singleton] : (M.supp j2 \ {0}).card = 1)
      have ha1_ne0 : a1 ≠ 0 := by intro h; have : a1 ∉ ({0} : Finset (Fin 4)) := (mem_sdiff.mp (by rw [ha1_eq]; simp)).2; simp [h] at this
      have ha2_ne0 : a2 ≠ 0 := by intro h; have : a2 ∉ ({0} : Finset (Fin 4)) := (mem_sdiff.mp (by rw [ha2_eq]; simp)).2; simp [h] at this
      have hsupp_j1 : M.supp j1 = {0, a1} := by
        ext r; constructor
        · intro hr; by_cases h0 : r = 0; simp [h0]
          have : r ∈ ({a1} : Finset (Fin 4)) := by rw [← ha1_eq]; exact mem_sdiff.mpr ⟨hr, by simp [h0]⟩
          simp [mem_singleton.mp this]
        · intro hr; simp only [mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl
          exact h0_j1; exact (mem_sdiff.mp (by rw [ha1_eq]; simp)).1
      have hsupp_j2 : M.supp j2 = {0, a2} := by
        ext r; constructor
        · intro hr; by_cases h0 : r = 0; simp [h0]
          have : r ∈ ({a2} : Finset (Fin 4)) := by rw [← ha2_eq]; exact mem_sdiff.mpr ⟨hr, by simp [h0]⟩
          simp [mem_singleton.mp this]
        · intro hr; simp only [mem_insert, mem_singleton] at hr; rcases hr with rfl | rfl
          exact h0_j2; exact (mem_sdiff.mp (by rw [ha2_eq]; simp)).1
      -- `a1 ≠ a2` (otherwise `rowVec j1 0 = basisVec a1 = rowVec j2 0` and `rowVec 0 0 = 0`, contradicting `hA` at `e_0`!)
      have ha12 : a1 ≠ a2 := by
        intro hEq; subst hEq
        have hr1 := (hrow_M j1 0 a1 ha1_ne0.symm hsupp_j1).2.1
        have hr2 := (hrow_M j2 0 a1 ha1_ne0.symm hsupp_j2).2.1
        obtain ⟨p0, q0, hpq0, hsupp0⟩ := card_eq_two.mp (hsupp_eq 0).1
        have hr0 := (hrow_M 0 p0 q0 hpq0 hsupp0).1
        have hI0_eq : depCoords F 0 = {0, j1, j2} := by
          ext s; constructor
          · intro hs; by_cases h0 : s = 0; simp [h0]
            have : s ∈ ({j1, j2} : Finset (Fin 4)) := by rw [← hj_eq]; exact mem_sdiff.mpr ⟨hs, by simp [h0]⟩
            simp only [mem_insert, mem_singleton] at this ⊢; exact Or.inr this
          · intro hs; simp only [mem_insert, mem_singleton] at hs; rcases hs with rfl | rfl | rfl
            exact h0_in_I0; exact (mem_sdiff.mp (by rw [hj_eq]; simp)).1; exact (mem_sdiff.mp (by rw [hj_eq]; simp)).1
        apply hA (basisVec 0) (basisVec_ne_zero 0)
        apply hasRankLeOne_of_rowVec_subset_pair hquad (basisVec 0) (basisVec a1)
        intro s
        by_cases hs1 : s = j1; · subst hs1; right; funext x; rw [isQuad_bilin_eq_dot_rowVec (hquad s), hr1]
        by_cases hs2 : s = j2; · subst hs2; right; funext x; rw [isQuad_bilin_eq_dot_rowVec (hquad s), hr2]
        by_cases hs0 : s = 0; · subst hs0; left; funext x; rw [isQuad_bilin_eq_dot_rowVec (hquad 0), hr0]; simp [dot]
        left; funext x
        have hnot : (0 : Fin 4) ∉ essSupport (fun z => F z s) := by
          have : s ∉ depCoords F 0 := by rw [hI0_eq]; simp [hs0, hs1, hs2]
          simpa [depCoords] using this
        rw [isQuad_bilin_eq_dot_rowVec (hquad s), rowVec_eq_zero_of_not_mem_essSupport hnot]; simp [dot]
      -- Since `{a1, a2} ⊆ {1, 2, 3}` (card 2) and `M.supp 0 ⊆ {1, 2, 3}` (card 2), `{a1, a2} ∩ M.supp 0 ≠ ∅`!
      have hmeet : a1 ∈ M.supp 0 ∨ a2 ∈ M.supp 0 := by
        by_contra hno; push Not at hno
        have hsub : M.supp 0 ∪ {0, a1, a2} ⊆ Finset.univ := subset_univ _
        have hdisj : Disjoint (M.supp 0) {0, a1, a2} := by
          rw [disjoint_right]; intro x hx; simp only [mem_insert, mem_singleton] at hx
          rcases hx with rfl | rfl | rfl; exact M.no_self 0; exact hno.1; exact hno.2
        have hcard := card_le_card hsub
        rw [card_union_of_disjoint hdisj, (hsupp_eq 0).1,
            card_insert_of_notMem (by simp [ha1_ne0.symm, ha2_ne0.symm]),
            card_insert_of_notMem (by simp [ha12]), card_singleton, card_univ, Fintype.card_fin] at hcard
        omega
      -- Apply Theorem B at `(a, 0)` where `a ∈ {a1, a2} ∩ M.supp 0`!
      have hthmB : ∀ (j a : Fin 4), j ≠ 0 → a ≠ 0 → M.supp j = {0, a} → a ∈ M.supp 0 → Equiv.Perm.sign F = 1 := by
        intro j a hj0 ha0 hsupj ha0_in
        have hrow_ja : rowVec (fun x => F x j) a = basisVec 0 := (hrow_M j 0 a ha0.symm hsupj).2.2
        have hIn : InRowSpan F a (basisVec 0) := hrow_ja ▸ rowVec_inRowSpan F a j
        have hsh : ((depCoords F 0) \ (depCoords F a)).card ≤ 1 := by
          have hsub : ({0, j} : Finset (Fin 4)) ⊆ depCoords F 0 ∩ depCoords F a := by
            intro s hs; simp only [mem_insert, mem_singleton] at hs
            rcases hs with rfl | rfl
            · exact mem_inter.mpr ⟨h0_in_I0, mem_filter.mpr ⟨mem_univ _, by rw [(hsupp_eq 0).2.2]; simp [ha0_in]⟩⟩
            · exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, by rw [(hsupp_eq s).2.2, hsupj]; simp⟩,
                mem_filter.mpr ⟨mem_univ _, by rw [(hsupp_eq s).2.2, hsupj]; simp⟩⟩
          have hge2 : 2 ≤ (depCoords F 0 ∩ depCoords F a).card := by
            calc 2 = ({0, j} : Finset (Fin 4)).card := (card_pair hj0.symm).symm
              _ ≤ _ := card_le_card hsub
          have hsum := card_sdiff_add_card_inter (depCoords F 0) (depCoords F a)
          have h3 := hreg.2 0
          omega
        exact sign_eq_one_of_shared_var (by omega) F hreg a 0 ha0.symm (hA (basisVec a) (basisVec_ne_zero a)) hIn hsh
      rcases hmeet with h1 | h2
      · exact hthmB j1 a1 hj1_ne0 ha1_ne0 hsupp_j1 h1
      · exact hthmB j2 a2 hj2_ne0 ha2_ne0 hsupp_j2 h2
    · exact sign_eq_one_of_not_strictly_3reg (by omega) F hdeg3 hreg
  | succ n hn ih =>
    -- Inductive step `n + 1 ≥ 5`: Corollary D1 + Lemma (R1) + IH!
    intro M hbij hcard2
    let F : Equiv.Perm (Vec (n + 1)) := Equiv.ofBijective M.toFun hbij
    have hbij0 := M.restrict0_bijective hbij 0
    have hbij1 := M.restrict0_bijective hbij 1
    let H0 : Equiv.Perm (Vec n) := Equiv.ofBijective (M.restrict0 0).toFun hbij0
    let H1 : Equiv.Perm (Vec n) := Equiv.ofBijective (M.restrict0 1).toFun hbij1
    have hsign0 : Equiv.Perm.sign H0 = 1 := ih (M.restrict0 0) hbij0 (fun i => le_trans (M.restrict0_supp_card_le 0 i) (hcard2 i.succ))
    have hsign1 : Equiv.Perm.sign H1 = 1 := ih (M.restrict0 1) hbij1 (fun i => le_trans (M.restrict0_supp_card_le 1 i) (hcard2 i.succ))
    have hquad0 : IsQuad (fun x' : Vec n => F (Fin.cons 0 x') 0) := by
      let cons0L : Vec n →ₗ[ZMod 2] Vec (n + 1) :=
        { toFun := fun x' => Fin.cons 0 x'
          map_add' := fun _ _ => by funext i; refine Fin.cases (by simp) (fun _ => by simp) i
          map_smul' := fun _ _ => by funext i; refine Fin.cases (by simp) (fun _ => by simp) i }
      exact isQuad_comp_linear (singleAND_isQuad_of_card_le_two M 0 (hcard2 0)) cons0L
    have hR1 := sign_eq_mul_restrict0 (by omega : 3 ≤ n) F H0 H1
      (fun x' i => (M.restrict0_toFun 0 x' i).symm)
      (fun x' i => (M.restrict0_toFun 1 x' i).symm) hquad0
    rw [hR1, hsign0, hsign1, one_mul]

/-! ### Main General-`n` Theorem on `Vec n` -/

/-- **Main General-`n` Theorem**: For every `n ≥ 4` and every permutation `F` of `Vec n` with
`∀ i, (essSupport (F · i)).card ≤ 3`, `F` is an even permutation (`sign F = 1`). -/
theorem sign_eq_one_of_deg_le_three {n : ℕ} (hn : 4 ≤ n)
    (F : Equiv.Perm (Vec n))
    (hdeg : ∀ i : Fin n, (essSupport (fun x => F x i)).card ≤ 3) :
    Equiv.Perm.sign F = 1 := by
  by_cases hreg : Strictly3Reg F
  · have hquad : ∀ i : Fin n, IsQuad (fun x => F x i) := fun i =>
      isQuad_of_balanced_le3 (by omega) (balanced_coord_of_perm (by omega) F i) (hdeg i)
        (dependsOnVec_essSupport _)
    by_cases hH1 : ∃ v : Vec n, v ≠ 0 ∧ HasRankLeOne F v
    · obtain ⟨v, hv, hr⟩ := hH1; exact sign_eq_one_of_hasRankLeOne hn F hquad hv hr
    push Not at hH1
    by_cases hH2 : ∃ k a : Fin n, a ≠ k ∧ InRowSpan F k (basisVec a) ∧
        ((depCoords F a) \ (depCoords F k)).card ≤ 1
    · obtain ⟨k, a, hak, hea, hsh⟩ := hH2
      exact sign_eq_one_of_shared_var hn F hreg k a hak (hH1 (basisVec k) (basisVec_ne_zero k)) hea hsh
    push Not at hH2
    have hirr : Irreducible3Reg F := ⟨hreg, hH1, fun k a hak hea => by have := hH2 k a hak hea; omega⟩
    obtain ⟨π, hTypeI⟩ := theorem_C hn F hirr
    choose p q α β γ h1 h2 h3 hform using hTypeI
    -- Compose `F` with output translation `T_γ` and coordinate permutation `P_{π⁻¹}` (both even for `n ≥ 4`)
    -- to obtain a Single-AND bijection `M` with `|M.supp j| = 2`!
    let Ftilde : Equiv.Perm (Vec n) :=
      F.trans ((Equiv.addRight γ).trans (Equiv.piCongrLeft' (fun _ : Fin n => ZMod 2) π))
    have hsign_eq : Equiv.Perm.sign Ftilde = Equiv.Perm.sign F := by
      have hmul : Ftilde = Equiv.piCongrLeft' (fun _ : Fin n => ZMod 2) π * (Equiv.addRight γ * F) := by
        ext x; simp [Ftilde, Equiv.Perm.mul_apply]
      rw [hmul, map_mul, map_mul, sign_coordPerm_vec (by omega) π, sign_addRight_vec (by omega) γ,
          one_mul, one_mul]
    -- Build the `SingleAND n` structure `M` matching `Ftilde`!
    let M : SingleAND n :=
      { enabled := fun _ => true
        supp := fun j => {p (π.symm j), q (π.symm j)}
        val := fun j r => if r = p (π.symm j) then α (π.symm j) + 1 else β (π.symm j) + 1
        no_self := fun j hj => by
          simp only [mem_insert, mem_singleton] at hj
          rcases hj with h | h
          · exact h1 (π.symm j) (by simpa using h)
          · exact h2 (π.symm j) (by simpa using h)
        empty_supp_of_disabled := fun _ h => by simp at h }
    have hM_eq : M.toFun = Ftilde := by
      funext x j
      let i := π.symm j
      have hπi : π i = j := π.apply_symm_apply j
      have hFt : Ftilde x j = F x i + γ i := by
        simp [Ftilde, Equiv.piCongrLeft'_apply, i]
      rw [hFt, hform i x, hπi]
      have haddγ : x j + (x (p i) + α i) * (x (q i) + β i) + γ i + γ i =
          x j + (x (p i) + α i) * (x (q i) + β i) := by
        calc x j + (x (p i) + α i) * (x (q i) + β i) + γ i + γ i
            = x j + (x (p i) + α i) * (x (q i) + β i) + (γ i + γ i) := by ring
          _ = x j + (x (p i) + α i) * (x (q i) + β i) := by rw [zmod2_add_self, add_zero]
      rw [haddγ]
      have hiff : M.inCube j x ↔ x (p i) = α i + 1 ∧ x (q i) = β i + 1 := by
        simp only [SingleAND.inCube, M, i, true_and, mem_insert, mem_singleton, forall_eq_or_imp,
          forall_eq, ↓reduceIte, (h3 i).symm]
      simp only [SingleAND.toFun, SingleAND.indCube, hiff]
      congr 1
      rcases zmod2_eq_zero_or_one (x (p i)) with a | a <;>
      rcases zmod2_eq_zero_or_one (x (q i)) with b | b <;>
      rcases zmod2_eq_zero_or_one (α i) with c | c <;>
      rcases zmod2_eq_zero_or_one (β i) with d | d <;> simp [a, b, c, d] <;> decide
    have hM_bij : Function.Bijective M.toFun := hM_eq ▸ Ftilde.bijective
    have hM_card : ∀ j : Fin n, (M.supp j).card ≤ 2 := fun j => by
      simp only [M]; rw [card_pair (h3 (π.symm j))]
    have hD2 := corollary_D2 n hn M hM_bij hM_card
    have hperm_eq : Equiv.ofBijective M.toFun hM_bij = Ftilde := by
      ext x j; exact congrFun (congrFun hM_eq x) j
    rw [← hsign_eq, ← hperm_eq]
    exact hD2
  · exact sign_eq_one_of_not_strictly_3reg hn F hdeg hreg

end Formal.Proofs.ABSC
