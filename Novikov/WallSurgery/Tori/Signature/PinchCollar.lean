module

public import Novikov.WallSurgery.Tori.Signature.PinchCharts

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace
open scoped unitInterval

namespace Novikov.CollarPinch

def seamHeight (μ s : ℝ) : ℝ := 1 / 2 - μ + max (s / 2 - μ) 0 * ((1 / 2 + μ) / (1 / 2 - μ))

def seamDepth (μ s : ℝ) : ℝ := 1 - min (s / 2) μ

theorem quarter_mem (t : I) : 0 ≤ (t : ℝ) / 4 ∧ (t : ℝ) / 4 ≤ 1 / 4 :=
  ⟨div_nonneg t.2.1 (by norm_num), by linarith [t.2.2]⟩

theorem seamHeight_of_le {μ s : ℝ} (h : s / 2 ≤ μ) : seamHeight μ s = 1 / 2 - μ := by
  rw [seamHeight, max_eq_right (by linarith), zero_mul, add_zero]

theorem seamHeight_of_ge {μ s : ℝ} (h : μ ≤ s / 2) :
    seamHeight μ s = 1 / 2 - μ + (s / 2 - μ) * ((1 / 2 + μ) / (1 / 2 - μ)) := by
  rw [seamHeight, max_eq_left (by linarith)]

theorem seamHeight_one {μ : ℝ} (hμ : μ ≤ 1 / 4) : seamHeight μ 1 = 1 := by
  have : (1 : ℝ) / 2 - μ ≠ 0 := by linarith
  rw [seamHeight_of_ge (by linarith), mul_div_cancel₀ _ this]
  ring

theorem le_seamHeight {μ s : ℝ} (h0 : 0 ≤ μ) (hμ : μ ≤ 1 / 4) : 1 / 2 - μ ≤ seamHeight μ s :=
  le_add_of_nonneg_right (mul_nonneg (le_max_right _ _)
    (div_nonneg (by linarith) (by linarith)))

theorem seamHeight_le_one {μ s : ℝ} (h0 : 0 ≤ μ) (hμ : μ ≤ 1 / 4) (hs : s ≤ 1) :
    seamHeight μ s ≤ 1 := by
  rw [← seamHeight_one hμ]
  unfold seamHeight
  have h : 0 ≤ (1 / 2 + μ) / (1 / 2 - μ) := div_nonneg (by linarith) (by linarith)
  have hm : max (s / 2 - μ) 0 ≤ max (1 / 2 - μ) 0 := max_le_max (by linarith) le_rfl
  linarith [mul_le_mul_of_nonneg_right hm h]

def seamG : C(I × I, I) :=
  ⟨fun p => ⟨seamHeight ((p.1 : ℝ) / 4) p.2,
    le_trans (by linarith [(quarter_mem p.1).2])
      (le_seamHeight (quarter_mem p.1).1 (quarter_mem p.1).2),
    seamHeight_le_one (quarter_mem p.1).1 (quarter_mem p.1).2 p.2.2.2⟩, by
    refine Continuous.subtype_mk ?_ _
    have hμ : Continuous fun p : I × I => (p.1 : ℝ) / 4 :=
      (continuous_subtype_val.comp continuous_fst).div_const _
    have hs : Continuous fun p : I × I => (p.2 : ℝ) / 2 :=
      (continuous_subtype_val.comp continuous_snd).div_const _
    refine (continuous_const.sub hμ).add (((hs.sub hμ).max continuous_const).mul
      ((continuous_const.add hμ).div (continuous_const.sub hμ) fun p => ?_))
    exact (show (0 : ℝ) < 1 / 2 - (p.1 : ℝ) / 4 by linarith [(quarter_mem p.1).2]).ne'⟩

def seamU : C(I × I, I) :=
  ⟨fun p => ⟨seamDepth ((p.1 : ℝ) / 4) p.2,
    by
      unfold seamDepth
      linarith [min_le_right ((p.2 : ℝ) / 2) ((p.1 : ℝ) / 4), (quarter_mem p.1).2],
    by
      unfold seamDepth
      have : 0 ≤ min ((p.2 : ℝ) / 2) ((p.1 : ℝ) / 4) :=
        le_min (div_nonneg p.2.2.1 (by norm_num)) (quarter_mem p.1).1
      linarith⟩, by
    refine Continuous.subtype_mk (continuous_const.sub ?_) _
    exact ((continuous_subtype_val.comp continuous_snd).div_const _).min
      ((continuous_subtype_val.comp continuous_fst).div_const _)⟩

theorem seamG_one (t : I) : seamG (t, 1) = 1 := Subtype.ext (seamHeight_one (quarter_mem t).2)

theorem seamG_ge (t s : I) : 1 / 4 ≤ (seamG (t, s) : ℝ) :=
  le_trans (by linarith [(quarter_mem t).2]) (le_seamHeight (quarter_mem t).1 (quarter_mem t).2)

theorem seamG_zero (t : I) : (seamG (t, 0) : ℝ) = 1 / 2 - (t : ℝ) / 4 :=
  seamHeight_of_le (by
    change (0 : ℝ) / 2 ≤ (t : ℝ) / 4
    linarith [(quarter_mem t).1])

theorem seamG_start (s : I) : (seamG (0, s) : ℝ) = 1 / 2 + (s : ℝ) / 2 := by
  change seamHeight ((0 : ℝ) / 4) s = _
  rw [zero_div, seamHeight_of_ge (div_nonneg s.2.1 (by norm_num))]
  ring

theorem seamU_start (s : I) : seamU (0, s) = 1 := Subtype.ext (by
  change 1 - min ((s : ℝ) / 2) ((0 : ℝ) / 4) = 1
  rw [zero_div, min_eq_right (div_nonneg s.2.1 (by norm_num)), sub_zero])

theorem seamU_zero (t : I) : seamU (t, 0) = 1 := Subtype.ext (by
  change 1 - min ((0 : ℝ) / 2) ((t : ℝ) / 4) = 1
  rw [zero_div, min_eq_left (quarter_mem t).1, sub_zero])

theorem seam_level (t s : I) :
    max (1 - (seamU (t, s) : ℝ)) (1 / 2 - (seamG (t, s) : ℝ)) = (t : ℝ) / 4 := by
  change max (1 - seamDepth ((t : ℝ) / 4) s) (1 / 2 - seamHeight ((t : ℝ) / 4) s) = _
  have h := quarter_mem t
  unfold seamDepth
  rw [sub_sub_cancel]
  rcases le_total ((s : ℝ) / 2) ((t : ℝ) / 4) with hs | hs
  · rw [min_eq_left hs, seamHeight_of_le hs, sub_sub_cancel, max_eq_right hs]
  · rw [min_eq_right hs, max_eq_left]
    linarith [le_seamHeight (s := s) h.1 h.2]

theorem seam_injective {t s s' : I} (hg : seamG (t, s) = seamG (t, s'))
    (hu : seamU (t, s) = seamU (t, s')) : s = s' := by
  have h := quarter_mem t
  have hg' : seamHeight ((t : ℝ) / 4) s = seamHeight ((t : ℝ) / 4) s' := congrArg Subtype.val hg
  have hu' : 1 - min ((s : ℝ) / 2) ((t : ℝ) / 4) = 1 - min ((s' : ℝ) / 2) ((t : ℝ) / 4) :=
    congrArg Subtype.val hu
  have hm : min ((s : ℝ) / 2) ((t : ℝ) / 4) = min ((s' : ℝ) / 2) ((t : ℝ) / 4) := by linarith
  refine Subtype.ext ?_
  rcases le_total ((s : ℝ) / 2) ((t : ℝ) / 4) with hs | hs <;>
    rcases le_total ((s' : ℝ) / 2) ((t : ℝ) / 4) with hs' | hs'
  · rw [min_eq_left hs, min_eq_left hs'] at hm
    linarith
  · rw [min_eq_left hs, min_eq_right hs'] at hm
    rw [seamHeight_of_le hs, seamHeight_of_ge hs'] at hg'
    have hc : 0 < (1 / 2 + (t : ℝ) / 4) / (1 / 2 - (t : ℝ) / 4) :=
      div_pos (by linarith) (by linarith)
    have h0 : ((s' : ℝ) / 2 - (t : ℝ) / 4) * ((1 / 2 + (t : ℝ) / 4) / (1 / 2 - (t : ℝ) / 4)) = 0 :=
      by linarith
    have := (mul_eq_zero.mp h0).resolve_right hc.ne'
    linarith
  · rw [min_eq_right hs, min_eq_left hs'] at hm
    rw [seamHeight_of_ge hs, seamHeight_of_le hs'] at hg'
    have hc : 0 < (1 / 2 + (t : ℝ) / 4) / (1 / 2 - (t : ℝ) / 4) :=
      div_pos (by linarith) (by linarith)
    have h0 : ((s : ℝ) / 2 - (t : ℝ) / 4) * ((1 / 2 + (t : ℝ) / 4) / (1 / 2 - (t : ℝ) / 4)) = 0 :=
      by linarith
    have := (mul_eq_zero.mp h0).resolve_right hc.ne'
    linarith
  · rw [seamHeight_of_ge hs, seamHeight_of_ge hs'] at hg'
    have hc : 0 < (1 / 2 + (t : ℝ) / 4) / (1 / 2 - (t : ℝ) / 4) :=
      div_pos (by linarith) (by linarith)
    have := mul_right_cancel₀ hc.ne' (add_left_cancel hg')
    linarith

theorem seam_eq_zero {t s : I} (hg : (seamG (t, s) : ℝ) ≤ 1 / 2) (hu : seamU (t, s) = 1) :
    s = 0 := by
  have h := quarter_mem t
  have hu' : 1 - min ((s : ℝ) / 2) ((t : ℝ) / 4) = 1 := congrArg Subtype.val hu
  have hm : min ((s : ℝ) / 2) ((t : ℝ) / 4) = 0 := by linarith
  refine Subtype.ext ?_
  change (s : ℝ) = 0
  rcases le_total ((s : ℝ) / 2) ((t : ℝ) / 4) with hs | hs
  · rw [min_eq_left hs] at hm
    linarith
  · rw [min_eq_right hs] at hm
    change seamHeight ((t : ℝ) / 4) s ≤ 1 / 2 at hg
    rw [hm, seamHeight_of_ge (div_nonneg s.2.1 (by norm_num))] at hg
    have h1 : (1 / 2 + (0 : ℝ)) / (1 / 2 - 0) = 1 := by norm_num
    rw [h1] at hg
    linarith [s.2.1]

theorem exists_seam (t u r : I) (hlev : max (1 - (u : ℝ)) (1 / 2 - (r : ℝ)) = (t : ℝ) / 4) :
    ∃ s : I, seamG (t, s) = r ∧ seamU (t, s) = u ∧ (r = 1 → s = 1) := by
  have h := quarter_mem t
  have hv : 1 - (u : ℝ) ≤ (t : ℝ) / 4 := hlev ▸ le_max_left _ _
  have hr : 1 / 2 - (r : ℝ) ≤ (t : ℝ) / 4 := hlev ▸ le_max_right _ _
  rcases hv.lt_or_eq with hv' | hv'
  · have hr' : 1 / 2 - (r : ℝ) = (t : ℝ) / 4 := by
      rcases max_choice (1 - (u : ℝ)) (1 / 2 - (r : ℝ)) with e | e
      · linarith
      · linarith
    let s : I := ⟨2 * (1 - (u : ℝ)), by linarith [u.2.2], by linarith [h.2]⟩
    have hs : (s : ℝ) / 2 = 1 - (u : ℝ) := by
      change 2 * (1 - (u : ℝ)) / 2 = _
      ring
    refine ⟨s, Subtype.ext ?_, Subtype.ext ?_, fun e => ?_⟩
    · change seamHeight ((t : ℝ) / 4) s = r
      rw [seamHeight_of_le (by linarith)]
      linarith
    · change 1 - min ((s : ℝ) / 2) ((t : ℝ) / 4) = u
      rw [hs, min_eq_left hv'.le, sub_sub_cancel]
    · have : (r : ℝ) = 1 := congrArg Subtype.val e
      linarith [h.1]
  · have hd : (0 : ℝ) < 1 / 2 + (t : ℝ) / 4 := by linarith
    have hd' : (0 : ℝ) < 1 / 2 - (t : ℝ) / 4 := by linarith
    let e : ℝ := ((r : ℝ) - (1 / 2 - (t : ℝ) / 4)) * ((1 / 2 - (t : ℝ) / 4) / (1 / 2 + (t : ℝ) / 4))
    have he0 : 0 ≤ e := mul_nonneg (by linarith) (div_nonneg hd'.le hd.le)
    have he1 : e ≤ 1 / 2 - (t : ℝ) / 4 := by
      have h1 : (r : ℝ) - (1 / 2 - (t : ℝ) / 4) ≤ 1 / 2 + (t : ℝ) / 4 := by linarith [r.2.2]
      calc e ≤ (1 / 2 + (t : ℝ) / 4) * ((1 / 2 - (t : ℝ) / 4) / (1 / 2 + (t : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_right h1 (div_nonneg hd'.le hd.le)
        _ = 1 / 2 - (t : ℝ) / 4 := mul_div_cancel₀ _ hd.ne'
    let s : I := ⟨2 * ((t : ℝ) / 4 + e), by linarith, by linarith⟩
    have hs : (s : ℝ) / 2 = (t : ℝ) / 4 + e := by
      change 2 * ((t : ℝ) / 4 + e) / 2 = _
      ring
    refine ⟨s, Subtype.ext ?_, Subtype.ext ?_, fun er => Subtype.ext ?_⟩
    · change seamHeight ((t : ℝ) / 4) s = r
      rw [seamHeight_of_ge (by linarith), hs, add_sub_cancel_left]
      have : e * ((1 / 2 + (t : ℝ) / 4) / (1 / 2 - (t : ℝ) / 4)) =
          (r : ℝ) - (1 / 2 - (t : ℝ) / 4) := by
        have hc : (1 / 2 - (t : ℝ) / 4) / (1 / 2 + (t : ℝ) / 4) *
            ((1 / 2 + (t : ℝ) / 4) / (1 / 2 - (t : ℝ) / 4)) = 1 := by
          rw [div_mul_div_comm, mul_comm, div_self (mul_ne_zero hd.ne' hd'.ne')]
        rw [mul_assoc, hc, mul_one]
      linarith
    · change 1 - min ((s : ℝ) / 2) ((t : ℝ) / 4) = u
      rw [min_eq_right (by linarith)]
      linarith
    · have h1 : (r : ℝ) = 1 := congrArg Subtype.val er
      have : e = 1 / 2 - (t : ℝ) / 4 := by
        simp only [e, h1]
        have h2 : (1 : ℝ) - (1 / 2 - (t : ℝ) / 4) = 1 / 2 + (t : ℝ) / 4 := by ring
        rw [h2, mul_div_cancel₀ _ hd.ne']
      change 2 * ((t : ℝ) / 4 + e) = 1
      linarith

variable {A : Type} [TopologicalSpace A] [CompactSpace A]

def halfSeam (T : Sheet A) : C(I × T.N, T.M × I) :=
  ⟨fun p => (T.glue (T.reparam seamG seamG_one p), seamU (p.1, T.height p.2)),
    (T.glue.continuous.comp (T.reparam seamG seamG_one).continuous).prodMk
      (seamU.continuous.comp (continuous_fst.prodMk (T.height.continuous.comp continuous_snd)))⟩

theorem level_halfSeam (T : Sheet A) (t : I) (p : T.N) :
    T.level (halfSeam T (t, p)).1 = seamG (t, T.height p) :=
  (T.level_glue _).trans (T.height_reparam seamG seamG_one t p)

theorem halfSeam_injective (T : Sheet A) (t : I) {p q : T.N}
    (e : halfSeam T (t, p) = halfSeam T (t, q)) : p = q := by
  have hg : seamG (t, T.height p) = seamG (t, T.height q) := by
    rw [← level_halfSeam, ← level_halfSeam, e]
  have hh : T.height p = T.height q := seam_injective hg (congrArg Prod.snd e)
  refine T.reparam_injective seamG seamG_one t
    (T.glue_injective_of_height_ne (fun h0 => ?_) (congrArg Prod.fst e)) hh
  rw [T.height_reparam] at h0
  have h1 := seamG_ge t (T.height p)
  rw [h0] at h1
  change (1 / 4 : ℝ) ≤ 0 at h1
  linarith

theorem exists_halfSeam (T : Sheet A) (t : I) (x : T.M) (u : I)
    (hlev : max (1 - (u : ℝ)) (1 / 2 - (T.level x : ℝ)) = (t : ℝ) / 4) :
    ∃ p, halfSeam T (t, p) = (x, u) := by
  obtain ⟨q, rfl⟩ := T.surjective_glue x
  rw [T.level_glue] at hlev
  obtain ⟨s, hg, hu, h1⟩ := exists_seam t u (T.height q) hlev
  obtain ⟨p, hp, he⟩ := T.exists_reparam_eq seamG seamG_one t hg h1
  refine ⟨p, Prod.ext (congrArg T.glue he) ?_⟩
  change seamU (t, T.height p) = u
  rw [hp, hu]

structure Seam (S S' : Sheet A) where
  P : Type
  [topology : TopologicalSpace P]
  [compact : CompactSpace P]
  [hausdorff : T2Space P]
  i : C(S.N, P)
  i' : C(S'.N, P)
  cover : ∀ z, (∃ p, i p = z) ∨ ∃ q, i' q = z
  injective_i : Injective i
  injective_i' : Injective i'
  eq_iff : ∀ p q, i p = i' q ↔ ∃ a, p = S.collar (a, 0) ∧ q = S'.collar (a, 0)

attribute [instance] Seam.topology Seam.compact Seam.hausdorff

variable {S S' : Sheet A} (h : Matched S S') (Q : Seam S S')

def seamCover : C((I × S.N) ⊕ (I × S'.N), I × Q.P) :=
  ⟨Sum.elim (Prod.map id Q.i) (Prod.map id Q.i'),
    (continuous_id.prodMap Q.i.continuous).sumElim (continuous_id.prodMap Q.i'.continuous)⟩

omit [CompactSpace A] in
theorem isQuotientMap_seamCover : IsQuotientMap (seamCover Q) := by
  refine (seamCover Q).continuous.isClosedMap.isQuotientMap (seamCover Q).continuous fun z => ?_
  rcases Q.cover z.2 with ⟨p, hp⟩ | ⟨p, hp⟩
  · exact ⟨Sum.inl (z.1, p), Prod.ext rfl hp⟩
  · exact ⟨Sum.inr (z.1, p), Prod.ext rfl hp⟩

def seamRaw : C((I × S.N) ⊕ (I × S'.N), Space h) :=
  ⟨Sum.elim ((in0 h).comp (halfSeam S)) ((in1 h).comp (halfSeam S')),
    ((in0 h).comp (halfSeam S)).continuous.sumElim ((in1 h).comp (halfSeam S')).continuous⟩

theorem seam_glued (t : I) (a : A) :
    in0 h (halfSeam S (t, S.collar (a, 0))) = in1 h (halfSeam S' (t, S'.collar (a, 0))) := by
  have hg : (seamG (t, 0) : ℝ) ≤ 1 / 2 := by
    rw [seamG_zero]
    linarith [(quarter_mem t).1]
  have key (T : Sheet A) : halfSeam T (t, T.collar (a, 0)) = (T.lam (a, seamG (t, 0)), 1) := by
    refine Prod.ext ?_ ?_
    · exact congrArg T.glue (T.reparam_collar seamG seamG_one t a 0)
    · change seamU (t, T.height (T.collar (a, 0))) = 1
      rw [T.height_collar, seamU_zero]
  exact (in0_eq_in1 h _ _).mpr ⟨(a, seamG (t, 0)), hg, key S, key S'⟩

theorem factors_seam : FactorsThrough (seamRaw h) (seamCover Q) := by
  have cross (t t' : I) (p : S.N) (q : S'.N) (e : (t, Q.i p) = (t', Q.i' q)) :
      in0 h (halfSeam S (t, p)) = in1 h (halfSeam S' (t', q)) := by
    obtain ⟨rfl, e⟩ := Prod.ext_iff.mp e
    obtain ⟨a, rfl, rfl⟩ := (Q.eq_iff p q).mp e
    exact seam_glued h t a
  rintro (⟨t, p⟩ | ⟨t, p⟩) (⟨t', q⟩ | ⟨t', q⟩) e
  · obtain ⟨rfl, e⟩ := Prod.ext_iff.mp (show (t, Q.i p) = (t', Q.i q) from e)
    rw [Q.injective_i e]
  · exact cross t t' p q e
  · exact (cross t' t q p e.symm).symm
  · obtain ⟨rfl, e⟩ := Prod.ext_iff.mp (show (t, Q.i' p) = (t', Q.i' q) from e)
    rw [Q.injective_i' e]

def seamCollar : C(I × Q.P, Space h) :=
  (isQuotientMap_seamCover Q).lift _ (factors_seam h Q)

theorem seamCollar_i (t : I) (p : S.N) : seamCollar h Q (t, Q.i p) = in0 h (halfSeam S (t, p)) :=
  DFunLike.congr_fun ((isQuotientMap_seamCover Q).lift_comp _ (factors_seam h Q)) (Sum.inl (t, p))

theorem seamCollar_i' (t : I) (p : S'.N) :
    seamCollar h Q (t, Q.i' p) = in1 h (halfSeam S' (t, p)) :=
  DFunLike.congr_fun ((isQuotientMap_seamCover Q).lift_comp _ (factors_seam h Q)) (Sum.inr (t, p))

theorem lev_seamCollar (t : I) (z : Q.P) : lev h (seamCollar h Q (t, z)) = (t : ℝ) / 4 := by
  rcases Q.cover z with ⟨p, rfl⟩ | ⟨p, rfl⟩
  · rw [seamCollar_i]
    change max (1 - (seamU (t, S.height p) : ℝ)) (1 / 2 - (S.level (halfSeam S (t, p)).1 : ℝ)) = _
    rw [level_halfSeam]
    exact seam_level _ _
  · rw [seamCollar_i']
    change max (1 - (seamU (t, S'.height p) : ℝ)) (1 / 2 - (S'.level (halfSeam S' (t, p)).1 : ℝ)) = _
    rw [level_halfSeam]
    exact seam_level _ _

theorem seam_cross (t : I) (p : S.N) (q : S'.N)
    (e : in0 h (halfSeam S (t, p)) = in1 h (halfSeam S' (t, q))) : Q.i p = Q.i' q := by
  obtain ⟨c, hc, h1, h2⟩ := (in0_eq_in1 h _ _).mp e
  have key (T : Sheet A) (p : T.N) (hp : halfSeam T (t, p) = (T.lam c, 1)) :
      p = T.collar (c.1, 0) := by
    have hg : seamG (t, T.height p) = c.2 := by
      rw [← level_halfSeam, hp]
      exact T.level_lam c
    have h0 : T.height p = 0 := seam_eq_zero (hg ▸ hc) (congrArg Prod.snd hp)
    obtain ⟨b, hb⟩ := T.eq_collar_of_height_lt (x := p) (h0 ▸ zero_lt_one)
    rw [h0] at hb
    have hl : T.lam (b, seamG (t, 0)) = T.lam c := by
      refine Eq.trans ?_ (congrArg Prod.fst hp)
      rw [← hb]
      exact congrArg T.glue (T.reparam_collar seamG seamG_one t b 0).symm
    rcases T.lam_eq hl with he | ⟨hz, -⟩
    · rw [← hb]
      exact congrArg (fun a => T.collar (a, 0)) (Prod.ext_iff.mp he).1
    · have h1 := seamG_ge t 0
      rw [hz] at h1
      change (1 / 4 : ℝ) ≤ 0 at h1
      linarith
  exact (Q.eq_iff p q).mpr ⟨c.1, key S p h1, key S' q h2⟩

theorem seamCollar_injective : Injective (seamCollar h Q) := by
  rintro ⟨t, z⟩ ⟨t', z'⟩ e
  have ht : t = t' := by
    have := congrArg (lev h) e
    rw [lev_seamCollar, lev_seamCollar] at this
    exact Subtype.ext (by linarith)
  subst ht
  refine Prod.ext rfl ?_
  change z = z'
  rcases Q.cover z with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;> rcases Q.cover z' with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · rw [seamCollar_i, seamCollar_i] at e
    rw [halfSeam_injective S t (in0_injective h e)]
  · rw [seamCollar_i, seamCollar_i'] at e
    exact seam_cross h Q t p q e
  · rw [seamCollar_i', seamCollar_i] at e
    exact (seam_cross h Q t q p e.symm).symm
  · rw [seamCollar_i', seamCollar_i'] at e
    rw [halfSeam_injective S' t (in1_injective h e)]

theorem exists_seamCollar (t : I) (w : Space h) (hw : lev h w = (t : ℝ) / 4) :
    ∃ z, seamCollar h Q (t, z) = w := by
  rcases mem_range_in h w with ⟨⟨x, u⟩, rfl⟩ | ⟨⟨x, u⟩, rfl⟩
  · obtain ⟨p, hp⟩ := exists_halfSeam S t x u hw
    exact ⟨Q.i p, by rw [seamCollar_i, hp]⟩
  · obtain ⟨p, hp⟩ := exists_halfSeam S' t x u hw
    exact ⟨Q.i' p, by rw [seamCollar_i', hp]⟩

end Novikov.CollarPinch
