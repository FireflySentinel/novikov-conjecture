module

public import Novikov.SmoothStructure.Handle.Engulfing
public import Novikov.SmoothStructure.Handle.Quotient
public import Novikov.SmoothStructure.Handle.Inverse

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.EndCobordism

open DiffStructure Engulfing

variable {q : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace q) M]
  [IsManifold (manifoldModel q) ∞ M]

abbrev lineModel (q : ℕ) := (manifoldModel q).prod 𝓘(ℝ, ℝ)

abbrev stdLine (q : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace q) M]
    [IsManifold (manifoldModel q) ∞ M] : DiffStructure (lineModel q) (M × ℝ) :=
  ofChartedSpace _ _

abbrev stdTotal (q : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace q) M]
    [IsManifold (manifoldModel q) ∞ M] :
    DiffStructure (totalModel q) ((M × ℝ) × unitInterval) :=
  (stdLine q M).prod interval

def edge (q : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace q) M] :
    Set ((M × ℝ) × unitInterval) :=
  ((manifoldModel q).boundary M ×ˢ univ) ×ˢ univ ∪ univ ×ˢ {0}

omit [IsManifold (manifoldModel q) ∞ M] in
theorem mem_edge_shift {z : (M × ℝ) × unitInterval} (t : ℝ) (h : z ∈ edge q M) :
    ((z.1.1, t), z.2) ∈ edge q M := by
  rcases h with h | h
  · exact Or.inl ⟨⟨h.1.1, mem_univ _⟩, mem_univ _⟩
  · exact Or.inr ⟨mem_univ _, h.2⟩

theorem stdTotal_eq :
    stdTotal q M = ofChartedSpace (totalModel q) ((M × ℝ) × unitInterval) := by
  refine eq_of_forall_mem_common _ _ fun x => ?_
  refine ⟨(chartAt (ModelProd (ManifoldHalfSpace q) ℝ) x.1).prod
    (chartAt (EuclideanHalfSpace 1) x.2), ?_, ?_, ?_⟩
  · exact prod_mem_atlas _ _ (IsManifold.chart_mem_maximalAtlas x.1)
      (IsManifold.chart_mem_maximalAtlas x.2)
  · exact IsManifold.chart_mem_maximalAtlas x
  · exact ⟨mem_chart_source _ x.1, mem_chart_source _ x.2⟩

theorem smooth_stdTotal {f : (M × ℝ) × unitInterval → (M × ℝ) × unitInterval}
    (h : ContMDiff (totalModel q) (totalModel q) ∞ f) :
    (stdTotal q M).Smooth (stdTotal q M) f := by
  rw [stdTotal_eq]
  exact smooth_ofChartedSpace h

structure Move
    (Θ : DiffStructure (totalModel q) ((M × ℝ) × unitInterval)) extends
    ((M × ℝ) × unitInterval) ≃ₜ ((M × ℝ) × unitInterval) where
  smooth : Θ.Smooth Θ toHomeomorph
  smooth_symm : Θ.Smooth Θ toHomeomorph.symm
  shift : ℝ ≃ₜ ℝ
  map_edge : ∀ z ∈ edge q M, toHomeomorph z = ((z.1.1, shift z.1.2), z.2)

namespace Move

variable {Θ : DiffStructure (totalModel q) ((M × ℝ) × unitInterval)}

omit [IsManifold (manifoldModel q) ∞ M] in
theorem symm_edge (f : Move Θ) {z : (M × ℝ) × unitInterval} (h : z ∈ edge q M) :
    f.toHomeomorph.symm z = ((z.1.1, f.shift.symm z.1.2), z.2) := by
  refine f.toHomeomorph.injective ?_
  rw [f.toHomeomorph.apply_symm_apply, f.map_edge _ (mem_edge_shift _ h)]
  simp

def refl (Θ : DiffStructure (totalModel q) ((M × ℝ) × unitInterval)) : Move Θ where
  toHomeomorph := Homeomorph.refl _
  smooth := Θ.smooth_id_self
  smooth_symm := Θ.smooth_id_self
  shift := Homeomorph.refl ℝ
  map_edge _ _ := rfl

def symm (f : Move Θ) : Move Θ where
  toHomeomorph := f.toHomeomorph.symm
  smooth := f.smooth_symm
  smooth_symm := f.smooth
  shift := f.shift.symm
  map_edge _ h := f.symm_edge h

def trans (f g : Move Θ) : Move Θ where
  toHomeomorph := f.toHomeomorph.trans g.toHomeomorph
  smooth := g.smooth.comp f.smooth
  smooth_symm := f.smooth_symm.comp g.smooth_symm
  shift := f.shift.trans g.shift
  map_edge z h := by
    change g.toHomeomorph (f.toHomeomorph z) = _
    rw [f.map_edge z h, g.map_edge _ (mem_edge_shift _ h)]
    rfl

def Bounded (f : Move Θ) : Prop :=
  ∃ R : ℝ, ∀ z, R ≤ |z.1.2| → f.toHomeomorph z = z

omit [IsManifold (manifoldModel q) ∞ M] in
theorem bounded_symm {f : Move Θ} (h : f.Bounded) : f.symm.Bounded := by
  obtain ⟨R, hR⟩ := h
  refine ⟨R, fun z hz => ?_⟩
  change f.toHomeomorph.symm z = z
  conv_lhs => rw [← hR z hz]
  exact f.toHomeomorph.symm_apply_apply z

omit [IsManifold (manifoldModel q) ∞ M] in
theorem bounded_trans {f g : Move Θ} (hf : f.Bounded) (hg : g.Bounded) : (f.trans g).Bounded := by
  obtain ⟨R, hR⟩ := hf
  obtain ⟨S, hS⟩ := hg
  refine ⟨max R S, fun z hz => ?_⟩
  change g.toHomeomorph (f.toHomeomorph z) = z
  rw [hR z ((le_max_left _ _).trans hz), hS z ((le_max_right _ _).trans hz)]

end Move

theorem exists_deriv_smoothTransition_le :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ u, |deriv Real.smoothTransition u| ≤ D := by
  have s : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have c : Continuous (deriv Real.smoothTransition) := s.continuous_deriv (by simp)
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    c.continuousOn
  refine ⟨max D 0, le_max_right _ _, fun u => ?_⟩
  by_cases h : u ∈ Icc (0 : ℝ) 1
  · exact (hD u h).trans (le_max_left _ _)
  have : deriv Real.smoothTransition u = 0 := by
    rcases not_and_or.1 h with h | h
    · have e : Real.smoothTransition =ᶠ[𝓝 u] fun _ => 0 := by
        filter_upwards [eventually_lt_nhds (not_le.1 h)] with v hv
        exact Real.smoothTransition.zero_of_nonpos hv.le
      rw [e.deriv_eq, deriv_const]
    · have e : Real.smoothTransition =ᶠ[𝓝 u] fun _ => 1 := by
        filter_upwards [eventually_gt_nhds (not_le.1 h)] with v hv
        exact Real.smoothTransition.one_of_one_le hv.le
      rw [e.deriv_eq, deriv_const]
  rw [this, abs_zero]
  exact le_max_right _ _

theorem exists_bump_line (c L : ℝ) (hL : 0 ≤ L) :
    ∃ (β : ℝ → ℝ) (R : ℝ), ContDiff ℝ ∞ β ∧ β c = L ∧ (∀ t, 0 ≤ β t) ∧
      (∀ t, R ≤ |t| → β t = 0) ∧ ∀ t, |deriv β t| ≤ 1 / 4 := by
  obtain ⟨D, hD0, hD⟩ := exists_deriv_smoothTransition_le
  set K : ℝ := 8 * L * D + 1 with hK
  have K0 : 0 < K := by positivity
  set ρ := Real.smoothTransition with hρ
  set β : ℝ → ℝ := fun t => L * (ρ ((t - c) / K + 2) * ρ (2 - (t - c) / K)) with hβ
  have ρs : ContDiff ℝ ∞ ρ := Real.smoothTransition.contDiff
  have a1 : ContDiff ℝ ∞ fun t : ℝ => (t - c) / K + 2 :=
    ((contDiff_id.sub contDiff_const).div_const K).add contDiff_const
  have a2 : ContDiff ℝ ∞ fun t : ℝ => 2 - (t - c) / K :=
    contDiff_const.sub ((contDiff_id.sub contDiff_const).div_const K)
  refine ⟨β, |c| + 2 * K, contDiff_const.mul ((ρs.comp a1).mul (ρs.comp a2)), ?_, ?_, ?_, ?_⟩
  · change L * (ρ ((c - c) / K + 2) * ρ (2 - (c - c) / K)) = L
    have h2 : ρ 2 = 1 := Real.smoothTransition.one_of_one_le (by norm_num)
    rw [sub_self, zero_div, zero_add, sub_zero, h2, one_mul, mul_one]
  · exact fun t => mul_nonneg hL
      (mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _))
  · intro t ht
    have h : 2 * K ≤ |t - c| := by
      have := abs_sub_abs_le_abs_sub t c
      linarith
    rcases le_abs.1 h with h | h
    · have : 2 - (t - c) / K ≤ 0 := by
        have := (le_div_iff₀ K0).2 h
        linarith
      simp only [hβ, hρ, Real.smoothTransition.zero_of_nonpos this, mul_zero]
    · have : (t - c) / K + 2 ≤ 0 := by
        have : (t - c) / K ≤ -2 := (div_le_iff₀ K0).2 (by linarith)
        linarith
      simp only [hβ, hρ, Real.smoothTransition.zero_of_nonpos this, zero_mul, mul_zero]
  · intro t
    have d1 : HasDerivAt (fun t : ℝ => (t - c) / K + 2) (1 / K) t :=
      (((hasDerivAt_id t).sub_const c).div_const K).add_const 2
    have d2 : HasDerivAt (fun t : ℝ => 2 - (t - c) / K) (-(1 / K)) t :=
      (((hasDerivAt_id t).sub_const c).div_const K).const_sub 2
    have dρ : ∀ u, HasDerivAt ρ (deriv ρ u) u := fun u =>
      (ρs.differentiable (by simp) u).hasDerivAt
    have d := (((dρ _).comp t d1).mul ((dρ _).comp t d2)).const_mul L
    have e : deriv β t = _ := d.deriv
    rw [e]
    simp only [comp_apply]
    set x := ρ ((t - c) / K + 2)
    set y := ρ (2 - (t - c) / K)
    set x' := deriv ρ ((t - c) / K + 2)
    set y' := deriv ρ (2 - (t - c) / K)
    have hx : |x| ≤ 1 := abs_le.2
      ⟨by linarith [Real.smoothTransition.nonneg ((t - c) / K + 2)],
        Real.smoothTransition.le_one _⟩
    have hy : |y| ≤ 1 := abs_le.2
      ⟨by linarith [Real.smoothTransition.nonneg (2 - (t - c) / K)],
        Real.smoothTransition.le_one _⟩
    have h1 : |x' * (1 / K) * y| ≤ D * (1 / K) := by
      rw [abs_mul, abs_mul, abs_of_pos (one_div_pos.2 K0)]
      calc |x'| * (1 / K) * |y| ≤ D * (1 / K) * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_right (hD _) (one_div_pos.2 K0).le) hy
              (abs_nonneg _) (mul_nonneg hD0 (one_div_pos.2 K0).le)
        _ = D * (1 / K) := mul_one _
    have h2 : |x * (y' * -(1 / K))| ≤ D * (1 / K) := by
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos (one_div_pos.2 K0)]
      calc |x| * (|y'| * (1 / K)) ≤ 1 * (D * (1 / K)) :=
            mul_le_mul hx (mul_le_mul_of_nonneg_right (hD _) (one_div_pos.2 K0).le)
              (mul_nonneg (abs_nonneg _) (one_div_pos.2 K0).le) zero_le_one
        _ = D * (1 / K) := one_mul _
    rw [abs_mul, abs_of_nonneg hL]
    calc L * |x' * (1 / K) * y + x * (y' * -(1 / K))| ≤ L * (D * (1 / K) + D * (1 / K)) :=
          mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2)) hL
      _ = 2 * L * D / K := by ring
      _ ≤ 1 / 4 := by
        rw [div_le_iff₀ K0, hK]
        linarith

theorem exists_inverse_shift {β : ℝ → ℝ} {R : ℝ} (hβ : ContDiff ℝ ∞ β)
    (h0 : ∀ t, R ≤ |t| → β t = 0) (hd : ∀ t, |deriv β t| ≤ 1 / 4) :
    ∃ h : ℝ × ℝ → ℝ, ContDiffOn ℝ ∞ h (Ioo (-1) 2 ×ˢ univ) ∧
      ∀ c ∈ Ioo (-1 : ℝ) 2, ∀ t, h (c, t + c * β t) = t ∧ h (c, t) + c * β (h (c, t)) = t := by
  have dβ : ∀ t, HasDerivAt β (deriv β t) t := fun t => (hβ.differentiable (by simp) t).hasDerivAt
  have pos : ∀ c ∈ Ioo (-1 : ℝ) 2, ∀ t, 0 < 1 + c * deriv β t := by
    intro c hc t
    have h1 : |c * deriv β t| ≤ 2 * (1 / 4) := by
      rw [abs_mul]
      exact mul_le_mul (abs_le.2 ⟨by linarith [hc.1], hc.2.le⟩) (hd t) (abs_nonneg _)
        (by norm_num)
    have := (abs_le.1 h1).1
    linarith
  have mono : ∀ c ∈ Ioo (-1 : ℝ) 2, StrictMono fun t => t + c * β t := fun c hc =>
    strictMono_of_hasDerivAt_pos (fun t => (hasDerivAt_id t).add ((dβ t).const_mul c)) (pos c hc)
  have surj : ∀ c : ℝ, Surjective fun t => t + c * β t := by
    intro c
    have cont : Continuous fun t => t + c * β t :=
      continuous_id.add (continuous_const.mul hβ.continuous)
    refine cont.surjective ?_ ?_
    · refine tendsto_id.congr' ?_
      filter_upwards [eventually_ge_atTop R] with t ht
      rw [h0 t (ht.trans (le_abs_self t)), mul_zero, add_zero]
      rfl
    · refine tendsto_id.congr' ?_
      filter_upwards [eventually_le_atBot (-R)] with t ht
      rw [h0 t ((le_neg_of_le_neg ht).trans (neg_le_abs t)), mul_zero, add_zero]
      rfl
  choose g hg using surj
  have left : ∀ c ∈ Ioo (-1 : ℝ) 2, ∀ t, g c (t + c * β t) = t := fun c hc t =>
    (mono c hc).injective (hg c _)
  refine ⟨fun p => g p.1 p.2, ?_, fun c hc t => ⟨left c hc t, hg c t⟩⟩
  set F : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, p.2 + p.1 * β p.2) with hF
  set G : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, g p.1 p.2) with hG
  set S : Set (ℝ × ℝ) := Ioo (-1) 2 ×ˢ univ with hS
  have So : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have Fs : ContDiff ℝ ∞ F :=
    contDiff_fst.prodMk (contDiff_snd.add (contDiff_fst.mul (hβ.comp contDiff_snd)))
  have Gc : ContinuousOn G S := by
    refine continuousOn_fst.prodMk ?_
    rintro ⟨c, s⟩ ⟨hc, -⟩
    refine ContinuousAt.continuousWithinAt ?_
    have cont : ∀ t, Continuous fun c' : ℝ => t + c' * β t := fun t =>
      continuous_const.add (continuous_id.mul continuous_const)
    refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
    · have h1 : a + c * β a < s := by
        have := mono c hc ha
        simp only [hg c s] at this
        exact this
      have e : ∀ᶠ p : ℝ × ℝ in 𝓝 (c, s), a + p.1 * β a < p.2 :=
        (isOpen_lt ((cont a).comp continuous_fst) continuous_snd).mem_nhds h1
      have e2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (c, s), p.1 ∈ Ioo (-1 : ℝ) 2 :=
        continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hc)
      filter_upwards [e, e2] with p h2 h3
      exact (mono p.1 h3).lt_iff_lt.1 (by simpa only [hg p.1 p.2] using h2)
    · have h1 : s < a + c * β a := by
        have := mono c hc ha
        simp only [hg c s] at this
        exact this
      have e : ∀ᶠ p : ℝ × ℝ in 𝓝 (c, s), p.2 < a + p.1 * β a :=
        (isOpen_lt continuous_snd ((cont a).comp continuous_fst)).mem_nhds h1
      have e2 : ∀ᶠ p : ℝ × ℝ in 𝓝 (c, s), p.1 ∈ Ioo (-1 : ℝ) 2 :=
        continuous_fst.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hc)
      filter_upwards [e, e2] with p h2 h3
      exact (mono p.1 h3).lt_iff_lt.1 (by simpa only [hg p.1 p.2] using h2)
  have Gsm : ContDiffOn ℝ ∞ G S := by
    refine contDiffOn_of_rightInverse (f := F) So.uniqueDiffOn So.uniqueDiffOn Fs.contDiffOn Gc
      (fun p hp => ⟨hp.1, mem_univ _⟩) (fun p _ => Prod.ext rfl (hg p.1 p.2)) fun p hp => ?_
    set w := G p with hw
    have wS : w ∈ S := ⟨hp.1, mem_univ _⟩
    set a : ℝ := β w.2 with ha
    set b : ℝ := 1 + w.1 * deriv β w.2 with hb
    have b0 : b ≠ 0 := (pos w.1 wS.1 w.2).ne'
    let L : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
      LinearEquiv.toContinuousLinearEquiv
        { toFun := fun v => (v.1, a * v.1 + b * v.2)
          invFun := fun v => (v.1, (v.2 - a * v.1) / b)
          map_add' := fun u v => by
            ext
            · rfl
            · change a * (u.1 + v.1) + b * (u.2 + v.2) = _
              change _ = (a * u.1 + b * u.2) + (a * v.1 + b * v.2)
              ring
          map_smul' := fun r v => by
            ext
            · rfl
            · change a * (r * v.1) + b * (r * v.2) = r * (a * v.1 + b * v.2)
              ring
          left_inv := fun v => by
            ext
            · rfl
            · change (a * v.1 + b * v.2 - a * v.1) / b = v.2
              rw [add_sub_cancel_left, mul_div_cancel_left₀ _ b0]
          right_inv := fun v => by
            ext
            · rfl
            · change a * v.1 + b * ((v.2 - a * v.1) / b) = v.2
              rw [mul_div_cancel₀ _ b0, add_sub_cancel] }
    refine ⟨L, ?_⟩
    rw [fderivWithin_of_isOpen So wS]
    have d1 : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) w :=
      hasFDerivAt_fst
    have d2 : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) w :=
      hasFDerivAt_snd
    have d3 := (dβ w.2).hasFDerivAt.comp w d2
    have d := d1.prodMk (d2.add (d1.mul d3))
    refine (d.fderiv).trans (ContinuousLinearMap.ext fun v => Prod.ext rfl ?_)
    change v.2 + (w.1 * (v.2 * deriv β w.2) + β w.2 * v.1) = a * v.1 + b * v.2
    rw [ha, hb]
    ring
  exact (contDiff_snd.comp_contDiffOn Gsm)

variable [T2Space M] [SecondCountableTopology M] [CompactSpace M]

theorem exists_move_pushing (hq : 4 ≤ q) (σ : DiffStructure (lineModel q) (M × ℝ))
    (Γ : (stdLine q M).Concordance σ)
    (hΓ : Γ.total.AgreeNear (stdTotal q M) (edge q M)) (a b : ℝ) :
    ∃ f : Move Γ.total, f.Bounded ∧ ∀ z, z.1.2 ≤ b → (f.toHomeomorph.symm z).1.2 < a := by
  rcases lt_or_ge b a with hab | hab
  · exact ⟨Move.refl _, ⟨0, fun _ _ => rfl⟩, fun z hz => hz.trans_lt hab⟩
  rcases isEmpty_or_nonempty M with he | _
  · exact ⟨Move.refl _, ⟨0, fun _ _ => rfl⟩, fun z _ => (he.false z.1.1).elim⟩
  obtain ⟨U, hEU, hU⟩ := hΓ
  have toStd : Γ.total.SmoothOn (stdTotal q M) id U := smoothOn_id_of_restrict_eq hU
  have ofStd : (stdTotal q M).SmoothOn Γ.total id U := smoothOn_id_of_restrict_eq hU.symm
  obtain ⟨β, R, βs, βc, β0, βR, βd⟩ := exists_bump_line (a - 1) (b - a + 2) (by linarith)
  obtain ⟨h, hs, hh⟩ := exists_inverse_shift βs βR βd
  set E' : Set (M × unitInterval) :=
    (manifoldModel q).boundary M ×ˢ univ ∪ univ ×ˢ {0} with hE'
  have E'c : IsClosed E' :=
    (((manifoldModel q).isClosed_boundary (M := M) (n := ∞) (by simp)).prod isClosed_univ).union
      (isClosed_univ.prod isClosed_singleton)
  set O : Set (M × unitInterval) := {w | ∀ t ∈ Icc (-R) R, ((w.1, t), w.2) ∈ U} with hO
  have Oo : IsOpen O := by
    refine isOpen_iff_mem_nhds.2 fun w hw => ?_
    have c : Continuous fun p : (M × unitInterval) × ℝ => (((p.1.1, p.2), p.1.2) :
        (M × ℝ) × unitInterval) := by fun_prop
    exact isCompact_Icc.eventually_forall_of_forall_eventually fun t ht =>
      (c.tendsto (w, t)).eventually (U.isOpen.mem_nhds (hw t ht))
  have E'O : E' ⊆ O := by
    rintro w hw t -
    refine hEU ?_
    rcases hw with hw | hw
    · exact Or.inl ⟨⟨hw.1, mem_univ _⟩, mem_univ _⟩
    · exact Or.inr ⟨mem_univ _, hw.2⟩
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space {v : EuclideanSpace ℝ (Fin 1) // 0 ≤ v 0})
  have : LocallyCompactSpace (ManifoldHalfSpace q) := (manifoldModel q).locallyCompactSpace
  have : SecondCountableTopology (ManifoldHalfSpace q) :=
    (manifoldModel q).secondCountableTopology
  have : SecondCountableTopology (EuclideanHalfSpace 1) := (𝓡∂ 1).secondCountableTopology
  obtain ⟨χ, χ0, χ1, χ01⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    ((manifoldModel q).prod (𝓡∂ 1)) (n := ⊤) Oo.isClosed_compl E'c
    (disjoint_compl_left_iff_subset.2 E'O)
  have χc : Continuous χ := χ.contMDiff.continuous
  set W1 : Set (M × unitInterval) := interior {w | χ w = 1} with hW1
  have E'W1 : E' ⊆ W1 := subset_interior_iff_mem_nhdsSet.2 χ1
  set K : Set ((M × ℝ) × unitInterval) :=
    (fun p : (M × unitInterval) × ℝ => ((p.1.1, p.2), p.1.2)) '' (tsupport χ ×ˢ Icc (-R) R) with hK
  have Kc : IsCompact K := by
    refine (((isClosed_tsupport χ).isCompact).prod isCompact_Icc).image (by fun_prop)
  have KU : K ⊆ U := by
    rintro _ ⟨⟨w, t⟩, ⟨hw, ht⟩, rfl⟩
    have z : Disjoint (tsupport χ) Oᶜ := by
      refine disjoint_left.2 fun w hw hO => ?_
      have : {w | χ w = 0} ∈ 𝓝 w := (mem_nhdsSet_iff_forall.1 χ0) w hO
      exact (notMem_tsupport_iff_eventuallyEq.2 this) hw
    have : w ∈ O := by_contra fun h => disjoint_left.1 z hw h
    exact this t ht
  have χmem : ∀ w, χ w ∈ Ioo (-1 : ℝ) 2 := fun w =>
    ⟨by linarith [(χ01 w).1], by linarith [(χ01 w).2]⟩
  set g : (M × ℝ) × unitInterval → (M × ℝ) × unitInterval :=
    fun z => ((z.1.1, z.1.2 + χ (z.1.1, z.2) * β z.1.2), z.2) with hg
  set gi : (M × ℝ) × unitInterval → (M × ℝ) × unitInterval :=
    fun z => ((z.1.1, h (χ (z.1.1, z.2), z.1.2)), z.2) with hgi
  have pr : ContMDiff (totalModel q) ((manifoldModel q).prod (𝓡∂ 1)) ∞
      fun z : (M × ℝ) × unitInterval => (z.1.1, z.2) :=
    (contMDiff_fst.comp contMDiff_fst).prodMk contMDiff_snd
  have pt : ContMDiff (totalModel q) 𝓘(ℝ, ℝ) ∞ fun z : (M × ℝ) × unitInterval => z.1.2 :=
    contMDiff_snd.comp contMDiff_fst
  have pχ : ContMDiff (totalModel q) 𝓘(ℝ, ℝ) ∞
      fun z : (M × ℝ) × unitInterval => χ (z.1.1, z.2) := χ.contMDiff.comp pr
  have gs : ContMDiff (totalModel q) (totalModel q) ∞ g :=
    ((contMDiff_fst.comp contMDiff_fst).prodMk
      (pt.add (pχ.mul (βs.contMDiff.comp pt)))).prodMk contMDiff_snd
  have gis : ContMDiff (totalModel q) (totalModel q) ∞ gi := by
    have pair : ContMDiff (totalModel q) 𝓘(ℝ, ℝ × ℝ) ∞
        fun z : (M × ℝ) × unitInterval => (χ (z.1.1, z.2), z.1.2) := pχ.prodMk_space pt
    have : ContMDiff (totalModel q) 𝓘(ℝ, ℝ) ∞
        fun z : (M × ℝ) × unitInterval => h (χ (z.1.1, z.2), z.1.2) := by
      refine contMDiffOn_univ.1 ?_
      exact hs.contMDiffOn.comp pair.contMDiffOn fun z _ => ⟨χmem _, mem_univ _⟩
    exact ((contMDiff_fst.comp contMDiff_fst).prodMk this).prodMk contMDiff_snd
  have gig : ∀ z, gi (g z) = z := fun z =>
    Prod.ext (Prod.ext rfl (hh _ (χmem _) z.1.2).1) rfl
  have ggi : ∀ z, g (gi z) = z := fun z =>
    Prod.ext (Prod.ext rfl (hh _ (χmem _) z.1.2).2) rfl
  have gK : ∀ z, z ∉ K → g z = z := by
    intro z hz
    have : χ (z.1.1, z.2) * β z.1.2 = 0 := by
      by_cases h1 : (z.1.1, z.2) ∈ tsupport χ
      · have h2 : z.1.2 ∉ Icc (-R) R := fun h2 => hz ⟨((z.1.1, z.2), z.1.2), ⟨h1, h2⟩, rfl⟩
        have : R ≤ |z.1.2| := le_of_lt (not_le.1 fun h => h2 (abs_le.1 h))
        rw [βR _ this, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport h1, zero_mul]
    change ((z.1.1, z.1.2 + χ (z.1.1, z.2) * β z.1.2), z.2) = z
    rw [this, add_zero]
  have gimK : ∀ z ∈ K, g z ∈ K := by
    intro z hz
    by_contra h
    have h1 := gK _ h
    have : g z = z := by
      have := congrArg gi h1
      rwa [gig, gig] at this
    exact h (this.symm ▸ hz)
  have giK : ∀ z, z ∉ K → gi z = z := fun z hz => by
    conv_lhs => rw [← gK z hz]
    exact gig z
  have giU : ∀ z ∈ (U : Set _), gi z ∈ (U : Set _) := by
    intro z hz
    by_cases h : gi z ∈ K
    · exact KU h
    · have : gi z = z := by
        have := gK _ h
        rw [ggi] at this
        exact this.symm
      rwa [this]
  have gU : ∀ z ∈ (U : Set _), g z ∈ (U : Set _) := by
    intro z hz
    by_cases h : z ∈ K
    · exact KU (gimK z h)
    · rwa [gK z h]
  have smoothΘ : ∀ f : (M × ℝ) × unitInterval → (M × ℝ) × unitInterval,
      ContMDiff (totalModel q) (totalModel q) ∞ f → (∀ z, z ∉ K → f z = z) →
      (∀ z ∈ (U : Set _), f z ∈ (U : Set _)) → Γ.total.Smooth Γ.total f := by
    intro f fs fK fU
    refine smooth_of_locally fun z => ?_
    by_cases hz : z ∈ K
    · refine ⟨U, U.isOpen, KU hz, ?_⟩
      have c1 := Smooth.comp_smoothOn (smooth_stdTotal fs) toStd
      have m : MapsTo (f ∘ id) (U : Set _) (U : Set _) := fun w hw => fU w hw
      have c2 := SmoothOn.comp_of_mapsTo ofStd c1 m
      exact c2.congr_fun fun _ _ => rfl
    · refine ⟨Kᶜ, Kc.isClosed.isOpen_compl, hz, ?_⟩
      exact (Γ.total.smooth_id_self.smoothOn _).congr_fun fun w hw => fK w hw
  have gΘ : Γ.total.Smooth Γ.total g := smoothΘ g gs gK gU
  have giΘ : Γ.total.Smooth Γ.total gi := smoothΘ gi gis giK giU
  have sh : ∀ t, h (1, t + β t) = t ∧ h (1, t) + β (h (1, t)) = t := by
    intro t
    have := hh 1 ⟨by norm_num, by norm_num⟩ t
    rwa [one_mul, one_mul] at this
  have sh1 : Continuous fun t => h (1, t) :=
    (hs.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      fun t => ⟨⟨by norm_num, by norm_num⟩, mem_univ _⟩)
  let φ : ℝ ≃ₜ ℝ :=
    { toFun := fun t => t + β t
      invFun := fun t => h (1, t)
      left_inv := fun t => (sh t).1
      right_inv := fun t => (sh t).2
      continuous_toFun := continuous_id.add βs.continuous
      continuous_invFun := sh1 }
  have χE : ∀ z ∈ edge q M, χ (z.1.1, z.2) = 1 := by
    intro z hz
    have : (z.1.1, z.2) ∈ E' := by
      rcases hz with hz | hz
      · exact Or.inl ⟨hz.1.1, mem_univ _⟩
      · exact Or.inr ⟨mem_univ _, hz.2⟩
    exact interior_subset (s := {w | χ w = 1}) (E'W1 this)
  let G : Move Γ.total :=
    { toHomeomorph :=
        { toFun := g
          invFun := gi
          left_inv := gig
          right_inv := ggi
          continuous_toFun := gs.continuous
          continuous_invFun := gis.continuous }
      smooth := gΘ
      smooth_symm := giΘ
      shift := φ
      map_edge := fun z hz => by
        change ((z.1.1, z.1.2 + χ (z.1.1, z.2) * β z.1.2), z.2) = _
        rw [χE z hz, one_mul]
        rfl }
  have mono : ∀ c ∈ Icc (0 : ℝ) 1, StrictMono fun t => t + c * β t := by
    intro c hc
    refine strictMono_of_hasDerivAt_pos (fun t => (hasDerivAt_id t).add
      (((βs.differentiable (by simp) t).hasDerivAt).const_mul c)) fun t => ?_
    have h1 : |c * deriv β t| ≤ 1 * (1 / 4) := by
      rw [abs_mul, abs_of_nonneg hc.1]
      exact mul_le_mul hc.2 (βd t) (abs_nonneg _) zero_le_one
    have := (abs_le.1 h1).1
    linarith
  have gile : ∀ z, (gi z).1.2 ≤ z.1.2 := by
    intro z
    have e : (gi z).1.2 + χ (z.1.1, z.2) * β (gi z).1.2 = z.1.2 :=
      congrArg (fun w => w.1.2) (ggi z)
    have := mul_nonneg (χ01 (z.1.1, z.2)).1 (β0 (gi z).1.2)
    linarith
  set U1 : Set ((M × ℝ) × unitInterval) := {z | (gi z).1.2 < a - 1} with hU1
  have hUa : {z : (M × ℝ) × unitInterval | z.1.2 < a - 1} ⊆ U1 := fun z hz =>
    (gile z).trans_lt hz
  have hC : ∃ N, IsOpen N ∧ edge q M ⊆ N ∧ ∃ c, b < c ∧ {z | z ∈ N ∧ z.1.2 < c} ⊆ U1 := by
    refine ⟨(fun z => (z.1.1, z.2)) ⁻¹' W1, isOpen_interior.preimage pr.continuous, ?_,
      b + 1 / 2, by linarith, ?_⟩
    · intro z hz
      change (z.1.1, z.2) ∈ W1
      refine E'W1 ?_
      rcases hz with hz | hz
      · exact Or.inl ⟨hz.1.1, mem_univ _⟩
      · exact Or.inr ⟨mem_univ _, hz.2⟩
    · rintro z ⟨hz, hzc⟩
      have c1 : χ (z.1.1, z.2) = 1 :=
        interior_subset (s := {w | χ w = 1}) (show (z.1.1, z.2) ∈ W1 from hz)
      have e : (gi z).1.2 + χ (z.1.1, z.2) * β (gi z).1.2 = z.1.2 :=
        congrArg (fun w => w.1.2) (ggi z)
      rw [c1, one_mul] at e
      change (gi z).1.2 < a - 1
      have m := (mono 1 ⟨zero_le_one, le_rfl⟩)
      refine m.lt_iff_lt.1 ?_
      simp only [one_mul]
      rw [e, βc]
      linarith
  obtain ⟨F, F0, Fs, Fc, Frel, F1⟩ := exists_engulfing_isotopy (q := q) hq σ Γ
    (U := U1) (V := {z | b < z.1.2}) (a := a - 1) (b := b) hUa (Subset.refl _) hC
  obtain ⟨hf, hcomap⟩ := Fs
  have Fsm : (interval.prod Γ.total).Smooth (interval.prod Γ.total) F.toHomeomorph := by
    have := (interval.prod Γ.total).smooth_comap hf
    rwa [hcomap] at this
  have Fsmi : (interval.prod Γ.total).Smooth (interval.prod Γ.total) F.toHomeomorph.symm := by
    have := (interval.prod Γ.total).smoothOn_invFun_comap hf
    rw [hcomap, F.toHomeomorph.surjective.range_eq] at this
    have e : invFun F.toHomeomorph = F.toHomeomorph.symm := by
      funext y
      refine F.toHomeomorph.injective ?_
      rw [F.toHomeomorph.apply_symm_apply]
      exact invFun_eq (F.toHomeomorph.surjective y)
    rw [e] at this
    exact smooth_of_locally fun _ => ⟨univ, isOpen_univ, mem_univ _, this⟩
  have emb : Γ.total.Smooth (interval.prod Γ.total) fun x => ((1 : unitInterval), x) :=
    Smooth.prodMk (Γ.total.smooth_const_fun interval 1) Γ.total.smooth_id_self
  have s1 : Γ.total.Smooth Γ.total (F.slice 1) :=
    (smooth_snd interval Γ.total).comp (Fsm.comp emb)
  have s2 : Γ.total.Smooth Γ.total (F.slice 1).symm :=
    (smooth_snd interval Γ.total).comp (Fsmi.comp emb)
  have Fedge : ∀ z ∈ edge q M, F.slice 1 z = z := by
    obtain ⟨V, -, hEV, hV⟩ := Frel
    intro z hz
    rw [hV 1 (hEV hz), F0]
    rfl
  let Fm : Move Γ.total :=
    { toHomeomorph := F.slice 1
      smooth := s1
      smooth_symm := s2
      shift := Homeomorph.refl ℝ
      map_edge := fun z hz => Fedge z hz }
  have Gb : G.Bounded := by
    refine ⟨R + 1, fun z hz => gK z ?_⟩
    rintro ⟨⟨w, t⟩, ⟨-, ht⟩, rfl⟩
    have : |t| ≤ R := abs_le.2 ht
    change R + 1 ≤ |t| at hz
    linarith
  have Fb : Fm.Bounded := by
    obtain ⟨C, hC⟩ := (Fc.image (continuous_snd.comp continuous_fst :
      Continuous fun z : (M × ℝ) × unitInterval => z.1.2)).isBounded.exists_norm_le
    refine ⟨C + 1, fun z hz => ?_⟩
    have : z ∉ F.support := fun h => by
      have := hC _ (mem_image_of_mem _ h)
      rw [Real.norm_eq_abs] at this
      change C + 1 ≤ |z.1.2| at hz
      change |z.1.2| ≤ C at this
      linarith
    have e : F.slice 1 z = F.slice 0 z := by
      by_contra h
      exact this (subset_closure ⟨1, h⟩)
    change F.slice 1 z = z
    rw [e, F0]
    rfl
  refine ⟨G.trans Fm, Move.bounded_trans Gb Fb, fun z hz => ?_⟩
  change (gi ((F.slice 1).symm z)).1.2 < a
  have : z ∈ F.slice 1 '' U1 := by
    have := F1.symm ▸ mem_univ z
    rcases this with h | h
    · exact h
    · exact absurd (show b < z.1.2 from h) (not_lt.2 hz)
  obtain ⟨w, hw, rfl⟩ := this
  rw [(F.slice 1).symm_apply_apply]
  exact (show (gi w).1.2 < a - 1 from hw).trans (by linarith)

theorem smoothOn_ofChartedSpace {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {N P : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [IsManifold I ∞ N] [TopologicalSpace P] [ChartedSpace H P]
    [IsManifold I ∞ P] {f : N → P} {s : Set N} (h : ContMDiffOn I I ∞ f s) (hs : IsOpen s) :
    (ofChartedSpace I N).SmoothOn (ofChartedSpace I P) f s := by
  refine (smoothOn_iff _ _ _ _ hs).2 ⟨h.continuousOn, fun d hd d' hd' => ?_⟩
  refine ((contMDiffOn_iff_of_mem_maximalAtlas' (I := I) (I' := I) (n := ∞) hd hd'
    (s := d.source ∩ (s ∩ f ⁻¹' d'.source)) inter_subset_left (fun x hx => hx.2.2)).1
    (h.mono (inter_subset_right.trans inter_subset_left))).mono ?_
  rintro y ⟨⟨hy, hys⟩, ⟨w, rfl⟩⟩
  have hy : w ∈ d.target := by simpa only [mem_preimage, ModelWithCorners.left_inv] using hy
  have hys : d.symm w ∈ s ∩ f ⁻¹' d'.source := by
    simpa only [mem_preimage, ModelWithCorners.left_inv] using hys
  refine ⟨d.symm w, ⟨d.map_target hy, hys⟩, ?_⟩
  change I (d (d.symm w)) = I w
  rw [d.right_inv hy]

theorem isSliceOf_comap_openEmbedding {E H E' H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {N N' P : Type*} [TopologicalSpace N] [TopologicalSpace N'] [TopologicalSpace P]
    {τ : DiffStructure I N} {Θ : DiffStructure (I.prod J) (N × P)} {p : P} {ρ : N' → N}
    (ρo : IsOpenEmbedding ρ) (h : τ.IsSliceOf Θ p) :
    (τ.comap ρ ρo).IsSliceOf
      (Θ.comap (Prod.map ρ id) (ρo.prodMap IsOpenEmbedding.id)) p := by
  set ρ' : N' × P → N × P := Prod.map ρ id with hρ'
  have ρo' : IsOpenEmbedding ρ' := ρo.prodMap IsOpenEmbedding.id
  rcases isEmpty_or_nonempty N' with he | _
  · let _ := (τ.comap ρ ρo).chartedSpace
    let _ := (Θ.comap ρ' ρo').chartedSpace
    exact ⟨fun x => (he.false x).elim, fun x => (he.false x).elim⟩
  have : Nonempty (N' × P) := ⟨(Classical.arbitrary N', p)⟩
  have ρτ := τ.smooth_comap ρo
  have ρΘ := Θ.smooth_comap ρo'
  have inv := Θ.smoothOn_invFun_comap (M := N' × P) ρo'
  have invτ := τ.smoothOn_invFun_comap (M := N') ρo
  unfold DiffStructure.SmoothOn at inv invτ
  let _ := τ.chartedSpace
  let _ := Θ.chartedSpace
  let _ := (τ.comap ρ ρo).chartedSpace
  let _ := (Θ.comap ρ' ρo').chartedSpace
  have := τ.isManifold
  have := Θ.isManifold
  have := (τ.comap ρ ρo).isManifold
  have := (Θ.comap ρ' ρo').isManifold
  have n0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set s : N → N × P := fun x => (x, p) with hs
  set s' : N' → N' × P := fun x => (x, p) with hs'
  have sm : ContMDiff I (I.prod J) ∞ s := h.1
  have d1 : ∀ x, Injective (mfderiv I (I.prod J) s x) := h.2
  have ρd : ContMDiff I I ∞ ρ := ρτ
  have ρ'd : ContMDiff (I.prod J) (I.prod J) ∞ ρ' := ρΘ
  have comm : ∀ x, invFun ρ' (s (ρ x)) = s' x := fun x => by
    have e : s (ρ x) = ρ' (s' x) := rfl
    rw [e]
    exact leftInverse_invFun ρo'.injective _
  have a : ContMDiff I (I.prod J) ∞ s' := by
    intro x
    have i2 := inv.contMDiffAt (ρo'.isOpen_range.mem_nhds (mem_range_self (s' x)))
    have c := i2.comp x ((sm (ρ x)).comp x (ρd x))
    exact c.congr_of_eventuallyEq (Eventually.of_forall fun y => (comm y).symm)
  refine ⟨a, fun x => ?_⟩
  have x1 : Injective (mfderiv I I (invFun ρ ∘ ρ) x) := by
    have : invFun ρ ∘ ρ = id := (leftInverse_invFun ρo.injective).comp_eq_id
    rw [this, mfderiv_id]
    exact injective_id
  have invd := (invτ.contMDiffAt (ρo.isOpen_range.mem_nhds (mem_range_self x))).mdifferentiableAt n0
  rw [mfderiv_comp x invd ((ρd x).mdifferentiableAt n0)] at x1
  have dρ : Injective (mfderiv I I ρ x) := fun u v huv =>
    x1 (congrArg (mfderiv I I (invFun ρ) (ρ x)) huv)
  have e1 : ρ' ∘ s' = s ∘ ρ := rfl
  have d2 : Injective (mfderiv I (I.prod J) (ρ' ∘ s') x) := by
    rw [e1, mfderiv_comp x ((sm (ρ x)).mdifferentiableAt n0) ((ρd x).mdifferentiableAt n0)]
    exact fun u v huv => dρ (d1 (ρ x) huv)
  rw [mfderiv_comp x ((ρ'd (s' x)).mdifferentiableAt n0) ((a x).mdifferentiableAt n0)] at d2
  exact fun u v huv => d2 (congrArg (mfderiv (I.prod J) (I.prod J) ρ' (s' x)) huv)

omit [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
theorem boundary_stdLine : (stdLine q M).boundary = (manifoldModel q).boundary M ×ˢ univ := by
  rw [boundary_eq (I := lineModel q)]
  exact ModelWithCorners.boundary_of_boundaryless_right

theorem exists_move_pushing_within (hq : 4 ≤ q) (σ : DiffStructure (lineModel q) (M × ℝ))
    (Γ : (stdLine q M).Concordance σ)
    (hΓ : Γ.total.AgreeNear (stdTotal q M) (edge q M))
    {e l : ℝ → ℝ} (he : IsOpenEmbedding e) (es : ContDiff ℝ ∞ e) (le : ∀ s, l (e s) = s)
    (ls : ContDiffOn ℝ ∞ l (range e)) (a b : ℝ) :
    ∃ f : Move Γ.total, f.Bounded ∧ (∀ z, z.1.2 ∉ range e → f.toHomeomorph z = z) ∧
      ∀ z, z.1.2 ∈ range e → l z.1.2 ≤ b →
        (f.toHomeomorph.symm z).1.2 ∈ range e ∧ l (f.toHomeomorph.symm z).1.2 < a := by
  rcases isEmpty_or_nonempty M with hM | _
  · exact ⟨Move.refl _, ⟨0, fun _ _ => rfl⟩, fun _ _ => rfl,
      fun z _ _ => (hM.false z.1.1).elim⟩
  set ρ : M × ℝ → M × ℝ := Prod.map id e with hρ
  set ρ' : (M × ℝ) × unitInterval → (M × ℝ) × unitInterval := Prod.map ρ id with hρ'
  have ρo : IsOpenEmbedding ρ := IsOpenEmbedding.id.prodMap he
  have ρo' : IsOpenEmbedding ρ' := ρo.prodMap IsOpenEmbedding.id
  set ri : M × ℝ → M × ℝ := fun x => (x.1, l x.2) with hri
  set ri' : (M × ℝ) × unitInterval → (M × ℝ) × unitInterval := fun z => (ri z.1, z.2) with hri'
  have riρ : LeftInverse ri ρ := fun x => Prod.ext rfl (le x.2)
  have riρ' : LeftInverse ri' ρ' := fun z => Prod.ext (riρ z.1) rfl
  have el : ∀ t ∈ range e, e (l t) = t := by
    rintro _ ⟨s, rfl⟩
    rw [le]
  have mρ : ∀ z : (M × ℝ) × unitInterval, z.1.2 ∈ range e → ρ' (ri' z) = z := fun z hz =>
    Prod.ext (Prod.ext rfl (el _ hz)) rfl
  have rρ' : range ρ' = {z | z.1.2 ∈ range e} := by
    ext z
    refine ⟨?_, fun h => ⟨ri' z, mρ z h⟩⟩
    rintro ⟨w, rfl⟩
    exact ⟨w.1.2, rfl⟩
  have pm : ContMDiff (lineModel q) (lineModel q) ∞ ρ := contMDiff_id.prodMap es.contMDiff
  have rim : ContMDiffOn (lineModel q) (lineModel q) ∞ ri (univ ×ˢ range e) :=
    contMDiffOn_fst.prodMk
      (ls.contMDiffOn.comp contMDiffOn_snd fun x hx => hx.2)
  have ρsm : (stdLine q M).Smooth (stdLine q M) ρ := smooth_ofChartedSpace pm
  have ρsm' : (stdTotal q M).Smooth (stdTotal q M) ρ' :=
    smooth_stdTotal (pm.prodMap contMDiff_id)
  have rirange : range ρ = univ ×ˢ range e := by
    rw [hρ, range_prodMap, range_id]
  have c0 : (stdLine q M).comap ρ ρo = stdLine q M := by
    refine comap_eq_of_smooth ρo ρsm riρ ?_
    rw [rirange]
    exact smoothOn_ofChartedSpace rim (isOpen_univ.prod he.isOpen_range)
  have risθ : (stdTotal q M).SmoothOn (stdTotal q M) ri' (range ρ') := by
    have h : ContMDiffOn (totalModel q) (totalModel q) ∞ ri' (range ρ') := by
      refine ContMDiffOn.prodMk ?_ contMDiffOn_snd
      refine rim.comp contMDiffOn_fst fun z hz => ?_
      rw [rρ'] at hz
      exact ⟨mem_univ _, hz⟩
    rw [stdTotal_eq]
    exact smoothOn_ofChartedSpace h ρo'.isOpen_range
  have c0' : (stdTotal q M).comap ρ' ρo' = stdTotal q M :=
    comap_eq_of_smooth ρo' ρsm' riρ' risθ
  set Θ' := Γ.total.comap ρ' ρo' with hΘ'
  have ρΘ : Θ'.Smooth Γ.total ρ' := Γ.total.smooth_comap ρo'
  have corners : Θ'.HasProductCorners (stdLine q M).boundary interval.boundary := by
    intro c hc z hz
    have : Nonempty ((M × ℝ) × unitInterval) := ⟨z⟩
    set g := ρo'.toOpenPartialHomeomorph ρ' with hg
    have gz : g.symm (ρ' z) = z := g.left_inv (mem_univ z)
    set c' := g.symm.trans c with hc'
    have hc'a : c' ∈ Γ.total.atlas := by
      refine Γ.total.maximal _ fun d hd => ?_
      have m := Γ.total.mem_atlas_comap ρo' hd
      have h := Θ'.compatible c hc _ m
      have e1 : c'.symm.trans d = c.symm.trans (g.trans d) := by
        rw [hc', OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
          OpenPartialHomeomorph.symm_symm, OpenPartialHomeomorph.trans_assoc]
      rw [e1]
      exact h
    have zs : ρ' z ∈ c'.source := by
      refine ⟨⟨z, mem_univ _, rfl⟩, ?_⟩
      change g.symm (ρ' z) ∈ c.source
      rw [gz]
      exact hz
    have h := Γ.corners c' hc'a (ρ' z) zs
    have e2 : c' (ρ' z) = c z := by
      change c (g.symm (ρ' z)) = c z
      rw [gz]
    rw [e2] at h
    refine h.trans (and_congr ?_ Iff.rfl)
    rw [boundary_stdLine]
    exact Iff.rfl
  have s0 := isSliceOf_comap_openEmbedding ρo Γ.slice_zero
  have s1 := isSliceOf_comap_openEmbedding ρo Γ.slice_one
  rw [c0] at s0
  set Γ' : (stdLine q M).Concordance (σ.comap ρ ρo) :=
    { total := Θ'
      corners := corners
      slice_zero := s0
      slice_one := s1 } with hΓ'
  have hΓ'' : Γ'.total.AgreeNear (stdTotal q M) (edge q M) := by
    obtain ⟨U, hEU, hU⟩ := hΓ
    have toStd : Γ.total.SmoothOn (stdTotal q M) id U := smoothOn_id_of_restrict_eq hU
    have ofStd : (stdTotal q M).SmoothOn Γ.total id U := smoothOn_id_of_restrict_eq hU.symm
    refine ⟨⟨ρ' ⁻¹' U, U.isOpen.preimage ρo'.continuous⟩, fun z hz => hEU ?_, ?_⟩
    · rcases hz with h | h
      · exact Or.inl ⟨⟨h.1.1, mem_univ _⟩, mem_univ _⟩
      · exact Or.inr ⟨mem_univ _, h.2⟩
    have m : MapsTo ρ' (ρ' ⁻¹' U) U := fun _ h => h
    have m2 : MapsTo (id ∘ ρ') (ρ' ⁻¹' U) (range ρ') := fun z _ => ⟨z, rfl⟩
    refine restrict_eq_of_smoothOn_id ?_ ?_
    · have a := SmoothOn.comp_of_mapsTo toStd (ρΘ.smoothOn (ρ' ⁻¹' U)) m
      have b := SmoothOn.comp_of_mapsTo risθ a m2
      exact b.congr_fun fun z _ => (riρ' z).symm
    · have a := SmoothOn.comp_of_mapsTo ofStd (ρsm'.smoothOn (ρ' ⁻¹' U)) m
      have inv := Γ.total.smoothOn_invFun_comap ρo'
      have b := SmoothOn.comp_of_mapsTo inv a m2
      exact b.congr_fun fun z _ => (leftInverse_invFun ρo'.injective z).symm
  obtain ⟨g, gb, gp⟩ := exists_move_pushing (M := M) hq _ Γ' hΓ'' a b
  obtain ⟨R, hR⟩ := gb
  set K : Set ((M × ℝ) × unitInterval) := (univ ×ˢ (e '' Icc (-R) R)) ×ˢ univ with hK
  have Kc : IsCompact K :=
    (isCompact_univ.prod (isCompact_Icc.image es.continuous)).prod isCompact_univ
  have Kρ : K ⊆ range ρ' := by
    rintro z ⟨⟨-, s, -, hs⟩, -⟩
    rw [rρ']
    exact ⟨s, hs⟩
  classical
  have ext : ∀ f : (M × ℝ) × unitInterval ≃ₜ (M × ℝ) × unitInterval,
      Θ'.Smooth Θ' f → (∀ w, R ≤ |w.1.2| → f w = w) →
      ∃ F : (M × ℝ) × unitInterval → (M × ℝ) × unitInterval,
        Γ.total.Smooth Γ.total F ∧ (∀ w, F (ρ' w) = ρ' (f w)) ∧
        (∀ z, z.1.2 ∉ range e → F z = z) ∧ (∀ z, z ∉ K → F z = z) := by
    intro f fs fR
    set F : (M × ℝ) × unitInterval → (M × ℝ) × unitInterval :=
      fun z => if z.1.2 ∈ range e then ρ' (f (ri' z)) else z with hF
    have Fρ : ∀ w, F (ρ' w) = ρ' (f w) := fun w => by
      have : (ρ' w).1.2 ∈ range e := ⟨w.1.2, rfl⟩
      simp only [hF, ite_eq_left this, riρ' w]
    have Fo : ∀ z, z.1.2 ∉ range e → F z = z := fun z hz => by
      simp only [hF, ite_eq_right hz]
    have FK : ∀ z, z ∉ K → F z = z := by
      intro z hz
      by_cases h : z.1.2 ∈ range e
      · have : R ≤ |(ri' z).1.2| := by
          refine le_of_lt (not_le.1 fun h' => hz ?_)
          exact ⟨⟨mem_univ _, l z.1.2, abs_le.1 h', el _ h⟩, mem_univ _⟩
        simp only [hF, ite_eq_left h, fR _ this, mρ z h]
      · exact Fo z h
    refine ⟨F, smooth_of_locally fun z => ?_, Fρ, Fo, FK⟩
    by_cases hz : z ∈ K
    · refine ⟨range ρ', ρo'.isOpen_range, Kρ hz, ?_⟩
      have inv := Γ.total.smoothOn_invFun_comap ρo'
      have a := Smooth.comp_smoothOn (ρΘ.comp fs) inv
      refine a.congr_fun fun y hy => ?_
      obtain ⟨w, rfl⟩ := hy
      change F (ρ' w) = ρ' (f (invFun ρ' (ρ' w)))
      rw [leftInverse_invFun ρo'.injective w, Fρ]
    · refine ⟨Kᶜ, Kc.isClosed.isOpen_compl, hz, ?_⟩
      exact (Γ.total.smooth_id_self.smoothOn _).congr_fun fun w hw => FK w hw
  obtain ⟨F, Fs, Fρ, Fo, FK⟩ := ext g.toHomeomorph g.smooth hR
  obtain ⟨G, Gs, Gρ, Go, GK⟩ := ext g.toHomeomorph.symm g.smooth_symm (fun w hw => by
    conv_lhs => rw [← hR w hw]
    exact g.toHomeomorph.symm_apply_apply w)
  have inv : ∀ (F G : (M × ℝ) × unitInterval → (M × ℝ) × unitInterval)
      (f f' : (M × ℝ) × unitInterval → (M × ℝ) × unitInterval),
      (∀ w, F (ρ' w) = ρ' (f w)) → (∀ z, z.1.2 ∉ range e → F z = z) →
      (∀ w, G (ρ' w) = ρ' (f' w)) → (∀ z, z.1.2 ∉ range e → G z = z) →
      (∀ w, f' (f w) = w) → ∀ z, G (F z) = z := by
    intro F G f f' Fρ Fo Gρ Go h z
    by_cases hz : z.1.2 ∈ range e
    · rw [← mρ z hz, Fρ, Gρ, h]
    · rw [Fo z hz, Go z hz]
  have GF := inv F G _ _ Fρ Fo Gρ Go g.toHomeomorph.symm_apply_apply
  have FG := inv G F _ _ Gρ Go Fρ Fo g.toHomeomorph.apply_symm_apply
  set φ : ℝ → ℝ := fun t => if t ∈ range e then e (g.shift (l t)) else t with hφ
  set ψ : ℝ → ℝ := fun t => if t ∈ range e then e (g.shift.symm (l t)) else t with hψ
  have Fedge : ∀ z ∈ edge q M, F z = ((z.1.1, φ z.1.2), z.2) := by
    intro z hz
    by_cases h : z.1.2 ∈ range e
    · have m : ri' z ∈ edge q M := mem_edge_shift _ hz
      conv_lhs => rw [← mρ z h]
      rw [Fρ, g.map_edge _ m]
      simp only [hφ, ite_eq_left h]
      rfl
    · rw [Fo z h]
      simp only [hφ, ite_eq_right h, Prod.mk.eta]
  have Gedge : ∀ z ∈ edge q M, G z = ((z.1.1, ψ z.1.2), z.2) := by
    intro z hz
    by_cases h : z.1.2 ∈ range e
    · have m : ri' z ∈ edge q M := mem_edge_shift _ hz
      conv_lhs => rw [← mρ z h]
      rw [Gρ, g.symm_edge m]
      simp only [hψ, ite_eq_left h]
      rfl
    · rw [Go z h]
      simp only [hψ, ite_eq_right h, Prod.mk.eta]
  obtain ⟨m0⟩ := ‹Nonempty M›
  set pt : ℝ → (M × ℝ) × unitInterval := fun t => ((m0, t), 0) with hpt
  have ptE : ∀ t, pt t ∈ edge q M := fun t => Or.inr ⟨mem_univ _, rfl⟩
  have ptc : Continuous pt := (continuous_const.prodMk continuous_id).prodMk continuous_const
  have Fpt : ∀ t, F (pt t) = pt (φ t) := fun t => Fedge _ (ptE t)
  have Gpt : ∀ t, G (pt t) = pt (ψ t) := fun t => Gedge _ (ptE t)
  let Φ : ℝ ≃ₜ ℝ :=
    { toFun := φ
      invFun := ψ
      left_inv := fun t => by
        have := GF (pt t)
        rw [Fpt, Gpt] at this
        exact congrArg (fun z => z.1.2) this
      right_inv := fun t => by
        have := FG (pt t)
        rw [Gpt, Fpt] at this
        exact congrArg (fun z => z.1.2) this
      continuous_toFun := by
        have : φ = fun t => (F (pt t)).1.2 := by
          funext t
          rw [Fpt]
        change Continuous φ
        rw [this]
        exact (continuous_snd.comp continuous_fst).comp (Fs.continuous.comp ptc)
      continuous_invFun := by
        have : ψ = fun t => (G (pt t)).1.2 := by
          funext t
          rw [Gpt]
        change Continuous ψ
        rw [this]
        exact (continuous_snd.comp continuous_fst).comp (Gs.continuous.comp ptc) }
  let f : Move Γ.total :=
    { toHomeomorph :=
        { toFun := F
          invFun := G
          left_inv := GF
          right_inv := FG
          continuous_toFun := Fs.continuous
          continuous_invFun := Gs.continuous }
      smooth := Fs
      smooth_symm := Gs
      shift := Φ
      map_edge := Fedge }
  refine ⟨f, ?_, Fo, fun z hz hb => ?_⟩
  · obtain ⟨C, hC⟩ := (Kc.image (continuous_snd.comp continuous_fst :
      Continuous fun z : (M × ℝ) × unitInterval => z.1.2)).isBounded.exists_norm_le
    refine ⟨C + 1, fun z hz => FK z fun h => ?_⟩
    have := hC _ (mem_image_of_mem _ h)
    rw [Real.norm_eq_abs] at this
    change |z.1.2| ≤ C at this
    linarith
  · have e1 : G z = ρ' (g.toHomeomorph.symm (ri' z)) := by
      conv_lhs => rw [← mρ z hz]
      rw [Gρ]
    change (G z).1.2 ∈ range e ∧ l (G z).1.2 < a
    rw [e1]
    refine ⟨⟨_, rfl⟩, ?_⟩
    change l (e (g.toHomeomorph.symm (ri' z)).1.2) < a
    rw [le]
    exact gp (ri' z) hb

variable {Θ : DiffStructure (totalModel q) ((M × ℝ) × unitInterval)}

def Compresses (Θ : DiffStructure (totalModel q) ((M × ℝ) × unitInterval))
    (N : ℝ → Set ((M × ℝ) × unitInterval)) (A' A : Set ((M × ℝ) × unitInterval)) : Prop :=
  ∀ R, ∃ h : Move Θ, h.Bounded ∧ (∀ z ∉ A, h.toHomeomorph z = z) ∧ h.toHomeomorph '' A' ⊆ N R

structure IsEndBasis (Θ : DiffStructure (totalModel q) ((M × ℝ) × unitInterval))
    (N : ℝ → Set ((M × ℝ) × unitInterval)) : Prop where
  anti : Antitone N
  fixed : ∀ g : Move Θ, g.Bounded → ∃ S₀, ∀ S, S₀ ≤ S → ∀ z ∈ N S, g.toHomeomorph z = z

theorem image_eq_of_fixes {X : Type*} (f : X ≃ X) {A S : Set X} (h : ∀ z ∉ A, f z = z)
    (hS : A ⊆ S) : f '' S = S := by
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨z, hz, rfl⟩
    by_cases ha : z ∈ A
    · refine hS (by_contra fun hn => ?_)
      have := f.injective (h _ hn)
      exact hn (this.symm ▸ ha)
    · rwa [h z ha]
  · by_cases ha : y ∈ A
    · refine ⟨f.symm y, hS (by_contra fun hn => ?_), f.apply_symm_apply y⟩
      have h1 := h _ hn
      rw [f.apply_symm_apply] at h1
      exact hn (h1 ▸ ha)
    · exact ⟨y, hy, h y ha⟩

omit [IsManifold (manifoldModel q) ∞ M] [T2Space M] [SecondCountableTopology M]
  [CompactSpace M] in
theorem Compresses.mono {N : ℝ → Set ((M × ℝ) × unitInterval)}
    {A' A B' B : Set ((M × ℝ) × unitInterval)} (h : Compresses Θ N A' A) (h1 : B' ⊆ A')
    (h2 : A ⊆ B) : Compresses Θ N B' B := by
  intro R
  obtain ⟨g, gb, gf, gi⟩ := h R
  exact ⟨g, gb, fun z hz => gf z fun ha => hz (h2 ha), (image_mono h1).trans gi⟩

omit [IsManifold (manifoldModel q) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
theorem Compresses.conj {N : ℝ → Set ((M × ℝ) × unitInterval)} (hN : IsEndBasis Θ N)
    {A' A : Set ((M × ℝ) × unitInterval)} (h : Compresses Θ N A' A) (g : Move Θ)
    (gb : g.Bounded) :
    Compresses Θ N (g.toHomeomorph '' A') (g.toHomeomorph '' A) := by
  intro R
  obtain ⟨S0, hS0⟩ := hN.fixed g gb
  obtain ⟨f, fb, ff, fi⟩ := h (max R S0)
  refine ⟨g.symm.trans (f.trans g),
    Move.bounded_trans (Move.bounded_symm gb) (Move.bounded_trans fb gb), fun z hz => ?_, ?_⟩
  · change g.toHomeomorph (f.toHomeomorph (g.toHomeomorph.symm z)) = z
    have : g.toHomeomorph.symm z ∉ A := fun ha =>
      hz ⟨_, ha, g.toHomeomorph.apply_symm_apply z⟩
    rw [ff _ this, g.toHomeomorph.apply_symm_apply]
  · rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    change g.toHomeomorph (f.toHomeomorph (g.toHomeomorph.symm (g.toHomeomorph a))) ∈ N R
    rw [g.toHomeomorph.symm_apply_apply]
    have m : f.toHomeomorph a ∈ N (max R S0) := fi (mem_image_of_mem _ ha)
    rw [hS0 _ (le_max_right _ _) _ m]
    exact hN.anti (le_max_left _ _) m

omit [IsManifold (manifoldModel q) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
theorem exists_insertion {N : ℝ → Set ((M × ℝ) × unitInterval)} (hN : IsEndBasis Θ N)
    {A' A B' B : Set ((M × ℝ) × unitInterval)} (hA : Compresses Θ N A' A)
    (hB : Compresses Θ N B' B) (hA' : ∃ S, N S ⊆ A') (hBN : ∃ S, N S ⊆ B) :
    ∃ h : Move Θ, h.Bounded ∧ (∀ z, z ∉ A → z ∉ B → h.toHomeomorph z = z) ∧
      B' ⊆ h.toHomeomorph '' A' ∧ h.toHomeomorph '' A' ⊆ B := by
  obtain ⟨S1, hS1⟩ := hBN
  obtain ⟨f, fb, ff, fi⟩ := hA S1
  obtain ⟨S0, hS0⟩ := hN.fixed f fb
  obtain ⟨SA, hSA⟩ := hA'
  obtain ⟨g, gb, gf, gi⟩ := hB (max S0 SA)
  have sub : N (max S0 SA) ⊆ f.toHomeomorph '' A' := fun z hz =>
    ⟨z, hSA (hN.anti (le_max_right _ _) hz), hS0 _ (le_max_left _ _) z hz⟩
  refine ⟨f.trans g.symm, Move.bounded_trans fb (Move.bounded_symm gb), fun z h1 h2 => ?_,
    fun b hb => ?_, ?_⟩
  · change g.toHomeomorph.symm (f.toHomeomorph z) = z
    rw [ff z h1]
    conv_lhs => rw [← gf z h2]
    exact g.toHomeomorph.symm_apply_apply z
  · obtain ⟨a, ha, e⟩ := sub (gi (mem_image_of_mem _ hb))
    refine ⟨a, ha, ?_⟩
    change g.toHomeomorph.symm (f.toHomeomorph a) = b
    rw [e, g.toHomeomorph.symm_apply_apply]
  · rintro _ ⟨a, ha, rfl⟩
    have m : f.toHomeomorph a ∈ B := hS1 (fi (mem_image_of_mem _ ha))
    change g.toHomeomorph.symm (f.toHomeomorph a) ∈ B
    by_contra hn
    have h1 := gf _ hn
    rw [g.toHomeomorph.apply_symm_apply] at h1
    exact hn (h1 ▸ m)

def upperSet (k : ℝ) : Set ((M × ℝ) × unitInterval) := {z | k < z.1.2}

def lowerSet (k : ℝ) : Set ((M × ℝ) × unitInterval) := {z | z.1.2 < -k}

omit [IsManifold (manifoldModel q) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
theorem isEndBasis_upperSet : IsEndBasis Θ upperSet := by
  refine ⟨fun a b h z hz => lt_of_le_of_lt h hz, fun g ⟨R, hR⟩ => ⟨R, fun S hS z hz => ?_⟩⟩
  exact hR z ((hS.trans hz.le).trans (le_abs_self _))

omit [IsManifold (manifoldModel q) ∞ M] [T2Space M] [SecondCountableTopology M] [CompactSpace M] in
theorem isEndBasis_lowerSet : IsEndBasis Θ lowerSet := by
  refine ⟨fun a b h z hz => lt_of_lt_of_le hz (neg_le_neg h), fun g ⟨R, hR⟩ =>
    ⟨R, fun S hS z hz => ?_⟩⟩
  have : z.1.2 < -S := hz
  exact hR z (le_trans (by linarith) (neg_le_abs _))

theorem compresses_upper (hq : 4 ≤ q) (σ : DiffStructure (lineModel q) (M × ℝ))
    (Γ : (stdLine q M).Concordance σ)
    (hΓ : Γ.total.AgreeNear (stdTotal q M) (edge q M)) (k : ℝ) :
    Compresses Γ.total upperSet (upperSet k) (upperSet (k - 1)) := by
  intro R
  set R' : ℝ := max R k + 1 with hR'
  have kR : k - 1 < R' := by
    have := le_max_right R k
    linarith
  set e : ℝ → ℝ := fun t => (k - 1) + Real.exp t with he
  set l : ℝ → ℝ := fun s => Real.log (s - (k - 1)) with hl
  have eo : IsOpenEmbedding e :=
    (Homeomorph.addLeft (k - 1)).isOpenEmbedding.comp Real.isOpenEmbedding_exp
  have es : ContDiff ℝ ∞ e := contDiff_const.add Real.contDiff_exp
  have le : ∀ s, l (e s) = s := fun s => by
    simp only [hl, he, add_sub_cancel_left, Real.log_exp]
  have re : ∀ t, k - 1 < t → t ∈ range e := fun t ht =>
    ⟨l t, by
      simp only [he, hl]
      rw [Real.exp_log (sub_pos.2 ht), add_sub_cancel]⟩
  have er : ∀ t ∈ range e, k - 1 < t := by
    rintro _ ⟨s, rfl⟩
    exact lt_add_of_pos_right _ (Real.exp_pos s)
  have ls : ContDiffOn ℝ ∞ l (range e) := fun t ht =>
    ((Real.contDiffAt_log.2 (sub_pos.2 (er t ht)).ne').comp t
      (contDiffAt_id.sub contDiffAt_const)).contDiffWithinAt
  obtain ⟨f, fb, fo, fp⟩ := exists_move_pushing_within (M := M) hq σ Γ hΓ eo es le ls (l k) (l R')
  have mono : ∀ s t, k - 1 < s → k - 1 < t → (l s < l t ↔ s < t) := fun s t hs ht => by
    simp only [hl]
    rw [Real.log_lt_log_iff (sub_pos.2 hs) (sub_pos.2 ht), sub_lt_sub_iff_right]
  have monole : ∀ s t, k - 1 < s → k - 1 < t → s ≤ t → l s ≤ l t := fun s t hs ht h => by
    rcases h.lt_or_eq with h | h
    · exact ((mono s t hs ht).2 h).le
    · rw [h]
  refine ⟨f, fb, fun z hz => fo z fun h => hz (er _ h), ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  change R < (f.toHomeomorph z).1.2
  by_contra hn
  rw [not_lt] at hn
  have hz : k < z.1.2 := hz
  set w := f.toHomeomorph z with hw
  by_cases h : w.1.2 ≤ k - 1
  · have h1 : f.toHomeomorph w = w := fo w fun hr => absurd (er _ hr) (not_lt.2 h)
    have : w = z := f.toHomeomorph.injective (h1.trans hw)
    rw [this] at h
    linarith
  · rw [not_le] at h
    have wR : w.1.2 ≤ R' := by
      have := le_max_left R k
      linarith
    obtain ⟨m1, m2⟩ := fp w (re _ h) (monole _ _ h kR wR)
    rw [hw, f.toHomeomorph.symm_apply_apply] at m1 m2
    have := (mono _ _ (er _ m1) (by linarith)).1 m2
    linarith

theorem compresses_lower (hq : 4 ≤ q) (σ : DiffStructure (lineModel q) (M × ℝ))
    (Γ : (stdLine q M).Concordance σ)
    (hΓ : Γ.total.AgreeNear (stdTotal q M) (edge q M)) (k : ℝ) :
    Compresses Γ.total lowerSet (upperSet k)ᶜ (upperSet (k + 1))ᶜ := by
  intro R
  set R' : ℝ := min (-R) k with hR'
  have kR : R' < k + 1 := by
    have := min_le_right (-R) k
    linarith
  set e : ℝ → ℝ := fun t => (k + 1) - Real.exp (-t) with he
  set l : ℝ → ℝ := fun s => -Real.log ((k + 1) - s) with hl
  have eo : IsOpenEmbedding e := by
    have h1 := (Homeomorph.subLeft (k + 1)).isOpenEmbedding.comp
      (Real.isOpenEmbedding_exp.comp (Homeomorph.neg ℝ).isOpenEmbedding)
    exact h1
  have es : ContDiff ℝ ∞ e := contDiff_const.sub (Real.contDiff_exp.comp contDiff_neg)
  have le : ∀ s, l (e s) = s := fun s => by
    simp only [hl, he, sub_sub_cancel, Real.log_exp, neg_neg]
  have re : ∀ t, t < k + 1 → t ∈ range e := fun t ht =>
    ⟨l t, by
      simp only [he, hl, neg_neg]
      rw [Real.exp_log (sub_pos.2 ht), sub_sub_cancel]⟩
  have er : ∀ t ∈ range e, t < k + 1 := by
    rintro _ ⟨s, rfl⟩
    exact sub_lt_self _ (Real.exp_pos _)
  have ls : ContDiffOn ℝ ∞ l (range e) := fun t ht =>
    ((Real.contDiffAt_log.2 (sub_pos.2 (er t ht)).ne').comp t
      (contDiffAt_const.sub contDiffAt_id)).neg.contDiffWithinAt
  obtain ⟨f, fb, fo, fp⟩ := exists_move_pushing_within (M := M) hq σ Γ hΓ eo es le ls (l R') (l k)
  have mono : ∀ s t, s < k + 1 → t < k + 1 → (l s < l t ↔ s < t) := fun s t hs ht => by
    simp only [hl]
    rw [neg_lt_neg_iff, Real.log_lt_log_iff (sub_pos.2 ht) (sub_pos.2 hs), sub_lt_sub_iff_left]
  have monole : ∀ s t, s < k + 1 → t < k + 1 → s ≤ t → l s ≤ l t := fun s t hs ht h => by
    rcases h.lt_or_eq with h | h
    · exact ((mono s t hs ht).2 h).le
    · rw [h]
  refine ⟨f.symm, Move.bounded_symm fb, fun z hz => ?_, ?_⟩
  · have hz : k + 1 < z.1.2 := not_not.1 hz
    change f.toHomeomorph.symm z = z
    have h1 := fo z fun h => absurd (er _ h) (not_lt.2 hz.le)
    conv_lhs => rw [← h1]
    exact f.toHomeomorph.symm_apply_apply z
  · rintro _ ⟨z, hz, rfl⟩
    have hz : z.1.2 ≤ k := not_lt.1 hz
    have zk : z.1.2 < k + 1 := by linarith
    obtain ⟨m1, m2⟩ := fp z (re _ zk) (monole _ _ zk (by linarith) hz)
    change (f.toHomeomorph.symm z).1.2 < -R
    have := (mono _ _ (er _ m1) kR).1 m2
    exact this.trans_le (min_le_left _ _)

def Meshed (g : Move Θ) (m : ℕ) : Prop :=
  ∀ j : ℤ, |j| ≤ m → upperSet (2 * j + 1) ⊆ g.toHomeomorph '' upperSet (2 * j - 4) ∧
    g.toHomeomorph '' upperSet (2 * j - 4) ⊆ upperSet (2 * j - 1)

theorem exists_meshed_zero (hq : 4 ≤ q) (σ : DiffStructure (lineModel q) (M × ℝ))
    (Γ : (stdLine q M).Concordance σ)
    (hΓ : Γ.total.AgreeNear (stdTotal q M) (edge q M)) :
    ∃ g : Move Γ.total, g.Bounded ∧ Meshed g 0 := by
  have c := compresses_upper (M := M) hq σ Γ hΓ
  have up : ∀ a b : ℝ, a ≤ b → (upperSet b : Set ((M × ℝ) × unitInterval)) ⊆ upperSet a :=
    fun a b h z hz => lt_of_le_of_lt h hz
  obtain ⟨h, hb, -, h1, h2⟩ := exists_insertion (isEndBasis_upperSet (Θ := Γ.total))
    ((c (-4)).mono (Subset.refl _) (show upperSet (-4 - 1) ⊆ upperSet (-5 : ℝ) by norm_num))
    ((c 1).mono (Subset.refl _) (up (-1) (1 - 1) (by norm_num)))
    ⟨-4, Subset.refl _⟩ ⟨-1, Subset.refl _⟩
  refine ⟨h, hb, fun j hj => ?_⟩
  have : j = 0 := by
    have := abs_le.1 hj
    push_cast at this
    omega
  subst this
  simp only [Int.cast_zero, mul_zero, zero_add, zero_sub]
  exact ⟨h1, h2⟩

theorem exists_meshed_succ (hq : 4 ≤ q) (σ : DiffStructure (lineModel q) (M × ℝ))
    (Γ : (stdLine q M).Concordance σ)
    (hΓ : Γ.total.AgreeNear (stdTotal q M) (edge q M)) (m : ℕ) (g : Move Γ.total)
    (gb : g.Bounded) (gm : Meshed g m) :
    ∃ g' : Move Γ.total, g'.Bounded ∧ Meshed g' (m + 1) ∧
      (∀ z : (M × ℝ) × unitInterval, -2 * (m : ℝ) - 4 < z.1.2 → z.1.2 ≤ 2 * (m : ℝ) - 4 →
        g'.toHomeomorph z = g.toHomeomorph z) ∧
      ∀ y : (M × ℝ) × unitInterval, -2 * (m : ℝ) + 1 < y.1.2 → y.1.2 ≤ 2 * (m : ℝ) - 1 →
        g'.toHomeomorph.symm y = g.toHomeomorph.symm y := by
  have cu := compresses_upper (M := M) hq σ Γ hΓ
  have cl := compresses_lower (M := M) hq σ Γ hΓ
  have bu := isEndBasis_upperSet (M := M) (q := q) (Θ := Γ.total)
  have bl := isEndBasis_lowerSet (M := M) (q := q) (Θ := Γ.total)
  have up : ∀ a b : ℝ, a ≤ b → (upperSet b : Set ((M × ℝ) × unitInterval)) ⊆ upperSet a :=
    fun a b h z hz => lt_of_le_of_lt h hz
  have low : ∀ (a : ℝ), ∃ S, (lowerSet S : Set ((M × ℝ) × unitInterval)) ⊆ (upperSet a)ᶜ :=
    fun a => ⟨-a, fun z hz h => by
      have h1 : z.1.2 < - -a := hz
      have h2 : a < z.1.2 := h
      linarith⟩
  have img : ∀ (a : ℝ), ∃ S, (upperSet S : Set ((M × ℝ) × unitInterval))
      ⊆ g.toHomeomorph '' upperSet a := fun a => by
    obtain ⟨S0, hS0⟩ := bu.fixed g gb
    refine ⟨max S0 a, fun z hz => ⟨z, up _ _ (le_max_right _ _) hz, ?_⟩⟩
    exact hS0 _ (le_max_left _ _) z hz
  have imgl : ∀ (a : ℝ), ∃ S, (lowerSet S : Set ((M × ℝ) × unitInterval))
      ⊆ g.toHomeomorph '' (upperSet a)ᶜ := fun a => by
    obtain ⟨S0, hS0⟩ := bl.fixed g gb
    obtain ⟨S1, hS1⟩ := low a
    refine ⟨max S0 S1, fun z hz => ⟨z, hS1 (bl.anti (le_max_right _ _) hz), ?_⟩⟩
    exact hS0 _ (le_max_left _ _) z hz
  have am : |(m : ℤ)| ≤ m := (Nat.abs_cast m).le
  have am' : |(-(m : ℤ))| ≤ m := by rw [abs_neg]; exact am
  have P1 := gm m am
  have P2 := gm (-(m : ℤ)) am'
  push_cast at P1 P2
  obtain ⟨fp, fpb, fpf, fp1, fp2⟩ := exists_insertion bu
    (((cu (2 * m - 2)).mono (Subset.refl _)
      (up (2 * (m : ℝ) - 4) (2 * m - 2 - 1) (by linarith))).conj bu g gb)
    ((cu (2 * m + 3)).mono (Subset.refl _) (up (2 * (m : ℝ) + 1) (2 * m + 3 - 1) (by linarith)))
    (img (2 * m - 2)) ⟨2 * m + 1, Subset.refl _⟩
  have fpA : ∀ z ∉ g.toHomeomorph '' upperSet (2 * (m : ℝ) - 4), fp.toHomeomorph z = z := by
    intro z hz
    exact fpf z hz fun h => hz (P1.1 h)
  obtain ⟨fm, fmb, fmf, fm1, fm2⟩ := exists_insertion bl
    (((cl (-2 * m - 6)).mono (Subset.refl _)
      (show (upperSet (-2 * (m : ℝ) - 6 + 1))ᶜ ⊆ (upperSet (-2 * (m : ℝ) - 4))ᶜ from
        compl_subset_compl.2 (up _ _ (by linarith)))).conj bl g gb)
    ((cl (-2 * m - 3)).mono (Subset.refl _)
      (show (upperSet (-2 * (m : ℝ) - 3 + 1))ᶜ ⊆ (upperSet (-2 * (m : ℝ) - 1))ᶜ from
        compl_subset_compl.2 (up _ _ (by linarith))))
    (imgl (-2 * m - 6)) (low (-2 * m - 1))
  have gc : ∀ S : Set ((M × ℝ) × unitInterval),
      g.toHomeomorph '' Sᶜ = (g.toHomeomorph '' S)ᶜ := fun S =>
    image_compl_eq g.toHomeomorph.bijective
  have fmc : ∀ S : Set ((M × ℝ) × unitInterval),
      fm.toHomeomorph '' Sᶜ = (fm.toHomeomorph '' S)ᶜ := fun S =>
    image_compl_eq fm.toHomeomorph.bijective
  have P2' : upperSet (-2 * (m : ℝ) + 1) ⊆ g.toHomeomorph '' upperSet (-2 * (m : ℝ) - 4)
      ∧ g.toHomeomorph '' upperSet (-2 * (m : ℝ) - 4) ⊆ upperSet (-2 * (m : ℝ) - 1) := by
    refine ⟨?_, ?_⟩
    · have := P2.1
      rwa [show -2 * (m : ℝ) + 1 = 2 * -(m : ℝ) + 1 by ring,
        show -2 * (m : ℝ) - 4 = 2 * -(m : ℝ) - 4 by ring]
    · have := P2.2
      rwa [show -2 * (m : ℝ) - 1 = 2 * -(m : ℝ) - 1 by ring,
        show -2 * (m : ℝ) - 4 = 2 * -(m : ℝ) - 4 by ring]
  have fmA : ∀ z ∈ g.toHomeomorph '' upperSet (-2 * (m : ℝ) - 4), fm.toHomeomorph z = z := by
    intro z hz
    have h1 : z ∉ g.toHomeomorph '' (upperSet (-2 * (m : ℝ) - 4))ᶜ := by
      rw [gc]
      exact fun h => h hz
    refine fmf z h1 fun h => h1 ?_
    rw [gc]
    exact fun h' => h (P2'.2 h')
  have fmid : ∀ S : Set ((M × ℝ) × unitInterval),
      S ⊆ g.toHomeomorph '' upperSet (-2 * (m : ℝ) - 4) → fm.toHomeomorph '' S = S := by
    intro S hS
    exact (image_congr fun z hz => fmA z (hS hz)).trans (image_id' S)
  set g' := (g.trans fp).trans fm with hg'
  have g'i : ∀ S : Set ((M × ℝ) × unitInterval), g'.toHomeomorph '' S
      = fm.toHomeomorph '' (fp.toHomeomorph '' (g.toHomeomorph '' S)) := fun S => by
    rw [← image_comp, ← image_comp]
    rfl
  have fpS : ∀ a : ℝ, a ≤ 2 * (m : ℝ) - 4 →
      fp.toHomeomorph '' (g.toHomeomorph '' upperSet a) = g.toHomeomorph '' upperSet a :=
    fun a ha => image_eq_of_fixes fp.toHomeomorph.toEquiv fpA (image_mono (up _ _ ha))
  refine ⟨g', Move.bounded_trans (Move.bounded_trans gb fpb) fmb, fun j hj => ?_,
    fun z h1 h2 => ?_, fun y h1 h2 => ?_⟩
  · have hj' := abs_le.1 hj
    push_cast at hj'
    rw [g'i]
    rcases lt_trichotomy j (-(m : ℤ) - 1) with h | h | h
    · omega
    · have e1 : (j : ℝ) = -(m : ℝ) - 1 := by
        rw [h]
        push_cast
        ring
      rw [show 2 * (j : ℝ) - 4 = -2 * (m : ℝ) - 6 by rw [e1]; ring,
        show 2 * (j : ℝ) + 1 = -2 * (m : ℝ) - 1 by rw [e1]; ring,
        show 2 * (j : ℝ) - 1 = -2 * (m : ℝ) - 3 by rw [e1]; ring,
        fpS _ (by linarith)]
      have key : fm.toHomeomorph '' (g.toHomeomorph '' upperSet (-2 * (m : ℝ) - 6))
          = (fm.toHomeomorph '' (g.toHomeomorph '' (upperSet (-2 * (m : ℝ) - 6))ᶜ))ᶜ := by
        rw [gc, fmc, compl_compl]
      rw [key]
      exact ⟨subset_compl_comm.1 fm2, compl_subset_comm.1 fm1⟩
    · rcases lt_or_eq_of_le (show j ≤ (m : ℤ) + 1 by omega) with h' | h'
      · have jm : |j| ≤ m := abs_le.2 ⟨by omega, by omega⟩
        have j1 : (j : ℝ) ≤ m := by exact_mod_cast (show j ≤ (m : ℤ) by omega)
        have j2 : -(m : ℝ) ≤ j := by exact_mod_cast (show -(m : ℤ) ≤ j by omega)
        rw [fpS _ (by linarith), fmid _ (image_mono (up _ _ (by linarith)))]
        exact gm j jm
      · have e1 : (j : ℝ) = (m : ℝ) + 1 := by
          rw [h']
          push_cast
          ring
        rw [show 2 * (j : ℝ) - 4 = 2 * (m : ℝ) - 2 by rw [e1]; ring,
          show 2 * (j : ℝ) + 1 = 2 * (m : ℝ) + 3 by rw [e1]; ring,
          show 2 * (j : ℝ) - 1 = 2 * (m : ℝ) + 1 by rw [e1]; ring]
        have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
        rw [fmid _ (fp2.trans ((up _ _ (by linarith)).trans P2'.1))]
        exact ⟨fp1, fp2⟩
  · change fm.toHomeomorph (fp.toHomeomorph (g.toHomeomorph z)) = g.toHomeomorph z
    have a : g.toHomeomorph z ∉ g.toHomeomorph '' upperSet (2 * (m : ℝ) - 4) := by
      rw [g.toHomeomorph.injective.mem_set_image]
      exact not_lt.2 h2
    rw [fpA _ a]
    exact fmA _ (mem_image_of_mem _ h1)
  · refine g'.toHomeomorph.injective ?_
    rw [g'.toHomeomorph.apply_symm_apply]
    change y = fm.toHomeomorph (fp.toHomeomorph (g.toHomeomorph (g.toHomeomorph.symm y)))
    rw [g.toHomeomorph.apply_symm_apply]
    have a : y ∉ g.toHomeomorph '' upperSet (2 * (m : ℝ) - 4) := fun h =>
      absurd (P1.2 h) (not_lt.2 h2)
    rw [fpA _ a, fmA _ (P2'.1 h1)]

theorem exists_translation (hq : 4 ≤ q) (σ : DiffStructure (lineModel q) (M × ℝ))
    (Γ : (stdLine q M).Concordance σ)
    (hΓ : Γ.total.AgreeNear (stdTotal q M) (edge q M)) :
    ∃ T : Move Γ.total, ∀ z, z.1.2 + 1 < (T.toHomeomorph z).1.2 ∧
      (T.toHomeomorph z).1.2 < z.1.2 + 7 := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨m0⟩⟩
  · exact ⟨Move.refl _, fun z => (hM.false z.1.1).elim⟩
  obtain ⟨g0, g0b, g0m⟩ := exists_meshed_zero (M := M) hq σ Γ hΓ
  have step := exists_meshed_succ (M := M) hq σ Γ hΓ
  choose nx nxb nxm nxs nxi using step
  obtain ⟨G, G0, Gs⟩ : ∃ G : ℕ → {g : Move Γ.total // g.Bounded}, G 0 = ⟨g0, g0b⟩ ∧
      ∀ m, ∀ h : Meshed (G m).1 m, G (m + 1) =
        ⟨nx m (G m).1 (G m).2 h, nxb m (G m).1 (G m).2 h⟩ := by
    classical
    let F : ℕ → {g : Move Γ.total // g.Bounded} := fun m =>
      Nat.rec ⟨g0, g0b⟩ (fun m g => if h : Meshed g.1 m then
        ⟨nx m g.1 g.2 h, nxb m g.1 g.2 h⟩ else g) m
    exact ⟨F, rfl, fun m h => dite_eq_left h⟩
  have Gm : ∀ m, Meshed (G m).1 m := by
    intro m
    induction m with
    | zero =>
      rw [G0]
      exact g0m
    | succ m ih =>
      rw [Gs m ih]
      exact nxm m _ _ ih
  have stab : ∀ m m' : ℕ, m ≤ m' → ∀ z : (M × ℝ) × unitInterval, -2 * (m : ℝ) - 4 < z.1.2 →
      z.1.2 ≤ 2 * (m : ℝ) - 4 → (G m').1.toHomeomorph z = (G m).1.toHomeomorph z := by
    intro m m' h z h1 h2
    induction m', h using Nat.le_induction with
    | base => rfl
    | succ m' h ih =>
      have c : (m : ℝ) ≤ m' := by exact_mod_cast h
      rw [Gs m' (Gm m'), ← ih]
      exact nxs m' _ _ (Gm m') z (by linarith) (by linarith)
  have stabi : ∀ m m' : ℕ, m ≤ m' → ∀ y : (M × ℝ) × unitInterval, -2 * (m : ℝ) + 1 < y.1.2 →
      y.1.2 ≤ 2 * (m : ℝ) - 1 →
      (G m').1.toHomeomorph.symm y = (G m).1.toHomeomorph.symm y := by
    intro m m' h y h1 h2
    induction m', h using Nat.le_induction with
    | base => rfl
    | succ m' h ih =>
      have c : (m : ℝ) ≤ m' := by exact_mod_cast h
      rw [Gs m' (Gm m'), ← ih]
      exact nxi m' _ _ (Gm m') y (by linarith) (by linarith)
  set N : ℝ → ℕ := fun t => ⌈|t|⌉₊ + 3 with hN
  have Nt : ∀ t : ℝ, |t| + 3 ≤ (N t : ℝ) := fun t => by
    have := Nat.le_ceil |t|
    simp only [hN, Nat.cast_add, Nat.cast_ofNat]
    linarith
  have range1 : ∀ (t : ℝ) (m : ℕ), |t| + 3 ≤ (m : ℝ) →
      -2 * (m : ℝ) - 4 < t ∧ t ≤ 2 * (m : ℝ) - 4 := by
    intro t m h
    have h1 := le_abs_self t
    have h2 := neg_abs_le t
    have h3 := abs_nonneg t
    constructor <;> linarith
  have range2 : ∀ (t : ℝ) (m : ℕ), |t| + 3 ≤ (m : ℝ) →
      -2 * (m : ℝ) + 1 < t ∧ t ≤ 2 * (m : ℝ) - 1 := by
    intro t m h
    have h1 := le_abs_self t
    have h2 := neg_abs_le t
    have h3 := abs_nonneg t
    constructor <;> linarith
  set T : (M × ℝ) × unitInterval → (M × ℝ) × unitInterval :=
    fun z => (G (N z.1.2)).1.toHomeomorph z with hT
  set T' : (M × ℝ) × unitInterval → (M × ℝ) × unitInterval :=
    fun z => (G (N z.1.2)).1.toHomeomorph.symm z with hT'
  have Teq : ∀ z : (M × ℝ) × unitInterval, ∀ m, N z.1.2 ≤ m →
      T z = (G m).1.toHomeomorph z := fun z m hm => by
    have r := range1 z.1.2 _ (Nt z.1.2)
    exact (stab _ _ hm z r.1 r.2).symm
  have T'eq : ∀ z : (M × ℝ) × unitInterval, ∀ m, N z.1.2 ≤ m →
      T' z = (G m).1.toHomeomorph.symm z := fun z m hm => by
    have r := range2 z.1.2 _ (Nt z.1.2)
    exact (stabi _ _ hm z r.1 r.2).symm
  have T'T : ∀ z, T' (T z) = z := fun z => by
    set m := max (N z.1.2) (N (T z).1.2) with hm
    rw [T'eq (T z) m (le_max_right _ _), Teq z m (le_max_left _ _)]
    exact (G m).1.toHomeomorph.symm_apply_apply z
  have TT' : ∀ z, T (T' z) = z := fun z => by
    set m := max (N z.1.2) (N (T' z).1.2) with hm
    rw [Teq (T' z) m (le_max_right _ _), T'eq z m (le_max_left _ _)]
    exact (G m).1.toHomeomorph.apply_symm_apply z
  have tc : Continuous fun z : (M × ℝ) × unitInterval => z.1.2 :=
    continuous_snd.comp continuous_fst
  have near : ∀ z w : (M × ℝ) × unitInterval, |w.1.2| < |z.1.2| + 1 →
      N w.1.2 ≤ N z.1.2 + 1 := by
    intro z w h
    have h1 : ⌈|w.1.2|⌉₊ ≤ ⌈|z.1.2| + 1⌉₊ := Nat.ceil_mono h.le
    rw [Nat.ceil_add_one (abs_nonneg _)] at h1
    simp only [hN]
    omega
  have nbhd : ∀ z : (M × ℝ) × unitInterval, ∃ s : Set ((M × ℝ) × unitInterval), IsOpen s ∧
      z ∈ s ∧ EqOn T (G (N z.1.2 + 1)).1.toHomeomorph s ∧
      EqOn T' (G (N z.1.2 + 1)).1.toHomeomorph.symm s := by
    intro z
    refine ⟨{w | |w.1.2| < |z.1.2| + 1}, isOpen_lt tc.abs continuous_const, lt_add_one |z.1.2|,
      fun w hw => ?_, fun w hw => ?_⟩
    · exact Teq w _ (near z w hw)
    · exact T'eq w _ (near z w hw)
  have Ts : Γ.total.Smooth Γ.total T := smooth_of_locally fun z => by
    obtain ⟨s, so, zs, e1, -⟩ := nbhd z
    exact ⟨s, so, zs, ((G _).1.smooth.smoothOn s).congr_fun e1⟩
  have T's : Γ.total.Smooth Γ.total T' := smooth_of_locally fun z => by
    obtain ⟨s, so, zs, -, e2⟩ := nbhd z
    exact ⟨s, so, zs, ((G _).1.smooth_symm.smoothOn s).congr_fun e2⟩
  set pt : ℝ → (M × ℝ) × unitInterval := fun t => ((m0, t), 0) with hpt
  have ptE : ∀ t, pt t ∈ edge q M := fun t => Or.inr ⟨mem_univ _, rfl⟩
  have ptc : Continuous pt := (continuous_const.prodMk continuous_id).prodMk continuous_const
  set φ : ℝ → ℝ := fun t => (T (pt t)).1.2 with hφ
  set ψ : ℝ → ℝ := fun t => (T' (pt t)).1.2 with hψ
  have Tedge : ∀ z ∈ edge q M, T z = ((z.1.1, φ z.1.2), z.2) := by
    intro z hz
    have h1 : T z = ((z.1.1, (G (N z.1.2)).1.shift z.1.2), z.2) :=
      (G (N z.1.2)).1.map_edge z hz
    have h2 : φ z.1.2 = (G (N z.1.2)).1.shift z.1.2 := by
      change ((G (N z.1.2)).1.toHomeomorph (pt z.1.2)).1.2 = _
      rw [(G (N z.1.2)).1.map_edge _ (ptE _)]
    rw [h1, h2]
  have T'edge : ∀ z ∈ edge q M, T' z = ((z.1.1, ψ z.1.2), z.2) := by
    intro z hz
    have h1 : T' z = ((z.1.1, (G (N z.1.2)).1.shift.symm z.1.2), z.2) :=
      (G (N z.1.2)).1.symm_edge hz
    have h2 : ψ z.1.2 = (G (N z.1.2)).1.shift.symm z.1.2 := by
      change ((G (N z.1.2)).1.toHomeomorph.symm (pt z.1.2)).1.2 = _
      rw [(G (N z.1.2)).1.symm_edge (ptE _)]
    rw [h1, h2]
  have Tpt : ∀ t, T (pt t) = pt (φ t) := fun t => Tedge _ (ptE t)
  have T'pt : ∀ t, T' (pt t) = pt (ψ t) := fun t => T'edge _ (ptE t)
  let Φ : ℝ ≃ₜ ℝ :=
    { toFun := φ
      invFun := ψ
      left_inv := fun t => by
        have := T'T (pt t)
        rw [Tpt, T'pt] at this
        exact congrArg (fun z => z.1.2) this
      right_inv := fun t => by
        have := TT' (pt t)
        rw [T'pt, Tpt] at this
        exact congrArg (fun z => z.1.2) this
      continuous_toFun := tc.comp (Ts.continuous.comp ptc)
      continuous_invFun := tc.comp (T's.continuous.comp ptc) }
  let Tm : Move Γ.total :=
    { toHomeomorph :=
        { toFun := T
          invFun := T'
          left_inv := T'T
          right_inv := TT'
          continuous_toFun := Ts.continuous
          continuous_invFun := T's.continuous }
      smooth := Ts
      smooth_symm := T's
      shift := Φ
      map_edge := Tedge }
  refine ⟨Tm, fun z => ?_⟩
  change z.1.2 + 1 < (T z).1.2 ∧ (T z).1.2 < z.1.2 + 7
  have big : ∀ j : ℤ, ∃ m : ℕ, N z.1.2 ≤ m ∧ |j| ≤ (m : ℤ) := fun j =>
    ⟨max (N z.1.2) j.natAbs, le_max_left _ _, by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast le_max_right _ _⟩
  constructor
  · set j : ℤ := ⌈(z.1.2 + 2) / 2⌉ with hj
    have j1 := Int.le_ceil ((z.1.2 + 2) / 2)
    have j2 := Int.ceil_lt_add_one ((z.1.2 + 2) / 2)
    rw [← hj] at j1 j2
    obtain ⟨m, m1, m2⟩ := big j
    have h : (T z).1.2 ∈ Ioi (2 * (j : ℝ) - 1) := by
      rw [Teq z m m1]
      exact (Gm m j m2).2 (mem_image_of_mem _
        (show 2 * (j : ℝ) - 4 < z.1.2 by linarith))
    have h : 2 * (j : ℝ) - 1 < (T z).1.2 := h
    linarith
  · set j : ℤ := ⌈(z.1.2 + 4) / 2⌉ with hj
    have j1 := Int.le_ceil ((z.1.2 + 4) / 2)
    have j2 := Int.ceil_lt_add_one ((z.1.2 + 4) / 2)
    rw [← hj] at j1 j2
    obtain ⟨m, m1, m2⟩ := big j
    have h : (T z).1.2 ≤ 2 * (j : ℝ) + 1 := by
      refine not_lt.1 fun h => ?_
      obtain ⟨w, hw, e⟩ := (Gm m j m2).1 (show T z ∈ upperSet (2 * (j : ℝ) + 1) from h)
      rw [Teq z m m1] at e
      have : w = z := (G m).1.toHomeomorph.injective e
      rw [this] at hw
      have hw : 2 * (j : ℝ) - 4 < z.1.2 := hw
      linarith
    linarith

end Novikov.EndCobordism
