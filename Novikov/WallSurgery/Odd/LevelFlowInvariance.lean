module

public import Novikov.WallSurgery.Odd.LevelFlowAmbient

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff NNReal

namespace Novikov.WallSurgery.Odd

open Novikov.SmoothCobordism

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

theorem mem_closure_interior_total (x : c.total) :
    x ∈ closure {y | (cobordismModel (k + 1)).IsInteriorPoint y} := by
  set I := cobordismModel (k + 1) with hI
  set φ := extChartAt I x with hφ
  set z := φ x with hz
  set v := faceVector k 0 + faceVector k 1 with hv
  have hzr : z ∈ range I := extChartAt_target_subset_range x (mem_extChartAt_target x)
  have hℓ : ∀ (s : ℝ) (i : Fin 2), faceCoordinate k i (z + s • v) = faceCoordinate k i z + s := by
    intro s i
    have h : faceCoordinate k i v = 1 := by
      rw [hv, map_add, faceCoordinate_faceVector, faceCoordinate_faceVector]
      fin_cases i <;> simp
    rw [map_add, map_smul, h, smul_eq_mul, mul_one]
  have hint : ∀ s > (0 : ℝ), z + s • v ∈ interior (range I) := by
    intro s hs
    have hO : IsOpen {w | 0 < faceCoordinate k 0 w ∧ 0 < faceCoordinate k 1 w} :=
      (isOpen_lt continuous_const (faceCoordinate k 0).continuous).inter
        (isOpen_lt continuous_const (faceCoordinate k 1).continuous)
    refine mem_interior.2 ⟨_, fun w hw => ?_, hO, ?_⟩
    · rw [range_cobordismModel_eq_quadrant]
      exact ⟨le_of_lt hw.1, le_of_lt hw.2⟩
    · rw [range_cobordismModel_eq_quadrant] at hzr
      exact ⟨by rw [hℓ]; linarith [hzr.1], by rw [hℓ]; linarith [hzr.2]⟩
  have hc : Tendsto (fun s : ℝ => z + s • v) (𝓝[>] 0) (𝓝[range I] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h : Continuous fun s : ℝ => z + s • v := by fun_prop
      have h' := h.tendsto 0
      rw [zero_smul, add_zero] at h'
      exact h'.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs using interior_subset (hint s hs)
  have htg : ∀ᶠ s : ℝ in 𝓝[>] 0, z + s • v ∈ φ.target :=
    hc.eventually (extChartAt_target_mem_nhdsWithin x)
  have hlim : Tendsto (fun s : ℝ => φ.symm (z + s • v)) (𝓝[>] 0) (𝓝 x) := by
    have h1 : ContinuousWithinAt φ.symm (range I) z :=
      (continuousOn_extChartAt_symm (I := I) x z (mem_extChartAt_target x)).mono_of_mem_nhdsWithin
        (extChartAt_target_mem_nhdsWithin x)
    have h2 := h1.tendsto.comp hc
    rwa [show φ.symm z = x from extChartAt_to_inv x] at h2
  refine mem_closure_of_tendsto hlim ?_
  filter_upwards [htg, self_mem_nhdsWithin] with s hs hs0
  have hsrc : φ.symm (z + s • v) ∈ (chartAt (ModelProd (ManifoldHalfSpace (k + 1))
      (EuclideanHalfSpace 1)) x).source := by
    rw [← extChartAt_source I]
    exact φ.map_target hs
  change I.IsInteriorPoint (φ.symm (z + s • v))
  refine (I.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas _ x) hsrc).2 ?_
  change φ (φ.symm (z + s • v)) ∈ interior φ.target
  rw [φ.right_inv hs, hφ, extChartAt_target, interior_inter]
  refine ⟨?_, hint s hs0⟩
  have hs' : z + s • v ∈ I.symm ⁻¹' (chartAt (ModelProd (ManifoldHalfSpace (k + 1))
      (EuclideanHalfSpace 1)) x).target := by
    rw [hφ, extChartAt_target] at hs
    exact hs.1
  exact interior_maximal Subset.rfl ((chartAt _ x).open_target.preimage I.continuous_symm) hs'

theorem hasDerivWithinAt_comp_ambient {N : ℕ} {e : c.total → EuclideanSpace ℝ (Fin N)}
    (he : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e)
    {γ : ℝ → c.total} {s : Set ℝ} {t : ℝ} {v : TangentSpace (cobordismModel (k + 1)) (γ t)}
    (h : HasMFDerivWithinAt 𝓘(ℝ) (cobordismModel (k + 1)) γ s t
      ((1 : ℝ →L[ℝ] ℝ).smulRight v)) :
    HasDerivWithinAt (fun r => e (γ r)) (show EuclideanSpace ℝ (Fin N) from
      mfderiv (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e (γ t) v) s t := by
  have h1 := (he.mdifferentiableAt (x := γ t) (by simp)).hasMFDerivAt.comp_hasMFDerivWithinAt t h
  have h2 : HasFDerivWithinAt (𝕜 := ℝ) (fun r => e (γ r))
      (show ℝ →L[ℝ] EuclideanSpace ℝ (Fin N) from
        (mfderiv (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e (γ t)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight v)) s t :=
    hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h1
  refine h2.hasDerivWithinAt.congr_deriv ?_
  change mfderiv (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e (γ t)
    ((1 : ℝ) • v) = _
  rw [one_smul]

theorem ambient_solution_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {F : E → E}
    {K : ℝ≥0} (hF : LipschitzWith K F) {α β : ℝ → E} {a b : ℝ}
    (hα : ∀ t ∈ Icc a b, HasDerivWithinAt α (F (α t)) (Icc a b) t)
    (hβ : ∀ t ∈ Icc a b, HasDerivWithinAt β (F (β t)) (Icc a b) t) (h : α a = β a) :
    EqOn α β (Icc a b) := by
  have right : ∀ γ : ℝ → E, (∀ t ∈ Icc a b, HasDerivWithinAt γ (F (γ t)) (Icc a b) t) →
      ∀ t ∈ Ico a b, HasDerivWithinAt γ (F (γ t)) (Ici t) t := fun γ hγ t ht =>
    (hγ t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem ht)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun _ => F) (s := fun _ => univ) (K := K)
    (fun _ _ => hF.lipschitzOnWith) (fun t ht => (hα t ht).continuousWithinAt) (right α hα)
    (fun _ _ => mem_univ _) (fun t ht => (hβ t ht).continuousWithinAt) (right β hβ)
    (fun _ _ => mem_univ _) h

theorem flow_mem_range_of_rate {N : ℕ} {e : c.total → EuclideanSpace ℝ (Fin N)}
    (he : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e)
    (hemb : IsClosedEmbedding e)
    (hinj : ∀ x, Injective (mfderiv (cobordismModel (k + 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x))
    (W : Π x : c.total, TangentSpace (cobordismModel (k + 1)) x)
    (hW : ContMDiff (cobordismModel (k + 1)) (cobordismModel (k + 1)).tangent ∞
      fun x => (⟨x, W x⟩ : TangentBundle (cobordismModel (k + 1)) c.total))
    (h : c.total → ℝ) (hh : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ h)
    (hint : ∀ x, (cobordismModel (k + 1)).IsInteriorPoint x → h x ∈ Ioo (0 : ℝ) 1)
    (hbd : ∀ x, (cobordismModel (k + 1)).IsBoundaryPoint x → h x ∈ Ioo (0 : ℝ) 1 →
      x ∈ range c.side)
    (hrate : ∀ x, (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) h x (W x)) ∈ Icc (0 : ℝ) 1)
    (hside : ∀ y ∈ range c.side, h y < 1 → ∃ γ : ℝ → c.total, γ 0 = y ∧
      IsMIntegralCurveOn γ W (Icc 0 (1 - h y)))
    {F : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)} {K : ℝ≥0} (hF : LipschitzWith K F)
    (hFe : ∀ x, F (e x) = mfderiv (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x
      (W x))
    {Θ : EuclideanSpace ℝ (Fin N) → ℝ → EuclideanSpace ℝ (Fin N)}
    (hΘc : ∀ t, Continuous fun q => Θ q t) (hΘ0 : ∀ q, Θ q 0 = q)
    (hΘ : ∀ q t, HasDerivAt (Θ q) (F (Θ q t)) t) (x : c.total) {t : ℝ}
    (ht : t ∈ Icc 0 (1 - h x)) : Θ (e x) t ∈ range e := by
  have hR : IsClosed (range e) := hemb.isClosed_range
  obtain ⟨H, hH, -, hHe⟩ := exists_ambient_extension he hemb hinj h hh
  have hΘt : ∀ q, Continuous (Θ q) := fun q =>
    continuous_iff_continuousAt.2 fun t => (hΘ q t).continuousAt
  have hdH : ∀ z, fderiv ℝ H (e z) (F (e z)) =
      (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) h z (W z)) := by
    intro z
    have e1 : H ∘ e = h := funext hHe
    have h1 := mfderiv_comp z (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin N))) (g := H) (f := e)
      ((hH.contMDiff).mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp))
    rw [e1, mfderiv_eq_fderiv] at h1
    rw [hFe z]
    exact (DFunLike.congr_fun h1 (W z)).symm
  have main : ∀ x, (cobordismModel (k + 1)).IsInteriorPoint x → ∀ t ∈ Icc 0 (1 - h x),
      Θ (e x) t ∈ range e := by
    intro x hx t ht
    have hx01 := hint x hx
    set s : Set ℝ := {t | ∀ r ∈ Icc 0 t, Θ (e x) r ∈ range e} with hs
    have hsc : IsClosed s := by
      rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro t ht
      simp only [hs, mem_compl_iff, mem_ofPred_eq, not_forall] at ht
      obtain ⟨r, hr, hrn⟩ := ht
      rcases hr.2.lt_or_eq with hlt | rfl
      · filter_upwards [Ioi_mem_nhds hlt] with t' ht' hmem
        exact hrn (hmem r ⟨hr.1, le_of_lt ht'⟩)
      · have h0 : r ≠ 0 := fun h0 => hrn (by rw [h0, hΘ0]; exact mem_range_self x)
        have hpos : 0 < r := lt_of_le_of_ne hr.1 h0.symm
        filter_upwards [(hΘt (e x)).continuousAt.preimage_mem_nhds (hR.isOpen_compl.mem_nhds hrn),
          Ioi_mem_nhds hpos] with t' h1 h2 hmem
        exact h1 (hmem t' ⟨le_of_lt h2, le_rfl⟩)
    have hsub : Icc 0 (1 - h x) ⊆ s := by
      refine (hsc.inter isClosed_Icc).Icc_subset_of_forall_mem_nhdsWithin ?_ ?_
      · intro r hr
        have : r = 0 := le_antisymm hr.2 hr.1
        rw [this, hΘ0]
        exact mem_range_self x
      rintro a ⟨has, ha0, haT⟩
      obtain ⟨y, hy⟩ := has a ⟨ha0, le_rfl⟩
      have hval : h y ∈ Icc (h x) (h x + a) := by
        have hd : ∀ r ∈ Icc 0 a, HasDerivAt (fun r => H (Θ (e x) r))
            (fderiv ℝ H (Θ (e x) r) (F (Θ (e x) r))) r := fun r _ =>
          ((hH.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt r (hΘ (e x) r)
        have hb : ∀ r ∈ Icc 0 a, fderiv ℝ H (Θ (e x) r) (F (Θ (e x) r)) ∈ Icc (0 : ℝ) 1 := by
          intro r hr
          obtain ⟨z, hz⟩ := has r hr
          rw [← hz, hdH]
          exact hrate z
        have hcont : ContinuousOn (fun r => H (Θ (e x) r)) (Icc 0 a) := fun r hr =>
          (hd r hr).continuousAt.continuousWithinAt
        have m1 : MonotoneOn (fun r => H (Θ (e x) r)) (Icc 0 a) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hcont
            (fun r hr => (hd r (interior_subset hr)).hasDerivWithinAt)
            fun r hr => (hb r (interior_subset hr)).1
        have m2 : MonotoneOn (fun r => r - H (Θ (e x) r)) (Icc 0 a) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
            (continuousOn_id.sub hcont)
            (fun r hr => ((hasDerivAt_id r).sub (hd r (interior_subset hr))).hasDerivWithinAt)
            fun r hr => sub_nonneg.2 (hb r (interior_subset hr)).2
        have h1 := m1 (left_mem_Icc.2 ha0) (right_mem_Icc.2 ha0) ha0
        have h2 := m2 (left_mem_Icc.2 ha0) (right_mem_Icc.2 ha0) ha0
        simp only [hΘ0, ← hy, hHe] at h1 h2
        exact ⟨h1, by linarith⟩
      have hyI : h y ∈ Ioo (0 : ℝ) 1 := ⟨hx01.1.trans_le hval.1, by linarith [hval.2]⟩
      have extend : ∀ (δ : ℝ) (β : ℝ → c.total), 0 < δ → β a = y →
          (∀ r ∈ Icc a (a + δ), HasDerivWithinAt (fun r => e (β r)) (F (e (β r)))
            (Icc a (a + δ)) r) → s ∈ 𝓝[>] a := by
        intro δ β hδ hβ hβd
        have heq := ambient_solution_unique hF (α := Θ (e x)) (β := fun r => e (β r))
          (fun r _ => (hΘ (e x) r).hasDerivWithinAt) hβd (by rw [hβ, hy])
        filter_upwards [Ioo_mem_nhdsGT (show a < a + δ by linarith)] with b hb r hr
        rcases le_or_gt r a with h1 | h1
        · exact has r ⟨hr.1, h1⟩
        · rw [heq ⟨le_of_lt h1, hr.2.trans (le_of_lt hb.2)⟩]
          exact mem_range_self _
      rcases (cobordismModel (k + 1)).isInteriorPoint_or_isBoundaryPoint y with hyi | hyb
      · obtain ⟨γ, hγ0, hγ⟩ := exists_isMIntegralCurveAt_of_contMDiffAt (v := W) a
          (hW.contMDiffAt.of_le (by exact_mod_cast le_top)) hyi
        obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hγ
        refine extend (δ / 2) γ (half_pos hδ) hγ0 fun r hr => ?_
        have hr' : dist r a < δ := by
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]
          linarith [hr.2]
        have hd := hasDerivWithinAt_comp_ambient he (s := Icc a (a + δ / 2))
          (hball hr').hasMFDerivWithinAt
        rwa [← hFe] at hd
      · obtain ⟨γ, hγ0, hγ⟩ := hside y (hbd y hyb hyI) hyI.2
        have hδ : 0 < 1 - h y := by linarith [hyI.2]
        refine extend (1 - h y) (fun r => γ (r - a)) hδ (by rw [sub_self, hγ0]) fun r hr => ?_
        have hr' : r - a ∈ Icc 0 (1 - h y) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
        have hd := hasDerivWithinAt_comp_ambient he (hγ (r - a) hr')
        rw [← hFe] at hd
        have hs := hd.scomp r ((hasDerivAt_id r).sub_const a).hasDerivWithinAt
          (show MapsTo (fun r => r - a) (Icc a (a + (1 - h y))) (Icc 0 (1 - h y)) from
            fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩)
        rw [one_smul] at hs
        exact hs
    exact hsub ht t ⟨ht.1, le_rfl⟩
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · rw [← h0, hΘ0]
    exact mem_range_self x
  have below : ∀ r, 0 ≤ r → r < 1 - h x → Θ (e x) r ∈ range e := by
    intro r hr0 hr
    have hU : IsOpen {z : c.total | r < 1 - h z} :=
      isOpen_lt continuous_const (continuous_const.sub hh.continuous)
    have hcl : x ∈ closure ({z : c.total | r < 1 - h z} ∩
        {y | (cobordismModel (k + 1)).IsInteriorPoint y}) :=
      hU.inter_closure ⟨hr, mem_closure_interior_total x⟩
    have hsub : {z : c.total | r < 1 - h z} ∩ {y | (cobordismModel (k + 1)).IsInteriorPoint y} ⊆
        (fun z => Θ (e z) r) ⁻¹' range e := fun z hz =>
      main z hz.2 r ⟨hr0, le_of_lt hz.1⟩
    exact closure_minimal hsub (hR.preimage ((hΘc r).comp he.continuous)) hcl
  have hpos : 0 < 1 - h x := h0.trans_le ht.2
  have hmem : t ∈ closure (Ico 0 (1 - h x)) := by
    rw [closure_Ico hpos.ne]
    exact ht
  exact closure_minimal (s := Ico 0 (1 - h x)) (t := (Θ (e x)) ⁻¹' range e)
    (fun r hr => below r hr.1 hr.2) (hR.preimage (hΘt (e x))) hmem

theorem contMDiffOn_of_comp_ambient {N : ℕ} {e : c.total → EuclideanSpace ℝ (Fin N)}
    (he : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e)
    (hemb : IsClosedEmbedding e)
    (hinj : ∀ x, Injective (mfderiv (cobordismModel (k + 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x))
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {f : M → EuclideanSpace ℝ (Fin N)} (hf : ContMDiff J 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ f)
    {g : M → c.total} {s : Set M} (h : ∀ z ∈ s, e (g z) = f z) :
    ContMDiffOn J (cobordismModel (k + 1)) ∞ g s := by
  intro z₀ hz₀
  set I := cobordismModel (k + 1) with hI
  set y := g z₀ with hy
  obtain ⟨ρ, O, hO, hyO, hρ, hρe⟩ := exists_chart_retraction he hinj y
  have hgc : ContinuousWithinAt g s z₀ := by
    refine hemb.isEmbedding.continuousWithinAt_iff.2 ?_
    exact (hf.continuous.continuousWithinAt (x := z₀)).congr h (h z₀ hz₀)
  set U : Set c.total := {w | ρ (e w) = extChartAt I y w} ∩ (extChartAt I y).source with hU
  have hUn : U ∈ 𝓝 y := inter_mem hρe (extChartAt_source_mem_nhds y)
  have hev : ∀ᶠ z in 𝓝[s] z₀, g z ∈ U := hgc.tendsto.eventually hUn
  have hfO : f z₀ ∈ O := by
    rw [← h z₀ hz₀]
    exact hyO
  have h1 : ContMDiffWithinAt J 𝓘(ℝ, cobordismSpace (k + 1)) ∞ (ρ ∘ f) s z₀ :=
    ((hρ.contMDiffOn.contMDiffAt (hO.mem_nhds hfO)).comp z₀ hf.contMDiffAt).contMDiffWithinAt
  set t : Set M := s ∩ {z | g z ∈ U} with ht
  have htn : t ∈ 𝓝[s] z₀ := inter_mem self_mem_nhdsWithin hev
  have hρz : (ρ ∘ f) z₀ = extChartAt I y y := by
    change ρ (f z₀) = _
    rw [← h z₀ hz₀]
    exact (mem_of_mem_nhds hUn).1
  have h2 : ContMDiffWithinAt 𝓘(ℝ, cobordismSpace (k + 1)) I ∞ (extChartAt I y).symm
      (extChartAt I y).target ((ρ ∘ f) z₀) := by
    rw [hρz]
    exact contMDiffOn_extChartAt_symm y _ (mem_extChartAt_target y)
  have h3 : ContMDiffWithinAt J I ∞ ((extChartAt I y).symm ∘ (ρ ∘ f)) t z₀ := by
    refine h2.comp z₀ (h1.mono inter_subset_left) fun z hz => ?_
    change ρ (f z) ∈ (extChartAt I y).target
    rw [← h z hz.1, hz.2.1]
    exact (extChartAt I y).map_source hz.2.2
  refine (h3.congr (fun z hz => ?_) ?_).mono_of_mem_nhdsWithin htn
  · change g z = (extChartAt I y).symm (ρ (f z))
    rw [← h z hz.1, hz.2.1, (extChartAt I y).left_inv hz.2.2]
  · change y = (extChartAt I y).symm (ρ (f z₀))
    change ρ (f z₀) = extChartAt I y y at hρz
    rw [hρz, extChartAt_to_inv]

end Novikov.WallSurgery.Odd
