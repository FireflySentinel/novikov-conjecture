module

public import Novikov.SmoothCobordism.MorseExistence.Function
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

@[expose] public section

noncomputable section

open Set Function Filter Topology Module Bundle Metric MeasureTheory
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.MorseExistence

universe u

def Good {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : E → ℝ) (z : E) : Prop :=
  fderiv ℝ g z = 0 → Injective (fderiv ℝ (fderiv ℝ g) z)

theorem exists_mem_forall_good_add {k : ℕ} {g : Model k → ℝ} {O : Set (Model k)} (hO : IsOpen O)
    (hg : ContDiffOn ℝ ∞ g O) {S : Set (Model k →L[ℝ] ℝ)} (hS : S ∈ 𝓝 0) :
    ∃ L ∈ S, ∀ z ∈ O, Good (fun y => g y + L y) z := by
  let : MeasurableSpace (Model k) := borel _
  have : BorelSpace (Model k) := ⟨rfl⟩
  set e : (Model k →L[ℝ] ℝ) ≃L[ℝ] Model k := ContinuousLinearEquiv.ofFinrankEq (by
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Model k) (F' := ℝ)).finrank_eq]
    exact Module.finrank_linearMap_self ℝ ℝ (Model k)) with he
  have hdg : ∀ z ∈ O, DifferentiableAt ℝ g z := fun z hz =>
    (hg.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hddg : ∀ z ∈ O, HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) z) z := fun z hz =>
    (((hg.contDiffAt (hO.mem_nhds hz)).fderiv_right (m := ∞) (by simp)).differentiableAt
      (by simp)).hasFDerivAt
  set C : Set (Model k) := {z | z ∈ O ∧ ¬Injective (fderiv ℝ (fderiv ℝ g) z)} with hC
  have hnull : Measure.addHaar ((fun z => e (fderiv ℝ g z)) '' C) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero Measure.addHaar
      (f' := fun z => e.toContinuousLinearMap.comp (fderiv ℝ (fderiv ℝ g) z))
      (fun z hz => (e.hasFDerivAt.comp z (hddg z hz.1)).hasFDerivWithinAt) fun z hz => ?_
    refine LinearMap.det_eq_zero_iff_ker_ne_bot.mpr fun h => hz.2 fun a b hab => ?_
    exact LinearMap.ker_eq_bot.mp h (congrArg e hab)
  have hW : (fun y => -e.symm y) ⁻¹' S ∈ 𝓝 (0 : Model k) := by
    refine (e.symm.continuous.neg.tendsto' 0 0 (by simp)).eventually hS
  obtain ⟨y, hyS, hy⟩ : ∃ y ∈ (fun y => -e.symm y) ⁻¹' S,
      y ∉ (fun z => e (fderiv ℝ g z)) '' C := by
    by_contra h
    push Not at h
    exact (Measure.measure_pos_of_mem_nhds Measure.addHaar hW).ne'
      (measure_mono_null h hnull)
  refine ⟨-e.symm y, hyS, fun z hz h0 => ?_⟩
  set L : Model k →L[ℝ] ℝ := -e.symm y with hL
  have hsum : fderiv ℝ (fun y => g y + L y) =ᶠ[𝓝 z] fun w => fderiv ℝ g w + L := by
    filter_upwards [hO.mem_nhds hz] with w hw
    rw [fderiv_fun_add (hdg w hw) L.differentiableAt, L.fderiv]
  rw [hsum.fderiv_eq, fderiv_add_const]
  rw [hsum.eq_of_nhds] at h0
  have h1 : fderiv ℝ g z = e.symm y := by
    rw [eq_neg_of_add_eq_zero_left h0, hL, neg_neg]
  by_contra hinj
  exact hy ⟨z, ⟨hz, hinj⟩, by simp [h1]⟩

section Charts

variable {k : ℕ} {W : Type*} [TopologicalSpace W]
  [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) W]
  [IsManifold (cobordismModel (k + 1)) ∞ W]
  {e e' : OpenPartialHomeomorph W (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1))}
  {f : W → ℝ} {x : W}

omit [IsManifold (cobordismModel (k + 1)) ∞ W] in
theorem contDiffAt_comp_extend_symm
    (he : e ∈ IsManifold.maximalAtlas (cobordismModel (k + 1)) ∞ W) (hx : x ∈ e.source)
    (hint : e.extend (cobordismModel (k + 1)) x ∈ interior (range (cobordismModel (k + 1))))
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : W → F}
    (hg : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ, F) ∞ g) :
    ContDiffAt ℝ ∞ (g ∘ (e.extend (cobordismModel (k + 1))).symm)
      (e.extend (cobordismModel (k + 1)) x) := by
  set I := cobordismModel (k + 1) with hI
  have hn : (e.extend I).target ∈ 𝓝 (e.extend I x) := by
    have h := e.extend_target_mem_nhdsWithin (I := I) hx
    rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hint)] at h
  have h : ContMDiffOn 𝓘(ℝ, Model k) I ∞ (e.extend I).symm (e.extend I).target := by
    rw [e.extend_target']
    exact contMDiffOn_extend_symm he
  exact contMDiffAt_iff_contDiffAt.mp
    (hg.contMDiffAt.comp _ (h.contMDiffAt hn))

theorem good_transfer
    (he : e ∈ IsManifold.maximalAtlas (cobordismModel (k + 1)) ∞ W)
    (he' : e' ∈ IsManifold.maximalAtlas (cobordismModel (k + 1)) ∞ W)
    (hx : x ∈ e.source) (hx' : x ∈ e'.source)
    (hint : (cobordismModel (k + 1)).IsInteriorPoint x)
    (hf : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ f)
    (h : Good (f ∘ (e.extend (cobordismModel (k + 1))).symm)
      (e.extend (cobordismModel (k + 1)) x)) :
    Good (f ∘ (e'.extend (cobordismModel (k + 1))).symm)
      (e'.extend (cobordismModel (k + 1)) x) := by
  set I := cobordismModel (k + 1) with hI
  set z := e.extend I x with hz
  set z' := e'.extend I x with hz'
  set g := f ∘ (e.extend I).symm with hg
  set g' := f ∘ (e'.extend I).symm with hg'
  set τ := I.extendCoordChange e' e with hτ
  have hzi : z ∈ interior (range I) := (isInteriorPoint_iff_of_maximalAtlas he hx).mp hint
  have hz'i : z' ∈ interior (range I) := (isInteriorPoint_iff_of_maximalAtlas he' hx').mp hint
  have hmem : z' ∈ τ.source := extend_mem_extendCoordChange_source hx' hx
  have hτz : τ z' = z := extendCoordChange_apply_extend hx'
  have hsource : τ.source ∈ 𝓝 z' := by
    have h := ModelWithCorners.extendCoordChange_source_mem_nhdsWithin' (I := I) hx' hx
    rwa [← hτ, nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hz'i)] at h
  have hτs : ContDiffOn ℝ ∞ τ τ.source := ModelWithCorners.contDiffOn_extendCoordChange he' he
  have hτat : ContDiffAt ℝ ∞ τ z' := hτs.contDiffAt hsource
  have hinv : (fderiv ℝ τ z').IsInvertible := by
    have h := ModelWithCorners.isInvertible_fderivWithin_extendCoordChange (n := ∞) (I := I)
      (by simp) he' he hmem
    rwa [fderivWithin_of_mem_nhds hsource] at h
  have hgat : ContDiffAt ℝ ∞ g z := contDiffAt_comp_extend_symm he hx hzi hf
  have hcomp : g' =ᶠ[𝓝 z'] g ∘ τ := by
    filter_upwards [hsource] with y hy
    rw [hτ] at hy
    simp only [ModelWithCorners.extendCoordChange, PartialEquiv.trans_source,
      PartialEquiv.symm_source, mem_inter_iff, mem_preimage, e.extend_source] at hy
    change f ((e'.extend I).symm y) = f ((e.extend I).symm (e.extend I ((e'.extend I).symm y)))
    rw [(e.extend I).left_inv (by rw [e.extend_source]; exact hy.2)]
  have hgev : ∀ᶠ y in 𝓝 z, DifferentiableAt ℝ g y :=
    (hgat.of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp) |>.mono
      fun y hy => hy.differentiableAt one_ne_zero
  have hτev : ∀ᶠ y in 𝓝 z', DifferentiableAt ℝ τ y :=
    (hτat.of_le (m := 1) (by exact_mod_cast le_top)).eventually (by simp) |>.mono
      fun y hy => hy.differentiableAt one_ne_zero
  have htz : Tendsto τ (𝓝 z') (𝓝 z) := hτz ▸ hτat.continuousAt
  have hd : fderiv ℝ g' =ᶠ[𝓝 z'] fun y => (fderiv ℝ g (τ y)).comp (fderiv ℝ τ y) := by
    filter_upwards [hcomp.fderiv (𝕜 := ℝ), htz.eventually hgev, hτev] with y h1 h2 h3
    rw [h1, fderiv_comp y h2 h3]
  intro h0
  have hsurj := hinv.surjective
  have hinj := hinv.injective
  have h1 : (fderiv ℝ g z).comp (fderiv ℝ τ z') = 0 := by
    have h2 := hd.eq_of_nhds
    rw [h0, hτz] at h2
    exact h2.symm
  have hDg : fderiv ℝ g z = 0 := ContinuousLinearMap.ext fun w => by
    obtain ⟨v, rfl⟩ := hsurj w
    exact DFunLike.congr_fun h1 v
  have hddg : HasFDerivAt (fun y => fderiv ℝ g (τ y))
      ((fderiv ℝ (fderiv ℝ g) z).comp (fderiv ℝ τ z')) z' := by
    have h2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) z) (τ z') := by
      rw [hτz]
      exact ((hgat.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
    exact h2.comp z' (hτat.differentiableAt (by simp)).hasFDerivAt
  have hddτ : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) z') z' :=
    ((hτat.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have htotal := hddg.clm_comp hddτ
  have h3 : fderiv ℝ (fderiv ℝ g') z' = _ := hd.fderiv_eq.trans htotal.fderiv
  intro a b hab
  rw [h3] at hab
  have h4 : (fderiv ℝ (fderiv ℝ g) z (fderiv ℝ τ z' a)).comp (fderiv ℝ τ z') =
      (fderiv ℝ (fderiv ℝ g) z (fderiv ℝ τ z' b)).comp (fderiv ℝ τ z') := by
    simpa [hτz, hDg] using hab
  refine hinj (h hDg (ContinuousLinearMap.ext fun w => ?_))
  obtain ⟨v, rfl⟩ := hsurj w
  exact DFunLike.congr_fun h4 v

omit [IsManifold (cobordismModel (k + 1)) ∞ W] in
theorem isCriticalPoint_iff_fderiv
    (hx : (cobordismModel (k + 1)).IsInteriorPoint x)
    (hf : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ f) :
    IsCriticalPoint (cobordismModel (k + 1)) f x ↔
      fderiv ℝ (f ∘ (extChartAt (cobordismModel (k + 1)) x).symm)
        (extChartAt (cobordismModel (k + 1)) x x) = 0 := by
  set I := cobordismModel (k + 1) with hI
  have hint : extChartAt I x x ∈ interior (range I) := hx
  have hd : MDifferentiableAt I 𝓘(ℝ) f x := hf.mdifferentiable (by simp) x
  have h : mfderiv I 𝓘(ℝ) f x =
      fderivWithin ℝ (writtenInExtChartAt I 𝓘(ℝ) x f) (range I) (extChartAt I x x) :=
    hd.mfderiv
  rw [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hint)] at h
  unfold IsCriticalPoint
  rw [h]
  rfl

omit [IsManifold (cobordismModel (k + 1)) ∞ W] in
theorem chart_good_iff
    (hx : (cobordismModel (k + 1)).IsInteriorPoint x)
    (hf : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ f) :
    Good (f ∘ (extChartAt (cobordismModel (k + 1)) x).symm)
        (extChartAt (cobordismModel (k + 1)) x x) ↔
      (IsCriticalPoint (cobordismModel (k + 1)) f x →
        IsNondegenerateCriticalPoint (cobordismModel (k + 1)) f x) := by
  have hcrit := isCriticalPoint_iff_fderiv hx hf
  constructor
  · intro h hc
    exact ⟨hc, h (hcrit.mp hc)⟩
  · intro h h0
    exact (h (hcrit.mpr h0)).2

end Charts

section Critical

variable {k : ℕ} {W : Type*} [TopologicalSpace W]
  [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) W]
  [IsManifold (cobordismModel (k + 1)) ∞ W] {f : W → ℝ}

theorem continuousOn_mfderiv_apply (hf : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ f)
    {X : (x : W) → TangentSpace (cobordismModel (k + 1)) x} {U : Set W}
    (hX : ContMDiffOn (cobordismModel (k + 1)) (cobordismModel (k + 1)).tangent ∞
      (fun x => (⟨x, X x⟩ : TangentBundle (cobordismModel (k + 1)) W)) U) :
    ContinuousOn (fun x => (show ℝ from mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f x (X x))) U := by
  have h := (hf.continuous_tangentMap (by simp)).comp_continuousOn hX.continuousOn
  exact (contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ) (n := ∞)).continuous.comp_continuousOn h

theorem isClosed_criticalPoints (hf : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ f) :
    IsClosed {x | mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f x = 0} := by
  set I := cobordismModel (k + 1) with hI
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x, (show ℝ from mfderiv I 𝓘(ℝ) f x v) ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (ContinuousLinearMap.ext fun v => h v)
  obtain ⟨U, hU, hX⟩ := FiberBundle.exists_contMDiffOn_extend I (Model k) (k := ∞)
    (V := (TangentSpace I : W → Type _)) v
  have hc := continuousOn_mfderiv_apply hf hX
  have hne := (hc.continuousAt hU).eventually_ne (by rwa [FiberBundle.extend_apply_self])
  filter_upwards [hne] with y hy h
  rw [h] at hy
  exact hy rfl

end Critical

set_option maxSynthPendingDepth 3 in
theorem eventually_good_of_good {k : ℕ} {W : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) W]
    [IsManifold (cobordismModel (k + 1)) ∞ W] {f : W → ℝ}
    (hf : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ f) {h : W → Model k}
    (hh : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ, Model k) ∞ h) {x : W}
    (hx : (cobordismModel (k + 1)).IsInteriorPoint x)
    (hgood : IsCriticalPoint (cobordismModel (k + 1)) f x →
      IsNondegenerateCriticalPoint (cobordismModel (k + 1)) f x) :
    ∀ᶠ p : (Model k →L[ℝ] ℝ) × W in 𝓝 (0, x),
      IsCriticalPoint (cobordismModel (k + 1)) (fun y => f y + p.1 (h y)) p.2 →
        IsNondegenerateCriticalPoint (cobordismModel (k + 1)) (fun y => f y + p.1 (h y)) p.2 := by
  set I := cobordismModel (k + 1) with hI
  set e := chartAt (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) x with he
  have hem : e ∈ IsManifold.maximalAtlas I ∞ W := IsManifold.chart_mem_maximalAtlas x
  have hxs : x ∈ e.source := mem_chart_source _ x
  set z0 := e.extend I x with hz0
  have hz0i : z0 ∈ interior (range I) := (isInteriorPoint_iff_of_maximalAtlas hem hxs).mp hx
  set g := f ∘ (e.extend I).symm with hg
  set H := h ∘ (e.extend I).symm with hH
  have hgat : ContDiffAt ℝ ∞ g z0 := contDiffAt_comp_extend_symm hem hxs hz0i hf
  have hHat : ContDiffAt ℝ ∞ H z0 := contDiffAt_comp_extend_symm hem hxs hz0i hh
  have hsum : ∀ L : Model k →L[ℝ] ℝ,
      ContMDiff I 𝓘(ℝ) ∞ fun y => f y + L (h y) := fun L => by
    have h1 : ContMDiff I 𝓘(ℝ) ∞ fun y => L (h y) := L.contMDiff.comp hh
    exact (show ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1 + q.2 by fun_prop).contMDiff.comp
      (hf.prodMk_space h1)
  set D1 : (Model k →L[ℝ] ℝ) × Model k → (Model k →L[ℝ] ℝ) := fun q =>
    fderiv ℝ g q.2 + q.1.comp (fderiv ℝ H q.2) with hD1
  set D2 : (Model k →L[ℝ] ℝ) × Model k → (Model k →L[ℝ] Model k →L[ℝ] ℝ) := fun q =>
    fderiv ℝ (fderiv ℝ g) q.2 +
      (ContinuousLinearMap.compL ℝ (Model k) (Model k) ℝ q.1).comp (fderiv ℝ (fderiv ℝ H) q.2)
    with hD2
  have hev : ∀ᶠ y in 𝓝 z0, DifferentiableAt ℝ g y ∧ DifferentiableAt ℝ H y ∧
      DifferentiableAt ℝ (fderiv ℝ g) y ∧ DifferentiableAt ℝ (fderiv ℝ H) y := by
    have h2 : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Model k → F},
        ContDiffAt ℝ ∞ u z0 → ∀ᶠ y in 𝓝 z0, ContDiffAt ℝ 2 u y := fun hu =>
      (hu.of_le (m := 2) (WithTop.coe_le_coe.mpr le_top)).eventually (by simp)
    filter_upwards [h2 hgat, h2 hHat] with y h3 h4
    exact ⟨h3.differentiableAt two_ne_zero, h4.differentiableAt two_ne_zero,
      (h3.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero,
      (h4.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero⟩
  have hfirst : ∀ (L : Model k →L[ℝ] ℝ), ∀ᶠ y in 𝓝 z0,
      fderiv ℝ (fun w => g w + L (H w)) y = D1 (L, y) := by
    intro L
    filter_upwards [hev] with y hy
    rw [fderiv_fun_add hy.1 (show DifferentiableAt ℝ (fun w => L (H w)) y from
        DifferentiableAt.comp y L.differentiableAt hy.2.1),
      fderiv_fun_comp y L.differentiableAt hy.2.1, L.fderiv]
  have hsecond : ∀ (L : Model k →L[ℝ] ℝ), ∀ᶠ y in 𝓝 z0,
      fderiv ℝ (fderiv ℝ fun w => g w + L (H w)) y = D2 (L, y) := by
    intro L
    filter_upwards [(hfirst L).eventually_nhds, hev] with y h1 hy
    have h2 : HasFDerivAt (fun w => D1 (L, w)) (D2 (L, y)) y :=
      hy.2.2.1.hasFDerivAt.add
        ((ContinuousLinearMap.compL ℝ (Model k) (Model k) ℝ L).hasFDerivAt.comp y
          hy.2.2.2.hasFDerivAt)
    exact (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) h1).trans h2.fderiv
  have hcont : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Model k → F},
      ContDiffAt ℝ ∞ u z0 → ContinuousAt (fderiv ℝ u) z0 ∧
        ContinuousAt (fderiv ℝ (fderiv ℝ u)) z0 := fun hu =>
    ⟨(hu.fderiv_right (m := ∞) (by simp)).continuousAt,
      ((hu.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞) (by simp)).continuousAt⟩
  have hsnd : Tendsto (Prod.snd : (Model k →L[ℝ] ℝ) × Model k → Model k) (𝓝 (0, z0)) (𝓝 z0) :=
    continuous_snd.tendsto _
  have hfst : ContinuousAt (Prod.fst : (Model k →L[ℝ] ℝ) × Model k → Model k →L[ℝ] ℝ)
      (0, z0) := continuousAt_fst
  have hsnd : ContinuousAt (Prod.snd : (Model k →L[ℝ] ℝ) × Model k → Model k) (0, z0) :=
    continuousAt_snd
  have hD1c : ContinuousAt D1 (0, z0) :=
    ((hcont hgat).1.comp_of_eq hsnd rfl).add
      (hfst.clm_comp ((hcont hHat).1.comp_of_eq hsnd rfl))
  have hD2c : ContinuousAt D2 (0, z0) :=
    ((hcont hgat).2.comp_of_eq hsnd rfl).add
      (((ContinuousLinearMap.compL ℝ (Model k) (Model k) ℝ).continuous.continuousAt.comp_of_eq
        hfst rfl).clm_comp ((hcont hHat).2.comp_of_eq hsnd rfl))
  have h0 : Good g z0 := (chart_good_iff hx hf).mpr hgood
  have hopen : ∀ᶠ q in 𝓝 ((0 : Model k →L[ℝ] ℝ), z0), D1 q = 0 → Injective (D2 q) := by
    have e1 : D1 (0, z0) = fderiv ℝ g z0 := by simp [hD1]
    have e2 : D2 (0, z0) = fderiv ℝ (fderiv ℝ g) z0 := by simp [hD2]
    by_cases hd : D1 (0, z0) = 0
    · have hinj : Injective (D2 (0, z0)) := by
        rw [e2]
        exact h0 (e1 ▸ hd)
      exact (hD2c.eventually (ContinuousLinearMap.isOpen_injective.mem_nhds hinj)).mono
        fun q hq _ => hq
    · exact (hD1c.eventually_ne hd).mono fun q hq h => (hq h).elim
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := mem_nhds_prod_iff.mp hopen
  have hQ' : ∀ᶠ y in 𝓝 z0, y ∈ Q := hQ
  have hP' : ∀ᶠ L in 𝓝 (0 : Model k →L[ℝ] ℝ), L ∈ P := hP
  have hext : Tendsto (e.extend I) (𝓝 x) (𝓝 z0) := (e.continuousAt_extend (I := I) hxs).tendsto
  have hintev : ∀ᶠ y in 𝓝 x, y ∈ e.source ∧ I.IsInteriorPoint y ∧
      e.extend I y ∈ Q := by
    filter_upwards [e.open_source.mem_nhds hxs, hext.eventually hQ',
      hext.eventually (isOpen_interior.mem_nhds hz0i)] with y hy hyQ hyi
    exact ⟨hy, (isInteriorPoint_iff_of_maximalAtlas hem hy).mpr hyi, hyQ⟩
  rw [nhds_prod_eq]
  filter_upwards [hP'.prod_mk hintev] with p hp
  obtain ⟨hL, hys, hyi, hyQ⟩ := hp
  refine (chart_good_iff hyi (hsum p.1)).mp ?_
  refine good_transfer hem (IsManifold.chart_mem_maximalAtlas p.2) hys (mem_chart_source _ _) hyi
    (hsum p.1) ?_
  set y := e.extend I p.2 with hy
  change Good (fun w => g w + p.1 (H w)) y
  have hyint : y ∈ interior (range I) := (isInteriorPoint_iff_of_maximalAtlas hem hys).mp hyi
  have hgy : ContDiffAt ℝ ∞ g y := contDiffAt_comp_extend_symm hem hys hyint hf
  have hHy : ContDiffAt ℝ ∞ H y := contDiffAt_comp_extend_symm hem hys hyint hh
  have h2 : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : Model k → F},
      ContDiffAt ℝ ∞ u y → ∀ᶠ w in 𝓝 y, ContDiffAt ℝ 2 u w := fun hu =>
    (hu.of_le (m := 2) (WithTop.coe_le_coe.mpr le_top)).eventually (by simp)
  have hevy : ∀ᶠ w in 𝓝 y, fderiv ℝ (fun w => g w + p.1 (H w)) w = D1 (p.1, w) := by
    filter_upwards [h2 hgy, h2 hHy] with w h3 h4
    rw [fderiv_fun_add (h3.differentiableAt two_ne_zero)
      (show DifferentiableAt ℝ (fun w => p.1 (H w)) w from
        DifferentiableAt.comp w p.1.differentiableAt (h4.differentiableAt two_ne_zero)),
      fderiv_fun_comp w p.1.differentiableAt (h4.differentiableAt two_ne_zero), p.1.fderiv]
  have hsy : fderiv ℝ (fderiv ℝ fun w => g w + p.1 (H w)) y = D2 (p.1, y) := by
    have h3 := (h2 hgy).self_of_nhds
    have h4 := (h2 hHy).self_of_nhds
    have h5 : HasFDerivAt (fun w => D1 (p.1, w)) (D2 (p.1, y)) y :=
      (((h3.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt).add
        ((ContinuousLinearMap.compL ℝ (Model k) (Model k) ℝ p.1).hasFDerivAt.comp y
          ((h4.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt)
    exact (Filter.EventuallyEq.fderiv_eq (𝕜 := ℝ) hevy).trans h5.fderiv
  intro hcrit
  rw [hsy]
  exact hPQ (mk_mem_prod hL hyQ) (hevy.self_of_nhds.symm.trans hcrit)

section Existence

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} (c : RelativeCobordism V V' B)

theorem exists_bump {x : c.total}
    (hx : (cobordismModel (k + 1)).IsInteriorPoint x) :
    ∃ β : SmoothBumpFunction (cobordismModel (k + 1)) x,
      closedBall (extChartAt (cobordismModel (k + 1)) x x) β.rOut ⊆
        (extChartAt (cobordismModel (k + 1)) x).target ∩
          interior (range (cobordismModel (k + 1))) := by
  set I := cobordismModel (k + 1) with hI
  have h : (extChartAt I x).target ∩ interior (range I) ∈ 𝓝 (extChartAt I x x) := by
    refine inter_mem ?_ (isOpen_interior.mem_nhds hx)
    have h1 := extChartAt_target_mem_nhdsWithin (I := I) x
    rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hx)] at h1
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp h
  have hsub' : closedBall (extChartAt I x x) (r / 2) ⊆ (extChartAt I x).target ∩
      interior (range I) := (closedBall_subset_ball (by linarith)).trans hsub
  exact ⟨{ rIn := r / 4
           rOut := r / 2
           rIn_pos := by positivity
           rIn_lt_rOut := by linarith
           closedBall_subset := fun y hy => (hsub' hy.1).1 }, hsub'⟩

end Existence

theorem _root_.Novikov.SmoothCobordism.RelativeCobordism.exists_morseFunction_eventuallyEq
    {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
    {B : CompactManifold.{u} (closedModel k)} (c : RelativeCobordism V V' B) (f0 : c.total → ℝ)
    (hf0 : ContMDiff (cobordismModel (k + 1)) 𝓘(ℝ) ∞ f0) (hIcc : ∀ x, f0 x ∈ Icc (0 : ℝ) 1)
    (hzero : ∀ x, f0 x = 0 ↔ x ∈ range c.lower) (hone : ∀ x, f0 x = 1 ↔ x ∈ range c.upper)
    (hside : ∀ b t, f0 (c.side (b, t)) = t)
    (hbdry : ∀ x ∈ (cobordismModel (k + 1)).boundary c.total,
      mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f0 x ≠ 0) :
    ∃ f : c.MorseFunction, ∀ x ∈ (cobordismModel (k + 1)).boundary c.total, f =ᶠ[𝓝 x] f0 := by
  classical
  set I := cobordismModel (k + 1) with hI
  set K0 : Set c.total := {x | mfderiv I 𝓘(ℝ) f0 x = 0} with hK0
  have hK0c : IsCompact K0 := (isClosed_criticalPoints hf0).isCompact
  have hint : ∀ x, x ∉ I.boundary c.total → I.IsInteriorPoint x := fun x hx => by
    by_contra h
    exact hx ((I.isInteriorPoint_iff_not_isBoundaryPoint x).not_left.mp h)
  have hK0int : ∀ x ∈ K0, I.IsInteriorPoint x := fun x hx =>
    hint x fun h => hbdry x h hx
  choose β hβ using fun j : K0 => exists_bump c (hK0int j.1 j.2)
  set P : K0 → Set c.total := fun j =>
    (extChartAt I j.1).source ∩ extChartAt I j.1 ⁻¹' ball (extChartAt I j.1 j.1) ((β j).rIn / 2)
    with hP
  have hPo : ∀ j, IsOpen (P j) := fun j =>
    (continuousOn_extChartAt j.1).isOpen_inter_preimage (isOpen_extChartAt_source j.1) isOpen_ball
  have hPmem : ∀ j : K0, j.1 ∈ P j := fun j =>
    ⟨mem_extChartAt_source j.1, mem_ball_self (half_pos (β j).rIn_pos)⟩
  obtain ⟨t, ht⟩ := hK0c.elim_finite_subcover P hPo fun x hx =>
    mem_iUnion.mpr ⟨⟨x, hx⟩, hPmem ⟨x, hx⟩⟩
  set C : K0 → Set c.total := fun j =>
    (extChartAt I j.1).symm '' closedBall (extChartAt I j.1 j.1) ((β j).rIn / 2) with hC
  have hinner : ∀ j, closedBall (extChartAt I j.1 j.1) ((β j).rIn / 2) ⊆
      closedBall (extChartAt I j.1 j.1) (β j).rOut := fun j =>
    closedBall_subset_closedBall (by linarith [(β j).rIn_pos, (β j).rIn_lt_rOut])
  have hCc : ∀ j, IsCompact (C j) := fun j =>
    (isCompact_closedBall _ _).image_of_continuousOn
      ((continuousOn_extChartAt_symm j.1).mono fun z hz => (hβ j (hinner j hz)).1)
  have hPC : ∀ j, P j ⊆ C j := fun j x hx =>
    ⟨extChartAt I j.1 x, ball_subset_closedBall hx.2, (extChartAt I j.1).left_inv hx.1⟩
  set S : Set c.total := ⋃ j ∈ t, tsupport (β j) with hS
  have hSc : IsCompact S := t.finite_toSet.isCompact_biUnion fun j _ =>
    (isClosed_tsupport _).isCompact
  have hSint : ∀ x ∈ S, x ∉ I.boundary c.total := by
    intro x hx hb
    obtain ⟨j, -, hxj⟩ := mem_iUnion₂.mp hx
    obtain ⟨z, hz, rfl⟩ := (β j).tsupport_subset_symm_image_closedBall hxj
    have hz' := hβ j hz.1
    have hsrc : (extChartAt I j.1).symm z ∈ (extChartAt I j.1).source :=
      (extChartAt I j.1).map_target hz'.1
    rw [extChartAt_source] at hsrc
    have h1 : I.IsInteriorPoint ((extChartAt I j.1).symm z) := by
      refine (isInteriorPoint_iff_of_maximalAtlas (IsManifold.chart_mem_maximalAtlas j.1)
        hsrc).mpr ?_
      change extChartAt I j.1 ((extChartAt I j.1).symm z) ∈ _
      rw [(extChartAt I j.1).right_inv hz'.1]
      exact hz'.2
    exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).mp h1 hb
  set h : K0 → c.total → Model k := fun j x =>
    β j x • (extChartAt I j.1 x - extChartAt I j.1 j.1) with hh
  have hh_smooth : ∀ j, ContMDiff I 𝓘(ℝ, Model k) ∞ (h j) := fun j => by
    refine (β j).contMDiff_smul ?_
    exact (show ContDiff ℝ ∞ fun y : Model k => y - extChartAt I j.1 j.1 by
      fun_prop).contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt (I := I) (x := j.1))
  have hh_zero : ∀ j ∈ t, ∀ x ∉ S, h j =ᶠ[𝓝 x] 0 := by
    intro j hj x hx
    have : x ∉ tsupport (β j) := fun h => hx (mem_iUnion₂.mpr ⟨j, hj, h⟩)
    filter_upwards [notMem_tsupport_iff_eventuallyEq.mp this] with y hy
    simp [hh, hy]
  have hCS : ∀ j ∈ t, C j ⊆ S := by
    intro j hj x hx
    obtain ⟨z, hz, rfl⟩ := hx
    refine mem_iUnion₂.mpr ⟨j, hj, subset_closure ?_⟩
    have hz' := hβ j (hinner j hz)
    have hsrc : (extChartAt I j.1).symm z ∈ (extChartAt I j.1).source :=
      (extChartAt I j.1).map_target hz'.1
    have h1 : β j ((extChartAt I j.1).symm z) = 1 := by
      refine (β j).one_of_dist_le (by rwa [extChartAt_source] at hsrc) ?_
      rw [(extChartAt I j.1).right_inv hz'.1]
      exact (mem_closedBall.mp hz).trans (by linarith [(β j).rIn_pos])
    rw [mem_support, h1]
    exact one_ne_zero
  set A : Set c.total := (⋃ j ∈ t, P j)ᶜ with hA
  have hAc : IsClosed A := (isOpen_biUnion fun j _ => hPo j).isClosed_compl
  have hAncrit : ∀ x ∈ A, mfderiv I 𝓘(ℝ) f0 x ≠ 0 := fun x hx h0 => hx (ht h0)
  have hf0S : ∀ x ∈ S, f0 x ∈ Ioo (0 : ℝ) 1 := by
    intro x hx
    have hbd : ∀ e, x ∉ endSet c e := fun e he =>
      hSint x hx ((mem_boundary_total_iff c x).mpr (Or.inr ⟨e, he⟩))
    exact ⟨lt_of_le_of_ne (hIcc x).1 fun h => hbd 0 ((hzero x).mp h.symm),
      lt_of_le_of_ne (hIcc x).2 fun h => hbd 1 ((hone x).mp h)⟩
  set Nice : (c.total → ℝ) → c.total → Prop := fun f x =>
    IsCriticalPoint I f x → IsNondegenerateCriticalPoint I f x with hNice
  have hstep : ∀ u : Finset K0, u ⊆ t → ∃ f : c.total → ℝ, ContMDiff I 𝓘(ℝ) ∞ f ∧
      (∀ x ∉ S, f =ᶠ[𝓝 x] f0) ∧ (∀ x ∈ S, f x ∈ Ioo (0 : ℝ) 1) ∧
      ∀ x ∈ A ∪ ⋃ j ∈ u, C j, Nice f x := by
    intro u
    induction u using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨f0, hf0, fun _ _ => EventuallyEq.rfl, hf0S, fun x hx hc => ?_⟩
      rcases hx with hx | hx
      · exact (hAncrit x hx hc).elim
      · simp at hx
    | insert j u hju ih =>
      intro hsub
      have hjt : j ∈ t := hsub (Finset.mem_insert_self j u)
      obtain ⟨f, hf, hfar, hfS, hfN⟩ := ih ((Finset.subset_insert j u).trans hsub)
      set fL : (Model k →L[ℝ] ℝ) → c.total → ℝ := fun L x => f x + L (h j x) with hfL
      have hfLs : ∀ L, ContMDiff I 𝓘(ℝ) ∞ (fL L) := fun L => by
        have h1 : ContMDiff I 𝓘(ℝ) ∞ fun y => L (h j y) := L.contMDiff.comp (hh_smooth j)
        exact (show ContDiff ℝ ∞ fun q : ℝ × ℝ => q.1 + q.2 by fun_prop).contMDiff.comp
          (hf.prodMk_space h1)
      have hfLfar : ∀ L, ∀ x ∉ S, fL L =ᶠ[𝓝 x] f0 := by
        intro L x hx
        filter_upwards [hfar x hx, hh_zero j hjt x hx] with y h1 h2
        simp [hfL, h1, h2]
      have hrange : ∀ᶠ L in 𝓝 (0 : Model k →L[ℝ] ℝ), ∀ x ∈ S, fL L x ∈ Ioo (0 : ℝ) 1 := by
        refine hSc.eventually_forall_of_forall_eventually fun x hx => ?_
        have hc : Continuous fun p : (Model k →L[ℝ] ℝ) × c.total => f p.2 + p.1 (h j p.2) :=
          (hf.continuous.comp continuous_snd).add
            (continuous_fst.clm_apply ((hh_smooth j).continuous.comp continuous_snd))
        refine hc.continuousAt.eventually (isOpen_Ioo.mem_nhds ?_)
        simpa using hfS x hx
      set K : Set c.total := (A ∪ ⋃ j ∈ u, C j) ∩ S with hK
      have hKc : IsCompact K :=
        hSc.inter_left (hAc.union (u.finite_toSet.isClosed_biUnion fun i _ => (hCc i).isClosed))
      have hgoodK : ∀ᶠ L in 𝓝 (0 : Model k →L[ℝ] ℝ), ∀ x ∈ K, Nice (fL L) x := by
        refine hKc.eventually_forall_of_forall_eventually fun x hx => ?_
        exact eventually_good_of_good hf (hh_smooth j) (hint x (hSint x hx.2)) (hfN x hx.1)
      set z0 := extChartAt I j.1 j.1 with hz0
      set O : Set (Model k) := ball z0 (β j).rIn with hO
      have hOsub : ∀ z ∈ O, z ∈ (extChartAt I j.1).target ∩ interior (range I) := fun z hz =>
        hβ j (ball_subset_closedBall.trans
          (closedBall_subset_closedBall (β j).rIn_lt_rOut.le) hz)
      set g : Model k → ℝ := f ∘ (extChartAt I j.1).symm with hg
      have hjm : chartAt (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) j.1 ∈
          IsManifold.maximalAtlas I ∞ c.total := IsManifold.chart_mem_maximalAtlas j.1
      have hsrc : ∀ z ∈ O, (extChartAt I j.1).symm z ∈
          (chartAt (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) j.1).source := by
        intro z hz
        have h1 := (extChartAt I j.1).map_target (hOsub z hz).1
        rwa [extChartAt_source] at h1
      have hright : ∀ z ∈ O, extChartAt I j.1 ((extChartAt I j.1).symm z) = z := fun z hz =>
        (extChartAt I j.1).right_inv (hOsub z hz).1
      have hgs : ContDiffOn ℝ ∞ g O := fun z hz => by
        have h1 := contDiffAt_comp_extend_symm (e := chartAt
          (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) j.1) hjm (hsrc z hz)
          (show extChartAt I j.1 ((extChartAt I j.1).symm z) ∈ interior (range I) by
            rw [hright z hz]; exact (hOsub z hz).2) hf
        change ContDiffAt ℝ ∞ g (extChartAt I j.1 ((extChartAt I j.1).symm z)) at h1
        rw [hright z hz] at h1
        exact h1.contDiffWithinAt
      obtain ⟨L, ⟨hLr, hLK⟩, hLg⟩ := exists_mem_forall_good_add isOpen_ball hgs
        (hrange.and hgoodK)
      refine ⟨fL L, hfLs L, hfLfar L, hLr, fun x hx => ?_⟩
      by_cases hxS : x ∈ S
      swap
      · intro hc
        have h0 : mfderiv I 𝓘(ℝ) f0 x = 0 := (hfLfar L x hxS).mfderiv_eq.symm.trans hc
        rcases hx with hx | hx
        · exact (hAncrit x hx h0).elim
        · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
          exact (hxS (hCS i (hsub hi) hxi)).elim
      have hx' : x ∈ K ∨ x ∈ C j := by
        rcases hx with hx | hx
        · exact Or.inl ⟨Or.inl hx, hxS⟩
        · obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
          rcases Finset.mem_insert.mp hi with rfl | hi
          · exact Or.inr hxi
          · exact Or.inl ⟨Or.inr (mem_iUnion₂.mpr ⟨i, hi, hxi⟩), hxS⟩
      rcases hx' with hxK | hxC
      · exact hLK x hxK
      obtain ⟨z, hz, rfl⟩ := hxC
      have hzO : z ∈ O := closedBall_subset_ball (half_lt_self (β j).rIn_pos) hz
      have hxi : I.IsInteriorPoint ((extChartAt I j.1).symm z) :=
        hint _ (hSint _ hxS)
      refine (chart_good_iff hxi (hfLs L)).mp ?_
      refine good_transfer hjm (IsManifold.chart_mem_maximalAtlas _) (hsrc z hzO)
        (mem_chart_source _ _) hxi (hfLs L) ?_
      change Good (fL L ∘ (extChartAt I j.1).symm) (extChartAt I j.1 ((extChartAt I j.1).symm z))
      rw [hright z hzO]
      have heq : (fL L ∘ (extChartAt I j.1).symm) =ᶠ[𝓝 z] fun w => (g w + L w) - L z0 := by
        filter_upwards [isOpen_ball.mem_nhds hzO] with w hw
        have h1 : β j ((extChartAt I j.1).symm w) = 1 := by
          refine (β j).one_of_dist_le (hsrc w hw) ?_
          rw [hright w hw]
          exact (mem_ball.mp hw).le
        change f ((extChartAt I j.1).symm w) + L (β j ((extChartAt I j.1).symm w) •
          (extChartAt I j.1 ((extChartAt I j.1).symm w) - z0)) = (g w + L w) - L z0
        rw [h1, one_smul, hright w hw, map_sub, add_sub_assoc]
        rfl
      have hd : fderiv ℝ (fL L ∘ (extChartAt I j.1).symm) =ᶠ[𝓝 z]
          fderiv ℝ (fun w => g w + L w) := by
        filter_upwards [heq.fderiv (𝕜 := ℝ)] with w hw
        rw [hw, fderiv_sub_const]
      intro hcrit
      rw [hd.fderiv_eq]
      exact hLg z hzO (hd.eq_of_nhds.symm.trans hcrit)
  obtain ⟨f, hf, hfar, hfS, hfN⟩ := hstep t subset_rfl
  have hall : ∀ x, Nice f x := fun x => by
    refine hfN x ?_
    by_cases hx : x ∈ A
    · exact Or.inl hx
    · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp (not_not.mp hx)
      exact Or.inr (mem_iUnion₂.mpr ⟨j, hj, hPC j hxj⟩)
  have hfar' : ∀ x ∉ S, f x = f0 x := fun x hx => (hfar x hx).self_of_nhds
  have hnotS : ∀ x ∈ I.boundary c.total, x ∉ S := fun x hx h => hSint x h hx
  have hendb : ∀ e, ∀ x ∈ endSet c e, x ∈ I.boundary c.total := fun e x hx =>
    (mem_boundary_total_iff c x).mpr (Or.inr ⟨e, hx⟩)
  refine ⟨{ toFun := f
            contMDiff := hf
            mem_Icc := fun x => ?_
            eq_zero_iff := fun x => ?_
            eq_one_iff := fun x => ?_
            apply_side := fun b t => ?_
            isInteriorPoint_of_isCriticalPoint := fun x hc => ?_
            isNondegenerate := fun x hc => hall x hc }, fun x hx => hfar x (hnotS x hx)⟩
  · by_cases hx : x ∈ S
    · exact Ioo_subset_Icc_self (hfS x hx)
    · rw [hfar' x hx]
      exact hIcc x
  · by_cases hx : x ∈ S
    · exact iff_of_false (hfS x hx).1.ne' fun h => hnotS x (hendb 0 x h) hx
    · rw [hfar' x hx]
      exact hzero x
  · by_cases hx : x ∈ S
    · exact iff_of_false (hfS x hx).2.ne fun h => hnotS x (hendb 1 x h) hx
    · rw [hfar' x hx]
      exact hone x
  · rw [hfar' _ (hnotS _ ((mem_boundary_total_iff c _).mpr (Or.inl (mem_range_self _))))]
    exact hside b t
  · refine hint x fun hb => hbdry x hb ?_
    exact (hfar x (hnotS x hb)).mfderiv_eq.symm.trans hc

theorem _root_.Novikov.SmoothCobordism.RelativeCobordism.nonempty_morseFunction {k : ℕ}
    {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
    {B : CompactManifold.{u} (closedModel k)} (c : RelativeCobordism V V' B) :
    Nonempty c.MorseFunction := by
  obtain ⟨f0, hf0, hIcc, hzero, hone, hside, hbdry⟩ := exists_collarFunction c
  obtain ⟨f, -⟩ := c.exists_morseFunction_eventuallyEq f0 hf0 hIcc hzero hone hside hbdry
  exact ⟨f⟩

end Novikov.SmoothCobordism.MorseExistence
