module

public import Novikov.SmoothCobordism.SphereSum.Model
public import Novikov.SmoothCobordism.Whitney.AmbientIsotopy
public import Novikov.StableHomeomorphism.End.Cut.Level
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism.SphereSum (Model disc discPoint)

section General

variable {E F H G M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [TopologicalSpace H] [TopologicalSpace G] {I : ModelWithCorners ℝ E H}
  {J : ModelWithCorners ℝ F G} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N]
  [ChartedSpace G N]

theorem exists_partialDiffeomorph_eqOn {f : M → N} {x : M} (hf : IsLocalDiffeomorphAt I J ∞ f x) :
    ∃ Φ : PartialDiffeomorph I J M N ∞, x ∈ Φ.source ∧ EqOn f Φ Φ.source := by
  refine ⟨hf.localInverse.symm, hf.localInverse_mem_target, fun y hy => ?_⟩
  have h₁ := hf.localInverse_right_inv (hf.localInverse.symm.toPartialEquiv.map_source hy)
  have h₂ : hf.localInverse (hf.localInverse.symm y) = y :=
    hf.localInverse.symm.toPartialEquiv.left_inv hy
  rwa [h₂] at h₁

theorem exists_partialDiffeomorph_of_injOn [Nonempty M] {f : M → N} {V : Set M} (hV : IsOpen V)
    (hld : ∀ x ∈ V, IsLocalDiffeomorphAt I J ∞ f x) (hinj : InjOn f V) :
    ∃ Φ : PartialDiffeomorph I J M N ∞, Φ.source = V ∧ ∀ x, Φ x = f x := by
  have himg : IsOpen (f '' V) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨Ψ, hxΨ, heq⟩ := exists_partialDiffeomorph_eqOn (hld x hx)
    have hsub : Ψ '' (Ψ.source ∩ V) ⊆ f '' V := by
      rintro _ ⟨y, ⟨hy, hyV⟩, rfl⟩
      exact ⟨y, hyV, heq hy⟩
    have hmem : f x ∈ Ψ '' (Ψ.source ∩ V) := ⟨x, ⟨hxΨ, hx⟩, (heq hxΨ).symm⟩
    refine mem_of_superset (IsOpen.mem_nhds ?_ hmem) hsub
    exact Ψ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (Ψ.open_source.inter hV)
      inter_subset_left
  have hback : ∀ y ∈ f '' V, invFunOn f V y ∈ V ∧ f (invFunOn f V y) = y := fun y hy =>
    ⟨invFunOn_mem hy, invFunOn_eq hy⟩
  have hleft : ∀ x ∈ V, invFunOn f V (f x) = x := fun x hx =>
    hinj (hback _ (mem_image_of_mem f hx)).1 hx (hback _ (mem_image_of_mem f hx)).2
  refine ⟨
    { toFun := f
      invFun := invFunOn f V
      source := V
      target := f '' V
      map_source' := fun x hx => mem_image_of_mem f hx
      map_target' := fun y hy => (hback y hy).1
      left_inv' := hleft
      right_inv' := fun y hy => (hback y hy).2
      open_source := hV
      open_target := himg
      contMDiffOn_toFun := fun x hx => (hld x hx).contMDiffAt.contMDiffWithinAt
      contMDiffOn_invFun := ?_ }, rfl, fun _ => rfl⟩
  rintro _ ⟨x, hx, rfl⟩
  refine ContMDiffAt.contMDiffWithinAt ?_
  obtain ⟨Ψ, hxΨ, heq⟩ := exists_partialDiffeomorph_eqOn (hld x hx)
  have hfx : f x ∈ Ψ.target := heq hxΨ ▸ Ψ.map_source' hxΨ
  have hsx : Ψ.symm (f x) = x := by
    rw [heq hxΨ]
    exact Ψ.left_inv' hxΨ
  have hc : ContMDiffAt J I ∞ Ψ.symm (f x) :=
    Ψ.contMDiffOn_invFun.contMDiffAt (Ψ.open_target.mem_nhds hfx)
  refine hc.congr_of_eventuallyEq ?_
  have h1 : ∀ᶠ y in 𝓝 (f x), Ψ.symm y ∈ V :=
    hc.continuousAt.preimage_mem_nhds (by
      rw [hsx]
      exact hV.mem_nhds hx)
  filter_upwards [h1, Ψ.open_target.mem_nhds hfx] with y hyV hyt
  have h2 : f (Ψ.symm y) = y :=
    (heq (Ψ.symm.toPartialEquiv.map_source hyt)).trans (Ψ.toPartialEquiv.right_inv hyt)
  exact (congrArg (invFunOn f V) h2).symm.trans (hleft _ hyV)

end General

theorem isSmoothEmbedding_of_injective_mfderiv {p : ℕ} {E V N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin p)) N] [IsManifold (𝓡 p) ∞ N] [CompactSpace N]
    [TopologicalSpace V] [ChartedSpace E V] [IsManifold 𝓘(ℝ, E) ∞ V] [T2Space V] {f : N → V}
    (hf : ContMDiff (𝓡 p) 𝓘(ℝ, E) ∞ f) (hinj : Injective f)
    (hd : ∀ x, Injective (mfderiv (𝓡 p) 𝓘(ℝ, E) f x)) :
    Manifold.IsSmoothEmbedding (𝓡 p) 𝓘(ℝ, E) ∞ f := by
  refine ⟨?_, (hf.continuous.isClosedEmbedding hinj).isEmbedding⟩
  refine Manifold.IsImmersionOfComplement.isImmersion
    (F := EuclideanSpace ℝ (Fin (finrank ℝ E - p))) fun x => ?_
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set d := chartAt (EuclideanSpace ℝ (Fin p)) x with hddef
  set c := chartAt E (f x) with hcdef
  set g : EuclideanSpace ℝ (Fin p) → E := c ∘ f ∘ d.symm with hg
  set O : Set (EuclideanSpace ℝ (Fin p)) := d.target ∩ d.symm ⁻¹' (f ⁻¹' c.source) with hO
  have hOo : IsOpen O :=
    d.isOpen_inter_preimage_symm (c.open_source.preimage hf.continuous)
  have hxd : x ∈ d.source := mem_chart_source _ x
  have hfx : f x ∈ c.source := mem_chart_source _ (f x)
  have h0O : d x ∈ O := ⟨d.map_source hxd, by
    change f (d.symm (d x)) ∈ c.source
    rwa [d.left_inv hxd]⟩
  have hdm : d ∈ IsManifold.maximalAtlas (𝓡 p) ∞ N := IsManifold.chart_mem_maximalAtlas x
  have hcm : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ V := IsManifold.chart_mem_maximalAtlas (f x)
  have hgm : ContMDiffOn (𝓡 p) 𝓘(ℝ, E) ∞ g O := by
    refine (contMDiffOn_of_mem_maximalAtlas hcm).comp
      (hf.comp_contMDiffOn ((contMDiffOn_symm_of_mem_maximalAtlas hdm).mono inter_subset_left))
      fun u hu => hu.2
  have hgs : ContDiffOn ℝ ∞ g O := hgm.contDiffOn
  set D : EuclideanSpace ℝ (Fin p) →L[ℝ] E := fderiv ℝ g (d x) with hD
  have hDinj : Injective D := by
    have hm := (hf x).mdifferentiableAt hne
    have h1 : mfderiv (𝓡 p) 𝓘(ℝ, E) f x = D := by
      rw [hm.mfderiv]
      change fderivWithin ℝ (writtenInExtChartAt (𝓡 p) 𝓘(ℝ, E) x f) (range (𝓡 p))
        (extChartAt (𝓡 p) x x) = D
      rw [ModelWithCorners.range_eq_univ, fderivWithin_univ]
      rfl
    intro a b hab
    exact hd x (by rw [h1]; exact hab)
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (LinearMap.range D.toLinearMap)
  have hrank : finrank ℝ W = finrank ℝ E - p := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hW
    rw [LinearMap.finrank_range_of_inj (f := D.toLinearMap) hDinj, finrank_euclideanSpace_fin] at h1
    omega
  set e : EuclideanSpace ℝ (Fin (finrank ℝ E - p)) ≃L[ℝ] W :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin, hrank])
  set ι : EuclideanSpace ℝ (Fin (finrank ℝ E - p)) →L[ℝ] E :=
    W.subtypeL.comp (e : EuclideanSpace ℝ (Fin (finrank ℝ E - p)) →L[ℝ] W) with hι
  set Φ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin (finrank ℝ E - p)) → E :=
    fun q => g q.1 + ι q.2 with hΦ
  set A : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin (finrank ℝ E - p)) →L[ℝ] E :=
    D.coprod ι with hA
  have hAinj : Injective A := by
    refine (injective_iff_map_eq_zero A).2 fun q hq => ?_
    have h1 : D q.1 + ι q.2 = 0 := hq
    have h2 : ι q.2 ∈ LinearMap.range D.toLinearMap :=
      ⟨-q.1, by
        change D (-q.1) = ι q.2
        rw [map_neg, neg_eq_of_add_eq_zero_right h1]⟩
    have h3 : ι q.2 = 0 := Submodule.disjoint_def.1 hW.disjoint _ h2 (e q.2).2
    have h4 : q.2 = 0 := e.injective (Subtype.ext (h3.trans (by rw [map_zero]; rfl)))
    rw [h3, add_zero] at h1
    exact Prod.ext (hDinj (h1.trans (map_zero D).symm)) h4
  have hAdim : finrank ℝ (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin (finrank ℝ E - p))) =
      finrank ℝ E := by
    have h1 := Submodule.finrank_add_eq_of_isCompl hW
    rw [LinearMap.finrank_range_of_inj (f := D.toLinearMap) hDinj, finrank_euclideanSpace_fin] at h1
    rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
    omega
  set L : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin (finrank ℝ E - p))) ≃L[ℝ] E :=
    (A.toLinearMap.linearEquivOfInjective hAinj hAdim).toContinuousLinearEquiv with hL
  have hΦs : ContDiffOn ℝ ∞ Φ (O ×ˢ univ) :=
    (hgs.comp contDiff_fst.contDiffOn fun q hq => hq.1).add
      (ι.contDiff.comp contDiff_snd).contDiffOn
  have hΦd : HasFDerivAt Φ A (d x, 0) := by
    have h1 : HasFDerivAt g D (d x) :=
      ((hgs.contDiffAt (hOo.mem_nhds h0O)).differentiableAt hne).hasFDerivAt
    exact (h1.comp (d x, (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - p)))) hasFDerivAt_fst).add
      (ι.hasFDerivAt.comp (d x, (0 : EuclideanSpace ℝ (Fin (finrank ℝ E - p)))) hasFDerivAt_snd)
  have hld : IsLocalDiffeomorphAt
      𝓘(ℝ, EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin (finrank ℝ E - p))) 𝓘(ℝ, E) ∞ Φ
      (d x, 0) :=
    EndCollar.isLocalDiffeomorphAt_of_hasMFDerivAt (hOo.prod isOpen_univ)
      hΦs.contMDiffOn ⟨h0O, mem_univ _⟩ L hΦd.hasMFDerivAt
  obtain ⟨Ψ, hxΨ, heq⟩ := exists_partialDiffeomorph_eqOn hld
  set ψ : OpenPartialHomeomorph V E :=
    (c.trans Ψ.toOpenPartialHomeomorph.symm).trans L.toHomeomorph.toOpenPartialHomeomorph with hψ
  have hψm : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ V := by
    refine DiffStructure.mem_maximalAtlas_of_contMDiffOn (fun y hy => ?_) fun y hy => ?_
    · refine ContMDiffAt.contMDiffWithinAt ?_
      have h1 : y ∈ c.source := hy.1.1
      have h2 : c y ∈ Ψ.target := hy.1.2
      have h3 : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c y :=
        (contMDiffOn_of_mem_maximalAtlas hcm).contMDiffAt (c.open_source.mem_nhds h1)
      have h4 := Ψ.contMDiffOn_invFun.contMDiffAt (Ψ.open_target.mem_nhds h2)
      exact L.contDiff.contMDiff.contMDiffAt.comp y (h4.comp y h3)
    · refine ContMDiffAt.contMDiffWithinAt ?_
      have h1 : L.symm y ∈ Ψ.source := hy.2.1
      have h2 : Ψ (L.symm y) ∈ c.target := hy.2.2
      have h3 : ContMDiffAt 𝓘(ℝ, E)
          𝓘(ℝ, EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin (finrank ℝ E - p))) ∞ L.symm y :=
        L.symm.contDiff.contMDiff.contMDiffAt
      have h4 := Ψ.contMDiffOn_toFun.contMDiffAt (Ψ.open_source.mem_nhds h1)
      have h5 := (contMDiffOn_symm_of_mem_maximalAtlas hcm).contMDiffAt
        (c.open_target.mem_nhds h2)
      have h6 := h5.comp y (h4.comp y h3)
      exact h6
  set T : Set (EuclideanSpace ℝ (Fin p)) := O ∩ {u | (u, 0) ∈ Ψ.source} with hT
  have hTo : IsOpen T :=
    hOo.inter (Ψ.open_source.preimage (continuous_id.prodMk continuous_const))
  have h0T : d x ∈ T := ⟨h0O, hxΨ⟩
  set d' : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin p)) :=
    d.restr (d.source ∩ d ⁻¹' T) with hd'
  have hSo : IsOpen (d.source ∩ d ⁻¹' T) := d.isOpen_inter_preimage hTo
  have hd's : d'.source = d.source ∩ d ⁻¹' T := by
    rw [hd', d.restr_source' _ hSo, ← inter_assoc, inter_self]
  have hd'm : d' ∈ IsManifold.maximalAtlas (𝓡 p) ∞ N := by
    refine DiffStructure.mem_maximalAtlas_of_contMDiffOn
      ((contMDiffOn_of_mem_maximalAtlas hdm).mono fun y hy => ?_)
      ((contMDiffOn_symm_of_mem_maximalAtlas hdm).mono fun y hy => hy.1)
    rw [hd's] at hy
    exact hy.1
  have hΨg : ∀ u ∈ T, Ψ.symm (g u) = (u, 0) := by
    intro u hu
    have h1 : Ψ (u, 0) = g u := by
      rw [← heq hu.2]
      change g u + ι 0 = g u
      rw [map_zero, add_zero]
    rw [← h1]
    exact Ψ.left_inv' hu.2
  have hxd' : x ∈ d'.source := by
    rw [hd's]
    exact ⟨hxd, h0T⟩
  have hfxψ : f x ∈ ψ.source := by
    refine ⟨⟨hfx, ?_⟩, mem_univ _⟩
    have h1 : Ψ (d x, 0) = c (f x) := by
      rw [← heq hxΨ]
      change g (d x) + ι 0 = c (f x)
      rw [map_zero, add_zero]
      change c (f (d.symm (d x))) = c (f x)
      rw [d.left_inv hxd]
    change c (f x) ∈ Ψ.target
    rw [← h1]
    exact Ψ.map_source' hxΨ
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hf.continuous.continuousAt L d' ψ
    hxd' hfxψ hd'm hψm fun u hu => ?_
  have hu' : u ∈ d.target ∧ d.symm u ∈ d.source ∩ d ⁻¹' T := by
    have h1 : u ∈ d'.target := by simpa [OpenPartialHomeomorph.extend_target] using hu
    refine ⟨h1.1, ?_⟩
    have h2 : d'.symm u ∈ d'.source := d'.map_target h1
    rwa [hd's] at h2
  have huT : u ∈ T := by
    have h1 : d (d.symm u) ∈ T := hu'.2.2
    rwa [d.right_inv hu'.1] at h1
  change L (Ψ.symm (g u)) = L (u, 0)
  rw [hΨg u huT]

def bendRate (t : ℝ) : ℝ := Real.smoothTransition (2 - 4 * t)

def bendProfile (u : ℝ) : ℝ := ∫ t in (0 : ℝ)..u, bendRate t

theorem contDiff_bendRate : ContDiff ℝ ∞ bendRate :=
  Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id))

theorem hasDerivAt_bendProfile (u : ℝ) : HasDerivAt bendProfile (bendRate u) u :=
  contDiff_bendRate.continuous.integral_hasStrictDerivAt 0 u |>.hasDerivAt

theorem contDiff_bendProfile : ContDiff ℝ ∞ bendProfile := by
  refine contDiff_infty_iff_deriv.2 ⟨fun u => (hasDerivAt_bendProfile u).differentiableAt, ?_⟩
  rw [show deriv bendProfile = bendRate from funext fun u => (hasDerivAt_bendProfile u).deriv]
  exact contDiff_bendRate

theorem monotone_bendProfile : Monotone bendProfile :=
  monotone_of_deriv_nonneg (fun u => (hasDerivAt_bendProfile u).differentiableAt) fun u => by
    rw [(hasDerivAt_bendProfile u).deriv]
    exact Real.smoothTransition.nonneg _

theorem bendProfile_of_le {u : ℝ} (h0 : 0 ≤ u) (h : u ≤ 1 / 4) : bendProfile u = u := by
  have h1 : EqOn bendRate (fun _ => 1) (uIcc 0 u) := fun t ht => by
    rw [uIcc_of_le h0] at ht
    exact Real.smoothTransition.one_of_one_le (by linarith [ht.2])
  rw [bendProfile, intervalIntegral.integral_congr h1, intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, mul_one]

theorem bendProfile_zero : bendProfile 0 = 0 := intervalIntegral.integral_same

theorem bendProfile_le_self {u : ℝ} (h0 : 0 ≤ u) : bendProfile u ≤ u := by
  have h := intervalIntegral.integral_mono_on h0
    (contDiff_bendRate.continuous.intervalIntegrable 0 u)
    (intervalIntegrable_const (μ := MeasureTheory.volume) (c := (1 : ℝ))) fun t _ => Real.smoothTransition.le_one _
  rwa [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one] at h

theorem bendProfile_le_half (u : ℝ) : bendProfile u ≤ 1 / 2 := by
  rcases le_or_gt u (1 / 2) with h | h
  · exact (monotone_bendProfile h).trans (bendProfile_le_self (by norm_num))
  · have h1 : bendProfile u = bendProfile (1 / 2) := by
      have h2 : EqOn bendRate (fun _ => 0) (uIcc (1 / 2) u) := fun t ht => by
        rw [uIcc_of_le h.le] at ht
        exact Real.smoothTransition.zero_of_nonpos (by linarith [ht.1])
      have h3 := intervalIntegral.integral_add_adjacent_intervals
        (contDiff_bendRate.continuous.intervalIntegrable (μ := MeasureTheory.volume) 0 (1 / 2))
        (contDiff_bendRate.continuous.intervalIntegrable (μ := MeasureTheory.volume) (1 / 2) u)
      rw [intervalIntegral.integral_congr h2, intervalIntegral.integral_const, smul_zero,
        add_zero] at h3
      exact h3.symm
    rw [h1]
    exact bendProfile_le_self (by norm_num)

def bendRoot (u : ℝ) : ℝ := √(1 - bendProfile u)

theorem bendRoot_pos (u : ℝ) : 0 < bendRoot u :=
  Real.sqrt_pos.2 (by linarith [bendProfile_le_half u])

theorem contDiff_bendRoot : ContDiff ℝ ∞ bendRoot :=
  (contDiff_const.sub contDiff_bendProfile).sqrt fun u =>
    (show (0 : ℝ) < 1 - bendProfile u by linarith [bendProfile_le_half u]).ne'

def bendScale (u : ℝ) : ℝ := (1 + bendRoot u)⁻¹

theorem bendScale_pos (u : ℝ) : 0 < bendScale u :=
  inv_pos.2 (by linarith [bendRoot_pos u])

theorem contDiff_bendScale : ContDiff ℝ ∞ bendScale :=
  (contDiff_const.add contDiff_bendRoot).inv fun u => by
    have := bendRoot_pos u
    positivity

theorem monotone_bendScale : Monotone bendScale := fun a b h => by
  have h1 : bendRoot b ≤ bendRoot a :=
    Real.sqrt_le_sqrt (by linarith [monotone_bendProfile h])
  exact inv_anti₀ (by linarith [bendRoot_pos b]) (by linarith)

variable {p q : ℕ}

def bend (p q : ℕ) (z : Model p q) : Model p q :=
  (bendScale (‖z.1‖ ^ 2) • z.1, z.2.1 - (3 - bendRoot (‖z.1‖ ^ 2)), z.2.2)

theorem contDiff_bend : ContDiff ℝ ∞ (bend p q) := by
  have h : ContDiff ℝ ∞ fun z : Model p q => ‖z.1‖ ^ 2 := contDiff_fst.norm_sq ℝ
  refine ((contDiff_bendScale.comp h).smul contDiff_fst).prodMk
    (((contDiff_fst.comp contDiff_snd).sub
      (contDiff_const.sub (contDiff_bendRoot.comp h))).prodMk (contDiff_snd.comp contDiff_snd))

theorem eq_of_bendScale_smul_eq {a b : EuclideanSpace ℝ (Fin p)}
    (h : bendScale (‖a‖ ^ 2) • a = bendScale (‖b‖ ^ 2) • b) : a = b := by
  have hmono : StrictMonoOn (fun r : ℝ => bendScale (r ^ 2) * r) (Ici 0) := by
    intro r hr s hs hrs
    have h1 : bendScale (r ^ 2) ≤ bendScale (s ^ 2) :=
      monotone_bendScale (pow_le_pow_left₀ hr hrs.le 2)
    exact (mul_le_mul_of_nonneg_right h1 hr).trans_lt (mul_lt_mul_of_pos_left hrs (bendScale_pos _))
  have hn : ‖a‖ = ‖b‖ := by
    refine hmono.injOn (norm_nonneg a) (norm_nonneg b) ?_
    have := congrArg norm h
    rwa [norm_smul, norm_smul, Real.norm_of_nonneg (bendScale_pos _).le,
      Real.norm_of_nonneg (bendScale_pos _).le] at this
  rw [hn] at h
  exact smul_right_injective _ (bendScale_pos _).ne' h

theorem injective_bend : Injective (bend p q) := fun a b h => by
  have h1 : a.1 = b.1 := eq_of_bendScale_smul_eq (Prod.ext_iff.1 h).1
  have h2 := (Prod.ext_iff.1 (Prod.ext_iff.1 h).2)
  have h3 : a.2.1 - (3 - bendRoot (‖a.1‖ ^ 2)) = b.2.1 - (3 - bendRoot (‖b.1‖ ^ 2)) := h2.1
  rw [h1] at h3
  exact Prod.ext h1 (Prod.ext (sub_left_injective h3) h2.2)

theorem injective_fderiv_bend (z : Model p q) : Injective (fderiv ℝ (bend p q) z) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set u := ‖z.1‖ ^ 2 with hu
  have hsq : HasFDerivAt (fun w : Model p q => ‖w.1‖ ^ 2)
      (((2 : ℝ) • innerSL ℝ z.1).comp (ContinuousLinearMap.fst ℝ _ _)) z := by
    have := (hasStrictFDerivAt_norm_sq z.1).hasFDerivAt.comp z hasFDerivAt_fst
    rwa [← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_two] at this
  have hs : HasDerivAt bendScale (deriv bendScale u) u :=
    (contDiff_bendScale.differentiable hne u).hasDerivAt
  have hr : HasDerivAt bendRoot (deriv bendRoot u) u :=
    (contDiff_bendRoot.differentiable hne u).hasDerivAt
  have h1 := (hs.comp_hasFDerivAt z hsq).smul (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).fst.sub
    ((hr.comp_hasFDerivAt z hsq).const_sub 3)
  have h3 := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).snd
  have h := (h1.prodMk (h2.prodMk h3)).fderiv
  change fderiv ℝ (bend p q) z = _ at h
  rw [h] at hv
  have e1 : bendScale u • v.1 + (deriv bendScale u * (2 * ⟪z.1, v.1⟫)) • z.1 = 0 :=
    (Prod.ext_iff.1 hv).1
  have e2 := (Prod.ext_iff.1 (Prod.ext_iff.1 hv).2).1
  have e3 : v.2.2 = 0 := (Prod.ext_iff.1 (Prod.ext_iff.1 hv).2).2
  have e2' : v.2.1 - -(deriv bendRoot u * (2 * ⟪z.1, v.1⟫)) = 0 := e2
  have hip : ⟪z.1, v.1⟫ = 0 := by
    have h4 := congrArg (fun w => ⟪z.1, w⟫) e1
    simp only [inner_add_right, real_inner_smul_right, inner_zero_right,
      real_inner_self_eq_norm_sq, ← hu] at h4
    have h5 : (bendScale u + deriv bendScale u * 2 * u) * ⟪z.1, v.1⟫ = 0 := by
      linear_combination h4
    have h6 : 0 < bendScale u + deriv bendScale u * 2 * u := by
      have := monotone_bendScale.deriv_nonneg (x := u)
      have := bendScale_pos u
      have : 0 ≤ u := sq_nonneg _
      positivity
    exact (mul_eq_zero.1 h5).resolve_left h6.ne'
  rw [hip, mul_zero, mul_zero, zero_smul, add_zero] at e1
  rw [hip, mul_zero, mul_zero, neg_zero, sub_zero] at e2'
  exact Prod.ext ((smul_eq_zero.1 e1).resolve_left (bendScale_pos u).ne') (Prod.ext e2' e3)

theorem bend_axis (t : ℝ) : bend p q (0, t, 0) = (0, t - 2, 0) := by
  have h : bendRoot 0 = 1 := by rw [bendRoot, bendProfile_zero, sub_zero, Real.sqrt_one]
  refine Prod.ext (smul_zero _) (Prod.ext ?_ rfl)
  change t - (3 - bendRoot (‖(0 : EuclideanSpace ℝ (Fin p))‖ ^ 2)) = t - 2
  rw [norm_zero, zero_pow two_ne_zero, h]
  ring

theorem bend_disc {z : Model p q} (hz : z ∈ disc p q) : 0 ≤ (bend p q z).2.1 ∧ (bend p q z).2.2 = 0 := by
  refine ⟨?_, hz.1⟩
  have h1 := hz.2
  have h2 : ‖z.1‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg (z.2.1 - 3)]
  have h3 : √(1 - ‖z.1‖ ^ 2) ≤ bendRoot (‖z.1‖ ^ 2) :=
    Real.sqrt_le_sqrt (by linarith [bendProfile_le_self (sq_nonneg ‖z.1‖)])
  have h4 : 3 - z.2.1 ≤ √(1 - ‖z.1‖ ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  change 0 ≤ z.2.1 - (3 - bendRoot (‖z.1‖ ^ 2))
  linarith

theorem bend_discPoint {y : EuclideanSpace ℝ (Fin p)} (hy : 4 ≤ ‖y‖) :
    bend p q (discPoint q y) = ((‖y‖ ^ 2)⁻¹ • y, 0, 0) := by
  set a := ‖y‖ ^ 2 with ha
  have ha16 : 16 ≤ a := by nlinarith
  have h1 : (1 + a) ≠ 0 := by positivity
  have hx : ‖(2 / (1 + a)) • y‖ ^ 2 = 4 * a / (1 + a) ^ 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← ha]
    field_simp
    ring
  have hx4 : 4 * a / (1 + a) ^ 2 ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hroot : bendRoot (4 * a / (1 + a) ^ 2) = (a - 1) / (a + 1) := by
    rw [bendRoot, bendProfile_of_le (by positivity) hx4,
      show 1 - 4 * a / (1 + a) ^ 2 = ((a - 1) / (a + 1)) ^ 2 by
        field_simp
        ring]
    exact Real.sqrt_sq (div_nonneg (by linarith) (by linarith))
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · change bendScale (‖(2 / (1 + a)) • y‖ ^ 2) • ((2 / (1 + a)) • y) = a⁻¹ • y
    rw [hx, bendScale, hroot, smul_smul]
    congr 1
    have h2 : a ≠ 0 := by positivity
    rw [show 1 + (a - 1) / (a + 1) = 2 * a / (1 + a) by
      field_simp
      ring]
    field_simp
  · change 2 + 2 / (1 + a) - (3 - bendRoot (‖(2 / (1 + a)) • y‖ ^ 2)) = 0
    rw [hx, hroot]
    field_simp
    ring

theorem exists_injOn_nhds {EM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [FiniteDimensional ℝ EM] [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
    (hdim : finrank ℝ (Model p q) = finrank ℝ EM) {j : Model p q → M}
    (hj : ∀ᶠ z in 𝓝 0, ContMDiffAt 𝓘(ℝ, Model p q) 𝓘(ℝ, EM) ∞ j z)
    (hjd : Injective (mfderiv 𝓘(ℝ, Model p q) 𝓘(ℝ, EM) j 0)) :
    (∃ N ∈ 𝓝 (0 : Model p q), InjOn j N) ∧
      ∀ s ∈ 𝓝 (0 : Model p q), j '' s ∈ 𝓝 (j 0) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨O, hO, hOo, h0O⟩ := _root_.eventually_nhds_iff.1 hj
  set D : Model p q →L[ℝ] EM := mfderiv 𝓘(ℝ, Model p q) 𝓘(ℝ, EM) j 0 with hD
  have hld : IsLocalDiffeomorphAt 𝓘(ℝ, Model p q) 𝓘(ℝ, EM) ∞ j 0 :=
    EndCollar.isLocalDiffeomorphAt_of_hasMFDerivAt hOo (fun z hz => (hO z hz).contMDiffWithinAt)
      h0O (D.toLinearMap.linearEquivOfInjective hjd hdim).toContinuousLinearEquiv
      ((hO 0 h0O).mdifferentiableAt hne).hasMFDerivAt
  obtain ⟨Φ, h0Φ, heq⟩ := exists_partialDiffeomorph_eqOn hld
  refine ⟨⟨Φ.source, Φ.open_source.mem_nhds h0Φ,
    fun a ha b hb h => Φ.toPartialEquiv.injOn ha hb ((heq ha).symm.trans (h.trans (heq hb)))⟩,
    fun s hs => ?_⟩
  obtain ⟨t, hts, hto, h0t⟩ := _root_.mem_nhds_iff.1 hs
  have h1 : IsOpen (Φ '' (Φ.source ∩ t)) :=
    Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (Φ.open_source.inter hto)
      inter_subset_left
  have h2 : j 0 ∈ Φ '' (Φ.source ∩ t) := ⟨0, ⟨h0Φ, h0t⟩, (heq h0Φ).symm⟩
  refine mem_of_superset (h1.mem_nhds h2) ?_
  rintro _ ⟨z, ⟨hz, hzt⟩, rfl⟩
  exact ⟨z, hts hzt, heq hz⟩

theorem exists_modelChart {EM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [FiniteDimensional ℝ EM] [TopologicalSpace M] [ChartedSpace EM M] [IsManifold 𝓘(ℝ, EM) ∞ M]
    (hdim : finrank ℝ (Model p q) = finrank ℝ EM) {j : Model p q → M}
    (hj : ∀ᶠ z in 𝓝 0, ContMDiffAt 𝓘(ℝ, Model p q) 𝓘(ℝ, EM) ∞ j z)
    (hjd : Injective (mfderiv 𝓘(ℝ, Model p q) 𝓘(ℝ, EM) j 0)) {W : Set (Model p q)}
    (hW : W ∈ 𝓝 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ Θ : PartialDiffeomorph 𝓘(ℝ, Model p q) 𝓘(ℝ, EM) (Model p q) M ∞,
      (∀ t ∈ Icc (0 : ℝ) 2, ((0, t, 0) : Model p q) ∈ Θ.source) ∧ disc p q ⊆ Θ.source ∧
      (∀ z ∈ Θ.source, ε • bend p q z ∈ W) ∧ ∀ z ∈ Θ.source, Θ z = j (ε • bend p q z) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨O, hO, hOo, h0O⟩ := _root_.eventually_nhds_iff.1 hj
  set D : Model p q →L[ℝ] EM := mfderiv 𝓘(ℝ, Model p q) 𝓘(ℝ, EM) j 0 with hD
  have hld : IsLocalDiffeomorphAt 𝓘(ℝ, Model p q) 𝓘(ℝ, EM) ∞ j 0 :=
    EndCollar.isLocalDiffeomorphAt_of_hasMFDerivAt hOo (fun z hz => (hO z hz).contMDiffWithinAt)
      h0O (D.toLinearMap.linearEquivOfInjective hjd hdim).toContinuousLinearEquiv
      ((hO 0 h0O).mdifferentiableAt hne).hasMFDerivAt
  obtain ⟨Φ, h0Φ, heq⟩ := exists_partialDiffeomorph_eqOn hld
  obtain ⟨U, hUW, hUo, h0U⟩ := _root_.mem_nhds_iff.1 hW
  set U' := U ∩ Φ.source with hU'
  have hU'o : IsOpen U' := hUo.inter Φ.open_source
  have h0U' : (0 : Model p q) ∈ U' := ⟨h0U, h0Φ⟩
  set K : Set (Model p q) := disc p q ∪ (fun t : ℝ => ((0, t, 0) : Model p q)) '' Icc 0 2 with hK
  have hKc : IsCompact K := by
    refine IsCompact.union ?_ (isCompact_Icc.image
      (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
    refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
    · have h₁ : Continuous fun z : Model p q => z.2.2 := continuous_snd.comp continuous_snd
      have h₂ : Continuous fun z : Model p q => ‖z.1‖ ^ 2 + (z.2.1 - 3) ^ 2 :=
        (continuous_fst.norm.pow 2).add
          (((continuous_fst.comp continuous_snd).sub continuous_const).pow 2)
      exact (isClosed_eq h₁ continuous_const).inter (isClosed_le h₂ continuous_const)
    · refine (isBounded_closedBall (x := (0 : Model p q)) (r := 4)).subset fun z hz => ?_
      have h₁ : ‖z.1‖ ^ 2 ≤ 1 := by nlinarith [hz.2, sq_nonneg (z.2.1 - 3)]
      have h₂ : (z.2.1 - 3) ^ 2 ≤ 1 := by nlinarith [hz.2, sq_nonneg ‖z.1‖]
      have h₃ := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by rwa [sq] at h₂))
      rw [mem_closedBall_zero_iff, Prod.norm_def, Prod.norm_def]
      refine max_le ?_ (max_le ?_ ?_)
      · nlinarith [norm_nonneg z.1]
      · rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [h₃.1, h₃.2]
      · rw [hz.1, norm_zero]
        norm_num
  obtain ⟨R, hR⟩ := (hKc.image (contDiff_bend (p := p) (q := q)).continuous).isBounded.exists_norm_le
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU'o 0 h0U'
  set ε : ℝ := r / (|R| + 1) with hε
  have hε0 : 0 < ε := div_pos hr (by positivity)
  have hmem : ∀ z ∈ K, ε • bend p q z ∈ U' := by
    intro z hz
    refine hball (mem_ball_zero_iff.2 ?_)
    rw [norm_smul, Real.norm_of_nonneg hε0.le]
    have h1 : ‖bend p q z‖ ≤ |R| := (hR _ (mem_image_of_mem _ hz)).trans (le_abs_self R)
    refine (mul_le_mul_of_nonneg_left h1 hε0.le).trans_lt ?_
    rw [hε, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  set A : Model p q → Model p q := fun z => ε • bend p q z with hA
  have hAs : ContDiff ℝ ∞ A := contDiff_bend.const_smul ε
  have hAld : ∀ z, IsLocalDiffeomorphAt 𝓘(ℝ, Model p q) 𝓘(ℝ, Model p q) ∞ A z := by
    intro z
    have hd : HasFDerivAt A (ε • fderiv ℝ (bend p q) z) z :=
      ((contDiff_bend.differentiable hne z).hasFDerivAt).const_smul ε
    have hinj : Injective (ε • fderiv ℝ (bend p q) z) := fun a b h =>
      injective_fderiv_bend z (smul_right_injective _ hε0.ne' h)
    exact EndCollar.isLocalDiffeomorphAt_of_hasMFDerivAt isOpen_univ
      hAs.contMDiff.contMDiffOn (mem_univ z)
      ((ε • fderiv ℝ (bend p q) z).toLinearMap.linearEquivOfInjective hinj
        rfl).toContinuousLinearEquiv hd.hasMFDerivAt
  set V : Set (Model p q) := A ⁻¹' U' with hV
  have hVo : IsOpen V := hU'o.preimage hAs.continuous
  have hcomp : ∀ z ∈ V, IsLocalDiffeomorphAt 𝓘(ℝ, Model p q) 𝓘(ℝ, EM) ∞ (Φ ∘ A) z :=
    fun z hz => (hAld z).comp 𝓘(ℝ, EM) M (Φ.isLocalDiffeomorphAt _ _ _ hz.2)
  have hinj : InjOn (Φ ∘ A) V := fun a ha b hb h => by
    have h1 : A a = A b := Φ.toPartialEquiv.injOn ha.2 hb.2 h
    exact injective_bend (smul_right_injective _ hε0.ne' h1)
  obtain ⟨Θ, hΘs, hΘ⟩ := exists_partialDiffeomorph_of_injOn hVo hcomp hinj
  refine ⟨ε, hε0, Θ, fun t ht => ?_, fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · rw [hΘs]
    exact hmem _ (Or.inr ⟨t, ht, rfl⟩)
  · rw [hΘs]
    exact hmem _ (Or.inl hz)
  · rw [hΘs] at hz
    exact hUW hz.1
  · rw [hΘs] at hz
    rw [hΘ]
    exact (heq hz.2).symm

end Novikov.HomotopySphere.EvenSurgery
