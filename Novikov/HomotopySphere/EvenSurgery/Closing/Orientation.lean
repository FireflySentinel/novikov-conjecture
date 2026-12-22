module

public import Novikov.WallSurgery.Normal.Basic
public import Novikov.SmoothCobordism.Slide.Interior
public import Novikov.FundamentalClass

@[expose] public section

noncomputable section

open Set Function Metric Topology Module
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open WallSurgery.Normal (ProjectionBundle StableFraming)
open SmoothCobordism.Slide (ManifoldInterior)

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] 
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {η : ProjectionBundle M} {s d : ℕ}
  (G : StableFraming I η s) (ha : η.amb = 0) (hr : η.rank = 0) (T : E ≃L[ℝ] (Fin d → ℝ))

def interiorParametrization (χ : OpenPartialHomeomorph (ManifoldInterior I M) (Fin d → ℝ))
    (w : Fin d → ℝ) : M :=
  (χ.symm w).val

def framingEndomorphism (χ : OpenPartialHomeomorph (ManifoldInterior I M) (Fin d → ℝ))
    (w : Fin d → ℝ) : (Fin d → ℝ) × (Fin s → ℝ) →ₗ[ℝ] (Fin d → ℝ) × (Fin s → ℝ) :=
  (LinearMap.prodMap (T : E →ₗ[ℝ] (Fin d → ℝ)) LinearMap.id) ∘ₗ
    ((LinearMap.fst ℝ E ((Fin η.rank → ℝ) × (Fin s → ℝ))).prod
      ((LinearMap.snd ℝ (Fin η.rank → ℝ) (Fin s → ℝ)) ∘ₗ
        LinearMap.snd ℝ E ((Fin η.rank → ℝ) × (Fin s → ℝ)))) ∘ₗ
    (show (E × (Fin η.amb → ℝ) × (Fin s → ℝ)) →L[ℝ] E × (Fin η.rank → ℝ) × (Fin s → ℝ) from
      G.toFun (interiorParametrization χ w)).toLinearMap ∘ₗ
    (LinearMap.prodMap
      (show (Fin d → ℝ) →L[ℝ] E from
        mfderiv 𝓘(ℝ, Fin d → ℝ) I (interiorParametrization χ) w).toLinearMap
      (LinearMap.inr ℝ (Fin η.amb → ℝ) (Fin s → ℝ)))

structure IsOrientedChart (χ : OpenPartialHomeomorph (ManifoldInterior I M) (Fin d → ℝ)) :
    Prop where
  smooth : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin d → ℝ) ∞ χ χ.source
  smooth_symm : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ∞ χ.symm χ.target
  positive : ∀ w ∈ χ.target, 0 < LinearMap.det (framingEndomorphism G T χ w)

theorem contMDiffOn_interiorParametrization
    {χ : OpenPartialHomeomorph (ManifoldInterior I M) (Fin d → ℝ)}
    (h : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ∞ χ.symm χ.target) :
    ContMDiffOn 𝓘(ℝ, Fin d → ℝ) I ∞ (interiorParametrization χ) χ.target :=
  SmoothCobordism.Slide.ManifoldInterior.contMDiff_val.comp_contMDiffOn h

theorem continuousOn_det_framingEndomorphism
    {χ : OpenPartialHomeomorph (ManifoldInterior I M) (Fin d → ℝ)}
    (h : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ∞ χ.symm χ.target) :
    ContinuousOn (fun w => LinearMap.det (framingEndomorphism G T χ w)) χ.target := by
  set κ := interiorParametrization χ with hκ
  have smooth := contMDiffOn_interiorParametrization (I := I) h
  have value (v : (Fin d → ℝ) × (Fin s → ℝ)) :
      ContinuousOn (fun w => framingEndomorphism G T χ w v) χ.target := by
    have tm := smooth.continuousOn_tangentMapWithin (mod_cast le_top) χ.open_target.uniqueMDiffOn
    have path : ContinuousOn (fun w : Fin d → ℝ =>
        (⟨w, v.1⟩ : TangentBundle 𝓘(ℝ, Fin d → ℝ) (Fin d → ℝ))) χ.target :=
      ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin d → ℝ)).symm.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn
    have lift : ContinuousOn (fun w => (⟨κ w, mfderiv 𝓘(ℝ, Fin d → ℝ) I κ w v.1⟩ :
        TangentBundle I M)) χ.target := by
      refine (tm.comp path fun w hw => hw).congr fun w hw => ?_
      change _ = tangentMapWithin 𝓘(ℝ, Fin d → ℝ) I κ χ.target ⟨w, v.1⟩
      rw [tangentMapWithin_eq_tangentMap (χ.open_target.uniqueMDiffWithinAt hw)
        ((smooth.contMDiffAt (χ.open_target.mem_nhds hw)).mdifferentiableAt (by simp))]
      rfl
    have framed : ContinuousOn (fun w => G.toFun (κ w)
        (mfderiv 𝓘(ℝ, Fin d → ℝ) I κ w v.1, (0 : Fin η.amb → ℝ), v.2)) χ.target :=
      G.continuous.comp_continuousOn (lift.prodMk (continuousOn_const.prodMk continuousOn_const))
    exact (T.continuous.comp_continuousOn (continuous_fst.comp_continuousOn framed)).prodMk
      ((continuous_snd.comp continuous_snd).comp_continuousOn framed)
  have matrix : ContinuousOn (fun w => LinearMap.toMatrix
      ((Pi.basisFun ℝ (Fin d)).prod (Pi.basisFun ℝ (Fin s)))
      ((Pi.basisFun ℝ (Fin d)).prod (Pi.basisFun ℝ (Fin s)))
      (framingEndomorphism G T χ w)) χ.target := by
    refine continuousOn_pi.2 fun i => continuousOn_pi.2 fun j => ?_
    have v := value (((Pi.basisFun ℝ (Fin d)).prod (Pi.basisFun ℝ (Fin s))) j)
    have coord : Continuous fun y : (Fin d → ℝ) × (Fin s → ℝ) =>
        ((Pi.basisFun ℝ (Fin d)).prod (Pi.basisFun ℝ (Fin s))).repr y i :=
      (((Pi.basisFun ℝ (Fin d)).prod (Pi.basisFun ℝ (Fin s))).coord i).continuous_of_finiteDimensional
    refine (coord.comp_continuousOn v).congr fun w _ => ?_
    exact LinearMap.toMatrix_apply _ _ _ _ _
  refine (continuous_id.matrix_det.comp_continuousOn matrix).congr fun w _ => ?_
  exact (LinearMap.det_toMatrix _ _).symm

include ha hr in
theorem det_framingEndomorphism_ne_zero
    {χ : OpenPartialHomeomorph (ManifoldInterior I M) (Fin d → ℝ)}
    (h₁ : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin d → ℝ) ∞ χ χ.source)
    (h₂ : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ∞ χ.symm χ.target) {w : Fin d → ℝ}
    (hw : w ∈ χ.target) : LinearMap.det (framingEndomorphism G T χ w) ≠ 0 := by
  have : Subsingleton (Fin η.amb → ℝ) := by
    rw [ha]
    infer_instance
  have : Subsingleton (Fin η.rank → ℝ) := by
    rw [hr]
    infer_instance
  have inj : Injective (mfderiv 𝓘(ℝ, Fin d → ℝ) I (interiorParametrization χ) w) := by
    let Φ : PartialDiffeomorph 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) (Fin d → ℝ) (ManifoldInterior I M) ∞ :=
      { toPartialEquiv := χ.symm.toPartialEquiv
        open_source := χ.open_target
        open_target := χ.open_source
        contMDiffOn_toFun := h₂
        contMDiffOn_invFun := h₁ }
    have loc : IsLocalDiffeomorphAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ∞ χ.symm w :=
      Φ.isLocalDiffeomorphAt _ _ _ hw
    have e : mfderiv 𝓘(ℝ, Fin d → ℝ) I (interiorParametrization χ) w =
        mfderiv 𝓘(ℝ, E) I (ManifoldInterior.val : ManifoldInterior I M → M) (χ.symm w) ∘L
          mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) χ.symm w :=
      mfderiv_comp w
        ((SmoothCobordism.Slide.ManifoldInterior.contMDiff_val (χ.symm w)).mdifferentiableAt
          (by simp)) ((loc.contMDiffAt).mdifferentiableAt (by simp))
    rw [e]
    have i₁ := (loc.isInvertible_mfderiv (by simp)).injective
    have i₂ := ((SmoothCobordism.Slide.ManifoldInterior.isLocalDiffeomorphAt_val
      (χ.symm w)).isInvertible_mfderiv (by simp)).injective
    exact i₂.comp i₁
  have zero : Injective (framingEndomorphism G T χ w) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨h₃, h₄⟩ := Prod.mk.inj hv
    set y := (show (E × (Fin η.amb → ℝ) × (Fin s → ℝ)) →L[ℝ]
      E × (Fin η.rank → ℝ) × (Fin s → ℝ) from G.toFun (interiorParametrization χ w))
      (mfderiv 𝓘(ℝ, Fin d → ℝ) I (interiorParametrization χ) w v.1, 0, v.2) with hy
    change T y.1 = 0 at h₃
    change y.2.2 = 0 at h₄
    have y0 : y = 0 := Prod.ext (T.injective (h₃.trans (map_zero T).symm))
      (Prod.ext (Subsingleton.elim _ _) h₄)
    have b := (G.bijOn (interiorParametrization χ w)).injOn
    have z : (show (E × (Fin η.amb → ℝ) × (Fin s → ℝ)) from
        (mfderiv 𝓘(ℝ, Fin d → ℝ) I (interiorParametrization χ) w v.1, 0, v.2)) = 0 :=
      b (Subsingleton.elim (α := Fin η.amb → ℝ) _ _) (Subsingleton.elim (α := Fin η.amb → ℝ) _ _)
        (y0.trans (map_zero (show (E × (Fin η.amb → ℝ) × (Fin s → ℝ)) →L[ℝ]
          E × (Fin η.rank → ℝ) × (Fin s → ℝ) from G.toFun (interiorParametrization χ w))).symm)
    obtain ⟨z₁, z₂⟩ := Prod.mk.inj z
    exact Prod.ext (inj (z₁.trans (map_zero _).symm)) (Prod.mk.inj z₂).2
  intro h0
  have := LinearMap.bot_lt_ker_of_det_eq_zero h0
  rw [LinearMap.ker_eq_bot.2 zero] at this
  exact lt_irrefl _ this

theorem framingEndomorphism_congr
    {χ χ' : OpenPartialHomeomorph (ManifoldInterior I M) (Fin d → ℝ)}
    (h : interiorParametrization χ = interiorParametrization χ') (w : Fin d → ℝ) :
    framingEndomorphism G T χ w = framingEndomorphism G T χ' w := by
  unfold framingEndomorphism
  rw [h]

theorem det_framingEndomorphism_comp
    {χ χ' : OpenPartialHomeomorph (ManifoldInterior I M) (Fin d → ℝ)}
    {z : Fin d → ℝ}
    (hz : z ∈ (χ.symm.trans χ').source)
    (h' : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ∞ χ'.symm χ'.target)
    (hd : DifferentiableAt ℝ (χ.symm.trans χ') z) :
    LinearMap.det (framingEndomorphism G T χ z) =
      LinearMap.det (framingEndomorphism G T χ' ((χ.symm.trans χ') z)) *
        (fderiv ℝ (χ.symm.trans χ') z).det := by
  set τ := χ.symm.trans χ' with hτ
  have hτz : τ z ∈ χ'.target := χ'.map_source hz.2
  have point : interiorParametrization χ' (τ z) = interiorParametrization χ z :=
    congrArg ManifoldInterior.val (χ'.left_inv hz.2)
  have near : interiorParametrization χ =ᶠ[𝓝 z] interiorParametrization χ' ∘ τ := by
    filter_upwards [τ.open_source.mem_nhds hz] with u hu
    exact (congrArg ManifoldInterior.val (χ'.left_inv hu.2)).symm
  have chain : mfderiv 𝓘(ℝ, Fin d → ℝ) I (interiorParametrization χ) z =
      (mfderiv 𝓘(ℝ, Fin d → ℝ) I (interiorParametrization χ') (τ z)).comp
        (fderiv ℝ τ z) := by
    rw [near.mfderiv_eq]
    have c := mfderiv_comp z
      (((contMDiffOn_interiorParametrization (I := I) h').contMDiffAt
        (χ'.open_target.mem_nhds hτz)).mdifferentiableAt (by simp)) hd.mdifferentiableAt
    rw [mfderiv_eq_fderiv] at c
    exact c
  have e : framingEndomorphism G T χ z = framingEndomorphism G T χ' (τ z) ∘ₗ
      LinearMap.prodMap (fderiv ℝ τ z).toLinearMap LinearMap.id := by
    unfold framingEndomorphism
    rw [point, chain]
    rfl
  rw [e, LinearMap.det_comp, LinearMap.det_prodMap, LinearMap.det_id, mul_one]

include ha hr in
theorem exists_signedChart (p : ManifoldInterior I M) :
    ∃ χ : OpenPartialHomeomorph (ManifoldInterior I M) (Fin d → ℝ),
      p ∈ χ.source ∧
      ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin d → ℝ) ∞ χ χ.source ∧
      ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ∞ χ.symm χ.target ∧
      ((∀ w ∈ χ.target, 0 < LinearMap.det (framingEndomorphism G T χ w)) ∨
        ∀ w ∈ χ.target, LinearMap.det (framingEndomorphism G T χ w) < 0) := by
  obtain ⟨ψ, hp, s₁, s₂⟩ : ∃ ψ : OpenPartialHomeomorph (ManifoldInterior I M) (Fin d → ℝ),
      p ∈ ψ.source ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin d → ℝ) ∞ ψ ψ.source ∧
        ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ∞ ψ.symm ψ.target := by
    obtain ⟨c, hc, a₁, a₂⟩ : ∃ c : OpenPartialHomeomorph (ManifoldInterior I M) E,
        p ∈ c.source ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c c.source ∧
          ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ c.symm c.target :=
      ⟨chartAt E p, mem_chart_source E p,
        contMDiffOn_chart (I := 𝓘(ℝ, E)) (M := ManifoldInterior I M) (x := p),
        contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (M := ManifoldInterior I M) (x := p)⟩
    refine ⟨c.transHomeomorph T.toHomeomorph, hc, ?_, ?_⟩
    · exact T.toContinuousLinearMap.contMDiff.comp_contMDiffOn a₁
    · exact a₂.comp T.symm.toContinuousLinearMap.contMDiff.contMDiffOn fun _ hw => hw
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ψ.open_target (ψ p) (ψ.map_source hp)
  have cont := (continuousOn_det_framingEndomorphism G T s₂).mono hball
  have ne : ∀ w ∈ ball (ψ p) ε, LinearMap.det (framingEndomorphism G T ψ w) ≠ 0 :=
    fun w hw => det_framingEndomorphism_ne_zero G ha hr T s₁ s₂ (hball hw)
  have pre : IsPreconnected (ball (ψ p) ε) := (convex_ball _ _).isPreconnected
  have sign : (∀ w ∈ ball (ψ p) ε, 0 < LinearMap.det (framingEndomorphism G T ψ w)) ∨
      ∀ w ∈ ball (ψ p) ε, LinearMap.det (framingEndomorphism G T ψ w) < 0 := by
    by_contra hc
    push Not at hc
    obtain ⟨⟨a, ha', hav⟩, b, hb, hbv⟩ := hc
    obtain ⟨c, hcm, hcv⟩ := pre.intermediate_value ha' hb cont ⟨hav, hbv⟩
    exact ne c hcm hcv
  obtain ⟨χ, pχ, c₁, c₂, tχ, same⟩ : ∃ χ : OpenPartialHomeomorph (ManifoldInterior I M)
      (Fin d → ℝ), p ∈ χ.source ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin d → ℝ) ∞ χ χ.source ∧
        ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ∞ χ.symm χ.target ∧ χ.target ⊆ ball (ψ p) ε ∧
        interiorParametrization χ = interiorParametrization ψ := by
    refine ⟨ψ.trans (OpenPartialHomeomorph.ofSet (ball (ψ p) ε) isOpen_ball),
      ⟨hp, mem_ball_self hε⟩, s₁.mono inter_subset_left, s₂.mono fun w hw => hball hw.1,
      fun w hw => hw.1, funext fun _ => rfl⟩
  refine ⟨χ, pχ, c₁, c₂, sign.imp (fun pos w hw => ?_) (fun neg w hw => ?_)⟩
  · rw [framingEndomorphism_congr G T same]
    exact pos w (tχ hw)
  · rw [framingEndomorphism_congr G T same]
    exact neg w (tχ hw)

theorem exists_reflection (hd : 0 < d) :
    ∃ R : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ), (R.symm : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)).det = -1 := by
  let i : Fin d := ⟨0, hd⟩
  let R₀ : (Fin d → ℝ) ≃ₗ[ℝ] (Fin d → ℝ) :=
    LinearEquiv.piCongrRight fun j =>
      if j = i then LinearEquiv.neg ℝ else LinearEquiv.refl ℝ ℝ
  refine ⟨R₀.toContinuousLinearEquiv, ?_⟩
  have m : LinearMap.toMatrix' (R₀.symm : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) =
      Matrix.diagonal fun j => if j = i then (-1 : ℝ) else 1 := by
    ext a b
    rw [LinearMap.toMatrix'_apply]
    change (R₀.symm (Pi.single b 1)) a = _
    have e : R₀.symm (Pi.single b (1 : ℝ)) a =
        (if a = i then (-1 : ℝ) else 1) * (Pi.single b (1 : ℝ) : Fin d → ℝ) a := by
      change (if a = i then LinearEquiv.neg ℝ else LinearEquiv.refl ℝ ℝ).symm
        ((Pi.single b (1 : ℝ) : Fin d → ℝ) a) = _
      by_cases h : a = i
      · simp only [ite_eq_left h, neg_one_mul]
        rfl
      · simp only [ite_eq_right h, one_mul]
        rfl
    rw [e, Matrix.diagonal_apply, Pi.single_apply]
    by_cases h : a = b
    · subst h
      simp
    · simp [h]
  change LinearMap.det (R₀.symm : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ)) = -1
  rw [← LinearMap.det_toMatrix', m, Matrix.det_diagonal, Finset.prod_ite_eq' Finset.univ i]
  simp

include ha hr in
theorem exists_orientedChart (hd : 0 < d) (p : ManifoldInterior I M) :
    ∃ χ : OpenPartialHomeomorph (ManifoldInterior I M) (Fin d → ℝ),
      IsOrientedChart G T χ ∧ p ∈ χ.source := by
  obtain ⟨χ, pχ, c₁, c₂, pos | neg⟩ := exists_signedChart G ha hr T p
  · exact ⟨χ, ⟨c₁, c₂, pos⟩, pχ⟩
  obtain ⟨R, detR⟩ := exists_reflection hd
  obtain ⟨χ', pχ', d₁, d₂, ht, hs, hτ⟩ : ∃ χ' : OpenPartialHomeomorph (ManifoldInterior I M)
      (Fin d → ℝ), p ∈ χ'.source ∧ ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, Fin d → ℝ) ∞ χ' χ'.source ∧
        ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, E) ∞ χ'.symm χ'.target ∧
        (∀ w ∈ χ'.target, R.symm w ∈ χ.target) ∧
        (∀ w ∈ χ'.target, w ∈ (χ'.symm.trans χ).source) ∧
        EqOn (χ'.symm.trans χ) R.symm (χ'.symm.trans χ).source := by
    refine ⟨χ.trans R.toHomeomorph.toOpenPartialHomeomorph, ⟨pχ, mem_univ _⟩, ?_, ?_,
      fun w hw => hw.2, fun w hw => ⟨hw, ((χ.trans R.toHomeomorph.toOpenPartialHomeomorph).map_target
        hw).1⟩, fun u hu => ?_⟩
    · exact R.toContinuousLinearMap.contMDiff.comp_contMDiffOn (c₁.mono inter_subset_left)
    · exact c₂.comp R.symm.toContinuousLinearMap.contMDiff.contMDiffOn fun _ hw => hw.2
    · exact χ.right_inv hu.1.2
  refine ⟨χ', ⟨d₁, d₂, fun w hw => ?_⟩, pχ'⟩
  have hz := hs w hw
  have near : (χ'.symm.trans χ : (Fin d → ℝ) → (Fin d → ℝ)) =ᶠ[𝓝 w] R.symm :=
    hτ.eventuallyEq_of_mem ((χ'.symm.trans χ).open_source.mem_nhds hz)
  have diff : DifferentiableAt ℝ (χ'.symm.trans χ) w :=
    R.symm.differentiableAt.congr_of_eventuallyEq near
  have key := det_framingEndomorphism_comp G T hz c₂ diff
  rw [near.fderiv_eq, R.symm.fderiv, detR, hτ hz] at key
  rw [key]
  exact mul_pos_of_neg_of_neg (neg _ (ht w hw)) neg_one_lt_zero

include G ha hr T in
theorem exists_positivelyOriented_interior_charts (hd : 0 < d) :
    ∃ cs : ChartedSpace (Fin d → ℝ) (ManifoldInterior I M),
      letI := cs
      PositivelyOriented d (ManifoldInterior I M) := by
  choose χ hχ hp using fun p => exists_orientedChart G ha hr T hd p
  refine ⟨{ atlas := range χ
            chartAt := χ
            mem_chart_source := hp
            chart_mem_atlas := fun p => mem_range_self p }, ?_⟩
  rintro e ⟨p, rfl⟩ e' ⟨q, rfl⟩ z hz
  have diff : DifferentiableAt ℝ ((χ p).symm.trans (χ q)) z := by
    have smooth : ContMDiffOn 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ ((χ p).symm.trans (χ q))
        ((χ p).symm.trans (χ q)).source :=
      (hχ q).smooth.comp ((hχ p).smooth_symm.mono inter_subset_left) fun _ hw => hw.2
    exact ((contMDiffOn_iff_contDiffOn.1 smooth).contDiffAt
      (((χ p).symm.trans (χ q)).open_source.mem_nhds hz)).differentiableAt (by simp)
  have key := det_framingEndomorphism_comp G T hz (hχ q).smooth_symm diff
  have h₁ := (hχ p).positive z hz.1
  have h₂ := (hχ q).positive _ ((χ q).map_source hz.2)
  change 0 < LinearMap.det (framingEndomorphism G T (χ q) ((χ q) ((χ p).symm z))) at h₂
  change LinearMap.det (framingEndomorphism G T (χ p) z) =
    LinearMap.det (framingEndomorphism G T (χ q) ((χ q) ((χ p).symm z))) *
      (fderiv ℝ ((χ p).symm.trans (χ q)) z).det at key
  rw [key] at h₁
  exact pos_of_mul_pos_right h₁ h₂.le

end Novikov.HomotopySphere.EvenSurgery.Closing
