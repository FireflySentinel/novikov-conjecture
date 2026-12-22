module

public import Novikov.WallSurgery.Tori.Signature.SurgeryChains
public import Novikov.TransverseFilling
public import NovikovDefinitions.SmoothHirzebruchClass
public import Novikov.ProjectiveProductPontryagin

@[expose] public section

noncomputable section

open CategoryTheory Set Function Filter Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open PontryaginDef

attribute [local instance] ClosedOrientedManifold.charts ClosedOrientedManifold.hausdorff

variable {d : ℕ}

theorem exists_reflection_clm (hd : 0 < d) :
    ∃ R : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ),
      (R : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)).det = -1 := by
  let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun i => if i = ⟨0, hd⟩ then -1 else 1
  have hD : D * D = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    split_ifs <;> norm_num
  have hi : Involutive (Matrix.toLin' D) := fun v => by
    rw [← LinearMap.comp_apply, ← Matrix.toLin'_mul, hD, Matrix.toLin'_one, LinearMap.id_apply]
  refine ⟨(LinearEquiv.ofInvolutive (Matrix.toLin' D) hi).toContinuousLinearEquiv, ?_⟩
  change LinearMap.det (Matrix.toLin' D) = -1
  rw [LinearMap.det_toLin', Matrix.det_diagonal, Finset.prod_ite_eq' Finset.univ]
  simp

theorem exists_pointClass_sign (N : ClosedOrientedManifold.{0} d) (x : N.space)
    (g : Relative.Homology ℤ ({x}ᶜ : Set N.space) d)
    (hg : ∃ e : Relative.Homology ℤ ({x}ᶜ : Set N.space) d ≃ₗ[ℤ] ℤ, e g = 1) :
    ∃ m : ℤ, (m = 1 ∨ m = -1) ∧ pointClassOf N x = m • g := by
  obtain ⟨e₂, h₂⟩ := hg
  obtain ⟨e, he⟩ := N.localOrientation x
  let e₁ : Relative.Homology ℤ ({x}ᶜ : Set N.space) d ≃ₗ[ℤ] ℤ :=
    (integralLocalHomologyEquiv N.space x d).symm.trans e
  have h₁ : e₁ (pointClassOf N x) = 1 := by
    have h := integralLocalHomologyEquiv_projection N.space x d N.fundamentalClass
    change e ((integralLocalHomologyEquiv N.space x d).symm (pointClassOf N x)) = 1
    rw [show pointClassOf N x = integralLocalHomologyEquiv N.space x d
      (localIntegralHomologyMap N.space x d N.fundamentalClass) from h.symm,
      LinearEquiv.symm_apply_apply]
    exact he
  have gen (a : Relative.Homology ℤ ({x}ᶜ : Set N.space) d) : a = e₂ a • g := by
    apply e₂.injective
    rw [map_zsmul, h₂, smul_eq_mul, mul_one]
  have k : e₂ (pointClassOf N x) * e₁ g = 1 := by
    rw [← h₁]
    conv_rhs => rw [gen (pointClassOf N x), map_zsmul, smul_eq_mul]
  refine ⟨e₂ (pointClassOf N x), ?_, gen _⟩
  rcases Int.eq_one_or_neg_one_of_mul_eq_one k with h | h
  · exact Or.inl h
  · exact Or.inr h

def chartPointClass {N : ClosedOrientedManifold.{0} d}
    (c : OpenPartialHomeomorph N.space (Fin d → ℝ)) (x : N.space) (hx : x ∈ c.source) :
    Relative.Homology ℤ ({x}ᶜ : Set N.space) d :=
  relativeEquivChains N.space ({x}ᶜ : Set N.space) d (chartLocalClass d c x hx)

theorem chartPointClass_generator {N : ClosedOrientedManifold.{0} d}
    (c : OpenPartialHomeomorph N.space (Fin d → ℝ)) (x : N.space) (hx : x ∈ c.source) :
    ∃ e : Relative.Homology ℤ ({x}ᶜ : Set N.space) d ≃ₗ[ℤ] ℤ, e (chartPointClass c x hx) = 1 := by
  refine ⟨(relativeEquivChains N.space ({x}ᶜ : Set N.space) d).symm.trans
    (chartCoordinate d c x hx), ?_⟩
  rw [LinearEquiv.trans_apply, chartPointClass, LinearEquiv.symm_apply_apply]
  exact isoTrans_apply_inv (chartIso d c x hx d) (RealLocalHomology.Cycles.topIso d) (1 : ℤ)

theorem chartPointClass_eventually {N : ClosedOrientedManifold.{0} d}
    (c : OpenPartialHomeomorph N.space (Fin d → ℝ)) (x : N.space) (hx : x ∈ c.source)
    (h : pointClassOf N x = chartPointClass c x hx) :
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ c.source, pointClassOf N y = chartPointClass c y hy := by
  have := N.hausdorff
  let U : Set N.space := (univ : Set N.space)ᶜ
  let a : HomologyWithSupports.Cycles.singularHomologyWithSupport (TopCat.of N.space) univ d :=
    (relativeEquivChains N.space U d).symm
      ((Chains.supportedComplex ℤ U).projection.homologyMap d
        (integralAbsoluteHomologyEquiv N.space d N.fundamentalClass))
  have key (y : N.space) :
      relativeEquivChains N.space ({y}ᶜ : Set N.space) d
        (LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of N.space) univ y
          (mem_univ y) d a) = pointClassOf N y := by
    have hmaps : MapsTo (𝟙 (TopCat.of N.space)) U ({y}ᶜ : Set N.space) :=
      fun _ hw _ => hw (mem_univ _)
    have n := relativeEquivChains_natural (𝟙 (TopCat.of N.space)) hmaps d a
    refine n.trans ?_
    rw [show relativeEquivChains (TopCat.of N.space) U d a = _ from
      LinearEquiv.apply_symm_apply _ _]
    obtain ⟨z, hz, hzc⟩ := (singularComplex ℤ N.space).exists_representative d
      (integralAbsoluteHomologyEquiv N.space d N.fundamentalClass)
    unfold pointClassOf
    rw [← hzc]
    erw [ChainMap.homologyMap_cycleClass, ChainMap.homologyMap_cycleClass]
    refine congrArg ((Relative.complex ℤ ({y}ᶜ : Set N.space)).quotientMap d) (Subtype.ext ?_)
    exact congrArg ((Chains.supportedComplex ℤ ({y}ᶜ : Set N.space)).projection.f d)
      (push_id ℤ d z)
  have one : LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of N.space) univ x
      (mem_univ x) d a = (1 : ℤ) • chartLocalClass d c x hx := by
    apply (relativeEquivChains N.space ({x}ᶜ : Set N.space) d).injective
    rw [key, one_zsmul]
    unfold chartPointClass at h
    exact h
  filter_upwards [chartLocalClass_locallyConstant_multiple d c a x hx 1 one] with y hy hys
  rw [← key y, hy hys, one_zsmul]
  rfl

theorem chartPointClass_of_transition {N : ClosedOrientedManifold.{0} d}
    (c c' : OpenPartialHomeomorph N.space (Fin d → ℝ)) (x : N.space) (hx : x ∈ c.source)
    (hx' : x ∈ c'.source) (hdet : (fderiv ℝ (c.symm.trans c') (c x)).det ≠ 0) :
    chartPointClass c' x hx' =
      (SignType.sign (fderiv ℝ (c.symm.trans c') (c x)).det : ℤ) • chartPointClass c x hx := by
  have := N.hausdorff
  exact chartLocalClass_of_transition c c' x hx hx' hdet

theorem det_fderiv_transition_ne_zero {X : Type} [TopologicalSpace X]
    (c c' : OpenPartialHomeomorph X (Fin d → ℝ))
    (h : ContDiffOn ℝ ∞ (c.symm.trans c') (c.symm.trans c').source)
    (h' : ContDiffOn ℝ ∞ (c'.symm.trans c) (c'.symm.trans c).source) (w : Fin d → ℝ)
    (hw : w ∈ (c.symm.trans c').source) : (fderiv ℝ (c.symm.trans c') w).det ≠ 0 := by
  let T := c.symm.trans c'
  have hv : T w ∈ (c'.symm.trans c).source := by
    have := T.map_source hw
    exact this
  have h₁ : DifferentiableAt ℝ T w :=
    (h.contDiffAt (T.open_source.mem_nhds hw)).differentiableAt (by simp)
  have h₂ : DifferentiableAt ℝ (c'.symm.trans c) (T w) :=
    (h'.contDiffAt ((c'.symm.trans c).open_source.mem_nhds hv)).differentiableAt (by simp)
  have e : (c'.symm.trans c) ∘ T =ᶠ[𝓝 w] id := by
    filter_upwards [T.open_source.mem_nhds hw] with v hv
    change c (c'.symm (c' (c.symm v))) = v
    rw [c'.left_inv (show c.symm v ∈ c'.source from hv.2),
      c.right_inv (show v ∈ c.target from hv.1)]
  have k := (h₂.hasFDerivAt.comp w h₁.hasFDerivAt).congr_of_eventuallyEq e.symm
  have u := k.unique (hasFDerivAt_id w)
  intro z
  have dd := congrArg (fun L : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) => LinearMap.det L.toLinearMap) u
  change LinearMap.det ((fderiv ℝ (c'.symm.trans c) (T w)).toLinearMap ∘ₗ
    (fderiv ℝ T w).toLinearMap) = LinearMap.det LinearMap.id at dd
  rw [LinearMap.det_comp, LinearMap.det_id] at dd
  change LinearMap.det (fderiv ℝ T w).toLinearMap = 0 at z
  rw [z, mul_zero] at dd
  exact zero_ne_one dd

theorem exists_positive_smooth_atlas (hd : 0 < d) (N : ClosedOrientedManifold.{0} d)
    (hN : IsSmoothAtlas N) :
    ∃ cs : ChartedSpace (Fin d → ℝ) N.space,
      (∀ c ∈ cs.atlas, IsSmoothChart N c) ∧ letI := cs; PositivelyOriented d N.space := by
  have : IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ N.space := hN
  obtain ⟨R, hR⟩ := exists_reflection_clm hd
  have smooth (c : OpenPartialHomeomorph N.space (Fin d → ℝ)) (hc : IsSmoothChart N c)
      (c' : OpenPartialHomeomorph N.space (Fin d → ℝ)) (hc' : IsSmoothChart N c') :
      ContDiffOn ℝ ∞ (c.symm.trans c') (c.symm.trans c').source := by
    have h := (IsManifold.compatible_of_mem_maximalAtlas hc hc').1
    simpa [contDiffPregroupoid] using h
  have each (x : N.space) : ∃ c : OpenPartialHomeomorph N.space (Fin d → ℝ),
      IsSmoothChart N c ∧ x ∈ c.source ∧
        ∀ y (hy : y ∈ c.source), pointClassOf N y = chartPointClass c y hy := by
    let c₀ := chartAt (Fin d → ℝ) x
    have h₀ : IsSmoothChart N c₀ := IsManifold.chart_mem_maximalAtlas x
    have hx₀ : x ∈ c₀.source := mem_chart_source (Fin d → ℝ) x
    have fix : ∃ c : OpenPartialHomeomorph N.space (Fin d → ℝ),
        IsSmoothChart N c ∧ ∃ hx : x ∈ c.source, pointClassOf N x = chartPointClass c x hx := by
      obtain ⟨m, hm, e⟩ := exists_pointClass_sign N x _ (chartPointClass_generator c₀ x hx₀)
      rcases hm with rfl | rfl
      · exact ⟨c₀, h₀, hx₀, e.trans (one_zsmul _)⟩
      · let c₁ := c₀.transHomeomorph R.toHomeomorph
        have h₁ : IsSmoothChart N c₁ := by
          refine (isSmoothChart_iff_contDiffOn N c₁).mpr fun a ha => ?_
          have h := (isSmoothChart_iff_contDiffOn N c₀).mp h₀ a ha
          exact ⟨R.contDiff.comp_contDiffOn h.1,
            h.2.comp R.symm.contDiff.contDiffOn fun v hv => hv⟩
        have hx₁ : x ∈ c₁.source := hx₀
        have near : (c₀.symm.trans c₁ : (Fin d → ℝ) → (Fin d → ℝ)) =ᶠ[𝓝 (c₀ x)] R := by
          filter_upwards [c₀.open_target.mem_nhds (c₀.map_source hx₀)] with v hv
          change R (c₀ (c₀.symm v)) = R v
          rw [c₀.right_inv hv]
        have hder : fderiv ℝ (c₀.symm.trans c₁) (c₀ x) = (R : (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) := by
          rw [near.fderiv_eq]
          exact R.fderiv
        have t := chartPointClass_of_transition c₀ c₁ x hx₀ hx₁ (by
          rw [hder, hR]
          norm_num)
        rw [hder, hR, sign_neg (by norm_num : (-1 : ℝ) < 0)] at t
        exact ⟨c₁, h₁, hx₁, e.trans t.symm⟩
    obtain ⟨c, hc, hx, e⟩ := fix
    obtain ⟨W, hW, hWo, hxW⟩ := mem_nhds_iff.mp (chartPointClass_eventually c x hx e)
    let c' := c.restrOpen W hWo
    have hc' : IsSmoothChart N c' := by
      refine (isSmoothChart_iff_contDiffOn N c').mpr fun a ha => ?_
      have h := (isSmoothChart_iff_contDiffOn N c).mp hc a ha
      exact ⟨h.1.mono fun v hv => ⟨hv.1, hv.2.1⟩, h.2.mono fun v hv => ⟨hv.1.1, hv.2⟩⟩
    refine ⟨c', hc', ⟨hx, hxW⟩, fun y hy => ?_⟩
    refine (hW hy.2 hy.1).trans ?_
    have near : (c.symm.trans c' : (Fin d → ℝ) → (Fin d → ℝ)) =ᶠ[𝓝 (c y)] id := by
      filter_upwards [c.open_target.mem_nhds (c.map_source hy.1)] with v hv
      change c (c.symm v) = v
      exact c.right_inv hv
    have hder : fderiv ℝ (c.symm.trans c') (c y) = ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
      rw [near.fderiv_eq, fderiv_id]
    have one : (fderiv ℝ (c.symm.trans c') (c y)).det = 1 := by
      rw [hder]
      exact LinearMap.det_id
    have t := chartPointClass_of_transition c c' y hy.1 hy (by
      rw [one]
      exact one_ne_zero)
    rw [one, sign_one, SignType.coe_one, one_zsmul] at t
    exact t.symm
  choose c hc hx e using each
  refine ⟨{ atlas := range c
            chartAt := c
            mem_chart_source := hx
            chart_mem_atlas := fun x => mem_range_self x }, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact hc x
  · rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ w hw
    have hdet := det_fderiv_transition_ne_zero (c x) (c x')
      (smooth _ (hc x) _ (hc x')) (smooth _ (hc x') _ (hc x)) w hw
    have hy : (c x).symm w ∈ (c x).source := (c x).map_target hw.1
    have hy' : (c x).symm w ∈ (c x').source := hw.2
    have hw' : c x ((c x).symm w) = w := (c x).right_inv hw.1
    have t := chartPointClass_of_transition (c x) (c x') _ hy hy' (by rwa [hw'])
    rw [hw', ← e x' _ hy', ← e x _ hy] at t
    obtain ⟨en, hen⟩ := chartPointClass_generator (c x) _ hy
    rw [← e x _ hy] at hen
    have s := congrArg en t
    rw [map_zsmul, smul_eq_mul, hen, mul_one] at s
    rcases lt_or_gt_of_ne hdet with h | h
    · rw [sign_neg h] at s
      exact absurd s (by decide)
    · exact h

end Novikov.WallSurgery.Tori
