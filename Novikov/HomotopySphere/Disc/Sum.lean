module

public import Novikov.HomotopySphere.Disc.Discs
public import Novikov.HomotopySphere.Disc.Homotopy

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Function Set Filter Topology TopologicalSpace Metric
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel IsSmoothOpenEmbedding openUnitBall CompactManifold)
open Framed.SumLemma (inversion)

variable {n : ℕ}

def oldChart (M : OrientedHomotopySphere.{u} n) (p : M.space) {X : Type u} [TopologicalSpace X]
    [Nonempty (puncture M p)] (old : puncture M p → X) (hold : IsOpenEmbedding old) :
    OpenPartialHomeomorph M.space X :=
  ((puncture M p).openPartialHomeomorphSubtypeCoe ‹_›).symm.trans
    (hold.toOpenPartialHomeomorph old)

section OldChart

variable {M : OrientedHomotopySphere.{u} n} {p : M.space} {X : Type u} [TopologicalSpace X]
  [Nonempty (puncture M p)] {old : puncture M p → X} {hold : IsOpenEmbedding old}

theorem oldChart_source : (oldChart M p old hold).source = {p}ᶜ := by
  ext a
  have t := (puncture M p).openPartialHomeomorphSubtypeCoe_target ‹_›
  constructor
  · intro h
    have h' : a ∈ ((puncture M p).openPartialHomeomorphSubtypeCoe ‹_›).target := h.1
    rw [t] at h'
    exact h'
  · intro h
    refine ⟨?_, trivial⟩
    change a ∈ ((puncture M p).openPartialHomeomorphSubtypeCoe ‹_›).target
    rw [t]
    exact h

theorem oldChart_apply {a : M.space} (ha : a ∈ puncture M p) :
    oldChart M p old hold a = old ⟨a, ha⟩ := by
  change old (((puncture M p).openPartialHomeomorphSubtypeCoe ‹_›).symm a) = _
  exact congrArg old (Subtype.ext
    (((puncture M p).openPartialHomeomorphSubtypeCoe ‹_›).right_inv (by simpa using ha)))

theorem oldChart_coe (a : puncture M p) : oldChart M p old hold a.1 = old a :=
  oldChart_apply a.2

theorem mem_oldChart_source (a : puncture M p) : a.1 ∈ (oldChart M p old hold).source := by
  rw [oldChart_source]
  exact a.2

theorem oldChart_target : (oldChart M p old hold).target = range old := by
  refine Subset.antisymm (fun x hx => ?_) ?_
  · have hy := (oldChart M p old hold).map_target hx
    have h := (oldChart M p old hold).right_inv hx
    rw [oldChart_source] at hy
    rw [oldChart_apply hy] at h
    exact ⟨_, h⟩
  · rintro _ ⟨a, rfl⟩
    rw [← oldChart_coe (hold := hold) a]
    exact (oldChart M p old hold).map_source (mem_oldChart_source a)

theorem oldChart_symm_apply (a : puncture M p) :
    (oldChart M p old hold).symm (old a) = a.1 := by
  have h := (oldChart M p old hold).left_inv (mem_oldChart_source (hold := hold) a)
  rwa [oldChart_coe] at h

variable [ChartedSpace (Fin n → ℝ) X] [IsManifold (closedModel n) ∞ X]
  (hs : IsSmoothOpenEmbedding (closedModel n) (closedModel n) old)

omit [IsManifold (closedModel n) ∞ X] in
include hs in
theorem contMDiffOn_oldChart : ContMDiffOn (closedModel n) (closedModel n) ∞
    (oldChart M p old hold) (oldChart M p old hold).source := by
  intro a ha
  rw [oldChart_source] at ha
  classical
  have : Nonempty (puncture M p) := ‹_›
  set g : M.space → puncture M p := fun b =>
    if h : b ∈ puncture M p then ⟨b, h⟩ else Classical.arbitrary _ with hg
  have ho : ∀ᶠ b in 𝓝 a, b ∈ puncture M p := (puncture M p).isOpen.mem_nhds ha
  have hgs : ContMDiffAt (closedModel n) (closedModel n) ∞ g a := by
    refine contMDiffAt_opens (contMDiffAt_id.congr_of_eventuallyEq ?_)
    filter_upwards [ho] with b hb
    exact congrArg Subtype.val (dite_eq_left hb)
  refine (((hs.isLocalDiffeomorph.contMDiff _).comp a hgs).congr_of_eventuallyEq ?_)
    |>.contMDiffWithinAt
  filter_upwards [ho] with b hb
  rw [oldChart_apply hb]
  exact congrArg old (dite_eq_left hb).symm

omit [IsManifold (closedModel n) ∞ X] in
include hs in
theorem contMDiffOn_oldChart_symm : ContMDiffOn (closedModel n) (closedModel n) ∞
    (oldChart M p old hold).symm (oldChart M p old hold).target := by
  obtain ⟨g, hg, hgs⟩ := exists_smooth_inverse hs
  intro x hx
  rw [oldChart_target] at hx
  obtain ⟨a, rfl⟩ := hx
  have c : ContMDiffAt (closedModel n) (closedModel n) ∞ (fun x => (g x : M.space)) (old a) :=
    contMDiff_subtype_val.contMDiffAt.comp (old a) (hgs a)
  refine (c.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hold.isOpen_range.mem_nhds (mem_range_self a)] with x hx
  obtain ⟨b, rfl⟩ := hx
  rw [oldChart_symm_apply, hg]

include hs in
theorem oldChart_trans_mem_maximalAtlas {φ : OpenPartialHomeomorph M.space (Fin n → ℝ)}
    (hφ : φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space) :
    (oldChart M p old hold).symm.trans φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ X := by
  refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
  · exact (contMDiffOn_of_mem_maximalAtlas hφ).comp
      ((contMDiffOn_oldChart_symm hs).mono fun x hx => hx.1) fun x hx => hx.2
  · exact (contMDiffOn_oldChart hs).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas hφ).mono fun x hx => hx.1) fun x hx => hx.2

end OldChart

theorem nonempty_puncture [NeZero n] {M : OrientedHomotopySphere.{u} n}
    {d : openUnitBall n → M.space} (hd : IsOpenEmbedding d) :
    Nonempty (puncture M (d (ballCenter n))) := by
  have h : (EuclideanSpace.single 0 (1 / 2) : EuclideanSpace ℝ (Fin n)) ∈ openUnitBall n := by
    refine mem_ball_zero_iff.2 ?_
    rw [PiLp.norm_single]
    norm_num
  refine ⟨⟨d ⟨_, h⟩, fun e => ?_⟩⟩
  have e' := congrArg (fun v : openUnitBall n => (v : EuclideanSpace ℝ (Fin n)) 0)
    (hd.injective e)
  simp [ballCenter] at e'

theorem det_pos_symm {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin n → ℝ) X]
    [IsManifold (closedModel n) ∞ X] {φ ψ : OpenPartialHomeomorph X (Fin n → ℝ)}
    (hφ : φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ X)
    (hψ : ψ ∈ IsManifold.maximalAtlas (closedModel n) ∞ X) {x : X} (hx : x ∈ φ.source)
    (hx' : x ∈ ψ.source) (h : 0 < (fderiv ℝ (φ.symm.trans ψ) (φ x)).det) :
    0 < (fderiv ℝ (ψ.symm.trans φ) (ψ x)).det := by
  have m₁ : φ x ∈ (φ.symm.trans ψ).source := ⟨φ.map_source hx, by
    change φ.symm (φ x) ∈ ψ.source
    rwa [φ.left_inv hx]⟩
  have m₂ : ψ x ∈ (ψ.symm.trans φ).source := ⟨ψ.map_source hx', by
    change ψ.symm (ψ x) ∈ φ.source
    rwa [ψ.left_inv hx']⟩
  have d₁ := (((contDiffOn_transition hφ hψ).contDiffAt
    ((φ.symm.trans ψ).open_source.mem_nhds m₁)).differentiableAt (by simp)).hasFDerivAt
  have d₂ := (((contDiffOn_transition hψ hφ).contDiffAt
    ((ψ.symm.trans φ).open_source.mem_nhds m₂)).differentiableAt (by simp)).hasFDerivAt
  have e₂ : (ψ.symm.trans φ) (ψ x) = φ x := by
    change φ (ψ.symm (ψ x)) = φ x
    rw [ψ.left_inv hx']
  have d₁' : HasFDerivAt (φ.symm.trans ψ) (fderiv ℝ (φ.symm.trans ψ) (φ x))
      ((ψ.symm.trans φ) (ψ x)) := by
    rw [e₂]
    exact d₁
  have comp := d₁'.comp (ψ x) d₂
  have ident : HasFDerivAt ((φ.symm.trans ψ) ∘ (ψ.symm.trans φ))
      (ContinuousLinearMap.id ℝ (Fin n → ℝ)) (ψ x) := by
    refine (hasFDerivAt_id (ψ x)).congr_of_eventuallyEq ?_
    filter_upwards [(ψ.symm.trans φ).open_source.mem_nhds m₂] with v hv
    change ψ (φ.symm (φ (ψ.symm v))) = v
    rw [show φ.symm (φ (ψ.symm v)) = ψ.symm v from φ.left_inv hv.2]
    exact ψ.right_inv hv.1
  have hc := comp.unique ident
  have hdet := congrArg (fun A : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) => LinearMap.det A.toLinearMap) hc
  change LinearMap.det ((fderiv ℝ (φ.symm.trans ψ) (φ x)).toLinearMap ∘ₗ
    (fderiv ℝ (ψ.symm.trans φ) (ψ x)).toLinearMap) = LinearMap.det LinearMap.id at hdet
  rw [LinearMap.det_comp, LinearMap.det_id] at hdet
  exact pos_of_mul_pos_right (hdet.symm ▸ one_pos) h.le

theorem det_neck_transition [NeZero n] {X : Type u} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] [IsManifold (closedModel n) ∞ X]
    {M₁ M₂ : OrientedHomotopySphere.{u} n} {d₁ : openUnitBall n → M₁.space}
    {d₂ : openUnitBall n → M₂.space}
    (h₁ : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d₁)
    (h₂ : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d₂)
    (O₁ : OpenPartialHomeomorph M₁.space X) (O₂ : OpenPartialHomeomorph M₂.space X)
    (hs₂ : ∀ z : openUnitBall n, (z : EuclideanSpace ℝ (Fin n)) ≠ 0 → d₂ z ∈ O₂.source)
    (hglue : ∀ z : openUnitBall n, (z : EuclideanSpace ℝ (Fin n)) ≠ 0 →
      O₁ (d₁ z) = O₂ (d₂ (ballFlip z)))
    {φ₁ : OpenPartialHomeomorph M₁.space (Fin n → ℝ)}
    {φ₂ : OpenPartialHomeomorph M₂.space (Fin n → ℝ)}
    (hφ₁ : φ₁ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space)
    (hφ₂ : φ₂ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₂.space)
    (z : openUnitBall n) (hz : (z : EuclideanSpace ℝ (Fin n)) ≠ 0)
    (m₁ : d₁ z ∈ φ₁.source) (m₂ : d₂ (ballFlip z) ∈ φ₂.source) :
    (fderiv ℝ ((O₁.symm.trans φ₁).symm.trans (O₂.symm.trans φ₂)) (φ₁ (d₁ z))).det =
        (fderiv ℝ ((discChart h₂).trans φ₂) (coordinateInversion ((discCoords n).symm z.1))).det *
          (fderiv ℝ coordinateInversion ((discCoords n).symm z.1)).det *
          (fderiv ℝ (φ₁.symm.trans (discChart h₁).symm) (φ₁ (d₁ z))).det ∧
      (fderiv ℝ coordinateInversion ((discCoords n).symm z.1)).det < 0 := by
  set u := (discCoords n).symm z.1 with hu
  have hcu : discCoords n u = z.1 := (discCoords n).apply_symm_apply _
  have hinv : coordinateInversion u = (discCoords n).symm (ballFlip z).1 := by
    rw [coordinateInversion, hcu, coe_ballFlip hz]
  have hz1 : ‖discCoords n u‖ < 1 := hcu.symm ▸ mem_ball_zero_iff.1 z.2
  obtain ⟨A, hA, hAdet⟩ := exists_hasFDerivAt_coordinateInversion (y := u) (hcu.symm ▸ hz) hz1
  set G₁ := φ₁.symm.trans (discChart h₁).symm with hG₁
  set G₂ := (discChart h₂).trans φ₂ with hG₂
  set v := φ₁ (d₁ z) with hv
  have hG₁v : G₁ v = u := by
    change (discChart h₁).symm (φ₁.symm (φ₁ (d₁ z))) = u
    rw [φ₁.left_inv m₁, ← discChart_coords h₁ z]
    exact (discChart h₁).left_inv (mem_discChart_source h₁ z)
  have mv : v ∈ G₁.source := ⟨φ₁.map_source m₁, by
    change φ₁.symm (φ₁ (d₁ z)) ∈ (discChart h₁).target
    rw [φ₁.left_inv m₁, discChart_target]
    exact mem_range_self z⟩
  have mw : coordinateInversion u ∈ G₂.source := by
    rw [hinv]
    refine ⟨mem_discChart_source h₂ _, ?_⟩
    change discChart h₂ _ ∈ φ₂.source
    rw [discChart_coords]
    exact m₂
  have dG₁ : HasFDerivAt G₁ (fderiv ℝ G₁ v) v :=
    (((contDiffOn_transition hφ₁ (discChart_symm_mem_maximalAtlas h₁)).contDiffAt
      (G₁.open_source.mem_nhds mv)).differentiableAt (by simp)).hasFDerivAt
  have dG₂ : HasFDerivAt G₂ (fderiv ℝ G₂ (coordinateInversion u)) (coordinateInversion u) :=
    (((contDiffOn_transition (discChart_symm_mem_maximalAtlas h₂) hφ₂).contDiffAt
      (G₂.open_source.mem_nhds mw)).differentiableAt (by simp)).hasFDerivAt
  have hA' : HasFDerivAt coordinateInversion A (G₁ v) := by
    rw [hG₁v]
    exact hA
  have dG₂' : HasFDerivAt G₂ (fderiv ℝ G₂ (coordinateInversion u))
      (coordinateInversion (G₁ v)) := by
    rw [hG₁v]
    exact dG₂
  have comp := dG₂'.comp v (hA'.comp v dG₁)
  have germ : (O₁.symm.trans φ₁).symm.trans (O₂.symm.trans φ₂) =ᶠ[𝓝 v]
      G₂ ∘ coordinateInversion ∘ G₁ := by
    have hne : ∀ᶠ y in 𝓝 v, discCoords n (G₁ y) ≠ 0 := by
      have hc : ContinuousAt (fun y => discCoords n (G₁ y)) v :=
        (discCoords n).continuous.continuousAt.comp dG₁.continuousAt
      refine hc.eventually_ne ?_
      rw [hG₁v, hcu]
      exact hz
    filter_upwards [G₁.open_source.mem_nhds mv, hne] with y hy hy0
    set a := φ₁.symm y with ha
    have har : a ∈ range d₁ := by
      have h : a ∈ (discChart h₁).target := hy.2
      rwa [discChart_target] at h
    obtain ⟨w, hw⟩ := har
    have hG₁y : G₁ y = (discCoords n).symm w.1 := by
      change (discChart h₁).symm a = _
      rw [← hw, ← discChart_coords h₁ w]
      exact (discChart h₁).left_inv (mem_discChart_source h₁ w)
    have hw0 : (w : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
      rwa [hG₁y, (discCoords n).apply_symm_apply] at hy0
    have hi : coordinateInversion (G₁ y) = (discCoords n).symm (ballFlip w).1 := by
      rw [hG₁y, coordinateInversion, (discCoords n).apply_symm_apply, coe_ballFlip hw0]
    change φ₂ (O₂.symm (O₁ a)) = φ₂ (discChart h₂ (coordinateInversion (G₁ y)))
    rw [hi, discChart_coords, ← hw, hglue w hw0,
      O₂.left_inv (hs₂ _ (ballFlip_ne_zero hw0))]
  refine ⟨?_, ?_⟩
  · rw [(comp.congr_of_eventuallyEq germ).fderiv, hA.fderiv]
    change LinearMap.det ((fderiv ℝ G₂ (coordinateInversion u)).toLinearMap ∘ₗ
      (A.toLinearMap ∘ₗ (fderiv ℝ G₁ v).toLinearMap)) = _
    rw [LinearMap.det_comp, LinearMap.det_comp, ← mul_assoc]
  · rw [hA.fderiv]
    exact hAdet

theorem chartSign_reflected_disc [NeZero n] {M : OrientedHomotopySphere.{u} n}
    {d : openUnitBall n → M.space} (hd : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d)
    (hp : IsPositiveDisc (isSmoothOpenEmbedding_comp_ballReflect hd)) (z : openUnitBall n)
    (hx : d z ∈ (discChart hd).symm.source) :
    chartSign M (discChart hd).symm (d z) hx = -generatorSign.{u} n := by
  set hd' := isSmoothOpenEmbedding_comp_ballReflect hd with hhd'
  set ψ := (discChart hd').symm with hψ
  set χ := (discChart hd).symm with hχ
  have hx' : d z ∈ ψ.source := by
    change d z ∈ (discChart hd').target
    rw [discChart_target]
    exact ⟨ballReflect z, congrArg d (ballReflect_ballReflect z)⟩
  have e : ∀ w, χ ((d ∘ ballReflect) w) = coordinateReflection n (ψ ((d ∘ ballReflect) w)) := by
    intro w
    have a₁ := (discChart hd').left_inv (mem_discChart_source hd' w)
    have a₂ := (discChart hd).left_inv (mem_discChart_source hd (ballReflect w))
    rw [discChart_coords] at a₁ a₂
    change χ (d (ballReflect w)) = _
    rw [hχ, hψ, a₂, a₁]
    apply (discCoords n).injective
    rw [discCoords_coordinateReflection, (discCoords n).apply_symm_apply,
      (discCoords n).apply_symm_apply]
    rfl
  have germ : ψ.symm.trans χ =ᶠ[𝓝 (ψ (d z))] coordinateReflection n := by
    have hm : ∀ᶠ y in 𝓝 (ψ (d z)), y ∈ (discChart hd').source := by
      refine (discChart hd').open_source.mem_nhds ?_
      exact ψ.map_source hx'
    filter_upwards [hm] with y hy
    have hy' : discChart hd' y ∈ range (d ∘ ballReflect) := by
      rw [← discChart_target hd']
      exact (discChart hd').map_source hy
    obtain ⟨w, hw⟩ := hy'
    change χ (discChart hd' y) = coordinateReflection n y
    rw [← hw, e w, hw]
    exact congrArg _ ((discChart hd').left_inv hy)
  have hf : fderiv ℝ (ψ.symm.trans χ) (ψ (d z)) =
      (coordinateReflection n : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) := by
    rw [germ.fderiv_eq, (coordinateReflection n).fderiv]
  have hdet : (fderiv ℝ (ψ.symm.trans χ) (ψ (d z))).det ≠ 0 := by
    rw [hf, det_coordinateReflection]
    norm_num
  rw [chartSign_eq_mul_sign M ψ χ (d z) hx' hx hdet, hf, sign_det_coordinateReflection,
    (isPositiveChart_iff M ψ).1 hp (d z) hx']
  ring

theorem exists_globalClass (X : TopCat.{0}) [T2Space X] [CompactSpace X]
    [ChartedSpace (Fin n → ℝ) X] (hpos : PositivelyOriented n X) :
    ∃ w : integralHomology X n, ∀ y : X,
      (realLocalEquiv X y n).symm (localIntegralHomologyMap X y n w) =
        orientedLocalClass n (M := X) y := by
  obtain ⟨a, ha, -⟩ := existsUnique_orientedFundamentalClass n (M := X) hpos Set.univ
    isCompact_univ
  obtain ⟨b, hb⟩ := exists_integralClass_of_supportedOnUniv X n a
  refine ⟨HomologicalComplex.homologyMap
    (RealLocalHomology.Cycles.coefficientIso.hom.app X) n b, fun y => ?_⟩
  refine (localHomologyToPoint_globalClass _ y).symm.trans ?_
  have h := congrArg (fun q => HomologicalComplex.homologyMap (q.app X) n)
    RealLocalHomology.Cycles.coefficientIso.hom_inv_id
  simp only [NatTrans.comp_app, HomologicalComplex.homologyMap_comp, NatTrans.id_app,
    HomologicalComplex.homologyMap_id] at h
  have h' : HomologicalComplex.homologyMap
      (RealLocalHomology.Cycles.coefficientIso.inv.app X) n
      (HomologicalComplex.homologyMap
        (RealLocalHomology.Cycles.coefficientIso.hom.app X) n b) = b :=
    ConcreteCategory.congr_hom h b
  rw [h', hb]
  exact ha y (Set.mem_univ y)

theorem exists_connectedSum_of_discs (hn : 5 ≤ n) (M₁ M₂ : OrientedHomotopySphere.{u} n)
    (d₁ : openUnitBall n → M₁.space) (d₂ : openUnitBall n → M₂.space)
    (h₁ : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d₁)
    (h₂ : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d₂) [NeZero n]
    (hp₁ : IsPositiveDisc h₁) (hp₂ : IsPositiveDisc (isSmoothOpenEmbedding_comp_ballReflect h₂)) :
    ∃ (M : OrientedHomotopySphere.{u} n) (c : ConnectedSum M₁ M₂ M),
      c.disc₁ = d₁ ∧ c.disc₂ = d₂ := by
  obtain ⟨G⟩ := nonempty_gluing M₁.toCompactManifold M₂.toCompactManifold d₁ d₂ h₁ h₂
  obtain ⟨htpy⟩ := nonempty_homotopyEquiv_sphere_of_gluing hn M₁ M₂ d₁ d₂ h₁ h₂ G
  set X := G.total.carrier with hX
  have : Nonempty (puncture M₁ (d₁ (ballCenter n))) := nonempty_puncture h₁.isOpenEmbedding
  have : Nonempty (puncture M₂ (d₂ (ballCenter n))) := nonempty_puncture h₂.isOpenEmbedding
  let old₁ : puncture M₁ (d₁ (ballCenter n)) → X := G.old₁
  let old₂ : puncture M₂ (d₂ (ballCenter n)) → X := G.old₂
  have s₁ : IsSmoothOpenEmbedding (closedModel n) (closedModel n) old₁ :=
    G.old₁_isSmoothOpenEmbedding
  have s₂ : IsSmoothOpenEmbedding (closedModel n) (closedModel n) old₂ :=
    G.old₂_isSmoothOpenEmbedding
  set O₁ := oldChart M₁ (d₁ (ballCenter n)) old₁ s₁.isOpenEmbedding with hO₁
  set O₂ := oldChart M₂ (d₂ (ballCenter n)) old₂ s₂.isOpenEmbedding with hO₂
  have hd₁ : ∀ z : openUnitBall n, (z : EuclideanSpace ℝ (Fin n)) ≠ 0 →
      d₁ z ∈ puncture M₁ (d₁ (ballCenter n)) :=
    fun z hz h => hz (congrArg Subtype.val (h₁.isOpenEmbedding.injective h))
  have hd₂ : ∀ z : openUnitBall n, (z : EuclideanSpace ℝ (Fin n)) ≠ 0 →
      d₂ z ∈ puncture M₂ (d₂ (ballCenter n)) :=
    fun z hz h => hz (congrArg Subtype.val (h₂.isOpenEmbedding.injective h))
  have hs₂ : ∀ z : openUnitBall n, (z : EuclideanSpace ℝ (Fin n)) ≠ 0 → d₂ z ∈ O₂.source :=
    fun z hz => mem_oldChart_source ⟨_, hd₂ z hz⟩
  have hglue : ∀ z : openUnitBall n, (z : EuclideanSpace ℝ (Fin n)) ≠ 0 →
      O₁ (d₁ z) = O₂ (d₂ (ballFlip z)) := fun z hz => by
    rw [hO₁, hO₂, oldChart_apply (hd₁ z hz), oldChart_apply (hd₂ _ (ballFlip_ne_zero hz))]
    exact (G.old_eq_old _ _).2 ⟨z, hz, rfl, rfl⟩
  set A : Set (OpenPartialHomeomorph X (Fin n → ℝ)) :=
    {ψ | (∃ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space, IsPositiveChart M₁ φ ∧
        φ.source ⊆ O₁.source ∧ ψ = O₁.symm.trans φ) ∨
      (∃ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₂.space, IsPositiveChart M₂ φ ∧
        φ.source ⊆ O₂.source ∧ ψ = O₂.symm.trans φ)} with hA
  have hAmax : ∀ ψ ∈ A, ψ ∈ IsManifold.maximalAtlas (closedModel n) ∞ X := by
    rintro ψ (⟨φ, hφ, -, -, rfl⟩ | ⟨φ, hφ, -, -, rfl⟩)
    exacts [oldChart_trans_mem_maximalAtlas s₁ hφ, oldChart_trans_mem_maximalAtlas s₂ hφ]
  have same : ∀ {M : OrientedHomotopySphere.{u} n} (O : OpenPartialHomeomorph M.space X)
      (φ φ' : OpenPartialHomeomorph M.space (Fin n → ℝ)),
      φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space →
      φ' ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space →
      IsPositiveChart M φ → IsPositiveChart M φ' → φ.source ⊆ O.source →
      ∀ x, x ∈ (O.symm.trans φ).source → x ∈ (O.symm.trans φ').source →
        0 < (fderiv ℝ ((O.symm.trans φ).symm.trans (O.symm.trans φ'))
          ((O.symm.trans φ) x)).det := by
    intro M O φ φ' hφ hφ' hp hp' hsub x hx hx'
    have germ : (O.symm.trans φ).symm.trans (O.symm.trans φ') =ᶠ[𝓝 ((O.symm.trans φ) x)]
        φ.symm.trans φ' := by
      filter_upwards [φ.open_target.mem_nhds (φ.map_source hx.2)] with v hv
      change φ' (O.symm (O (φ.symm v))) = φ' (φ.symm v)
      rw [O.left_inv (hsub (φ.map_target hv))]
    rw [germ.fderiv_eq]
    exact det_pos_of_isPositiveChart hp hp' (O.symm x) hx.2 hx'.2
      (det_transition_ne_zero hφ hφ' hx.2 hx'.2)
  have cross : ∀ φ₁ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space, ∀ φ₂ ∈
      IsManifold.maximalAtlas (closedModel n) ∞ M₂.space, IsPositiveChart M₁ φ₁ →
      IsPositiveChart M₂ φ₂ → φ₁.source ⊆ O₁.source → φ₂.source ⊆ O₂.source →
      ∀ x, x ∈ (O₁.symm.trans φ₁).source → x ∈ (O₂.symm.trans φ₂).source →
        0 < (fderiv ℝ ((O₁.symm.trans φ₁).symm.trans (O₂.symm.trans φ₂))
          ((O₁.symm.trans φ₁) x)).det := by
    intro φ₁ hφ₁ φ₂ hφ₂ hq₁ hq₂ hsub₁ hsub₂ x hx hx'
    set a := O₁.symm x with ha
    set b := O₂.symm x with hb
    have haO : a ∈ O₁.source := O₁.map_target hx.1
    have hbO : b ∈ O₂.source := O₂.map_target hx'.1
    rw [hO₁, oldChart_source] at haO
    rw [hO₂, oldChart_source] at hbO
    have hax : O₁ a = x := O₁.right_inv hx.1
    have hbx : O₂ b = x := O₂.right_inv hx'.1
    have heq : old₁ ⟨a, haO⟩ = old₂ ⟨b, hbO⟩ := by
      rw [← oldChart_apply (hold := s₁.isOpenEmbedding) haO,
        ← oldChart_apply (hold := s₂.isOpenEmbedding) hbO]
      exact hax.trans hbx.symm
    obtain ⟨z, hz, hza, hzb⟩ := (G.old_eq_old _ _).1 heq
    have m₁ : d₁ z ∈ φ₁.source := by
      have e : d₁ z = a := hza
      rw [e]
      exact hx.2
    have m₂ : d₂ (ballFlip z) ∈ φ₂.source := by
      have e : d₂ (ballFlip z) = b := hzb
      rw [e]
      exact hx'.2
    have hv : (O₁.symm.trans φ₁) x = φ₁ (d₁ z) := congrArg φ₁ hza.symm
    rw [hv]
    obtain ⟨hdet, hneg⟩ := det_neck_transition h₁ h₂ O₁ O₂ hs₂ hglue hφ₁ hφ₂ z hz m₁ m₂
    rw [hdet]
    have p₁ : 0 < (fderiv ℝ (φ₁.symm.trans (discChart h₁).symm) (φ₁ (d₁ z))).det := by
      have md : d₁ z ∈ (discChart h₁).symm.source := by
        change d₁ z ∈ (discChart h₁).target
        rw [discChart_target]
        exact mem_range_self z
      exact det_pos_of_isPositiveChart hq₁ hp₁ (d₁ z) m₁ md
        (det_transition_ne_zero hφ₁ (discChart_symm_mem_maximalAtlas h₁) m₁ md)
    have p₂ : (fderiv ℝ ((discChart h₂).trans φ₂)
        (coordinateInversion ((discCoords n).symm z.1))).det < 0 := by
      set w := ballFlip z with hw
      have md : d₂ w ∈ (discChart h₂).symm.source := by
        change d₂ w ∈ (discChart h₂).target
        rw [discChart_target]
        exact mem_range_self w
      have hu : coordinateInversion ((discCoords n).symm z.1) = (discChart h₂).symm (d₂ w) := by
        rw [coordinateInversion, (discCoords n).apply_symm_apply, ← coe_ballFlip hz, ← hw,
          ← discChart_coords h₂ w]
        exact ((discChart h₂).left_inv (mem_discChart_source h₂ w)).symm
      rw [hu]
      have hne := det_transition_ne_zero (discChart_symm_mem_maximalAtlas h₂) hφ₂ md m₂
      have h := chartSign_eq_mul_sign M₂ (discChart h₂).symm φ₂ (d₂ w) md m₂ hne
      rw [(isPositiveChart_iff M₂ φ₂).1 hq₂ (d₂ w) m₂, chartSign_reflected_disc h₂ hp₂ w md] at h
      have hg := (isUnit_generatorSign.{u} n).ne_zero
      have hs : (SignType.sign (fderiv ℝ ((discChart h₂).symm.symm.trans φ₂)
          ((discChart h₂).symm (d₂ w))).det : ℤ) = -1 := by
        refine mul_right_cancel₀ hg ?_
        rw [neg_one_mul]
        refine neg_injective ?_
        rw [neg_neg, ← mul_neg]
        exact h.symm
      refine lt_of_le_of_ne (not_lt.1 fun hpos => ?_) hne
      have hs' : (SignType.sign (fderiv ℝ ((discChart h₂).symm.symm.trans φ₂)
          ((discChart h₂).symm (d₂ w))).det : ℤ) = 1 := by
        rw [sign_pos (show 0 < (fderiv ℝ ((discChart h₂).symm.symm.trans φ₂)
          ((discChart h₂).symm (d₂ w))).det from hpos)]
        rfl
      rw [hs'] at hs
      exact absurd hs (by decide)
    exact mul_pos (mul_pos_of_neg_of_neg p₂ hneg) p₁
  have pos : ∀ ψ ∈ A, ∀ ψ' ∈ A, ∀ x, x ∈ ψ.source → x ∈ ψ'.source →
      0 < (fderiv ℝ (ψ.symm.trans ψ') (ψ x)).det := by
    intro ψ hψ ψ' hψ' x hx hx'
    have hm := hAmax ψ hψ
    have hm' := hAmax ψ' hψ'
    rcases hψ with ⟨φ, hφ, hp, hsub, rfl⟩ | ⟨φ, hφ, hp, hsub, rfl⟩ <;>
      rcases hψ' with ⟨φ', hφ', hp', hsub', rfl⟩ | ⟨φ', hφ', hp', hsub', rfl⟩
    · exact same O₁ φ φ' hφ hφ' hp hp' hsub x hx hx'
    · exact cross φ hφ φ' hφ' hp hp' hsub hsub' x hx hx'
    · exact det_pos_symm hm' hm hx' hx (cross φ' hφ' φ hφ hp' hp hsub' hsub x hx' hx)
    · exact same O₂ φ φ' hφ hφ' hp hp' hsub x hx hx'
  have cover : ∀ x : X, ∃ ψ ∈ A, x ∈ ψ.source := by
    intro x
    have hx : x ∈ range G.old₁ ∪ range G.old₂ := G.covers ▸ mem_univ x
    rcases hx with ⟨a, ha⟩ | ⟨b, hb⟩
    · have haO : a.1 ∈ O₁.source := mem_oldChart_source ⟨a.1, a.2⟩
      obtain ⟨φ, hφ, haφ, hsub, hp⟩ := exists_positiveChart M₁ a.1 O₁.open_source haO
      refine ⟨_, Or.inl ⟨φ, hφ, hp, hsub, rfl⟩, ?_⟩
      have e : O₁ a.1 = x := (oldChart_coe (hold := s₁.isOpenEmbedding) ⟨a.1, a.2⟩).trans ha
      refine ⟨e ▸ O₁.map_source haO, ?_⟩
      change O₁.symm x ∈ φ.source
      rw [← e, O₁.left_inv haO]
      exact haφ
    · have hbO : b.1 ∈ O₂.source := mem_oldChart_source ⟨b.1, b.2⟩
      obtain ⟨φ, hφ, hbφ, hsub, hp⟩ := exists_positiveChart M₂ b.1 O₂.open_source hbO
      refine ⟨_, Or.inr ⟨φ, hφ, hp, hsub, rfl⟩, ?_⟩
      have e : O₂ b.1 = x := (oldChart_coe (hold := s₂.isOpenEmbedding) ⟨b.1, b.2⟩).trans hb
      refine ⟨e ▸ O₂.map_source hbO, ?_⟩
      change O₂.symm x ∈ φ.source
      rw [← e, O₂.left_inv hbO]
      exact hbφ
  choose c hcA hcx using cover
  have : T2Space X := G.total.hausdorff
  have : SecondCountableTopology X := G.total.secondCountable
  have : Small.{0} X := small_of_secondCountable X
  let : TopologicalSpace (Shrink.{0} X) :=
    TopologicalSpace.induced (equivShrink X).symm G.total.topology
  set eY : X ≃ₜ Shrink.{0} X :=
    (Equiv.toHomeomorphOfIsInducing (equivShrink X).symm ⟨rfl⟩).symm with heY
  have : T2Space (Shrink.{0} X) := eY.t2Space
  have : CompactSpace (Shrink.{0} X) := eY.compactSpace
  let : ChartedSpace (Fin n → ℝ) (TopCat.of (Shrink.{0} X)) :=
    { atlas := {χ | ∃ ψ ∈ A, χ = eY.symm.toOpenPartialHomeomorph.trans ψ}
      chartAt := fun y => eY.symm.toOpenPartialHomeomorph.trans (c (eY.symm y))
      mem_chart_source := fun y => ⟨trivial, hcx _⟩
      chart_mem_atlas := fun y => ⟨_, hcA _, rfl⟩ }
  have hpos : PositivelyOriented n (Shrink.{0} X) := by
    rintro _ ⟨ψ, hψ, rfl⟩ _ ⟨ψ', hψ', rfl⟩ v hv
    have e : ((eY.symm.toOpenPartialHomeomorph.trans ψ).symm.trans
        (eY.symm.toOpenPartialHomeomorph.trans ψ') : (Fin n → ℝ) → (Fin n → ℝ)) =
        ψ.symm.trans ψ' :=
      funext fun w => congrArg ψ' (eY.symm_apply_apply (ψ.symm w))
    have hvt : v ∈ ψ.target := hv.1.1
    have hx' : ψ.symm v ∈ ψ'.source := by
      have h : eY.symm (eY (ψ.symm v)) ∈ ψ'.source := hv.2.2
      rwa [eY.symm_apply_apply] at h
    have h := pos ψ hψ ψ' hψ' (ψ.symm v) (ψ.map_target hvt) hx'
    rw [ψ.right_inv hvt] at h
    rw [e]
    exact h
  obtain ⟨w, hw⟩ := exists_globalClass (n := n) (TopCat.of (Shrink.{0} X)) hpos
  set g := generatorSign.{u} n with hg
  have gsq : g * g = 1 := Int.isUnit_mul_self (isUnit_generatorSign.{u} n)
  set t := integralHomologyCongr (X := TopCat.of X) (Y := TopCat.of (Shrink.{0} X)) eY n with ht
  set fc : integralHomology (TopCat.of X) n := g • t.symm w with hfc
  have htfc : t fc = g • w := by rw [hfc, map_zsmul, t.apply_symm_apply]
  have value : ∀ (x : X) (χ : OpenPartialHomeomorph (Shrink.{0} X) (Fin n → ℝ))
      (hχ : eY x ∈ χ.source),
      orientedLocalClass n (M := Shrink.{0} X) (eY x) =
        chartLocalClass n (M := Shrink.{0} X) χ (eY x) hχ →
      (RealLocalHomology.Cycles.topIso n).hom ((chartIso n (M := Shrink.{0} X) χ (eY x) hχ n).hom
        ((realLocalEquiv (TopCat.of (Shrink.{0} X)) (eY x) n).symm
          (localIntegralHomologyMap (TopCat.of (Shrink.{0} X)) (eY x) n (t fc)))) = g := by
    intro x χ hχ he
    rw [htfc, map_zsmul, map_zsmul, hw, he, map_zsmul, map_zsmul]
    have h₁ : (RealLocalHomology.Cycles.topIso n).hom ((chartIso n (M := Shrink.{0} X) χ (eY x) hχ
        n).hom (chartLocalClass n (M := Shrink.{0} X) χ (eY x) hχ)) = (1 : ℤ) := by
      unfold chartLocalClass
      have a1 := ConcreteCategory.congr_hom
        (chartIso n (M := Shrink.{0} X) χ (eY x) hχ n).inv_hom_id
        ((RealLocalHomology.Cycles.topIso n).inv (1 : ℤ))
      have a2 := ConcreteCategory.congr_hom (RealLocalHomology.Cycles.topIso n).inv_hom_id (1 : ℤ)
      exact (congrArg (RealLocalHomology.Cycles.topIso n).hom a1).trans a2
    rw [h₁]
    exact mul_one g
  have orient : ∀ x : X, ∃ e : localIntegralHomology (TopCat.of X) x n ≃ₗ[ℤ] ℤ,
      e (localIntegralHomologyMap (TopCat.of X) x n fc) = 1 := by
    intro x
    set y := eY x with hy
    set χ := chartAt (Fin n → ℝ) (M := Shrink.{0} X) y with hχ
    have hχy : y ∈ χ.source := mem_chart_source _ _
    let f : localIntegralHomology (TopCat.of X) x n ≃+ ℤ :=
      (localHomologyCongr (X := TopCat.of X) (Y := TopCat.of (Shrink.{0} X)) eY x y rfl n).trans
        ((realLocalEquiv (TopCat.of (Shrink.{0} X)) y n).symm.toAddEquiv.trans
          ((chartIso n (M := Shrink.{0} X) χ y hχy n).toLinearEquiv.toAddEquiv.trans
            (RealLocalHomology.Cycles.topIso n).toLinearEquiv.toAddEquiv))
    have hf : f (localIntegralHomologyMap (TopCat.of X) x n fc) = g := by
      have h := localHomologyCongr_toLocal (X := TopCat.of X) (Y := TopCat.of (Shrink.{0} X)) eY x y
        rfl n fc
      change (RealLocalHomology.Cycles.topIso n).hom ((chartIso n χ y hχy n).hom
        ((realLocalEquiv (TopCat.of (Shrink.{0} X)) y n).symm
          (localHomologyCongr (X := TopCat.of X) (Y := TopCat.of (Shrink.{0} X)) eY x y rfl n
            (localIntegralHomologyMap (TopCat.of X) x n fc)))) = g
      rw [h]
      exact value x χ hχy rfl
    refine ⟨f.toIntLinearEquiv.trans
      (LinearEquiv.smulOfUnit (isUnit_generatorSign.{u} n).unit), ?_⟩
    change g * f (localIntegralHomologyMap (TopCat.of X) x n fc) = 1
    rw [hf, gsq]
  let M : OrientedHomotopySphere.{u} n :=
    { space := TopCat.of X
      hausdorff := G.total.hausdorff
      compact := G.total.compact
      secondCountable := G.total.secondCountable
      charts := G.total.charts
      fundamentalClass := fc
      localOrientation := orient
      smooth := G.total.smooth
      homotopyEquivSphere := ⟨htpy⟩ }
  have positive : ∀ ψ ∈ A, IsPositiveChart M ψ := by
    intro ψ hψ
    rw [isPositiveChart_iff]
    intro x hx
    set χ := chartAt (Fin n → ℝ) (M := Shrink.{0} X) (eY x) with hχ
    have hχy : eY x ∈ χ.source := mem_chart_source _ _
    have h₀ : chartSign M (c (eY.symm (eY x))) x (by rw [eY.symm_apply_apply]; exact hcx x) = g :=
      value x χ hχy rfl
    have key : ∀ x' (hx' : x' = x) (hm : x ∈ (c x').source), chartSign M (c x') x hm = g →
        chartSign M ψ x hx = g := by
      rintro x' rfl hm h
      have hp := pos (c x') (hcA x') ψ hψ x' hm hx
      rw [chartSign_eq_mul_sign M (c x') ψ x' hm hx hp.ne', sign_pos hp, h]
      exact one_mul g
    exact key _ (eY.symm_apply_apply x) _ h₀
  have preserves : ∀ (N : OrientedHomotopySphere.{u} n) (p : N.space)
      [Nonempty (puncture N p)] (old : puncture N p → M.space)
      (hs : IsSmoothOpenEmbedding (closedModel n) (closedModel n) old),
      (∀ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ N.space, IsPositiveChart N φ →
        φ.source ⊆ (oldChart N p old hs.isOpenEmbedding).source →
        IsPositiveChart M ((oldChart N p old hs.isOpenEmbedding).symm.trans φ)) →
      ∀ x, PreservesOrientationAt N M (puncture N p) old hs.isOpenEmbedding x := by
    intro N p _ old hs hA' x
    have hxO : x.1 ∈ (oldChart N p old hs.isOpenEmbedding).source := mem_oldChart_source x
    obtain ⟨φ, hφ, hxφ, hsub, hp⟩ := exists_positiveChart N x.1
      (oldChart N p old hs.isOpenEmbedding).open_source hxO
    refine preservesOrientationAt_of_isPositiveChart N M (oldChart N p old hs.isOpenEmbedding)
      (puncture N p) old (fun a => (oldChart_coe a).symm) hs.isOpenEmbedding x φ hxφ ?_ hsub hp
      (hA' φ hφ hp hsub)
    intro a ha
    have h := hsub ha
    rwa [oldChart_source] at h
  have pre₁ := preserves M₁ _ old₁ s₁ fun φ hφ hp hsub =>
    positive _ (Or.inl ⟨φ, hφ, hp, hsub, rfl⟩)
  have pre₂ := preserves M₂ _ old₂ s₂ fun φ hφ hp hsub =>
    positive _ (Or.inr ⟨φ, hφ, hp, hsub, rfl⟩)
  refine ⟨M, {
    disc₁ := d₁
    disc₂ := d₂
    disc₁_isSmoothOpenEmbedding := h₁
    disc₂_isSmoothOpenEmbedding := h₂
    old₁ := old₁
    old₂ := old₂
    old₁_isSmoothOpenEmbedding := s₁
    old₂_isSmoothOpenEmbedding := s₂
    covers := G.covers
    old_eq_old := fun a b => ?_
    old₁_preservesOrientation := pre₁
    old₂_preservesOrientation := pre₂ }, rfl, rfl⟩
  exact (G.old_eq_old a b).trans (exists_flip_iff_exists_sphere d₁ d₂ a.1 b.1)

end Novikov.HomotopySphere
