module

public import Novikov.SmoothCobordism.Slide.Presentation
public import Novikov.SmoothCobordism.Slide.LocalDegree
public import Novikov.SmoothCobordism.Slide.Sphere
public import Novikov.SmoothCobordism.Slide.Transfer
public import Novikov.TransverseFilling
public import Novikov.OrientationSign
public import Novikov.WallSurgery.Odd.LocalClass

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Module
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric
open CategoryTheory
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide.Inverse

open Whitney

universe u

section Sphere

variable (q : ℕ)

def chartEquiv : EuclideanSpace ℝ (Fin (q + 2)) ≃L[ℝ] (Fin (q + 2) → ℝ) :=
  EuclideanSpace.equiv (Fin (q + 2)) ℝ

theorem chartAt_target_sphere (y : HandleSphere (q + 3)) :
    (chartAt (EuclideanSpace ℝ (Fin (q + 2))) y).target = univ := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (q + 3))) = q + 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact stereographic'_target (n := q + 2) (-y)

theorem chartAt_self_sphere (y : HandleSphere (q + 3)) :
    chartAt (EuclideanSpace ℝ (Fin (q + 2))) y y = 0 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (q + 3))) = q + 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  change stereographic' (q + 2) (-y) y = 0
  have h := stereographic_neg_apply y
  simp only [stereographic', OpenPartialHomeomorph.trans_apply]
  rw [h]
  exact (OrthonormalBasis.fromOrthogonalSpanSingleton (q + 2)
    (ne_zero_of_mem_unit_sphere (-y))).repr.map_zero

def sphereChart (y : HandleSphere (q + 3)) : C(Fin (q + 2) → ℝ, HandleSphere (q + 3)) :=
  ⟨fun v => (chartAt (EuclideanSpace ℝ (Fin (q + 2))) y).symm ((chartEquiv q).symm v), by
    refine continuousOn_univ.mp ((chartAt (EuclideanSpace ℝ (Fin (q + 2))) y).continuousOn_symm.comp
      (chartEquiv q).symm.continuous.continuousOn fun v _ => ?_)
    rw [chartAt_target_sphere]
    exact mem_univ _⟩

theorem chartEquiv_chartAt_sphereChart (y : HandleSphere (q + 3)) (v : Fin (q + 2) → ℝ) :
    chartEquiv q (chartAt (EuclideanSpace ℝ (Fin (q + 2))) y (sphereChart q y v)) = v := by
  change chartEquiv q (chartAt (EuclideanSpace ℝ (Fin (q + 2))) y
    ((chartAt (EuclideanSpace ℝ (Fin (q + 2))) y).symm ((chartEquiv q).symm v))) = v
  rw [(chartAt (EuclideanSpace ℝ (Fin (q + 2))) y).right_inv
    (by rw [chartAt_target_sphere]; exact mem_univ _), (chartEquiv q).apply_symm_apply]

theorem sphereChart_chartEquiv {y z : HandleSphere (q + 3)}
    (h : z ∈ (chartAt (EuclideanSpace ℝ (Fin (q + 2))) y).source) :
    sphereChart q y (chartEquiv q (chartAt (EuclideanSpace ℝ (Fin (q + 2))) y z)) = z := by
  change (chartAt (EuclideanSpace ℝ (Fin (q + 2))) y).symm ((chartEquiv q).symm
    (chartEquiv q (chartAt (EuclideanSpace ℝ (Fin (q + 2))) y z))) = z
  rw [(chartEquiv q).symm_apply_apply, (chartAt (EuclideanSpace ℝ (Fin (q + 2))) y).left_inv h]

theorem sphereChart_zero (y : HandleSphere (q + 3)) : sphereChart q y 0 = y := by
  have h := sphereChart_chartEquiv q
    (mem_chart_source (EuclideanSpace ℝ (Fin (q + 2))) y)
  rwa [chartAt_self_sphere, map_zero] at h

theorem isOpenEmbedding_sphereChart (y : HandleSphere (q + 3)) :
    IsOpenEmbedding (sphereChart q y) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap (sphereChart q y).continuous
    (fun a b h => ?_) fun U hU => ?_
  · rw [← chartEquiv_chartAt_sphereChart q y a, h, chartEquiv_chartAt_sphereChart]
  · have e : sphereChart q y '' U =
        (chartAt (EuclideanSpace ℝ (Fin (q + 2))) y).symm '' ((chartEquiv q).symm '' U) := by
      rw [image_image]
      rfl
    rw [e]
    refine (chartAt (EuclideanSpace ℝ (Fin (q + 2))) y).symm.isOpen_image_of_subset_source
      ((chartEquiv q).symm.toHomeomorph.isOpenMap U hU) ?_
    rw [OpenPartialHomeomorph.symm_source, chartAt_target_sphere]
    exact subset_univ _

theorem mapsTo_sphereChart (y : HandleSphere (q + 3)) :
    MapsTo (sphereChart q y) ({0}ᶜ : Set (Fin (q + 2) → ℝ)) ({y}ᶜ : Set (HandleSphere (q + 3))) :=
  fun _ hv h => hv ((isOpenEmbedding_sphereChart q y).injective
    ((show sphereChart q y _ = y from h).trans (sphereChart_zero q y).symm))

def chartClass (y : HandleSphere (q + 3)) :
    Relative.Homology ℤ ({y}ᶜ : Set (HandleSphere (q + 3))) (q + 2) :=
  (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (q + 2) → ℝ)) ({y}ᶜ : Set (HandleSphere (q + 3)))
    (sphereChart q y) (mapsTo_sphereChart q y)).homologyMap (q + 2) (localStandardClass (q + 2))

theorem bijective_sphereChart_map (y : HandleSphere (q + 3)) :
    Bijective ((Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (q + 2) → ℝ))
      ({y}ᶜ : Set (HandleSphere (q + 3))) (sphereChart q y)
      (mapsTo_sphereChart q y)).homologyMap (q + 2)) := by
  have hcover : range (sphereChart q y) ∪ ({y}ᶜ : Set (HandleSphere (q + 3))) = univ := by
    refine eq_univ_of_forall fun z => ?_
    by_cases hz : z = y
    · exact Or.inl ⟨0, (sphereChart_zero q y).trans hz.symm⟩
    · exact Or.inr hz
  have h := Relative.excision ℤ (sphereChart q y) (isOpen_compl_singleton (x := y))
    (isOpenEmbedding_sphereChart q y) hcover
  have key : ∀ (W : Set (Fin (q + 2) → ℝ)), sphereChart q y ⁻¹' ({y}ᶜ) = W →
      ∀ hW : MapsTo (sphereChart q y) W ({y}ᶜ : Set (HandleSphere (q + 3))),
        Bijective ((Relative.inducedMap ℤ W ({y}ᶜ : Set (HandleSphere (q + 3))) (sphereChart q y)
          hW).homologyMap (q + 2)) := by
    rintro _ rfl _
    exact h (q + 2)
  refine key _ (Set.ext fun v => ?_) _
  refine not_congr ⟨fun hv => ?_, fun hv => ?_⟩
  · exact (isOpenEmbedding_sphereChart q y).injective
      ((show sphereChart q y v = y from hv).trans (sphereChart_zero q y).symm)
  · rw [show v = 0 from hv]
    exact sphereChart_zero q y

theorem contractibleSpace_compl_point (y : HandleSphere (q + 3)) :
    ContractibleSpace ({y}ᶜ : Set (HandleSphere (q + 3))) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (q + 3))) = q + 2 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hs : (stereographic' (q + 2) y).source = ({y}ᶜ : Set (HandleSphere (q + 3))) :=
    stereographic'_source (n := q + 2) y
  have ht : (stereographic' (q + 2) y).target = univ := stereographic'_target (n := q + 2) y
  have h : ({y}ᶜ : Set (HandleSphere (q + 3))) ≃ₜ EuclideanSpace ℝ (Fin (q + 2)) :=
    (Homeomorph.setCongr hs.symm).trans ((stereographic' (q + 2) y).toHomeomorphSourceTarget.trans
      ((Homeomorph.setCongr ht).trans (Homeomorph.Set.univ _)))
  exact h.contractibleSpace

theorem bijective_projection_sphere (U : Set (HandleSphere (q + 3)))
    (h₁ : Subsingleton (Homology ℤ U (q + 2))) (h₂ : Subsingleton (Homology ℤ U (q + 1))) :
    Bijective ((supportedComplex ℤ U).projection.homologyMap (q + 2)) := by
  have S := (supportedComplex ℤ U).shortExact
  have s₁ : Subsingleton ((supportedComplex ℤ U).complex.Homology (q + 2)) :=
    (Relative.subspaceEquiv ℤ U (q + 2)).symm.injective.subsingleton
  have s₂ : Subsingleton ((supportedComplex ℤ U).complex.Homology (q + 1)) :=
    (Relative.subspaceEquiv ℤ U (q + 1)).symm.injective.subsingleton
  refine ⟨(injective_iff_map_eq_zero _).mpr fun z hz => ?_, fun z => ?_⟩
  · obtain ⟨a, rfl⟩ := (S.exact_middle (q + 2) z).mp hz
    rw [Subsingleton.elim a 0, map_zero]
  · exact (S.exact_right (q + 1) z).mp (Subsingleton.elim _ _)

theorem mapsTo_id_empty (y : HandleSphere (q + 3)) :
    MapsTo (ContinuousMap.id (HandleSphere (q + 3))) (∅ : Set (HandleSphere (q + 3)))
      ({y}ᶜ : Set (HandleSphere (q + 3))) :=
  mapsTo_empty _ _

def pointRestriction (y : HandleSphere (q + 3)) :
    Relative.Homology ℤ (∅ : Set (HandleSphere (q + 3))) (q + 2) →ₗ[ℤ]
      Relative.Homology ℤ ({y}ᶜ : Set (HandleSphere (q + 3))) (q + 2) :=
  (Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3))) ({y}ᶜ : Set (HandleSphere (q + 3)))
    (ContinuousMap.id _) (mapsTo_id_empty q y)).homologyMap (q + 2)

theorem bijective_pointRestriction (y : HandleSphere (q + 3)) :
    Bijective (pointRestriction q y) := by
  have := contractibleSpace_compl_point q y
  have h₀ : ∀ m, Subsingleton (Homology ℤ (∅ : Set (HandleSphere (q + 3))) m) := by
    intro m
    have : Subsingleton (Chains ℤ (∅ : Set (HandleSphere (q + 3))) m) := by
      have : IsEmpty (SingularSimplex (∅ : Set (HandleSphere (q + 3))) m) :=
        ⟨fun σ => (σ (Classical.arbitrary _)).2⟩
      exact Finsupp.uniqueOfLeft.instSubsingleton
    refine subsingleton_of_forall_eq 0 fun z => ?_
    obtain ⟨c, hc, rfl⟩ := (singularComplex ℤ (∅ : Set (HandleSphere (q + 3)))).exists_representative
      m z
    have e : c = 0 := this.elim c 0
    subst e
    exact Complex.cycleClass_zero _ m hc
  have P₀ := bijective_projection_sphere q (∅ : Set (HandleSphere (q + 3))) (h₀ _) (h₀ _)
  have P₁ := bijective_projection_sphere q ({y}ᶜ : Set (HandleSphere (q + 3)))
    (subsingleton_of_contractible ℤ (q + 1)) (subsingleton_of_contractible ℤ q)
  have hmap : (Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3)))
        ({y}ᶜ : Set (HandleSphere (q + 3))) (ContinuousMap.id _) (mapsTo_id_empty q y)).comp
      (supportedComplex ℤ (∅ : Set (HandleSphere (q + 3)))).projection =
      (supportedComplex ℤ ({y}ᶜ : Set (HandleSphere (q + 3)))).projection := by
    refine ChainMap.ext (funext fun n => LinearMap.ext fun c => ?_)
    exact congrArg ((supportedComplex ℤ ({y}ᶜ : Set (HandleSphere (q + 3)))).projection.f n)
      (push_id ℤ n c)
  have e : ∀ z, pointRestriction q y
      ((supportedComplex ℤ (∅ : Set (HandleSphere (q + 3)))).projection.homologyMap (q + 2) z) =
      (supportedComplex ℤ ({y}ᶜ : Set (HandleSphere (q + 3)))).projection.homologyMap (q + 2) z := by
    intro z
    have h := LinearMap.congr_fun (ChainMap.homologyMap_comp
      (Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3)))
        ({y}ᶜ : Set (HandleSphere (q + 3))) (ContinuousMap.id _) (mapsTo_id_empty q y))
      (supportedComplex ℤ (∅ : Set (HandleSphere (q + 3)))).projection (q + 2)) z
    rw [hmap] at h
    exact h.symm
  refine ⟨fun a b h => ?_, fun z => ?_⟩
  · obtain ⟨a, rfl⟩ := P₀.2 a
    obtain ⟨b, rfl⟩ := P₀.2 b
    rw [e, e] at h
    rw [P₁.1 h]
  · obtain ⟨a, rfl⟩ := P₁.2 z
    exact ⟨_, e a⟩

def chartCoordinates (y : HandleSphere (q + 3)) :
    Relative.Homology ℤ (∅ : Set (HandleSphere (q + 3))) (q + 2) ≃ₗ[ℤ] ℤ :=
  (LinearEquiv.ofBijective _ (bijective_pointRestriction q y)).trans
    ((LinearEquiv.ofBijective _ (bijective_sphereChart_map q y)).symm.trans
      (RealLocalHomology.Cycles.topEquiv (q + 2)))

theorem pointRestriction_eq_smul (y : HandleSphere (q + 3))
    (z : Relative.Homology ℤ (∅ : Set (HandleSphere (q + 3))) (q + 2)) :
    pointRestriction q y z = chartCoordinates q y z • chartClass q y := by
  set E := LinearEquiv.ofBijective _ (bijective_sphereChart_map q y) with hE
  have h₁ : chartCoordinates q y z =
      RealLocalHomology.Cycles.topEquiv (q + 2) (E.symm (pointRestriction q y z)) := rfl
  have h₂ := eq_smul_localStandardClass (E.symm (pointRestriction q y z))
  rw [← h₁] at h₂
  have h₃ := congrArg E h₂
  rw [E.apply_symm_apply, map_zsmul] at h₃
  exact h₃

theorem pointRestriction_eventually (z : Relative.Homology ℤ (∅ : Set (HandleSphere (q + 3))) (q + 2))
    (x : HandleSphere (q + 3)) (m : ℤ) (hm : pointRestriction q x z = m • chartClass q x) :
    ∀ᶠ y in 𝓝 x, pointRestriction q y z =
      (m * (SignType.sign (show EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2))
        from mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2)))
          (chartAt (EuclideanSpace ℝ (Fin (q + 2))) x) y).det : ℤ)) • chartClass q y := by
  classical
  let e : (y : HandleSphere (q + 3)) → OpenPartialHomeomorph (HandleSphere (q + 3))
      (Fin (q + 2) → ℝ) := fun y =>
    ((isOpenEmbedding_sphereChart q y).toOpenPartialHomeomorph (sphereChart q y)).symm
  have hsrc : ∀ y w, sphereChart q y w ∈ (e y).source := by
    intro y w
    change sphereChart q y w ∈ ((isOpenEmbedding_sphereChart q y).toOpenPartialHomeomorph
      (sphereChart q y)).target
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact mem_range_self w
  have hinv : ∀ y w, e y (sphereChart q y w) = w := fun y w =>
    (isOpenEmbedding_sphereChart q y).toOpenPartialHomeomorph_left_inv (sphereChart q y)
  have hself : ∀ y, y ∈ (e y).source := fun y => by
    simpa only [sphereChart_zero] using hsrc y 0
  have hcls : ∀ y, relativeEquivChains (TopCat.of (HandleSphere (q + 3))) ({y}ᶜ : Set _) (q + 2)
      (chartLocalClass (q + 2) (e y) y (hself y)) = chartClass q y := by
    intro y
    have key : ∀ (w : HandleSphere (q + 3)) (_ : sphereChart q y 0 = w)
        (hw : MapsTo (sphereChart q y) ({0}ᶜ : Set (Fin (q + 2) → ℝ)) ({w}ᶜ : Set _))
        (hs : w ∈ (e y).source),
        relativeEquivChains (TopCat.of (HandleSphere (q + 3))) ({w}ᶜ : Set _) (q + 2)
          (chartLocalClass (q + 2) (e y) w hs) =
        (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (q + 2) → ℝ)) ({w}ᶜ : Set _) (sphereChart q y)
          hw).homologyMap (q + 2) (localStandardClass (q + 2)) := by
      intro w hw
      subst hw
      intro h₁ h₂
      exact relativeEquivChains_chartLocalClass (q + 2) (sphereChart q y)
        (isOpenEmbedding_sphereChart q y) h₁ h₂
    exact key y (sphereChart_zero q y) _ _
  have hcompl : MapsTo (ContinuousMap.id (HandleSphere (q + 3))) (∅ : Set (HandleSphere (q + 3)))
      (univ : Set (HandleSphere (q + 3)))ᶜ := mapsTo_empty _ _
  set a := (relativeEquivChains (TopCat.of (HandleSphere (q + 3)))
      (univ : Set (HandleSphere (q + 3)))ᶜ (q + 2)).symm
    ((Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3))) (univ : Set (HandleSphere (q + 3)))ᶜ
      (ContinuousMap.id _) hcompl).homologyMap (q + 2) z) with ha
  have hpt : ∀ y, relativeEquivChains (TopCat.of (HandleSphere (q + 3))) ({y}ᶜ : Set _) (q + 2)
      (LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of (HandleSphere (q + 3))) univ y
        (mem_univ y) (q + 2) a) = pointRestriction q y z := by
    intro y
    have hy : MapsTo (𝟙 (TopCat.of (HandleSphere (q + 3))))
        (univ : Set (HandleSphere (q + 3)))ᶜ ({y}ᶜ : Set (HandleSphere (q + 3))) :=
      fun w hw => (hw (mem_univ w)).elim
    have h := relativeEquivChains_natural (𝟙 (TopCat.of (HandleSphere (q + 3)))) hy (q + 2) a
    refine h.trans ?_
    rw [ha, LinearEquiv.apply_symm_apply]
    exact WallSurgery.Odd.relativeMap_comp (∅ : Set (HandleSphere (q + 3))) _ _
      (ContinuousMap.id _) (ContinuousMap.id _) hcompl hy (q + 2) z
  have hx : LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of (HandleSphere (q + 3))) univ
      x (mem_univ x) (q + 2) a = m • chartLocalClass (q + 2) (e x) x (hself x) := by
    apply (relativeEquivChains (TopCat.of (HandleSphere (q + 3))) ({x}ᶜ : Set _) (q + 2)).injective
    rw [hpt, map_zsmul, hcls, hm]
  have h := Novikov.chartLocalClass_locallyConstant_multiple (q + 2) (e x) a x (hself x) m hx
  have hsource : (chartAt (EuclideanSpace ℝ (Fin (q + 2))) x).source ∈ 𝓝 x :=
    (chartAt (EuclideanSpace ℝ (Fin (q + 2))) x).open_source.mem_nhds (mem_chart_source _ x)
  filter_upwards [h, hsource] with y hy hys
  have hrange : ∀ w ∈ (chartAt (EuclideanSpace ℝ (Fin (q + 2))) x).source,
      w ∈ (e x).source ∧
        e x w = chartEquiv q (chartAt (EuclideanSpace ℝ (Fin (q + 2))) x w) := by
    intro w hw
    have h₁ := sphereChart_chartEquiv q hw
    refine ⟨h₁ ▸ hsrc x _, ?_⟩
    have h₂ := hinv x (chartEquiv q (chartAt (EuclideanSpace ℝ (Fin (q + 2))) x w))
    rwa [h₁] at h₂
  have hye := (hrange y hys).1
  have h₀ : e y y = 0 := by
    have h₁ := hinv y 0
    rwa [sphereChart_zero] at h₁
  set D : EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2)) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2)))
      (chartAt (EuclideanSpace ℝ (Fin (q + 2))) x) y with hD
  have hmd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2)))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) (chartAt (EuclideanSpace ℝ (Fin (q + 2))) x) y :=
    mdifferentiableAt_atlas (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))))
      (chart_mem_atlas _ x) hys
  have hF : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin (q + 2)) =>
      chartAt (EuclideanSpace ℝ (Fin (q + 2))) x
        ((chartAt (EuclideanSpace ℝ (Fin (q + 2))) y).symm v)) D 0 := by
    have h₁ := hmd.hasMFDerivAt.2
    have h₂ : extChartAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) y y = 0 := by
      simp [chartAt_self_sphere]
    rw [h₂, ModelWithCorners.range_eq_univ] at h₁
    exact h₁.hasFDerivAt Filter.univ_mem
  have hdet : (fderiv ℝ ((e y).symm.trans (e x)) (e y y)).det = D.det ∧ D.det ≠ 0 := by
    have hF' : HasFDerivAt (fun v : Fin (q + 2) → ℝ => chartEquiv q
        (chartAt (EuclideanSpace ℝ (Fin (q + 2))) x
          ((chartAt (EuclideanSpace ℝ (Fin (q + 2))) y).symm ((chartEquiv q).symm v))))
        ((chartEquiv q : EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ] (Fin (q + 2) → ℝ)).comp
          (D.comp ((chartEquiv q).symm : (Fin (q + 2) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2)))))
        0 := by
      have h₁ : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin (q + 2)) =>
          chartAt (EuclideanSpace ℝ (Fin (q + 2))) x
            ((chartAt (EuclideanSpace ℝ (Fin (q + 2))) y).symm v)) D ((chartEquiv q).symm 0) := by
        rwa [map_zero]
      exact (chartEquiv q).hasFDerivAt.comp 0 (h₁.comp 0 (chartEquiv q).symm.hasFDerivAt)
    have hev : ((e y).symm.trans (e x)) =ᶠ[𝓝 0] fun v : Fin (q + 2) → ℝ => chartEquiv q
        (chartAt (EuclideanSpace ℝ (Fin (q + 2))) x
          ((chartAt (EuclideanSpace ℝ (Fin (q + 2))) y).symm ((chartEquiv q).symm v))) := by
      have h₁ : ∀ᶠ v in 𝓝 (0 : Fin (q + 2) → ℝ),
          sphereChart q y v ∈ (chartAt (EuclideanSpace ℝ (Fin (q + 2))) x).source :=
        (sphereChart q y).continuous.continuousAt.preimage_mem_nhds
          (by rw [sphereChart_zero]; exact (chartAt _ x).open_source.mem_nhds hys)
      filter_upwards [h₁] with v hv
      exact (hrange _ hv).2
    have h₂ : fderiv ℝ ((e y).symm.trans (e x)) (e y y) =
        (chartEquiv q : EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ] (Fin (q + 2) → ℝ)).comp
          (D.comp ((chartEquiv q).symm : (Fin (q + 2) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2)))) := by
      rw [h₀, hev.fderiv_eq]
      exact hF'.fderiv
    refine ⟨?_, ?_⟩
    · rw [h₂]
      exact LinearMap.det_conj (D : EuclideanSpace ℝ (Fin (q + 2)) →ₗ[ℝ] _)
        (chartEquiv q).toLinearEquiv
    · have hD0 : Function.Injective D := by
        have h₃ := (mdifferentiable_of_mem_atlas (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))))
          (chart_mem_atlas (EuclideanSpace ℝ (Fin (q + 2))) x)).mfderiv_injective hys
        exact h₃
      intro h0
      have h₄ := LinearMap.bot_lt_ker_of_det_eq_zero h0
      exact h₄.ne' (LinearMap.ker_eq_bot.mpr hD0)
  have htr := chartLocalClass_of_transition (p := q + 2) (e y) (e x) y (hself y) hye
    (hdet.1.symm ▸ hdet.2)
  rw [← hpt, hy hye, map_zsmul, htr, hdet.1, hcls, smul_smul]

theorem exists_sphere_class (o : ManifoldOrientation (EuclideanSpace ℝ (Fin (q + 2)))
    (HandleSphere (q + 3))) :
    ∃ (z₀ : Relative.Homology ℤ (∅ : Set (HandleSphere (q + 3))) (q + 2))
      (σ : HandleSphere (q + 3) → ℤ) (w : ℤˣ), (∀ z, ∃ m : ℤ, z = m • z₀) ∧
      (∀ y, pointRestriction q y z₀ = σ y • chartClass q y) ∧
      ∀ y, σ y * (o.sign y : ℤ) = w := by
  obtain ⟨y₀⟩ : Nonempty (HandleSphere (q + 3)) := inferInstance
  set z₀ := (chartCoordinates q y₀).symm 1 with hz₀
  set σ : HandleSphere (q + 3) → ℤ := fun y => chartCoordinates q y z₀ with hσ
  have hres : ∀ y, pointRestriction q y z₀ = σ y • chartClass q y := fun y =>
    pointRestriction_eq_smul q y z₀
  have hcoord : ∀ y m, pointRestriction q y z₀ = m • chartClass q y → σ y = m := by
    intro y m h
    have h' := (hres y).symm.trans h
    set E := LinearEquiv.ofBijective _ (bijective_sphereChart_map q y) with hE
    have h₁ : E (σ y • localStandardClass (q + 2)) = E (m • localStandardClass (q + 2)) := by
      rw [map_zsmul, map_zsmul]
      exact h'
    have h₂ := congrArg (RealLocalHomology.Cycles.topEquiv (q + 2)) (E.injective h₁)
    rwa [map_zsmul, map_zsmul, localStandardClass, LinearEquiv.apply_symm_apply, smul_eq_mul,
      smul_eq_mul, mul_one, mul_one] at h₂
  have hunit : ∀ y, IsUnit (σ y) := by
    intro y
    have h : σ y = ((chartCoordinates q y₀).symm.trans (chartCoordinates q y)) 1 := rfl
    rw [h]
    refine IsUnit.of_mul_eq_one (((chartCoordinates q y₀).symm.trans (chartCoordinates q y)).symm 1)
      ?_
    set A := (chartCoordinates q y₀).symm.trans (chartCoordinates q y) with hA
    have h₁ : A (A.symm 1 • (1 : ℤ)) = A.symm 1 • A 1 := map_zsmul A _ _
    rw [zsmul_eq_mul, mul_one, Int.cast_id, A.apply_symm_apply, zsmul_eq_mul, Int.cast_id] at h₁
    rw [mul_comm]
    exact h₁.symm
  have hconst : IsLocallyConstant fun y => σ y * (o.sign y : ℤ) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    filter_upwards [pointRestriction_eventually q z₀ x (σ x) (hres x), o.compatible x] with y h₁ h₂
    have h₃ := hcoord y _ h₁
    rw [h₃, h₂]
    set d := (SignType.sign (show EuclideanSpace ℝ (Fin (q + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2))
      from mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2)))
        (chartAt (EuclideanSpace ℝ (Fin (q + 2))) x) y).det : ℤ) with hd
    have hd2 : d * d = 1 := by
      have hy : IsUnit (o.sign y : ℤ) := (o.sign y).isUnit
      rw [h₂] at hy
      exact Int.isUnit_mul_self (isUnit_of_mul_isUnit_right hy)
    linear_combination (σ x * (o.sign x : ℤ)) * hd2
  have : PreconnectedSpace (HandleSphere (q + 3)) := inferInstance
  have hw : IsUnit (σ y₀ * (o.sign y₀ : ℤ)) := (hunit y₀).mul (o.sign y₀).isUnit
  refine ⟨z₀, σ, hw.unit, fun z => ⟨chartCoordinates q y₀ z, ?_⟩, hres, fun y => ?_⟩
  · apply (chartCoordinates q y₀).injective
    rw [map_zsmul, hz₀, LinearEquiv.apply_symm_apply, zsmul_eq_mul, mul_one, Int.cast_id]
  · exact hconst.apply_eq_of_preconnectedSpace y y₀

end Sphere

section Normal

variable {a b n : ℕ} (m : (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) ≃L[ℝ] (Fin n → ℝ))

def sumMap (S : EuclideanSpace ℝ (Fin a) →L[ℝ] (Fin n → ℝ))
    (T : EuclideanSpace ℝ (Fin b) →L[ℝ] (Fin n → ℝ)) :
    (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) →ₗ[ℝ] (Fin n → ℝ) :=
  (S : EuclideanSpace ℝ (Fin a) →ₗ[ℝ] (Fin n → ℝ)).coprod
    (T : EuclideanSpace ℝ (Fin b) →ₗ[ℝ] (Fin n → ℝ))

def frameDet (A : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin a))
    (P : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin b)) : ℝ :=
  LinearMap.det ((((A.prod P : (Fin n → ℝ) →L[ℝ] _) : (Fin n → ℝ) →ₗ[ℝ] _)) ∘ₗ
    (m : (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) →ₗ[ℝ] (Fin n → ℝ)))

theorem frameDet_eq_det_mul (A : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin a))
    (P : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin b))
    (S : EuclideanSpace ℝ (Fin a) →L[ℝ] (Fin n → ℝ))
    (T : EuclideanSpace ℝ (Fin b) →L[ℝ] (Fin n → ℝ)) (hAT : ∀ v, A (T v) = 0)
    (hPT : ∀ v, P (T v) = v) :
    frameDet m A P * LinearMap.det (sumMap S T ∘ₗ
        (m.symm : (Fin n → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)))) =
      LinearMap.det ((A : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin a)) ∘ₗ (S : EuclideanSpace ℝ (Fin a) →ₗ[ℝ] (Fin n → ℝ))) := by
  have hconj : LinearMap.det (sumMap S T ∘ₗ
        (m.symm : (Fin n → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)))) =
      LinearMap.det ((m.symm : (Fin n → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))) ∘ₗ sumMap S T) := by
    have h := LinearMap.det_conj ((m.symm : (Fin n → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))) ∘ₗ
      sumMap S T) m.toLinearEquiv
    rw [← h]
    congr 1
    refine LinearMap.ext fun v => ?_
    change (S.coprod T) (m.symm v) = m (m.symm ((S.coprod T) (m.symm v)))
    rw [m.apply_symm_apply]
  rw [frameDet, hconj, ← LinearMap.det_comp]
  have e : (((A.prod P : (Fin n → ℝ) →L[ℝ] _) : (Fin n → ℝ) →ₗ[ℝ] _) ∘ₗ
        (m : (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) →ₗ[ℝ] (Fin n → ℝ))) ∘ₗ ((m.symm : (Fin n → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))) ∘ₗ
          sumMap S T) =
      (((A : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin a)) ∘ₗ (S : EuclideanSpace ℝ (Fin a) →ₗ[ℝ] (Fin n → ℝ))).prodMap LinearMap.id) +
        (LinearMap.inr ℝ _ _) ∘ₗ ((P : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin b)) ∘ₗ (S : EuclideanSpace ℝ (Fin a) →ₗ[ℝ] (Fin n → ℝ))) ∘ₗ
          LinearMap.fst ℝ _ _ := by
    refine LinearMap.ext fun v => ?_
    change (A.prod P) (m (m.symm (S v.1 + T v.2))) = (A (S v.1), v.2) + (0, P (S v.1))
    rw [m.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · change A (S v.1 + T v.2) = A (S v.1) + 0
      rw [map_add, hAT, add_zero]
    · change P (S v.1 + T v.2) = v.2 + P (S v.1)
      rw [map_add, hPT, add_comm]
  rw [e]
  set X := (A : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin a)) ∘ₗ (S : EuclideanSpace ℝ (Fin a) →ₗ[ℝ] (Fin n → ℝ)) with hX
  set Y := (P : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin b)) ∘ₗ (S : EuclideanSpace ℝ (Fin a) →ₗ[ℝ] (Fin n → ℝ)) with hY
  set bA := finBasis ℝ (EuclideanSpace ℝ (Fin a))
  set bB := finBasis ℝ (EuclideanSpace ℝ (Fin b))
  rw [← LinearMap.det_toMatrix (bA.prod bB), ← LinearMap.det_toMatrix bA]
  have hmat : LinearMap.toMatrix (bA.prod bB) (bA.prod bB)
      (X.prodMap LinearMap.id + LinearMap.inr ℝ _ _ ∘ₗ Y ∘ₗ LinearMap.fst ℝ _ _) =
      Matrix.fromBlocks (LinearMap.toMatrix bA bA X) 0 (LinearMap.toMatrix bA bB Y) 1 := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]
  rw [hmat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one]

theorem frameDet_eq_of_leftInverse (A : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin a))
    (P P' : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin b))
    (T : EuclideanSpace ℝ (Fin b) →L[ℝ] (Fin n → ℝ)) (hA : Surjective A) (hAT : ∀ v, A (T v) = 0)
    (hPT : ∀ v, P (T v) = v) (hPT' : ∀ v, P' (T v) = v) : frameDet m A P = frameDet m A P' := by
  obtain ⟨S, hS⟩ := (A : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin a)).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr hA)
  have hAS : ∀ v, A (S v) = v := fun v => LinearMap.congr_fun hS v
  set S' : EuclideanSpace ℝ (Fin a) →L[ℝ] (Fin n → ℝ) := LinearMap.toContinuousLinearMap S with hS'
  have h₁ := frameDet_eq_det_mul m A P S' T hAT hPT
  have h₂ := frameDet_eq_det_mul m A P' S' T hAT hPT'
  have h₃ : (A : (Fin n → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin a)) ∘ₗ (S' : EuclideanSpace ℝ (Fin a) →ₗ[ℝ] (Fin n → ℝ)) = LinearMap.id := hS
  rw [h₃, LinearMap.det_id] at h₁ h₂
  have h₄ : LinearMap.det (sumMap S' T ∘ₗ
      (m.symm : (Fin n → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)))) ≠ 0 :=
    right_ne_zero_of_mul_eq_one h₁
  exact mul_right_cancel₀ h₄ (h₁.trans h₂.symm)

end Normal

end Novikov.SmoothCobordism.Slide.Inverse
