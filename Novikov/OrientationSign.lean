module

public import Novikov.ClosedFundamentalClass
public import Novikov.LocalReflection
public import Novikov.IntegralLocalPairMap

@[expose] public section

namespace Novikov

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.Topology
open scoped ContDiff
open OAI.AlgebraicGeometry.CycleClass.Geometric

lemma localChainsIso_natural {X Y : TopCat.{0}} (f : X ⟶ Y) {x : X} {y : Y}
    (h : Set.MapsTo f ({x}ᶜ : Set X) ({y}ᶜ : Set Y)) :
    LocalHomology.Cycles.relativeSingularChainsMap f h ≫
        (RealLocalHomology.Cycles.localChainsIso Y y).hom =
      (RealLocalHomology.Cycles.localChainsIso X x).hom ≫ localIntegralPairChainMap f h := by
  have hX (Z : TopCat.{0}) (z : Z) :
      LocalHomology.Cycles.relativeChainProjection Z ({z}ᶜ : Set Z) ≫
          (RealLocalHomology.Cycles.localChainsIso Z z).hom =
        RealLocalHomology.Cycles.coefficientIso.hom.app Z ≫
          cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion Z z)) :=
    cokernel.π_desc _ _ _
  apply (cancel_epi (LocalHomology.Cycles.relativeChainProjection X ({x}ᶜ : Set X))).mp
  rw [← Category.assoc, LocalHomology.Cycles.relativeChainProjection_naturality, Category.assoc,
    hX Y y, ← Category.assoc (LocalHomology.Cycles.relativeChainProjection X _), hX X x]
  exact ((reassoc_of% (RealLocalHomology.Cycles.coefficientIso.hom.naturality f)) _).trans
    ((congrArg (fun g => RealLocalHomology.Cycles.coefficientIso.hom.app X ≫ g)
      (localIntegralPairChainMap_projection f h).symm).trans (Category.assoc _ _ _).symm)

lemma localEquivRelative_natural {X Y : TopCat.{0}} (f : X ⟶ Y) {x : X} {y : Y}
    (h : Set.MapsTo f ({x}ᶜ : Set X) ({y}ᶜ : Set Y)) (n : ℕ)
    (a : LocalHomology.Cycles.localSingularHomology X x n) :
    RealLocalHomology.Cycles.localEquivRelative Y y n
        (LocalHomology.Cycles.relativeSingularHomologyMap f h n a) =
      (OAI.Topology.SingularHomology.Relative.inducedMap ℤ _ _ f.hom h).homologyMap n
        (RealLocalHomology.Cycles.localEquivRelative X x n a) := by
  have e := congrArg (fun g => HomologicalComplex.homologyMap g n) (localChainsIso_natural f h)
  simp only [HomologicalComplex.homologyMap_comp] at e
  have e' := ConcreteCategory.congr_hom e a
  refine (congrArg (integralLocalHomologyEquiv Y y n) e').trans ?_
  exact localIntegralPairHomology_natural f h n _

def reflectionMorphism (d : ℕ) :
    TopCat.of (Fin (d+1) → ℝ) ⟶ TopCat.of (Fin (d+1) → ℝ) :=
  TopCat.ofHom (reflectionEquiv d : C((Fin (d+1) → ℝ), (Fin (d+1) → ℝ)))

lemma local_reflection (d : ℕ) (a : LocalHomology.Cycles.localSingularHomology
    (TopCat.of (Fin (d+1) → ℝ)) 0 (d+1)) :
    LocalHomology.Cycles.relativeSingularHomologyMap (reflectionMorphism d)
      (A := {0}ᶜ) (B := {0}ᶜ) (mapsTo_punctured (reflectionEquiv d)) (d+1) a = -a := by
  apply (RealLocalHomology.Cycles.localEquivRelative
    (TopCat.of (Fin (d+1) → ℝ)) 0 (d+1)).injective
  refine (localEquivRelative_natural (reflectionMorphism d)
    (mapsTo_punctured (reflectionEquiv d)) (d+1) a).trans ?_
  rw [map_neg]
  exact relative_reflection d _

theorem localIso_hom_eq_neg_of_det_neg (d : ℕ)
    (f : OpenPartialHomeomorph (Fin (d+1) → ℝ) (Fin (d+1) → ℝ))
    (hsource : (0 : Fin (d+1) → ℝ) ∈ f.source) (hzero : f 0 = 0)
    (L : (Fin (d+1) → ℝ) →L[ℝ] (Fin (d+1) → ℝ)) (hf : HasFDerivAt f L 0) (hL : L.det < 0)
    (a : LocalHomology.Cycles.localSingularHomology (TopCat.of (Fin (d+1) → ℝ)) 0 (d+1)) :
    (LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo
      (X := TopCat.of (Fin (d+1) → ℝ)) (Y := TopCat.of (Fin (d+1) → ℝ))
      f 0 0 hsource hzero (d+1)).hom a = -a := by
  let S : OpenPartialHomeomorph (Fin (d+1) → ℝ) (Fin (d+1) → ℝ) :=
    (reflectionEquiv d).toHomeomorph.toOpenPartialHomeomorph
  have hS0 : (0 : Fin (d+1) → ℝ) ∈ S.source := Set.mem_univ _
  have hSz : S 0 = 0 := map_zero (reflectionEquiv d)
  have hg0 : (0 : Fin (d+1) → ℝ) ∈ (f.trans S).source := ⟨hsource, Set.mem_univ _⟩
  have hgz : (f.trans S) 0 = 0 := by
    change S (f 0) = 0
    rw [hzero]
    exact hSz
  have hg : HasFDerivAt (f.trans S)
      ((reflectionEquiv d : (Fin (d+1) → ℝ) →L[ℝ] (Fin (d+1) → ℝ)).comp L) 0 :=
    (reflectionEquiv d : (Fin (d+1) → ℝ) →L[ℝ] (Fin (d+1) → ℝ)).hasFDerivAt.comp 0 hf
  have hdet : 0 < ((reflectionEquiv d : (Fin (d+1) → ℝ) →L[ℝ] (Fin (d+1) → ℝ)).comp L).det := by
    change 0 < LinearMap.det ((reflectionEquiv d).toLinearEquiv.toLinearMap ∘ₗ L.toLinearMap)
    rw [LinearMap.det_comp, det_reflectionEquiv, neg_one_mul]
    exact neg_pos.mpr hL
  have hcomp := LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo_comp
    (X := TopCat.of (Fin (d+1) → ℝ)) (Y := TopCat.of (Fin (d+1) → ℝ))
    (Z := TopCat.of (Fin (d+1) → ℝ)) f S 0 0 0 hsource hS0 hzero hSz (d+1)
  rw [localIso_eq_id_of_det_pos (d+1) (f.trans S) hg0 hgz _ hg hdet (d+1)] at hcomp
  have hSmap := LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo_eq_map
    (X := TopCat.of (Fin (d+1) → ℝ)) (Y := TopCat.of (Fin (d+1) → ℝ))
    S (reflectionMorphism d) (reflectionEquiv d).injective 0 0 hS0 hSz hSz (fun _ _ => rfl) (d+1)
  have h := ConcreteCategory.congr_hom hcomp a
  rw [hSmap] at h
  have h' := (local_reflection d _).symm.trans h
  exact neg_eq_iff_eq_neg.mp h'

variable (d : ℕ) {M : Type} [TopologicalSpace M] [T1Space M]
variable (e e' : OpenPartialHomeomorph M (Fin d → ℝ))

theorem chartIso_hom_comp_change (x : M) (hx : x ∈ e.source) (hx' : x ∈ e'.source) (n : ℕ)
    (h0 : (0 : Fin d → ℝ) ∈ (centeredChange d e e' (e x)).source)
    (h00 : centeredChange d e e' (e x) 0 = 0) :
    (chartIso d e x hx n).hom ≫
        (LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo
          (X := TopCat.of (Fin d → ℝ)) (Y := TopCat.of (Fin d → ℝ))
          (centeredChange d e e' (e x)) 0 0 h0 h00 n).hom =
      (chartIso d e' x hx' n).hom := by
  apply (cancel_epi (chartIso d e x hx n).inv).mp
  rw [Iso.inv_hom_id_assoc]
  symm
  unfold chartIso
  have hinv := LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo_symm_hom
    (X := TopCat.of M) (Y := TopCat.of (Fin d → ℝ)) (centeredChart d e x) x 0 hx
    (centeredChart_at_point d e x) n
  refine (congrArg (fun f => f ≫ (LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo
    (X := TopCat.of M) (Y := TopCat.of (Fin d → ℝ)) (centeredChart d e' x) x 0 hx'
    (centeredChart_at_point d e' x) n).hom) hinv.symm).trans ?_
  refine (LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo_comp _ _ _ _ _ _ _ _ _ n).trans ?_
  exact congrArg Iso.hom (LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo_congr
    (X := TopCat.of (Fin d → ℝ)) (Y := TopCat.of (Fin d → ℝ))
    (centeredChart_transition d e e' x hx) 0 0 _ _ _ _ n)

theorem chartIso_transition (x : M) (hx : x ∈ e.source) (hx' : x ∈ e'.source)
    (hdet : (fderiv ℝ (e.symm.trans e') (e x)).det ≠ 0)
    (a : LocalHomology.Cycles.localSingularHomology (TopCat.of M) x d) :
    (chartIso d e' x hx' d).hom a =
      (SignType.sign (fderiv ℝ (e.symm.trans e') (e x)).det : ℤ) • (chartIso d e x hx d).hom a := by
  have hz : e x ∈ (e.symm.trans e').source := by
    change e x ∈ e.target ∧ e.symm (e x) ∈ e'.source
    exact ⟨e.map_source hx, by simpa only [e.left_inv hx] using hx'⟩
  have h0 : (0 : Fin d → ℝ) ∈ (centeredChange d e e' (e x)).source := by
    change (0 : Fin d → ℝ) + e x ∈ (e.symm.trans e').source
    rwa [zero_add]
  have h00 : centeredChange d e e' (e x) 0 = 0 := by
    rw [centeredChange_apply, zero_add, sub_self]
  have hder := centeredChange_hasFDerivAt d e e' (e x)
    (differentiableAt_of_det_fderiv_ne_zero d _ _ hdet)
  have hc := ConcreteCategory.congr_hom
    (chartIso_hom_comp_change d e e' x hx hx' d h0 h00) a
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  · rw [sign_neg hneg, SignType.coe_neg_one]
    refine Eq.trans ?_ (neg_one_zsmul _).symm
    rw [← hc]
    cases d with
    | zero =>
      have h1 : (fderiv ℝ (e.symm.trans e') (e x)).det = 1 := by
        change LinearMap.det _ = 1
        exact LinearMap.det_eq_one_of_finrank_eq_zero (Module.finrank_fin_fun ℝ) _
      rw [h1] at hneg
      exact absurd hneg (not_lt.mpr zero_le_one)
    | succ d =>
      exact localIso_hom_eq_neg_of_det_neg d _ h0 h00 _ hder hneg _
  · rw [sign_pos hpos, SignType.coe_one]
    refine Eq.trans ?_ (one_zsmul _).symm
    rw [← hc]
    change (LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo
      (X := TopCat.of (Fin d → ℝ)) (Y := TopCat.of (Fin d → ℝ))
      (centeredChange d e e' (e x)) 0 0 h0 h00 d).hom ((chartIso d e x hx d).hom a) = _
    rw [localIso_eq_id_of_det_pos d _ h0 h00 _ hder hpos d]
    rfl

omit [T1Space M] in
theorem centeredChart_centeredChart (x y : M) :
    centeredChart d (centeredChart d e x) y = centeredChart d e y := by
  have h (u : M) : centeredChart d (centeredChart d e x) y u = centeredChart d e y u := by
    simp only [centeredChart_apply, sub_sub_sub_cancel_right]
  apply OpenPartialHomeomorph.ext
  · exact h
  · intro v
    rw [centeredChart_symm_apply, centeredChart_symm_apply, centeredChart_symm_apply,
      centeredChart_apply]
    congr 1
    abel
  · rfl

theorem chartLocalClass_centeredChart (x y : M) (hy : y ∈ e.source) :
    chartLocalClass d (centeredChart d e x) y hy = chartLocalClass d e y hy := by
  have h : chartIso d (centeredChart d e x) y hy d = chartIso d e y hy d :=
    Iso.ext (congrArg Iso.hom (LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo_congr
      (X := TopCat.of M) (Y := TopCat.of (Fin d → ℝ))
      (centeredChart_centeredChart d e x y) y 0 _ _ _ _ d))
  unfold chartLocalClass
  rw [h]

theorem ballPoint_injective (ρ : ℝ) (hρ : 0 ≤ ρ) (C : Set (Fin d → ℝ))
    (hC : C = Metric.closedBall 0 ρ) (p : Fin d → ℝ) (hp : p = 0) (hpC : p ∈ C)
    (b : HomologyWithSupports.Cycles.singularHomologyWithSupport (TopCat.of (Fin d → ℝ)) C d)
    (hb : LocalHomologyPresheaf.Cycles.localHomologyToPoint
      (TopCat.of (Fin d → ℝ)) C p hpC d b = 0) : b = 0 := by
  subst hC hp
  let q := ClosedBall.Cycles.closedBallOriginHomologyIso (Fin d → ℝ) ρ hρ d
  apply q.toLinearEquiv.injective
  change q.hom b = q.hom 0
  rw [map_zero]
  exact hb

variable [T2Space M]

theorem chartLocalClass_locallyConstant_multiple
    (a : HomologyWithSupports.Cycles.singularHomologyWithSupport (TopCat.of M) Set.univ d)
    (x : M) (hx : x ∈ e.source) (m : ℤ)
    (hm : LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of M) Set.univ x
      (Set.mem_univ x) d a = m • chartLocalClass d e x hx) :
    ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ e.source,
      LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of M) Set.univ y
        (Set.mem_univ y) d a = m • chartLocalClass d e y hy := by
  let c := centeredChart d e x
  have hxc : x ∈ c.source := hx
  have hcx : c x = 0 := centeredChart_at_point d e x
  have h0 : (0 : Fin d → ℝ) ∈ c.target := hcx ▸ c.map_source hxc
  obtain ⟨ρ, hρ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (c.open_target.mem_nhds h0)
  let K : Set M := c.symm '' Metric.closedBall 0 ρ
  have hK : IsCompact K :=
    (isCompact_closedBall 0 ρ).image_of_continuousOn (c.continuousOn_symm.mono hball)
  have hKs : K ⊆ c.source := by
    rintro _ ⟨v, hv, rfl⟩
    exact c.map_target (hball hv)
  have himage : c '' K = Metric.closedBall 0 ρ := by
    ext v
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      rwa [c.right_inv (hball hw)]
    · exact fun hv => ⟨c.symm v, ⟨v, hv, rfl⟩, c.right_inv (hball hv)⟩
  have hxK : x ∈ K := ⟨0, Metric.mem_closedBall_self hρ.le, by
    rw [← hcx]
    exact c.left_inv hxc⟩
  let r : HomologyWithSupports.Cycles.singularHomologyWithSupport (TopCat.of M) Set.univ d ⟶
      HomologyWithSupports.Cycles.singularHomologyWithSupport (TopCat.of M) K d :=
    HomologicalComplex.homologyMap
      (LocalHomologyPresheaf.Cycles.relativeComplementChainRestriction (TopCat.of M)
        (Set.subset_univ K)) d
  have hr (y : M) (hy : y ∈ K) :
      LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of M) K y hy d (r a) =
        LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of M) Set.univ y
          (Set.mem_univ y) d a := by
    have h := congrArg (fun g => HomologicalComplex.homologyMap g d)
      (LocalHomologyPresheaf.Cycles.relativeComplementChainRestriction_toPoint (TopCat.of M)
        (Set.subset_univ K) y hy)
    simp only [HomologicalComplex.homologyMap_comp] at h
    exact ConcreteCategory.congr_hom h a
  let b := ManifoldCompactSupport.Cycles.realChartCompactSupportClass d (X := TopCat.of M)
    c K hK hKs
  have hb (y : M) (hy : y ∈ K) :
      LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of M) K y hy d b =
        chartLocalClass d e y (hKs hy) := by
    rw [ManifoldCompactSupport.Cycles.realChartCompactSupportClass_atPoint,
      ← chartLocalClass_eq_coordinate d c y (hKs hy)]
    exact chartLocalClass_centeredChart d e x y (hKs hy)
  have hrb : r a = m • b := by
    rw [← sub_eq_zero]
    let l := LocalHomologyCharts.Cycles.openPartialHomeomorphLocalHomologyIso
      (X := TopCat.of M) (Y := TopCat.of (Fin d → ℝ)) c x hxc d
    let q := CompactSupportCharts.Cycles.compactSupportChartHomologyIso
      (X := TopCat.of M) (Y := TopCat.of (Fin d → ℝ)) c K hK hKs d
    have hz : LocalHomologyPresheaf.Cycles.localHomologyToPoint (TopCat.of M) K x hxK d
        (r a - m • b) = 0 := by
      rw [map_sub, map_zsmul, hr, hb, hm, sub_self]
    have hq : q.hom (r a - m • b) = 0 := by
      refine ballPoint_injective d ρ hρ.le (c '' K) himage (c x) hcx ⟨x, hxK, rfl⟩ _ ?_
      have hs := ConcreteCategory.congr_hom
        (CompactSupportCharts.Cycles.compactSupportChartHomologyIso_toPoint
          (X := TopCat.of M) (Y := TopCat.of (Fin d → ℝ)) c K hK hKs d x hxK) (r a - m • b)
      rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hs
      exact hs.trans (by rw [hz, map_zero])
    apply q.toLinearEquiv.injective
    change q.hom (r a - m • b) = q.hom 0
    rw [hq, map_zero]
  have hopen : IsOpen (c.source ∩ c ⁻¹' Metric.ball 0 ρ) :=
    c.isOpen_inter_preimage Metric.isOpen_ball
  have hmem : x ∈ c.source ∩ c ⁻¹' Metric.ball 0 ρ :=
    ⟨hxc, by rw [Set.mem_preimage, hcx]; exact Metric.mem_ball_self hρ⟩
  filter_upwards [hopen.mem_nhds hmem] with y hy hys
  have hyK : y ∈ K := ⟨c y, Metric.ball_subset_closedBall hy.2, c.left_inv hy.1⟩
  rw [← hr y hyK, hrb, map_zsmul, hb y hyK]

theorem isoTrans_apply {M₁ M₂ M₃ : ModuleCat.{0} ℤ} (f : M₁ ≅ M₂) (g : M₂ ≅ M₃) (a : M₁) :
    (f ≪≫ g).toLinearEquiv a = g.hom (f.hom a) := rfl

theorem isoTrans_inv_apply {M₁ M₂ M₃ : ModuleCat.{0} ℤ} (f : M₁ ≅ M₂) (g : M₂ ≅ M₃) (a : M₃) :
    (f ≪≫ g).inv a = f.inv (g.inv a) := rfl

theorem isoTrans_apply_inv {M₁ M₂ M₃ : ModuleCat.{0} ℤ} (f : M₁ ≅ M₂) (g : M₂ ≅ M₃) (a : M₃) :
    (f ≪≫ g).toLinearEquiv ((f ≪≫ g).inv a) = a :=
  ConcreteCategory.congr_hom (f ≪≫ g).inv_hom_id a

def chartCoordinate (x : M) (hx : x ∈ e.source) :
    LocalHomology.Cycles.localSingularHomology (TopCat.of M) x d ≃ₗ[ℤ] ℤ :=
  (chartIso d e x hx d ≪≫ RealLocalHomology.Cycles.topIso d).toLinearEquiv

omit [T2Space M] in
theorem chartCoordinate_class (x : M) (hx : x ∈ e.source) :
    chartCoordinate d e x hx (chartLocalClass d e x hx) = 1 := by
  have h : chartLocalClass d e x hx =
      (chartIso d e x hx d ≪≫ RealLocalHomology.Cycles.topIso d).inv (1 : ℤ) :=
    (isoTrans_inv_apply (chartIso d e x hx d) (RealLocalHomology.Cycles.topIso d) (1 : ℤ)).symm
  rw [h]
  unfold chartCoordinate
  exact isoTrans_apply_inv (chartIso d e x hx d) (RealLocalHomology.Cycles.topIso d) (1 : ℤ)

omit [T2Space M] in
theorem chartCoordinate_transition (x : M) (hx : x ∈ e.source) (hx' : x ∈ e'.source)
    (hdet : (fderiv ℝ (e.symm.trans e') (e x)).det ≠ 0)
    (a : LocalHomology.Cycles.localSingularHomology (TopCat.of M) x d) :
    chartCoordinate d e' x hx' a =
      (SignType.sign (fderiv ℝ (e.symm.trans e') (e x)).det : ℤ) * chartCoordinate d e x hx a := by
  unfold chartCoordinate
  rw [isoTrans_apply, isoTrans_apply, chartIso_transition d e e' x hx hx' hdet, map_zsmul,
    smul_eq_mul]

section Closed

variable {d} (N : ClosedOrientedManifold.{0} d)

def manifoldLocalClass (x : N.space) :
    LocalHomology.Cycles.localSingularHomology N.space x d :=
  ((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) d).mapIso
    (RealLocalHomology.Cycles.localChainsIso N.space x)).inv
      (localIntegralHomologyMap N.space x d N.fundamentalClass)

lemma exists_manifoldSupportClass :
    ∃ a : HomologyWithSupports.Cycles.singularHomologyWithSupport N.space Set.univ d,
      ∀ x : N.space, LocalHomologyPresheaf.Cycles.localHomologyToPoint N.space Set.univ x
        (Set.mem_univ x) d a = manifoldLocalClass N x := by
  let k := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) d).mapIso
    (RealLocalHomology.Cycles.coefficientIso.app N.space)
  let z : (LocalHomology.Cycles.integralSingularChains N.space).homology d :=
    k.inv N.fundamentalClass
  refine ⟨HomologicalComplex.homologyMap
    (LocalHomology.Cycles.relativeChainProjection N.space (Set.univ : Set N.space)ᶜ) d z,
    fun x => ?_⟩
  let q := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) d).mapIso
    (RealLocalHomology.Cycles.localChainsIso N.space x)
  have hchain : RealLocalHomology.Cycles.coefficientIso.hom.app N.space ≫
      cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion N.space x)) =
      (LocalHomology.Cycles.relativeChainProjection N.space (Set.univ : Set N.space)ᶜ ≫
        LocalHomologyPresheaf.Cycles.relativeComplementChainToPoint N.space Set.univ x
          (Set.mem_univ x)) ≫ (RealLocalHomology.Cycles.localChainsIso N.space x).hom := by
    rw [LocalHomologyPresheaf.Cycles.relativeComplementChainToPoint_projection]
    exact (cokernel.π_desc _ _ _).symm
  have h := congrArg (fun f => HomologicalComplex.homologyMap f d) hchain
  have h₁ := ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp
    (RealLocalHomology.Cycles.coefficientIso.hom.app N.space)
    (cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion N.space x))) d) z
  have h₂ := ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp
    (LocalHomology.Cycles.relativeChainProjection N.space (Set.univ : Set N.space)ᶜ ≫
      LocalHomologyPresheaf.Cycles.relativeComplementChainToPoint N.space Set.univ x
        (Set.mem_univ x))
    (RealLocalHomology.Cycles.localChainsIso N.space x).hom d) z
  have h₃ := ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp
    (LocalHomology.Cycles.relativeChainProjection N.space (Set.univ : Set N.space)ᶜ)
    (LocalHomologyPresheaf.Cycles.relativeComplementChainToPoint N.space Set.univ x
      (Set.mem_univ x)) d) z
  have hz : k.hom z = N.fundamentalClass := ConcreteCategory.congr_hom k.inv_hom_id _
  have h₄ : localIntegralHomologyMap N.space x d (k.hom z) =
      q.hom (LocalHomologyPresheaf.Cycles.localHomologyToPoint N.space Set.univ x
        (Set.mem_univ x) d (HomologicalComplex.homologyMap
          (LocalHomology.Cycles.relativeChainProjection N.space (Set.univ : Set N.space)ᶜ) d z)) :=
    h₁.symm.trans ((ConcreteCategory.congr_hom h z).trans (h₂.trans (congrArg q.hom h₃)))
  rw [hz] at h₄
  unfold manifoldLocalClass
  rw [h₄]
  exact (ConcreteCategory.congr_hom q.hom_inv_id _).symm

def chartSign (e : OpenPartialHomeomorph N.space (Fin d → ℝ)) (x : N.space)
    (hx : x ∈ e.source) : ℤ :=
  have := N.hausdorff
  chartCoordinate d e x hx (manifoldLocalClass N x)

theorem isUnit_chartSign (e : OpenPartialHomeomorph N.space (Fin d → ℝ)) (x : N.space)
    (hx : x ∈ e.source) : IsUnit (chartSign N e x hx) := by
  have := N.hausdorff
  obtain ⟨f, hf⟩ := N.localOrientation x
  let q := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) d).mapIso
    (RealLocalHomology.Cycles.localChainsIso N.space x)
  let g : ℤ ≃ₗ[ℤ] ℤ := f.symm.trans (q.symm.toLinearEquiv.trans (chartCoordinate d e x hx))
  have hg : g 1 = chartSign N e x hx := by
    have h1 : f.symm 1 = localIntegralHomologyMap N.space x d N.fundamentalClass := by
      rw [← hf, f.symm_apply_apply]
    change chartCoordinate d e x hx (q.inv (f.symm 1)) =
      chartCoordinate d e x hx (manifoldLocalClass N x)
    rw [h1]
    rfl
  rw [← hg]
  refine IsUnit.of_mul_eq_one (g.symm 1) ?_
  have h := g.map_smul (g.symm 1) 1
  rw [smul_eq_mul, mul_one, g.apply_symm_apply, smul_eq_mul, mul_comm] at h
  exact h.symm

theorem manifoldLocalClass_eq_chartSign_smul (e : OpenPartialHomeomorph N.space (Fin d → ℝ))
    (x : N.space) (hx : x ∈ e.source) :
    have := N.hausdorff
    manifoldLocalClass N x = chartSign N e x hx • chartLocalClass d e x hx := by
  have := N.hausdorff
  apply (chartCoordinate d e x hx).injective
  rw [map_zsmul, chartCoordinate_class, smul_eq_mul, mul_one]
  rfl

theorem isLocallyConstant_chartSign (e : OpenPartialHomeomorph N.space (Fin d → ℝ)) :
    IsLocallyConstant (fun x : e.source => chartSign N e x.1 x.2) := by
  have := N.hausdorff
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  obtain ⟨a, ha⟩ := exists_manifoldSupportClass N
  have h := chartLocalClass_locallyConstant_multiple d (M := N.space) e a x.1 x.2
    (chartSign N e x.1 x.2) ((ha x.1).trans (manifoldLocalClass_eq_chartSign_smul N e x.1 x.2))
  filter_upwards [continuous_subtype_val.continuousAt.eventually h] with y hy
  change chartCoordinate d e y.1 y.2 (manifoldLocalClass N y.1) = chartSign N e x.1 x.2
  rw [← ha y.1, hy y.2, map_zsmul, chartCoordinate_class, smul_eq_mul, mul_one]

theorem chartSign_transition (e e' : OpenPartialHomeomorph N.space (Fin d → ℝ))
    (x : N.space) (hx : x ∈ e.source) (hx' : x ∈ e'.source)
    (hdet : (fderiv ℝ (e.symm.trans e') (e x)).det ≠ 0) :
    chartSign N e' x hx' =
      (SignType.sign (fderiv ℝ (e.symm.trans e') (e x)).det : ℤ) * chartSign N e x hx := by
  have := N.hausdorff
  exact chartCoordinate_transition d e e' x hx hx' hdet (manifoldLocalClass N x)

theorem det_fderiv_transition_ne_zero {M : Type} [TopologicalSpace M]
    [ChartedSpace (Fin d → ℝ) M] (e e' : OpenPartialHomeomorph M (Fin d → ℝ))
    (he : e ∈ IsManifold.maximalAtlas (modelWithCornersSelf ℝ (Fin d → ℝ)) ∞ M)
    (he' : e' ∈ IsManifold.maximalAtlas (modelWithCornersSelf ℝ (Fin d → ℝ)) ∞ M)
    (x : M) (hx : x ∈ e.source) (hx' : x ∈ e'.source) :
    (fderiv ℝ (e.symm.trans e') (e x)).det ≠ 0 := by
  have smooth (a b : OpenPartialHomeomorph M (Fin d → ℝ))
      (ha : a ∈ IsManifold.maximalAtlas (modelWithCornersSelf ℝ (Fin d → ℝ)) ∞ M)
      (hb : b ∈ IsManifold.maximalAtlas (modelWithCornersSelf ℝ (Fin d → ℝ)) ∞ M) :
      ContDiffOn ℝ ∞ (a.symm.trans b) (a.symm.trans b).source := by
    refine contMDiffOn_iff_contDiffOn.mp ?_
    refine (contMDiffOn_of_mem_maximalAtlas hb).comp
      ((contMDiffOn_symm_of_mem_maximalAtlas ha).mono ?_) ?_
    · exact fun u hu => hu.1
    · exact fun u hu => hu.2
  let T := e.symm.trans e'
  have hp : e x ∈ T.source := ⟨e.map_source hx, by
    change e.symm (e x) ∈ e'.source
    rwa [e.left_inv hx]⟩
  have hT : DifferentiableAt ℝ T (e x) :=
    ((smooth e e' he he').contDiffAt (T.open_source.mem_nhds hp)).differentiableAt (by simp)
  have hS : DifferentiableAt ℝ T.symm (T (e x)) :=
    ((smooth e' e he' he).contDiffAt (T.symm.open_source.mem_nhds (T.map_source hp))).differentiableAt
      (by simp)
  have hid : (fderiv ℝ T.symm (T (e x))).comp (fderiv ℝ T (e x)) =
      ContinuousLinearMap.id ℝ (Fin d → ℝ) := by
    rw [← fderiv_comp (e x) hS hT]
    have h : T.symm ∘ T =ᶠ[nhds (e x)] id := T.eventually_left_inverse hp
    rw [h.fderiv_eq, fderiv_id]
  intro h0
  have h := congrArg ContinuousLinearMap.det hid
  change LinearMap.det ((fderiv ℝ T.symm (T (e x))).toLinearMap.comp
    (fderiv ℝ T (e x)).toLinearMap) = LinearMap.det LinearMap.id at h
  rw [LinearMap.det_comp, LinearMap.det_id] at h
  change _ * (fderiv ℝ T (e x)).det = 1 at h
  rw [h0, mul_zero] at h
  exact zero_ne_one h

theorem exists_orientationSigns
    (hN : letI := N.charts; IsManifold (modelWithCornersSelf ℝ (Fin d → ℝ)) ∞ N.space) :
    letI := N.charts
    ∃ (c : N.space → OpenPartialHomeomorph N.space (Fin d → ℝ)) (s : N.space → ℤ),
      (∀ x, x ∈ (c x).source) ∧
      (∀ x, c x ∈ IsManifold.maximalAtlas (modelWithCornersSelf ℝ (Fin d → ℝ)) ∞ N.space) ∧
      (∀ x, IsUnit (s x)) ∧
      (∀ x z (hz : z ∈ (c x).source), chartSign N (c x) z hz = s x) ∧
      ∀ x y z, z ∈ (c x).source → z ∈ (c y).source →
        0 < (s x : ℝ) * s y * (fderiv ℝ ((c x).symm.trans (c y)) (c x z)).det := by
  let := N.charts
  have := hN
  have key (x : N.space) : ∃ c : OpenPartialHomeomorph N.space (Fin d → ℝ), x ∈ c.source ∧
      c ∈ IsManifold.maximalAtlas (modelWithCornersSelf ℝ (Fin d → ℝ)) ∞ N.space ∧
      IsPreconnected c.source := by
    let e := chartAt (Fin d → ℝ) x
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp e.open_target (e x) (mem_chart_target _ x)
    have ho : IsOpen (e.source ∩ e ⁻¹' Metric.ball (e x) r) :=
      e.isOpen_inter_preimage Metric.isOpen_ball
    have hs : (e.restr (e.source ∩ e ⁻¹' Metric.ball (e x) r)).source =
        e.symm '' Metric.ball (e x) r := by
      rw [e.restr_source' _ ho, ← Set.inter_assoc, Set.inter_self,
        e.symm_image_eq_source_inter_preimage hball]
    refine ⟨e.restr (e.source ∩ e ⁻¹' Metric.ball (e x) r), ?_, ?_, ?_⟩
    · rw [hs]
      exact ⟨e x, Metric.mem_ball_self hr, e.left_inv (mem_chart_source _ x)⟩
    · exact restr_mem_maximalAtlas (contDiffGroupoid ∞ (modelWithCornersSelf ℝ (Fin d → ℝ)))
        (IsManifold.chart_mem_maximalAtlas x) ho
    · rw [hs]
      exact (convex_ball (e x) r).isPreconnected.image _ (e.continuousOn_symm.mono hball)
  choose c hc hatlas hconn using key
  have hconst (x z : N.space) (hz : z ∈ (c x).source) :
      chartSign N (c x) z hz = chartSign N (c x) x (hc x) := by
    have : PreconnectedSpace (c x).source := Subtype.preconnectedSpace (hconn x)
    exact (isLocallyConstant_chartSign N (c x)).apply_eq_of_preconnectedSpace ⟨z, hz⟩ ⟨x, hc x⟩
  refine ⟨c, fun x => chartSign N (c x) x (hc x), hc, hatlas,
    fun x => isUnit_chartSign N (c x) x (hc x), hconst, fun x y z hx hy => ?_⟩
  have hdet := det_fderiv_transition_ne_zero (c x) (c y) (hatlas x) (hatlas y) z hx hy
  have h := chartSign_transition N (c x) (c y) z hx hy hdet
  rw [hconst x z hx, hconst y z hy] at h
  change 0 < (chartSign N (c x) x (hc x) : ℝ) * (chartSign N (c y) y (hc y) : ℝ) * _
  rw [h]
  have hs : (chartSign N (c x) x (hc x) : ℝ) * chartSign N (c x) x (hc x) = 1 := by
    have h1 := Int.isUnit_mul_self (isUnit_chartSign N (c x) x (hc x))
    exact_mod_cast h1
  push_cast
  rw [mul_left_comm, hs, mul_one]
  rcases lt_or_gt_of_ne hdet with hlt | hgt
  · rw [sign_neg hlt]
    change 0 < (-1 : ℝ) * _
    linarith
  · rw [sign_pos hgt]
    change 0 < (1 : ℝ) * _
    linarith

end Closed

end

end Novikov
