module

public import Novikov.IntegerCohomologyClass
public import Novikov.ProjectiveTopEvaluation
public import Novikov.ComplexProjectiveSmoothAtlas
public import Novikov.PointSignature
public import Novikov.ProductRationalSignature
public import Novikov.ClosedFundamentalClass

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff

namespace Novikov

theorem CircleAtlas.OpenCover.firstChernPower_isIntegerClass {X I κ : Type} [TopologicalSpace X]
    {A : CircleAtlas X I} (C : A.OpenCover κ) (k : ℕ) :
    IsIntegerClass (TopCat.of X) (2*k) (rationalEvenPower (TopCat.of X) C.firstChern k) := by
  have hc := cochainPullback_cocycle C.classifying _ (circleChernPowerCochain_closed k)
  refine ⟨κ,C.sets,C.open_sets,C.cover,cochainPullback C.classifying (circleChernPowerCochain k),hc,
    fun s => circleChernPowerCochain_integer k _,?_⟩
  refine Eq.trans ?_ (simplicialClassPullback_classes C.classifying _ (circleChernPowerCochain_closed k))
  refine Eq.trans ?_ (C.firstChernPower_free k)
  refine LinearMap.ext fun z => ?_
  exact PontryaginDef.simplicialClassPullback_apply_homology _ _ _ z

theorem complexProjectiveChernPower_isIntegerClass (n k : ℕ) :
    IsIntegerClass (complexProjectiveTop n) (2*k)
      (rationalEvenPower (complexProjectiveTop n) (complexProjectiveFirstChernClass n) k) := by
  let : MetricSpace (ComplexProjectiveSpace (n+1)) := complexProjectiveMetric (n+1)
  let C := (complexProjectiveCircleAtlas (n+1)).metricCover
  exact C.toOpenCover.firstChernPower_isIntegerClass k

def productModelEquiv {d e n : ℕ} (h : d+e=n) : ((Fin d→ℝ)×(Fin e→ℝ)) ≃L[ℝ] (Fin n→ℝ) :=
  ((LinearEquiv.sumArrowLequivProdArrow (Fin d) (Fin e) ℝ ℝ).symm.trans
    (LinearEquiv.funCongrLeft ℝ ℝ ((finCongr h).symm.trans finSumFinEquiv.symm))).toContinuousLinearEquiv

section ProductCharts

variable {d e n : ℕ} (h : d+e=n) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def productAtlasChart (a : OpenPartialHomeomorph X (Fin d→ℝ)) (b : OpenPartialHomeomorph Y (Fin e→ℝ)) :
    OpenPartialHomeomorph (X×Y) (Fin n→ℝ) :=
  (a.prod b).transHomeomorph (productModelEquiv h).toHomeomorph

variable [ChartedSpace (Fin d→ℝ) X] [ChartedSpace (Fin e→ℝ) Y]

@[reducible] def productChartedSpace : ChartedSpace (Fin n→ℝ) (X×Y) where
  atlas := Set.image2 (productAtlasChart h) (atlas (Fin d→ℝ) X) (atlas (Fin e→ℝ) Y)
  chartAt x := productAtlasChart h (chartAt (Fin d→ℝ) x.1) (chartAt (Fin e→ℝ) x.2)
  mem_chart_source x := ⟨mem_chart_source (Fin d→ℝ) x.1,mem_chart_source (Fin e→ℝ) x.2⟩
  chart_mem_atlas x := Set.mem_image2_of_mem (chart_mem_atlas (Fin d→ℝ) x.1) (chart_mem_atlas (Fin e→ℝ) x.2)

omit [ChartedSpace (Fin d→ℝ) X] [ChartedSpace (Fin e→ℝ) Y] in
theorem productAtlasChart_transition_mem (a a' : OpenPartialHomeomorph X (Fin d→ℝ))
    (b b' : OpenPartialHomeomorph Y (Fin e→ℝ)) (u : Fin n→ℝ)
    (hu : u∈((productAtlasChart h a b).symm.trans (productAtlasChart h a' b')).source) :
    ((productModelEquiv h).symm u).1∈(a.symm.trans a').source ∧
      ((productModelEquiv h).symm u).2∈(b.symm.trans b').source :=
  ⟨⟨hu.1.1,hu.2.1⟩,⟨hu.1.2,hu.2.2⟩⟩

theorem productChartedSpace_isManifold [IsManifold (modelWithCornersSelf ℝ (Fin d→ℝ)) ∞ X]
    [IsManifold (modelWithCornersSelf ℝ (Fin e→ℝ)) ∞ Y] :
    letI := productChartedSpace h (X:=X) (Y:=Y)
    IsManifold (modelWithCornersSelf ℝ (Fin n→ℝ)) ∞ (X×Y) := by
  let := productChartedSpace h (X:=X) (Y:=Y)
  refine isManifold_of_contDiffOn _ _ _ fun c c' hc hc' => ?_
  obtain ⟨a,ha,b,hb,rfl⟩ := hc
  obtain ⟨a',ha',b',hb',rfl⟩ := hc'
  let L := productModelEquiv h
  let T := (productAtlasChart h a b).symm.trans (productAtlasChart h a' b')
  have h₁ : ContDiffOn ℝ ∞ (fun u => (a.symm.trans a') (L.symm u).1) T.source :=
    (contDiffOn_atlasTransition ha ha').comp (contDiff_fst.comp L.symm.contDiff).contDiffOn
      fun u hu => (productAtlasChart_transition_mem h a a' b b' u hu).1
  have h₂ : ContDiffOn ℝ ∞ (fun u => (b.symm.trans b') (L.symm u).2) T.source :=
    (contDiffOn_atlasTransition hb hb').comp (contDiff_snd.comp L.symm.contDiff).contDiffOn
      fun u hu => (productAtlasChart_transition_mem h a a' b b' u hu).2
  have hT := L.contDiff.comp_contDiffOn (h₁.prodMk h₂)
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Set.preimage_id_eq,id_eq,Set.range_id,
    Set.inter_univ,Function.comp_id,Function.id_comp] using
    (show ContDiffOn ℝ ∞ T T.source from hT)

theorem productChartedSpace_positive [IsManifold (modelWithCornersSelf ℝ (Fin d→ℝ)) ∞ X]
    [IsManifold (modelWithCornersSelf ℝ (Fin e→ℝ)) ∞ Y] (hX : PositivelyOriented d X) (hY : PositivelyOriented e Y) :
    letI := productChartedSpace h (X:=X) (Y:=Y)
    PositivelyOriented n (X×Y) := by
  let := productChartedSpace h (X:=X) (Y:=Y)
  intro c hc c' hc' z hz
  obtain ⟨a,ha,b,hb,rfl⟩ := hc
  obtain ⟨a',ha',b',hb',rfl⟩ := hc'
  let L := productModelEquiv h
  let T := (productAtlasChart h a b).symm.trans (productAtlasChart h a' b')
  let A := a.symm.trans a'
  let B := b.symm.trans b'
  obtain ⟨hz₁,hz₂⟩ := productAtlasChart_transition_mem h a a' b b' z hz
  have hA : DifferentiableAt ℝ A (L.symm z).1 :=
    ((contDiffOn_atlasTransition ha ha').differentiableOn (by simp)).differentiableAt (A.open_source.mem_nhds hz₁)
  have hB : DifferentiableAt ℝ B (L.symm z).2 :=
    ((contDiffOn_atlasTransition hb hb').differentiableOn (by simp)).differentiableAt (B.open_source.mem_nhds hz₂)
  have hd : HasFDerivAt (𝕜:=ℝ) T (L.toContinuousLinearMap.comp
      (((fderiv ℝ A (L.symm z).1).prodMap (fderiv ℝ B (L.symm z).2)).comp L.symm.toContinuousLinearMap)) z :=
    L.hasFDerivAt.comp z ((HasFDerivAt.prodMap (L.symm z) hA.hasFDerivAt hB.hasFDerivAt).comp z L.symm.hasFDerivAt)
  change 0<(fderiv ℝ T z).det
  rw [hd.fderiv]
  have hdet : (L.toContinuousLinearMap.comp
      (((fderiv ℝ A (L.symm z).1).prodMap (fderiv ℝ B (L.symm z).2)).comp L.symm.toContinuousLinearMap)).det =
        (fderiv ℝ A (L.symm z).1).det*(fderiv ℝ B (L.symm z).2).det := by
    change LinearMap.det (L.toLinearEquiv.toLinearMap ∘ₗ
      ((fderiv ℝ A (L.symm z).1).toLinearMap.prodMap (fderiv ℝ B (L.symm z).2).toLinearMap) ∘ₗ
      L.toLinearEquiv.symm.toLinearMap) = _
    rw [LinearMap.det_conj,LinearMap.det_prodMap]
  rw [hdet]
  exact mul_pos (hX a ha a' ha' _ hz₁) (hY b hb b' hb' _ hz₂)

end ProductCharts

def productOrientedManifold {d e n : ℕ} (h : d+e=n) (M : ClosedOrientedManifold.{0} d)
    (N : ClosedOrientedManifold.{0} e) (z : integralHomology (topologicalProduct M.space N.space) n)
    (hz : ∀ x : topologicalProduct M.space N.space,
      ∃ f : localIntegralHomology (topologicalProduct M.space N.space) x n ≃ₗ[ℤ] ℤ,
        f (localIntegralHomologyMap (topologicalProduct M.space N.space) x n z)=1) :
    ClosedOrientedManifold.{0} n where
  space := topologicalProduct M.space N.space
  hausdorff := by
    let := M.hausdorff
    let := N.hausdorff
    exact inferInstanceAs (T2Space (M.space×N.space))
  compact := by
    let := M.compact
    let := N.compact
    exact inferInstanceAs (CompactSpace (M.space×N.space))
  secondCountable := by
    let := M.secondCountable
    let := N.secondCountable
    exact inferInstanceAs (SecondCountableTopology (M.space×N.space))
  charts := by
    let := M.charts
    let := N.charts
    exact productChartedSpace h (X:=M.space) (Y:=N.space)
  fundamentalClass := z
  localOrientation := hz

theorem productLocalGenerator {d e n m : ℕ} (h : d+e=n) (hm : m+1=n) (M : ClosedOrientedManifold.{0} d)
    (N : ClosedOrientedManifold.{0} e) (hM : PontryaginDef.IsSmoothAtlas M) (hN : PontryaginDef.IsSmoothAtlas N)
    (pM : letI := M.charts; PositivelyOriented d M.space) (pN : letI := N.charts; PositivelyOriented e N.space)
    (hfin : Module.finrank ℚ (rationalHomology (topologicalProduct M.space N.space) n)=1)
    (z : integralHomology (topologicalProduct M.space N.space) n)
    (u : rationalCohomology (topologicalProduct M.space N.space) n)
    (hu : IsIntegerClass (topologicalProduct M.space N.space) n u)
    (hz : u (integralToRationalHomology (topologicalProduct M.space N.space) n z)=1)
    (x : topologicalProduct M.space N.space) :
    ∃ f : localIntegralHomology (topologicalProduct M.space N.space) x n ≃ₗ[ℤ] ℤ,
      f (localIntegralHomologyMap (topologicalProduct M.space N.space) x n z)=1 := by
  let := M.charts
  let := N.charts
  let := M.hausdorff
  let := N.hausdorff
  let := M.compact
  let := N.compact
  have : IsManifold (modelWithCornersSelf ℝ (Fin d→ℝ)) ∞ M.space := hM
  have : IsManifold (modelWithCornersSelf ℝ (Fin e→ℝ)) ∞ N.space := hN
  let : ChartedSpace (Fin n→ℝ) (topologicalProduct M.space N.space) :=
    productChartedSpace h (X:=M.space) (Y:=N.space)
  have : T2Space (topologicalProduct M.space N.space) := inferInstanceAs (T2Space (M.space×N.space))
  have : CompactSpace (topologicalProduct M.space N.space) := inferInstanceAs (CompactSpace (M.space×N.space))
  obtain ⟨w,hw⟩ := exists_orientedIntegralFundamentalClass n (topologicalProduct M.space N.space)
    (productChartedSpace_positive h pM pN)
  let W := productOrientedManifold h M N w hw
  have h₁ := manifoldFundamentalClass_multiple_local W x hfin
    (integralToRationalHomology (topologicalProduct M.space N.space) n z)
  have h₂ : rationalizedFundamentalLocalEquiv W x (rationalLocalize W.space x n
      (integralToRationalHomology (topologicalProduct M.space N.space) n z)) =
        (((Classical.choose (W.localOrientation x))
          (localIntegralHomologyMap (topologicalProduct M.space N.space) x n z) : ℤ) : ℚ) :=
    (congrArg (rationalizedFundamentalLocalEquiv W x) (rationalLocalize_integral x n z)).trans
      (rationalizedFundamentalLocalEquiv_integral W x _)
  rw [h₂] at h₁
  let E := Classical.choose (W.localOrientation x)
  let k : ℤ := E (localIntegralHomologyMap (topologicalProduct M.space N.space) x n z)
  obtain ⟨j,hj⟩ : ∃ j : ℤ, (j:ℚ)=u (integralToRationalHomology (topologicalProduct M.space N.space) n w) := by
    subst hm
    exact hu.integral w
  have hkj : k*j=1 := by
    have h₃ : (k:ℚ)*u W.rationalFundamentalClass=1 :=
      (u.map_smul (k:ℚ) W.rationalFundamentalClass).symm.trans ((congrArg u h₁).symm.trans hz)
    exact_mod_cast (show (k:ℚ)*(j:ℚ)=1 from (congrArg ((k:ℚ)*·) hj).trans h₃)
  rcases Int.eq_one_or_neg_one_of_mul_eq_one hkj with hk | hk
  · exact ⟨E,hk⟩
  · exact ⟨E.trans (LinearEquiv.neg ℤ),(congrArg Neg.neg hk).trans (neg_neg 1)⟩

theorem productTopHomology_finrank (X Y : TopCat.{0}) (d e q : ℕ) (hq : d+e≤q)
    [∀ i, FiniteDimensional ℚ (rationalHomology X i)] [∀ i, FiniteDimensional ℚ (rationalHomology Y i)]
    (hX : ∀ i, d ≤ i → Module.finrank ℚ (rationalHomology X i)=if i=d then 1 else 0)
    (hY : ∀ i, e ≤ i → Module.finrank ℚ (rationalHomology Y i)=if i=e then 1 else 0) :
    Module.finrank ℚ (rationalHomology (topologicalProduct X Y) q)=if q=d+e then 1 else 0 := by
  have hX₀ (i : ℕ) (hi : d < i) : Module.finrank ℚ (rationalHomology X i)=0 := by
    rw [hX i hi.le,ite_eq_right (by omega)]
  have hY₀ (i : ℕ) (hi : e < i) : Module.finrank ℚ (rationalHomology Y i)=0 := by
    rw [hY i hi.le,ite_eq_right (by omega)]
  rw [singularProductHomology_finrank]
  by_cases hq' : q=d+e
  · rw [ite_eq_left hq',Finset.sum_eq_single (⟨d,by omega⟩ : Fin (q+1))]
    · change Module.finrank ℚ (rationalHomology X d)*Module.finrank ℚ (rationalHomology Y (q-d))=1
      rw [hX d le_rfl,hY (q-d) (by omega),ite_eq_left rfl,ite_eq_left (by omega),mul_one]
    · intro i _ hi
      have hi' : i.val≠d := fun he => hi (Fin.ext he)
      rcases lt_or_gt_of_ne hi' with hl | hg
      · rw [hY₀ (q-i.val) (by omega),mul_zero]
      · rw [hX₀ i.val hg,zero_mul]
    · simp
  · rw [ite_eq_right hq']
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i.val≤d
    · rw [hY₀ (q-i.val) (by omega),mul_zero]
    · rw [hX₀ i.val (by omega),zero_mul]

theorem point_rationalHomologyCrossProductAt (X : TopCat.{0}) (p n : ℕ) (h : p+0=n) (a : rationalHomology X p) :
    ∃ i : X ⟶ topologicalProduct X pointSpace, ∀ hp : p=n,
      rationalHomologyCrossProductAt X pointSpace p 0 n h a pointRationalClass =
        rationalHomologyMap i n (hp ▸ a) := by
  let i : X ⟶ topologicalProduct X pointSpace :=
    TopCat.ofHom ((ContinuousMap.id X).prodMk (ContinuousMap.const X PUnit.unit))
  refine ⟨i,fun hp => ?_⟩
  subst hp
  let c := rationalHomologyCrossProductAt X pointSpace p 0 p h a pointRationalClass
  have h₁ : rationalHomologyMap (topologicalProductFst X pointSpace) p c=a := by
    refine rationalHomology_eq_of_pairings_eq _ _ fun α => ?_
    change rationalCohomologyMap (topologicalProductFst X pointSpace) p α c=α a
    have h₂ : rationalCohomologyMap (topologicalProductFst X pointSpace) p α =
        rationalCrossProductAt X pointSpace p 0 p h α (rationalCohomologyUnit pointSpace) := by
      unfold rationalCrossProductAt
      rw [rationalCohomologyUnit_pullback,rationalCupProduct_unit_right]
    rw [h₂,rationalCrossProduct_pairingAt,rationalCohomologyUnit_pointRationalClass,mul_one]
  have hi : topologicalProductFst X pointSpace ≫ i = 𝟙 _ := by
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  have h₃ := congrArg (rationalHomologyMap i p) h₁
  rw [←LinearMap.comp_apply,←rationalHomologyMap_comp,hi,rationalHomologyMap_id] at h₃
  exact h₃

theorem exists_integral_rationalHomologyCrossProductAt (X Y : TopCat.{0}) (p q n : ℕ) (hp : 0<p) (hq : 0<q)
    (h : p+q=n) (a : integralHomology X p) (b : integralHomology Y q) :
    ∃ z : integralHomology (topologicalProduct X Y) n,
      integralToRationalHomology (topologicalProduct X Y) n z =
        rationalHomologyCrossProductAt X Y p q n h (integralToRationalHomology X p a)
          (integralToRationalHomology Y q b) := by
  obtain ⟨p,rfl⟩ : ∃ k, p=k+1 := ⟨p-1,by omega⟩
  obtain ⟨q,rfl⟩ : ∃ k, q=k+1 := ⟨q-1,by omega⟩
  obtain rfl : n=(p+q+1)+1 := by omega
  exact ⟨integralHomologyCrossProductAt X Y (p+q+1) p q h a b,
    integralHomologyCrossProductAt_rationalize X Y (p+q+1) p q h a b⟩

structure ProjectiveProductData (n : ℕ) where
  manifold : ClosedOrientedManifold.{0} n
  smooth : PontryaginDef.IsSmoothAtlas manifold
  positive : letI := manifold.charts; PositivelyOriented n manifold.space
  top : rationalCohomology manifold.space n
  integer : IsIntegerClass manifold.space n top
  pairing : top manifold.rationalFundamentalClass=1
  rank : ∀ q, n≤q → Module.finrank ℚ (rationalHomology manifold.space q)=if q=n then 1 else 0
  lift : ∀ (X : TopCat.{0}) (p m : ℕ) (_ : 0<p) (a : integralHomology X p) (h : p+n=m),
    ∃ z : integralHomology (topologicalProduct X manifold.space) m,
      integralToRationalHomology (topologicalProduct X manifold.space) m z =
        rationalHomologyCrossProductAt X manifold.space p n m h
          (integralToRationalHomology X p a) manifold.rationalFundamentalClass

def projectivePointData : ProjectiveProductData 0 where
  manifold := pointClosedOrientedManifold
  smooth := pointClosedOrientedManifold_smooth
  positive := by
    let := pointClosedOrientedManifold.charts
    intro e _ e' _ z _
    have h : (fderiv ℝ (e.symm.trans e') z).det=1 :=
      LinearMap.det_eq_one_of_finrank_eq_zero (by simp) _
    rw [h]
    exact one_pos
  top := rationalCohomologyUnit pointSpace
  integer := isIntegerClass_unit pointSpace
  pairing := (congrArg (rationalCohomologyUnit pointSpace) pointClosedOrientedManifold_rationalFundamentalClass).trans
    rationalCohomologyUnit_pointRationalClass
  rank q _ := by
    change Module.finrank ℚ (rationalHomology pointSpace q)=_
    cases q with
    | zero => exact (contractibleHomologyZeroEquiv pointSpace).finrank_eq.trans (Module.finrank_self ℚ)
    | succ q =>
      have : Subsingleton (rationalHomology pointSpace (q+1)) :=
        ModuleCat.isZero_iff_subsingleton.mp (contractibleHomologySuccIsZero pointSpace q)
      rw [ite_eq_right (by omega)]
      exact Module.finrank_zero_of_subsingleton
  lift X p m _ a h := by
    obtain ⟨i,hi⟩ := point_rationalHomologyCrossProductAt X p m h (integralToRationalHomology X p a)
    have hp : p=m := h
    subst hp
    refine ⟨integralHomologyMap i p a,?_⟩
    refine (ConcreteCategory.congr_hom (integralToRationalHomology_natural i p) a).symm.trans ?_
    exact ((congrArg (rationalHomologyCrossProductAt X pointSpace p 0 p h
      (integralToRationalHomology X p a)) pointClosedOrientedManifold_rationalFundamentalClass).trans (hi rfl)).symm

def rationalCohomologyDegreeCast {X : TopCat.{0}} {n m : ℕ} (h : n=m) (α : rationalCohomology X n) :
    rationalCohomology X m := h ▸ α

theorem IsIntegerClass.degreeCast {X : TopCat.{0}} {n m : ℕ} (h : n=m) {α : rationalCohomology X n}
    (hα : IsIntegerClass X n α) : IsIntegerClass X m (rationalCohomologyDegreeCast h α) := by
  subst h
  exact hα

theorem rationalCohomologyDegreeCast_apply {X : TopCat.{0}} {n m : ℕ} (h : n=m) (α : rationalCohomology X n)
    (a : rationalHomology X m) : rationalCohomologyDegreeCast h α a = α (h.symm ▸ a) := by
  subst h
  rfl

def projectiveFactorData (a : ℕ) : ProjectiveProductData (4*(a+1)) :=
  let M := positivelyOrientedComplexProjective a
  let X := complexProjectiveTop (2*(a+1))
  let e := positivelyOrientedComplexProjectiveHomeomorph a
  let f : M.space ⟶ X := TopCat.ofHom (e : ContinuousMap M.space X)
  let d : 2*(2*(a+1))=4*(a+1) := by omega
  let c := rationalEvenPower X (complexProjectiveFirstChernClass (2*(a+1))) (2*(a+1))
  { manifold := M
    smooth := positivelyOrientedComplexProjective_smooth a
    positive := positivelyOrientedComplexProjective_positive a
    top := rationalCohomologyDegreeCast d (rationalCohomologyMap f (2*(2*(a+1))) c)
    integer := IsIntegerClass.degreeCast d
      (IsIntegerClass.pullback f (complexProjectiveChernPower_isIntegerClass (2*(a+1)) (2*(a+1))))
    pairing := (rationalCohomologyDegreeCast_apply d _ _).trans (positivelyOrientedComplexProjective_topChern_eq_one a)
    rank := fun q hq => by
      rw [(rationalHomologyEquivOfHomotopy e.toHomotopyEquiv q).finrank_eq]
      by_cases h : q=4*(a+1)
      · have h' : q=2*(2*(a+1)) := by omega
        rw [ite_eq_left h,h']
        exact (complexProjectiveHomologyEvenEquiv (2*(a+1)) (2*(a+1)) le_rfl).finrank_eq.trans (Module.finrank_self ℚ)
      · have : Subsingleton (rationalHomology X q) := ModuleCat.isZero_iff_subsingleton.mp
          (complexProjectiveHomologyOffDegree (2*(a+1)) q (Or.inr (by omega)))
        rw [ite_eq_right h]
        exact Module.finrank_zero_of_subsingleton
    lift := fun Y p m hp b h => exists_integral_rationalHomologyCrossProductAt Y M.space p (4*(a+1)) m hp (by omega) h
      b M.fundamentalClass }

def projectiveStepData (a : ℕ) {e n : ℕ} (D : ProjectiveProductData e) (h : 4*(a+1)+e=n) :
    ProjectiveProductData n :=
  let F := projectiveFactorData a
  let M := F.manifold
  let N := D.manifold
  let P := topologicalProduct M.space N.space
  let u := rationalCrossProductAt M.space N.space (4*(a+1)) e n h F.top D.top
  let c := rationalHomologyCrossProductAt M.space N.space (4*(a+1)) e n h
    M.rationalFundamentalClass N.rationalFundamentalClass
  have hu : IsIntegerClass P n u :=
    IsIntegerClass.cup h (IsIntegerClass.pullback (topologicalProductFst M.space N.space) F.integer)
      (IsIntegerClass.pullback (topologicalProductSnd M.space N.space) D.integer)
  have huc : u c=1 := (rationalCrossProduct_pairingAt M.space N.space (4*(a+1)) e n h F.top D.top _ _).trans
    ((congrArg₂ (·*·) F.pairing D.pairing).trans (one_mul 1))
  have rank : ∀ q, n≤q → Module.finrank ℚ (rationalHomology P q)=if q=n then 1 else 0 := fun q hq => by
    have : ∀ i, FiniteDimensional ℚ (rationalHomology M.space i) := M.rationalHomology_finiteDimensional
    have : ∀ i, FiniteDimensional ℚ (rationalHomology N.space i) := N.rationalHomology_finiteDimensional
    subst h
    exact productTopHomology_finrank M.space N.space (4*(a+1)) e q hq F.rank D.rank
  have hz := D.lift M.space (4*(a+1)) n (by omega) M.fundamentalClass h
  let z := Classical.choose hz
  have hzc : integralToRationalHomology P n z=c := Classical.choose_spec hz
  let Q := productOrientedManifold h M N z fun x =>
    productLocalGenerator (m:=4*a+3+e) h (by omega) M N F.smooth D.smooth F.positive D.positive
      ((rank n le_rfl).trans (ite_eq_left rfl)) z u hu ((congrArg u hzc).trans huc) x
  { manifold := Q
    smooth := by
      let := M.charts
      let := N.charts
      have : IsManifold (modelWithCornersSelf ℝ (Fin (4*(a+1))→ℝ)) ∞ M.space := F.smooth
      have : IsManifold (modelWithCornersSelf ℝ (Fin e→ℝ)) ∞ N.space := D.smooth
      exact productChartedSpace_isManifold h (X:=M.space) (Y:=N.space)
    positive := by
      let := M.charts
      let := N.charts
      have : IsManifold (modelWithCornersSelf ℝ (Fin (4*(a+1))→ℝ)) ∞ M.space := F.smooth
      have : IsManifold (modelWithCornersSelf ℝ (Fin e→ℝ)) ∞ N.space := D.smooth
      exact productChartedSpace_positive h F.positive D.positive
    top := u
    integer := hu
    pairing := (congrArg u hzc).trans huc
    rank := rank
    lift := fun Y p m hp b h' => exists_integral_rationalHomologyCrossProductAt Y P p n m hp (by omega) h' b z }

def projectiveProductDegree : List ℕ → ℕ
  | [] => 0
  | a :: l => (a+1)+projectiveProductDegree l

def projectiveProductData : (l : List ℕ) → ProjectiveProductData (4*projectiveProductDegree l)
  | [] => projectivePointData
  | a :: l => projectiveStepData a (projectiveProductData l) (Nat.mul_add 4 (a+1) (projectiveProductDegree l)).symm

def projectiveProductManifold (l : List ℕ) : ClosedOrientedManifold.{0} (4*projectiveProductDegree l) :=
  (projectiveProductData l).manifold

theorem projectiveProductManifold_smooth (l : List ℕ) :
    PontryaginDef.IsSmoothAtlas (projectiveProductManifold l) :=
  (projectiveProductData l).smooth

theorem projectiveProductManifold_cons_space (a : ℕ) (l : List ℕ) :
    (projectiveProductManifold (a :: l)).space =
      topologicalProduct (positivelyOrientedComplexProjective a).space (projectiveProductManifold l).space := rfl

theorem projectiveProductManifold_cons_fundamentalClass (a : ℕ) (l : List ℕ) :
    (projectiveProductManifold (a :: l)).rationalFundamentalClass =
      rationalHomologyCrossProductAt (positivelyOrientedComplexProjective a).space (projectiveProductManifold l).space
        (4*(a+1)) (4*projectiveProductDegree l) (4*projectiveProductDegree (a :: l))
        (Nat.mul_add 4 (a+1) (projectiveProductDegree l)).symm
        (positivelyOrientedComplexProjective a).rationalFundamentalClass
        (projectiveProductManifold l).rationalFundamentalClass :=
  Classical.choose_spec ((projectiveProductData l).lift (positivelyOrientedComplexProjective a).space (4*(a+1))
    (4*projectiveProductDegree (a :: l)) (by omega) (positivelyOrientedComplexProjective a).fundamentalClass
    (Nat.mul_add 4 (a+1) (projectiveProductDegree l)).symm)

theorem ordinarySignature_point : ordinarySignature (k:=0) pointClosedOrientedManifold=1 := by
  let M : ClosedOrientedManifold.{0} (4*0) := pointClosedOrientedManifold
  let := M.rationalCohomology_finiteDimensional (2*0)
  have hr : Module.finrank ℚ (rationalCohomology M.space (2*0))=1 := by
    change Module.finrank ℚ (Module.Dual ℚ (rationalHomology pointSpace 0))=1
    rw [Subspace.dual_finrank_eq,(contractibleHomologyZeroEquiv pointSpace).finrank_eq,Module.finrank_self]
  let v : rationalCohomology M.space (2*0) := rationalCohomologyUnit pointSpace
  let B := rationalIntersectionForm M (2*0) (by omega)
  have hB := rationalIntersectionForm_nondegenerate M (2*0) (by omega)
  have hS := rationalIntersectionForm_symmetric M
  have hv : B v v=1 := by
    change rationalCupProduct pointSpace 0 0 0 (by omega) (rationalCohomologyUnit pointSpace)
      (rationalCohomologyUnit pointSpace) pointClosedOrientedManifold.rationalFundamentalClass=1
    rw [rationalCupProduct_unit_left]
    exact projectivePointData.pairing
  have hv₀ : v≠0 := by
    intro h
    rw [h,map_zero] at hv
    exact zero_ne_one hv
  change rationalBilinSignature B hB hS=1
  rw [rationalBilinSignature_rank_one B hB hS hr v hv₀,hv]
  simp [realSignInteger]

theorem ordinarySignature_projectiveProductManifold (l : List ℕ) :
    ordinarySignature (projectiveProductManifold l)=1 := by
  induction l with
  | nil => exact ordinarySignature_point
  | cons a l ih =>
    have h := ordinarySignature_product (k:=a+1) (l:=projectiveProductDegree l) (positivelyOrientedComplexProjective a)
      (projectiveProductManifold l) (projectiveProductManifold (a :: l)) (Homeomorph.refl _) (by
        refine (LinearMap.congr_fun (rationalHomologyMap_id _ _) _).trans ?_
        refine (projectiveProductManifold_cons_fundamentalClass a l).trans ?_
        have key : ∀ (p q n : ℕ) (h : p+q=n) (x : rationalHomology (positivelyOrientedComplexProjective a).space p)
            (y : rationalHomology (projectiveProductManifold l).space q),
            rationalHomologyCrossProductAt _ _ p q n h x y = h ▸ rationalHomologyCrossProduct _ _ p q x y := by
          intro p q n h x y
          subst h
          rfl
        exact key _ _ _ _ _ _)
    exact h.trans ((congrArg₂ (·*·) (ordinarySignature_positivelyOrientedComplexProjective a) ih).trans (one_mul 1))

theorem complexSymmetricSignature_projectiveProductManifold {G : Type} [Group G] (l : List ℕ)
    (x : classifyingSpace G) :
    complexSymmetricSignature (projectiveProductManifold l)
        (TopCat.ofHom (ContinuousMap.const (projectiveProductManifold l).space x)) =
      linearPeriodicityTransport (RingProjectiveL (MonoidAlgebra ℂ G))
        (show ((0:ℕ):ℤ)+2*(2*(projectiveProductDegree l:ℤ))=((4*projectiveProductDegree l : ℕ):ℤ) by push_cast; ring)
        (linearPeriodicityIterate (RingProjectiveL (MonoidAlgebra ℂ G))
          (fun n => (complexRingLPeriodicity (MonoidAlgebra ℂ G) n).toIntLinearEquiv) ((0:ℕ):ℤ)
          (2*(projectiveProductDegree l:ℤ))
          (complexSymmetricSignature pointClosedOrientedManifold
            (TopCat.ofHom (ContinuousMap.const pointClosedOrientedManifold.space x)))) := by
  rw [complexSymmetricSignature_eq_ordinarySignature_smul_point,ordinarySignature_projectiveProductManifold,one_smul]

end Novikov
