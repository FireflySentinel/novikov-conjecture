module

public import Novikov.BottSmash

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped Classical TensorProduct unitInterval

namespace Novikov.BottIndex

abbrev ComplexPair := ℂ × ℂ

def sumDifferenceHomeo : ComplexPair ≃ₜ ComplexPair where
  toFun z := (z.1+z.2,z.1-z.2)
  invFun z := ((z.1+z.2)/2,(z.1-z.2)/2)
  left_inv z := by ext <;> dsimp <;> ring
  right_inv z := by ext <;> dsimp <;> ring
  continuous_toFun := (continuous_fst.add continuous_snd).prodMk (continuous_fst.sub continuous_snd)
  continuous_invFun := ((continuous_fst.add continuous_snd).div_const _).prodMk
    ((continuous_fst.sub continuous_snd).div_const _)

def smashCoordinateHomeo : (Plane × Plane) ≃ₜ ComplexPair :=
  (Complex.equivRealProdCLM.symm.toHomeomorph.prodCongr Complex.equivRealProdCLM.symm.toHomeomorph).trans sumDifferenceHomeo

def rotateDifference (w : I × ComplexPair) : ComplexPair :=
  (w.2.1,(Circle.exp (Real.pi*(w.1:ℝ)) : ℂ)*w.2.2)

theorem rotateDifference_continuous : Continuous rotateDifference := by
  apply continuous_snd.fst.prodMk
  apply Continuous.mul _ continuous_snd.snd
  change Continuous (fun w : I × ComplexPair => Complex.exp (((Real.pi*(w.1:ℝ):ℝ):ℂ)*Complex.I))
  fun_prop

theorem rotateDifference_norm (w : I × ComplexPair) : ‖rotateDifference w‖=‖w.2‖ := by
  change max ‖w.2.1‖ ‖(Circle.exp (Real.pi*(w.1:ℝ)) : ℂ)*w.2.2‖=max ‖w.2.1‖ ‖w.2.2‖
  rw [norm_mul,Circle.norm_coe,one_mul]

theorem rotateDifference_cocompact : Tendsto rotateDifference (coclosedCompact (I × ComplexPair))
    (coclosedCompact ComplexPair) := by
  rw [coclosedCompact_eq_cocompact,coclosedCompact_eq_cocompact]
  apply Filter.hasBasis_cocompact.tendsto_right_iff.mpr
  intro K hK
  obtain ⟨r,hr⟩ := hK.isBounded.exists_norm_le
  have hpre : IsCompact (rotateDifference ⁻¹' K) := by
    apply (isCompact_univ.prod (isCompact_closedBall (0:ComplexPair) r)).of_isClosed_subset
      (hK.isClosed.preimage rotateDifference_continuous)
    intro ⟨t,z⟩ hz
    refine ⟨mem_univ _,?_⟩
    rw [Metric.mem_closedBall,dist_zero_right,← rotateDifference_norm (t,z)]
    exact hr _ hz
  change (rotateDifference ⁻¹' Kᶜ) ∈ cocompact _
  rw [preimage_compl]
  exact hpre.compl_mem_cocompact

def intervalSmash (w : I × ComplexPair) : I × OnePoint ComplexPair := (w.1,(w.2:OnePoint ComplexPair))

theorem intervalSmash_open : IsOpenEmbedding intervalSmash :=
  IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe

def intervalSmashCollapse : C(I × OnePoint ComplexPair,OnePoint (I × ComplexPair)) :=
  ⟨onePointCollapse intervalSmash,onePointCollapse_continuous intervalSmash_open⟩

def rotateDifferenceCompact : C(I × OnePoint ComplexPair,OnePoint ComplexPair) :=
  (⟨OnePoint.map rotateDifference,OnePoint.continuous_map rotateDifference_continuous rotateDifference_cocompact⟩ :
    C(OnePoint (I×ComplexPair),OnePoint ComplexPair)).comp intervalSmashCollapse

theorem rotateDifferenceCompact_coe (t : I) (z : ComplexPair) :
    rotateDifferenceCompact (t,(z:OnePoint ComplexPair))=(rotateDifference (t,z):OnePoint ComplexPair) := by
  change OnePoint.map rotateDifference (onePointCollapse intervalSmash (intervalSmash (t,z)))=_
  rw [onePointCollapse_coe intervalSmash_open.injective]
  rfl

theorem rotateDifferenceCompact_infty (t : I) : rotateDifferenceCompact (t,OnePoint.infty)=OnePoint.infty := by
  change OnePoint.map rotateDifference (onePointCollapse intervalSmash (t,OnePoint.infty))=_
  rw [onePointCollapse_notMem intervalSmash (by
    rintro ⟨z,hz⟩
    exact OnePoint.coe_ne_infty z.2 (congrArg Prod.snd hz))]
  rfl

def smashFlip : C(SmashSphere,SmashSphere) :=
  ⟨OnePoint.map Prod.swap, (Homeomorph.prodComm Plane Plane).onePointCongr.continuous⟩

def spherePairFlip : C(SpherePair,SpherePair) := ⟨Prod.swap,continuous_swap⟩

def smashFlipHomotopy : C(I × SmashSphere,SmashSphere) :=
  let h := smashCoordinateHomeo.onePointCongr
  (⟨h.symm,h.symm.continuous⟩ : C(OnePoint ComplexPair,SmashSphere)).comp
    (rotateDifferenceCompact.comp ⟨fun z => (z.1,h z.2),continuous_fst.prodMk (h.continuous.comp continuous_snd)⟩)

theorem smashFlipHomotopy_zero (z : SmashSphere) : smashFlipHomotopy (0,z)=z := by
  let h := smashCoordinateHomeo.onePointCongr
  change h.symm (rotateDifferenceCompact (0,h z))=z
  suffices he : rotateDifferenceCompact (0,h z)=h z by rw [he,h.symm_apply_apply]
  generalize h z=q
  cases q using OnePoint.rec with
  | infty => exact rotateDifferenceCompact_infty 0
  | coe q => rw [rotateDifferenceCompact_coe]; congr 1; ext <;> simp [rotateDifference]

theorem smashFlipHomotopy_one (z : SmashSphere) : smashFlipHomotopy (1,z)=smashFlip z := by
  let h := smashCoordinateHomeo.onePointCongr
  cases z using OnePoint.rec with
  | infty =>
    change h.symm (rotateDifferenceCompact (1,OnePoint.infty))=OnePoint.infty
    rw [rotateDifferenceCompact_infty]
    rfl
  | coe z =>
    change h.symm (rotateDifferenceCompact (1,(smashCoordinateHomeo z : OnePoint ComplexPair)))=
      ((Prod.swap z : Plane×Plane):SmashSphere)
    apply h.injective
    rw [h.apply_symm_apply,rotateDifferenceCompact_coe]
    change ((rotateDifference (1,smashCoordinateHomeo z) : ComplexPair):OnePoint ComplexPair)=
      ((smashCoordinateHomeo (Prod.swap z):ComplexPair):OnePoint ComplexPair)
    congr 1
    ext <;> simp [rotateDifference,smashCoordinateHomeo,sumDifferenceHomeo,Circle.coe_exp,Complex.exp_pi_mul_I]
    all_goals ring

def smashFlipPath : ContinuousMap.Homotopy (ContinuousMap.id SmashSphere) smashFlip where
  toFun := smashFlipHomotopy
  continuous_toFun := smashFlipHomotopy.continuous
  map_zero_left := smashFlipHomotopy_zero
  map_one_left := smashFlipHomotopy_one

theorem smashCollapse_flip : smashCollapse.comp spherePairFlip=smashFlip.comp smashCollapse := by
  ext ⟨x,y⟩
  cases x using OnePoint.rec <;> cases y using OnePoint.rec
  · change smashCollapse (OnePoint.infty,OnePoint.infty)=smashFlip (smashCollapse (OnePoint.infty,OnePoint.infty))
    rw [smashCollapse_wedge _ (Or.inl rfl)]; rfl
  · rw [ContinuousMap.comp_apply,ContinuousMap.comp_apply]
    change smashCollapse (_,OnePoint.infty)=smashFlip (smashCollapse (OnePoint.infty,_))
    rw [smashCollapse_wedge _ (Or.inr rfl),smashCollapse_wedge _ (Or.inl rfl)]; rfl
  · rw [ContinuousMap.comp_apply,ContinuousMap.comp_apply]
    change smashCollapse (OnePoint.infty,_)=smashFlip (smashCollapse (_,OnePoint.infty))
    rw [smashCollapse_wedge _ (Or.inl rfl),smashCollapse_wedge _ (Or.inr rfl)]; rfl
  · change smashCollapse (sphereInterior (_, _))=smashFlip (smashCollapse (sphereInterior (_, _)))
    rw [smashCollapse_coe,smashCollapse_coe]
    rfl

section Witt

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R]

omit [NormedAlgebra ℂ R] [StarModule ℂ R] in
theorem smashFlip_rationalWitt : RationalWitt.map (LTheory.pullbackStar (R:=R) smashFlip)=LinearMap.id := by
  have h := (LTheory.pullback_witt_homotopy (R:=R) smashFlipPath).symm
  rw [LTheory.pullbackStar_id,Witt.map_id] at h
  apply TensorProduct.ext'
  intro q b
  change RationalWitt.map (LTheory.pullbackStar (R:=R) smashFlip) (q ⊗ₜ[ℤ] b)=q ⊗ₜ[ℤ] b
  rw [RationalWitt.map_tmul]
  exact congrArg (fun c => q ⊗ₜ[ℤ] c) (DFunLike.congr_fun h b)

theorem spherePairFlip_wedge_zero [Nontrivial R] (x : RationalWitt C(SpherePair,R))
    (hx : RationalWitt.map (NonUnitalStarRingHom.ofClass (restrictWedge (R:=R))) x=0) :
    RationalWitt.map (LTheory.pullbackStar (R:=R) spherePairFlip) x=x := by
  obtain ⟨y,hy⟩ := smashPullback_image_of_wedge_zero x hx
  have h : (LTheory.pullbackStar (R:=R) spherePairFlip).comp smashPullback=
      smashPullback.comp (LTheory.pullbackStar smashFlip) := by
    ext a z
    change a (smashCollapse (spherePairFlip z))=a (smashFlip (smashCollapse z))
    exact congrArg a (DFunLike.congr_fun smashCollapse_flip z)
  rw [← hy,← LinearMap.comp_apply,← RationalWitt.map_comp,h,RationalWitt.map_comp,
    smashFlip_rationalWitt,LinearMap.comp_id]

end Witt

end Novikov.BottIndex
