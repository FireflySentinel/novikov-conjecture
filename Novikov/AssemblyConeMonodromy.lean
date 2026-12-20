module

public import Novikov.AssemblyConeLoopForm

@[expose] public section

noncomputable section

open Matrix WithLp CategoryTheory
open scoped Classical Matrix unitInterval ZeroAtInfty

namespace Novikov.Banach

open Novikov.LTheory Novikov.BottIndex Novikov.BottPeriodicity Novikov.KK
open Novikov.AdditiveAdjoint Novikov.ProjectiveLFunctor Novikov.LTheory.SplitWitt

variable (D : Type) [NonUnitalNormedRing D] [NormedSpace ℂ D] [IsScalarTower ℂ D D]
  [SMulCommClass ℂ D D] [StarRing D] [StarModule ℂ D] [ContinuousStar D] [CompleteSpace D]
  {ι : Type} [Fintype ι]

attribute [local instance] loopFormRealAlgebra loopFormRealStar loopFormNormedAlgebra
  loopFormCircleModule

omit [CompleteSpace D] in
theorem coneEval_scalar (r : Unitization ℂ (nonUnitalKernel (coneEnd D))) :
    coneEvalStar D (coneInclusionStar D (kernelScalar D r)) =
      coneEvalStar D (coneInclusionStar D r) := by
  rw [coneEval_eq, coneEval_eq, pathMap_scalar, pathMap_inclusion]
  refine congrArg banachUnitizationEquiv ?_
  have h : intervalToCircle 0 = (0 : LoopCircle) := rfl
  rw [h, loopMap_zero]

omit [CompleteSpace D] in
theorem coneForm_scalar_eval (a : HermitianFormData (Unitization ℂ (nonUnitalKernel (coneEnd D))) ι) :
    ((a.map (NonUnitalStarRingHom.ofClass (kernelScalar D))).map (coneInclusionStar D)).map
        (coneEvalStar D) =
      (a.map (coneInclusionStar D)).map (coneEvalStar D) := by
  apply HermitianFormData.ext' <;> ext i j : 1 <;> exact coneEval_scalar D _

theorem exists_coneMonodromyData
    (a : HermitianFormData (Unitization ℂ (nonUnitalKernel (coneEnd D))) ι)
    (HE : ProjectiveHomUniqueHalf (C:=RingFree (BanachUnitization D)))
    (HE' : ProjectiveHomUniqueHalf (C:=RingFree C(I,BanachUnitization D)))
    (HT : ProjectiveHomUniqueHalf (C:=RingFree (Unitization ℂ D))) :
    ∃ (W : (a.map (coneInclusionStar D)).Isometry
          ((a.map (NonUnitalStarRingHom.ofClass (kernelScalar D))).map (coneInclusionStar D)))
      (U : ((a.map (coneInclusionStar D)).map (coneEvalStar D)).Isometry
          ((a.map (coneInclusionStar D)).map (coneEvalStar D))),
      W.forward.map (coneEvalStar D) = U.forward ∧
        hermitianTorusClass ((a.map (coneInclusionStar D)).map (coneEvalStar D)) U HT =
          ringLMap (unitizationStarRing D) 1 (actualCircleMonodromy HE (loopForm D a)) := by
  obtain ⟨T, W, h⟩ := exists_coneTransport D a
  exact ⟨W, coneEndpoint D a T, h, coneEndpoint_class D a T HE HE' HT⟩

theorem reducedRationalWittMap_comm {A B C E : Type}
    [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
    [NonUnitalRing B] [StarRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B]
    [NonUnitalRing C] [StarRing C] [Module ℂ C] [IsScalarTower ℂ C C] [SMulCommClass ℂ C C] [StarModule ℂ C]
    [NonUnitalRing E] [StarRing E] [Module ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] [StarModule ℂ E]
    (f : A →⋆ₙₐ[ℂ] B) (g : B →⋆ₙₐ[ℂ] C) (f' : A →⋆ₙₐ[ℂ] E) (g' : E →⋆ₙₐ[ℂ] C) (h : g.comp f=g'.comp f')
    (v : ReducedRationalWitt A) :
    reducedRationalWittMap g (reducedRationalWittMap f v)=reducedRationalWittMap g' (reducedRationalWittMap f' v) := by
  exact (DFunLike.congr_fun (reducedRationalWittMap_comp f g) v).symm.trans
    ((congrArg (fun t => reducedRationalWittMap t v) h).trans
      (DFunLike.congr_fun (reducedRationalWittMap_comp f' g') v))

omit [CompleteSpace D] in
theorem suspensionInclusion_kernelC0 (x : nonUnitalKernel (coneEnd D)) :
    suspensionUnitizationInclusion D (kernelC0Equiv D x) =
      BottIndex.basedLoopSuspensionAlgEquiv (BanachUnitization D) (kernelLoop D x) := by
  apply ZeroAtInftyContinuousMap.ext
  intro r
  rfl

omit [CompleteSpace D] in
theorem basedLoop_lift (r : Unitization ℂ (nonUnitalKernel (coneEnd D))) :
    LTheory.kernelUnitizationMap (BottIndex.evaluateLoopBasepoint (BanachUnitization D))
        (unitizationStarMap (A:=nonUnitalKernel (coneEnd D))
          (B:=BottIndex.BasedLoop (BanachUnitization D)) (kernelLoop D) r) = loopMap D r := by
  apply ContinuousMap.ext
  intro z
  have first : (unitizationStarMap (A:=nonUnitalKernel (coneEnd D))
      (B:=BottIndex.BasedLoop (BanachUnitization D)) (kernelLoop D) r).fst = r.fst :=
    unitizationMap_fst _ _
  have second : (unitizationStarMap (A:=nonUnitalKernel (coneEnd D))
      (B:=BottIndex.BasedLoop (BanachUnitization D)) (kernelLoop D) r).snd = kernelLoop D r.snd :=
    unitizationMap_snd _ _
  rw [LTheory.kernelUnitization_apply, loopMap_apply, first, second]
  rfl

def blHom : BottIndex.BasedLoop (BanachUnitization D) →⋆ₙₐ[ℂ] C₀(ℝ,BanachUnitization D) where
  toFun x := BottIndex.basedLoopSuspensionAlgEquiv (BanachUnitization D) x
  map_smul' c x := (BottIndex.basedLoopSuspensionAlgEquiv (BanachUnitization D)).map_smul' c x
  map_zero' := (BottIndex.basedLoopSuspensionAlgEquiv (BanachUnitization D)).toRingEquiv.map_zero
  map_add' x y := (BottIndex.basedLoopSuspensionAlgEquiv (BanachUnitization D)).map_add' x y
  map_mul' x y := (BottIndex.basedLoopSuspensionAlgEquiv (BanachUnitization D)).map_mul' x y
  map_star' x := (BottIndex.basedLoopSuspensionAlgEquiv (BanachUnitization D)).map_star' x

def coneKernelMonodromy :
    ReducedRationalWitt (nonUnitalKernel (coneEnd D)) →+ ReducedProjectiveRationalL D 1 :=
  (reducedSuspensionMonodromy D).comp
    (reducedRationalWittEquiv (kernelC0Equiv D)).toAddMonoidHom

theorem coneKernelMonodromy_bijective : Function.Bijective (coneKernelMonodromy D) :=
  (reducedSuspensionMonodromy_bijective D).comp (reducedRationalWittEquiv (kernelC0Equiv D)).bijective

theorem coneKernelMonodromy_val
    (a : HermitianForm (Unitization ℂ (nonUnitalKernel (coneEnd D))))
    (T : CircleFormTransport (loopForm D a.data))
    (HT : ProjectiveHomUniqueHalf (C:=RingFree (Unitization ℂ D)))
    (hv : (1:ℚ) ⊗ₜ[ℤ] Witt.of a -
        (1:ℚ) ⊗ₜ[ℤ] Witt.of (a.map (NonUnitalStarRingHom.ofClass (kernelScalar D))) ∈
      (RationalWitt.map (Novikov.augmentation (nonUnitalKernel (coneEnd D)))).ker) :
    (coneKernelMonodromy D ⟨_, hv⟩).val =
      (1:ℚ) ⊗ₜ[ℤ] hermitianTorusClass ((a.data.map (coneInclusionStar D)).map (coneEvalStar D))
        (coneEndpoint D a.data T) HT := by
  let R := BanachUnitization D
  let HE := circleUniqueHalf R
  let HE' := circleUniqueHalf C(I,R)
  let v : ReducedRationalWitt (nonUnitalKernel (coneEnd D)) := ⟨_, hv⟩
  let u : ReducedRationalWitt (BottIndex.BasedLoop R) := reducedRationalWittMap (A:=nonUnitalKernel (coneEnd D)) (B:=BottIndex.BasedLoop R)
      (kernelLoop D) v
  have hz : suspensionUnitizationWittMap D (reducedRationalWittEquiv (kernelC0Equiv D) v) =
      basedLoopSuspensionWittEquiv (BanachUnitization D) u := by
    have c : (suspensionUnitizationInclusion D).comp (NonUnitalStarAlgHom.ofClass (kernelC0Equiv D))=
        (blHom D).comp (kernelLoop D) := by
      apply NonUnitalStarAlgHom.ext
      intro x
      exact suspensionInclusion_kernelC0 D x
    have h2 := reducedRationalWittMap_comm (A:=nonUnitalKernel (coneEnd D)) (B:=C₀(ℝ,D))
      (C:=C₀(ℝ,BanachUnitization D)) (E:=BottIndex.BasedLoop (BanachUnitization D))
      (NonUnitalStarAlgHom.ofClass (kernelC0Equiv D))
      (suspensionUnitizationInclusion D) (kernelLoop D) (blHom D) c v
    have h1 : basedLoopSuspensionWittEquiv (BanachUnitization D) u=
        reducedRationalWittMap (blHom D) u := Subtype.ext rfl
    exact h2.trans h1.symm
  have hw : (BottIndex.basedLoopWittEquiv R u).val =
      (1:ℚ) ⊗ₜ[ℤ] Witt.of (a.map (NonUnitalStarRingHom.ofClass (loopMap D))) -
        (1:ℚ) ⊗ₜ[ℤ] Witt.of ((a.map (NonUnitalStarRingHom.ofClass (kernelScalar D))).map
          (NonUnitalStarRingHom.ofClass (loopMap D))) := by
    have step1 : (BottIndex.basedLoopWittEquiv R u).val=
        RationalWitt.map (LTheory.kernelUnitizationMap (BottIndex.evaluateLoopBasepoint R)) u.val := rfl
    have step2 : u.val=RationalWitt.map (unitizationStarMap (A:=nonUnitalKernel (coneEnd D))
        (B:=BottIndex.BasedLoop R) (kernelLoop D)) v.val := rfl
    rw [step1,step2]
    dsimp only [v]
    have value (b : HermitianForm (Unitization ℂ (nonUnitalKernel (coneEnd D)))) :
        RationalWitt.map (LTheory.kernelUnitizationMap (BottIndex.evaluateLoopBasepoint R))
            (RationalWitt.map (R:=Unitization ℂ (nonUnitalKernel (coneEnd D)))
              (S:=Unitization ℂ (BottIndex.BasedLoop R)) (unitizationStarMap (A:=nonUnitalKernel (coneEnd D))
              (B:=BottIndex.BasedLoop R) (kernelLoop D)) ((1:ℚ) ⊗ₜ[ℤ] Witt.of b)) =
          (1:ℚ) ⊗ₜ[ℤ] Witt.of (b.map (NonUnitalStarRingHom.ofClass (loopMap D))) := by
      change (1:ℚ) ⊗ₜ[ℤ] Witt.of (HermitianForm.map (LTheory.kernelUnitizationMap
        (BottIndex.evaluateLoopBasepoint R)) (HermitianForm.map (R:=Unitization ℂ (nonUnitalKernel (coneEnd D)))
          (S:=Unitization ℂ (BottIndex.BasedLoop R)) (unitizationStarMap (A:=nonUnitalKernel (coneEnd D))
          (B:=BottIndex.BasedLoop R) (kernelLoop D)) b))=_
      refine congrArg (fun d => (1:ℚ) ⊗ₜ[ℤ] Witt.of
        (⟨b.size, d⟩ : HermitianForm C(LoopCircle,R))) ?_
      apply HermitianFormData.ext' <;> ext i j : 1 <;> exact basedLoop_lift D _
    exact (congrArg _ (map_sub _ _ _)).trans ((map_sub _ _ _).trans
      (congrArg₂ (· - ·) (value a) (value (a.map (NonUnitalStarRingHom.ofClass (kernelScalar D))))))
  have hc : ((a.map (NonUnitalStarRingHom.ofClass (kernelScalar D))).map
        (NonUnitalStarRingHom.ofClass (loopMap D))).data =
      (circleBaseForm (loopForm D a.data)).map (constantStar LoopCircle R) := by
    have value (r : Unitization ℂ (nonUnitalKernel (coneEnd D))) (z : LoopCircle) :
        loopMap D (kernelScalar D r) z = loopMap D r 0 := by
      have first : (kernelScalar D r).fst = r.fst := by
        change (algebraMap ℂ (Unitization ℂ (nonUnitalKernel (coneEnd D))) r.fst + 0).fst = r.fst
        rw [add_zero]
        rfl
      have second : (kernelScalar D r).snd = 0 := by
        change (algebraMap ℂ (Unitization ℂ (nonUnitalKernel (coneEnd D))) r.fst + 0).snd = 0
        rw [add_zero]
        rfl
      have zero : kernelCircle D (0 : nonUnitalKernel (coneEnd D)) z = 0 :=
        DFunLike.congr_fun (map_zero (kernelCircleHom D)) z
      rw [loopMap_apply, first, second, zero, add_zero, loopMap_zero]
    apply HermitianFormData.ext' <;> ext i j : 1 <;> exact ContinuousMap.ext (fun z => value _ z)
  have hm : rationalCircleWittMonodromy HE HE' (BottIndex.basedLoopWittEquiv R u).val =
      (1:ℚ) ⊗ₜ[ℤ] actualCircleMonodromy HE (loopForm D a.data) := by
    have m (b : HermitianForm C(LoopCircle,R)) :
        rationalCircleWittMonodromy HE HE' ((1:ℚ) ⊗ₜ[ℤ] Witt.of b) =
          (1:ℚ) ⊗ₜ[ℤ] circleWittMonodromy HE HE' (Witt.of b) := rfl
    rw [hw]
    refine (map_sub (rationalCircleWittMonodromy HE HE') _ _).trans ?_
    refine (congrArg₂ (· - ·) (m _) (m _)).trans ?_
    have zero := (congrArg (actualCircleMonodromy HE) hc).trans
      (actualCircleMonodromy_constant HE HE' (circleBaseForm (loopForm D a.data)))
    refine (congrArg₂ (· - ·) (congrArg (fun t => (1:ℚ) ⊗ₜ[ℤ] t) (circleWittMonodromy_of HE HE' _))
      (congrArg (fun t => (1:ℚ) ⊗ₜ[ℤ] t) ((circleWittMonodromy_of HE HE' _).trans zero))).trans ?_
    exact (congrArg (_ - ·) (TensorProduct.tmul_zero _ _)).trans (sub_zero _)
  have hu : unitalSuspensionMonodromy R
        (suspensionUnitizationWittMap D (reducedRationalWittEquiv (kernelC0Equiv D) v)) =
      (1:ℚ) ⊗ₜ[ℤ] actualCircleMonodromy HE (loopForm D a.data) := by
    exact (congrArg (unitalSuspensionMonodromy R) hz).trans
      ((unitalSuspensionMonodromy_compute R u).trans hm)
  have hf : fullOddUnitizationEquiv D (coneKernelMonodromy D v) =
      (1:ℚ) ⊗ₜ[ℤ] actualCircleMonodromy HE (loopForm D a.data) :=
    (reducedSuspensionMonodromy_compute D _).trans hu
  have hc2 := coneEndpoint_class D a.data T HE HE' HT
  let k := NonUnitalStarRingHom.ofClass (banachUnitizationEquiv (A:=D))
  have back : rationalRingLMap k 1 (fullOddUnitizationEquiv D (coneKernelMonodromy D v)) =
      (coneKernelMonodromy D v).val := by
    have id : k.comp (banachUnitizationEquiv (A:=D)).symm.toNonUnitalStarRingHom =
        NonUnitalStarRingHom.id (Unitization ℂ D) := by
      apply DFunLike.ext
      intro x
      exact (banachUnitizationEquiv (A:=D)).apply_symm_apply x
    exact (congrArg (rationalRingLMap k 1) (fullOddUnitizationEquiv_compute D _)).trans
      ((DFunLike.congr_fun (rationalRingLMap_comp (banachUnitizationEquiv (A:=D)).symm.toNonUnitalStarRingHom
        k 1) _).symm.trans ((congrArg (fun f => rationalRingLMap f 1 (coneKernelMonodromy D v).val) id).trans
        (DFunLike.congr_fun (rationalRingLMap_id 1) _)))
  refine back.symm.trans ((congrArg (rationalRingLMap k 1) hf).trans ?_)
  exact (congrArg (fun t => (1:ℚ) ⊗ₜ[ℤ] t) hc2).symm

end Novikov.Banach
