module

public import Novikov.AssemblyConeNatural
public import Novikov.LFormationSuspensionUnitization

@[expose] public section

noncomputable section

open Matrix WithLp
open scoped Classical Matrix unitInterval ZeroAtInfty

namespace Novikov.HermitianFormData.Isometry

variable {S T : Type*} [Ring S] [StarRing S] [Ring T] [StarRing T] {ι : Type*} [Fintype ι]

def ofInjective (g : S →⋆ₙ+* T) (hg : Function.Injective g) (a b : HermitianFormData S ι)
    (h : (a.map g).Isometry (b.map g)) (F G : Matrix ι ι S) (hF : F.map g=h.forward)
    (hG : G.map g=h.backward) : a.Isometry b := by
  have inj : Function.Injective (fun M : Matrix ι ι S => M.map g) := Matrix.map_injective hg
  have mul (M N : Matrix ι ι S) : (M*N).map g=M.map g*N.map g := Matrix.map_mul
  have adj (M : Matrix ι ι S) : Mᴴ.map g=(M.map g)ᴴ := Matrix.conjTranspose_map g (map_star g)
  refine ⟨F,G,inj ?_,inj ?_,inj ?_,inj ?_,inj ?_⟩
  · change (b.projection*F*a.projection).map g=F.map g
    rw [mul,mul,hF]
    exact h.forward_corner
  · change (a.projection*G*b.projection).map g=G.map g
    rw [mul,mul,hG]
    exact h.backward_corner
  · change (G*F).map g=a.projection.map g
    rw [mul,hF,hG]
    exact h.backward_forward
  · change (F*G).map g=b.projection.map g
    rw [mul,hF,hG]
    exact h.forward_backward
  · change (Fᴴ*b.gram*F).map g=a.gram.map g
    rw [mul,mul,adj,hF]
    exact h.preserves_gram

end Novikov.HermitianFormData.Isometry

namespace Novikov.Banach

open Novikov.LTheory Novikov.BottIndex Novikov.BottPeriodicity Novikov.KK
open Novikov.AdditiveAdjoint Novikov.ProjectiveLFunctor Novikov.LTheory.SplitWitt

variable (D : Type) [NonUnitalNormedRing D] [NormedSpace ℂ D] [IsScalarTower ℂ D D]
  [SMulCommClass ℂ D D] [StarRing D] [StarModule ℂ D] [ContinuousStar D] [CompleteSpace D]

local instance loopFormRealAlgebra : NormedAlgebra ℝ (BanachUnitization D) :=
  NormedAlgebra.restrictScalars ℝ ℂ (BanachUnitization D)

local instance loopFormRealStar : StarModule ℝ (BanachUnitization D) := ⟨fun r a => by
  change star ((r:ℂ) • a) = (↑(star r):ℂ) • star a
  simp⟩

local instance loopFormNormedAlgebra : NormedAlgebra ℂ (BanachUnitization D) :=
  WithLp.instUnitizationNormedAlgebra

local instance loopFormCircleModule : Module ℂ C(LoopCircle,BanachUnitization D) := by
  letI : NormedAlgebra ℂ (BanachUnitization D) := WithLp.instUnitizationNormedAlgebra
  exact ContinuousMap.module

def kernelPathEquiv : nonUnitalKernel (coneEnd D) ≃⋆ₐ[ℂ] PathSuspension D where
  toFun v := ⟨v.val.val,fun t ht => by
    rcases Set.mem_insert_iff.mp ht with rfl|ht
    · exact v.property
    · exact v.val.property t ht⟩
  invFun a := ⟨⟨a.val,fun t ht => a.property t (Set.mem_insert_of_mem _ ht)⟩,
    a.property 0 (Set.mem_insert _ _)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

def kernelC0Equiv : nonUnitalKernel (coneEnd D) ≃⋆ₐ[ℂ] C₀(ℝ,D) :=
  (kernelPathEquiv D).trans pathSuspensionC0Equiv

def kernelCircle (v : nonUnitalKernel (coneEnd D)) : C(LoopCircle,BanachUnitization D) :=
  ⟨fun z => banachUnitizationInclusion (pathSuspensionLiftCircle (kernelPathEquiv D v) z),
    continuous_banachUnitizationInclusion.comp (pathSuspensionLiftCircle (kernelPathEquiv D v)).continuous⟩

omit [CompleteSpace D] in
theorem kernelCircle_apply (v : nonUnitalKernel (coneEnd D)) (t : I) :
    kernelCircle D v (intervalToCircle t)=banachUnitizationInclusion (v.val.val t) :=
  congrArg banachUnitizationInclusion (pathSuspensionLiftCircle_apply (kernelPathEquiv D v) t)

omit [StarRing D] [StarModule ℂ D] [ContinuousStar D] [CompleteSpace D] in
theorem kernelCircle_ext (f g : C(LoopCircle,BanachUnitization D))
    (h : ∀ t : I, f (intervalToCircle t)=g (intervalToCircle t)) : f=g := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨t,rfl⟩ := intervalToCircle_surjective z
  exact h t

def kernelCircleHom : nonUnitalKernel (coneEnd D) →⋆ₙₐ[ℂ] C(LoopCircle,BanachUnitization D) where
  toFun v := kernelCircle D v
  map_zero' := kernelCircle_ext D _ _ (fun t => by
    change kernelCircle D 0 (intervalToCircle t)=0
    rw [kernelCircle_apply]
    exact map_zero banachUnitizationInclusion)
  map_add' v w := kernelCircle_ext D _ _ (fun t => by
    change kernelCircle D (v+w) (intervalToCircle t)=
      kernelCircle D v (intervalToCircle t)+kernelCircle D w (intervalToCircle t)
    rw [kernelCircle_apply,kernelCircle_apply,kernelCircle_apply]
    exact map_add banachUnitizationInclusion _ _)
  map_mul' v w := kernelCircle_ext D _ _ (fun t => by
    change kernelCircle D (v*w) (intervalToCircle t)=
      kernelCircle D v (intervalToCircle t)*kernelCircle D w (intervalToCircle t)
    rw [kernelCircle_apply,kernelCircle_apply,kernelCircle_apply]
    exact map_mul banachUnitizationInclusion _ _)
  map_smul' c v := kernelCircle_ext D _ _ (fun t => by
    change kernelCircle D (c • v) (intervalToCircle t)=c • kernelCircle D v (intervalToCircle t)
    rw [kernelCircle_apply,kernelCircle_apply]
    exact map_smul banachUnitizationInclusion c _)
  map_star' v := kernelCircle_ext D _ _ (fun t => by
    change kernelCircle D (star v) (intervalToCircle t)=star (kernelCircle D v (intervalToCircle t))
    rw [kernelCircle_apply,kernelCircle_apply]
    exact map_star banachUnitizationInclusion _)

omit [CompleteSpace D] in
theorem kernelCircle_base (v : nonUnitalKernel (coneEnd D)) : kernelCircle D v 0=0 := by
  rw [← intervalToCircle_zero,kernelCircle_apply]
  have h : v.val.val 0=0 := v.property
  rw [h,map_zero]

def kernelLoop : nonUnitalKernel (coneEnd D) →⋆ₙₐ[ℂ] BasedLoop (BanachUnitization D) where
  toFun v := ⟨kernelCircle D v,kernelCircle_base D v⟩
  map_zero' := Subtype.ext (map_zero (kernelCircleHom D))
  map_add' v w := Subtype.ext (map_add (kernelCircleHom D) v w)
  map_mul' v w := Subtype.ext (map_mul (kernelCircleHom D) v w)
  map_smul' c v := Subtype.ext (map_smul (kernelCircleHom D) c v)
  map_star' v := Subtype.ext (map_star (kernelCircleHom D) v)

omit [CompleteSpace D] in
theorem basedLoop_kernelLoop (v : nonUnitalKernel (coneEnd D)) :
    basedLoopSuspensionAlgEquiv (BanachUnitization D) (kernelLoop D v)=
      suspensionUnitizationInclusion D (kernelC0Equiv D v) := by
  apply ZeroAtInftyContinuousMap.ext
  intro x
  rfl

def loopMap : Unitization ℂ (nonUnitalKernel (coneEnd D)) →⋆ₐ[ℂ] C(LoopCircle,BanachUnitization D) :=
  Unitization.starLift (kernelCircleHom D)

omit [CompleteSpace D] in
theorem loopMap_apply (r : Unitization ℂ (nonUnitalKernel (coneEnd D))) (z : LoopCircle) :
    loopMap D r z=algebraMap ℂ (BanachUnitization D) r.fst+kernelCircle D r.snd z := rfl

def pathHom : PathCone D →⋆ₙₐ[ℂ] C(I,BanachUnitization D) where
  toFun v := ⟨fun t => banachUnitizationInclusion (v.val t),
    continuous_banachUnitizationInclusion.comp v.val.continuous⟩
  map_zero' := ContinuousMap.ext fun _ => map_zero banachUnitizationInclusion
  map_add' _ _ := ContinuousMap.ext fun _ => map_add banachUnitizationInclusion _ _
  map_mul' _ _ := ContinuousMap.ext fun _ => map_mul banachUnitizationInclusion _ _
  map_smul' _ _ := ContinuousMap.ext fun _ => map_smul banachUnitizationInclusion _ _
  map_star' _ := ContinuousMap.ext fun _ => map_star banachUnitizationInclusion _

def pathMap : Unitization ℂ (PathCone D) →⋆ₐ[ℂ] C(I,BanachUnitization D) :=
  Unitization.starLift (pathHom D)

omit [CompleteSpace D] in
theorem pathMap_apply (s : Unitization ℂ (PathCone D)) (t : I) :
    pathMap D s t=algebraMap ℂ (BanachUnitization D) s.fst+banachUnitizationInclusion (s.snd.val t) := rfl

omit [ContinuousStar D] [CompleteSpace D] in
theorem scalar_sum (c : ℂ) (a : D) :
    banachScalarProjection (algebraMap ℂ (BanachUnitization D) c+banachUnitizationInclusion a)=c := by
  change c+0=c
  exact add_zero c

omit [ContinuousStar D] [CompleteSpace D] in
theorem ideal_sum (c : ℂ) (a : D) :
    banachUnitizationSnd (algebraMap ℂ (BanachUnitization D) c+banachUnitizationInclusion a)=a := by
  change 0+a=a
  exact zero_add a

omit [StarRing D] [StarModule ℂ D] [ContinuousStar D] [CompleteSpace D] in
theorem ideal_scalar (c : ℂ) :
    banachUnitizationSnd (algebraMap ℂ (BanachUnitization D) c)=0 := rfl

omit [ContinuousStar D] [CompleteSpace D] in
theorem sum_components (x : BanachUnitization D) :
    algebraMap ℂ (BanachUnitization D) (banachScalarProjection x)+
      banachUnitizationInclusion (banachUnitizationSnd x)=x := by
  apply ofLp_injective 1
  change Unitization.inl (ofLp x).fst+Unitization.inr (ofLp x).snd=ofLp x
  exact Unitization.inl_fst_add_inr_snd_eq (ofLp x)

omit [CompleteSpace D] in
theorem pathMap_injective : Function.Injective (pathMap D) := by
  intro s s' h
  have value (t : I) : algebraMap ℂ (BanachUnitization D) s.fst+banachUnitizationInclusion (s.snd.val t)=
      algebraMap ℂ (BanachUnitization D) s'.fst+banachUnitizationInclusion (s'.snd.val t) :=
    congrArg (fun f : C(I,BanachUnitization D) => f t) h
  apply Unitization.ext
  · have c := congrArg banachScalarProjection (value 1)
    rwa [scalar_sum,scalar_sum] at c
  · apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    have c := congrArg banachUnitizationSnd (value t)
    rwa [ideal_sum,ideal_sum] at c

def pathLift (f : C(I,BanachUnitization D)) (h : banachUnitizationSnd (f 1)=0) :
    Unitization ℂ (PathCone D) :=
  Unitization.inl (banachScalarProjection (f 1))+
    Unitization.inr (⟨⟨fun t => banachUnitizationSnd (f t),
      continuous_banachUnitizationSnd.comp f.continuous⟩,fun t ht => by
        obtain rfl : t=1 := Set.mem_singleton_iff.mp ht
        exact h⟩ : PathCone D)

omit [CompleteSpace D] in
theorem pathMap_pathLift (f : C(I,BanachUnitization D)) (h : banachUnitizationSnd (f 1)=0)
    (hc : ∀ t, banachScalarProjection (f t)=banachScalarProjection (f 1)) :
    pathMap D (pathLift D f h)=f := by
  apply ContinuousMap.ext
  intro t
  have first : (pathLift D f h).fst=banachScalarProjection (f 1) := by
    simp [pathLift]
  have second : (pathLift D f h).snd.val t=banachUnitizationSnd (f t) := by
    simp [pathLift]
  rw [pathMap_apply,first,second,← hc t]
  exact sum_components D (f t)

def scalarStar : BanachUnitization D →⋆ₐ[ℂ] BanachUnitization D :=
  banachScalarSection.comp banachScalarProjection

def scalarPath : C(I,BanachUnitization D) →⋆ₙ+* C(I,BanachUnitization D) where
  toFun f := ⟨fun t => scalarStar D (f t),
    (continuous_banachScalarSection.comp continuous_banachScalarProjection).comp f.continuous⟩
  map_zero' := ContinuousMap.ext fun _ => map_zero (scalarStar D)
  map_add' _ _ := ContinuousMap.ext fun _ => map_add (scalarStar D) _ _
  map_mul' _ _ := ContinuousMap.ext fun _ => map_mul (scalarStar D) _ _
  map_star' _ := ContinuousMap.ext fun _ => map_star (scalarStar D) _

variable {ι : Type} [Fintype ι]

theorem normalized_transport (a : HermitianFormData C(LoopCircle,BanachUnitization D) ι)
    (hbase : (circleConstantForm a).map (scalarPath D)=circleConstantForm a)
    (hpull : (circlePulledForm a).map (scalarPath D)=circleConstantForm a) :
    ∃ T : CircleFormTransport a, T.iso.forward.map (scalarPath D)=(circleConstantForm a).projection := by
  obtain ⟨T⟩ := exists_circleFormTransport a
  let E : (circleConstantForm a).Isometry (circleConstantForm a) :=
    (T.iso.map (scalarPath D)).castForms hbase hpull
  have Ef : E.forward=T.iso.forward.map (scalarPath D) := HermitianFormData.Isometry.castForms_forward _ _ _
  have Eb : E.backward=T.iso.backward.map (scalarPath D) := HermitianFormData.Isometry.castForms_backward _ _ _
  let p := (circleBaseForm a).projection
  have at0 (M : Matrix ι ι C(I,BanachUnitization D)) :
      (M.map (scalarPath D)).map (torusEvaluation (0:I))=
        (M.map (torusEvaluation (0:I))).map (scalarStar D) := by
    ext i j
    rfl
  have scalarBase : p.map (scalarStar D)=p := by
    have h := congrArg (fun b : HermitianFormData C(I,BanachUnitization D) ι =>
      b.projection.map (torusEvaluation (0:I))) hbase
    have c : (circleConstantForm a).projection.map (torusEvaluation (0:I))=p :=
      congrArg HermitianFormData.projection (circleConstant_eval a 0)
    change ((circleConstantForm a).projection.map (scalarPath D)).map (torusEvaluation (0:I))=_ at h
    rw [at0,c] at h
    exact h
  have ef0 : E.forward.map (torusEvaluation (0:I))=p := by
    rw [Ef,at0,T.initialForward]
    exact scalarBase
  have eb0 : E.backward.map (torusEvaluation (0:I))=p := by
    rw [Eb,at0,T.initialBackward]
    exact scalarBase
  refine ⟨⟨E.symm.trans T.iso,?_,?_⟩,?_⟩
  · change (T.iso.forward*E.backward).map (torusEvaluation (0:I))=p
    rw [Matrix.map_mul,T.initialForward,eb0]
    exact (circleBaseForm a).projection_sq
  · change (E.forward*T.iso.backward).map (torusEvaluation (0:I))=p
    rw [Matrix.map_mul,ef0,T.initialBackward]
    exact (circleBaseForm a).projection_sq
  · change (T.iso.forward*E.backward).map (scalarPath D)=(circleConstantForm a).projection
    have idem : E.backward.map (scalarPath D)=E.backward := by
      rw [Eb]
      ext i j t
      rfl
    rw [Matrix.map_mul,← Ef,idem]
    exact E.forward_backward

omit [CompleteSpace D] in
theorem loopMap_zero (r : Unitization ℂ (nonUnitalKernel (coneEnd D))) :
    loopMap D r 0=algebraMap ℂ (BanachUnitization D) r.fst := by
  rw [loopMap_apply,kernelCircle_base,add_zero]

omit [CompleteSpace D] in
theorem scalar_loopMap (r : Unitization ℂ (nonUnitalKernel (coneEnd D))) (z : LoopCircle) :
    scalarStar D (loopMap D r z)=algebraMap ℂ (BanachUnitization D) r.fst :=
  congrArg (algebraMap ℂ (BanachUnitization D)) (scalar_sum D r.fst _)

def coneInclusionStar : Unitization ℂ (nonUnitalKernel (coneEnd D)) →⋆ₙ+* Unitization ℂ (PathCone D) :=
  NonUnitalStarRingHom.ofClass (Unitization.starMap (nonUnitalKernelInclusion (coneEnd D)))

def coneEvalStar : Unitization ℂ (PathCone D) →⋆ₙ+* Unitization ℂ D :=
  NonUnitalStarRingHom.ofClass (Unitization.starMap (coneEnd D))

def kernelScalar : Unitization ℂ (nonUnitalKernel (coneEnd D)) →⋆ₐ[ℂ]
    Unitization ℂ (nonUnitalKernel (coneEnd D)) :=
  Unitization.starLift 0

omit [CompleteSpace D] in
theorem pathMap_inclusion (r : Unitization ℂ (nonUnitalKernel (coneEnd D))) (t : I) :
    pathMap D (coneInclusionStar D r) t=loopMap D r (intervalToCircle t) := by
  have first : (coneInclusionStar D r).fst=r.fst := unitizationMap_fst _ _
  have second : (coneInclusionStar D r).snd=nonUnitalKernelInclusion (coneEnd D) r.snd :=
    unitizationMap_snd _ _
  rw [pathMap_apply,loopMap_apply,first,second,kernelCircle_apply]
  rfl

omit [CompleteSpace D] in
theorem pathMap_scalar (r : Unitization ℂ (nonUnitalKernel (coneEnd D))) (t : I) :
    pathMap D (coneInclusionStar D (kernelScalar D r)) t=
      algebraMap ℂ (BanachUnitization D) r.fst := by
  rw [pathMap_inclusion,loopMap_apply]
  have first : (kernelScalar D r).fst=r.fst := by
    change (algebraMap ℂ (Unitization ℂ (nonUnitalKernel (coneEnd D))) r.fst+0).fst=r.fst
    rw [add_zero]
    rfl
  have second : (kernelScalar D r).snd=0 := by
    change (algebraMap ℂ (Unitization ℂ (nonUnitalKernel (coneEnd D))) r.fst+0).snd=0
    rw [add_zero]
    rfl
  have z : kernelCircle D (0 : nonUnitalKernel (coneEnd D)) (intervalToCircle t)=0 := by
    rw [kernelCircle_apply]
    exact map_zero banachUnitizationInclusion
  rw [first,second,z,add_zero]

omit [CompleteSpace D] in
theorem coneEval_eq (s : Unitization ℂ (PathCone D)) :
    coneEvalStar D s=banachUnitizationEquiv (pathMap D s 0) := by
  have first : (coneEvalStar D s).fst=s.fst := unitizationMap_fst _ _
  have second : (coneEvalStar D s).snd=coneEnd D s.snd := unitizationMap_snd _ _
  apply Unitization.ext
  · rw [first]
    change s.fst=s.fst+0
    exact (add_zero _).symm
  · rw [second]
    change s.snd.val 0=0+s.snd.val 0
    exact (zero_add _).symm

def loopForm (a : HermitianFormData (Unitization ℂ (nonUnitalKernel (coneEnd D))) ι) :
    HermitianFormData C(LoopCircle,BanachUnitization D) ι :=
  a.map (NonUnitalStarRingHom.ofClass (loopMap D))

omit [CompleteSpace D] in
theorem loopForm_scalar (a : HermitianFormData (Unitization ℂ (nonUnitalKernel (coneEnd D))) ι) :
    (circleConstantForm (loopForm D a)).map (scalarPath D)=circleConstantForm (loopForm D a) ∧
      (circlePulledForm (loopForm D a)).map (scalarPath D)=circleConstantForm (loopForm D a) := by
  have value (r : Unitization ℂ (nonUnitalKernel (coneEnd D))) (z : LoopCircle) :
      scalarStar D (loopMap D r z)=loopMap D r 0 := by
    rw [scalar_loopMap,loopMap_zero]
  constructor
  · apply HermitianFormData.ext' <;> ext i j t <;> exact value _ _
  · apply HermitianFormData.ext' <;> ext i j t <;> exact value _ _

omit [CompleteSpace D] in
theorem loopForm_base (a : HermitianFormData (Unitization ℂ (nonUnitalKernel (coneEnd D))) ι) (i j : ι) :
    banachUnitizationSnd ((circleBaseForm (loopForm D a)).projection i j)=0 := by
  have e : (circleBaseForm (loopForm D a)).projection i j=
      algebraMap ℂ (BanachUnitization D) (a.projection i j).fst := loopMap_zero D _
  rw [e]
  exact ideal_scalar D _

omit [CompleteSpace D] in
theorem transport_gauge (l : HermitianFormData C(LoopCircle,BanachUnitization D) ι)
    (hbase : (circleConstantForm l).map (scalarPath D)=circleConstantForm l)
    (hpull : (circlePulledForm l).map (scalarPath D)=circleConstantForm l)
    (T : CircleFormTransport l)
    (hT : T.iso.forward.map (scalarPath D)=(circleConstantForm l).projection) :
    ∃ M : (circlePulledForm l).Isometry (circleConstantForm l),
      M.forward.map (scalarPath D)=(circleConstantForm l).projection ∧
      M.backward.map (scalarPath D)=(circleConstantForm l).projection ∧
      M.forward.map (torusEvaluation (1:I))=(circleBaseForm l).projection ∧
      M.backward.map (torusEvaluation (1:I))=(circleBaseForm l).projection ∧
      M.forward.map (torusEvaluation (0:I))=T.endpoint.forward := by
  let p := (circleBaseForm l).projection
  let P := (circleConstantForm l).projection
  let U := T.endpoint
  let M : (circlePulledForm l).Isometry (circleConstantForm l) :=
    T.iso.symm.trans (U.map (constantStar I (BanachUnitization D)))
  have Uf : U.forward=T.iso.forward.map (torusEvaluation (1:I)) := T.endpoint_forward
  have Ub : U.backward=T.iso.backward.map (torusEvaluation (1:I)) := T.endpoint_backward
  have mul (X Y : Matrix ι ι C(I,BanachUnitization D)) :
      (X*Y).map (scalarPath D)=X.map (scalarPath D)*Y.map (scalarPath D) := Matrix.map_mul
  have Pσ : P.map (scalarPath D)=P := congrArg HermitianFormData.projection hbase
  have Qσ : (circlePulledForm l).projection.map (scalarPath D)=P :=
    congrArg HermitianFormData.projection hpull
  have PP : P*P=P := (circleConstantForm l).projection_sq
  have back : T.iso.backward.map (scalarPath D)=P := by
    have corner := congrArg (fun X => X.map (scalarPath D)) T.iso.backward_corner
    change (P*T.iso.backward*(circlePulledForm l).projection).map (scalarPath D)=_ at corner
    rw [mul,mul,Pσ,Qσ] at corner
    have inverse := congrArg (fun X => X.map (scalarPath D)) T.iso.backward_forward
    change (T.iso.backward*T.iso.forward).map (scalarPath D)=P.map (scalarPath D) at inverse
    rw [mul,hT,Pσ] at inverse
    change T.iso.backward.map (scalarPath D)*P=P at inverse
    rw [← corner,Matrix.mul_assoc,inverse,PP]
  have p1 : P.map (torusEvaluation (1:I))=p := congrArg HermitianFormData.projection (circleConstant_eval l 1)
  have swapc (X : Matrix ι ι (BanachUnitization D)) :
      (X.map (constantStar I (BanachUnitization D))).map (scalarPath D)=
        (X.map (scalarStar D)).map (constantStar I (BanachUnitization D)) := by
    ext i j t
    rfl
  have swape (X : Matrix ι ι C(I,BanachUnitization D)) :
      (X.map (torusEvaluation (1:I))).map (scalarStar D)=
        (X.map (scalarPath D)).map (torusEvaluation (1:I)) := by
    ext i j
    rfl
  have Uσf : U.forward.map (scalarStar D)=p := by rw [Uf,swape,hT,p1]
  have Uσb : U.backward.map (scalarStar D)=p := by rw [Ub,swape,back,p1]
  have pc : p.map (constantStar I (BanachUnitization D))=P := rfl
  have Mf : M.forward=U.forward.map (constantStar I (BanachUnitization D))*T.iso.backward := rfl
  have Mb : M.backward=T.iso.forward*U.backward.map (constantStar I (BanachUnitization D)) := rfl
  have mul1 (X Y : Matrix ι ι C(I,BanachUnitization D)) (t : I) :
      (X*Y).map (torusEvaluation t)=X.map (torusEvaluation t)*Y.map (torusEvaluation t) := Matrix.map_mul
  have cev (X : Matrix ι ι (BanachUnitization D)) (t : I) :
      (X.map (constantStar I (BanachUnitization D))).map (torusEvaluation t)=X := by
    ext i j
    rfl
  refine ⟨M,?_,?_,?_,?_,?_⟩
  · rw [Mf,mul,swapc,Uσf,back,pc]
    exact PP
  · rw [Mb,mul,swapc,Uσb,hT,pc]
    exact PP
  · rw [Mf,mul1,cev,← Ub]
    exact U.forward_backward
  · rw [Mb,mul1,cev,← Uf]
    exact U.forward_backward
  · rw [Mf,mul1,cev,T.initialBackward]
    exact U.forward_projection

omit [CompleteSpace D] [Fintype ι] in
theorem lift_matrix (p : Matrix ι ι (BanachUnitization D))
    (pscalar : ∀ i j, banachUnitizationSnd (p i j)=0)
    (X : Matrix ι ι C(I,BanachUnitization D)) (h1 : X.map (torusEvaluation (1:I))=p)
    (hσ : X.map (scalarPath D)=p.map (constantStar I (BanachUnitization D))) :
    ∃ F : Matrix ι ι (Unitization ℂ (PathCone D)), ∀ i j, pathMap D (F i j)=X i j := by
  have entry (i j : ι) : ∃ s : Unitization ℂ (PathCone D), pathMap D s=X i j := by
    have v1 : X i j 1=p i j := congrFun (congrFun h1 i) j
    refine ⟨pathLift D (X i j) (by rw [v1]; exact pscalar i j),pathMap_pathLift D _ _ (fun t => ?_)⟩
    have value (u : I) : scalarStar D (X i j u)=p i j :=
      congrArg (fun f : C(I,BanachUnitization D) => f u) (congrFun (congrFun hσ i) j)
    have c : banachScalarProjection (scalarStar D (X i j t))=
        banachScalarProjection (scalarStar D (X i j 1)) :=
      congrArg banachScalarProjection ((value t).trans (value 1).symm)
    exact c
  choose F hF using entry
  exact ⟨Matrix.of F,hF⟩

omit [CompleteSpace D] in
theorem cone_lift (a : HermitianFormData (Unitization ℂ (nonUnitalKernel (coneEnd D))) ι)
    (M : (circlePulledForm (loopForm D a)).Isometry (circleConstantForm (loopForm D a)))
    (F G : Matrix ι ι (Unitization ℂ (PathCone D)))
    (hF : ∀ i j, pathMap D (F i j)=M.forward i j) (hG : ∀ i j, pathMap D (G i j)=M.backward i j) :
    ∃ W : (a.map (coneInclusionStar D)).Isometry
        ((a.map (NonUnitalStarRingHom.ofClass (kernelScalar D))).map (coneInclusionStar D)),
      W.forward=F := by
  let g : Unitization ℂ (PathCone D) →⋆ₙ+* C(I,BanachUnitization D) :=
    NonUnitalStarRingHom.ofClass (pathMap D)
  have source : (a.map (coneInclusionStar D)).map g=circlePulledForm (loopForm D a) := by
    have value (r : Unitization ℂ (nonUnitalKernel (coneEnd D))) :
        pathMap D (coneInclusionStar D r)=circleInterval (loopMap D r) :=
      ContinuousMap.ext (fun t => pathMap_inclusion D r t)
    apply HermitianFormData.ext' <;> ext i j : 1 <;> exact value _
  have target : ((a.map (NonUnitalStarRingHom.ofClass (kernelScalar D))).map (coneInclusionStar D)).map g=
      circleConstantForm (loopForm D a) := by
    have value (r : Unitization ℂ (nonUnitalKernel (coneEnd D))) :
        pathMap D (coneInclusionStar D (kernelScalar D r))=ContinuousMap.const I (loopMap D r 0) :=
      ContinuousMap.ext (fun t => (pathMap_scalar D r t).trans (loopMap_zero D r).symm)
    apply HermitianFormData.ext' <;> ext i j : 1 <;> exact value _
  let M' := M.castForms source.symm target.symm
  exact ⟨HermitianFormData.Isometry.ofInjective g (pathMap_injective D) _ _ M' F G (by
      rw [HermitianFormData.Isometry.castForms_forward]
      ext i j : 1
      exact hF i j) (by
      rw [HermitianFormData.Isometry.castForms_backward]
      ext i j : 1
      exact hG i j),rfl⟩

def unitizationStarRing : BanachUnitization D →⋆ₙ+* Unitization ℂ D :=
  NonUnitalStarRingHom.ofClass (banachUnitizationEquiv (A:=D))

omit [CompleteSpace D] in
theorem endpoint_form (a : HermitianFormData (Unitization ℂ (nonUnitalKernel (coneEnd D))) ι) :
    (circleBaseForm (loopForm D a)).map (unitizationStarRing D)=(a.map (coneInclusionStar D)).map (coneEvalStar D) := by
  have value (r : Unitization ℂ (nonUnitalKernel (coneEnd D))) :
      unitizationStarRing D (loopMap D r 0)=coneEvalStar D (coneInclusionStar D r) := by
    rw [coneEval_eq]
    exact congrArg (unitizationStarRing D) (pathMap_inclusion D r 0).symm
  apply HermitianFormData.ext' <;> ext i j : 1 <;> exact value _

def coneEndpoint (a : HermitianFormData (Unitization ℂ (nonUnitalKernel (coneEnd D))) ι)
    (T : CircleFormTransport (loopForm D a)) :
    ((a.map (coneInclusionStar D)).map (coneEvalStar D)).Isometry
      ((a.map (coneInclusionStar D)).map (coneEvalStar D)) :=
  (T.endpoint.map (unitizationStarRing D)).castForms (endpoint_form D a) (endpoint_form D a)

theorem coneEndpoint_class (a : HermitianFormData (Unitization ℂ (nonUnitalKernel (coneEnd D))) ι)
    (T : CircleFormTransport (loopForm D a))
    (HE : ProjectiveHomUniqueHalf (C:=RingFree (BanachUnitization D)))
    (HE' : ProjectiveHomUniqueHalf (C:=RingFree C(I,BanachUnitization D)))
    (HT : ProjectiveHomUniqueHalf (C:=RingFree (Unitization ℂ D))) :
    hermitianTorusClass ((a.map (coneInclusionStar D)).map (coneEvalStar D)) (coneEndpoint D a T) HT=
      ringLMap (unitizationStarRing D) 1 (actualCircleMonodromy HE (loopForm D a)) := by
  unfold coneEndpoint
  rw [← hermitianTorusClass_cast (T.endpoint.map (unitizationStarRing D)) (endpoint_form D a) HT]
  rw [← hermitianTorus_map (circleBaseForm (loopForm D a)) T.endpoint (unitizationStarRing D) HE HT]
  rw [actualCircleMonodromy_transport HE HE' T]
  rfl

theorem exists_coneTransport (a : HermitianFormData (Unitization ℂ (nonUnitalKernel (coneEnd D))) ι) :
    ∃ (T : CircleFormTransport (loopForm D a))
      (W : (a.map (coneInclusionStar D)).Isometry
          ((a.map (NonUnitalStarRingHom.ofClass (kernelScalar D))).map (coneInclusionStar D))),
      W.forward.map (coneEvalStar D)=(coneEndpoint D a T).forward := by
  refine Exists.elim (normalized_transport D (loopForm D a) (loopForm_scalar D a).1 (loopForm_scalar D a).2)
    (fun T hT => ?_)
  refine Exists.elim (transport_gauge D (loopForm D a) (loopForm_scalar D a).1 (loopForm_scalar D a).2 T hT)
    (fun M hM => ?_)
  refine Exists.elim (lift_matrix D _ (loopForm_base D a) M.forward hM.2.2.1 hM.1) (fun F hF => ?_)
  refine Exists.elim (lift_matrix D _ (loopForm_base D a) M.backward hM.2.2.2.1 hM.2.1) (fun G hG => ?_)
  refine Exists.elim (cone_lift D a M F G hF hG) (fun W hW => ?_)
  refine ⟨T,W,?_⟩
  unfold coneEndpoint
  rw [HermitianFormData.Isometry.castForms_forward,hW]
  ext i j : 1
  change coneEvalStar D (F i j)=unitizationStarRing D (T.endpoint.forward i j)
  rw [coneEval_eq,hF i j]
  exact congrArg (unitizationStarRing D) (congrFun (congrFun hM.2.2.2.2 i) j)

end Novikov.Banach
