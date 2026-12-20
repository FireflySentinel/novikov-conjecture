module

public import Novikov.LFormationCircleSuspension
public import Novikov.LFormationCircleWittNaturality
public import Novikov.LFormationFreeRepresentation
public import Novikov.LFormationMatrixTorusClass
public import Novikov.C0Postcomposition

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents
open scoped Classical ZeroAtInfty TensorProduct unitInterval

namespace Novikov.BottIndex

open Novikov.LTheory

section LoopNaturality

open Novikov.BottPeriodicity

variable {R S : Type}
  [NormedRing R] [NormedAlgebra ℂ R] [StarRing R] [StarModule ℂ R] [ContinuousStar R]
  [NormedRing S] [NormedAlgebra ℂ S] [StarRing S] [StarModule ℂ S] [ContinuousStar S]

def basedLoopMap (f : R →⋆ₐ[ℂ] S) (hf : Continuous f) : BasedLoop R →⋆ₙₐ[ℂ] BasedLoop S where
  toFun a := ⟨ContinuousMap.compStarAlgHom LoopCircle f hf a.val, by
    change f (a.val 0) = 0
    rw [show a.val 0 = 0 from a.property, map_zero]⟩
  map_zero' := Subtype.ext (map_zero (ContinuousMap.compStarAlgHom LoopCircle f hf))
  map_add' a b := Subtype.ext (map_add (ContinuousMap.compStarAlgHom LoopCircle f hf) a.val b.val)
  map_mul' a b := Subtype.ext (map_mul (ContinuousMap.compStarAlgHom LoopCircle f hf) a.val b.val)
  map_smul' r a := Subtype.ext (map_smul (ContinuousMap.compStarAlgHom LoopCircle f hf) r a.val)
  map_star' a := Subtype.ext (map_star (ContinuousMap.compStarAlgHom LoopCircle f hf) a.val)

theorem basedLoopWittEquiv_natural (f : R →⋆ₐ[ℂ] S) (hf : Continuous f)
    (x : ReducedRationalWitt (BasedLoop R)) :
    (basedLoopWittEquiv S (reducedRationalWittMap (A:=BasedLoop R) (B:=BasedLoop S) (basedLoopMap f hf) x)).val =
      RationalWitt.map (functionStarMap LoopCircle (NonUnitalStarRingHom.ofClass f) hf)
        (basedLoopWittEquiv R x).val :=
  kernelWittMap_natural (evaluateLoopBasepoint R) (evaluateLoopBasepoint S)
    (ContinuousMap.compStarAlgHom LoopCircle f hf) (basedLoopMap f hf) (fun _ => rfl) x

def basedLoopSuspensionWittEquiv (R : Type) [NormedRing R] [NormedAlgebra ℂ R] [StarRing R]
    [StarModule ℂ R] [ContinuousStar R] : ReducedRationalWitt (BasedLoop R) ≃+ ReducedRationalWitt C₀(ℝ,R) :=
  reducedRationalWittEquiv (A:=BasedLoop R) (B:=C₀(ℝ,R)) (basedLoopSuspensionAlgEquiv R)

theorem basedLoopSuspensionWitt_natural (f : R →⋆ₐ[ℂ] S) (hf : Continuous f)
    (x : ReducedRationalWitt (BasedLoop R)) :
    basedLoopSuspensionWittEquiv S
      (reducedRationalWittMap (A:=BasedLoop R) (B:=BasedLoop S) (basedLoopMap f hf) x) =
      reducedRationalWittMap (A:=C₀(ℝ,R)) (B:=C₀(ℝ,S))
        (Novikov.KK.postcomposeC0 f.toNonUnitalStarAlgHom hf)
        (basedLoopSuspensionWittEquiv R x) := by
  let e : BasedLoop R →⋆ₙₐ[ℂ] C₀(ℝ,R) :=
    NonUnitalStarAlgHom.ofClass (basedLoopSuspensionAlgEquiv R)
  let e' : BasedLoop S →⋆ₙₐ[ℂ] C₀(ℝ,S) :=
    NonUnitalStarAlgHom.ofClass (basedLoopSuspensionAlgEquiv S)
  let i : BasedLoop R →⋆ₙₐ[ℂ] BasedLoop S := basedLoopMap f hf
  let j : C₀(ℝ,R) →⋆ₙₐ[ℂ] C₀(ℝ,S) :=
    Novikov.KK.postcomposeC0 (T:=ℝ) (E:=R) (D:=S) f.toNonUnitalStarAlgHom hf
  have h : e'.comp i=j.comp e := by
    apply NonUnitalStarAlgHom.ext
    intro a
    apply ZeroAtInftyContinuousMap.ext
    intro t
    rfl
  have hW := congrArg
    (fun k : BasedLoop R →⋆ₙₐ[ℂ] C₀(ℝ,S) =>
      reducedRationalWittMap (A:=BasedLoop R) (B:=C₀(ℝ,S)) k) h
  have h₁ := reducedRationalWittMap_comp (A:=BasedLoop R) (B:=BasedLoop S) (D:=C₀(ℝ,S)) i e'
  have h₂ := reducedRationalWittMap_comp (A:=BasedLoop R) (B:=C₀(ℝ,R)) (D:=C₀(ℝ,S)) e j
  have hmap := h₁.symm.trans (hW.trans h₂)
  exact congrArg (fun k : ReducedRationalWitt (BasedLoop R) →+ ReducedRationalWitt C₀(ℝ,S) => k x) hmap

theorem reducedLoopSuspensionEquiv_compute (R : Type) [NormedRing R] [NormedAlgebra ℂ R] [StarRing R]
    [StarModule ℂ R] [ContinuousStar R] (x : ReducedRationalWitt (BasedLoop R)) :
    reducedLoopSuspensionEquiv R (basedLoopWittEquiv R x) =
      basedLoopSuspensionWittEquiv R x := by
  change basedLoopSuspensionWittEquiv R ((basedLoopWittEquiv R).symm (basedLoopWittEquiv R x))=_
  rw [AddEquiv.symm_apply_apply]

end LoopNaturality

end Novikov.BottIndex

namespace Novikov

open BottIndex BottPeriodicity ProjectiveLFunctor AdditiveAdjoint LTheory

section UnitalCircle

variable (R : Type) [Ring R] [Algebra ℂ R]

local instance monodromySingleObjLinear : CategoryTheory.Linear ℂ (SingleObj R) where
  homModule _ _ := inferInstanceAs (Module ℂ R)
  smul_comp _ _ _ c f g := mul_smul_comm c (g : R) (f : R)
  comp_smul _ _ _ f c g := smul_mul_assoc c (g : R) (f : R)

theorem circleUniqueHalf : ProjectiveHomUniqueHalf (C:=RingFree R) :=
  karoubiComplexUniqueHalf (C:=RingFree R)

end UnitalCircle

section RationalMonodromy

variable (R : Type) [NormedRing R] [NormedAlgebra ℂ R] [CompleteSpace R]
    [StarRing R] [StarModule ℂ R] [ContinuousStar R]

local instance monodromyRealAlgebra : NormedAlgebra ℝ R := NormedAlgebra.restrictScalars ℝ ℂ R
local instance monodromyRealStar : StarModule ℝ R := ⟨fun r a => by
  change star ((r:ℂ) • a) = (↑(star r):ℂ) • star a
  simp⟩

def reducedLoopMonodromy : ReducedLoopWitt R →+ rationalProjectiveRingL R 1 where
  toFun w := rationalCircleWittMonodromy (circleUniqueHalf R)
    (circleUniqueHalf C(I,R)) w.val
  map_zero' := map_zero _
  map_add' a b := map_add _ a.val b.val

theorem reducedLoopMonodromy_surjective : Function.Surjective (reducedLoopMonodromy R) := by
  have hd (x : RingL R 1) :
      ∃ w : Witt C(LoopCircle,R), Witt.map (evaluationStar LoopCircle R 0) w=0 ∧
        circleWittMonodromy (circleUniqueHalf R) (circleUniqueHalf C(I,R)) w=2•x := by
    let q := QuotientAddGroup.mk' (symmetricLRelations (ringAdjoint R) 1)
    obtain ⟨z,rfl⟩ := QuotientAddGroup.mk'_surjective (symmetricLRelations (ringAdjoint R) 1) x
    change ∃ w : Witt C(LoopCircle,R), Witt.map (evaluationStar LoopCircle R 0) w=0 ∧
      circleWittMonodromy (circleUniqueHalf R) (circleUniqueHalf C(I,R)) w=2•q z
    induction z using FreeAbelianGroup.induction_on with
    | zero => exact ⟨0,map_zero _,by simp only [map_zero,nsmul_zero]⟩
    | of a =>
      obtain ⟨P,b,hb⟩ := ringL_one_generator_free_double a
      obtain ⟨w,hw,hm⟩ := matrixClutch_monodromy_free b (circleUniqueHalf R) (circleUniqueHalf C(I,R))
      exact ⟨w,hw,hm.trans hb⟩
    | neg a ha =>
      obtain ⟨w,hw,hm⟩ := ha
      exact ⟨-w,by rw [map_neg,hw,neg_zero],by rw [map_neg,map_neg,hm,smul_neg]⟩
    | add a b ha hb =>
      obtain ⟨u,hu,hm⟩ := ha
      obtain ⟨v,hv,hn⟩ := hb
      exact ⟨u+v,by rw [map_add,hu,hv,add_zero],by rw [map_add,map_add,hm,hn,nsmul_add]⟩
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul r a =>
    obtain ⟨w,hw,hm⟩ := hd a
    refine ⟨⟨(r/2)⊗ₜ[ℤ]w,?_⟩,?_⟩
    · change RationalWitt.map (evaluationStar LoopCircle R 0) ((r/2)⊗ₜ[ℤ]w)=0
      rw [RationalWitt.map_tmul,hw,TensorProduct.tmul_zero]
    · change (r/2)⊗ₜ[ℤ](circleWittMonodromy (circleUniqueHalf R) (circleUniqueHalf C(I,R)) w)=r⊗ₜ[ℤ]a
      rw [hm,show (2:ℕ)•a=(2:ℤ)•a from (natCast_zsmul a 2).symm,← TensorProduct.smul_tmul]
      congr 1
      rw [zsmul_eq_mul]
      ring
  | add a b ha hb =>
    obtain ⟨u,hu⟩ := ha
    obtain ⟨v,hv⟩ := hb
    exact ⟨u+v,(map_add (reducedLoopMonodromy R) u v).trans (congrArg₂ (·+·) hu hv)⟩

def unitalSuspensionMonodromy : ReducedRationalWitt C₀(ℝ,R) →+ rationalProjectiveRingL R 1 :=
  (reducedLoopMonodromy R).comp (reducedLoopSuspensionEquiv R).symm.toAddMonoidHom

theorem unitalSuspensionMonodromy_compute (x : ReducedRationalWitt (BasedLoop R)) :
    unitalSuspensionMonodromy R (basedLoopSuspensionWittEquiv R x) =
      reducedLoopMonodromy R (basedLoopWittEquiv R x) := by
  rw [← reducedLoopSuspensionEquiv_compute R x]
  change reducedLoopMonodromy R ((reducedLoopSuspensionEquiv R).symm
    (reducedLoopSuspensionEquiv R (basedLoopWittEquiv R x)))=_
  rw [AddEquiv.symm_apply_apply]

variable {R} {S : Type} [NormedRing S] [NormedAlgebra ℂ S] [CompleteSpace S]
    [StarRing S] [StarModule ℂ S] [ContinuousStar S]

local instance monodromyRealAlgebraTarget : NormedAlgebra ℝ S := NormedAlgebra.restrictScalars ℝ ℂ S
local instance monodromyRealStarTarget : StarModule ℝ S := ⟨fun r a => by
  change star ((r:ℂ) • a) = (↑(star r):ℂ) • star a
  simp⟩

theorem rationalCircleMonodromy_natural (f : R →⋆ₐ[ℂ] S) (hf : Continuous f) :
    (rationalRingLMap (NonUnitalStarRingHom.ofClass f) 1).comp (rationalCircleWittMonodromy
      (circleUniqueHalf R) (circleUniqueHalf C(I,R))) =
    (rationalCircleWittMonodromy (circleUniqueHalf S) (circleUniqueHalf C(I,S))).comp
      (RationalWitt.map (functionStarMap LoopCircle (NonUnitalStarRingHom.ofClass f) hf)) := by
  apply TensorProduct.ext'
  intro q a
  change q⊗ₜ[ℤ]ringLMap (NonUnitalStarRingHom.ofClass f) 1
    (circleWittMonodromy (circleUniqueHalf R) (circleUniqueHalf C(I,R)) a)=
    q⊗ₜ[ℤ]circleWittMonodromy (circleUniqueHalf S) (circleUniqueHalf C(I,S))
      (Witt.map (functionStarMap LoopCircle (NonUnitalStarRingHom.ofClass f) hf) a)
  exact congrArg (fun z => q⊗ₜ[ℤ]z) (DFunLike.congr_fun (circleWittMonodromy_natural
    (NonUnitalStarRingHom.ofClass f) hf (circleUniqueHalf R) (circleUniqueHalf C(I,R))
    (circleUniqueHalf S) (circleUniqueHalf C(I,S))) a)

theorem unitalSuspensionMonodromy_natural (f : R →⋆ₐ[ℂ] S) (hf : Continuous f)
    (x : ReducedRationalWitt C₀(ℝ,R)) :
    unitalSuspensionMonodromy S (reducedRationalWittMap (Novikov.KK.postcomposeC0 f.toNonUnitalStarAlgHom hf) x)=
      rationalRingLMap (NonUnitalStarRingHom.ofClass f) 1 (unitalSuspensionMonodromy R x) := by
  obtain ⟨w,rfl⟩ := (basedLoopSuspensionWittEquiv R).surjective x
  let v : ReducedRationalWitt (BasedLoop S) :=
    reducedRationalWittMap (A:=BasedLoop R) (B:=BasedLoop S) (basedLoopMap f hf) w
  let j : C₀(ℝ,R) →⋆ₙₐ[ℂ] C₀(ℝ,S) :=
    Novikov.KK.postcomposeC0 (T:=ℝ) (E:=R) (D:=S) f.toNonUnitalStarAlgHom hf
  let g := NonUnitalStarRingHom.ofClass f
  let l := rationalRingLMap g 1
  let B := RationalWitt.map (functionStarMap LoopCircle g hf)
  let mR : RationalWitt C(LoopCircle,R) →ₗ[ℤ] rationalProjectiveRingL R 1 :=
    rationalCircleWittMonodromy (circleUniqueHalf R) (circleUniqueHalf C(I,R))
  let mS : RationalWitt C(LoopCircle,S) →ₗ[ℤ] rationalProjectiveRingL S 1 :=
    rationalCircleWittMonodromy (circleUniqueHalf S) (circleUniqueHalf C(I,S))
  let z := (basedLoopWittEquiv R w).val
  have hv : basedLoopSuspensionWittEquiv S v=
      reducedRationalWittMap j (basedLoopSuspensionWittEquiv R w) :=
    basedLoopSuspensionWitt_natural f hf w
  have hw : (basedLoopWittEquiv S v).val=B z := basedLoopWittEquiv_natural f hf w
  have hm : l (mR z)=mS (B z) :=
    congrArg (fun k : RationalWitt C(LoopCircle,R) →ₗ[ℤ] rationalProjectiveRingL S 1 => k z)
      (rationalCircleMonodromy_natural f hf)
  have h₁ : unitalSuspensionMonodromy S (reducedRationalWittMap j (basedLoopSuspensionWittEquiv R w))=
      unitalSuspensionMonodromy S (basedLoopSuspensionWittEquiv S v) :=
    congrArg (fun y : ReducedRationalWitt C₀(ℝ,S) => unitalSuspensionMonodromy S y) hv.symm
  have h₂ := unitalSuspensionMonodromy_compute S v
  have h₃ : reducedLoopMonodromy S (basedLoopWittEquiv S v)=mS (B z) :=
    congrArg (fun y : RationalWitt C(LoopCircle,S) => mS y) hw
  have h₄ : mS (B z)=l (reducedLoopMonodromy R (basedLoopWittEquiv R w)) := hm.symm
  have h₅ := congrArg (fun y : rationalProjectiveRingL R 1 => l y)
    (unitalSuspensionMonodromy_compute R w).symm
  exact Eq.trans h₁ (Eq.trans h₂ (Eq.trans h₃ (Eq.trans h₄ h₅)))

end RationalMonodromy

end Novikov
