module

public import Novikov.BanachUnitizationMaps
public import Novikov.LFormationCircleMonodromyMap
public import Novikov.C0Postcomposition
public import Novikov.SplitKernelWitt
public import Novikov.ScalarProjectiveLCoefficients
public import Novikov.ProjectiveProductCompatibility

@[expose] public section

noncomputable section

open WithLp
open scoped ZeroAtInfty

namespace Novikov

open BottPeriodicity LTheory KK ProjectiveLFunctor

local instance unitizedSuspensionModule (E : Type)
    [NonUnitalNormedRing E] [NormedSpace ℂ E] [IsScalarTower ℂ E E] [SMulCommClass ℂ E E] :
    Module ℂ C₀(ℝ,BanachUnitization E) := by
  letI : NormedAlgebra ℂ (BanachUnitization E) := WithLp.instUnitizationNormedAlgebra
  exact ZeroAtInftyContinuousMap.instModule

variable (A : Type) [NonUnitalNormedRing A] [NormedSpace ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A]
  [ContinuousStar A] [CompleteSpace A]

abbrev suspensionScalarProjection :=
  postcomposeC0 (T:=ℝ) (banachScalarProjection (A:=A)).toNonUnitalStarAlgHom continuous_banachScalarProjection

abbrev suspensionScalarSection :=
  postcomposeC0 (T:=ℝ) (banachScalarSection (A:=A)).toNonUnitalStarAlgHom continuous_banachScalarSection

abbrev suspensionUnitizationInclusion :=
  postcomposeC0 (T:=ℝ) (banachUnitizationInclusion (A:=A)) continuous_banachUnitizationInclusion

omit [CompleteSpace A] in
theorem suspensionScalarProjection_section :
    (suspensionScalarProjection A).comp (suspensionScalarSection A)=
      NonUnitalStarAlgHom.id ℂ C₀(ℝ,ℂ) := by
  apply NonUnitalStarAlgHom.ext
  intro x
  apply ZeroAtInftyContinuousMap.ext
  intro t
  exact banachScalarProjection_section (A:=A) (x t)

def suspensionUnitizationKernelEquiv :
    C₀(ℝ,A) ≃⋆ₐ[ℂ] nonUnitalKernel (suspensionScalarProjection A) where
  toFun a := ⟨suspensionUnitizationInclusion A a,
    ZeroAtInftyContinuousMap.ext fun _ => rfl⟩
  invFun a :=
    { toFun := fun t => (ofLp (a.val t)).snd
      continuous_toFun := continuous_banachUnitizationSnd.comp a.val.continuous
      zero_at_infty' := by
        have h := continuous_banachUnitizationSnd.tendsto (0 : BanachUnitization A)
        rw [map_zero] at h
        exact h.comp a.val.zero_at_infty' }
  left_inv a := ZeroAtInftyContinuousMap.ext fun _ => rfl
  right_inv a := by
    apply Subtype.ext
    apply ZeroAtInftyContinuousMap.ext
    intro t
    apply ofLp_injective 1
    apply Unitization.ext
    · change 0=(ofLp (a.val t)).fst
      exact (congrArg (fun x : C₀(ℝ,ℂ) => x t) a.property).symm
    · rfl
  map_add' _ _ := Subtype.ext (map_add (suspensionUnitizationInclusion A) _ _)
  map_mul' _ _ := Subtype.ext (map_mul (suspensionUnitizationInclusion A) _ _)
  map_smul' _ _ := Subtype.ext (map_smul (suspensionUnitizationInclusion A) _ _)
  map_star' a := Subtype.ext (map_star (suspensionUnitizationInclusion A) a)

omit [CompleteSpace A] in
theorem suspensionUnitizationKernel_factor :
    (nonUnitalKernelInclusion (suspensionScalarProjection A)).comp
      (NonUnitalStarAlgHom.ofClass (suspensionUnitizationKernelEquiv A))=
      suspensionUnitizationInclusion A := rfl

def suspensionUnitizationWittMap :
    ReducedRationalWitt C₀(ℝ,A) →+ ReducedRationalWitt C₀(ℝ,BanachUnitization A) :=
  reducedRationalWittMap (A:=C₀(ℝ,A)) (B:=C₀(ℝ,BanachUnitization A)) (suspensionUnitizationInclusion A)

omit [CompleteSpace A] in
theorem suspensionUnitizationWittMap_bijective_of_scalar_zero
    (hzero : Subsingleton (ReducedRationalWitt C₀(ℝ,ℂ))) :
    Function.Bijective (suspensionUnitizationWittMap A) := by
  let q := suspensionScalarProjection A
  let s := suspensionScalarSection A
  let e := reducedRationalWittEquiv (suspensionUnitizationKernelEquiv A)
  let k := reducedSplitKernelEquiv q s (suspensionScalarProjection_section A)
  let j := NonUnitalStarAlgHom.ofClass (suspensionUnitizationKernelEquiv A)
  have he : (reducedRationalWittMap (nonUnitalKernelInclusion q)).comp (reducedRationalWittMap j)=
      suspensionUnitizationWittMap A := by
    rw [← reducedRationalWittMap_comp]
    exact congrArg (fun g : C₀(ℝ,A) →⋆ₙₐ[ℂ] C₀(ℝ,BanachUnitization A) => reducedRationalWittMap g)
      (suspensionUnitizationKernel_factor A)
  have hmap (x : ReducedRationalWitt C₀(ℝ,A)) : (k (e x)).val=suspensionUnitizationWittMap A x :=
    DFunLike.congr_fun he x
  constructor
  · intro x y h
    apply e.injective
    apply k.injective
    exact Subtype.ext ((hmap x).trans (h.trans (hmap y).symm))
  · intro z
    have hz : reducedRationalWittMap q z=0 := @Subsingleton.elim _ hzero _ _
    let y : (reducedRationalWittMap q).ker := ⟨z,hz⟩
    obtain ⟨u,hu⟩ := k.surjective y
    obtain ⟨v,hv⟩ := e.surjective u
    refine ⟨v,?_⟩
    calc
      _ = (k (e v)).val := (hmap v).symm
      _ = (k u).val := congrArg (fun t => (k t).val) hv
      _ = y.val := congrArg Subtype.val hu
      _ = _ := rfl

def fullOddUnitizationEquiv :
    ReducedProjectiveRationalL A 1 ≃+ rationalProjectiveRingL (BanachUnitization A) 1 := by
  let e : ReducedProjectiveRationalL A 1 ≃+ rationalProjectiveRingL (Unitization ℂ A) 1 :=
    { toFun := Subtype.val
      invFun := fun x => ⟨x,@Subsingleton.elim _ (rationalScalarProjectiveL_odd_subsingleton 1 (by decide)) _ _⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  exact e.trans (rationalRingLEquiv (banachUnitizationEquiv (A:=A)).symm 1).toAddEquiv

omit [ContinuousStar A] [CompleteSpace A] in
theorem fullOddUnitizationEquiv_compute (x : ReducedProjectiveRationalL A 1) :
    fullOddUnitizationEquiv A x=
      rationalRingLMap (banachUnitizationEquiv (A:=A)).symm.toNonUnitalStarRingHom 1 x.val := rfl

variable {A} {B : Type} [NonUnitalNormedRing B] [NormedSpace ℂ B]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarRing B] [StarModule ℂ B]
  [ContinuousStar B] [CompleteSpace B]

omit [ContinuousStar A] [CompleteSpace A] [ContinuousStar B] [CompleteSpace B] in
theorem fullOddUnitizationEquiv_natural (f : A →⋆ₙₐ[ℂ] B) (x : ReducedProjectiveRationalL A 1) :
    fullOddUnitizationEquiv B (reducedProjectiveRationalLMap f 1 x)=
      rationalRingLMap (NonUnitalStarRingHom.ofClass (unitizedBanachStarMap f)) 1
        (fullOddUnitizationEquiv A x) := by
  rw [fullOddUnitizationEquiv_compute,fullOddUnitizationEquiv_compute]
  change rationalRingLMap (banachUnitizationEquiv (A:=B)).symm.toNonUnitalStarRingHom 1
      (rationalProjectiveRingLMap (Unitization.starMap f).toRingHom
        (map_star (Unitization.starMap f)) 1 x.val)=_
  let j := (banachUnitizationEquiv (A:=A)).symm.toNonUnitalStarRingHom
  let k := (banachUnitizationEquiv (A:=B)).symm.toNonUnitalStarRingHom
  let p := unitizationStarMap f
  let q := NonUnitalStarRingHom.ofClass (unitizedBanachStarMap f)
  have hp : rationalProjectiveRingLMap (Unitization.starMap f).toRingHom
      (map_star (Unitization.starMap f)) 1 x.val=rationalRingLMap p 1 x.val :=
    (DFunLike.congr_fun (rationalRingLMap_of_unital (Unitization.starMap f).toRingHom
      (map_star (Unitization.starMap f)) 1) x.val).symm
  calc
    _ = rationalRingLMap k 1 (rationalRingLMap p 1 x.val) := congrArg (rationalRingLMap k 1) hp
    _ = rationalRingLMap (k.comp p) 1 x.val := (DFunLike.congr_fun (rationalRingLMap_comp p k 1) x.val).symm
    _ = rationalRingLMap (q.comp j) 1 x.val :=
      congrArg (fun m => rationalRingLMap m 1 x.val) (unitizedBanachStarMap_square f)
    _ = _ := DFunLike.congr_fun (rationalRingLMap_comp j q 1) x.val

omit [CompleteSpace A] [CompleteSpace B] in
theorem suspensionUnitizationWittMap_natural (f : A →⋆ₙₐ[ℂ] B) (hf : Continuous f)
    (x : ReducedRationalWitt C₀(ℝ,A)) :
    suspensionUnitizationWittMap B (reducedRationalWittMap (postcomposeC0 f hf) x)=
      reducedRationalWittMap
        (postcomposeC0 (T:=ℝ) (unitizedBanachStarMap f).toNonUnitalStarAlgHom (continuous_unitizedBanachStarMap f hf))
        (suspensionUnitizationWittMap A x) := by
  have h : (suspensionUnitizationInclusion B).comp (postcomposeC0 (T:=ℝ) f hf)=
      (postcomposeC0 (unitizedBanachStarMap f).toNonUnitalStarAlgHom
        (continuous_unitizedBanachStarMap f hf)).comp (suspensionUnitizationInclusion A) := by
    apply NonUnitalStarAlgHom.ext
    intro a
    apply ZeroAtInftyContinuousMap.ext
    intro t
    exact (unitizedBanachStarMap_inclusion f (a t)).symm
  let p := postcomposeC0 (T:=ℝ) f hf
  let q := postcomposeC0 (T:=ℝ) (unitizedBanachStarMap f).toNonUnitalStarAlgHom
    (continuous_unitizedBanachStarMap f hf)
  let j := suspensionUnitizationInclusion A
  let k := suspensionUnitizationInclusion B
  calc
    _ = reducedRationalWittMap (k.comp p) x :=
      (DFunLike.congr_fun (reducedRationalWittMap_comp p k) x).symm
    _ = reducedRationalWittMap (q.comp j) x :=
      congrArg (fun m : C₀(ℝ,A) →⋆ₙₐ[ℂ] C₀(ℝ,BanachUnitization B) => reducedRationalWittMap m x) h
    _ = _ := DFunLike.congr_fun (reducedRationalWittMap_comp j q) x

section Monodromy

variable (A)

def reducedSuspensionMonodromy : ReducedRationalWitt C₀(ℝ,A) →+ ReducedProjectiveRationalL A 1 :=
  (fullOddUnitizationEquiv A).symm.toAddMonoidHom.comp
    ((unitalSuspensionMonodromy (BanachUnitization A)).comp (suspensionUnitizationWittMap A))

theorem reducedSuspensionMonodromy_compute (x : ReducedRationalWitt C₀(ℝ,A)) :
    fullOddUnitizationEquiv A (reducedSuspensionMonodromy A x)=
      unitalSuspensionMonodromy (BanachUnitization A) (suspensionUnitizationWittMap A x) :=
  (fullOddUnitizationEquiv A).apply_symm_apply _

variable {A}

theorem reducedSuspensionMonodromy_natural (f : A →⋆ₙₐ[ℂ] B) (hf : Continuous f)
    (x : ReducedRationalWitt C₀(ℝ,A)) :
    reducedSuspensionMonodromy B (reducedRationalWittMap (postcomposeC0 f hf) x)=
      reducedProjectiveRationalLMap f 1 (reducedSuspensionMonodromy A x) := by
  apply (fullOddUnitizationEquiv B).injective
  let F := unitizedBanachStarMap f
  let hF := continuous_unitizedBanachStarMap f hf
  let p := postcomposeC0 (T:=ℝ) F.toNonUnitalStarAlgHom hF
  let q := rationalRingLMap (NonUnitalStarRingHom.ofClass F) 1
  let u := suspensionUnitizationWittMap A x
  let v := reducedSuspensionMonodromy A x
  let mA := unitalSuspensionMonodromy (BanachUnitization A)
  let mB := unitalSuspensionMonodromy (BanachUnitization B)
  let y := reducedRationalWittMap (postcomposeC0 f hf) x
  have h₁ := reducedSuspensionMonodromy_compute B y
  have h₂ : mB (suspensionUnitizationWittMap B y)=mB (reducedRationalWittMap p u) :=
    congrArg mB (suspensionUnitizationWittMap_natural f hf x)
  have h₃ : mB (reducedRationalWittMap p u)=q (mA u) :=
    unitalSuspensionMonodromy_natural (R:=BanachUnitization A) (S:=BanachUnitization B) F hF u
  have h₄ : q (mA u)=q (fullOddUnitizationEquiv A v) :=
    congrArg q (reducedSuspensionMonodromy_compute A x).symm
  exact h₁.trans (h₂.trans (h₃.trans (h₄.trans (fullOddUnitizationEquiv_natural f v).symm)))

end Monodromy

end Novikov
