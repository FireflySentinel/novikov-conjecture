module

public import Novikov.BottSmashFlip
public import Novikov.KKSplitWitt

@[expose] public section

noncomputable section

open Set Topology
open scoped Classical TensorProduct

namespace Novikov.BottIndex

set_option backward.isDefEq.respectTransparency false

section Split

variable {A D : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D]

theorem kernelUnitization_split_injective (p : A →⋆ₐ[ℂ] D) (s : D →⋆ₐ[ℂ] A)
    (hs : p.comp s=StarAlgHom.id ℂ D) :
    Function.Injective (fun x : ReducedRationalWitt (LTheory.kernelAlgebra p) =>
      RationalWitt.map (LTheory.kernelUnitizationMap p) x.val) := by
  let p' : A →⋆ₙₐ[ℂ] D := NonUnitalStarAlgHom.ofClass p
  let s' : D →⋆ₙₐ[ℂ] A := NonUnitalStarAlgHom.ofClass s
  have hs' : p'.comp s'=NonUnitalStarAlgHom.id ℂ D := by
    ext a
    exact DFunLike.congr_fun hs a
  let i := LTheory.nonUnitalKernelInclusion p'
  have hi := LTheory.SplitWitt.reduced_split_kernel_injective p' s' hs'
  have hcomp : ((LTheory.firstStar A ℂ).comp (LTheory.unitizationProductEquiv A).toNonUnitalStarRingHom).comp
        (unitizationStarMap i) = LTheory.kernelUnitizationMap p := by
    ext a
    change algebraMap ℂ A (unitizationStarMap i a).fst+(unitizationStarMap i a).snd=
      algebraMap ℂ A a.fst+a.snd.val
    rw [LTheory.SplitWitt.unitizationMap_fst,LTheory.SplitWitt.unitizationMap_snd]
    rfl
  intro x y hxy
  apply hi
  apply (LTheory.unitizationReducedEquiv (R:=A)).injective
  change RationalWitt.map (LTheory.firstStar A ℂ)
      (RationalWitt.map (LTheory.unitizationProductEquiv A).toNonUnitalStarRingHom
        (RationalWitt.map (unitizationStarMap i) x.val))=
      RationalWitt.map (LTheory.firstStar A ℂ)
      (RationalWitt.map (LTheory.unitizationProductEquiv A).toNonUnitalStarRingHom
        (RationalWitt.map (unitizationStarMap i) y.val))
  rw [← LinearMap.comp_apply,← RationalWitt.map_comp,← LinearMap.comp_apply,← RationalWitt.map_comp,hcomp]
  rw [← LinearMap.comp_apply,← RationalWitt.map_comp,← LinearMap.comp_apply,← RationalWitt.map_comp,hcomp]
  exact hxy

end Split

section Wedge

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R]

def wedgeFirstRestriction : C(SphereWedge,R) →⋆ₐ[ℂ] C(Cut.Sphere,R) where
  toFun a := ⟨fun z => a (wedgeFirst z),a.continuous.comp wedgeFirst_continuous⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

def wedgeSecondRestriction : C(SphereWedge,R) →⋆ₐ[ℂ] C(Cut.Sphere,R) where
  toFun a := ⟨fun z => a (wedgeSecond z),a.continuous.comp wedgeSecond_continuous⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

def wedgeFirstSection : C(Cut.Sphere,R) →⋆ₐ[ℂ] C(SphereWedge,R) where
  toFun a := ⟨fun z => a z.val.1,a.continuous.comp (continuous_fst.comp continuous_subtype_val)⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℂ R] [StarModule ℝ R] in
theorem wedgeFirstRestriction_section : (wedgeFirstRestriction (R:=R)).comp wedgeFirstSection=
    StarAlgHom.id ℂ C(Cut.Sphere,R) := by ext a z; rfl

def sphereEvalAlg : C(Cut.Sphere,R) →⋆ₐ[ℂ] R where
  toFun a := a OnePoint.infty
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

def sphereConstAlg : R →⋆ₐ[ℂ] C(Cut.Sphere,R) where
  toFun a := ContinuousMap.const _ a
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℂ R] [StarModule ℝ R] in
theorem sphereEvalAlg_section : (sphereEvalAlg (R:=R)).comp sphereConstAlg=StarAlgHom.id ℂ R := by ext a; rfl

abbrev WedgeFirstIdeal := LTheory.kernelAlgebra (wedgeFirstRestriction (R:=R))
abbrev SphereEvalIdeal := LTheory.kernelAlgebra (sphereEvalAlg (R:=R))

def wedgeIdealToSphere (a : WedgeFirstIdeal (R:=R)) : SphereEvalIdeal (R:=R) :=
  ⟨wedgeSecondRestriction a.val,by
    have h := congrArg (fun c : C(Cut.Sphere,R) => c OnePoint.infty) a.property
    exact h⟩

def sphereIdealToWedge (a : SphereEvalIdeal (R:=R)) : WedgeFirstIdeal (R:=R) :=
  ⟨⟨fun z => a.val z.val.2,a.val.continuous.comp (continuous_snd.comp continuous_subtype_val)⟩,by
    ext z
    exact a.property⟩

def wedgeIdealEquiv : WedgeFirstIdeal (R:=R) ≃⋆ₐ[ℂ] SphereEvalIdeal (R:=R) where
  toFun := wedgeIdealToSphere
  invFun := sphereIdealToWedge
  left_inv a := by
    apply Subtype.ext
    ext z
    rcases z with ⟨⟨x,y⟩,h⟩
    rcases h with h|h
    · change x=OnePoint.infty at h
      subst x
      rfl
    · change y=OnePoint.infty at h
      subst y
      change a.val (wedgeSecond OnePoint.infty)=a.val (wedgeFirst x)
      rw [show wedgeSecond OnePoint.infty=wedgeFirst OnePoint.infty from rfl]
      have h₁ := congrArg (fun c : C(Cut.Sphere,R) => c OnePoint.infty) a.property
      have h₂ := congrArg (fun c : C(Cut.Sphere,R) => c x) a.property
      exact h₁.trans h₂.symm
  right_inv a := by ext; rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

def wedgeUnitMap : Unitization ℂ (WedgeFirstIdeal (R:=R)) →⋆ₙ+* Unitization ℂ (SphereEvalIdeal (R:=R)) where
  toFun a := ⟨a.fst,wedgeIdealToSphere a.snd⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

def sphereUnitMap : Unitization ℂ (SphereEvalIdeal (R:=R)) →⋆ₙ+* Unitization ℂ (WedgeFirstIdeal (R:=R)) where
  toFun a := ⟨a.fst,sphereIdealToWedge a.snd⟩
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℂ R] [StarModule ℝ R] in
theorem wedgeUnitMap_left_inverse :
    (sphereUnitMap (R:=R)).comp (wedgeUnitMap (R:=R))=NonUnitalStarRingHom.id _ := by
  apply NonUnitalStarRingHom.ext
  intro a
  apply Unitization.ext
  · rfl
  · exact (wedgeIdealEquiv (R:=R)).left_inv a.snd

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℂ R] [StarModule ℝ R] in
theorem wedgeUnitMap_augmentation :
    (augmentation (SphereEvalIdeal (R:=R))).comp (wedgeUnitMap (R:=R))=augmentation (WedgeFirstIdeal (R:=R)) := by
  ext a
  rfl

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] in
theorem wedgeSecond_kernel_factor :
    (NonUnitalStarRingHom.ofClass (wedgeSecondRestriction (R:=R))).comp
      (LTheory.kernelUnitizationMap (wedgeFirstRestriction (R:=R)))=
      (LTheory.kernelUnitizationMap (sphereEvalAlg (R:=R))).comp
        (wedgeUnitMap (R:=R)) := by
  ext a z
  rfl

private def mapKernel {V W T : Type*} [AddCommGroup V] [AddCommGroup W] [AddCommGroup T]
    (f : V →ₗ[ℤ] W) (p : V →ₗ[ℤ] T) (q : W →ₗ[ℤ] T) (h : q.comp f=p)
    (y : LinearMap.ker p) : LinearMap.ker q :=
  ⟨f y.val, by
    apply LinearMap.mem_ker.mpr
    rw [← LinearMap.comp_apply, h]
    exact LinearMap.mem_ker.mp y.property⟩

private abbrev WedgeUnit := Unitization ℂ (WedgeFirstIdeal (R:=R))
private abbrev SphereUnit := Unitization ℂ (SphereEvalIdeal (R:=R))

omit [CompleteSpace R] in
private def wedgeWitt : RationalWitt (WedgeUnit (R:=R)) →ₗ[ℤ] RationalWitt (SphereUnit (R:=R)) :=
  RationalWitt.map (R:=WedgeUnit (R:=R)) (S:=SphereUnit (R:=R)) (wedgeUnitMap (R:=R))

omit [CompleteSpace R] in
private def wedgeScalars : RationalWitt (WedgeUnit (R:=R)) →ₗ[ℤ] RationalWitt ℂ :=
  RationalWitt.map (R:=WedgeUnit (R:=R)) (S:=ℂ) (augmentation (WedgeFirstIdeal (R:=R)))

omit [CompleteSpace R] in
private def sphereScalars : RationalWitt (SphereUnit (R:=R)) →ₗ[ℤ] RationalWitt ℂ :=
  RationalWitt.map (R:=SphereUnit (R:=R)) (S:=ℂ) (augmentation (SphereEvalIdeal (R:=R)))

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] in
private theorem wedgeAugmentation_comp : (sphereScalars (R:=R)).comp wedgeWitt=wedgeScalars := by
  unfold sphereScalars wedgeWitt wedgeScalars
  rw [← RationalWitt.map_comp, wedgeUnitMap_augmentation]

omit [CompleteSpace R] in
private def wedgeReducedMap : ReducedRationalWitt (WedgeFirstIdeal (R:=R)) →
    ReducedRationalWitt (SphereEvalIdeal (R:=R)) :=
  mapKernel (wedgeWitt (R:=R)) wedgeScalars sphereScalars (wedgeAugmentation_comp (R:=R))

omit [CompleteSpace R] in
private def sphereWitt : RationalWitt (SphereUnit (R:=R)) →ₗ[ℤ] RationalWitt (WedgeUnit (R:=R)) :=
  RationalWitt.map (R:=SphereUnit (R:=R)) (S:=WedgeUnit (R:=R)) (sphereUnitMap (R:=R))

omit [CompleteSpace R] [NormedAlgebra ℝ R] [StarModule ℝ R] in
private theorem wedgeWitt_left_inverse : (sphereWitt (R:=R)).comp wedgeWitt=LinearMap.id := by
  unfold sphereWitt wedgeWitt
  rw [← RationalWitt.map_comp, wedgeUnitMap_left_inverse, RationalWitt.map_id]

omit [CompleteSpace R] [NormedAlgebra ℝ R] [StarModule ℝ R] in
private theorem wedgeWitt_injective : Function.Injective (wedgeWitt (R:=R)) := by
  apply Function.LeftInverse.injective (g:=sphereWitt (R:=R))
  intro x
  exact DFunLike.congr_fun (wedgeWitt_left_inverse (R:=R)) x

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] in
private theorem wedgeReducedMap_injective : Function.Injective (wedgeReducedMap (R:=R)) := by
  intro x y hxy
  apply Subtype.ext
  have h := congrArg (fun z : ReducedRationalWitt (SphereEvalIdeal (R:=R)) => z.val) hxy
  change wedgeWitt (R:=R) x.val=wedgeWitt (R:=R) y.val at h
  exact wedgeWitt_injective h

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] in
private theorem wedgeKernel_eq_zero [Nontrivial R] (y : ReducedRationalWitt (WedgeFirstIdeal (R:=R)))
    (hy : RationalWitt.map (LTheory.kernelUnitizationMap (sphereEvalAlg (R:=R)))
      (RationalWitt.map (wedgeUnitMap (R:=R)) y.val)=0) : y=0 := by
  let z := wedgeReducedMap y
  have hzero : z=0 := kernelUnitization_split_injective (sphereEvalAlg (R:=R)) sphereConstAlg sphereEvalAlg_section
    (a₁:=z) (a₂:=0) (hy.trans (map_zero _).symm)
  have h0 : wedgeReducedMap (R:=R) 0=0 := Subtype.ext (map_zero _)
  exact wedgeReducedMap_injective (hzero.trans h0.symm)

omit [CompleteSpace R] in
theorem wedgeWitt_eq_zero_of_axes [Nontrivial R] (x : RationalWitt C(SphereWedge,R))
    (h₁ : RationalWitt.map (NonUnitalStarRingHom.ofClass (wedgeFirstRestriction (R:=R))) x=0)
    (h₂ : RationalWitt.map (NonUnitalStarRingHom.ofClass (wedgeSecondRestriction (R:=R))) x=0) : x=0 := by
  obtain ⟨y,hy⟩ := LTheory.rational_kernel_lift (wedgeFirstRestriction (R:=R))
    (fun a => ⟨wedgeFirstSection a,DFunLike.congr_fun wedgeFirstRestriction_section a⟩) x h₁
  rw [← hy,← LinearMap.comp_apply,← RationalWitt.map_comp,wedgeSecond_kernel_factor,RationalWitt.map_comp,LinearMap.comp_apply] at h₂
  have hyzero : y=0 := wedgeKernel_eq_zero y h₂
  rw [← hy,hyzero]
  exact map_zero _

end Wedge

end Novikov.BottIndex
