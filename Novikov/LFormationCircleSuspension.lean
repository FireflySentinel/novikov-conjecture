module

public import Novikov.LFormationCircleClutch
public import Novikov.SplitKernelWitt
public import Novikov.VanishingC0
public import Novikov.BottPeriodicity

@[expose] public section

noncomputable section

open Set Topology
open scoped Classical ZeroAtInfty
open Novikov.LTheory

namespace Novikov.BottIndex

def loopIntervalAff : Ioo (-1 : ℝ) 1 ≃ₜ Ioo (0 : ℝ) (0+1) where
  toFun x := ⟨(x.val+1)/2,by constructor <;> linarith [x.property.1,x.property.2]⟩
  invFun y := ⟨2*y.val-1,by constructor <;> linarith [y.property.1,y.property.2]⟩
  left_inv x := by apply Subtype.ext; dsimp; ring
  right_inv y := by apply Subtype.ext; dsimp; ring
  continuous_toFun := ((continuous_subtype_val.add continuous_const).div_const 2).subtype_mk (fun x => by
    change (x.val+1)/2 ∈ Ioo (0:ℝ) (0+1)
    constructor <;> linarith [x.property.1,x.property.2])
  continuous_invFun := ((continuous_const.mul continuous_subtype_val).sub continuous_const).subtype_mk (fun x => by
    change 2*x.val-1 ∈ Ioo (-1:ℝ) 1
    constructor <;> linarith [x.property.1,x.property.2])

abbrev loopPartial : OpenPartialHomeomorph ℝ LoopCircle :=
  AddCircle.openPartialHomeomorphCoe (1:ℝ) 0

def realLoopTargetHomeo : ℝ ≃ₜ loopPartial.target :=
  ((orderIsoIooNegOneOne ℝ).toHomeomorph.trans loopIntervalAff).trans loopPartial.toHomeomorphSourceTarget

def realLoopEmbedding (t : ℝ) : LoopCircle := (realLoopTargetHomeo t).val

theorem realLoopEmbedding_embedding : IsEmbedding realLoopEmbedding :=
  .comp IsEmbedding.subtypeVal realLoopTargetHomeo.isEmbedding

theorem realLoopEmbedding_range : range realLoopEmbedding={(0:LoopCircle)}ᶜ := by
  ext z
  constructor
  · rintro ⟨t,rfl⟩
    exact (realLoopTargetHomeo t).property
  · intro hz
    refine ⟨realLoopTargetHomeo.symm ⟨z,hz⟩,?_⟩
    exact congrArg Subtype.val (realLoopTargetHomeo.apply_symm_apply ⟨z,hz⟩)

def realLoopCompactification : OnePoint ℝ ≃ₜ LoopCircle :=
  OnePoint.equivOfIsEmbeddingOfRangeEq 0 realLoopEmbedding realLoopEmbedding_embedding realLoopEmbedding_range

@[simp] theorem realLoopCompactification_infty : realLoopCompactification OnePoint.infty=0 := rfl

@[simp] theorem realLoopCompactification_symm_zero :
    realLoopCompactification.symm (0:LoopCircle)=OnePoint.infty :=
  realLoopCompactification.symm_apply_eq.mpr realLoopCompactification_infty.symm

section Coefficients

variable (R : Type*) [NormedRing R] [NormedAlgebra ℂ R] [StarRing R] [StarModule ℂ R] [ContinuousStar R]

def evaluateLoopBasepoint : C(LoopCircle,R) →⋆ₐ[ℂ] R where
  toFun f := f 0
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

def loopBasepointSection : R →⋆ₐ[ℂ] C(LoopCircle,R) where
  toFun := ContinuousMap.const LoopCircle
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

omit [StarModule ℂ R] in
theorem evaluateLoopBasepoint_section :
    (evaluateLoopBasepoint R).comp (loopBasepointSection R)=StarAlgHom.id ℂ R := by ext r; rfl

abbrev BasedLoop := LTheory.kernelAlgebra (evaluateLoopBasepoint R)

def ReducedLoopWitt := (RationalWitt.map (Novikov.BottPeriodicity.evaluationStar LoopCircle R 0)).ker

def basedLoopWittEquiv : ReducedRationalWitt (BasedLoop R) ≃+ ReducedLoopWitt R :=
  splitKernelWittEquiv (evaluateLoopBasepoint R) (loopBasepointSection R) (evaluateLoopBasepoint_section R)

def basedLoopRealSuspension : BasedLoop R ≃⋆ₐ[ℂ] Novikov.Cut.onePointVanishing ℝ R where
  toFun f := ⟨f.val.comp ⟨realLoopCompactification,realLoopCompactification.continuous⟩,by
    intro x hx
    have hx' : x=OnePoint.infty := hx
    subst x
    change f.val (realLoopCompactification OnePoint.infty)=0
    rw [realLoopCompactification_infty]
    exact f.property⟩
  invFun f := ⟨f.val.comp ⟨realLoopCompactification.symm,realLoopCompactification.symm.continuous⟩,by
    change f.val (realLoopCompactification.symm 0)=0
    rw [realLoopCompactification_symm_zero]
    exact f.property OnePoint.infty rfl⟩
  left_inv f := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro z
    exact congrArg f.val (realLoopCompactification.apply_symm_apply z)
  right_inv f := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro z
    exact congrArg f.val (realLoopCompactification.symm_apply_apply z)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

def basedLoopSuspensionAlgEquiv : BasedLoop R ≃⋆ₐ[ℂ] C₀(ℝ,R) :=
  (basedLoopRealSuspension R).trans Novikov.Cut.onePointVanishingEquivC0

def reducedLoopSuspensionEquiv :
    ReducedLoopWitt R ≃+ ReducedRationalWitt C₀(ℝ,R) :=
  (basedLoopWittEquiv R).symm.trans (reducedRationalWittEquiv (basedLoopSuspensionAlgEquiv R))

end Coefficients

end Novikov.BottIndex
