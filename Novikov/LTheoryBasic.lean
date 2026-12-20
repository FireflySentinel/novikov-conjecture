module

public import Novikov.LTheoryAlgebra
public import Novikov.WittStable
public import Novikov.WittMorita
public import Novikov.ReducedWittContinuity
public import Novikov.ReducedWittHomotopy
public import Novikov.BottPeriodicity
public import Mathlib.Topology.Homotopy.Contractible

@[expose] public section

noncomputable section

open scoped Matrix TensorProduct Classical unitInterval
open Matrix

namespace Novikov.LTheory

section Contractible

open BottPeriodicity

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [StarRing R] [StarModule ℝ R]
    [CompleteSpace R] [ContinuousStar R]

def pullbackStar (f : C(X,Y)) : C(Y,R) →⋆ₙ+* C(X,R) where
  toFun a := a.comp f
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl
  map_mul' _ _ := by ext; rfl
  map_star' _ := by ext; rfl

omit [NormedAlgebra ℝ R] [StarModule ℝ R] [CompleteSpace R] in
@[simp] theorem pullbackStar_id : pullbackStar (R := R) (ContinuousMap.id X)=
    NonUnitalStarRingHom.id C(X,R) := by ext a x; rfl

omit [NormedAlgebra ℝ R] [StarModule ℝ R] [CompleteSpace R] in
@[simp] theorem pullbackStar_const (y : Y) : pullbackStar (R := R) (ContinuousMap.const X y)=
    (constantStar X R).comp (evaluationStar Y R y) := by ext a x; rfl

theorem pullback_witt_homotopy [CompactSpace X] [T2Space X]
    {f g : C(X,Y)} (H : ContinuousMap.Homotopy f g) :
    Witt.map (pullbackStar (R := R) f)=Witt.map (pullbackStar (R := R) g) := by
  let h (t : I) := pullbackStar (R := R) (H.curry t)
  have h1 : ∀ t, h t 1=1 := by intro t; ext x; rfl
  have hc : ∀ b : C(Y,R), Continuous fun t => h t b := by
    intro b
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous fun z : I × X => b (H z)
    exact b.continuous.comp H.continuous
  let : ContinuousStar C(X,R) := ⟨by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_star.comp continuous_eval⟩
  have hEq := Witt.map_eq_of_homotopy h h1 hc 0 1
  simpa [h] using hEq

theorem contractible_witt_section [CompactSpace X] [T2Space X] [ContractibleSpace X]
    (x : X) :
    (Witt.map (constantStar X R)).comp (Witt.map (evaluationStar X R x))=
      AddMonoidHom.id (Witt C(X,R)) := by
  obtain ⟨x₀,⟨H⟩⟩ := id_nullhomotopic X
  have h := pullback_witt_homotopy (R := R) H
  rw [pullbackStar_id,pullbackStar_const,Witt.map_id,Witt.map_comp] at h
  have hx : Witt.map (evaluationStar X R x)=Witt.map (evaluationStar X R x₀) :=
    Witt.map_eq_of_homotopy (evaluationStar X R) (fun _ => rfl) (fun b => b.continuous) x x₀
  rw [hx,← h]

def contractibleRationalWittEquiv [CompactSpace X] [T2Space X] [ContractibleSpace X] (x : X) :
    RationalWitt C(X,R) ≃ₗ[ℤ] RationalWitt R where
  toFun := RationalWitt.map (evaluationStar X R x)
  invFun := RationalWitt.map (constantStar X R)
  left_inv := by
    intro a
    have h : (RationalWitt.map (constantStar X R)).comp (RationalWitt.map (evaluationStar X R x))=
        LinearMap.id := by
      apply TensorProduct.ext'
      intro q b
      change RationalWitt.map (constantStar X R) (RationalWitt.map (evaluationStar X R x) (q ⊗ₜ[ℤ] b))=q ⊗ₜ[ℤ] b
      rw [RationalWitt.map_tmul,RationalWitt.map_tmul]
      exact congrArg (fun c => q ⊗ₜ[ℤ] c) (DFunLike.congr_fun (contractible_witt_section (R := R) x) b)
    exact DFunLike.congr_fun h a
  right_inv := by
    intro a
    change ((RationalWitt.map (evaluationStar X R x)).comp (RationalWitt.map (constantStar X R))) a=a
    rw [← RationalWitt.map_comp,evaluation_constant,RationalWitt.map_id,LinearMap.id_apply]
  map_add' := map_add _
  map_smul' := map_smul _

end Contractible

end Novikov.LTheory
