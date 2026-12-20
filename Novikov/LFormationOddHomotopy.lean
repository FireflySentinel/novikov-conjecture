module

public import Novikov.LFormationHomotopy
public import Novikov.ComplexRingLPeriodicity
public import Novikov.ProjectiveProductCompatibility

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents
open scoped Classical Topology TensorProduct

namespace Novikov

open ProjectiveLFunctor

variable {S R : Type} [Ring S] [Algebra ℂ S] [StarRing S] [StarModule ℂ S]
  [NormedRing R] [NormedAlgebra ℂ R] [StarRing R] [StarModule ℂ R] [ContinuousStar R] [CompleteSpace R]
  {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
  (f : Z → S →⋆ₐ[ℂ] R) (hc : ∀ a : S, Continuous fun z => f z a)

include hc in
omit [StarModule ℂ S] [StarModule ℂ R] in
theorem projectiveRingLMap_one_eq_of_homotopy (z₀ z₁ : Z) :
    projectiveRingLMap (f z₀).toRingHom (map_star (f z₀)) 1 =
      projectiveRingLMap (f z₁).toRingHom (map_star (f z₁)) 1 := by
  rw [← ringLMap_of_unital (f z₀).toRingHom (map_star (f z₀)),
    ← ringLMap_of_unital (f z₁).toRingHom (map_star (f z₁))]
  exact ringLMap_one_eq_of_homotopy
    (fun z => ringHomAsStar (f z).toRingHom (map_star (f z))) hc z₀ z₁

include hc in
theorem projectiveRingLMap_odd_eq_of_homotopy (z₀ z₁ : Z) (k : ℤ) :
    projectiveRingLMap (f z₀).toRingHom (map_star (f z₀)) (2*k+1) =
      projectiveRingLMap (f z₁).toRingHom (map_star (f z₁)) (2*k+1) := by
  let M₀ := fun n => projectiveRingLMap (f z₀).toRingHom (map_star (f z₀)) n
  let M₁ := fun n => projectiveRingLMap (f z₁).toRingHom (map_star (f z₁)) n
  have hstep (n : ℤ) : M₀ n=M₁ n ↔ M₀ (n+2)=M₁ (n+2) := by
    have h₀ := complexRingLPeriodicity_natural (f z₀) n
    have h₁ := complexRingLPeriodicity_natural (f z₁) n
    change (M₀ (n+2)).comp (complexRingLPeriodicity S n).toAddMonoidHom =
      (complexRingLPeriodicity R n).toAddMonoidHom.comp (M₀ n) at h₀
    change (M₁ (n+2)).comp (complexRingLPeriodicity S n).toAddMonoidHom =
      (complexRingLPeriodicity R n).toAddMonoidHom.comp (M₁ n) at h₁
    constructor
    · intro h
      apply AddMonoidHom.ext
      intro a
      obtain ⟨b,rfl⟩ := (complexRingLPeriodicity S n).surjective a
      exact (DFunLike.congr_fun h₀ b).trans
        ((congrArg (complexRingLPeriodicity R n) (DFunLike.congr_fun h b)).trans
          (DFunLike.congr_fun h₁ b).symm)
    · intro h
      apply AddMonoidHom.ext
      intro a
      apply (complexRingLPeriodicity R n).injective
      exact (DFunLike.congr_fun h₀ a).symm.trans
        ((DFunLike.congr_fun h ((complexRingLPeriodicity S n) a)).trans
          (DFunLike.congr_fun h₁ a))
  have h (j : ℤ) : M₀ (2*j+1)=M₁ (2*j+1) ↔ M₀ (2*(j+1)+1)=M₁ (2*(j+1)+1) := by
    rw [show 2*(j+1)+1=2*j+1+2 by omega]
    exact hstep _
  change M₀ (2*k+1)=M₁ (2*k+1)
  induction k using Int.induction_on with
  | zero => exact projectiveRingLMap_one_eq_of_homotopy f hc z₀ z₁
  | succ j ih => exact (h j).mp ih
  | pred j ih =>
    have hh := h (-(j : ℤ)-1)
    rw [sub_add_cancel] at hh
    exact hh.mpr ih

end Novikov
