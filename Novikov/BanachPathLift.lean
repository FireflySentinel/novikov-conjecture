module

public import Novikov.BanachConeBasic

@[expose] public section

noncomputable section

open Set
open scoped Classical unitInterval Topology

namespace Novikov.Banach

open Novikov.LTheory Novikov.KK

variable {A B : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarRing A] [ContinuousStar A] [StarModule ℂ A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [StarRing B] [ContinuousStar B] [StarModule ℂ B]
  (f : A →⋆ₙₐ[ℂ] B)

section Surjectivity

variable [CompleteSpace A] [CompleteSpace B]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [ContinuousStar A] [StarModule ℂ A]
  [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [ContinuousStar B] [StarModule ℂ B] in
theorem liftPath_at_one (hc : Continuous f) (hf : Function.Surjective f) (V : C(I,B)) (hV : V 1=0) :
    ∃ w : C(I,A), (∀ t, f (w t)=V t) ∧ w 1=0 := by
  let : NormedSpace ℝ A := NormedSpace.restrictScalars ℝ ℂ A
  let : NormedSpace ℝ B := NormedSpace.restrictScalars ℝ ℂ B
  let f₀ : A →L[ℝ] B := {
    toFun := f
    map_add' := map_add f
    map_smul' r a := by
      change f ((r:ℂ) • a)=(r:ℂ) • f a
      exact map_smul f _ _
    cont := hc }
  have h : f₀ 0=V 1 := by rw [map_zero,hV]
  obtain ⟨w,hw,hw₁⟩ := compactSection_surjective_relative f₀ hf (1:I) V 0 h
  exact ⟨w,fun t => DFunLike.congr_fun hw t,hw₁⟩

end Surjectivity
end Novikov.Banach
