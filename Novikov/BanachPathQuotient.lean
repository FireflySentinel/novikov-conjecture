module

public import Novikov.BanachPathLift

@[expose] public section

noncomputable section

open Set
open scoped Classical unitInterval

namespace Novikov.Banach

open LTheory

variable {A B : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarRing A] [ContinuousStar A] [StarModule ℂ A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [StarRing B] [ContinuousStar B] [StarModule ℂ B]
  (f : A →⋆ₙₐ[ℂ] B) (hc : Continuous f)

abbrev suspensionMap : PathSuspension A →⋆ₙₐ[ℂ] PathSuspension B := pathBoundaryMap {0,1} f hc

theorem suspensionMap_continuous : Continuous (suspensionMap f hc) := by
  apply Continuous.subtype_mk
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact hc.comp (continuous_eval.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))

def suspensionKernelEquiv : PathSuspension (nonUnitalKernel f) ≃⋆ₐ[ℂ] nonUnitalKernel (suspensionMap f hc) where
  toFun a := ⟨pathBoundaryMap {0,1} (nonUnitalKernelInclusion f) continuous_subtype_val a,
    Subtype.ext (ContinuousMap.ext fun t => (a.val t).property)⟩
  invFun a := ⟨⟨fun t => ⟨a.val.val t,congrArg (fun v : PathSuspension B => v.val t) a.property⟩,
      a.val.val.continuous.subtype_mk _⟩,fun t ht => Subtype.ext (a.val.property t ht)⟩
  left_inv _ :=  Subtype.ext (ContinuousMap.ext fun _ => Subtype.ext rfl)
  right_inv _ :=  Subtype.ext (Subtype.ext (ContinuousMap.ext fun _ => rfl))
  map_add' _ _ := Subtype.ext (Subtype.ext (ContinuousMap.ext fun _ => rfl))
  map_mul' _ _ := Subtype.ext (Subtype.ext (ContinuousMap.ext fun _ => rfl))
  map_smul' _ _ := Subtype.ext (Subtype.ext (ContinuousMap.ext fun _ => rfl))
  map_star' _ := Subtype.ext (Subtype.ext (ContinuousMap.ext fun _ => rfl))

section Surjectivity

variable [CompleteSpace A] [CompleteSpace B]

theorem suspensionMap_surjective (hf : Function.Surjective f) : Function.Surjective (suspensionMap f hc) := by
  intro v
  obtain ⟨w,hw,hw₁⟩ := liftPath_at_one f hc hf v.val (pathSuspension_at_one v)
  let c : C(I,A) := ⟨fun t => ((1-t.val : ℝ):ℂ) • w 0,
    (Complex.continuous_ofReal.comp (continuous_const.sub continuous_subtype_val)).smul continuous_const⟩
  have hc₀ : c 0=w 0 := by simp [c]
  have hc₁ : c 1=0 := by simp [c]
  have hcf (t : I) : f (c t)=0 := by
    change f (((1-t.val:ℝ):ℂ) • w 0)=0
    rw [map_smul,hw,pathSuspension_at_zero,smul_zero]
  let a : PathSuspension A := ⟨w-c,fun t ht => by
    rcases Set.mem_insert_iff.mp ht with rfl|ht
    · change w 0-c 0=0
      rw [hc₀,sub_self]
    · obtain rfl : t=1 := Set.mem_singleton_iff.mp ht
      change w 1-c 1=0
      rw [hw₁,hc₁,sub_zero]⟩
  refine ⟨a,Subtype.ext (ContinuousMap.ext fun t => ?_)⟩
  change f (w t-c t)=v.val t
  rw [map_sub,hw,hcf,sub_zero]

end Surjectivity

end Novikov.Banach
