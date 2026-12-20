module

public import Novikov.BanachPathCone
public import Novikov.NonUnitalKernel
public import Mathlib.Topology.Instances.AddCircle.Defs

@[expose] public section

noncomputable section

open Set Topology
open scoped Classical unitInterval

namespace Novikov.Banach

abbrev IntervalCircle := AddCircle (1:ℝ)

def intervalToCircle : C(I,IntervalCircle) :=
  ⟨fun t => (t.val : IntervalCircle),(AddCircle.continuous_mk' (1:ℝ)).comp continuous_subtype_val⟩

@[simp] theorem intervalToCircle_zero : intervalToCircle 0=0 := AddCircle.coe_zero (1:ℝ)
@[simp] theorem intervalToCircle_one : intervalToCircle 1=0 := AddCircle.coe_period (1:ℝ)

theorem intervalToCircle_surjective : Function.Surjective intervalToCircle := by
  intro t
  have ht : t ∈ (Set.univ : Set IntervalCircle) := mem_univ _
  rw [← AddCircle.coe_image_Icc_eq (1:ℝ) 0] at ht
  obtain ⟨x,hx,h⟩ := ht
  exact ⟨⟨x,by simpa only [zero_add] using hx⟩,h⟩

theorem intervalToCircle_quotient : IsQuotientMap intervalToCircle :=
  IsQuotientMap.of_surjective_continuous intervalToCircle_surjective intervalToCircle.continuous

theorem intervalToCircle_eq_of_lt_one {s t : I} (hs : s≠1) (ht : t≠1) (h : intervalToCircle s=intervalToCircle t) : s=t := by
  have h₁ : s.val<1 := lt_of_le_of_ne s.property.2 (fun e => hs (Subtype.ext e))
  have h₂ : t.val<1 := lt_of_le_of_ne t.property.2 (fun e => ht (Subtype.ext e))
  apply Subtype.ext
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ico (a:=0) (p:=1)
    ⟨s.property.1,by simpa only [zero_add] using h₁⟩ ⟨t.property.1,by simpa only [zero_add] using h₂⟩).mp h

theorem intervalToCircle_eq_basepoint {t : I} (h : intervalToCircle t=0) : t=0 ∨ t=1 := by
  by_cases ht : t=1
  · exact Or.inr ht
  · exact Or.inl (intervalToCircle_eq_of_lt_one ht (by intro e; have h : (0:ℝ)=1 := congrArg Subtype.val e; norm_num at h) (h.trans intervalToCircle_zero.symm))

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarRing A] [ContinuousStar A] [StarModule ℂ A]

local instance circleContinuousStar : ContinuousStar C(IntervalCircle,A) :=
  ⟨by apply ContinuousMap.continuous_of_continuous_uncurry; exact continuous_star.comp continuous_eval⟩

def circleEvaluation : C(IntervalCircle,A) →⋆ₙₐ[ℂ] A where
  toFun f := f 0
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

abbrev BasedCircle := Novikov.LTheory.nonUnitalKernel (circleEvaluation (A:=A))

theorem pathSuspension_factorsThrough (a : PathSuspension A) : Function.FactorsThrough a.val intervalToCircle := by
  intro s t h
  by_cases hs : s=1
  · have ht := intervalToCircle_eq_basepoint (h.symm.trans (hs ▸ intervalToCircle_one))
    rcases ht with rfl|rfl
    · rw [hs,pathSuspension_at_one,pathSuspension_at_zero]
    · rw [hs]
  · by_cases ht : t=1
    · have hs' := intervalToCircle_eq_basepoint (h.trans (ht ▸ intervalToCircle_one))
      rcases hs' with rfl|hfalse
      · rw [ht,pathSuspension_at_zero,pathSuspension_at_one]
      · exact (hs hfalse).elim
    · rw [intervalToCircle_eq_of_lt_one hs ht h]

def pathSuspensionLiftCircle (a : PathSuspension A) : C(IntervalCircle,A) :=
  intervalToCircle_quotient.lift a.val (pathSuspension_factorsThrough a)

theorem pathSuspensionLiftCircle_apply (a : PathSuspension A) (t : I) :
    pathSuspensionLiftCircle a (intervalToCircle t)=a.val t :=
  DFunLike.congr_fun (intervalToCircle_quotient.lift_comp a.val (pathSuspension_factorsThrough a)) t

def pathSuspensionCircleEquiv : PathSuspension A ≃⋆ₐ[ℂ] BasedCircle (A:=A) where
  toFun a := ⟨pathSuspensionLiftCircle a,by
    change pathSuspensionLiftCircle a 0=0
    rw [← intervalToCircle_zero,pathSuspensionLiftCircle_apply,pathSuspension_at_zero]⟩
  invFun a := ⟨a.val.comp intervalToCircle,fun t ht => by
    rcases Set.mem_insert_iff.mp ht with rfl|ht
    · change a.val (intervalToCircle 0)=0
      rw [intervalToCircle_zero]
      exact a.property
    · obtain rfl : t=1 := Set.mem_singleton_iff.mp ht
      change a.val (intervalToCircle 1)=0
      rw [intervalToCircle_one]
      exact a.property⟩
  left_inv a := Subtype.ext (ContinuousMap.ext (pathSuspensionLiftCircle_apply a))
  right_inv a := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    obtain ⟨x,rfl⟩ := intervalToCircle_surjective t
    exact pathSuspensionLiftCircle_apply _ _
  map_add' a b := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    obtain ⟨x,rfl⟩ := intervalToCircle_surjective t
    change pathSuspensionLiftCircle (a+b) (intervalToCircle x)=
      pathSuspensionLiftCircle a (intervalToCircle x)+pathSuspensionLiftCircle b (intervalToCircle x)
    rw [pathSuspensionLiftCircle_apply,pathSuspensionLiftCircle_apply,pathSuspensionLiftCircle_apply]
    rfl
  map_mul' a b := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    obtain ⟨x,rfl⟩ := intervalToCircle_surjective t
    change pathSuspensionLiftCircle (a*b) (intervalToCircle x)=
      pathSuspensionLiftCircle a (intervalToCircle x)*pathSuspensionLiftCircle b (intervalToCircle x)
    rw [pathSuspensionLiftCircle_apply,pathSuspensionLiftCircle_apply,pathSuspensionLiftCircle_apply]
    rfl
  map_smul' r a := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    obtain ⟨x,rfl⟩ := intervalToCircle_surjective t
    change pathSuspensionLiftCircle (r • a) (intervalToCircle x)=r • pathSuspensionLiftCircle a (intervalToCircle x)
    rw [pathSuspensionLiftCircle_apply,pathSuspensionLiftCircle_apply]
    rfl
  map_star' a := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro t
    obtain ⟨x,rfl⟩ := intervalToCircle_surjective t
    change pathSuspensionLiftCircle (star a) (intervalToCircle x)=star (pathSuspensionLiftCircle a (intervalToCircle x))
    rw [pathSuspensionLiftCircle_apply,pathSuspensionLiftCircle_apply]
    rfl

end Novikov.Banach
