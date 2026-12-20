module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.Isomorphisms

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace Novikov

universe u

variable {M : Type u} [AddCommGroup M] [Module ℚ M]

def submoduleQuotientInclusion (P Q : Submodule ℚ M) (h : P ≤ Q) : M ⧸ P →ₗ[ℚ] M ⧸ Q :=
  P.mapQ Q LinearMap.id h

def quotientInterToPair (P Q : Submodule ℚ M) : M ⧸ (P ⊓ Q) →ₗ[ℚ] (M ⧸ P) × (M ⧸ Q) :=
  (submoduleQuotientInclusion _ _ inf_le_left).prod (submoduleQuotientInclusion _ _ inf_le_right)

def quotientPairToUnion (P Q : Submodule ℚ M) : (M ⧸ P) × (M ⧸ Q) →ₗ[ℚ] M ⧸ (P ⊔ Q) :=
  (submoduleQuotientInclusion _ _ le_sup_left).coprod (-(submoduleQuotientInclusion _ _ le_sup_right))

theorem quotientInterToPair_injective (P Q : Submodule ℚ M) : Function.Injective (quotientInterToPair P Q) := by
  intro x y h
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  have h₁ : (Submodule.Quotient.mk a : M ⧸ P) = Submodule.Quotient.mk b := congrArg Prod.fst h
  have h₂ : (Submodule.Quotient.mk a : M ⧸ Q) = Submodule.Quotient.mk b := congrArg Prod.snd h
  exact (Submodule.Quotient.eq (P ⊓ Q)).mpr ⟨(Submodule.Quotient.eq P).mp h₁,(Submodule.Quotient.eq Q).mp h₂⟩

theorem quotientPairToUnion_surjective (P Q : Submodule ℚ M) : Function.Surjective (quotientPairToUnion P Q) := by
  intro x
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  refine ⟨(Submodule.Quotient.mk a,0),?_⟩
  change (Submodule.Quotient.mk a : M ⧸ (P ⊔ Q)) + (-(submoduleQuotientInclusion Q (P ⊔ Q) le_sup_right)) 0 = _
  rw [map_zero,add_zero]

theorem quotientInterPairUnion_exact (P Q : Submodule ℚ M) : Function.Exact (quotientInterToPair P Q) (quotientPairToUnion P Q) := by
  rintro ⟨x,y⟩
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective _ x
  obtain ⟨b,rfl⟩ := Submodule.Quotient.mk_surjective _ y
  change (Submodule.Quotient.mk a : M ⧸ (P ⊔ Q)) + -Submodule.Quotient.mk b = 0 ↔ _
  rw [←sub_eq_add_neg,sub_eq_zero,Submodule.Quotient.eq]
  constructor
  · intro hab
    obtain ⟨p,hp,q,hq,he⟩ := Submodule.mem_sup.mp hab
    refine ⟨Submodule.Quotient.mk (a-p),?_⟩
    apply Prod.ext
    · change (Submodule.Quotient.mk (a-p) : M ⧸ P) = Submodule.Quotient.mk a
      apply (Submodule.Quotient.eq _).mpr
      have hw : a-p-a = -p := by abel
      rw [hw]
      exact P.neg_mem hp
    · change (Submodule.Quotient.mk (a-p) : M ⧸ Q) = Submodule.Quotient.mk b
      apply (Submodule.Quotient.eq _).mpr
      have hw : a-p-b = q := by
        calc
          a-p-b = (a-b)-p := by abel
          _ = q := by rw [←he]; abel
      rw [hw]
      exact hq
  · rintro ⟨c,hc⟩
    obtain ⟨d,rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have h₁ : (Submodule.Quotient.mk d : M ⧸ P) = Submodule.Quotient.mk a := congrArg Prod.fst hc
    have h₂ : (Submodule.Quotient.mk d : M ⧸ Q) = Submodule.Quotient.mk b := congrArg Prod.snd hc
    have ha := (Submodule.Quotient.eq P).mp h₁
    have hb := (Submodule.Quotient.eq Q).mp h₂
    have hw : a-b = -(d-a)+(d-b) := by abel
    rw [hw]
    exact (P ⊔ Q).add_mem ((show P ≤ P ⊔ Q from le_sup_left) (P.neg_mem ha)) ((show Q ≤ P ⊔ Q from le_sup_right) hb)

end Novikov
