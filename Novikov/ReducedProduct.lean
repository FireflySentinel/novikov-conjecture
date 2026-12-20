module

public import Novikov.LTheory

@[expose] public section

noncomputable section

open scoped Classical

namespace Novikov

variable {A : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]

theorem reducedWitt_subsingleton_of_subsingleton [Subsingleton A] :
    Subsingleton (ReducedRationalWitt A) := by
  apply (reducedRationalWitt_subsingleton_iff A).mpr
  intro x
  have h : (scalarSection A).comp (augmentation A)=NonUnitalStarRingHom.id (Unitization ℂ A) := by
    apply NonUnitalStarRingHom.ext
    intro a
    apply Unitization.ext
    · rfl
    · exact Subsingleton.elim _ _
  rw [← LinearMap.comp_apply,← RationalWitt.map_comp,h,RationalWitt.map_id,LinearMap.id_apply]

section FiniteProduct

variable {I : Type*} [Fintype I] (F : I → Type*) [∀ i, NonUnitalRing (F i)]
  [∀ i, StarRing (F i)] [∀ i, Module ℂ (F i)] [∀ i, IsScalarTower ℂ (F i) (F i)]
  [∀ i, SMulCommClass ℂ (F i) (F i)] [∀ i, StarModule ℂ (F i)]

def supportedPi (s : Finset I) : NonUnitalStarSubalgebra ℂ (∀ i, F i) where
  carrier := {a | ∀ i ∉ s, a i=0}
  zero_mem' := by simp
  add_mem' := by intro a b ha hb i hi; change a i+b i=0; rw [ha i hi,hb i hi,add_zero]
  mul_mem' := by intro a b ha hb i hi; change a i*b i=0; rw [ha i hi,zero_mul]
  smul_mem' := by intro c a ha i hi; change c • a i=0; rw [ha i hi,smul_zero]
  star_mem' := by intro a ha i hi; change star (a i)=0; rw [ha i hi,star_zero]

def supportedPiEval (s : Finset I) (i : I) : supportedPi F s →⋆ₙₐ[ℂ] F i where
  toFun a := a.val i
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_smul' _ _ := rfl
  map_star' _ := rfl

omit [Fintype I] [∀ i, IsScalarTower ℂ (F i) (F i)] [∀ i, SMulCommClass ℂ (F i) (F i)]
  [∀ i, StarModule ℂ (F i)] in
theorem supportedPiEval_surjective {s : Finset I} {i : I} (hi : i ∈ s) :
    Function.Surjective (supportedPiEval F s i) := by
  intro a
  let b : ∀ j : I, F j := fun j => if h : i=j then cast (congrArg F h) a else 0
  refine ⟨⟨b,?_⟩,?_⟩
  · intro j hj
    have h : i≠j := fun he => hj (he ▸ hi)
    simp [b,h]
  · change b i=a
    simp [b]

def supportedPiKernelEquiv (s : Finset I) (i : I) :
    LTheory.nonUnitalKernel (supportedPiEval F (insert i s) i) ≃⋆ₐ[ℂ] supportedPi F (s.erase i) where
  toFun a := ⟨a.val.val,fun j hj => by
    by_cases h : j=i
    · subst j
      exact a.property
    · exact a.val.property j (by
        intro h'
        apply hj
        simp only [Finset.mem_insert] at h'
        exact Finset.mem_erase.mpr ⟨h,h'.resolve_left h⟩)⟩
  invFun a := ⟨⟨a.val,fun j hj => a.property j (by
      intro h
      exact hj (Finset.mem_insert_of_mem (Finset.mem_erase.mp h).2))⟩,
    a.property i (Finset.notMem_erase i s)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_smul' _ _ := rfl

omit [Fintype I] in
theorem supportedPi_reducedWitt_vanishes
    (h : ∀ i, Subsingleton (ReducedRationalWitt (F i))) (s : Finset I) :
    Subsingleton (ReducedRationalWitt (supportedPi F s)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    let : Subsingleton (supportedPi F ∅) := ⟨fun a b => Subtype.ext (funext fun i =>
      (a.property i (by simp)).trans (b.property i (by simp)).symm)⟩
    exact reducedWitt_subsingleton_of_subsingleton
  | insert i s hi hs =>
    let : Subsingleton (ReducedRationalWitt (F i)) := h i
    apply subsingleton_of_forall_eq 0
    intro x
    have hz : reducedRationalWittMap (supportedPiEval F (insert i s) i) x=0 := Subsingleton.elim _ _
    obtain ⟨y,hy⟩ := (LTheory.nonUnital_rational_kernel_exact _
      (supportedPiEval_surjective F (Finset.mem_insert_self i s)) x).mp hz
    have hErase : s.erase i=s := Finset.erase_eq_of_notMem hi
    let e := (supportedPiKernelEquiv F s i)
    have : Subsingleton (ReducedRationalWitt (supportedPi F (s.erase i))) := hErase.symm ▸ hs
    have hy0 : y=0 := (reducedRationalWittEquiv e).injective (Subsingleton.elim _ _)
    rw [hy0,map_zero] at hy
    exact hy.symm

def supportedPiUnivEquiv : supportedPi F Finset.univ ≃⋆ₐ[ℂ] (∀ i, F i) where
  toFun a := a.val
  invFun a := ⟨a, by intro i hi; exact False.elim (hi (Finset.mem_univ _))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  map_star' _ := rfl
  map_smul' _ _ := rfl

theorem reducedWitt_pi_vanishes (h : ∀ i, Subsingleton (ReducedRationalWitt (F i))) :
    Subsingleton (ReducedRationalWitt (∀ i, F i)) := by
  let : Subsingleton (ReducedRationalWitt (supportedPi F Finset.univ)) :=
    supportedPi_reducedWitt_vanishes F h Finset.univ
  exact (reducedRationalWittEquiv (supportedPiUnivEquiv F)).symm.injective.subsingleton

end FiniteProduct

end Novikov
