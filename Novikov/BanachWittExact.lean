module

public import Novikov.ReducedProductEquiv

@[expose] public section

noncomputable section

namespace Novikov.Banach

open LTheory

variable {A B C : Type*}
  [NonUnitalRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [StarModule ℂ A]
  [NonUnitalRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarRing B] [StarModule ℂ B]
  [NonUnitalRing C] [Module ℂ C] [IsScalarTower ℂ C C] [SMulCommClass ℂ C C] [StarRing C] [StarModule ℂ C]
  (f : A →⋆ₙₐ[ℂ] B) (hf : Function.Surjective f) (e : C ≃⋆ₐ[ℂ] nonUnitalKernel f)

include f hf e in

theorem reducedWitt_kernel_exact_equiv (j : C →⋆ₙₐ[ℂ] A)
    (hj : (nonUnitalKernelInclusion f).comp (NonUnitalStarAlgHom.ofClass e)=j) (x : ReducedRationalWitt A) :
    reducedRationalWittMap f x=0 ↔ ∃ y : ReducedRationalWitt C, reducedRationalWittMap j y=x := by
  rw [nonUnital_rational_kernel_exact f hf]
  constructor
  · rintro ⟨y,hy⟩
    obtain ⟨z,hz⟩ := (reducedRationalWittEquiv e).surjective y
    refine ⟨z,?_⟩
    rw [← hz,reducedRationalWittEquiv_apply,← AddMonoidHom.comp_apply,← reducedRationalWittMap_comp,hj] at hy
    exact hy
  · rintro ⟨y,hy⟩
    refine ⟨reducedRationalWittEquiv e y,?_⟩
    rw [reducedRationalWittEquiv_apply,← AddMonoidHom.comp_apply,← reducedRationalWittMap_comp,hj,hy]

include f hf e in
theorem reducedWitt_subsingleton_of_exact (hC : Subsingleton (ReducedRationalWitt C))
    (hB : Subsingleton (ReducedRationalWitt B)) : Subsingleton (ReducedRationalWitt A) := by
  let : Subsingleton (ReducedRationalWitt C) := hC
  let : Subsingleton (ReducedRationalWitt B) := hB
  have : Subsingleton (ReducedRationalWitt (nonUnitalKernel f)) :=
    (reducedRationalWittEquiv e).symm.injective.subsingleton
  have hz (x : ReducedRationalWitt A) : x=0 := by
    obtain ⟨y,hy⟩ := (nonUnital_rational_kernel_exact f hf x).mp (Subsingleton.elim _ _)
    rw [Subsingleton.elim y 0,map_zero] at hy
    exact hy.symm
  exact ⟨fun x y => (hz x).trans (hz y).symm⟩

include f hf e in
theorem reducedWittMap_injective_of_exact (hC : Subsingleton (ReducedRationalWitt C)) :
    Function.Injective (reducedRationalWittMap f) := by
  let : Subsingleton (ReducedRationalWitt C) := hC
  have : Subsingleton (ReducedRationalWitt (nonUnitalKernel f)) :=
    (reducedRationalWittEquiv e).symm.injective.subsingleton
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨y,hy⟩ := (nonUnital_rational_kernel_exact f hf x).mp hx
  rw [Subsingleton.elim y 0,map_zero] at hy
  exact hy.symm

end Novikov.Banach
