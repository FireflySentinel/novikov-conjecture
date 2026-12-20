module

public import Novikov.LTheory

@[expose] public section

noncomputable section

namespace Novikov

variable {B C : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C] [Nontrivial C]

theorem rationalWitt_eq_section_of_kernel_vanishing
    (f : B →⋆ₐ[ℂ] C) (s : C →⋆ₐ[ℂ] B) (hs : f.comp s=StarAlgHom.id ℂ C)
    (h : Subsingleton (ReducedRationalWitt (LTheory.kernelAlgebra f))) (x : RationalWitt B) :
    x = RationalWitt.map (NonUnitalStarRingHom.ofClass s)
      (RationalWitt.map (NonUnitalStarRingHom.ofClass f) x) := by
  let : Algebra ℝ C := Algebra.compHom C (algebraMap ℝ ℂ)
  let : StarModule ℝ C := ⟨fun r a => by
    change star ((algebraMap ℝ ℂ r) • a)=(algebraMap ℝ ℂ (star r)) • star a
    rw [star_smul,algebraMap_star_comm]⟩
  let : Algebra ℝ B := Algebra.compHom B (algebraMap ℝ ℂ)
  let : StarModule ℝ B := ⟨fun r a => by
    change star ((algebraMap ℝ ℂ r) • a)=(algebraMap ℝ ℂ (star r)) • star a
    rw [star_smul,algebraMap_star_comm]⟩
  let φ : B →⋆ₙ+* C := NonUnitalStarRingHom.ofClass f
  let σ : C →⋆ₙ+* B := NonUnitalStarRingHom.ofClass s
  have hφσ : φ.comp σ=NonUnitalStarRingHom.id C := by
    apply NonUnitalStarRingHom.ext
    intro a
    exact DFunLike.congr_fun hs a
  let y := x-RationalWitt.map σ (RationalWitt.map φ x)
  have hy : RationalWitt.map φ y=0 := by
    dsimp [y]
    rw [map_sub,← LinearMap.comp_apply,← RationalWitt.map_comp,hφσ,RationalWitt.map_id,LinearMap.id_apply,sub_self]
  have hf : Function.Surjective f := fun a => ⟨s a,DFunLike.congr_fun hs a⟩
  obtain ⟨z,hz⟩ := (LTheory.rational_kernel_exact f hf y).mp hy
  have hz0 : z=0 := Subsingleton.elim _ _
  rw [hz0] at hz
  change RationalWitt.map (LTheory.kernelUnitizationMap f) 0=y at hz
  rw [map_zero] at hz
  exact sub_eq_zero.mp hz.symm

variable {I : Type*} [NonUnitalRing I] [StarRing I] [Module ℂ I]
  [IsScalarTower ℂ I I] [SMulCommClass ℂ I I] [StarModule ℂ I]

theorem rationalWitt_eq_section_of_kernel_equiv
    (f : B →⋆ₐ[ℂ] C) (s : C →⋆ₐ[ℂ] B) (hs : f.comp s=StarAlgHom.id ℂ C)
    (e : LTheory.kernelAlgebra f ≃⋆ₐ[ℂ] I) (h : Subsingleton (ReducedRationalWitt I)) (x : RationalWitt B) :
    x = RationalWitt.map (NonUnitalStarRingHom.ofClass s)
      (RationalWitt.map (NonUnitalStarRingHom.ofClass f) x) := by
  let := h
  exact rationalWitt_eq_section_of_kernel_vanishing f s hs
    (reducedRationalWittEquiv e).injective.subsingleton x

end Novikov
