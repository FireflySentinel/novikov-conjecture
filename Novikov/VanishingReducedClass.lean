module

public import Novikov.VanishingScalarCoefficient
public import Novikov.ReducedWittContinuity

@[expose] public section

noncomputable section

open Bost WithLp
open scoped TensorProduct

namespace Novikov.Cut

variable {G A : Type*} [Group G] [NonUnitalCStarAlgebra A]
  (α : IsometricAction ℂ G A) [α.PreservesStar]

theorem reducedWitt_vanishes_of_scalar_forms
    (h : ∀ b : HermitianForm (CutAlgebra α),
      RationalWitt.map (NonUnitalStarRingHom.ofClass (sectionScalarCoefficient α)) (RationalWitt.of b) = RationalWitt.of b) :
    Subsingleton (ReducedRationalWitt (CrossedProduct α)) := by
  let g := NonUnitalStarRingHom.ofClass (sectionScalarCoefficient α)
  have hfix : RationalWitt.map g = LinearMap.id := by
    apply RationalWitt.hom_ext
    intro q b
    have hb := h b
    simp only [RationalWitt.of,RationalWitt.map_tmul] at hb
    have he := congrArg (TensorProduct.map (q • (LinearMap.id : ℚ →ₗ[ℤ] ℚ))
      (LinearMap.id : Witt (CutAlgebra α) →ₗ[ℤ] Witt (CutAlgebra α))) hb
    simp only [TensorProduct.map_tmul,LinearMap.smul_apply,LinearMap.id_apply,smul_eq_mul,mul_one] at he
    rw [RationalWitt.map_tmul,LinearMap.id_apply]
    exact he
  let e := banachUnitizationEquiv (A := CrossedProduct α)
  apply subsingleton_of_forall_eq 0
  intro x
  let y := RationalWitt.map e.symm.toNonUnitalStarRingHom x.val
  let a := NonUnitalStarRingHom.ofClass (scalarPartEntry α)
  let s := NonUnitalStarRingHom.ofClass (StarAlgHom.ofId ℂ (CutAlgebra α))
  have hcomp : a.comp e.symm.toNonUnitalStarRingHom=augmentation (CrossedProduct α) := by
    apply NonUnitalStarRingHom.ext
    intro u
    rfl
  have hy : RationalWitt.map a y=0 := by
    change RationalWitt.map a (RationalWitt.map e.symm.toNonUnitalStarRingHom x.val)=0
    rw [← LinearMap.comp_apply,← RationalWitt.map_comp,hcomp]
    exact LinearMap.mem_ker.mp x.property
  have hg : g=s.comp a := rfl
  have hy' : RationalWitt.map g y=0 := by
    rw [hg,RationalWitt.map_comp,LinearMap.comp_apply,hy,map_zero]
  have hy0 : y=0 := by simpa [hfix] using hy'
  apply Subtype.ext
  have hh := RationalWitt.map_inverse e.symm x.val
  change RationalWitt.map e.toNonUnitalStarRingHom y=x.val at hh
  rw [hy0,map_zero] at hh
  exact hh.symm

end Novikov.Cut
