module

public import Novikov.VanishingSections
public import Novikov.BottPeriodicity

@[expose] public section

noncomputable section

open Bost WithLp Matrix
open scoped Classical Matrix

namespace Novikov.Cut

variable {G A Y : Type*} [Group G] [TopologicalSpace Y] [NonUnitalNormedRing A] [NormedSpace ℂ A] [CompleteSpace A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [CStarRing A] [StarModule ℂ A]
  (α : IsometricAction ℂ G A) [α.PreservesStar]

def sectionScalarCoefficient : CutAlgebra α →⋆ₐ[ℂ] CutAlgebra α :=
  (StarAlgHom.ofId ℂ (CutAlgebra α)).comp (scalarPartEntry α)

theorem continuous_sectionScalarCoefficient : Continuous (sectionScalarCoefficient α) :=
  (continuous_algebraMap ℂ (CutAlgebra α)).comp (continuous_scalarPartEntry α)

def sectionScalarCoefficientMap : C(Y,CutAlgebra α) →⋆ₙ+* C(Y,CutAlgebra α) :=
  BottPeriodicity.functionStarMap Y (NonUnitalStarRingHom.ofClass (sectionScalarCoefficient α))
    (continuous_sectionScalarCoefficient α)

theorem sectionScalarCoefficient_fixed (a : CutAlgebra α) (h : (ofLp a).snd=0) :
    sectionScalarCoefficient α a=a := by
  apply WithLp.ofLp_injective 1
  change ofLp (algebraMap ℂ (CutAlgebra α) (ofLp a).fst)=ofLp a
  rw [WithLp.unitization_algebraMap,Unitization.algebraMap_eq_inl]
  apply Unitization.ext
  · rfl
  · exact h.symm

end Novikov.Cut

