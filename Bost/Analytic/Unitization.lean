module

public import Novikov.CrossedProduct.Unitization
public import Mathlib.Topology.Algebra.Algebra

@[expose] public noncomputable section

namespace Bost.Analytic

open WithLp

variable (𝕜 : Type*) [NormedField 𝕜] {I : Type*} [NonUnitalNormedRing I] [NormedSpace 𝕜 I]
    [IsScalarTower 𝕜 I I] [SMulCommClass 𝕜 I I]

def scalarQuotient : BanachUnitization 𝕜 I →A[𝕜] 𝕜 where
  toAlgHom := (Unitization.fstHom 𝕜 I).comp (unitizationAlgEquiv 𝕜).toAlgHom
  cont := by
    change Continuous (fun x : BanachUnitization 𝕜 I => (ofLp x).fst)
    exact continuous_fst.comp
      ((homeomorphProd 1 𝕜 I).continuous.comp
        (uniformEquiv_unitization_addEquiv_prod 𝕜 I).continuous)

def scalarSection : 𝕜 →A[𝕜] BanachUnitization 𝕜 I where
  toAlgHom := Algebra.ofId 𝕜 _
  cont := continuous_algebraMap 𝕜 _

@[simp] theorem scalarQuotient_section :
    (scalarQuotient 𝕜 (I := I)).comp (scalarSection 𝕜) =
      ContinuousAlgHom.id 𝕜 𝕜 := rfl

@[simp] theorem scalarQuotient_apply (a : BanachUnitization 𝕜 I) :
    scalarQuotient 𝕜 a = (ofLp a).fst := rfl

@[simp] theorem scalarQuotient_includeIdeal (a : I) :
    scalarQuotient 𝕜 (includeIdeal 𝕜 a) = 0 := rfl

@[simp] theorem includeIdeal_second (a : I) :
    (ofLp (includeIdeal 𝕜 a)).snd = a := rfl

theorem scalarQuotient_norm_le (a : BanachUnitization 𝕜 I) :
    ‖scalarQuotient 𝕜 a‖ ≤ ‖a‖ := by
  rw [scalarQuotient_apply, unitization_norm_def]
  exact le_add_of_nonneg_right (norm_nonneg _)

@[simp] theorem scalarSection_norm (r : 𝕜) : ‖scalarSection 𝕜 (I := I) r‖ = ‖r‖ := by
  rw [unitization_norm_def]
  change ‖r‖ + ‖(0 : I)‖ = ‖r‖
  rw [norm_zero, add_zero]

end Bost.Analytic
