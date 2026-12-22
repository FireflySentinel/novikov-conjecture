module

public import Novikov.WallSurgery.Realization.FramingHomotopy

@[expose] public section

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {η : ProjectionBundle M} {s : ℕ}

def StableFraming.outMap (F : StableFraming I η s) (B : (Fin s → ℝ) ≃L[ℝ] (Fin s → ℝ)) :
    StableFraming I η s where
  toFun x := ((ContinuousLinearEquiv.refl ℝ E).prodCongr
    ((ContinuousLinearEquiv.refl ℝ (Fin η.rank → ℝ)).prodCongr B)).toContinuousLinearMap.comp
      (F.toFun x)
  continuous := ((ContinuousLinearEquiv.refl ℝ E).prodCongr
    ((ContinuousLinearEquiv.refl ℝ (Fin η.rank → ℝ)).prodCongr B)).continuous.comp F.continuous
  apply_proj x v w u := congrArg ((ContinuousLinearEquiv.refl ℝ E).prodCongr
    ((ContinuousLinearEquiv.refl ℝ (Fin η.rank → ℝ)).prodCongr B)) (F.apply_proj x v w u)
  bijOn x := (((ContinuousLinearEquiv.refl ℝ E).prodCongr
    ((ContinuousLinearEquiv.refl ℝ (Fin η.rank → ℝ)).prodCongr B)).bijective.bijOn_univ).comp
      (F.bijOn x)

def StableFraming.HomotopicAlong (F G : StableFraming I η s) (Z : Set M)
    (B : unitInterval → (Fin s → ℝ) ≃L[ℝ] (Fin s → ℝ)) : Prop :=
  ∃ Φ : unitInterval → StableFraming I η s, Φ 0 = F ∧ Φ 1 = G ∧
    (Continuous fun p : unitInterval × TangentBundle I M × (Fin η.amb → ℝ) × (Fin s → ℝ) =>
      (Φ p.1).toFun p.2.1.proj (p.2.1.2, p.2.2)) ∧
    ∀ τ, ∀ x ∈ Z, (Φ τ).toFun x = (F.outMap (B τ)).toFun x

def halfPath {n : ℕ} (i : Fin n) (τ : unitInterval) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  (LinearEquiv.piCongrRight fun j => LinearEquiv.smulOfUnit
    (Units.mk0 (if j = i then 1 - (τ : ℝ) / 2 else 1) (by
      split_ifs
      · have := τ.2.2
        exact (by linarith : (0 : ℝ) < 1 - (τ : ℝ) / 2).ne'
      · exact one_ne_zero))).toContinuousLinearEquiv

theorem halfPath_apply {n : ℕ} (i : Fin n) (τ : unitInterval) (c : Fin n → ℝ) (j : Fin n) :
    halfPath i τ c j = (if j = i then 1 - (τ : ℝ) / 2 else 1) * c j :=
  rfl

theorem halfPath_zero {n : ℕ} (i : Fin n) (c : Fin n → ℝ) : halfPath i 0 c = c := by
  funext j
  rw [halfPath_apply, Set.Icc.coe_zero, zero_div, sub_zero, ite_self, one_mul]

theorem continuous_halfPath {n : ℕ} (i : Fin n) :
    Continuous fun p : unitInterval × (Fin n → ℝ) => halfPath i p.1 p.2 := by
  refine continuous_pi fun j => ?_
  simp only [halfPath_apply]
  split_ifs
  · fun_prop
  · fun_prop

end Novikov.WallSurgery.Normal
