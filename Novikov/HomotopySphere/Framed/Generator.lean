module

public import Novikov.HomotopySphere.Framed.Universe
public import Novikov.RealLocalHomology

@[expose] public section

noncomputable section

open CategoryTheory
open OAI.AlgebraicGeometry.CycleClass.Geometric

namespace Novikov.HomotopySphere

universe u

def euclideanLocalEquiv (n : ℕ) :
    localIntegralHomology (TopCat.of (Fin n → ℝ)) 0 n ≃ₗ[ℤ] ℤ :=
  (integralLocalHomologyEquiv (TopCat.of (Fin n → ℝ)) 0 n).trans
    ((RealLocalHomology.Cycles.localEquivRelative (TopCat.of (Fin n → ℝ)) 0 n).symm.trans
      (RealLocalHomology.Cycles.topIso n).toLinearEquiv)

def uliftLocalCongr (n : ℕ) :
    localIntegralHomology (TopCat.of (ULift.{u} (Fin n → ℝ))) (ULift.up 0) n ≃+
      localIntegralHomology (TopCat.of (Fin n → ℝ)) 0 n :=
  localHomologyCongr (X := TopCat.of (ULift.{u} (Fin n → ℝ))) (Y := TopCat.of (Fin n → ℝ))
    Homeomorph.ulift (ULift.up 0) (0 : Fin n → ℝ) rfl n

theorem exists_localGenerator (n : ℕ) :
    ∃ g : localIntegralHomology (TopCat.of (ULift.{u} (Fin n → ℝ))) (ULift.up 0) n,
      ∃ e : localIntegralHomology (TopCat.of (ULift.{u} (Fin n → ℝ))) (ULift.up 0) n ≃ₗ[ℤ] ℤ,
        e g = 1 := by
  let b : localIntegralHomology (TopCat.of (ULift.{u} (Fin n → ℝ))) (ULift.up 0) n ≃+ ℤ :=
    (uliftLocalCongr.{u} n).trans (euclideanLocalEquiv n).toAddEquiv
  let f : localIntegralHomology (TopCat.of (ULift.{u} (Fin n → ℝ))) (ULift.up 0) n ≃ₗ[ℤ] ℤ :=
    { b with
      map_smul' := fun m x => by
        rw [RingHom.id_apply]
        exact (congrArg b (int_smul_eq_zsmul _ m x)).trans (map_zsmul b m x) }
  exact ⟨f.symm 1, f, f.apply_symm_apply 1⟩

end Novikov.HomotopySphere
