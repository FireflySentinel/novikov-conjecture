module

public import Novikov.PuncturedPlane
public import Mathlib.Topology.Algebra.Module.Equiv.Pi

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

def puncturedLinearHomeomorph {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (e : E ≃L[ℝ] F) : puncturedSpace E ≃ₜ puncturedSpace F where
  toFun x := ⟨e x.1,fun h => x.2 (e.injective (h.trans e.map_zero.symm))⟩
  invFun y := ⟨e.symm y.1,fun h => y.2 (e.symm.injective (h.trans e.symm.map_zero.symm))⟩
  left_inv _ := Subtype.ext (e.symm_apply_apply _)
  right_inv _ := Subtype.ext (e.apply_symm_apply _)
  continuous_toFun := (e.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.continuous.comp continuous_subtype_val).subtype_mk _

abbrev puncturedEuclideanSpace (d : ℕ) := TopCat.of (puncturedSpace (Fin d → ℝ))

def puncturedEuclideanSuccHomeomorph (d : ℕ) : puncturedSpace (Fin (d+1) → ℝ) ≃ₜ puncturedSpace (ℝ × (Fin d → ℝ)) :=
  puncturedLinearHomeomorph (Fin.consEquivL ℝ (fun _ : Fin (d+1) => ℝ)).symm

def puncturedEuclideanHomologyShift (d n : ℕ) :
    rationalHomology (puncturedEuclideanSpace (d+1)) (n+2) ≃ₗ[ℚ] rationalHomology (puncturedEuclideanSpace d) (n+1) :=
  (rationalHomologyEquivOfHomotopy (puncturedEuclideanSuccHomeomorph d).toHomotopyEquiv (n+2)).trans
    (puncturedProductHomologyShift (Fin d → ℝ) n)

def puncturedEuclideanOneHomeomorph : puncturedSpace (Fin 1 → ℝ) ≃ₜ puncturedReal :=
  puncturedLinearHomeomorph (ContinuousLinearEquiv.piUnique ℝ (fun _ : Fin 1 => ℝ))

def puncturedEuclideanOneHomologyZeroEquiv : rationalHomology (puncturedEuclideanSpace 1) 0 ≃ₗ[ℚ] (Bool → ℚ) :=
  (rationalHomologyEquivOfHomotopy puncturedEuclideanOneHomeomorph.toHomotopyEquiv 0).trans puncturedRealHomologyZeroEquiv

theorem puncturedEuclideanOneHomologySuccIsZero (n : ℕ) : IsZero (rationalHomology (puncturedEuclideanSpace 1) (n+1)) :=
  IsZero.of_iso (puncturedRealHomologySuccIsZero n) (rationalHomologyEquivOfHomotopy puncturedEuclideanOneHomeomorph.toHomotopyEquiv (n+1)).toModuleIso

def puncturedEuclideanTwoHomologyOneEquiv : rationalHomology (puncturedEuclideanSpace 2) 1 ≃ₗ[ℚ] ℚ :=
  (rationalHomologyEquivOfHomotopy (puncturedLinearHomeomorph (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).toHomotopyEquiv 1).trans puncturedPlaneHomologyOneEquiv

def puncturedEuclideanTopHomologyEquiv (n : ℕ) : rationalHomology (puncturedEuclideanSpace (n+2)) (n+1) ≃ₗ[ℚ] ℚ := by
  induction n with
  | zero => exact puncturedEuclideanTwoHomologyOneEquiv
  | succ n ih => exact (puncturedEuclideanHomologyShift (n+2) n).trans ih

theorem puncturedEuclideanPathConnected (n : ℕ) : PathConnectedSpace (puncturedSpace (Fin (n+2) → ℝ)) := by
  have h : ∃ x : Fin (n+1) → ℝ, x ≠ 0 := ⟨fun _ => 1,fun he => one_ne_zero (congrFun he 0)⟩
  have : PathConnectedSpace (puncturedSpace (ℝ × (Fin (n+1) → ℝ))) := puncturedProductPathConnected _ h
  exact (puncturedEuclideanSuccHomeomorph (n+1)).symm.pathConnectedSpace

def puncturedEuclideanHomologyZeroEquiv (n : ℕ) : rationalHomology (puncturedEuclideanSpace (n+2)) 0 ≃ₗ[ℚ] ℚ := by
  have : PathConnectedSpace (puncturedSpace (Fin (n+2) → ℝ)) := puncturedEuclideanPathConnected n
  exact (asIso ((TopCat.toSSet.obj (puncturedEuclideanSpace (n+2))).homology₀ε rationalCoefficient)).toLinearEquiv.trans ULift.moduleEquiv

theorem puncturedEuclideanHomologyOffTop (n k : ℕ) (hne : k+1 ≠ n) :
    IsZero (rationalHomology (puncturedEuclideanSpace (n+1)) (k+1)) := by
  induction n generalizing k with
  | zero => exact puncturedEuclideanOneHomologySuccIsZero k
  | succ n ih =>
    cases k with
    | zero =>
      have hn : n ≠ 0 := by omega
      obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have : PathConnectedSpace (puncturedSpace (Fin (m+2) → ℝ)) := puncturedEuclideanPathConnected m
      have hi := puncturedProductHomologyOneIsZero (Fin (m+2) → ℝ)
      exact IsZero.of_iso hi (rationalHomologyEquivOfHomotopy
        (puncturedEuclideanSuccHomeomorph (m+2)).toHomotopyEquiv 1).toModuleIso
    | succ k =>
      have hne' : k+1 ≠ n := by omega
      exact IsZero.of_iso (ih k hne') (puncturedEuclideanHomologyShift (n+1) k).toModuleIso

end Novikov
