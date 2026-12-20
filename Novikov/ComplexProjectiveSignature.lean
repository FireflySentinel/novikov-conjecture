module

public import Novikov.ComplexProjectiveHomology
public import Novikov.TensorSignature

@[expose] public section

noncomputable section

open CategoryTheory LinearMap
open scoped Classical

namespace Novikov

theorem rationalBilinSignature_rank_one {V : Type} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (B : LinearMap.BilinForm ℚ V) (hB : B.Nondegenerate)
    (hS : B.IsSymm) (hr : Module.finrank ℚ V = 1) (v : V) (hv : v ≠ 0) :
    rationalBilinSignature B hB hS = realSignInteger (B v v : ℝ) := by
  let b := FiniteDimensional.basisSingleton Unit hr v hv
  have ho : B.iIsOrtho b := by
    intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))
  rw [rationalBilinSignature_orthogonal B hB hS b ho]
  simp [b]

theorem rationalBilinForm_rank_one_self_ne_zero {V : Type} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (B : LinearMap.BilinForm ℚ V) (hB : B.Nondegenerate)
    (hr : Module.finrank ℚ V = 1) (v : V) (hv : v ≠ 0) :
    B v v ≠ 0 := by
  intro h
  apply hv
  apply hB.1
  intro w
  obtain ⟨a, rfl⟩ := (finrank_eq_one_iff_of_nonzero' v hv).mp hr w
  rw [map_smul, h, smul_zero]

theorem complexProjectiveMiddleCohomology_finrank {k : ℕ} (M : ClosedOrientedManifold.{0} (4*k))
    (e : M.space ≃ₜ complexProjectiveTop (2*k)) :
    Module.finrank ℚ (rationalCohomology M.space (2*k)) = 1 := by
  let E := (rationalHomologyEquivOfHomotopy e.toHomotopyEquiv (2*k)).trans
    (complexProjectiveHomologyEvenEquiv (2*k) k (by omega))
  change Module.finrank ℚ (Module.Dual ℚ (rationalHomology M.space (2*k))) = 1
  rw [Subspace.dual_finrank_eq, E.finrank_eq, Module.finrank_self]

theorem ordinarySignature_complexProjective_abs {k : ℕ} (M : ClosedOrientedManifold.{0} (4*k))
    (e : M.space ≃ₜ complexProjectiveTop (2*k)) :
    ordinarySignature M = 1 ∨ ordinarySignature M = -1 := by
  let := M.rationalCohomology_finiteDimensional (2*k)
  have hr := complexProjectiveMiddleCohomology_finrank M e
  let b := Module.basisUnique Unit hr
  let v := b ()
  have hv : v ≠ 0 := b.ne_zero ()
  let B := rationalIntersectionForm M (2*k) (by omega)
  have hB := rationalIntersectionForm_nondegenerate M (2*k) (by omega)
  have hS := rationalIntersectionForm_symmetric M
  change rationalBilinSignature B hB hS = 1 ∨ rationalBilinSignature B hB hS = -1
  rw [rationalBilinSignature_rank_one B hB hS hr v hv]
  have h := rationalBilinForm_rank_one_self_ne_zero B hB hr v hv
  have h' : (B v v : ℝ) ≠ 0 := by exact_mod_cast h
  rcases lt_or_gt_of_ne h' with hn | hp
  · right
    simp [realSignInteger, hn, not_lt.mpr hn.le]
  · left
    simp [realSignInteger, hp]

end Novikov
