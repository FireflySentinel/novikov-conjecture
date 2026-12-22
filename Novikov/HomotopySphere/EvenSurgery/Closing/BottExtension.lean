module

public import Novikov.HomotopySphere.EvenSurgery.Closing.ClutchingFamily

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix

namespace Novikov.HomotopySphere.EvenSurgery.Closing

theorem det_rotationExtension {N K : ℕ} (E : Matrix (Fin N) (Fin K) ℝ) (hE : Eᵀ * E = 1)
    (g : Matrix (Fin K) (Fin K) ℝ) : (rotationExtension E g).det = g.det := by
  have e : rotationExtension E g = 1 + E * ((g - 1) * Eᵀ) := by
    unfold rotationExtension
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, ← Matrix.mul_assoc]
    abel
  rw [e, det_one_add_mul_comm, Matrix.mul_assoc, hE, Matrix.mul_one, add_sub_cancel]

def rotationExtensionMap {N K : ℕ} (E : Matrix (Fin N) (Fin K) ℝ) (hE : Eᵀ * E = 1) :
    C(Matrix.specialOrthogonalGroup (Fin K) ℝ, Matrix.specialOrthogonalGroup (Fin N) ℝ) :=
  ⟨fun g => ⟨rotationExtension E g.1, mem_specialOrthogonalGroup_iff.mpr
    ⟨(mem_orthogonalGroup_iff' (Fin N) ℝ).mpr (rotationExtension_orthogonal E hE g.1
      ((mem_orthogonalGroup_iff' (Fin K) ℝ).mp (mem_specialOrthogonalGroup_iff.mp g.2).1)),
    (det_rotationExtension E hE g.1).trans (mem_specialOrthogonalGroup_iff.mp g.2).2⟩⟩,
    (continuous_rotationExtension E continuous_subtype_val).subtype_mk _⟩

def rotationFamily {Y : Type*} [TopologicalSpace Y] {N K : ℕ} (E : Matrix (Fin N) (Fin K) ℝ)
    (hE : Eᵀ * E = 1) (F : C(Y, Matrix.specialOrthogonalGroup (Fin K) ℝ)) :
    C(Y, Matrix.specialOrthogonalGroup (Fin N) ℝ) :=
  (rotationExtensionMap E hE).comp F

theorem rotationFamily_val {Y : Type*} [TopologicalSpace Y] {N K : ℕ}
    (E : Matrix (Fin N) (Fin K) ℝ) (hE : Eᵀ * E = 1)
    (F : C(Y, Matrix.specialOrthogonalGroup (Fin K) ℝ)) (y : Y) :
    (rotationFamily E hE F y : Matrix (Fin N) (Fin N) ℝ) =
      E * (F y : Matrix (Fin K) (Fin K) ℝ) * Eᵀ + (1 - E * Eᵀ) := by
  change rotationExtension E (F y).1 = _
  unfold rotationExtension
  rfl

theorem rotationFamily_eq {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z] {N K : ℕ}
    (E : Matrix (Fin N) (Fin K) ℝ) (hE : Eᵀ * E = 1)
    (F : C(Y, Matrix.specialOrthogonalGroup (Fin K) ℝ))
    (G : C(Z, Matrix.specialOrthogonalGroup (Fin K) ℝ)) {y : Y} {z : Z} (h : F y = G z) :
    rotationFamily E hE F y = rotationFamily E hE G z :=
  congrArg (rotationExtensionMap E hE) h

theorem rotationFamily_one {Y : Type*} [TopologicalSpace Y] {N K : ℕ}
    (E : Matrix (Fin N) (Fin K) ℝ) (hE : Eᵀ * E = 1)
    (F : C(Y, Matrix.specialOrthogonalGroup (Fin K) ℝ)) {y : Y} (h : F y = 1) :
    rotationFamily E hE F y = 1 :=
  (congrArg (rotationExtensionMap E hE) h).trans (Subtype.ext (rotationExtension_one E))

end Novikov.HomotopySphere.EvenSurgery.Closing
