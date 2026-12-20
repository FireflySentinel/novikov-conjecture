module

public import NovikovDefinitions.Column

public import Novikov.Column
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Star.Module
public import Mathlib.Algebra.Algebra.Opposite
public import Mathlib.Basic.Real.Star
public import Mathlib.Tactic.Abel

@[expose] public section

noncomputable section

namespace Novikov.Column

variable {R E F : Type*} [Ring R] [Algebra ℝ R] [AddCommGroup E] [AddCommGroup F]
  [Module R E] [Module R F] [Module ℝ E] [Module ℝ F] [IsScalarTower ℝ R E]
  [IsScalarTower ℝ R F]

local notation "½" => (1 / 2 : ℝ)

variable (a : E →ₗ[R] F) (d : F →ₗ[R] E)

omit [Module ℝ E] [IsScalarTower ℝ R E] in
theorem W_apply (x : E) :
    W a d x = (r a d x, ½ • a (r a d x), a x + ½ • a (r a d x)) := by
  simp [W, thirdIn, auxCol, Prod.mk_add_mk]

omit [Module ℝ F] [IsScalarTower ℝ R F] in
theorem Wdag_apply (z : E × F × F) :
    Wdag a d z = d z.2.2 + r a d (z.1 + ½ • d (z.2.2 - z.2.1)) := by
  simp [Wdag, thirdOut, auxRow]

theorem Wdag_W : (Wdag a d).comp (W a d) = LinearMap.id := by
  ext x
  rw [LinearMap.comp_apply, W_apply, Wdag_apply]
  simp only [r, LinearMap.sub_apply, Module.End.one_apply, LinearMap.comp_apply,
    LinearMap.id_apply, add_sub_cancel_right, map_add, map_sub, LinearMap.map_smul_of_tower]
  module

omit [Module ℝ E] [Module ℝ F] [IsScalarTower ℝ R E] [IsScalarTower ℝ R F] [Algebra ℝ R] in
theorem through_r (b : E →ₗ[R] E × F) (c : E × F →ₗ[R] E) :
    b.comp ((r a d).comp c) ∈ defects a d := by
  let i := LinearMap.inl R E F
  let p := LinearMap.fst R E F
  have hr : blockL F (r a d) ∈ defects a d := TwoSidedIdeal.subset_span (by simp)
  have h := (defects a d).mul_mem_left (b.comp p) _
    ((defects a d).mul_mem_right _ (i.comp c) hr)
  exact h

omit [Module ℝ E] [Module ℝ F] [IsScalarTower ℝ R E] [IsScalarTower ℝ R F] [Algebra ℝ R] in
theorem through_s (b : F →ₗ[R] E × F) (c : E × F →ₗ[R] F) :
    b.comp ((s a d).comp c) ∈ defects a d := by
  let i := LinearMap.inr R E F
  let p := LinearMap.snd R E F
  have hs : blockR E (s a d) ∈ defects a d := TwoSidedIdeal.subset_span (by simp)
  have h := (defects a d).mul_mem_left (b.comp p) _
    ((defects a d).mul_mem_right _ (i.comp c) hs)
  exact h

theorem projDiff_decomp :
    projDiff a d =
      (auxCol a).comp ((r a d).comp (Wdag a d)) +
      ((thirdIn R E F).comp a).comp ((r a d).comp (auxRow d)) -
      (thirdIn R E F).comp ((s a d).comp (thirdOut R E F)) := by
  apply LinearMap.ext
  intro z
  simp only [projDiff, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply]
  conv_lhs => rw [W, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  simp only [Wdag, s, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    Module.End.one_apply, map_add, map_sub]
  abel

theorem blocks_mem (b : E × F × F →ₗ[R] E × F) (c : E × F →ₗ[R] E × F × F) :
    b.comp ((projDiff a d).comp c) ∈ defects a d := by
  rw [projDiff_decomp, LinearMap.sub_comp, LinearMap.add_comp, LinearMap.comp_sub,
    LinearMap.comp_add]
  exact (defects a d).sub_mem ((defects a d).add_mem
    (through_r a d (b.comp (auxCol a)) ((Wdag a d).comp c))
    (through_r a d (b.comp ((thirdIn R E F).comp a)) ((auxRow d).comp c)))
    (through_s a d (b.comp (thirdIn R E F)) ((thirdOut R E F).comp c))

end Novikov.Column

namespace Novikov

open MulOpposite

variable {R E F : Type*} [Ring R] [Algebra ℝ R] [StarRing R] [AddCommGroup E]
  [AddCommGroup F] [Module Rᵐᵒᵖ E] [Module Rᵐᵒᵖ F] [Module ℝ E] [Module ℝ F]
  [IsScalarTower ℝ Rᵐᵒᵖ E] [IsScalarTower ℝ Rᵐᵒᵖ F]

namespace Column

theorem adjoint (B : NonsingularHermitian R E) (C : NonsingularHermitian R F)
    (a : E →ₗ[Rᵐᵒᵖ] F) (d : F →ₗ[Rᵐᵒᵖ] E)
    (h : ∀ x y, C.form (a x) y = B.form x (d y)) (x : E) (z : E × F × F) :
    orthogonal B C (W a d x) z = B.form x (Wdag a d z) := by
  have hd (u : F) (v : E) : B.form (d u) v = C.form u (a v) := by
    rw [← B.symmetry, ← h, C.symmetry]
  have hr (u v : E) : B.form (r a d u) v = B.form u (r a d v) := by
    simp only [r, LinearMap.sub_apply, Module.End.one_apply, LinearMap.comp_apply,
      map_sub, hd, h]
  rw [W_apply, Wdag_apply]
  simp only [orthogonal, map_add, map_sub, map_smul, LinearMap.smul_apply,
    LinearMap.add_apply, h, hr, LinearMap.map_smul_of_tower]
  simp only [r, LinearMap.sub_apply, Module.End.one_apply, LinearMap.comp_apply,
    map_sub, smul_sub]
  abel

end Column

end Novikov
