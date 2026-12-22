module

public import Novikov.WallSurgery.Odd.Steps
public import Novikov.WallSurgery.Even.Inputs

@[expose] public section

noncomputable section

open Set Function Topology Matrix MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel IsPoincarePair
  op_single_smul_coverHomology)

universe u

section Algebra

variable {R : Type*} [CommRing R] {H : Type*} [AddCommGroup H] [Module Rᵐᵒᵖ H] {ι κ : Type*}
  [Fintype ι] [Fintype κ]

theorem combination_combination (v : ι → H) (M : Matrix ι κ R) (x : κ → R) :
    combination (fun l => combination v fun j => M j l) x = combination v (M *ᵥ x) := by
  simp only [combination_apply, mulVec, dotProduct, Finset.op_sum, Finset.sum_smul, Finset.smul_sum,
    smul_smul, ← op_mul]
  exact Finset.sum_comm

theorem combination_diagonal [DecidableEq ι] (v : ι → H) (p : ι → R) (i : ι) :
    combination v (fun j => diagonal p j i) = op (p i) • v i := by
  rw [combination_apply, Finset.sum_eq_single i]
  · rw [diagonal_apply_eq]
  · intro j _ hj
    rw [diagonal_apply_ne _ hj, op_zero, zero_smul]
  · exact fun h => absurd (Finset.mem_univ i) h

theorem combination_transvection [DecidableEq ι] (v : ι → H) (i j l : ι) (c : R) :
    combination v (fun m => transvection i j c m l) =
      v l + if l = j then op c • v i else 0 := by
  have h : (fun m => transvection i j c m l) =
      (fun m => (1 : Matrix ι ι R) m l) + Pi.single i (if l = j then c else 0) := by
    funext m
    rw [transvection, Matrix.add_apply, Pi.add_apply]
    congr 1
    rw [single_apply, Pi.single_apply]
    by_cases hm : m = i <;> by_cases hl : l = j <;> simp [hm, hl, eq_comm (a := i) (b := m), eq_comm (a := j) (b := l)]
  have h₁ : combination v (fun m => (1 : Matrix ι ι R) m l) = v l := by
    rw [← diagonal_one, combination_diagonal, op_one, one_smul]
  have h₂ : combination v (Pi.single i (if l = j then c else 0)) =
      op (if l = j then c else 0) • v i := by
    rw [combination_apply, Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
    · intro m _ hm
      rw [Pi.single_eq_of_ne hm, op_zero, zero_smul]
    · exact fun h => absurd (Finset.mem_univ i) h
  rw [h, map_add, h₁, h₂]
  split_ifs
  · rfl
  · rw [op_zero, zero_smul]

theorem transvectionGL_conj [DecidableEq ι] {i j : ι} (h : i ≠ j) (c : R) (P Q : GL ι R)
    (p q : ι → R) (hP : P.val = diagonal p) (hQ : Q.val = diagonal q) (hpq : ∀ t, p t * q t = 1) :
    P * transvectionGL i j h c * Q = transvectionGL i j h (p i * c * q j) := by
  refine Units.ext (Matrix.ext fun a b => ?_)
  change (P.val * transvection i j c * Q.val) a b = transvection i j (p i * c * q j) a b
  rw [hP, hQ, mul_diagonal, diagonal_mul, transvection, transvection, Matrix.add_apply,
    Matrix.add_apply, single_apply, single_apply, mul_add, add_mul]
  congr 1
  · by_cases hab : a = b
    · subst hab
      rw [one_apply_eq, mul_one, hpq]
    · rw [one_apply_ne hab, mul_zero, zero_mul]
  · by_cases hab : i = a ∧ j = b
    · rw [ite_eq_left hab, ite_eq_left hab, hab.1, hab.2]
    · rw [ite_eq_right hab, ite_eq_right hab, mul_zero, zero_mul]

theorem hyperbolicGL_mul {π : Type*} [Group π] {w : π →* ℤˣ} [DecidableEq ι]
    (C D : GL ι (OrientedGroupRing w)) :
    hyperbolicGL (C * D) = hyperbolicGL C * hyperbolicGL D := by
  refine Units.ext ?_
  rw [Units.val_mul, hyperbolicGL, hyperbolicGL, hyperbolicGL, val_blockGL, val_blockGL,
    val_blockGL, star_mul, _root_.mul_inv_rev, fromBlocks_multiply]
  simp

theorem hyperbolicGL_one {π : Type*} [Group π] {w : π →* ℤˣ} [DecidableEq ι] :
    hyperbolicGL (1 : GL ι (OrientedGroupRing w)) = 1 := by
  refine Units.ext ?_
  rw [hyperbolicGL, val_blockGL, star_one, inv_one, Units.val_one, fromBlocks_one, Units.val_one]

end Algebra

section Obstruction

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y} {ι κ : Type} [Fintype ι]
  [DecidableEq ι] [Fintype κ] [DecidableEq κ]

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "Λ" => OrientedGroupRing w

variable {P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U (A : Set Y) ξ k z}

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem changes_one : Changes P (1 : GL ι Λ) := by
  intro f hf
  refine ⟨f, hf, funext fun i => ?_, ?_⟩
  · change _ = combination (coreClass f) fun j => (1 : Matrix ι ι Λ) j i
    rw [← diagonal_one, combination_diagonal, op_one, one_smul]
  · rw [star_one, inv_one, hyperbolicGL_one]
    refine (Submodule.ext fun x => ?_).symm
    change (1 : Matrix (ι ⊕ ι) (ι ⊕ ι) Λ) *ᵥ x ∈ hf.relations ↔ _
    rw [one_mulVec]

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem Changes.mul {E₁ E₂ : GL ι Λ} (h₁ : Changes P E₁) (h₂ : Changes P E₂) :
    Changes P (E₁ * E₂) := by
  intro f hf
  obtain ⟨g, hg, hc, hr⟩ := h₁ f hf
  obtain ⟨g', hg', hc', hr'⟩ := h₂ g hg
  refine ⟨g', hg', ?_, ?_⟩
  · rw [hc', hc]
    exact funext fun i => combination_combination (coreClass f) E₁.val fun j => E₂.val j i
  · rw [hr', hr, star_mul, _root_.mul_inv_rev, hyperbolicGL_mul]
    refine Submodule.ext fun x => ?_
    change (hyperbolicGL (star E₁)⁻¹).val *ᵥ ((hyperbolicGL (star E₂)⁻¹).val *ᵥ x) ∈
      hf.relations ↔
        ((hyperbolicGL (star E₁)⁻¹).val * (hyperbolicGL (star E₂)⁻¹).val) *ᵥ x ∈ hf.relations
    rw [mulVec_mulVec]

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem changes_deck (c : ι → Multiplicative (Fin d → ℤ)) :
    Changes P (diagonalUnitGL fun i => groupUnit (c i)⁻¹) := by
  intro f hf
  refine ⟨_, hf.translate c, funext fun i => ?_, hf.relations_translate c⟩
  change _ = combination (coreClass f) fun j =>
    (diagonal fun i => ((groupUnit (c i)⁻¹ : Λˣ) : Λ)) j i
  rw [combination_diagonal]
  have h := op_single_smul_coverHomology («w» := w) (U := U) (φ := P.map) (k := k) (c i)⁻¹
    (coreClass f i)
  rw [inv_inv] at h
  refine Eq.trans ?_ h.symm
  change (inducedMap ℤ ((translate _ (c i)).comp ((f i).comp (coreSphere k)))).homologyMap k
    (Even.sphereClass k) = _
  rw [inducedMap_comp, ChainMap.homologyMap_comp]
  rfl

end Obstruction

end Novikov.WallSurgery.Odd
