module

public import Novikov.GradedPairing
public import Novikov.TransferRate

@[expose] public section

noncomputable section

open Bost WithLp
open scoped Classical Matrix Matrix.Norms.Operator

namespace Novikov.Cut

variable {G A : Type*} [Group G] [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}

local notation "B" => CutAlgebra α

def retainCrossed (S : Set G) (a : CrossedProduct α) : CrossedProduct α :=
  CrossedProduct.mk (fun g => if g ∈ S then a g else 0)
    (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun g => by split <;> simp) a.summable_norm)

def retainEntry (S : Set G) (a : B) : B :=
  toLp 1 (⟨if 1 ∈ S then (ofLp a).fst else 0,
    retainCrossed S (ofLp a).snd⟩ : Unitization ℂ (CrossedProduct α))

@[simp] theorem retainEntry_fst (S : Set G) (a : B) :
    (ofLp (retainEntry S a)).fst = if 1 ∈ S then (ofLp a).fst else 0 := rfl

@[simp] theorem retainEntry_snd (S : Set G) (a : B) (g : G) :
    (ofLp (retainEntry S a)).snd g = if g ∈ S then (ofLp a).snd g else 0 := rfl

theorem retainEntry_supported (S : Set G) (a : B) : EntrySupported S (retainEntry S a) := by
  constructor
  · intro h
    by_contra hn
    simp [hn] at h
  · intro g hg
    simp [hg]

def retainLinear (S : Set G) : B →ₗ[ℂ] B where
  toFun := retainEntry S
  map_add' a b := by
    apply ofLp_injective 1
    apply Unitization.ext
    · by_cases h : 1 ∈ S <;> simp [h]
    · ext g
      by_cases h : g ∈ S <;> simp [h]
  map_smul' c a := by
    apply ofLp_injective 1
    apply Unitization.ext
    · by_cases h : 1 ∈ S <;> simp [h]
    · ext g
      by_cases h : g ∈ S <;> simp [h]

theorem retainEntry_star [α.PreservesStar] {S T : Set G}
    (h : ∀ g, g ∈ S ↔ g⁻¹ ∈ T) (a : B) :
    star (retainEntry S a) = retainEntry T (star a) := by
  apply ofLp_injective 1
  apply Unitization.ext
  · have hh : (1:G) ∈ S ↔ 1 ∈ T := by simpa using h 1
    by_cases h₁ : 1 ∈ S
    · simp [h₁, hh.mp h₁]
    · simp [h₁, mt hh.mpr h₁]
  · ext g
    have hh : g⁻¹ ∈ S ↔ g ∈ T := by simpa using h g⁻¹
    by_cases hg : g ∈ T <;> simp [CrossedProduct.star_apply, hh, hg]

variable {d : Type*} [Fintype d]

local notation "D" => Matrix d d B

def retainBlock (S : Set G) (a : D) : D := a.map (retainEntry S)

omit [Fintype d] in
theorem retainBlock_scalar (S : Set G) (a : D) :
    scalarBlock (retainBlock S a) = if 1 ∈ S then scalarBlock a else 0 := by
  ext i j
  split <;> simp_all [scalarBlock, retainBlock]

omit [Fintype d] in
theorem retainBlock_coeff (S : Set G) (a : D) (g : G) :
    coeffBlock (retainBlock S a) g = if g ∈ S then coeffBlock a g else 0 := by
  ext i j
  split <;> simp_all [coeffBlock, retainBlock]

theorem cNorm_zero : cNorm (0 : Matrix d d A) = 0 := by
  let _ := CStarAlgebra.spectralOrder A
  let _ := CStarAlgebra.spectralOrderedRing A
  exact norm_zero

theorem blockNorm_retain_le (S : Set G) (a : D) :
    blockNorm (retainBlock S a) ≤ blockNorm a := by
  refine add_le_add ?_ ((summable_cNorm_coeff _).tsum_le_tsum ?_ (summable_cNorm_coeff _))
  · rw [retainBlock_scalar]
    split
    · exact le_rfl
    · rw [cNorm_zero]; exact cNorm_nonneg _
  · intro g
    rw [retainBlock_coeff]
    split
    · exact le_rfl
    · rw [cNorm_zero]; exact cNorm_nonneg _

omit [Fintype d] in
theorem retainBlock_star [α.PreservesStar] {S T : Set G}
    (h : ∀ g, g ∈ S ↔ g⁻¹ ∈ T) (a : D) :
    star (retainBlock S a) = retainBlock T (star a) := by
  ext i j
  exact retainEntry_star h (a j i)

variable [DecidableEq d]

theorem scalar_mul_retainBlock (C : Matrix d d ℂ) (S : Set G) (a : D) :
    scalarLift α C * retainBlock S a = retainBlock S (scalarLift α C * a) := by
  ext i j
  change (∑ k, algebraMap ℂ B (C i k) * (retainLinear S (a k j) : B)) =
    retainLinear S (∑ k, algebraMap ℂ B (C i k) * a k j)
  simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, map_sum, map_smul]

theorem retainBlock_mul_scalar (C : Matrix d d ℂ) (S : Set G) (a : D) :
    retainBlock S a * scalarLift α C = retainBlock S (a * scalarLift α C) := by
  ext i j
  change (∑ k, (retainLinear S (a i k) : B) * algebraMap ℂ B (C k j)) =
    retainLinear S (∑ k, a i k * algebraMap ℂ B (C k j))
  simp only [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, map_sum, map_smul]

omit [Fintype d] [DecidableEq d] in
theorem retainBlock_neg (S : Set G) (a : D) : retainBlock S (-a) = -retainBlock S a := by
  ext i j
  exact map_neg (retainLinear S) (a i j)

variable {X : Type*}

local notation "T" => Matrix (X × X) (X × X) D

def retain (S : X × X → X × X → Set G) (a : T) : T :=
  Matrix.of fun i j => retainBlock (S i j) (a i j)

omit [DecidableEq d] in
theorem retain_pairNorm_le [Fintype X] (S : X × X → X × X → Set G) (a : T) :
    pairNorm (retain S a) ≤ pairNorm a := by
  apply domNorm_mono
  intro i j
  simp only [Matrix.map_apply, Real.norm_of_nonneg (blockNorm_nonneg _)]
  exact blockNorm_retain_le _ _

variable [DecidableEq X] [Fintype X]

theorem retain_orthogonal [α.PreservesStar]
    (deg : X → ZMod 2) (C : Matrix d d ℂ) (S : X × X → X × X → Set G)
    (hS : ∀ i j g, g ∈ S i j ↔ g⁻¹ ∈ S j.swap i.swap)
    (a : T) (ha : star a * transferPairing α deg C = transferPairing α deg C * a) :
    star (retain S a) * transferPairing α deg C = transferPairing α deg C * retain S a := by
  apply Matrix.ext
  intro i j
  have he := congrFun (congrFun ha i) j
  simp only [transferPairing, mul_pair_apply, pair_mul_apply] at he ⊢
  change star (a j.swap i) * signed deg j (scalarLift α C) =
    signed deg i (scalarLift α C) * a i.swap j at he
  change star (retainBlock (S j.swap i) (a j.swap i)) * signed deg j (scalarLift α C) =
    signed deg i (scalarLift α C) * retainBlock (S i.swap j) (a i.swap j)
  have ht : ∀ g, g ∈ S j.swap i ↔ g⁻¹ ∈ S i.swap j := by
    simpa only [Prod.swap_swap] using hS j.swap i
  rw [retainBlock_star ht]
  have hm := congrArg (retainBlock (S i.swap j)) he
  unfold signed at hm ⊢
  split_ifs at hm ⊢ <;>
    simpa only [neg_mul, mul_neg, retainBlock_neg, scalar_mul_retainBlock,
      retainBlock_mul_scalar] using hm

end Novikov.Cut
