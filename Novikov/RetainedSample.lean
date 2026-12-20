module

public import Novikov.Transfer
public import Novikov.Sampling

@[expose] public section

noncomputable section

open Bost WithLp Filter MeasureTheory
open scoped Classical Matrix.Norms.Operator

namespace Novikov.Cut

variable {G A d X : Type*} [Group G] [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}

local notation "B" => CutAlgebra α
local notation "D" => Matrix d d B
local notation "T" => TransferMatrix α X d

theorem retain_single (S : Set G) (g : G) {a : B} (ha : EntrySupported {g} a) :
    retainEntry S a = if g ∈ S then a else 0 := by
  apply ofLp_injective 1
  apply Unitization.ext
  · by_cases hs : (ofLp a).fst = 0
    · split_ifs <;> simp [hs]
    · have hg : 1 = g := ha.1 hs
      subst g
      split_ifs <;> simp_all
  · ext k
    by_cases hk : k = g
    · subst k
      by_cases h : g ∈ S <;> simp [h]
    · have h₀ := ha.2 k (show k ∉ ({g} : Set G) from hk)
      split_ifs <;> simp [h₀]

theorem norm_retain_entry (S : Set G) (a : B) : ‖retainEntry S a‖ ≤ ‖a‖ := by
  rw [unitization_norm_def, unitization_norm_def, CrossedProduct.norm_eq_tsum,
    CrossedProduct.norm_eq_tsum]
  apply add_le_add
  · rw [retainEntry_fst]
    split <;> simp
  · refine (CrossedProduct.summable_norm _).tsum_le_tsum ?_ (CrossedProduct.summable_norm _)
    intro g
    rw [retainEntry_snd]
    split <;> simp

theorem retainEntry_real (S : Set G) (r : ℝ) (a : B) :
    retainEntry S (r • a) = r • retainEntry S a :=
  map_smul (retainLinear S) (r:ℂ) a

theorem retainBlock_single (S : Set G) (g : G) {a : D}
    (ha : ∀ i j, EntrySupported {g} (a i j)) :
    retainBlock S a = if g ∈ S then a else 0 := by
  ext i j
  rw [retainBlock, Matrix.map_apply, retain_single S g (ha i j)]
  split <;> rfl

theorem retainBlock_real (S : Set G) (r : ℝ) (a : D) :
    retainBlock S (r • a) = r • retainBlock S a := by
  ext i j
  exact retainEntry_real S r (a i j)

variable [Fintype d] [Fintype X]

theorem norm_retain_block (S : Set G) (a : D) : ‖retainBlock S a‖ ≤ ‖a‖ := by
  apply row_bound_op (norm_nonneg _)
  intro i
  exact (Finset.sum_le_sum fun j _ => norm_retain_entry S (a i j)).trans (norm_row_le_op a i)

theorem norm_retain (S : X × X → X × X → Set G) (a : T) : ‖retain S a‖ ≤ ‖a‖ := by
  apply row_bound_op (norm_nonneg _)
  intro i
  exact (Finset.sum_le_sum fun j _ => norm_retain_block (S i j) (a i j)).trans (norm_row_le_op a i)

def retainCLM (S : X × X → X × X → Set G) : T →L[ℝ] T :=
  LinearMap.mkContinuous
    { toFun := retain S
      map_add' := fun a b => by
        ext i j k l
        exact map_add (retainLinear (S i j)) (a i j k l) (b i j k l)
      map_smul' := fun r a => by
        apply Matrix.ext
        intro i j
        exact retainBlock_real (S i j) r (a i j) }
    1 (fun a => by rw [one_mul]; exact norm_retain S a)

@[simp] theorem retainCLM_apply (S : X × X → X × X → Set G) (a : T) :
    retainCLM S a = retain S a := rfl

def discardCLM (S : X × X → X × X → Set G) : T →L[ℝ] T :=
  ContinuousLinearMap.id ℝ T - retainCLM S

theorem discardCLM_apply (S : X × X → X × X → Set G) (a : T) :
    discardCLM S a = a - retain S a := rfl

def filterRows (P : X → X → Prop) (L : Matrix X X ℝ) : Matrix X X ℝ :=
  Matrix.of fun i j => if P i j then L i j else 0

theorem filterRows_norm_le (P : X → X → Prop) (L : Matrix X X ℝ) :
    ‖filterRows P L‖ ≤ ‖L‖ := by
  refine row_bound_op (norm_nonneg _) _ fun i => ?_
  refine le_trans ?_ (norm_row_le_op L i)
  apply Finset.sum_le_sum
  intro j _
  by_cases h : P i j <;> simp [filterRows, h]

theorem failed_filterRows_norm_le {P : X → X → Prop} {bad : X → Prop} {L : Matrix X X ℝ}
    (h : ∀ i j, L i j ≠ 0 → ¬P i j → bad i) :
    ‖L - filterRows P L‖ ≤ ‖filterRows (fun i _ => bad i) L‖ := by
  refine row_bound_op (norm_nonneg _) _ fun i => ?_
  refine le_trans ?_ (norm_row_le_op (filterRows (fun i _ => bad i) L) i)
  apply Finset.sum_le_sum
  intro j _
  by_cases hz : L i j = 0
  · simp [filterRows, hz]
  by_cases hij : P i j
  · simp [filterRows, hij]
  · simp [filterRows, hij, h i j hz hij]

open Sampling

namespace SamplePosition

variable {m : ℕ} (s : SamplePosition X G m)

omit [Fintype X] in
theorem retain_tensor (r : ℝ) (g : G) (L R : Matrix X X ℝ) (a : D)
    (ha : ∀ i j, EntrySupported {g} (a i j)) :
    retain (s.keep r) (pairedTensor L R a) =
      pairedTensor (filterRows (fun i j => s.keepOne r i j g) L)
        (filterRows (fun i j => s.keepOne r j i g) R) a := by
  apply Matrix.ext
  intro i j
  simp only [retain, pairedTensor, Matrix.of_apply, retainBlock_real, retainBlock_single _ g ha,
    keep, Set.mem_ofPred_eq, filterRows]
  by_cases hl : s.keepOne r i.1 j.1 g <;> by_cases hr : s.keepOne r i.2 j.2 g <;> simp [hl, hr]

theorem discard_tensor_le (r : ℝ) (g : G) (L R : Matrix X X ℝ) (a : D)
    (ha : ∀ i j, EntrySupported {g} (a i j)) (badL badR : X → Prop)
    (hL : ∀ i j, L i j ≠ 0 → ¬s.keepOne r i j g → badL i)
    (hR : ∀ i j, R i j ≠ 0 → ¬s.keepOne r j i g → badR i) :
    domNorm (discardCLM (s.keep r) (pairedTensor L R a)) ≤
      ‖filterRows (fun i _ => badL i) L‖ * ‖R‖ * ‖a‖ +
        ‖L‖ * ‖filterRows (fun i _ => badR i) R‖ * ‖a‖ := by
  rw [discardCLM_apply, s.retain_tensor _ _ _ _ _ ha]
  apply (domNorm_pairedTensor_sub_le _ _ _ _ _).trans
  have h₁ := failed_filterRows_norm_le (P := fun i j => s.keepOne r i j g) hL
  have h₂ := failed_filterRows_norm_le (P := fun i j => s.keepOne r j i g) hR
  have h₃ := filterRows_norm_le (fun i j => s.keepOne r i j g) L
  gcongr

end SamplePosition

end Novikov.Cut
