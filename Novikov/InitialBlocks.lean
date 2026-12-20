module

public import NovikovDefinitions.SamplePairing
public import Novikov.SampleClassActual
public import Novikov.Initial
public import Novikov.BlockSlices

@[expose] public section

noncomputable section

namespace Novikov.Cut

open Bost WithLp Matrix Sampling HermitianFormData
open scoped Matrix.Norms.Operator

def slot {d : Type} : Four → d → FourIndex d
  | .inl (.inl (.inl _)), i => .inl (.inl (.inl i))
  | .inl (.inl (.inr _)), i => .inl (.inl (.inr i))
  | .inl (.inr _), i => .inl (.inr i)
  | .inr _, i => .inr i

theorem slot_cover {d : Type} : ∀ j : FourIndex d, ∃ k i, slot k i = j := by
  rintro (((i|i)|i)|i)
  · exact ⟨.inl (.inl (.inl ())),i,rfl⟩
  · exact ⟨.inl (.inl (.inr ())),i,rfl⟩
  · exact ⟨.inl (.inr ()),i,rfl⟩
  · exact ⟨.inr (),i,rfl⟩

variable {G X A : Type*} [Group G] [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A} {d : Type} [Fintype d] [DecidableEq d]

theorem scalarLift_fourPairing (J : Matrix d d ℂ) :
    scalarLift α (fourPairing J) = fourPairing (scalarLift α J) := by
  change (fourPairing J).map (algebraMap ℂ (CutAlgebra α)) = fourPairing (J.map _)
  simp [fourPairing,exchangeForm,fromBlocks_map]
  ext i j
  simp

theorem scalarLift_freePairing :
    scalarLift α (freeHyperbolicPairing (ι := d)) =
      (freeHyperbolicPairing : Matrix (d ⊕ d) (d ⊕ d) (CutAlgebra α)) :=
  scalar_freePairing

variable [DecidableEq X]

local notation "E₀" => (initialRaw (S := X × X) (d := d) (R := CutAlgebra α))

omit [Fintype d] in
theorem initialRaw_scalar : isScalar E₀ := by
  rintro i j (k|k) (l|l)
  all_goals
    by_cases h : i = j <;> simp [initialRaw,h,one_apply,apply_ite,
      unitization_ofLp_one]

variable [Fintype X]

theorem initialRaw_propagates (z : X × X → EFin G) :
    Propagates (fun i => z i.1) 0 (compRingEquiv _ _ _ E₀) := by
  rintro ⟨i,k⟩ ⟨j,l⟩
  change EntrySupported (PropagationSet (fun i => z i.1) 0 (i,k) (j,l)) (E₀ i j k l)
  by_cases h : i = j
  · subst j
    rw [initialRaw,diagonal_apply_eq]
    rcases k with k|k <;> rcases l with l|l <;>
      simp only [fromBlocks_apply₁₁,fromBlocks_apply₁₂,fromBlocks_apply₂₁,
        fromBlocks_apply₂₂,Matrix.zero_apply,one_apply]
    all_goals first | exact entry_zero _ | split
    · exact entry_one (by simp [PropagationSet,translate_one,dist1_self])
    · exact entry_zero _
  · rw [initialRaw,diagonal_apply_ne _ h,Matrix.zero_apply]
    exact entry_zero _

theorem domNorm_initialRaw : domNorm E₀ ≤ 1 := by
  refine domNorm_diagonal_le fun _ => row_bound_op zero_le_one _ ?_
  rintro (i|i) <;> simp [Fintype.sum_sum_type,one_apply,apply_ite norm]

end Novikov.Cut
