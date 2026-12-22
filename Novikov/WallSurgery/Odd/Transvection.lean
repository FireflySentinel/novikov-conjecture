module

public import Novikov.WallSurgery.Odd.Changes

@[expose] public section

noncomputable section

open Set Function Topology Matrix MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover IsPoincarePair)

universe u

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
theorem changes_transvection (hk : 2 ≤ k)
    (hP : IsConnectedMap k P.map) (i j : ι) (h : i ≠ j) (c : Λ) :
    Changes P (transvectionGL i j h c) := by
  have zero : transvectionGL (R := Λ) i j h 0 = 1 :=
    Units.ext (transvection_zero i j)
  have add : ∀ a b : Λ, transvectionGL i j h (a + b) =
      transvectionGL i j h a * transvectionGL i j h b := fun a b =>
    Units.ext (transvection_mul_transvection_same i j h a b).symm
  have nsmul : ∀ (a : Λ), Changes P (transvectionGL i j h a) →
      ∀ n : ℕ, Changes P (transvectionGL i j h (n • a)) := by
    intro a ha n
    induction n with
    | zero =>
      rw [zero_smul, zero]
      exact changes_one
    | succ n ih =>
      rw [succ_nsmul, add]
      exact ih.mul ha
  have neg : ∀ (a : Λ), Changes P (transvectionGL i j h a) →
      Changes P (transvectionGL i j h (-a)) := by
    intro a ha
    set D : GL ι Λ := diagonalSignGL (Pi.mulSingle i (-1))
    have hD : Changes P D := changes_reversal hk P i
    have e : D * transvectionGL i j h a * D = transvectionGL i j h (-a) := by
      rw [transvectionGL_conj h a D D (fun t => (((Pi.mulSingle i (-1) : ι → ℤˣ) t : ℤ) : Λ))
        (fun t => (((Pi.mulSingle i (-1) : ι → ℤˣ) t : ℤ) : Λ)) rfl rfl fun t => by
          rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]]
      rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne h.symm]
      simp
    exact e ▸ (hD.mul ha).mul hD
  have single : ∀ g : Multiplicative (Fin d → ℤ),
      Changes P (transvectionGL i j h ((groupUnit g : Λˣ) : Λ)) := by
    intro g
    have h1 : Changes P (transvectionGL (R := Λ) i j h 1) :=
      changes_handleAddition hk P hP i j h
    set c₁ : ι → Multiplicative (Fin d → ℤ) := Pi.mulSingle i g⁻¹
    set c₂ : ι → Multiplicative (Fin d → ℤ) := Pi.mulSingle i g
    have e : (diagonalUnitGL fun t => groupUnit (c₁ t)⁻¹) * transvectionGL i j h (1 : Λ) *
        (diagonalUnitGL fun t => groupUnit (c₂ t)⁻¹) =
          transvectionGL i j h ((groupUnit g : Λˣ) : Λ) := by
      rw [transvectionGL_conj h 1 _ _ _ _ (val_diagonalUnitGL _) (val_diagonalUnitGL _)
        fun t => by
          have ht : c₁ t = (c₂ t)⁻¹ := by
            by_cases ht : t = i
            · subst ht
              simp [c₁, c₂]
            · simp [c₁, c₂, ht]
          rw [ht, inv_inv, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]]
      have h₁ : (c₁ i)⁻¹ = g := by simp [c₁]
      have h₂ : (c₂ j)⁻¹ = 1 := by simp [c₂, h.symm]
      rw [h₁, h₂, map_one, Units.val_one, mul_one, mul_one]
    exact e ▸ ((changes_deck c₁).mul h1).mul (changes_deck c₂)
  have key : ∀ a : MonoidAlgebra ℤ (Multiplicative (Fin d → ℤ)),
      Changes P (transvectionGL i j h (OrientedGroupRing.toGroupRing.symm a : Λ)) := by
    intro a
    induction a using MonoidAlgebra.induction_linear with
    | zero =>
      rw [map_zero, zero]
      exact changes_one
    | add a b ha hb =>
      rw [map_add, add]
      exact ha.mul hb
    | single g n =>
      have e : (OrientedGroupRing.toGroupRing.symm (MonoidAlgebra.single g n) : Λ) =
          n • ((groupUnit g : Λˣ) : Λ) := by
        change MonoidAlgebra.single g n = n • MonoidAlgebra.single g (1 : ℤ)
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [e]
      obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
      · rw [natCast_zsmul]
        exact nsmul _ (single g) m
      · rw [neg_smul, natCast_zsmul]
        exact neg _ (nsmul _ (single g) m)
  exact key (OrientedGroupRing.toGroupRing c)

end Obstruction

end Novikov.WallSurgery.Odd
