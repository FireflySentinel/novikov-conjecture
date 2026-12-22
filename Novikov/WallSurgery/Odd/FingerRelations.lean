module

public import Novikov.WallSurgery.Odd.FingerRelationsG
public import Novikov.WallSurgery.Odd.FingerAlgebra
public import Novikov.WallSurgery.Even.Inputs
public import Novikov.WallSurgery.LGroup.Simple

@[expose] public section

noncomputable section

open Set Function Matrix MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.Wall
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover deckAction)
open scoped Matrix

namespace Novikov.WallSurgery.Odd

universe u v

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ}
  {z : OAI.Topology.SingularHomology.Chains ℤ U.space (2 * k + 1)} {ι : Type*}

variable {P : DegreeOneNormalMap.{u} (1 : π →* ℤˣ) U A ξ k z} {f H G : ι → FramedTube U P.map k}
  {i j : ι} {a : π} {ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1))}
  {m : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k)} {r σ κ : ℝ}
  {x1 z1 : EuclideanSpace ℝ (Fin k)} {e' : EuclideanSpace ℝ (Fin k)} {ε : ℤˣ}

theorem op_groupRing_single_smul {M : Type u} [TopologicalSpace M] {φ : C(M, Y)} (g : π) (n : ℤ)
    (y : Homology ℤ (Cover U φ) k) :
    (op (OrientedGroupRing.toGroupRing.symm (MonoidAlgebra.single g n) :
      OrientedGroupRing (1 : π →* ℤˣ))) • y = n • deckAction U φ k g⁻¹ y := by
  have h : (MonoidAlgebra.single g n : MonoidAlgebra ℤ π) = n • MonoidAlgebra.single g 1 := by
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  rw [h, map_zsmul, op_smul, smul_assoc,
    Novikov.WallSurgery.Even.op_single_smul_coverHomology]

theorem star_groupRing_single (g : π) (n : ℤ) :
    star (OrientedGroupRing.toGroupRing.symm (MonoidAlgebra.single g n) :
      OrientedGroupRing (1 : π →* ℤˣ)) =
      OrientedGroupRing.toGroupRing.symm (MonoidAlgebra.single g⁻¹ n) := by
  rw [Novikov.WallSurgery.Even.star_single, MonoidHom.one_apply, Units.val_one, one_mul]

def coverRestrictLinear {M : Type u} [TopologicalSpace M] {φ : C(M, Y)} {C C' : Set M}
    (h : C ⊆ C') (k : ℕ) :
    Homology ℤ (Cover U (offMap φ C')) k →ₗ[(OrientedGroupRing (1 : π →* ℤˣ))ᵐᵒᵖ]
      Homology ℤ (Cover U (offMap φ C)) k where
  toFun := Homology.map ℤ (coverRestrict (U := U) (φ := φ) h) k
  map_add' := map_add _
  map_smul' c y := by
    obtain ⟨d, rfl⟩ : ∃ d, c = op d := ⟨c.unop, rfl⟩
    exact map_op_smul_of_equivariant (coverRestrict h) (fun _ _ => rfl) d y

theorem liftOff_eq_coverAvoid {M : Type u} [TopologicalSpace M] {φ : C(M, Y)} (C : Set M)
    (g : C(HandleSphere (k + 1), Cover U φ)) (h : ∀ s, (g s).1.1 ∈ Cᶜ) :
    liftOff C g h = coverAvoid C g h := rfl

theorem relations_fingerTubes [Fintype ι] [DecidableEq ι] (hk : 2 ≤ k)
    (D : IsFingerData f H i j a ℓ m r x1 z1 σ κ e')
    (E : IsFingerTubes P f H G i j a ℓ m σ κ x1 z1) (hF : IsFingerFrame ℓ m ε)
    (x : ι ⊕ ι → OrientedGroupRing (1 : π →* ℤˣ)) :
    x ∈ E.system.relations ↔
      (upperGL (single i j (OrientedGroupRing.toGroupRing.symm
          (MonoidAlgebra.single a (ε : ℤ)) : OrientedGroupRing (1 : π →* ℤˣ))
        - sign k • (single i j (OrientedGroupRing.toGroupRing.symm
          (MonoidAlgebra.single a (ε : ℤ)) : OrientedGroupRing (1 : π →* ℤˣ)))ᴴ)).val *ᵥ x ∈
        D.straight.relations := by
  have h1 : (single i j (OrientedGroupRing.toGroupRing.symm
      (MonoidAlgebra.single a (ε : ℤ)) : OrientedGroupRing (1 : π →* ℤˣ)))ᴴ =
      single j i (OrientedGroupRing.toGroupRing.symm
        (MonoidAlgebra.single a⁻¹ (ε : ℤ)) : OrientedGroupRing (1 : π →* ℤˣ)) := by
    rw [conjTranspose_single, star_groupRing_single]
  rw [h1]
  have hα : op (OrientedGroupRing.toGroupRing.symm (MonoidAlgebra.single a (ε : ℤ)) :
      OrientedGroupRing (1 : π →* ℤˣ)) • cutMeridian D i = correctionJ D ε :=
    op_groupRing_single_smul a (ε : ℤ) (cutMeridian D i)
  have hβ : -(sign k • (op (OrientedGroupRing.toGroupRing.symm
      (MonoidAlgebra.single a⁻¹ (ε : ℤ)) : OrientedGroupRing (1 : π →* ℤˣ)) •
        cutMeridian D j)) = correctionI D ε := by
    have h2 : op (OrientedGroupRing.toGroupRing.symm (MonoidAlgebra.single a⁻¹ (ε : ℤ)) :
        OrientedGroupRing (1 : π →* ℤˣ)) • cutMeridian D j =
        (ε : ℤ) • deckAction U (offMap P.map (fingerCut f H i ℓ σ x1 z1)) k a (cutMeridian D j) := by
      rw [op_groupRing_single_smul, inv_inv]
    rw [h2, smul_smul, ← neg_smul]
    rfl
  exact relations_iff_of_finger
    (coverRestrictLinear (U := U) (φ := P.map)
      (subset_union_left : coreUnion H ⊆ fingerCut f H i ℓ σ x1 z1) k)
    (coverRestrictLinear (U := U) (φ := P.map) (coreUnion_subset_fingerCut D E) k)
    (bijective_fingerCut_H D hk).injective (bijective_fingerCut_G D E hk).injective
    (cutMeridian D) (cutParallel D) (correctionI D ε) (correctionJ D ε) i j _ _ (sign k) hα hβ
    (fun t => sphereImage (liftOff (coreUnion H) (boundarySpheres H t)
      (D.straight.boundary_notMem t)))
    (fun t => sphereImage (liftOff (coreUnion G) (boundarySpheres G t)
      (E.system.boundary_notMem t)))
    (fun l => meridian_class_H D l (D.straight.boundary_notMem (.inl l)))
    (fun l => parallel_class_H D l (D.straight.boundary_notMem (.inr l)))
    (fun l => meridian_class_G D E hk l (E.system.boundary_notMem (.inl l)))
    (fun l => by
      rw [liftOff_eq_coverAvoid]
      refine (parallel_class_G D E hk hF l (E.system.boundary_notMem (.inr l))).trans ?_
      change coverRestrictLinear (U := U) (φ := P.map) (coreUnion_subset_fingerCut D E) k _ =
        coverRestrictLinear (U := U) (φ := P.map) (coreUnion_subset_fingerCut D E) k _
      refine congrArg _ ?_
      by_cases hi : l = i <;> by_cases hj : l = j <;> simp [hi, hj]) x

end Novikov.WallSurgery.Odd
