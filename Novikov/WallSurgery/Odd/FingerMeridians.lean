module

public import Novikov.WallSurgery.Odd.FingerCrossMeridian
public import Novikov.WallSurgery.Odd.FingerFlatMeridian

@[expose] public section

noncomputable section

open Set Function Metric Topology Module Filter
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover deckAction)
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped RealInnerProductSpace Classical

namespace Novikov.WallSurgery.Odd

universe u v

section Setting

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ}
  {z : OAI.Topology.SingularHomology.Chains ℤ U.space (2 * k + 1)} {ι : Type*}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

local notation "V" => FingerSpace k

variable {P : DegreeOneNormalMap.{u} (1 : π →* ℤˣ) U A ξ k z} {f H G : ι → FramedTube U P.map k}
  {i j : ι} {a : π} {ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1))}
  {m : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k)} {r σ κ : ℝ}
  {x1 z1 : EuclideanSpace ℝ (Fin k)} {e' : EuclideanSpace ℝ (Fin k)}

variable {ε : ℤˣ} (D : IsFingerData f H i j a ℓ m r x1 z1 σ κ e')
  (E : IsFingerTubes P f H G i j a ℓ m σ κ x1 z1)

include D E

theorem cross_meridian
    (e : C(crossRegion e', Cover U (offMap P.map (coreUnion G))))
    (he : ∀ v, coverForget (coreUnion G) (e v) = sheetZ f i ℓ σ x1 z1 v.1) :
    (sphereImage (e.comp (crossSection m e' D.unit)) :
        Homology ℤ (Cover U (offMap P.map (coreUnion G))) k) =
      Homology.map ℤ (coverRestrict (U := U) (φ := P.map) (coreUnion_subset_fingerCut D E)) k
        (deckAction U (offMap P.map (fingerCut f H i ℓ σ x1 z1)) k a
          (sphereImage (coverAvoid (fingerCut f H i ℓ σ x1 z1) (meridianSheet H κ j)
            (meridianSheet_notMem D j)))) :=
  sphereImage_crossSection_eq D E e he

end Setting

end Novikov.WallSurgery.Odd
