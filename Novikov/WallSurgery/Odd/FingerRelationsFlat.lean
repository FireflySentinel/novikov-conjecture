module

public import Novikov.WallSurgery.Odd.FingerFlatParts
public import Novikov.WallSurgery.Odd.FingerFlatChart

@[expose] public section

noncomputable section

open Set Function Metric Topology Module Filter
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover deckAction)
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

variable (D : IsFingerData f H i j a ℓ m r x1 z1 σ κ e')
  (E : IsFingerTubes P f H G i j a ℓ m σ κ x1 z1)

include D

theorem isEmbedding_of_sheetX (C : Set P.manifold)
    (e : C(flatRegion k, Cover U (offMap P.map C)))
    (he : ∀ v, coverForget C (e v) = sheetX f i a ℓ σ x1 z1 v.1) : IsEmbedding e := by
  have hs : Continuous fun v : flatRegion k => sheetX f i a ℓ σ x1 z1 v.1 :=
    continuous_sheetX.comp continuous_subtype_val
  have h : (fun t : flatRegion k => (sheetX f i a ℓ σ x1 z1 t.1).1.1) =
      chartBase (f i) ℓ σ x1 z1 ∘ Subtype.val := funext fun t => sheetX_base t.1
  refine isEmbedding_of_coverForget C e _ hs he ?_
  rw [h]
  exact (isOpenEmbedding_chartBase D.source D.offset.σpos).isEmbedding.comp IsEmbedding.subtypeVal

include E

theorem flat_difference_chart (hk : 2 ≤ k)
    (g1 g2 : C(S, Cover U (offMap P.map (coreUnion G))))
    (hg1 : ∀ s, coverForget (coreUnion G) (g1 s) = crossedSheet D E j s)
    (hg2 : ∀ s, coverForget (coreUnion G) (g2 s) = pushedSheet D j s)
    (e : C(flatRegion k, Cover U (offMap P.map (coreUnion G))))
    (he : ∀ v, coverForget (coreUnion G) (e v) = sheetX f i a ℓ σ x1 z1 v.1) :
    (sphereImage g1 : Homology ℤ (Cover U (offMap P.map (coreUnion G))) k) - sphereImage g2 =
      sphereImage (e.comp flatSection) := by
  refine flat_chart_sub (le_trans one_le_two hk) e (isEmbedding_of_sheetX D _ e he)
    (heightZ σ κ z1) (neg_quarter_le_timeZero D) (timeZero_neg D)
    ((1 + fingerLam κ / 3) • x1) σ D.offset.σpos g1 g2 (fun s hn => ?_) (fun s hs => ?_)
    (fun s hs => ?_)
  · have h : crossedSheet D E j s = pushedSheet D j s := crossed_eq_pushed D E hn
    exact coverForget_injective' (coreUnion G) (g1 s) (g2 s)
      ((hg1 s).trans (h.trans (hg2 s).symm))
  · have h : crossedSheet D E j s = sheetX f i a ℓ σ x1 z1
        (capStretch ((1 + fingerLam κ / 3) • x1) σ s,
          timeZero κ + fingerHeight (capStretch ((1 + fingerLam κ / 3) • x1) σ s),
          heightZ σ κ z1) := crossedSheet_nearX D E hs
    have h' := he ⟨(capStretch ((1 + fingerLam κ / 3) • x1) σ s,
        timeZero κ + fingerHeight (capStretch ((1 + fingerLam κ / 3) • x1) σ s), heightZ σ κ z1),
      flatUp_mem (neg_quarter_le_timeZero D) (timeZero_neg D) _⟩
    exact coverForget_injective' (coreUnion G) (g1 s) _ ((hg1 s).trans (h.trans h'.symm))
  · have h : pushedSheet D j s = sheetX f i a ℓ σ x1 z1
        (capStretch ((1 + fingerLam κ / 3) • x1) σ s,
          timeZero κ - 20 * bumpTen (capStretch ((1 + fingerLam κ / 3) • x1) σ s),
          heightZ σ κ z1) := pushedSheet_nearX D hs
    have h' := he ⟨(capStretch ((1 + fingerLam κ / 3) • x1) σ s,
        timeZero κ - 20 * bumpTen (capStretch ((1 + fingerLam κ / 3) • x1) σ s), heightZ σ κ z1),
      flatDown_mem (neg_quarter_le_timeZero D) (timeZero_neg D) _⟩
    exact coverForget_injective' (coreUnion G) (g2 s) _ ((hg2 s).trans (h.trans h'.symm))

end Setting

end Novikov.WallSurgery.Odd
