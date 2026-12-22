module

public import Novikov.WallSurgery.Odd.FingerFlatClass

@[expose] public section

noncomputable section

open Set Function Metric Topology Module Filter
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover deckAction)
open Novikov.LefschetzDuality (translate)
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

variable {P : DegreeOneNormalMap.{u} (1 : π →* ℤˣ) U A ξ k z} {f H G : ι → FramedTube U P.map k}
  {i j : ι} {a : π} {ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1))}
  {m : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k)} {r σ κ : ℝ}
  {x1 z1 : EuclideanSpace ℝ (Fin k)} {e' : EuclideanSpace ℝ (Fin k)}

variable {ε : ℤˣ} (D : IsFingerData f H i j a ℓ m r x1 z1 σ κ e')
  (E : IsFingerTubes P f H G i j a ℓ m σ κ x1 z1)

include D E

theorem flat_meridian (hk : 2 ≤ k) (hF : IsFingerFrame ℓ m ε)
    (e : C(flatRegion k, Cover U (offMap P.map (coreUnion G))))
    (he : ∀ v, coverForget (coreUnion G) (e v) = sheetX f i a ℓ σ x1 z1 v.1) :
    (sphereImage (e.comp flatSection) :
        Homology ℤ (Cover U (offMap P.map (coreUnion G))) k) =
      Homology.map ℤ (coverRestrict (U := U) (φ := P.map) (coreUnion_subset_fingerCut D E)) k
        ((ε : ℤ) • deckAction U (offMap P.map (fingerCut f H i ℓ σ x1 z1)) k a⁻¹
          (sphereImage (coverAvoid (fingerCut f H i ℓ σ x1 z1) (meridianSheet H κ i)
            (meridianSheet_notMem D i)))) := by
  obtain ⟨c, c0, c4, hc⟩ := exists_small_scale D
  have cx : Continuous fun u : S => initCoords k u.1 :=
    (initCoords k).continuous.comp continuous_subtype_val
  have cy : Continuous fun u : S => lastCoord k u.1 :=
    (lastCoord k).continuous.comp continuous_subtype_val
  have cfar : Continuous fun u : S =>
      (c • initCoords k u.1, 3 + c * lastCoord k u.1, (20 : ℝ) • e') :=
    (cx.const_smul c).prodMk ((continuous_const.add (continuous_const.mul cy)).prodMk
      continuous_const)
  let far : C(S, flatRegion k) :=
    ⟨fun u => ⟨_, scaledSection_mem u c0 c4 _⟩, cfar.subtype_mk _⟩
  have move0 : (sphereImage (e.comp flatSection) :
      Homology ℤ (Cover U (offMap P.map (coreUnion G))) k) = sphereImage (e.comp far) :=
    sphereImage_homotopic ((ContinuousMap.Homotopic.refl e).comp
      (flatSection_homotopic_far c0 c4 e' far fun _ => rfl))
  let w : C(S, Cover U P.map) :=
    ⟨fun u => sheetX f i a ℓ σ x1 z1 (c • initCoords k u.1, 3 + c * lastCoord k u.1,
      (20 : ℝ) • e'), continuous_sheetX.comp cfar⟩
  have hw (u : S) : (w u).1.1 ∈ (fingerCut f H i ℓ σ x1 z1)ᶜ :=
    scaled_notMem_fingerCut D c0 c4 u
  have move1 : e.comp far = (coverRestrict (U := U) (φ := P.map)
      (coreUnion_subset_fingerCut D E)).comp (coverAvoid (fingerCut f H i ℓ σ x1 z1) w hw) := by
    refine ContinuousMap.ext fun u => coverForget_injective' (coreUnion G) _ _ ?_
    exact he (far u)
  rw [move0, move1, ← map_sphereImage]
  refine congrArg _ ?_
  apply (bijective_fingerCut_H D hk).1
  rw [map_zsmul, map_coverRestrict_deck, map_coverRestrict_sphereImage,
    map_coverRestrict_sphereImage, deck_sphereImage_coverAvoid]
  exact flat_fiber_class D hk hF c0 hc w (fun _ => rfl) _
    (fun s h => meridianSheet_notMem D i s (Or.inl h))

end Setting

end Novikov.WallSurgery.Odd
