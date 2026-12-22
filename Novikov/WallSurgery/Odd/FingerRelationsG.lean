module

public import Novikov.WallSurgery.Odd.FingerRelationsFlat
public import Novikov.WallSurgery.Odd.FingerBijective
public import Novikov.WallSurgery.Odd.FingerMeridians

@[expose] public section

noncomputable section

open Set Function Metric Topology Module Filter
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover deckAction)
open scoped RealInnerProductSpace Classical Matrix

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

variable {ε : ℤˣ}

def cutMeridian (D : IsFingerData f H i j a ℓ m r x1 z1 σ κ e') (l : ι) :
    Homology ℤ (Cover U (offMap P.map (fingerCut f H i ℓ σ x1 z1))) k :=
  sphereImage (coverAvoid (fingerCut f H i ℓ σ x1 z1) (meridianSheet H κ l)
    (meridianSheet_notMem D l))

def cutParallel (D : IsFingerData f H i j a ℓ m r x1 z1 σ κ e') (l : ι) :
    Homology ℤ (Cover U (offMap P.map (fingerCut f H i ℓ σ x1 z1))) k :=
  sphereImage (coverAvoid (fingerCut f H i ℓ σ x1 z1) (pushedSheet D l) (pushedSheet_notMem D l))

def correctionI (D : IsFingerData f H i j a ℓ m r x1 z1 σ κ e') (ε : ℤˣ) :
    Homology ℤ (Cover U (offMap P.map (fingerCut f H i ℓ σ x1 z1))) k :=
  (-((-1) ^ k * (ε : ℤ))) •
    deckAction U (offMap P.map (fingerCut f H i ℓ σ x1 z1)) k a (cutMeridian D j)

def correctionJ (D : IsFingerData f H i j a ℓ m r x1 z1 σ κ e') (ε : ℤˣ) :
    Homology ℤ (Cover U (offMap P.map (fingerCut f H i ℓ σ x1 z1))) k :=
  (ε : ℤ) • deckAction U (offMap P.map (fingerCut f H i ℓ σ x1 z1)) k a⁻¹ (cutMeridian D i)

variable (D : IsFingerData f H i j a ℓ m r x1 z1 σ κ e')
  (E : IsFingerTubes P f H G i j a ℓ m σ κ x1 z1)

include D E

theorem meridian_class_G (hk : 2 ≤ k) (l : ι)
    (h : ∀ s, (boundarySpheres G (.inl l) s).1.1 ∈ (coreUnion G)ᶜ) :
    (sphereImage (coverAvoid (coreUnion G) (boundarySpheres G (.inl l)) h) :
      Homology ℤ (Cover U (offMap P.map (coreUnion G))) k) =
      Homology.map ℤ (coverRestrict (U := U) (φ := P.map) (coreUnion_subset_fingerCut D E)) k
        (cutMeridian D l) := by
  unfold cutMeridian
  rw [map_coverRestrict_sphereImage]
  exact sphereImage_coverAvoid_congr (coreUnion G) (g0 := boundarySpheres G (.inl l))
    (g1 := meridianSheet H κ l) h
    (fun s hs => meridianSheet_notMem D l s (coreUnion_subset_fingerCut D E hs))
    fun s => meridian_eq_G D E hk l s

theorem pushedSheet_notMem_G (l : ι) (s : S) : (pushedSheet D l s).1.1 ∈ (coreUnion G)ᶜ :=
  fun h => pushedSheet_notMem D l s (coreUnion_subset_fingerCut D E h)

theorem parallel_difference_cross (hk : 2 ≤ k) (hF : IsFingerFrame ℓ m ε) (l : ι)
    (h : ∀ s, (boundarySpheres G (.inr l) s).1.1 ∈ (coreUnion G)ᶜ) :
    (sphereImage (coverAvoid (coreUnion G) (boundarySpheres G (.inr l)) h) :
        Homology ℤ (Cover U (offMap P.map (coreUnion G))) k) -
      sphereImage (coverAvoid (coreUnion G) (crossedSheet D E l) (crossedSheet_notMem D E l)) =
      Homology.map ℤ (coverRestrict (U := U) (φ := P.map) (coreUnion_subset_fingerCut D E)) k
        (if l = i then correctionI D ε else 0) := by
  split_ifs with hl
  · have hc : Continuous fun v : crossRegion e' => sheetZ f i ℓ σ x1 z1 v.1 :=
      continuous_sheetZ.comp continuous_subtype_val
    obtain ⟨ec, he⟩ : ∃ ec : C(crossRegion e', Cover U (offMap P.map (coreUnion G))),
        ∀ v, coverForget (coreUnion G) (ec v) = sheetZ f i ℓ σ x1 z1 v.1 :=
      ⟨coverAvoid (coreUnion G) ⟨_, hc⟩ (fun v => chartBase_notMem_cross D E v.2), fun _ => rfl⟩
    have h' : ∀ s, (((G i).comp (parallel k)) s).1.1 ∈ (coreUnion G)ᶜ :=
      E.system.boundary_notMem (.inr i)
    have h2 := cross_difference_chart D E hk hF h' ec he
    have h4 := cross_meridian D E ec he
    rw [h4, ← map_zsmul] at h2
    subst hl
    exact h2
  · rw [map_zero, sub_eq_zero]
    refine sphereImage_coverAvoid_congr (coreUnion G) h (crossedSheet_notMem D E l) fun s => ?_
    rw [crossedSheet_apply, ite_eq_right (show ¬(l = i ∧ s ∈ nearZ σ z1) from fun h => hl h.1)]
    rfl

theorem parallel_difference_flat (hk : 2 ≤ k) (hF : IsFingerFrame ℓ m ε) (l : ι) :
    (sphereImage (coverAvoid (coreUnion G) (crossedSheet D E l) (crossedSheet_notMem D E l)) :
        Homology ℤ (Cover U (offMap P.map (coreUnion G))) k) -
      sphereImage (coverAvoid (coreUnion G) (pushedSheet D l) (pushedSheet_notMem_G D E l)) =
      Homology.map ℤ (coverRestrict (U := U) (φ := P.map) (coreUnion_subset_fingerCut D E)) k
        (if l = j then correctionJ D ε else 0) := by
  split_ifs with hl
  · have hc : Continuous fun v : flatRegion k => sheetX f i a ℓ σ x1 z1 v.1 :=
      continuous_sheetX.comp continuous_subtype_val
    obtain ⟨ec, he⟩ : ∃ ec : C(flatRegion k, Cover U (offMap P.map (coreUnion G))),
        ∀ v, coverForget (coreUnion G) (ec v) = sheetX f i a ℓ σ x1 z1 v.1 :=
      ⟨coverAvoid (coreUnion G) ⟨_, hc⟩ (fun v => chartBase_notMem_flat D E v.2), fun _ => rfl⟩
    have h4 := flat_difference_chart D E hk
      (coverAvoid (coreUnion G) (crossedSheet D E j) (crossedSheet_notMem D E j))
      (coverAvoid (coreUnion G) (pushedSheet D j) (pushedSheet_notMem_G D E j))
      (fun _ => rfl) (fun _ => rfl) ec he
    have h5 := flat_meridian D E hk hF ec he
    rw [h5] at h4
    subst hl
    exact h4
  · rw [map_zero, sub_eq_zero]
    refine sphereImage_coverAvoid_congr (coreUnion G) (crossedSheet_notMem D E l)
      (pushedSheet_notMem_G D E l) fun s => ?_
    rw [crossedSheet_apply, pushedSheet_apply]
    unfold pushed
    rw [ite_eq_right (show ¬(l = j ∧ s ∈ nearX σ κ x1) from fun h => hl h.1)]
    split_ifs with h
    · rfl
    · exact tube_parallel_far D E l s fun h' => absurd h' hl

theorem parallel_class_G (hk : 2 ≤ k) (hF : IsFingerFrame ℓ m ε) (l : ι)
    (h : ∀ s, (boundarySpheres G (.inr l) s).1.1 ∈ (coreUnion G)ᶜ) :
    (sphereImage (coverAvoid (coreUnion G) (boundarySpheres G (.inr l)) h) :
      Homology ℤ (Cover U (offMap P.map (coreUnion G))) k) =
      Homology.map ℤ (coverRestrict (U := U) (φ := P.map) (coreUnion_subset_fingerCut D E)) k
        (cutParallel D l + ((if l = i then correctionI D ε else 0) +
          if l = j then correctionJ D ε else 0)) := by
  have h1 := parallel_difference_cross D E hk hF l h
  have h2 := parallel_difference_flat D E hk hF l
  have h3 : (sphereImage (coverAvoid (coreUnion G) (pushedSheet D l)
        (pushedSheet_notMem_G D E l)) : Homology ℤ (Cover U (offMap P.map (coreUnion G))) k) =
      Homology.map ℤ (coverRestrict (U := U) (φ := P.map) (coreUnion_subset_fingerCut D E)) k
        (cutParallel D l) := by
    unfold cutParallel
    rw [map_coverRestrict_sphereImage]
  rw [map_add, map_add, ← h1, ← h2, ← h3]
  abel

end Setting

end Novikov.WallSurgery.Odd
