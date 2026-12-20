module

public import NovikovDefinitions.ProjectionMesh
public import Novikov.Retention

@[expose] public section

noncomputable section

open Bost
open scoped Classical Matrix.Norms.Operator

namespace Novikov.Cut

variable {G X : Type*} [Group G] {m : ℕ}

omit [Group G] in
theorem pointMass_card (g : G) : (pointMass g).val.support.ncard = 1 := by
  have he : (pointMass g).val.support = {g} := by
    ext h
    simp [pointMass, Function.mem_support]
  rw [he, Set.ncard_singleton]

namespace SamplePosition

variable (s : SamplePosition X G m)

theorem μ_eq (x : X) (hx : 0.70 < s.q x) : (s.μ x).val = s.π x := by
  rw [μ, dite_eq_left hx]
  rfl

theorem μ_card (hm : 0 < m) (x : X) : (s.μ x).val.support.ncard ≤ m := by
  by_cases h : 0.70 < s.q x
  · rw [s.μ_eq _ h]
    exact s.card _ h
  · rw [μ, dite_eq_right h, pointMass_card]
    exact hm

def keepOne (r : ℝ) (x u : X) (g : G) : Prop :=
  0.70 < s.q x ∧ 0.70 < s.q u ∧ dist2 (s.μ x) (translate g (s.μ u)) ≤ r

def keep (r : ℝ) (i j : X × X) : Set G :=
  {g | s.keepOne r i.1 j.1 g ∧ s.keepOne r i.2 j.2 g}

theorem keepOne_iff (r : ℝ) (x u : X) (g : G) :
    s.keepOne r x u g ↔ 0.70 < s.q x ∧ 0.70 < s.q u ∧
      Real.sqrt (∑ᶠ h : G, (s.π x h - s.π u (g⁻¹ * h)) ^ 2) ≤ r := by
  unfold keepOne
  refine and_congr_right fun hx => and_congr_right fun hu => ?_
  simp only [dist2, translate_apply, s.μ_eq x hx, s.μ_eq u hu]
  rfl

theorem dist2_reverse (a b : EFin G) (g : G) :
    dist2 a (translate g b) = dist2 b (translate g⁻¹ a) := by
  unfold dist2
  congr 1
  rw [← finsum_comp_equiv (Equiv.mulLeft g) (f := fun x => (a.val x - (translate g b).val x)^2)]
  congr 1
  funext h
  simp [translate_apply, smul_eq_mul]
  ring

theorem keepOne_reverse (r : ℝ) (x u : X) (g : G) :
    s.keepOne r x u g ↔ s.keepOne r u x g⁻¹ := by
  rw [keepOne, keepOne, dist2_reverse]
  exact and_left_comm

theorem keep_reverse (r : ℝ) (i j : X × X) (g : G) :
    g ∈ s.keep r i j ↔ g⁻¹ ∈ s.keep r j.swap i.swap := by
  simp only [keep, Set.mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
  rw [s.keepOne_reverse r i.1, s.keepOne_reverse r i.2, and_comm]

def z (i : X × X) : EFin G := average (s.μ i.1) (s.μ i.2)

theorem z_swap (i : X × X) : s.z i.swap = s.z i := average_comm _ _

theorem z_card (hm : 0 < m) (i : X × X) : (s.z i).val.support.ncard ≤ 2 * m := by
  rw [two_mul]
  exact (average_card _ _).trans (Nat.add_le_add (s.μ_card hm _) (s.μ_card hm _))

theorem keep_displacement (hm : 0 < m) {i j : X × X} {r : ℝ} {g : G}
    (hg : g ∈ s.keep r i j) :
    dist1 (s.z i) (translate g (s.z j)) ≤ Real.sqrt (2 * m) * r :=
  kept_displacement (s.μ_card hm _) (s.μ_card hm _) (s.μ_card hm _) (s.μ_card hm _)
    hg.1.2.2 hg.2.2.2

variable {A d : Type*} [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A}
  [Fintype d] [DecidableEq d] [Fintype X] [DecidableEq X]

local notation "T" => Matrix (X × X) (X × X) (Matrix d d (CutAlgebra α))

def positions (s : SamplePosition X G m) (i : (X × X) × d) : EFin G := s.z i.1

def cutoff (r : ℝ) (v E₀ : T) : T := E₀ + retain (s.keep r) (v - E₀)

theorem cutoff_orthogonal [α.PreservesStar] {v E₀ : T} (deg : X → ZMod 2)
    (C : Matrix d d ℂ) (hv : star v * transferPairing α deg C = transferPairing α deg C * v)
    (hE : star E₀ * transferPairing α deg C = transferPairing α deg C * E₀) (r : ℝ) :
    star (s.cutoff r v E₀) * transferPairing α deg C =
      transferPairing α deg C * s.cutoff r v E₀ := by
  rw [cutoff, star_add, add_mul, mul_add, hE]
  congr 1
  apply retain_orthogonal _ _ _ (s.keep_reverse r)
  rw [star_sub, sub_mul, mul_sub, hv, hE]

omit [DecidableEq d] [DecidableEq X] in
theorem cutoff_propagates (hm : 0 < m) {v E₀ : T} {r : ℝ} (hr : 0 ≤ r)
    (hE : Propagates s.positions 0 (Matrix.compRingEquiv (X × X) d _ E₀)) :
    Propagates s.positions (Real.sqrt (2 * m) * r)
      (Matrix.compRingEquiv (X × X) d _ (s.cutoff r v E₀)) := by
  rw [cutoff, map_add]
  refine propagates_add (propagates_mono (by positivity) hE) ?_
  intro i j
  change EntrySupported _ (retainEntry (s.keep r i.1 j.1) ((v - E₀) i.1 j.1 i.2 j.2))
  exact entry_mono (fun _ hg => s.keep_displacement hm hg) (retainEntry_supported _ _)

theorem cutoff_trunc_propagation (hm : 0 < m) {v E₀ : T} (n : ℕ)
    (hE : Propagates s.positions 0 (Matrix.compRingEquiv (X × X) d _ E₀)) :
    propagation s.positions (Matrix.compRingEquiv (X × X) d _
      (idemTrunc (truncDegree n) (s.cutoff (radius n) v E₀))) ≤ finalRadius m n :=
  propagation_trunc (mul_nonneg (Real.sqrt_nonneg _) (radius_nonneg _))
    (s.cutoff_propagates hm (radius_nonneg n) hE) _

end SamplePosition

end Novikov.Cut
