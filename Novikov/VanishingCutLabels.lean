module

public import Novikov.Bott
public import Novikov.Vanishing

@[expose] public section

noncomputable section

open Bost WithLp
open scoped Classical Pointwise Matrix

namespace Novikov.Cut

variable {G A ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [CompleteSpace A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [CStarRing A] [StarModule ℂ A]
  {α : IsometricAction ℂ G A} [α.PreservesStar]

theorem topSet_nonempty_of_pos (z : EFin G) {j : ℕ} (hj : 0<j) : (topSet z j).Nonempty := by
  rcases (topSet_spec z j).1 with h | ⟨h,_⟩
  · exact Finset.card_pos.mp (h.symm ▸ hj)
  · exact ⟨1,h 1⟩

def sphereCoordinates (s : Sphere) : ℝ × ℝ := s.elim (0,0) id

theorem sphereCoordinates_coe (s : ℝ×ℝ) : sphereCoordinates (s : Sphere)=s := rfl

theorem sphereCoe_coordinates {s : Sphere} (h : s≠OnePoint.infty) :
    ((sphereCoordinates s : ℝ×ℝ) : Sphere)=s := by
  cases s using OnePoint.rec with
  | infty => exact False.elim (h rfl)
  | coe s => rfl

def cutActive {m : ℕ} (s : Fin m→Sphere) (j : Fin m) : Prop :=
  (∀ k, s k≠OnePoint.infty) ∧ 6*delta m ≤ (sphereCoordinates (s j)).2

def cutLabels {m : ℕ} (z : ι→EFin G) (s : Fin m→Sphere) (i : ι) (j : Fin m) : Set G :=
  if cutActive s j then (topSet (z i) (j.val+1) : Set G) else Set.univ

def cutZeroSet (m : ℕ) : Set (Fin m→Sphere) :=
  {s | (∃ j, s j=OnePoint.infty) ∨ ∀ j, (sphereCoordinates (s j)).2≤6*delta m}

omit [Fintype ι] [DecidableEq ι] in
theorem cutLabels_active_nonempty {m : ℕ} (z : ι→EFin G) (s : Fin m→Sphere)
    (i : ι) {j : Fin m} (h : cutActive s j) : (cutLabels z s i j).Nonempty := by
  rw [cutLabels,ite_eq_left h]
  exact Finset.coe_nonempty.mpr (topSet_nonempty_of_pos _ (Nat.zero_lt_succ _))

omit [Group G] [Fintype ι] [DecidableEq ι] in
theorem cutLabels_active_finite {m : ℕ} (z : ι→EFin G) (s : Fin m→Sphere)
    (i : ι) {j : Fin m} (h : cutActive s j) : (cutLabels z s i j).Finite := by
  rw [cutLabels,ite_eq_left h]
  exact Finset.finite_toSet _

theorem cutLabels_exists_active {m : ℕ} {s : Fin m→Sphere} (h : s ∉ cutZeroSet m) :
    ∃ j, cutActive s j := by
  change ¬ ((∃ j, s j=OnePoint.infty) ∨ ∀ j, (sphereCoordinates (s j)).2≤6*delta m) at h
  push Not at h
  obtain ⟨j,hj⟩ := h.2
  exact ⟨j,h.1,hj.le⟩

omit [Fintype ι] [DecidableEq ι] in
theorem cutLabels_stabilizer_finite {m : ℕ} (z : ι→EFin G) {s : Fin m→Sphere}
    (h : s ∉ cutZeroSet m) (i : ι) :
    Finite (MulAction.stabilizer G (cutLabels z s i)) := by
  obtain ⟨j,hj⟩ := cutLabels_exists_active h
  exact finite_tupleStabilizer (cutLabels z s i) j
    (cutLabels_active_nonempty z s i hj) (cutLabels_active_finite z s i hj)

omit [Fintype ι] [DecidableEq ι] in
theorem cutLabels_support_iff {m : ℕ} (z : ι→EFin G) (s : Fin m→Sphere) (ξ t : ℕ→ℝ)
    (hs : s = fun k : Fin m => (((ξ (k.val+1),t (k.val+1)):ℝ×ℝ):Sphere))
    (i k : ι) (g : G) :
    g • cutLabels z s k = cutLabels z s i ↔ g ∈ MatchSet z (m := m) t i k := by
  subst s
  rw [funext_iff]
  constructor
  · intro h j hj ht
    have hjBounds := Finset.mem_Icc.mp hj
    let r : Fin m := ⟨j-1, by omega⟩
    have hr : r.val+1=j := by change j-1+1=j; omega
    have hh := h r
    have ha : cutActive (fun k : Fin m => (((ξ (k.val+1),t (k.val+1)):ℝ×ℝ):Sphere)) r := by
      refine ⟨fun _ => OnePoint.coe_ne_infty _,?_⟩
      simpa [sphereCoordinates,hr] using ht
    change g • cutLabels z _ k r=cutLabels z _ i r at hh
    rw [cutLabels,cutLabels,ite_eq_left ha,ite_eq_left ha,hr] at hh
    apply Finset.coe_injective
    rw [Finset.coe_map]
    exact hh.symm
  · intro h r
    by_cases ha : cutActive (fun k : Fin m => (((ξ (k.val+1),t (k.val+1)):ℝ×ℝ):Sphere)) r
    · change g • cutLabels z _ k r=cutLabels z _ i r
      rw [cutLabels,cutLabels,ite_eq_left ha,ite_eq_left ha]
      have hj : r.val+1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨by omega,by omega⟩
      have ht : 6*delta m≤ t (r.val+1) := ha.2
      have hh := h _ hj ht
      rw [hh,Finset.coe_map]
      rfl
    · change g • cutLabels z _ k r=cutLabels z _ i r
      simp [cutLabels,ha]

end Novikov.Cut
