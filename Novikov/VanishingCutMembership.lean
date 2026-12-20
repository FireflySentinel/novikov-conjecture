module

public import Novikov.VanishingCutLabels
public import Novikov.MatrixSections
public import Novikov.VanishingSections
public import Novikov.BottPeriodicity

@[expose] public section

noncomputable section

open Bost WithLp
open scoped Classical Pointwise Matrix

set_option backward.isDefEq.respectTransparency false

namespace Novikov.Cut

variable {G A ι : Type*} [Group G] [Fintype ι] [DecidableEq ι]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [CompleteSpace A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [CStarRing A] [StarModule ℂ A]
  {α : IsometricAction ℂ G A} [α.PreservesStar]

def cutParameterCoord {m : ℕ} (s : Fin m→Sphere) (j : ℕ) : ℝ×ℝ :=
  if h : (1 ≤ j ∧ j ≤ m) then sphereCoordinates (s ⟨j-1,by omega⟩) else (0,0)

theorem cutParameterCoord_fin {m : ℕ} (s : Fin m→Sphere) (j : Fin m) :
    cutParameterCoord s (j.val+1)=sphereCoordinates (s j) := by
  unfold cutParameterCoord
  rw [dite_eq_left ⟨by omega,by omega⟩]
  congr 2

theorem cutParameterCoord_repr {m : ℕ} (s : Fin m→Sphere) (h : ∀ j : Fin m, s j≠OnePoint.infty) :
    s = fun j : Fin m => (cutParameterCoord s (j.val+1) : Sphere) := by
  funext j
  rw [cutParameterCoord_fin]
  exact (sphereCoe_coordinates (h j)).symm

variable {m : ℕ}

theorem cutProjectionSection_mem_of_match (z : ι→EFin G)
    (P : Matrix ι ι C(Fin m→Sphere,CutAlgebra α))
    (hmatch : ∀ ξ t : ℕ→ℝ, MatrixSupported (MatchSet z (m := m) t)
      (P.map (BottPeriodicity.evaluationStar _ _ (fun k : Fin m => (((ξ (k.val+1),t (k.val+1)):ℝ×ℝ):Sphere)))))
    (hLow : ∀ ξ t : ℕ→ℝ, (∀ j∈Finset.Icc 1 m, t j≤6*delta m) →
      ∀ i j, (ofLp (P i j (fun k : Fin m => (((ξ (k.val+1),t (k.val+1)):ℝ×ℝ):Sphere)))).snd=0)
    (hInf : ∀ s : Fin m→Sphere, (∃ j : Fin m,s j=OnePoint.infty) → ∀ i j, (ofLp (P i j s)).snd=0) :
    sectionMatrix P ∈ matchingSectionAlgebra α (cutLabels z) (cutZeroSet m) := by
  constructor
  · intro s
    by_cases hs : ∃ j : Fin m, s j=OnePoint.infty
    · intro i j
      have ha (g : G) : g ∈ labelSupport (cutLabels z) s i j := by
        change g • cutLabels _ s j=cutLabels _ s i
        funext r
        have h : ¬cutActive s r := fun h => hs.elim (fun k hk => h.1 k hk)
        simp [cutLabels,h]
      exact ⟨fun _ => ha 1,fun g hg => False.elim (hg (ha g))⟩
    · have h : ∀ j : Fin m, s j≠OnePoint.infty := fun j h => hs ⟨j,h⟩
      let ξ := fun j => (cutParameterCoord s j).1
      let t := fun j => (cutParameterCoord s j).2
      have he : s = fun j : Fin m => (((ξ (j.val+1),t (j.val+1)):ℝ×ℝ):Sphere) := by simpa [ξ,t,Prod.eta] using cutParameterCoord_repr s h
      have hh := hmatch ξ t
      rw [← he] at hh
      intro i j
      have hm := hh i j
      exact ⟨fun hn => (cutLabels_support_iff _ s ξ t he i j 1).mpr (hm.1 hn),
        fun g hg => hm.2 g (fun hx => hg ((cutLabels_support_iff _ s ξ t he i j g).mpr hx))⟩
  · intro s hs i j
    rcases hs with hs|hs
    · exact hInf s hs i j
    · by_cases h : ∃ j : Fin m, s j=OnePoint.infty
      · exact hInf s h i j
      · have hn : ∀ j : Fin m, s j≠OnePoint.infty := fun j h' => h ⟨j,h'⟩
        let ξ := fun j => (cutParameterCoord s j).1
        let t := fun j => (cutParameterCoord s j).2
        have he : s = fun j : Fin m => (((ξ (j.val+1),t (j.val+1)):ℝ×ℝ):Sphere) := by simpa [ξ,t,Prod.eta] using cutParameterCoord_repr s hn
        have ht (n : ℕ) (hn : n∈Finset.Icc 1 m) : t n≤6*delta m := by
          have hb := Finset.mem_Icc.mp hn
          let r : Fin m := ⟨n-1,by omega⟩
          have hr : r.val+1=n := by change n-1+1=n; omega
          rw [← hr]
          change (cutParameterCoord s (r.val+1)).2≤6*delta m
          rw [cutParameterCoord_fin]
          exact hs r
        have hh := hLow ξ t ht i j
        rwa [← he] at hh


theorem cutPairingSection_mem_of_scalar (z : ι→EFin G)
    (P : Matrix ι ι C(Fin m→Sphere,CutAlgebra α))
    (hScalar : ∀ s i j, (ofLp (P i j s)).snd=0)
    (hRespect : ∀ i j, z i≠z j → P i j=0) :
    sectionMatrix P ∈ matchingSectionAlgebra α (cutLabels z) (cutZeroSet m) := by
  constructor
  · intro s i j
    refine ⟨fun hn => ?_,fun g hg => ?_⟩
    · have he : z i=z j := by
        by_contra hne
        apply hn
        change (ofLp (P i j s)).fst=0
        rw [hRespect i j hne]
        rfl
      change (1 : G) • cutLabels _ s j = cutLabels _ s i
      rw [one_smul]
      funext r
      simp [cutLabels,he]
    · change (ofLp (P i j s)).snd g=0
      rw [hScalar]
      rfl
  · exact fun s _ i j => hScalar s i j


end Novikov.Cut
