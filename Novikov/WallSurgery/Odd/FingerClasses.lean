module

public import Novikov.WallSurgery.Odd.FingerPushHom
public import Novikov.WallSurgery.Odd.FingerTransport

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

section Lifts

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {M : Type u} [TopologicalSpace M]
  {U : UniversalCover π Y} {φ : C(M, Y)} {k : ℕ}

local notation "S" => HandleSphere (k + 1)

theorem sphereImage_coverAvoid_homotopy (C : Set M) (g0 g1 : C(S, Cover U φ))
    (h0 : ∀ s, (g0 s).1.1 ∈ Cᶜ) (h1 : ∀ s, (g1 s).1.1 ∈ Cᶜ) (F : unitInterval × S → Cover U φ)
    (hF : Continuous F) (e0 : ∀ s, F (0, s) = g0 s) (e1 : ∀ s, F (1, s) = g1 s)
    (h : ∀ p, (F p).1.1 ∈ Cᶜ) :
    (sphereImage (coverAvoid C g0 h0) : Homology ℤ (Cover U (offMap φ C)) k) =
      sphereImage (coverAvoid C g1 h1) := by
  have H : (coverAvoid C g0 h0).Homotopic (coverAvoid C g1 h1) := by
    refine ⟨{ toFun := coverAvoid C ⟨F, hF⟩ h
              continuous_toFun := (coverAvoid C ⟨F, hF⟩ h).continuous
              map_zero_left := fun s => ?_
              map_one_left := fun s => ?_ }⟩
    · refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
      · exact congrArg (fun y : Cover U φ => y.1.1) (e0 s)
      · exact congrArg (fun y : Cover U φ => y.1.2) (e0 s)
    · refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
      · exact congrArg (fun y : Cover U φ => y.1.1) (e1 s)
      · exact congrArg (fun y : Cover U φ => y.1.2) (e1 s)
  change Homology.map ℤ (coverAvoid C g0 h0) k (Even.sphereClass k) =
    Homology.map ℤ (coverAvoid C g1 h1) k (Even.sphereClass k)
  rw [Homology.map_eq_of_homotopic ℤ H]

theorem sphereImage_coverAvoid_congr (C : Set M) {g0 g1 : C(S, Cover U φ)}
    (h0 : ∀ s, (g0 s).1.1 ∈ Cᶜ) (h1 : ∀ s, (g1 s).1.1 ∈ Cᶜ) (e : ∀ s, g0 s = g1 s) :
    (sphereImage (coverAvoid C g0 h0) : Homology ℤ (Cover U (offMap φ C)) k) =
      sphereImage (coverAvoid C g1 h1) := by
  obtain rfl : g0 = g1 := ContinuousMap.ext e
  rfl

theorem map_coverRestrict_sphereImage {C C' : Set M} (h : C ⊆ C') (g : C(S, Cover U φ))
    (hg : ∀ s, (g s).1.1 ∈ C'ᶜ) :
    Homology.map ℤ (coverRestrict (U := U) (φ := φ) h) k (sphereImage (coverAvoid C' g hg)) =
      sphereImage (coverAvoid C g fun s hs => hg s (h hs)) := by
  rw [map_sphereImage]
  rfl

theorem deck_sphereImage_coverAvoid (C : Set M) (a : π) (g : C(S, Cover U φ))
    (hg : ∀ s, (g s).1.1 ∈ Cᶜ) :
    deckAction U (offMap φ C) k a (sphereImage (coverAvoid C g hg)) =
      sphereImage (coverAvoid C ((translate π a : C(Cover U φ, Cover U φ)).comp g)
        fun s => hg s) := by
  change Homology.map ℤ (translate π a : C(Cover U (offMap φ C), Cover U (offMap φ C))) k
    (sphereImage (coverAvoid C g hg)) = _
  rw [map_sphereImage]
  rfl

theorem map_coverRestrict_deck {C C' : Set M} (h : C ⊆ C') (a : π)
    (y : Homology ℤ (Cover U (offMap φ C')) k) :
    Homology.map ℤ (coverRestrict (U := U) (φ := φ) h) k (deckAction U (offMap φ C') k a y) =
      deckAction U (offMap φ C) k a (Homology.map ℤ (coverRestrict (U := U) (φ := φ) h) k y) := by
  have e : (coverRestrict (U := U) (φ := φ) h).comp
      (translate π a : C(Cover U (offMap φ C'), Cover U (offMap φ C'))) =
      (translate π a : C(Cover U (offMap φ C), Cover U (offMap φ C))).comp
        (coverRestrict h) := rfl
  change Homology.map ℤ (coverRestrict h) k (Homology.map ℤ
      (translate π a : C(Cover U (offMap φ C'), Cover U (offMap φ C'))) k y) =
    Homology.map ℤ (translate π a : C(Cover U (offMap φ C), Cover U (offMap φ C))) k
      (Homology.map ℤ (coverRestrict h) k y)
  rw [← LinearMap.comp_apply, ← Homology.map_comp, e, Homology.map_comp, LinearMap.comp_apply]

theorem continuous_capRadial_time (κ : ℝ) :
    Continuous fun p : ℝ × EuclideanSpace ℝ (Fin (k + 1)) => capRadial κ p.1 p.2 := by
  have h : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin (k + 1)) => (√(1 + ‖p.2‖ ^ 2))⁻¹ :=
    (Real.continuous_sqrt.comp (continuous_const.add (continuous_snd.norm.pow 2))).inv₀
      fun p => (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + ‖p.2‖ ^ 2 by positivity)).ne'
  exact (((continuous_const.sub continuous_fst).add
    (continuous_fst.mul (continuous_const.mul h))).smul continuous_snd)

theorem capRadial_time_ne_zero {κ τ : ℝ} (hκ : 0 < κ) (h0 : 0 ≤ τ) (h1 : τ ≤ 1)
    {y : EuclideanSpace ℝ (Fin (k + 1))} (hy : y ≠ 0) : capRadial κ τ y ≠ 0 := by
  unfold capRadial
  refine smul_ne_zero (ne_of_gt ?_) hy
  have h2 : 0 < κ * (√(1 + ‖y‖ ^ 2))⁻¹ :=
    mul_pos hκ (inv_pos.2 (Real.sqrt_pos.2 (by positivity)))
  rcases eq_or_lt_of_le h0 with h | h
  · rw [← h]
    norm_num
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 h1) (mul_pos h h2)

theorem capRadial_one_unit (κ : ℝ) {y : EuclideanSpace ℝ (Fin (k + 1))} (hy : ‖y‖ = 1) :
    capRadial κ 1 y = fingerLam κ • y := by
  rw [capRadial_one_eq, ballSquash, smul_smul, hy]
  congr 1
  unfold fingerLam
  change κ * (√(1 + 1 ^ 2))⁻¹ = κ * (1 / √(1 + 1 ^ 2))
  rw [one_div]

theorem capShrink_zero (κ : ℝ) (s : S) :
    capShrink (d := k) (m := k) κ 1 (s, 0) = (s, 0) :=
  Prod.ext rfl (smul_zero _)

end Lifts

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

structure IsFingerTubes (P : DegreeOneNormalMap.{u} (1 : π →* ℤˣ) U A ξ k z)
    (f H G : ι → FramedTube U P.map k) (i j : ι) (a : π)
    (ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (m : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k)) (σ κ : ℝ)
    (x1 z1 : EuclideanSpace ℝ (Fin k)) : Prop where
  system : P.IsTubeSystem G
  off : ∀ l, l ≠ j → ∀ p, G l p = H l (capShrink κ 1 p)
  inner : ∀ p, p.1 ∈ germBall (k := k) true x1 (σ * squash 2) →
    G j p = a⁻¹ • f i (fingerMap ℓ m σ κ x1 z1 1 p)
  outer : ∀ p, p.1 ∉ germBall (k := k) true x1 (σ * squash 2) → G j p = H j (capShrink κ 1 p)

variable (D : IsFingerData f H i j a ℓ m r x1 z1 σ κ e')
  (E : IsFingerTubes P f H G i j a ℓ m σ κ x1 z1)

include D E

theorem core_far (l : ι) (s : S)
    (h : l = j → s ∉ germBall (k := k) true x1 (σ * squash 2)) : G l (s, 0) = H l (s, 0) := by
  by_cases hl : l = j
  · subst hl
    rw [E.outer (s, 0) (h rfl), capShrink_zero]
  · rw [E.off l hl (s, 0), capShrink_zero]

theorem core_inner {s : S} (hs : s ∈ germBall (k := k) true x1 (σ * squash 2)) :
    ∃ x : F₂, ‖x‖ < 2 ∧ σ • ballSquash x + x1 = (capCoord (d := k) (m := k) true (s, 0)).1 ∧
      (G j (s, 0)).1.1 = chartBase (f i) ℓ σ x1 z1 (x, fingerHeight x, 0) := by
  have hσ := D.offset.σpos
  set X := (capCoord (d := k) (m := k) true (s, (0 : F₁))).1 with hX
  have hn : ‖σ⁻¹ • (X - x1)‖ < squash 2 := by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hσ.le, inv_mul_lt_iff₀ hσ]
    exact hs.2
  have h1 : ‖σ⁻¹ • (X - x1)‖ < 1 := hn.trans (squash_lt_one' 2)
  refine ⟨ballStretch (σ⁻¹ • (X - x1)), norm_ballStretch_lt h1 hn, ?_, ?_⟩
  · rw [ballSquash_ballStretch h1, smul_inv_smul₀ hσ.ne', sub_add_cancel]
  rw [E.inner (s, 0) hs]
  have h2 : germParam m κ (s, (0 : F₁)) = (X, 0, 0) := by
    have h3 : capRadial κ 1 (0 : F₁) = 0 := smul_zero _
    change (X, (m (capRadial κ 1 (0 : F₁))).1, (m (capRadial κ 1 (0 : F₁))).2) = _
    rw [h3, map_zero]
    rfl
  have h4 : chartShiftInv σ x1 z1 (X, (0 : ℝ), (0 : F₂)) =
      (ballStretch (σ⁻¹ • (X - x1)), 0, 0) := by
    have h5 : fingerTimeInv 0 = 0 := by
      have h := fingerTimeInv_fingerTime 0
      rwa [fingerTime_zero] at h
    have h6 : (1 - (0 : ℝ) / 3) • x1 = x1 := by rw [zero_div, sub_zero, one_smul]
    have h7 : σ⁻¹ • ((0 : F₂) - ((0 : ℝ) / 3) • z1) = 0 := by
      rw [zero_div, zero_smul, sub_zero, smul_zero]
    change (ballStretch (σ⁻¹ • (X - (1 - (0 : ℝ) / 3) • x1)), fingerTimeInv 0,
      ballStretch (σ⁻¹ • ((0 : F₂) - ((0 : ℝ) / 3) • z1))) = _
    rw [h5, h6, h7]
    exact Prod.ext rfl (Prod.ext rfl (smul_zero _))
  have h8 : fingerShear 1 (ballStretch (σ⁻¹ • (X - x1)), (0 : ℝ), (0 : F₂)) =
      (ballStretch (σ⁻¹ • (X - x1)), fingerHeight (ballStretch (σ⁻¹ • (X - x1))), 0) := by
    unfold fingerShear
    rw [one_mul, zero_add]
  unfold fingerMap
  rw [h2, h4, h8]
  rfl

theorem chartBase_mem_coreUnion_fingers (v : V) :
    chartBase (f i) ℓ σ x1 z1 v ∈ coreUnion G ↔ v ∈ graphX fingerHeight ∪ planeZ k := by
  have hinj := (isOpenEmbedding_chartBase (i := i) (ℓ := ℓ) (x1 := x1) (z1 := z1) D.source
    D.offset.σpos).injective
  have hσ := D.offset.σpos
  have hQ : ∀ x : F₂, ‖σ • ballSquash x‖ = σ * squash ‖x‖ := fun x => by
    rw [norm_smul, Real.norm_of_nonneg hσ.le, norm_ballSquash]
  have hout : ∀ x : F₂, 2 ≤ ‖x‖ →
      capSphere' true (σ • ballSquash x + x1) ∉ germBall (k := k) true x1 (σ * squash 2) := by
    intro x hx h
    have h1 := h.2
    rw [capCoord_fst_capSphere, add_sub_cancel_right, hQ] at h1
    exact absurd (lt_of_mul_lt_mul_left h1 hσ.le) (not_lt.2 (strictMono_squash.monotone hx))
  constructor
  · intro h
    obtain ⟨l, s, h⟩ := mem_iUnion.1 h
    change (G l (s, 0)).1.1 = _ at h
    by_cases hc : l = j ∧ s ∈ germBall (k := k) true x1 (σ * squash 2)
    · obtain ⟨rfl, hs⟩ := hc
      obtain ⟨x, -, -, h1⟩ := core_inner D E hs
      have h2 := hinj (h.symm.trans h1)
      exact Or.inl (by rw [h2]; exact ⟨rfl, rfl⟩)
    · rw [core_far D E l s fun hl hs => hc ⟨hl, hs⟩] at h
      rcases core_eq_chartBase D.source D.germ D.offset h with ⟨h1, hl, hs⟩ | ⟨h1, -, -⟩
      swap
      · exact Or.inr h1
      have hx : 2 ≤ ‖v.1‖ := by
        refine not_lt.1 fun hlt => hc ⟨hl, ?_⟩
        rw [hs]
        refine ⟨capSphere_mem_capDomain true _ 0, ?_⟩
        rw [capCoord_fst_capSphere, add_sub_cancel_right, hQ]
        exact mul_lt_mul_of_pos_left (strictMono_squash hlt) hσ
      refine Or.inl ⟨?_, h1.2⟩
      rw [h1.1, fingerHeight_eq_zero (one_le_two.trans hx)]
  · rintro (h | h)
    swap
    · have hc := core_planeZ D.germ D.offset h
      refine mem_iUnion.2 ⟨i, capSphere' false (σ • ballSquash v.2.2 + z1), ?_⟩
      change (G i (_, 0)).1.1 = _
      rw [core_far D E i _ fun _ hs => ?_]
      · exact hc
      refine germ_disjoint D (germ_x1_subset D squash_two_le hs) ⟨capSphere_mem_capDomain _ _ _, ?_⟩
      rw [capCoord_fst_capSphere, add_sub_cancel_right, hQ]
      exact mul_lt_of_lt_one_right hσ (squash_lt_one' _)
    by_cases hx : ‖v.1‖ < 2
    · have hs : capSphere' true (σ • ballSquash v.1 + x1) ∈
          germBall (k := k) true x1 (σ * squash 2) := by
        refine ⟨capSphere_mem_capDomain true _ 0, ?_⟩
        rw [capCoord_fst_capSphere, add_sub_cancel_right, hQ]
        exact mul_lt_mul_of_pos_left (strictMono_squash hx) hσ
      obtain ⟨x, -, h1, h2⟩ := core_inner D E hs
      rw [capCoord_fst_capSphere] at h1
      have h3 : x = v.1 := injective_ballSquash
        ((smul_right_injective F₂ hσ.ne') (add_right_cancel h1))
      refine mem_iUnion.2 ⟨j, _, h2.trans ?_⟩
      rw [h3, ← h.1, ← h.2]
    · have hx2 : 2 ≤ ‖v.1‖ := not_lt.1 hx
      have h0 : v ∈ planeX k := by
        refine ⟨?_, h.2⟩
        rw [h.1, fingerHeight_eq_zero (one_le_two.trans hx2)]
      refine mem_iUnion.2 ⟨j, capSphere' true (σ • ballSquash v.1 + x1), ?_⟩
      change (G j (_, 0)).1.1 = _
      rw [core_far D E j _ fun _ => hout v.1 hx2]
      exact core_planeX D.germ D.offset h0

theorem coreUnion_union_box :
    coreUnion H ∪ chartBase (f i) ℓ σ x1 z1 '' fingerBox k =
      coreUnion G ∪ chartBase (f i) ℓ σ x1 z1 '' fingerBox k := by
  have hbox : ∀ (x : F₂) (t : ℝ), ‖x‖ < 2 → |t| ≤ 10 → (x, t, (0 : F₂)) ∈ fingerBox k :=
    fun x t hx ht => ⟨hx.le.trans (by norm_num), ht, by
      change ‖(0 : F₂)‖ ≤ 10
      rw [norm_zero]
      norm_num⟩
  have h4 : ∀ x : F₂, |fingerHeight x| ≤ 10 := fun x => by
    rw [abs_of_nonneg ((isFingerHeight (k := k)).nonneg x)]
    exact ((isFingerHeight (k := k)).le_four x).trans (by norm_num)
  have key : ∀ (l : ι) (s : S),
      ((H l (s, 0)).1.1 ∈ chartBase (f i) ℓ σ x1 z1 '' fingerBox k ∧
        (G l (s, 0)).1.1 ∈ chartBase (f i) ℓ σ x1 z1 '' fingerBox k) ∨
      G l (s, 0) = H l (s, 0) := by
    intro l s
    by_cases hc : l = j ∧ s ∈ germBall (k := k) true x1 (σ * squash 2)
    swap
    · exact Or.inr (core_far D E l s fun hl hs => hc ⟨hl, hs⟩)
    obtain ⟨rfl, hs⟩ := hc
    obtain ⟨x, hx, h1, h2⟩ := core_inner D E hs
    refine Or.inl ⟨⟨(x, 0, 0), hbox x 0 hx (by norm_num), ?_⟩,
      ⟨(x, fingerHeight x, 0), hbox x _ hx (h4 x), h2.symm⟩⟩
    have h0 : (x, (0 : ℝ), (0 : F₂)) ∈ planeX k := ⟨rfl, rfl⟩
    rw [← core_planeX D.germ D.offset h0]
    change (H l (capSphere' true (σ • ballSquash x + x1), 0)).1.1 = _
    rw [h1, capSphere_capCoord hs.1]
  refine Subset.antisymm ?_ ?_
  all_goals
    rintro y (hy | hy)
    swap
    · exact Or.inr hy
    obtain ⟨l, s, rfl⟩ := mem_iUnion.1 hy
    rcases key l s with h | h
  · exact Or.inr h.1
  · exact Or.inl (mem_iUnion.2 ⟨l, s, congrArg (fun y : Cover U P.map => y.1.1) h⟩)
  · exact Or.inr h.2
  · exact Or.inl (mem_iUnion.2 ⟨l, s, (congrArg (fun y : Cover U P.map => y.1.1) h).symm⟩)

end Setting

end Novikov.WallSurgery.Odd
