module

public import Novikov.WallSurgery.Odd.HandleHomology
public import Novikov.WallSurgery.Odd.HandleSuspension

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

open Novikov.Wall
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (sphereClass)
open Novikov.SmoothCobordism (HandleSphere)

universe u v

section Floor

variable (k : ℕ)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

theorem subsingleton_homology_holeComplement (hk : 2 ≤ k) (c : F₁) (hc : ‖c‖ = 3) :
    Subsingleton (Homology ℤ (holeComplement k c) 1) := by
  have hS : Subsingleton (Homology ℤ (HandleSphere (k + 1)) 1) := by
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    exact Novikov.HomotopySphere.subsingleton_homology_sphere m 0 (by omega)
  have ha : ∀ a : HandleSphere (k + 1), ‖(a : F₁)‖ = 1 := fun a => mem_sphere_zero_iff_norm.1 a.2
  have hb : ∀ a : HandleSphere (k + 1), ‖c + (a : F₁)‖ < 7 ∧ 1 / 2 < ‖c + (a : F₁) - c‖ := by
    intro a
    refine ⟨(norm_add_le _ _).trans_lt (by rw [hc, ha]; norm_num), ?_⟩
    rw [add_sub_cancel_left, ha]
    norm_num
  let s : C(HandleSphere (k + 1), holeComplement k c) :=
    ⟨fun a => ⟨⟨c + a, mem_ball_zero_iff.2 (hb a).1⟩, (hb a).2⟩,
      ((continuous_const.add continuous_subtype_val).subtype_mk _).subtype_mk _⟩
  have hx : ∀ x : holeComplement k c, x.1.1 - c ≠ 0 := fun x h => by
    have h' : 1 / 2 < ‖x.1.1 - c‖ := x.2
    rw [h, norm_zero] at h'
    linarith
  have hxc : Continuous fun x : holeComplement k c => x.1.1 - c :=
    (continuous_subtype_val.comp continuous_subtype_val).sub continuous_const
  have hrm : ∀ x : holeComplement k c,
      ‖x.1.1 - c‖⁻¹ • (x.1.1 - c) ∈ sphere (0 : F₁) 1 := fun x => by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hx x))]
  have hic : Continuous fun x : holeComplement k c => ‖x.1.1 - c‖⁻¹ :=
    hxc.norm.inv₀ fun x => norm_ne_zero_iff.2 (hx x)
  let r : C(holeComplement k c, HandleSphere (k + 1)) :=
    ⟨fun x => ⟨_, hrm x⟩, (hic.smul hxc).subtype_mk _⟩
  have h : (ContinuousMap.id (holeComplement k c)).Homotopic (s.comp r) := by
    refine homotopic_of_segment k c _ _ fun t x => ?_
    set d : ℝ := ‖x.1.1 - c‖ with hd
    have hd0 : 0 < d := norm_pos_iff.2 (hx x)
    have hd2 : 1 / 2 < d := x.2
    have e : (1 - (t : ℝ)) • ((ContinuousMap.id (holeComplement k c)) x).1.1 +
        (t : ℝ) • ((s.comp r) x).1.1 =
          (1 - (t : ℝ)) • x.1.1 + (t : ℝ) • (c + d⁻¹ • (x.1.1 - c)) := rfl
    rw [e]
    constructor
    · have h₁ : x.1.1 ∈ ball (0 : F₁) 7 := x.1.2
      have h₂ : c + d⁻¹ • (x.1.1 - c) ∈ ball (0 : F₁) 7 := mem_ball_zero_iff.2 (hb (r x)).1
      exact mem_ball_zero_iff.1 ((convex_ball (0 : F₁) 7) h₁ h₂ (sub_nonneg.2 t.2.2) t.2.1
        (sub_add_cancel 1 (t : ℝ)))
    · have e' : (1 - (t : ℝ)) • x.1.1 + (t : ℝ) • (c + d⁻¹ • (x.1.1 - c)) - c =
          ((1 - (t : ℝ)) + (t : ℝ) * d⁻¹) • (x.1.1 - c) := by module
      have hpos : 0 ≤ (1 - (t : ℝ)) + (t : ℝ) * d⁻¹ :=
        add_nonneg (sub_nonneg.2 t.2.2) (mul_nonneg t.2.1 (inv_nonneg.2 hd0.le))
      rw [e', norm_smul, Real.norm_of_nonneg hpos, ← hd, add_mul, mul_assoc,
        inv_mul_cancel₀ hd0.ne', mul_one]
      rcases le_or_gt d 1 with h1 | h1
      · nlinarith [mul_nonneg t.2.1 (sub_nonneg.2 h1)]
      · nlinarith [mul_nonneg (sub_nonneg.2 t.2.2) (sub_nonneg.2 h1.le)]
  refine ⟨fun a b => ?_⟩
  have key : ∀ z : Homology ℤ (holeComplement k c) 1, z = 0 := by
    intro z
    have h₁ := LinearMap.congr_fun (Homology.map_eq_of_homotopic ℤ h 1) z
    rw [homologyMap_map_id, homologyMap_map_comp,
      Subsingleton.elim (Homology.map ℤ r 1 z) 0, map_zero] at h₁
    exact h₁
  rw [key a, key b]

theorem subsingleton_homology_floor (hk : 2 ≤ k) :
    Subsingleton (Homology ℤ (HandleFloor k) 1) := by
  have : ContractibleSpace (HandleBall k) :=
    (convex_ball _ _).contractibleSpace (nonempty_ball.2 (by norm_num))
  have : Subsingleton (Homology ℤ (HandleBall k) (1 + 1)) :=
    Chains.subsingleton_of_contractible ℤ 1
  have h₁ := subsingleton_homology_holeComplement k hk (handleCenter k) (norm_handleCenter k)
  have h₂ := subsingleton_homology_holeComplement k hk (-handleCenter k)
    (by rw [norm_neg, norm_handleCenter])
  refine ⟨fun a b => ?_⟩
  have key : ∀ z : Homology ℤ (HandleFloor k) 1, z = 0 := fun z =>
    eq_zero_of_mayerVietoris _ _ (isOpen_holeComplement k _) (isOpen_holeComplement k _)
      (holeComplement_union k) 1 z (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  rw [key a, key b]

def pantsSet : Set (HandleFloor k) :=
  {x | ‖x.1.1‖ ≤ 6 ∧ 1 ≤ ‖x.1.1 - handleCenter k‖ ∧ 1 ≤ ‖x.1.1 + handleCenter k‖}

theorem isClosed_pantsSet : IsClosed (pantsSet k) := by
  have h : Continuous fun x : HandleFloor k => x.1.1 :=
    continuous_subtype_val.comp continuous_subtype_val
  exact (isClosed_le h.norm continuous_const).inter
    ((isClosed_le continuous_const (h.sub continuous_const).norm).inter
      (isClosed_le continuous_const (h.add continuous_const).norm))

theorem injective_pants_zero (hk : 1 ≤ k) {K : Set (HandleFloor k)} (h : K ⊆ pantsSet k)
    (κ : C(offSlice K 0, Fin 3))
    (hκ : ∀ x : offSlice (pantsSet k) 0,
      (‖x.1.1.1.1 - handleCenter k‖ < 1 → κ (sliceInclusion h 0 x) = 0) ∧
      (‖x.1.1.1.1 + handleCenter k‖ < 1 → κ (sliceInclusion h 0 x) = 1) ∧
      (6 < ‖x.1.1.1.1‖ → κ (sliceInclusion h 0 x) = 2))
    (z : Homology ℤ (offSlice (pantsSet k) 0) 0)
    (hz : Homology.map ℤ (sliceInclusion h 0) 0 z = 0) : z = 0 := by
  have hrank : 1 < Module.rank ℝ F₁ := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.succ_lt_succ hk
  have hc := norm_handleCenter k
  set e : F₁ := EuclideanSpace.single 0 1 with he
  have hen : ‖e‖ = 1 := by rw [he, PiLp.norm_single, norm_one]
  have annulus : ∀ (c : F₁) (lo hi : ℝ), 0 ≤ lo →
      (∀ x : F₁, lo < ‖x - c‖ → ‖x - c‖ < hi → (‖x‖ < 7 ∧ 1 / 2 < ‖x - handleCenter k‖ ∧
        1 / 2 < ‖x + handleCenter k‖) ∧ ¬(‖x‖ ≤ 6 ∧ 1 ≤ ‖x - handleCenter k‖ ∧
          1 ≤ ‖x + handleCenter k‖)) →
      ∀ p q : offSlice (pantsSet k) 0, lo < ‖p.1.1.1.1 - c‖ → ‖p.1.1.1.1 - c‖ < hi →
        lo < ‖q.1.1.1.1 - c‖ → ‖q.1.1.1.1 - c‖ < hi → Joined p q := by
    intro c lo hi hlo hmem p q p₁ p₂ q₁ q₂
    set S : Set F₁ := {x | lo < ‖x - c‖ ∧ ‖x - c‖ < hi} with hS
    have hSpc : IsPathConnected S := by
      have himg : S = (fun a : ℝ × F₁ => c + a.1 • a.2) '' (Ioo lo hi ×ˢ sphere (0 : F₁) 1) := by
        ext x
        constructor
        · intro hx
          have hpos : 0 < ‖x - c‖ := hlo.trans_lt hx.1
          refine ⟨(‖x - c‖, ‖x - c‖⁻¹ • (x - c)), ⟨hx, ?_⟩, ?_⟩
          · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
              inv_mul_cancel₀ hpos.ne']
          · change c + ‖x - c‖ • ‖x - c‖⁻¹ • (x - c) = x
            rw [smul_inv_smul₀ hpos.ne', add_sub_cancel]
        · rintro ⟨⟨s, u⟩, ⟨hs, hu⟩, rfl⟩
          have hn : ‖c + s • u - c‖ = s := by
            rw [add_sub_cancel_left, norm_smul, mem_sphere_zero_iff_norm.1 hu, mul_one,
              Real.norm_of_nonneg (hlo.trans hs.1.le)]
          change lo < ‖c + s • u - c‖ ∧ ‖c + s • u - c‖ < hi
          rw [hn]
          exact hs
      rw [himg]
      have hI : IsPathConnected (Ioo lo hi) :=
        (convex_Ioo lo hi).isPathConnected ⟨_, p₁, p₂⟩
      exact (hI.prod (isPathConnected_sphere hrank 0 zero_le_one)).image
        (continuous_const.add (continuous_fst.smul continuous_snd))
    have : PathConnectedSpace S := isPathConnected_iff_pathConnectedSpace.1 hSpc
    have hw : ∀ x : S, x.1 ∈ ball (0 : F₁) 7 := fun x =>
      mem_ball_zero_iff.2 (hmem x.1 x.2.1 x.2.2).1.1
    let g : C(S, offSlice (pantsSet k) 0) :=
      ⟨fun x => ⟨(⟨⟨x.1, hw x⟩, (hmem x.1 x.2.1 x.2.2).1.2.1, by
          change 1 / 2 < ‖x.1 - -handleCenter k‖
          rw [sub_neg_eq_add]
          exact (hmem x.1 x.2.1 x.2.2).1.2.2⟩, 0),
          fun hK => absurd hK (hmem x.1 x.2.1 x.2.2).2⟩, by
        exact ((((continuous_subtype_val.subtype_mk _).subtype_mk _).prodMk
          continuous_const).subtype_mk _)⟩
    have hg : ∀ (r : offSlice (pantsSet k) 0) (h₁ : lo < ‖r.1.1.1.1 - c‖)
        (h₂ : ‖r.1.1.1.1 - c‖ < hi), g ⟨r.1.1.1.1, h₁, h₂⟩ = r := by
      intro r h₁ h₂
      exact Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
    have h := (PathConnectedSpace.joined (⟨p.1.1.1.1, p₁, p₂⟩ : S) ⟨q.1.1.1.1, q₁, q₂⟩).map
      g.continuous
    rwa [hg, hg] at h
  have hb : ∀ (s : ℝ), |s| < 7 → 1 / 2 < |s - 3| → 1 / 2 < |s + 3| →
      ‖s • e‖ < 7 ∧ 1 / 2 < ‖s • e - handleCenter k‖ ∧ 1 / 2 < ‖s • e + handleCenter k‖ := by
    intro s h₁ h₂ h₃
    have hce : handleCenter k = (3 : ℝ) • e := by
      refine PiLp.ext fun i => ?_
      by_cases hi : i = 0 <;> simp [handleCenter, he, hi]
    rw [hce, ← sub_smul, ← add_smul, norm_smul, norm_smul, norm_smul, hen, mul_one, mul_one,
      mul_one]
    exact ⟨h₁, h₂, h₃⟩
  have hbase : ∀ (s : ℝ), |s| < 7 → 1 / 2 < |s - 3| → 1 / 2 < |s + 3| →
      (6 < |s| ∨ |s - 3| < 1 ∨ |s + 3| < 1) →
      ∃ b : offSlice (pantsSet k) 0, b.1.1.1.1 = s • e := by
    intro s h₁ h₂ h₃ h₄
    have h := hb s h₁ h₂ h₃
    have h' : 1 / 2 < ‖s • e - -handleCenter k‖ := by
      rw [sub_neg_eq_add]
      exact h.2.2
    refine ⟨⟨(⟨⟨s • e, mem_ball_zero_iff.2 h.1⟩, h.2.1, h'⟩, 0), fun hK => ?_⟩, rfl⟩
    have hce : handleCenter k = (3 : ℝ) • e := by
      refine PiLp.ext fun i => ?_
      by_cases hi : i = 0 <;> simp [handleCenter, he, hi]
    have hK' : ‖s • e‖ ≤ 6 ∧ 1 ≤ ‖s • e - handleCenter k‖ ∧ 1 ≤ ‖s • e + handleCenter k‖ := hK
    rw [hce, ← sub_smul, ← add_smul, norm_smul, norm_smul, norm_smul, hen, mul_one, mul_one,
      mul_one, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs] at hK'
    rcases h₄ with h₄ | h₄ | h₄
    · linarith [hK'.1]
    · linarith [hK'.2.1]
    · linarith [hK'.2.2]
  obtain ⟨b₀, hb₀⟩ := hbase (15 / 4) (by norm_num) (by norm_num [abs_of_pos])
    (by norm_num [abs_of_pos]) (Or.inr (Or.inl (by norm_num [abs_of_pos])))
  obtain ⟨b₁, hb₁⟩ := hbase (-(9 / 4)) (by norm_num [abs_of_neg]) (by norm_num [abs_of_neg])
    (by norm_num [abs_of_pos]) (Or.inr (Or.inr (by norm_num [abs_of_pos])))
  obtain ⟨b₂, hb₂⟩ := hbase (13 / 2) (by norm_num [abs_of_pos]) (by norm_num [abs_of_pos])
    (by norm_num [abs_of_pos]) (Or.inl (by norm_num [abs_of_pos]))
  let s : C(Fin 3, offSlice (pantsSet k) 0) := ⟨![b₀, b₁, b₂], continuous_of_discreteTopology⟩
  have hce : handleCenter k = (3 : ℝ) • e := by
    refine PiLp.ext fun i => ?_
    by_cases hi : i = 0 <;> simp [handleCenter, he, hi]
  have hdist : ∀ a b : ℝ, ‖a • e - b • e‖ = |a - b| := fun a b => by
    rw [← sub_smul, norm_smul, hen, mul_one, Real.norm_eq_abs]
  have n₀ : ‖b₀.1.1.1.1 - handleCenter k‖ = 3 / 4 := by
    rw [hb₀, hce, hdist]
    norm_num [abs_of_pos]
  have n₁ : ‖b₁.1.1.1.1 - -handleCenter k‖ = 3 / 4 := by
    rw [hb₁, hce, ← neg_smul, hdist]
    norm_num [abs_of_pos]
  have n₂ : ‖b₂.1.1.1.1 - 0‖ = 13 / 2 := by
    rw [sub_zero, hb₂, norm_smul, hen, mul_one, Real.norm_of_nonneg (by norm_num)]
  have joined : ∀ x : offSlice (pantsSet k) 0,
      Joined x ((s.comp (κ.comp (sliceInclusion h 0))) x) := by
    intro x
    have hx : x.1.1.1.1 ∈ ball (0 : F₁) 7 := x.1.1.1.2
    have hx₁ : 1 / 2 < ‖x.1.1.1.1 - handleCenter k‖ := x.1.1.2.1
    have hx₂ : 1 / 2 < ‖x.1.1.1.1 - -handleCenter k‖ := x.1.1.2.2
    have hout : ¬(‖x.1.1.1.1‖ ≤ 6 ∧ 1 ≤ ‖x.1.1.1.1 - handleCenter k‖ ∧
        1 ≤ ‖x.1.1.1.1 + handleCenter k‖) := fun hK =>
      x.2 hK (Subsingleton.elim _ _)
    by_cases h₁ : ‖x.1.1.1.1 - handleCenter k‖ < 1
    · have e₁ : (s.comp (κ.comp (sliceInclusion h 0))) x = b₀ := by
        change ![b₀, b₁, b₂] (κ (sliceInclusion h 0 x)) = b₀
        rw [(hκ x).1 h₁]
        rfl
      rw [e₁]
      refine annulus (handleCenter k) (1 / 2) 1 (by norm_num) (fun y y₁ y₂ => ?_) x b₀ hx₁ h₁
        (by rw [n₀]; norm_num) (by rw [n₀]; norm_num)
      have hy : ‖y‖ < 5 := by
        have := norm_le_norm_sub_add y (handleCenter k)
        linarith
      have hy' : 5 < ‖y + handleCenter k‖ := by
        have h := norm_sub_le_norm_sub_add_norm_sub (handleCenter k) y (-handleCenter k)
        rw [sub_neg_eq_add, sub_neg_eq_add, ← two_smul ℝ (handleCenter k), norm_smul, hc,
          norm_sub_rev (handleCenter k), Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
        linarith
      exact ⟨⟨by linarith, y₁, by linarith⟩, fun hK => by linarith [hK.2.1]⟩
    by_cases h₂ : ‖x.1.1.1.1 + handleCenter k‖ < 1
    · have e₁ : (s.comp (κ.comp (sliceInclusion h 0))) x = b₁ := by
        change ![b₀, b₁, b₂] (κ (sliceInclusion h 0 x)) = b₁
        rw [(hκ x).2.1 h₂]
        rfl
      rw [e₁]
      refine annulus (-handleCenter k) (1 / 2) 1 (by norm_num) (fun y y₁ y₂ => ?_) x b₁ hx₂
        (by rwa [sub_neg_eq_add]) (by rw [n₁]; norm_num) (by rw [n₁]; norm_num)
      have hy : ‖y‖ < 5 := by
        have := norm_le_norm_sub_add y (-handleCenter k)
        rw [norm_neg] at this
        linarith
      have hy' : 5 < ‖y - handleCenter k‖ := by
        have h := norm_sub_le_norm_sub_add_norm_sub (-handleCenter k) y (handleCenter k)
        rw [← neg_add', norm_neg, ← two_smul ℝ (handleCenter k), norm_smul, hc,
          norm_sub_rev (-handleCenter k), Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
        linarith
      rw [sub_neg_eq_add] at y₁ y₂
      exact ⟨⟨by linarith, by linarith, y₁⟩, fun hK => by linarith [hK.2.2]⟩
    have h₃ : 6 < ‖x.1.1.1.1‖ := by
      by_contra h₃
      exact hout ⟨le_of_not_gt h₃, le_of_not_gt h₁, le_of_not_gt h₂⟩
    have e₁ : (s.comp (κ.comp (sliceInclusion h 0))) x = b₂ := by
      change ![b₀, b₁, b₂] (κ (sliceInclusion h 0 x)) = b₂
      rw [(hκ x).2.2 h₃]
      rfl
    rw [e₁]
    refine annulus 0 6 7 (by norm_num) (fun y y₁ y₂ => ?_) x b₂ (by rwa [sub_zero])
      (by rw [sub_zero]; exact mem_ball_zero_iff.1 hx) (by rw [n₂]; norm_num)
      (by rw [n₂]; norm_num)
    rw [sub_zero] at y₁ y₂
    have hy₁ := norm_sub_norm_le y (handleCenter k)
    have hy₂ := norm_sub_norm_le y (-handleCenter k)
    rw [norm_neg, sub_neg_eq_add, hc] at hy₂
    rw [hc] at hy₁
    exact ⟨⟨y₂, by linarith, by linarith⟩, fun hK => by linarith [hK.1]⟩
  have h₄ := homologyMap_zero_of_joined (ContinuousMap.id _) (s.comp (κ.comp (sliceInclusion h 0)))
    joined z
  rw [homologyMap_map_id, homologyMap_map_comp, homologyMap_map_comp, hz, map_zero,
    map_zero] at h₄
  exact h₄

end Floor

end Novikov.WallSurgery.Odd
