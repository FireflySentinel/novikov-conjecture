module

public import Novikov.WallSurgery.Odd.HandleEllipsoid
public import Novikov.WallSurgery.Odd.HandleCover

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

open Novikov.Wall
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover sphereClass)
open Novikov.SmoothCobordism (HandleSphere)

universe u v

section Model

variable (k : ℕ)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

theorem smul_axisPoint (c s : ℝ) : c • axisPoint k s = axisPoint k (c * s) := by
  refine PiLp.ext fun i => ?_
  by_cases hi : i = 0 <;> simp [axisPoint, hi]

theorem axisPoint_add (s t : ℝ) : axisPoint k s + axisPoint k t = axisPoint k (s + t) := by
  refine PiLp.ext fun i => ?_
  by_cases hi : i = 0 <;> simp [axisPoint, hi]

def floorBase : Set F₁ :=
  {x | ‖x‖ < 7 ∧ 1 / 2 < ‖x - handleCenter k‖ ∧ 1 / 2 < ‖x + handleCenter k‖}

def beforeSet : Set F₁ := {x | ‖x - handleCenter k‖ = 1 ∨ ‖x + handleCenter k‖ = 1}

def afterSet : Set F₁ := {x | ‖x - handleCenter k‖ = 1 ∨ ‖x‖ = 6}

def pantsRegion : Set F₁ :=
  {x | ‖x‖ ≤ 6 ∧ 1 ≤ ‖x - handleCenter k‖ ∧ 1 ≤ ‖x + handleCenter k‖}

def floorPart (R : Set F₁) : Set (HandleFloor k) := {x | x.1.1 ∈ R}

theorem norm_axisPoint_sub_center (s : ℝ) : ‖axisPoint k s - handleCenter k‖ = |s - 3| := by
  rw [handleCenter_eq, norm_axisPoint_sub]

theorem norm_axisPoint_add_center (s : ℝ) : ‖axisPoint k s + handleCenter k‖ = |s + 3| := by
  rw [← sub_neg_eq_add, neg_handleCenter_eq, norm_axisPoint_sub, sub_neg_eq_add]

theorem axisPoint_mem_floorBase {s : ℝ} (h : 7 / 2 < s ∧ s < 7 ∨ -7 < s ∧ s < -(7 / 2)) :
    axisPoint k s ∈ floorBase k := by
  refine ⟨?_, ?_, ?_⟩
  · rw [norm_axisPoint, abs_lt]
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> constructor <;> linarith
  · rw [norm_axisPoint_sub_center, lt_abs]
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  · rw [norm_axisPoint_add_center, lt_abs]
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)

def upperData (R : Set F₁) : AxisData k (floorBase k) R where
  lo := 7 / 2
  hi := 7
  crossings := {x | axisPoint k x ∈ R}
  mem_base _ h₁ h₂ := axisPoint_mem_floorBase k (Or.inl ⟨h₁, h₂⟩)
  mem_removed _ _ _ h := h

def lowerData (R : Set F₁) : AxisData k (floorBase k) R where
  lo := -7
  hi := -(7 / 2)
  crossings := {x | axisPoint k x ∈ R}
  mem_base _ h₁ h₂ := axisPoint_mem_floorBase k (Or.inr ⟨h₁, h₂⟩)
  mem_removed _ _ _ h := h

theorem crossing_before {x : ℝ} (h : axisPoint k x ∈ beforeSet k) :
    x = 4 ∨ x = 2 ∨ x = -2 ∨ x = -4 := by
  rcases h with h | h
  · rw [norm_axisPoint_sub_center, abs_eq zero_le_one] at h
    rcases h with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
  · rw [norm_axisPoint_add_center, abs_eq zero_le_one] at h
    rcases h with h | h
    · exact Or.inr (Or.inr (Or.inl (by linarith)))
    · exact Or.inr (Or.inr (Or.inr (by linarith)))

theorem crossing_after {x : ℝ} (h : axisPoint k x ∈ afterSet k) :
    x = 4 ∨ x = 2 ∨ x = 6 ∨ x = -6 := by
  rcases h with h | h
  · rw [norm_axisPoint_sub_center, abs_eq zero_le_one] at h
    rcases h with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (Or.inl (by linarith))
  · rw [norm_axisPoint, abs_eq (by norm_num)] at h
    exact Or.inr (Or.inr h)

def rate : ℝ := (2 * √2)⁻¹

theorem rate_bounds : 1 / 3 < rate ∧ rate < 3 / 8 := by
  have h₁ : (4 / 3 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have h₂ : √2 < (3 / 2 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  unfold rate
  constructor
  · rw [one_div]
    exact inv_strictAnti₀ (by positivity) (by linarith)
  · rw [show (3 / 8 : ℝ) = (8 / 3)⁻¹ by norm_num]
    exact inv_strictAnti₀ (by norm_num) (by linarith)

theorem rate_ne_zero : rate ≠ 0 := (inv_pos.2 (by positivity)).ne'

theorem fibreHalf_swap_sphere (a : HandleSphere (k + 1)) :
    fibreHalf k (swapHead k (a : F₁)) = rate • swapHead k (a : F₁) := by
  rw [fibreHalf, norm_swapHead_sphere, one_pow, one_add_one_eq_two]
  rfl

def antipode : HandleSphere (k + 1) :=
  ⟨-(basePoint k : F₁), mem_sphere_zero_iff_norm.2 (by
    rw [norm_neg, mem_sphere_zero_iff_norm.1 (basePoint k).2])⟩

theorem handleTube_apply (c : F₁) (ρ : ℝ) (p a : HandleSphere (k + 1)) :
    handleTube k c ρ (p, (a : F₁)) =
      (c + (ρ + rate * lobe k a) • (p : F₁),
        (splitHead k (rate • swapHead k (a : F₁))).2) := by
  change (c + (ρ + fibreHalf k (swapHead k (a : F₁)) 0) • (p : F₁),
    (splitHead k (fibreHalf k (swapHead k (a : F₁)))).2) = _
  rw [fibreHalf_swap_sphere]
  rfl

theorem handleTube_meridian (c₀ ρ : ℝ) (a : HandleSphere (k + 1)) :
    handleTube k (axisPoint k c₀) ρ (basePoint k, (a : F₁)) =
      ((ellipsoid k (c₀ + ρ) rate rate a).1, WithLp.toLp 2 (ellipsoid k (c₀ + ρ) rate rate a).2) := by
  rw [handleTube_apply]
  refine Prod.ext ?_ ?_
  · change axisPoint k c₀ + (ρ + rate * lobe k a) • axisPoint k 1 =
      axisPoint k (c₀ + ρ + rate * lobe k a)
    rw [smul_axisPoint, axisPoint_add, mul_one, add_assoc]
  · rw [map_smul]
    rfl

theorem handleTube_antipode (c₀ ρ : ℝ) (a : HandleSphere (k + 1)) :
    handleTube k (axisPoint k c₀) ρ (antipode k, (a : F₁)) =
      ((ellipsoid k (c₀ - ρ) (-rate) rate a).1,
        WithLp.toLp 2 (ellipsoid k (c₀ - ρ) (-rate) rate a).2) := by
  rw [handleTube_apply]
  refine Prod.ext ?_ ?_
  · change axisPoint k c₀ + (ρ + rate * lobe k a) • -(axisPoint k 1) =
      axisPoint k (c₀ - ρ + -rate * lobe k a)
    rw [smul_neg, smul_axisPoint, mul_one, ← neg_one_smul ℝ (axisPoint k _), smul_axisPoint,
      axisPoint_add]
    congr 1
    ring
  · rw [map_smul]
    rfl

theorem lobe_basePoint (hk : 1 ≤ k) : lobe k (basePoint k) = 0 := by
  have h : (basePoint k : F₁) = EuclideanSpace.single 0 1 := rfl
  have h01 : (0 : Fin (k + 1)) ≠ 1 := fun e => by
    have := congrArg Fin.val e
    rw [Fin.val_zero, Fin.val_one', Nat.mod_eq_of_lt (by omega)] at this
    exact zero_ne_one this
  change (basePoint k : F₁) ((Equiv.swap (0 : Fin (k + 1)) 1).symm 0) = 0
  rw [Equiv.symm_swap, Equiv.swap_apply_left, h, PiLp.single_apply, ite_eq_right h01.symm]

theorem waist_basePoint_ne (hk : 1 ≤ k) : rate • waist k (basePoint k) ≠ 0 := by
  intro h
  have h' := (smul_eq_zero.1 h).resolve_left rate_ne_zero
  rcases lobe_of_waist_eq_zero k _ h' with h₁ | h₁ <;> rw [lobe_basePoint k hk] at h₁ <;>
    norm_num at h₁

def toFloor (R : Set F₁) : C(slab k (floorBase k) R, offSlice (floorPart k R) k) :=
  ⟨fun p => ⟨(⟨⟨p.1.1, mem_ball_zero_iff.2 p.2.1.1⟩, p.2.1.2.1, by
      change 1 / 2 < ‖p.1.1 - -handleCenter k‖
      rw [sub_neg_eq_add]
      exact p.2.1.2.2⟩, p.1.2), fun h => p.2.2 h⟩,
    (((((continuous_fst.comp continuous_subtype_val).subtype_mk _).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _)⟩

theorem sliceDomain_toFloor {R : Set F₁} (g : C(HandleSphere (k + 1), F₁ × (Fin k → ℝ)))
    (h : ∀ a, g a ∈ slab k (floorBase k) R) (a : HandleSphere (k + 1))
    (p : F₁ × F₂) (hp : p = ((g a).1, WithLp.toLp 2 (g a).2)) (hm : p ∈ handleDomain k) :
    sliceDomain (floorPart k R) (toFloor k R (intoSet _ g h a)) = ⟨p, hm⟩ := by
  subst hp
  rfl

theorem isClosed_floorPart {R : Set F₁} (h : IsClosed R) : IsClosed (floorPart k R) :=
  h.preimage (continuous_subtype_val.comp continuous_subtype_val)

theorem isClosed_beforeSet : IsClosed (beforeSet k) :=
  (isClosed_eq (continuous_id.sub continuous_const).norm continuous_const).union
    (isClosed_eq (continuous_id.add continuous_const).norm continuous_const)

theorem isClosed_afterSet : IsClosed (afterSet k) :=
  (isClosed_eq (continuous_id.sub continuous_const).norm continuous_const).union
    (isClosed_eq continuous_norm continuous_const)

theorem isClosed_pantsRegion : IsClosed (pantsRegion k) :=
  (isClosed_le continuous_norm continuous_const).inter
    ((isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
      (isClosed_le continuous_const (continuous_id.add continuous_const).norm))

theorem beforeSet_subset : beforeSet k ⊆ pantsRegion k := by
  intro x hx
  have hc := norm_handleCenter k
  have h₂ : ‖handleCenter k - -handleCenter k‖ = 6 := by
    rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul, hc]
    norm_num
  rcases hx with hx | hx
  · have h₁ := norm_le_norm_sub_add x (handleCenter k)
    have h₃ := norm_sub_le_norm_sub_add_norm_sub (handleCenter k) x (-handleCenter k)
    rw [h₂, norm_sub_rev (handleCenter k), sub_neg_eq_add] at h₃
    exact ⟨by linarith, hx.ge, by linarith⟩
  · have h₁ := norm_le_norm_sub_add x (-handleCenter k)
    rw [norm_neg, sub_neg_eq_add] at h₁
    have h₃ := norm_sub_le_norm_sub_add_norm_sub (handleCenter k) x (-handleCenter k)
    rw [h₂, norm_sub_rev (handleCenter k), sub_neg_eq_add] at h₃
    exact ⟨by linarith, by linarith, hx.ge⟩

theorem afterSet_subset : afterSet k ⊆ pantsRegion k := by
  intro x hx
  have hc := norm_handleCenter k
  rcases hx with hx | hx
  · have h₁ := norm_le_norm_sub_add x (handleCenter k)
    have h₂ : ‖handleCenter k - -handleCenter k‖ = 6 := by
      rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul, hc]
      norm_num
    have h₃ := norm_sub_le_norm_sub_add_norm_sub (handleCenter k) x (-handleCenter k)
    rw [h₂, norm_sub_rev (handleCenter k), sub_neg_eq_add] at h₃
    exact ⟨by linarith, hx.ge, by linarith⟩
  · have h₁ := norm_sub_norm_le x (handleCenter k)
    have h₂ := norm_sub_norm_le x (-handleCenter k)
    rw [norm_neg, sub_neg_eq_add] at h₂
    exact ⟨hx.le, by linarith, by linarith⟩

theorem injective_slice (hk : 2 ≤ k) {K : Set (HandleFloor k)} (hK : IsClosed K)
    (h : K ⊆ pantsSet k) (κ : C(offSlice K 0, Fin 3))
    (hκ : ∀ x : offSlice (pantsSet k) 0,
      (‖x.1.1.1.1 - handleCenter k‖ < 1 → κ (sliceInclusion h 0 x) = 0) ∧
      (‖x.1.1.1.1 + handleCenter k‖ < 1 → κ (sliceInclusion h 0 x) = 1) ∧
      (6 < ‖x.1.1.1.1‖ → κ (sliceInclusion h 0 x) = 2)) :
    Injective (Homology.map ℤ (sliceInclusion h k) k) := by
  have := subsingleton_homology_floor k hk
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  refine suspension_injective hK (isClosed_pantsSet k) h
    (injective_pants_zero k (by omega) h κ hκ) k z ?_ hz
  have e : sliceProj (pantsSet k) k = (sliceProj K k).comp (sliceInclusion h k) := rfl
  rw [e, homologyMap_map_comp, hz, map_zero]

theorem isLocallyConstant_three {X : Type*} [TopologicalSpace X] {a b : X → ℝ} (ha : Continuous a)
    (hb : Continuous b) {s t : ℝ} (has : ∀ x, a x ≠ s) (hbt : ∀ x, b x ≠ t) :
    IsLocallyConstant fun x => if a x < s then (0 : Fin 3) else if b x < t then 1 else 2 := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x₀ => ?_
  have side : ∀ {c : X → ℝ}, Continuous c → ∀ {r : ℝ}, (∀ x, c x ≠ r) →
      ∀ᶠ x in 𝓝 x₀, (c x < r ↔ c x₀ < r) := by
    intro c hc r hr
    rcases lt_or_gt_of_ne (hr x₀) with h | h
    · filter_upwards [hc.continuousAt.eventually_lt_const h] with x hx
      exact iff_of_true hx h
    · filter_upwards [hc.continuousAt.eventually_const_lt h] with x hx
      exact iff_of_false hx.not_gt h.not_gt
  filter_upwards [side ha has, side hb hbt] with x h₁ h₂
  simp only [h₁, h₂]

theorem injective_before (hk : 2 ≤ k) (h : floorPart k (beforeSet k) ⊆ pantsSet k) :
    Injective (Homology.map ℤ (sliceInclusion h k) k) := by
  have hc : Continuous fun x : offSlice (floorPart k (beforeSet k)) 0 => x.1.1.1.1 :=
    continuous_subtype_val.comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val))
  have off : ∀ x : offSlice (floorPart k (beforeSet k)) 0, x.1.1.1.1 ∉ beforeSet k := fun x hx =>
    x.2 hx (Subsingleton.elim _ _)
  have lc := isLocallyConstant_three (hc.sub (continuous_const (y := handleCenter k))).norm
    (hc.add (continuous_const (y := handleCenter k))).norm (s := 1) (t := 1)
    (fun x e => off x (Or.inl e)) (fun x e => off x (Or.inr e))
  refine injective_slice k hk (isClosed_floorPart k (isClosed_beforeSet k)) h
    ⟨_, lc.continuous⟩ fun x => ⟨fun h₁ => ite_eq_left h₁, fun h₁ => ?_, fun h₁ => ?_⟩
  · have h₂ : ¬‖x.1.1.1.1 - handleCenter k‖ < 1 := by
      have h₃ := norm_sub_le_norm_sub_add_norm_sub (handleCenter k) x.1.1.1.1 (-handleCenter k)
      rw [sub_neg_eq_add, sub_neg_eq_add, ← two_smul ℝ (handleCenter k), norm_smul,
        norm_handleCenter, norm_sub_rev (handleCenter k),
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h₃
      linarith
    exact (ite_eq_right h₂).trans (ite_eq_left h₁)
  · have h₂ := norm_sub_norm_le x.1.1.1.1 (handleCenter k)
    have h₃ := norm_sub_norm_le x.1.1.1.1 (-handleCenter k)
    rw [norm_neg, sub_neg_eq_add] at h₃
    rw [norm_handleCenter] at h₂ h₃
    exact (ite_eq_right (by change ¬‖x.1.1.1.1 - handleCenter k‖ < 1; linarith)).trans
      (ite_eq_right (by change ¬‖x.1.1.1.1 + handleCenter k‖ < 1; linarith))

theorem injective_after (hk : 2 ≤ k) (h : floorPart k (afterSet k) ⊆ pantsSet k) :
    Injective (Homology.map ℤ (sliceInclusion h k) k) := by
  have hc : Continuous fun x : offSlice (floorPart k (afterSet k)) 0 => x.1.1.1.1 :=
    continuous_subtype_val.comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val))
  have off : ∀ x : offSlice (floorPart k (afterSet k)) 0, x.1.1.1.1 ∉ afterSet k := fun x hx =>
    x.2 hx (Subsingleton.elim _ _)
  have lc := isLocallyConstant_three (hc.sub (continuous_const (y := handleCenter k))).norm
    hc.norm (s := 1) (t := 6) (fun x e => off x (Or.inl e)) (fun x e => off x (Or.inr e))
  refine injective_slice k hk (isClosed_floorPart k (isClosed_afterSet k)) h
    ⟨_, lc.continuous⟩ fun x => ⟨fun h₁ => ite_eq_left h₁, fun h₁ => ?_, fun h₁ => ?_⟩
  · have h₂ : ¬‖x.1.1.1.1 - handleCenter k‖ < 1 := by
      have h₃ := norm_sub_le_norm_sub_add_norm_sub (handleCenter k) x.1.1.1.1 (-handleCenter k)
      rw [sub_neg_eq_add, sub_neg_eq_add, ← two_smul ℝ (handleCenter k), norm_smul,
        norm_handleCenter, norm_sub_rev (handleCenter k),
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h₃
      linarith
    have h₄ : ‖x.1.1.1.1‖ < 6 := by
      have h₅ := norm_le_norm_sub_add x.1.1.1.1 (-handleCenter k)
      rw [norm_neg, sub_neg_eq_add, norm_handleCenter] at h₅
      linarith
    exact (ite_eq_right h₂).trans (ite_eq_left h₄)
  · have h₂ := norm_sub_norm_le x.1.1.1.1 (handleCenter k)
    rw [norm_handleCenter] at h₂
    exact (ite_eq_right (by change ¬‖x.1.1.1.1 - handleCenter k‖ < 1; linarith)).trans
      (ite_eq_right (by change ¬‖x.1.1.1.1‖ < 6; linarith))

end Model

end Novikov.WallSurgery.Odd
