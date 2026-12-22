module

public import Novikov.WallSurgery.Odd.HandleSpheres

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

section Identities

variable (k : ℕ)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

def ellipsoidClass (R : Set F₁) (m L : ℝ)
    (h : ∀ a, ellipsoid k m L rate a ∈ slab k (floorBase k) R) :
    Homology ℤ (offSlice (floorPart k R) k) k :=
  sphereImage ((toFloor k R).comp (intoSet _ (ellipsoid k m L rate) h))

theorem ellipsoidClass_eq {R : Set F₁} (D : AxisData k (floorBase k) R) {m L m' L' : ℝ}
    (ha : Admissible k D m L) (ha' : Admissible k D m' L')
    (hc : ∀ x ∈ D.crossings, 0 < (m + L - x) * (m' + L' - x) ∧ 0 < (m - L - x) * (m' - L' - x))
    (h : ∀ a, ellipsoid k m L rate a ∈ slab k (floorBase k) R)
    (h' : ∀ a, ellipsoid k m' L' rate a ∈ slab k (floorBase k) R) :
    ellipsoidClass k R m L h = ellipsoidClass k R m' L' h' := by
  rw [ellipsoidClass, ellipsoidClass, sphereImage_comp, sphereImage_comp,
    sphereImage_homotopic (ellipsoid_homotopic D ha ha' rate_ne_zero hc h h')]

theorem admissible_before {m L : ℝ} (h₁ : 7 / 2 < m - L ∧ m - L < 7)
    (h₂ : 7 / 2 < m + L ∧ m + L < 7) (R : Set F₁) : Admissible k (upperData k R) m L :=
  ⟨h₁.1, h₁.2, h₂.1, h₂.2⟩

theorem admissible_lower {m L : ℝ} (h₁ : -7 < m - L ∧ m - L < -(7 / 2))
    (h₂ : -7 < m + L ∧ m + L < -(7 / 2)) (R : Set F₁) : Admissible k (lowerData k R) m L :=
  ⟨h₁.1, h₁.2, h₂.1, h₂.2⟩

theorem upper_mem {m L : ℝ} {R : Set F₁} (h₁ : 7 / 2 < m - L ∧ m - L < 7)
    (h₂ : 7 / 2 < m + L ∧ m + L < 7) (h₃ : axisPoint k (m + L) ∉ R)
    (h₄ : axisPoint k (m - L) ∉ R) :
    ∀ a, ellipsoid k m L rate a ∈ slab k (floorBase k) R :=
  ellipsoid_mem_slab (admissible_before k h₁ h₂ R) rate_ne_zero h₃ h₄

theorem lower_mem {m L : ℝ} {R : Set F₁} (h₁ : -7 < m - L ∧ m - L < -(7 / 2))
    (h₂ : -7 < m + L ∧ m + L < -(7 / 2)) (h₃ : axisPoint k (m + L) ∉ R)
    (h₄ : axisPoint k (m - L) ∉ R) :
    ∀ a, ellipsoid k m L rate a ∈ slab k (floorBase k) R :=
  ellipsoid_mem_slab (admissible_lower k h₁ h₂ R) rate_ne_zero h₃ h₄

theorem notMem_before {s : ℝ} (h₁ : |s - 3| ≠ 1) (h₂ : |s + 3| ≠ 1) :
    axisPoint k s ∉ beforeSet k := by
  rintro (h | h)
  · exact h₁ (norm_axisPoint_sub_center k s ▸ h)
  · exact h₂ (norm_axisPoint_add_center k s ▸ h)

theorem notMem_after {s : ℝ} (h₁ : |s - 3| ≠ 1) (h₂ : |s| ≠ 6) :
    axisPoint k s ∉ afterSet k := by
  rintro (h | h)
  · exact h₁ (norm_axisPoint_sub_center k s ▸ h)
  · exact h₂ (norm_axisPoint k s ▸ h)

theorem notMem_pants {s : ℝ} (h : 6 < |s| ∨ |s - 3| < 1 ∨ |s + 3| < 1) :
    axisPoint k s ∉ pantsRegion k := by
  rintro ⟨h₁, h₂, h₃⟩
  rw [norm_axisPoint] at h₁
  rw [norm_axisPoint_sub_center] at h₂
  rw [norm_axisPoint_add_center] at h₃
  rcases h with h | h | h <;> linarith

theorem abs_ne_of_lt_or {s t : ℝ} (h : t < s ∨ t < -s ∨ -t < s ∧ s < t) : |s| ≠ t := by
  intro e
  rcases h with h | h | ⟨h, h'⟩
  · linarith [le_abs_self s]
  · linarith [neg_le_abs s]
  · have : |s| < t := abs_lt.2 ⟨h, h'⟩
    linarith

theorem wide_mem_pants :
    ∀ a, ellipsoid k (41 / 8) (11 / 8) rate a ∈ slab k (floorBase k) (pantsRegion k) := by
  refine upper_mem k (by norm_num) (by norm_num) (notMem_pants k (Or.inl ?_))
    (notMem_pants k (Or.inr (Or.inl ?_)))
  · rw [abs_of_pos (by norm_num)]
    norm_num
  · rw [abs_lt]
    norm_num

theorem narrow_mem_pants :
    ∀ a, ellipsoid k (-(41 / 8)) (-(11 / 8)) rate a ∈ slab k (floorBase k) (pantsRegion k) := by
  refine lower_mem k (by norm_num) (by norm_num) (notMem_pants k (Or.inl ?_))
    (notMem_pants k (Or.inr (Or.inr ?_)))
  · rw [abs_of_neg (by norm_num)]
    norm_num
  · rw [abs_lt]
    norm_num

theorem left_mem (R : Set F₁) (h : ∀ x : ℝ, 7 / 2 < x → x < 9 / 2 → x ≠ 4 → axisPoint k x ∉ R) :
    ∀ a, ellipsoid k (3 + 1) rate rate a ∈ slab k (floorBase k) R := by
  have hr := rate_bounds
  refine upper_mem k (by constructor <;> linarith) (by constructor <;> linarith)
    (h _ (by linarith) (by linarith) (by linarith)) (h _ (by linarith) (by linarith) (by linarith))

theorem outer_mem (R : Set F₁) (h : ∀ x : ℝ, 11 / 2 < x → x ≠ 6 → axisPoint k x ∉ R) :
    ∀ a, ellipsoid k (0 + 6) rate rate a ∈ slab k (floorBase k) R := by
  have hr := rate_bounds
  refine upper_mem k (by constructor <;> linarith) (by constructor <;> linarith)
    (h _ (by linarith) (by linarith)) (h _ (by linarith) (by linarith))

theorem right_mem (R : Set F₁)
    (h : ∀ x : ℝ, -(5 / 2) < x → x < -(3 / 2) → x ≠ -2 → axisPoint k x ∉ R) :
    ∀ a, ellipsoid k (-3 + 1) rate rate a ∈ slab k (floorBase k) R := by
  intro a
  have hr := rate_bounds
  have ha := abs_le.1 (abs_lobe_le k a)
  have h₁ : -(5 / 2) < -3 + 1 + rate * lobe k a := by nlinarith [ha.1, ha.2]
  have h₂ : -3 + 1 + rate * lobe k a < -(3 / 2) := by nlinarith [ha.1, ha.2]
  refine ⟨⟨?_, ?_, ?_⟩, fun hR hz => ?_⟩
  · change ‖axisPoint k (-3 + 1 + rate * lobe k a)‖ < 7
    rw [norm_axisPoint, abs_lt]
    constructor <;> linarith
  · change 1 / 2 < ‖axisPoint k (-3 + 1 + rate * lobe k a) - handleCenter k‖
    rw [norm_axisPoint_sub_center, lt_abs]
    exact Or.inr (by linarith)
  · change 1 / 2 < ‖axisPoint k (-3 + 1 + rate * lobe k a) + handleCenter k‖
    rw [norm_axisPoint_add_center, lt_abs]
    exact Or.inl (by linarith)
  · have hw : waist k a = 0 := (smul_eq_zero.1 hz).resolve_left rate_ne_zero
    refine h _ h₁ h₂ (fun e => ?_) hR
    rcases lobe_of_waist_eq_zero k a hw with hl | hl <;> rw [hl] at e <;> linarith [hr.1]

theorem left_side (x : ℝ) (h₁ : 7 / 2 < x) (h₂ : x < 9 / 2) (h₃ : x ≠ 4) :
    axisPoint k x ∉ beforeSet k ∧ axisPoint k x ∉ afterSet k := by
  have e₁ : |x - 3| ≠ 1 := fun e => by
    rw [abs_eq zero_le_one] at e
    rcases e with e | e
    · exact h₃ (by linarith)
    · linarith
  have e₂ : |x + 3| ≠ 1 := abs_ne_of_lt_or (Or.inl (by linarith))
  have e₃ : |x| ≠ 6 := abs_ne_of_lt_or (Or.inr (Or.inr ⟨by linarith, by linarith⟩))
  exact ⟨notMem_before k e₁ e₂, notMem_after k e₁ e₃⟩

theorem outer_side (x : ℝ) (h₁ : 11 / 2 < x) (h₃ : x ≠ 6) :
    axisPoint k x ∉ afterSet k := by
  refine notMem_after k (abs_ne_of_lt_or (Or.inl (by linarith))) fun e => ?_
  rw [abs_of_pos (by linarith)] at e
  exact h₃ e

theorem right_side (x : ℝ) (h₁ : -(5 / 2) < x) (h₂ : x < -(3 / 2)) (h₃ : x ≠ -2) :
    axisPoint k x ∉ beforeSet k := by
  refine notMem_before k (abs_ne_of_lt_or (Or.inr (Or.inl (by linarith)))) fun e => ?_
  rw [abs_eq zero_le_one] at e
  rcases e with e | e
  · exact h₃ (by linarith)
  · linarith

theorem meridian_rotate (hk : 1 ≤ k) {R : Set F₁} (c : F₁) (ρ : ℝ)
    (g₀ g₁ : C(HandleSphere (k + 1), F₁ × (Fin k → ℝ))) (p₀ p₁ : HandleSphere (k + 1))
    (e₀ : ∀ a : HandleSphere (k + 1),
      handleTube k c ρ (p₀, (a : F₁)) = ((g₀ a).1, WithLp.toLp 2 (g₀ a).2))
    (e₁ : ∀ a : HandleSphere (k + 1),
      handleTube k c ρ (p₁, (a : F₁)) = ((g₁ a).1, WithLp.toLp 2 (g₁ a).2))
    (h₀ : ∀ a, g₀ a ∈ slab k (floorBase k) R) (h₁ : ∀ a, g₁ a ∈ slab k (floorBase k) R)
    (hmem : ∀ p a : HandleSphere (k + 1),
      ((handleTube k c ρ (p, (a : F₁))).1, WithLp.ofLp (handleTube k c ρ (p, (a : F₁))).2) ∈
        slab k (floorBase k) R) :
    (intoSet _ g₀ h₀).Homotopic (intoSet _ g₁ h₁) := by
  have : ConnectedSpace (HandleSphere (k + 1)) := by
    refine isConnected_iff_connectedSpace.1 (isConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.succ_lt_succ hk
  have : LocallyConnectedSpace (HandleSphere (k + 1)) := by
    have : Fact (Module.finrank ℝ F₁ = k + 1) := ⟨finrank_euclideanSpace_fin⟩
    have : LocallyPathConnectedSpace (HandleSphere (k + 1)) :=
      ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin k)) _
    infer_instance
  have : PathConnectedSpace (HandleSphere (k + 1)) := by
    have hrank : 1 < Module.rank ℝ F₁ := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast Nat.succ_lt_succ hk
    exact isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere hrank 0 zero_le_one)
  obtain ⟨γ⟩ := PathConnectedSpace.joined p₀ p₁
  have hγ : Continuous fun q : unitInterval × HandleSphere (k + 1) =>
      handleTube k c ρ (γ q.1, (q.2 : F₁)) :=
    (handleTube k c ρ).continuous.comp ((γ.continuous.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
  refine homotopic_intoSet _ _ _ _
    ⟨fun q => ((handleTube k c ρ (γ q.1, (q.2 : F₁))).1,
      WithLp.ofLp (handleTube k c ρ (γ q.1, (q.2 : F₁))).2),
      (continuous_fst.comp hγ).prodMk ((PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp hγ))⟩
    (fun a => ?_) (fun a => ?_) fun t a => hmem _ _
  · change ((handleTube k c ρ (γ 0, (a : F₁))).1,
      WithLp.ofLp (handleTube k c ρ (γ 0, (a : F₁))).2) = g₀ a
    rw [γ.source, e₀]
  · change ((handleTube k c ρ (γ 1, (a : F₁))).1,
      WithLp.ofLp (handleTube k c ρ (γ 1, (a : F₁))).2) = g₁ a
    rw [γ.target, e₁]

theorem tube_mem {R : Set F₁} (c : F₁) {ρ : ℝ} (hρ : 1 ≤ ρ)
    (hbase : ∀ p, handleTube k c ρ p ∈ handleDomain k)
    (h : ∀ x : F₁, ‖x - c‖ ≠ ρ → ‖x - c‖ < ρ + 1 / 2 → ρ - 1 / 2 < ‖x - c‖ → x ∉ R)
    (p a : HandleSphere (k + 1)) :
    ((handleTube k c ρ (p, (a : F₁))).1, WithLp.ofLp (handleTube k c ρ (p, (a : F₁))).2) ∈
      slab k (floorBase k) R := by
  refine ⟨hbase _, fun hR hz => ?_⟩
  have hz' : (handleTube k c ρ (p, (a : F₁))).2 = 0 := (WithLp.ofLp_eq_zero 2).1 hz
  have hn := norm_handleTube_sub k c hρ (p, (a : F₁))
  have hb := abs_lt.1 (abs_handleHeight_lt k (a : F₁))
  have hr := fibreHalf_swap_sphere k a
  have hw : waist k a = 0 := by
    rw [handleTube_apply] at hz'
    change (splitHead k (rate • swapHead k (a : F₁))).2 = 0 at hz'
    rw [map_smul] at hz'
    have h' := (smul_eq_zero.1 (show rate • (splitHead k (swapHead k (a : F₁))).2 = 0 from
      hz')).resolve_left rate_ne_zero
    change WithLp.ofLp (splitHead k (swapHead k (a : F₁))).2 = 0
    rw [h', WithLp.ofLp_zero]
  have hne : fibreHalf k (swapHead k (a : F₁)) 0 ≠ 0 := by
    rw [hr]
    change rate * lobe k a ≠ 0
    rcases lobe_of_waist_eq_zero k a hw with hl | hl <;> rw [hl]
    · rw [mul_one]
      exact rate_ne_zero
    · rw [mul_neg_one]
      exact neg_ne_zero.2 rate_ne_zero
  refine h _ (fun e => hne ?_) ?_ ?_ hR
  · change ‖(handleTube k c ρ (p, (a : F₁))).1 - c‖ = ρ at e
    rw [hn] at e
    exact add_left_cancel (e.trans (add_zero ρ).symm)
  · change ‖(handleTube k c ρ (p, (a : F₁))).1 - c‖ < ρ + 1 / 2
    rw [hn]
    change ρ + fibreHalf k (swapHead k (a : F₁)) 0 < ρ + 1 / 2
    have := abs_lt.1 (abs_handleHeight_lt k (a : F₁))
    linarith [this.2]
  · change ρ - 1 / 2 < ‖(handleTube k c ρ (p, (a : F₁))).1 - c‖
    rw [hn]
    change ρ - 1 / 2 < ρ + fibreHalf k (swapHead k (a : F₁)) 0
    have := abs_lt.1 (abs_handleHeight_lt k (a : F₁))
    linarith [this.1]

theorem box_identity (hk : 2 ≤ k)
    (h₁ : ∀ a, ellipsoid k (41 / 8) (11 / 8) rate a ∈ slab k (floorBase k) (afterSet k))
    (h₂ : ∀ a, ellipsoid k (3 + 1) rate rate a ∈ slab k (floorBase k) (afterSet k))
    (h₃ : ∀ a, ellipsoid k (0 + 6) rate rate a ∈ slab k (floorBase k) (afterSet k)) :
    ellipsoidClass k (afterSet k) (41 / 8) (11 / 8) h₁ =
      ellipsoidClass k (afterSet k) (3 + 1) rate h₂ +
        ellipsoidClass k (afterSet k) (0 + 6) rate h₃ := by
  have hr := rate_bounds
  set B : Set F₁ := ball (axisPoint k (41 / 8)) (13 / 8) with hB
  set X : Set (F₁ × (Fin k → ℝ)) := B ×ˢ univ with hX
  set R₁ : Set F₁ := {x | ‖x - handleCenter k‖ = 1} with hR₁
  set R₂ : Set F₁ := {x | ‖x‖ = 6} with hR₂
  set U : Set X := {p | p.1.1 ∈ R₁ → p.1.2 ≠ 0} with hU
  set V : Set X := {p | p.1.1 ∈ R₂ → p.1.2 ≠ 0} with hV
  have open_side : ∀ R : Set F₁, IsClosed R → IsOpen {p : X | p.1.1 ∈ R → p.1.2 ≠ 0} := by
    intro R hR
    have e : {p : X | p.1.1 ∈ R → p.1.2 ≠ 0} = {p : X | p.1.1 ∉ R} ∪ {p : X | p.1.2 ≠ 0} := by
      ext p
      exact imp_iff_not_or
    rw [e]
    exact (hR.isOpen_compl.preimage (continuous_fst.comp continuous_subtype_val)).union
      (isOpen_ne.preimage (continuous_snd.comp continuous_subtype_val))
  have hUo : IsOpen U := open_side R₁
    (isClosed_eq (continuous_id.sub continuous_const).norm continuous_const)
  have hVo : IsOpen V := open_side R₂ (isClosed_eq continuous_norm continuous_const)
  have hcov : U ∪ V = univ := by
    refine eq_univ_of_forall fun p => ?_
    by_cases h : p.1.1 ∈ R₁ → p.1.2 ≠ 0
    · exact Or.inl h
    rw [Classical.not_imp, not_not] at h
    refine Or.inr fun h₆ => absurd (show ‖p.1.1‖ = 6 from h₆) ?_
    have h₅ := norm_le_norm_sub_add p.1.1 (handleCenter k)
    rw [show ‖p.1.1 - handleCenter k‖ = 1 from h.1, norm_handleCenter] at h₅
    exact ne_of_lt (by linarith)
  have hXc : ContractibleSpace X := by
    refine ((convex_ball _ _).prod convex_univ).contractibleSpace ?_
    exact (nonempty_ball.2 (by norm_num)).prod univ_nonempty
  have : Subsingleton (Homology ℤ X (k + 1)) := Chains.subsingleton_of_contractible ℤ k
  have data : ∀ R : Set F₁, ∀ x : ℝ, 7 / 2 < x → x < 27 / 4 → axisPoint k x ∈ B := by
    intro _ x h₁ h₂
    rw [hB, mem_ball, dist_eq_norm, norm_axisPoint_sub, abs_lt]
    constructor <;> linarith
  let D : ∀ R : Set F₁, AxisData k B R := fun R =>
    { lo := 7 / 2
      hi := 27 / 4
      crossings := {x | axisPoint k x ∈ R}
      mem_base := data R
      mem_removed := fun _ _ _ h => h }
  have adm : ∀ (R : Set F₁) (m L : ℝ), 7 / 2 < m - L → m - L < 27 / 4 → 7 / 2 < m + L →
      m + L < 27 / 4 → Admissible k (D R) m L := fun _ _ _ a b c d => ⟨a, b, c, d⟩
  have c₁ : ∀ x : ℝ, axisPoint k x ∈ R₁ → x = 4 ∨ x = 2 := by
    intro x h
    change ‖axisPoint k x - handleCenter k‖ = 1 at h
    rw [norm_axisPoint_sub_center, abs_eq zero_le_one] at h
    rcases h with h | h
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  have c₂ : ∀ x : ℝ, axisPoint k x ∈ R₂ → x = 6 ∨ x = -6 := by
    intro x h
    change ‖axisPoint k x‖ = 6 at h
    rwa [norm_axisPoint, abs_eq (by norm_num)] at h
  have n₁ : ∀ x : ℝ, x ≠ 4 → x ≠ 2 → axisPoint k x ∉ R₁ := fun x a b h =>
    (c₁ x h).elim a b
  have n₂ : ∀ x : ℝ, x ≠ 6 → x ≠ -6 → axisPoint k x ∉ R₂ := fun x a b h =>
    (c₂ x h).elim a b
  have wU : ∀ a, ellipsoid k (41 / 8) (11 / 8) rate a ∈ slab k B R₁ :=
    ellipsoid_mem_slab (adm R₁ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      rate_ne_zero (n₁ _ (by norm_num) (by norm_num)) (n₁ _ (by norm_num) (by norm_num))
  have wV : ∀ a, ellipsoid k (41 / 8) (11 / 8) rate a ∈ slab k B R₂ :=
    ellipsoid_mem_slab (adm R₂ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      rate_ne_zero (n₂ _ (by norm_num) (by norm_num)) (n₂ _ (by norm_num) (by norm_num))
  have lU : ∀ a, ellipsoid k (3 + 1) rate rate a ∈ slab k B R₁ :=
    ellipsoid_mem_slab (adm R₁ _ _ (by linarith) (by linarith) (by linarith) (by linarith))
      rate_ne_zero (n₁ _ (by linarith) (by linarith)) (n₁ _ (by linarith) (by linarith))
  have lV : ∀ a, ellipsoid k (3 + 1) rate rate a ∈ slab k B R₂ :=
    ellipsoid_mem_slab (adm R₂ _ _ (by linarith) (by linarith) (by linarith) (by linarith))
      rate_ne_zero (n₂ _ (by linarith) (by linarith)) (n₂ _ (by linarith) (by linarith))
  have oU : ∀ a, ellipsoid k (0 + 6) rate rate a ∈ slab k B R₁ :=
    ellipsoid_mem_slab (adm R₁ _ _ (by linarith) (by linarith) (by linarith) (by linarith))
      rate_ne_zero (n₁ _ (by linarith) (by linarith)) (n₁ _ (by linarith) (by linarith))
  have oV : ∀ a, ellipsoid k (0 + 6) rate rate a ∈ slab k B R₂ :=
    ellipsoid_mem_slab (adm R₂ _ _ (by linarith) (by linarith) (by linarith) (by linarith))
      rate_ne_zero (n₂ _ (by linarith) (by linarith)) (n₂ _ (by linarith) (by linarith))
  have inX : ∀ (R : Set F₁) (g : C(HandleSphere (k + 1), F₁ × (Fin k → ℝ))),
      (∀ a, g a ∈ slab k B R) → ∀ a, g a ∈ X := fun _ _ h a => ⟨(h a).1, mem_univ _⟩
  let toU : C(slab k B R₁, U) := ⟨fun p => ⟨⟨p.1, p.2.1, mem_univ _⟩, p.2.2⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  let toV : C(slab k B R₂, V) := ⟨fun p => ⟨⟨p.1, p.2.1, mem_univ _⟩, p.2.2⟩,
    (continuous_subtype_val.subtype_mk _).subtype_mk _⟩
  have both : ∀ (g : C(HandleSphere (k + 1), F₁ × (Fin k → ℝ)))
      (hU' : ∀ a, g a ∈ slab k B R₁) (hV' : ∀ a, g a ∈ slab k B R₂),
      ∃ s : C(HandleSphere (k + 1), ↥(U ∩ V)), (∀ a, (s a).1.1 = g a) ∧
        (handleCoverInterInclusionLeft U V).comp s = toU.comp (intoSet _ g hU') ∧
        (handleCoverInterInclusionRight U V).comp s = toV.comp (intoSet _ g hV') := by
    intro g hU' hV'
    exact ⟨⟨fun a => ⟨⟨g a, inX R₁ g hU' a⟩, (hU' a).2, (hV' a).2⟩,
      (g.continuous.subtype_mk _).subtype_mk _⟩, fun _ => rfl, rfl, rfl⟩
  obtain ⟨sW, hsW, wl, wr⟩ := both _ wU wV
  obtain ⟨sL, hsL, ll, lr⟩ := both _ lU lV
  obtain ⟨sO, hsO, ol, or'⟩ := both _ oU oV
  have E₁ : (sphereImage (intoSet _ _ wU) : Homology ℤ (slab k B R₁) k) =
      sphereImage (intoSet _ _ lU) := by
    refine sphereImage_homotopic (ellipsoid_homotopic (D R₁)
      (adm R₁ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (adm R₁ _ _ (by linarith) (by linarith) (by linarith) (by linarith)) rate_ne_zero
      (fun x hx => ?_) wU lU)
    rcases c₁ x hx with rfl | rfl <;> constructor <;> nlinarith [hr.1, hr.2]
  have E₂ : (sphereImage (intoSet _ _ oU) : Homology ℤ (slab k B R₁) k) = 0 := by
    have m6 : axisPoint k (0 + 6) ∈ B := data R₁ _ (by norm_num) (by norm_num)
    have n6 : axisPoint k (0 + 6) ∉ R₁ := n₁ _ (by norm_num) (by norm_num)
    have p : (axisPoint k (0 + 6), (0 : Fin k → ℝ)) ∈ slab k B R₁ := ⟨m6, fun h => absurd h n6⟩
    refine (sphereImage_homotopic (ellipsoid_homotopic_const (D R₁)
      (adm R₁ _ _ (by linarith) (by linarith) (by linarith) (by linarith))
      (show 7 / 2 < (0 : ℝ) + 6 ∧ (0 : ℝ) + 6 < 27 / 4 by norm_num) rate_ne_zero
      (fun x hx => ?_) oU ⟨_, p⟩ rfl)).trans (sphereImage_const (by omega) _)
    rcases c₁ x hx with rfl | rfl <;> constructor <;> nlinarith [hr.1, hr.2]
  have E₃ : (sphereImage (intoSet _ _ wV) : Homology ℤ (slab k B R₂) k) =
      sphereImage (intoSet _ _ oV) := by
    refine sphereImage_homotopic (ellipsoid_homotopic (D R₂)
      (adm R₂ _ _ (by norm_num) (by norm_num) (by norm_num) (by norm_num))
      (adm R₂ _ _ (by linarith) (by linarith) (by linarith) (by linarith)) rate_ne_zero
      (fun x hx => ?_) wV oV)
    rcases c₂ x hx with rfl | rfl <;> constructor <;> nlinarith [hr.1, hr.2]
  have E₄ : (sphereImage (intoSet _ _ lV) : Homology ℤ (slab k B R₂) k) = 0 := by
    have m4 : axisPoint k (3 + 1) ∈ B := data R₂ _ (by norm_num) (by norm_num)
    have n4 : axisPoint k (3 + 1) ∉ R₂ := n₂ _ (by norm_num) (by norm_num)
    have p : (axisPoint k (3 + 1), (0 : Fin k → ℝ)) ∈ slab k B R₂ := ⟨m4, fun h => absurd h n4⟩
    refine (sphereImage_homotopic (ellipsoid_homotopic_const (D R₂)
      (adm R₂ _ _ (by linarith) (by linarith) (by linarith) (by linarith))
      (show 7 / 2 < (3 : ℝ) + 1 ∧ (3 : ℝ) + 1 < 27 / 4 by norm_num) rate_ne_zero
      (fun x hx => ?_) lV ⟨_, p⟩ rfl)).trans (sphereImage_const (by omega) _)
    rcases c₂ x hx with rfl | rfl <;> constructor <;> nlinarith [hr.1, hr.2]
  have key : (sphereImage sW : Homology ℤ ↥(U ∩ V) k) = sphereImage sL + sphereImage sO := by
    refine sub_eq_zero.1 (eq_zero_of_mayerVietoris U V hUo hVo hcov k _ ?_ ?_)
    · rw [map_sub, map_add]
      change (inducedMap ℤ _).homologyMap k _ - ((inducedMap ℤ _).homologyMap k _ +
        (inducedMap ℤ _).homologyMap k _) = 0
      rw [← sphereImage_comp, ← sphereImage_comp, ← sphereImage_comp, wl, ll, ol,
        sphereImage_comp, sphereImage_comp, sphereImage_comp, E₁, E₂, map_zero, add_zero,
        sub_self]
    · rw [map_sub, map_add]
      change (inducedMap ℤ _).homologyMap k _ - ((inducedMap ℤ _).homologyMap k _ +
        (inducedMap ℤ _).homologyMap k _) = 0
      rw [← sphereImage_comp, ← sphereImage_comp, ← sphereImage_comp, wr, lr, or',
        sphereImage_comp, sphereImage_comp, sphereImage_comp, E₃, E₄, map_zero]
      abel
  have hfl : ∀ p : ↥(U ∩ V), p.1.1 ∈ slab k (floorBase k) (afterSet k) := by
    intro p
    have hb : p.1.1.1 ∈ B := p.1.2.1
    rw [hB, mem_ball, dist_eq_norm] at hb
    have h₅ := norm_le_norm_sub_add p.1.1.1 (axisPoint k (41 / 8))
    rw [norm_axisPoint, abs_of_pos (by norm_num : (0 : ℝ) < 41 / 8)] at h₅
    have h₆ := norm_sub_le_norm_sub_add_norm_sub (axisPoint k (41 / 8)) p.1.1.1 (handleCenter k)
    rw [norm_axisPoint_sub_center, abs_of_pos (by norm_num : (0 : ℝ) < 41 / 8 - 3),
      norm_sub_rev (axisPoint k (41 / 8))] at h₆
    have h₇ := norm_sub_norm_le (axisPoint k (41 / 8) + handleCenter k)
      (axisPoint k (41 / 8) - p.1.1.1)
    rw [norm_axisPoint_add_center, abs_of_pos (by norm_num : (0 : ℝ) < 41 / 8 + 3),
      norm_sub_rev (axisPoint k (41 / 8)),
      show axisPoint k (41 / 8) + handleCenter k - (axisPoint k (41 / 8) - p.1.1.1) =
        p.1.1.1 + handleCenter k by abel] at h₇
    refine ⟨⟨by linarith, by linarith, by linarith⟩, fun h => ?_⟩
    rcases h with h | h
    · exact p.2.1 h
    · exact p.2.2 h
  let down : C(↥(U ∩ V), slab k (floorBase k) (afterSet k)) :=
    ⟨fun p => ⟨p.1.1, hfl p⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  have push : ∀ (g : C(HandleSphere (k + 1), F₁ × (Fin k → ℝ))) (s : C(HandleSphere (k + 1), ↥(U ∩ V)))
      (_ : ∀ a, (s a).1.1 = g a) (h : ∀ a, g a ∈ slab k (floorBase k) (afterSet k)),
      down.comp s = intoSet _ g h := fun g s hs h =>
    ContinuousMap.ext fun a => Subtype.ext (hs a)
  have h := congrArg (Homology.map ℤ ((toFloor k (afterSet k)).comp down) k) key
  rw [map_add] at h
  change (inducedMap ℤ _).homologyMap k _ =
    (inducedMap ℤ _).homologyMap k _ + (inducedMap ℤ _).homologyMap k _ at h
  rw [← sphereImage_comp, ← sphereImage_comp, ← sphereImage_comp, ContinuousMap.comp_assoc,
    ContinuousMap.comp_assoc, ContinuousMap.comp_assoc, push _ sW hsW h₁, push _ sL hsL h₂,
    push _ sO hsO h₃] at h
  exact h

theorem before_wide_mem :
    ∀ a, ellipsoid k (41 / 8) (11 / 8) rate a ∈ slab k (floorBase k) (beforeSet k) := by
  refine upper_mem k (by norm_num) (by norm_num) (notMem_before k ?_ ?_)
    (notMem_before k ?_ ?_) <;> norm_num [abs_of_pos]

theorem after_wide_mem :
    ∀ a, ellipsoid k (41 / 8) (11 / 8) rate a ∈ slab k (floorBase k) (afterSet k) := by
  refine upper_mem k (by norm_num) (by norm_num) (notMem_after k ?_ ?_)
    (notMem_after k ?_ ?_) <;> norm_num [abs_of_pos]

theorem before_narrow_mem :
    ∀ a, ellipsoid k (-(41 / 8)) (-(11 / 8)) rate a ∈ slab k (floorBase k) (beforeSet k) := by
  refine lower_mem k (by norm_num) (by norm_num) (notMem_before k ?_ ?_)
    (notMem_before k ?_ ?_) <;> norm_num [abs_of_pos, abs_of_neg]

theorem after_narrow_mem :
    ∀ a, ellipsoid k (-(41 / 8)) (-(11 / 8)) rate a ∈ slab k (floorBase k) (afterSet k) := by
  refine lower_mem k (by norm_num) (by norm_num) (notMem_after k ?_ ?_)
    (notMem_after k ?_ ?_) <;> norm_num [abs_of_pos, abs_of_neg]

theorem before_left_mem :
    ∀ a, ellipsoid k (3 + 1) rate rate a ∈ slab k (floorBase k) (beforeSet k) :=
  left_mem k _ fun x a b d => (left_side k x a b d).1

theorem after_left_mem :
    ∀ a, ellipsoid k (3 + 1) rate rate a ∈ slab k (floorBase k) (afterSet k) :=
  left_mem k _ fun x a b d => (left_side k x a b d).2

theorem before_right_mem :
    ∀ a, ellipsoid k (-3 + 1) rate rate a ∈ slab k (floorBase k) (beforeSet k) :=
  right_mem k _ (right_side k)

theorem after_outer_mem :
    ∀ a, ellipsoid k (0 + 6) rate rate a ∈ slab k (floorBase k) (afterSet k) :=
  outer_mem k _ (outer_side k)

theorem before_flip_mem :
    ∀ a, ellipsoid k (-3 - 1) (-rate) rate a ∈ slab k (floorBase k) (beforeSet k) := by
  have hr := rate_bounds
  refine lower_mem k (by constructor <;> linarith only [hr.1, hr.2])
    (by constructor <;> linarith only [hr.1, hr.2]) (notMem_before k ?_ ?_)
    (notMem_before k ?_ ?_)
  all_goals
    intro e₀
    rw [abs_eq zero_le_one] at e₀
    rcases e₀ with e₀ | e₀ <;> linarith only [e₀, hr.1, hr.2]

theorem after_flip_mem :
    ∀ a, ellipsoid k (0 - 6) (-rate) rate a ∈ slab k (floorBase k) (afterSet k) := by
  have hr := rate_bounds
  refine lower_mem k (by constructor <;> linarith only [hr.1, hr.2])
    (by constructor <;> linarith only [hr.1, hr.2])
    (notMem_after k ?_ (abs_ne_of_lt_or (Or.inr (Or.inl (by linarith only [hr.1, hr.2])))))
    (notMem_after k ?_ ?_)
  · intro e₀
    rw [abs_eq zero_le_one] at e₀
    rcases e₀ with e₀ | e₀ <;> linarith only [e₀, hr.1, hr.2]
  · intro e₀
    rw [abs_eq zero_le_one] at e₀
    rcases e₀ with e₀ | e₀ <;> linarith only [e₀, hr.1, hr.2]
  · intro e₀
    rw [abs_eq (by norm_num : (0 : ℝ) ≤ 6)] at e₀
    rcases e₀ with e₀ | e₀ <;> linarith only [e₀, hr.1, hr.2]

theorem before_left_identity :
    ellipsoidClass k (beforeSet k) (41 / 8) (11 / 8) (before_wide_mem k) =
      ellipsoidClass k (beforeSet k) (3 + 1) rate (before_left_mem k) := by
  have hr := rate_bounds
  refine ellipsoidClass_eq k (upperData k _) (admissible_before k (by norm_num) (by norm_num) _)
    (admissible_before k (by constructor <;> linarith only [hr.1, hr.2])
      (by constructor <;> linarith only [hr.1, hr.2]) _) (fun x hx => ?_) _ _
  rcases crossing_before k hx with rfl | rfl | rfl | rfl <;> constructor <;>
    nlinarith only [hr.1, hr.2]

theorem before_right_identity (hk : 1 ≤ k) :
    ellipsoidClass k (beforeSet k) (-(41 / 8)) (-(11 / 8)) (before_narrow_mem k) =
      ellipsoidClass k (beforeSet k) (-3 + 1) rate (before_right_mem k) := by
  have hr := rate_bounds
  have h₁ : ellipsoidClass k (beforeSet k) (-(41 / 8)) (-(11 / 8)) (before_narrow_mem k) =
      ellipsoidClass k (beforeSet k) (-3 - 1) (-rate) (before_flip_mem k) := by
    refine ellipsoidClass_eq k (lowerData k _) (admissible_lower k (by norm_num) (by norm_num) _)
      (admissible_lower k (by constructor <;> linarith only [hr.1, hr.2])
        (by constructor <;> linarith only [hr.1, hr.2]) _) (fun x hx => ?_) _ _
    rcases crossing_before k hx with rfl | rfl | rfl | rfl <;> constructor <;>
      nlinarith only [hr.1, hr.2]
  refine h₁.trans (Eq.symm ?_)
  rw [ellipsoidClass, ellipsoidClass, sphereImage_comp, sphereImage_comp]
  refine congrArg _ (sphereImage_homotopic (meridian_rotate k hk (axisPoint k (-3)) 1 _ _
    (basePoint k) (antipode k) (fun a => handleTube_meridian k _ _ a)
    (fun a => handleTube_antipode k _ _ a) _ _ fun p a => ?_))
  have hcm : -handleCenter k = axisPoint k (-3) := neg_handleCenter_eq k
  refine tube_mem k _ le_rfl (fun q => ?_) (fun x h₁ h₂ h₃ => ?_) p a
  · rw [← hcm]
    exact handleTube_right_mem k q
  · rw [← hcm, sub_neg_eq_add] at h₁ h₂ h₃
    rintro (e₀ | e₀)
    · have h₄ := norm_sub_le_norm_sub_add_norm_sub (handleCenter k) x (-handleCenter k)
      rw [sub_neg_eq_add, sub_neg_eq_add, ← two_smul ℝ (handleCenter k), norm_smul,
        norm_handleCenter, norm_sub_rev (handleCenter k),
        Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h₄
      linarith only [h₂, h₄, e₀]
    · exact h₁ e₀

theorem after_outer_identity (hk : 1 ≤ k) :
    ellipsoidClass k (afterSet k) (-(41 / 8)) (-(11 / 8)) (after_narrow_mem k) =
      ellipsoidClass k (afterSet k) (0 + 6) rate (after_outer_mem k) := by
  have hr := rate_bounds
  have h₁ : ellipsoidClass k (afterSet k) (-(41 / 8)) (-(11 / 8)) (after_narrow_mem k) =
      ellipsoidClass k (afterSet k) (0 - 6) (-rate) (after_flip_mem k) := by
    refine ellipsoidClass_eq k (lowerData k _) (admissible_lower k (by norm_num) (by norm_num) _)
      (admissible_lower k (by constructor <;> linarith only [hr.1, hr.2])
        (by constructor <;> linarith only [hr.1, hr.2]) _) (fun x hx => ?_) _ _
    rcases crossing_after k hx with rfl | rfl | rfl | rfl <;> constructor <;>
      nlinarith only [hr.1, hr.2]
  refine h₁.trans (Eq.symm ?_)
  have h0 : (0 : F₁) = axisPoint k 0 := by
    refine PiLp.ext fun i => ?_
    by_cases hi : i = 0 <;> simp [axisPoint, hi]
  rw [ellipsoidClass, ellipsoidClass, sphereImage_comp, sphereImage_comp]
  refine congrArg _ (sphereImage_homotopic (meridian_rotate k hk (axisPoint k 0) 6 _ _
    (basePoint k) (antipode k) (fun a => handleTube_meridian k _ _ a)
    (fun a => handleTube_antipode k _ _ a) _ _ fun p a => ?_))
  refine tube_mem k _ (by norm_num : (1 : ℝ) ≤ 6) (fun q => ?_) (fun x h₁ h₂ h₃ => ?_) p a
  · rw [← h0]
    exact handleTube_outer_mem k q
  · rw [← h0, sub_zero] at h₁ h₂ h₃
    rintro (e₀ | e₀)
    · have h₄ := norm_le_norm_sub_add x (handleCenter k)
      rw [e₀, norm_handleCenter] at h₄
      linarith only [h₃, h₄]
    · exact h₁ e₀

end Identities

end Novikov.WallSurgery.Odd
