module

public import Novikov.WallSurgery.Odd.HandleModel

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

section Ellipsoid

variable (k : ℕ)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "Z" => (EuclideanSpace ℝ (Fin (k + 1)) × (Fin k → ℝ))

def axisPoint (s : ℝ) : F₁ := EuclideanSpace.single 0 s

theorem norm_axisPoint_sub (s t : ℝ) : ‖axisPoint k s - axisPoint k t‖ = |s - t| := by
  rw [axisPoint, axisPoint, ← PiLp.single_sub, PiLp.norm_single, Real.norm_eq_abs]

theorem norm_axisPoint (s : ℝ) : ‖axisPoint k s‖ = |s| := by
  rw [axisPoint, PiLp.norm_single, Real.norm_eq_abs]

theorem continuous_axisPoint : Continuous (axisPoint k) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_single (A := fun _ : Fin (k + 1) => ℝ) (0 : Fin (k + 1)))

theorem handleCenter_eq : handleCenter k = axisPoint k 3 := rfl

theorem neg_handleCenter_eq : -handleCenter k = axisPoint k (-3) := by
  rw [handleCenter_eq, axisPoint, axisPoint, ← PiLp.single_neg]

def lobe (a : HandleSphere (k + 1)) : ℝ := swapHead k (a : F₁) 0

def waist (a : HandleSphere (k + 1)) : Fin k → ℝ :=
  WithLp.ofLp (splitHead k (swapHead k (a : F₁))).2

theorem continuous_lobe : Continuous (lobe k) :=
  (PiLp.continuous_apply 2 _ 0).comp ((swapHead k).continuous.comp continuous_subtype_val)

theorem continuous_waist : Continuous (waist k) :=
  (PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp ((splitHead k).continuous.comp
    ((swapHead k).continuous.comp continuous_subtype_val)))

theorem norm_swapHead_sphere (a : HandleSphere (k + 1)) : ‖swapHead k (a : F₁)‖ = 1 := by
  rw [LinearIsometryEquiv.norm_map, mem_sphere_zero_iff_norm.1 a.2]

theorem abs_lobe_le (a : HandleSphere (k + 1)) : |lobe k a| ≤ 1 := by
  have h := PiLp.norm_apply_le (swapHead k (a : F₁)) 0
  rw [norm_swapHead_sphere, Real.norm_eq_abs] at h
  exact h

theorem lobe_of_waist_eq_zero (a : HandleSphere (k + 1)) (h : waist k a = 0) :
    lobe k a = 1 ∨ lobe k a = -1 := by
  set v : F₁ := swapHead k (a : F₁) with hv
  have h' : (splitHead k v).2 = 0 := (WithLp.ofLp_eq_zero 2).1 h
  have e : v = axisPoint k (v 0) := by
    refine splitHead_injective_of (k := k) ?_ ?_
    · change v 0 = (EuclideanSpace.single (0 : Fin (k + 1)) (v 0) : F₁) 0
      rw [PiLp.single_apply, ite_eq_left rfl]
    · rw [h']
      refine (PiLp.ext fun m => ?_).symm
      change (EuclideanSpace.single (0 : Fin (k + 1)) (v 0) : F₁) m.succ = 0
      rw [PiLp.single_apply, ite_eq_right (Fin.succ_ne_zero m)]
  have hn : ‖v‖ = 1 := norm_swapHead_sphere k a
  rw [e, norm_axisPoint] at hn
  exact eq_or_eq_neg_of_abs_eq hn

def ellipsoid (m L ε : ℝ) : C(HandleSphere (k + 1), Z) :=
  ⟨fun a => (axisPoint k (m + L * lobe k a), ε • waist k a),
    ((continuous_axisPoint k).comp (continuous_const.add
      (continuous_const.mul (continuous_lobe k)))).prodMk ((continuous_waist k).const_smul ε)⟩

def slab (B R : Set F₁) : Set Z := {p | p.1 ∈ B ∧ (p.1 ∈ R → p.2 ≠ 0)}

def intoSet {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] (s : Set E) (g : C(X, E))
    (h : ∀ a, g a ∈ s) : C(X, s) :=
  ⟨fun a => ⟨g a, h a⟩, g.continuous.subtype_mk _⟩

structure AxisData (B R : Set F₁) where
  lo : ℝ
  hi : ℝ
  crossings : Set ℝ
  mem_base : ∀ x, lo < x → x < hi → axisPoint k x ∈ B
  mem_removed : ∀ x, lo < x → x < hi → axisPoint k x ∈ R → x ∈ crossings

structure Admissible {B R : Set F₁} (D : AxisData k B R) (m L : ℝ) : Prop where
  lo_left : D.lo < m - L
  left_hi : m - L < D.hi
  lo_right : D.lo < m + L
  right_hi : m + L < D.hi

variable {k}

theorem Admissible.mem {B R : Set F₁} {D : AxisData k B R} {m L : ℝ} (h : Admissible k D m L)
    {s : ℝ} (hs : |s| ≤ 1) : D.lo < m + L * s ∧ m + L * s < D.hi := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 hs
  have e : m + L * s = (1 - s) / 2 * (m - L) + (1 + s) / 2 * (m + L) := by ring
  have ha : 0 ≤ (1 - s) / 2 := by linarith
  have hb : 0 ≤ (1 + s) / 2 := by linarith
  have hab : (1 - s) / 2 + (1 + s) / 2 = 1 := by ring
  have key : m + L * s ∈ Ioo D.lo D.hi := by
    rw [e]
    exact (convex_Ioo D.lo D.hi) ⟨h.lo_left, h.left_hi⟩ ⟨h.lo_right, h.right_hi⟩ ha hb hab
  exact key

theorem ellipsoid_mem_slab {B R : Set F₁} {D : AxisData k B R} {m L ε : ℝ} (h : Admissible k D m L)
    (hε : ε ≠ 0) (h₁ : m + L ∉ D.crossings) (h₂ : m - L ∉ D.crossings)
    (a : HandleSphere (k + 1)) : ellipsoid k m L ε a ∈ slab k B R := by
  have hm := h.mem (abs_lobe_le k a)
  refine ⟨D.mem_base _ hm.1 hm.2, fun hR hz => ?_⟩
  have hw : waist k a = 0 := (smul_eq_zero.1 hz).resolve_left hε
  have hc := D.mem_removed _ hm.1 hm.2 hR
  rcases lobe_of_waist_eq_zero k a hw with hl | hl <;> rw [hl] at hc
  · rw [mul_one] at hc
    exact h₁ hc
  · rw [mul_neg_one, ← sub_eq_add_neg] at hc
    exact h₂ hc

theorem homotopic_intoSet {X E : Type*} [TopologicalSpace X] [TopologicalSpace E] {s : Set E}
    (g₀ g₁ : C(X, E)) (h₀ : ∀ a, g₀ a ∈ s) (h₁ : ∀ a, g₁ a ∈ s) (H : C(unitInterval × X, E))
    (e₀ : ∀ a, H (0, a) = g₀ a) (e₁ : ∀ a, H (1, a) = g₁ a) (hH : ∀ t a, H (t, a) ∈ s) :
    (intoSet s g₀ h₀).Homotopic (intoSet s g₁ h₁) :=
  ⟨{ toFun := fun p => ⟨H p, hH p.1 p.2⟩
     continuous_toFun := H.continuous.subtype_mk _
     map_zero_left := fun a => Subtype.ext (e₀ a)
     map_one_left := fun a => Subtype.ext (e₁ a) }⟩

theorem ellipsoid_homotopic {B R : Set F₁} (D : AxisData k B R) {m L m' L' ε : ℝ}
    (h : Admissible k D m L) (h' : Admissible k D m' L') (hε : ε ≠ 0)
    (hc : ∀ x ∈ D.crossings, 0 < (m + L - x) * (m' + L' - x) ∧ 0 < (m - L - x) * (m' - L' - x))
    (g₀ : ∀ a, ellipsoid k m L ε a ∈ slab k B R)
    (g₁ : ∀ a, ellipsoid k m' L' ε a ∈ slab k B R) :
    (intoSet (slab k B R) (ellipsoid k m L ε) g₀).Homotopic
      (intoSet (slab k B R) (ellipsoid k m' L' ε) g₁) := by
  have ht : Continuous fun p : unitInterval × HandleSphere (k + 1) => (p.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hm : Continuous fun p : unitInterval × HandleSphere (k + 1) =>
      (1 - (p.1 : ℝ)) * m + (p.1 : ℝ) * m' :=
    ((continuous_const.sub ht).mul continuous_const).add (ht.mul continuous_const)
  have hL : Continuous fun p : unitInterval × HandleSphere (k + 1) =>
      (1 - (p.1 : ℝ)) * L + (p.1 : ℝ) * L' :=
    ((continuous_const.sub ht).mul continuous_const).add (ht.mul continuous_const)
  refine homotopic_intoSet _ _ _ _
    ⟨fun p => (axisPoint k (((1 - (p.1 : ℝ)) * m + (p.1 : ℝ) * m') +
      ((1 - (p.1 : ℝ)) * L + (p.1 : ℝ) * L') * lobe k p.2), ε • waist k p.2),
      ((continuous_axisPoint k).comp (hm.add (hL.mul ((continuous_lobe k).comp
        continuous_snd)))).prodMk (((continuous_waist k).comp continuous_snd).const_smul ε)⟩
    (fun a => ?_) (fun a => ?_) fun t a => ?_
  · change (axisPoint k (((1 - (0 : ℝ)) * m + (0 : ℝ) * m') +
      ((1 - (0 : ℝ)) * L + (0 : ℝ) * L') * lobe k a), ε • waist k a) = _
    rw [sub_zero, one_mul, one_mul, zero_mul, zero_mul, add_zero, add_zero]
    rfl
  · change (axisPoint k (((1 - (1 : ℝ)) * m + (1 : ℝ) * m') +
      ((1 - (1 : ℝ)) * L + (1 : ℝ) * L') * lobe k a), ε • waist k a) = _
    rw [sub_self, zero_mul, zero_mul, one_mul, one_mul, zero_add, zero_add]
    rfl
  set mt : ℝ := (1 - (t : ℝ)) * m + (t : ℝ) * m' with hmt
  set Lt : ℝ := (1 - (t : ℝ)) * L + (t : ℝ) * L' with hLt
  have conv : ∀ {a b : ℝ} (s : Set ℝ), Convex ℝ s → a ∈ s → b ∈ s →
      (1 - (t : ℝ)) * a + (t : ℝ) * b ∈ s := fun s hs ha hb =>
    hs ha hb (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 (t : ℝ))
  have eR : mt + Lt = (1 - (t : ℝ)) * (m + L) + (t : ℝ) * (m' + L') := by
    rw [hmt, hLt]
    ring
  have eL : mt - Lt = (1 - (t : ℝ)) * (m - L) + (t : ℝ) * (m' - L') := by
    rw [hmt, hLt]
    ring
  have adm : Admissible k D mt Lt := by
    have r : mt + Lt ∈ Ioo D.lo D.hi :=
      eR ▸ conv _ (convex_Ioo _ _) ⟨h.lo_right, h.right_hi⟩ ⟨h'.lo_right, h'.right_hi⟩
    have l : mt - Lt ∈ Ioo D.lo D.hi :=
      eL ▸ conv _ (convex_Ioo _ _) ⟨h.lo_left, h.left_hi⟩ ⟨h'.lo_left, h'.left_hi⟩
    exact ⟨l.1, l.2, r.1, r.2⟩
  have side : ∀ (y y' x : ℝ), 0 < (y - x) * (y' - x) →
      (1 - (t : ℝ)) * y + (t : ℝ) * y' ≠ x := by
    intro y y' x hy
    rcases mul_pos_iff.1 hy with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · have := conv (Ioi x) (convex_Ioi x) (show y ∈ Ioi x from sub_pos.1 h₁)
        (show y' ∈ Ioi x from sub_pos.1 h₂)
      exact ne_of_gt this
    · have := conv (Iio x) (convex_Iio x) (show y ∈ Iio x from sub_neg.1 h₁)
        (show y' ∈ Iio x from sub_neg.1 h₂)
      exact ne_of_lt this
  exact ellipsoid_mem_slab adm hε (fun hx => side _ _ _ (hc _ hx).1 eR.symm)
    (fun hx => side _ _ _ (hc _ hx).2 eL.symm) a

theorem ellipsoid_homotopic_const {B R : Set F₁} (D : AxisData k B R) {m L ε : ℝ}
    (h : Admissible k D m L) (hm : D.lo < m ∧ m < D.hi) (hε : ε ≠ 0)
    (hc : ∀ x ∈ D.crossings, 0 < (m + L - x) * (m - x) ∧ 0 < (m - L - x) * (m - x))
    (g₀ : ∀ a, ellipsoid k m L ε a ∈ slab k B R)
    (p : slab k B R) (hp : p.1 = (axisPoint k m, 0)) :
    (intoSet (slab k B R) (ellipsoid k m L ε) g₀).Homotopic (ContinuousMap.const _ p) := by
  have ht : Continuous fun q : unitInterval × HandleSphere (k + 1) => (q.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hp' : ∀ _ : HandleSphere (k + 1), (ContinuousMap.const (HandleSphere (k + 1))
      (axisPoint k m, (0 : Fin k → ℝ))) = ContinuousMap.const _ (axisPoint k m, 0) := fun _ => rfl
  have gp : ∀ _ : HandleSphere (k + 1), (axisPoint k m, (0 : Fin k → ℝ)) ∈ slab k B R :=
    fun _ => hp ▸ p.2
  have e : ContinuousMap.const (HandleSphere (k + 1)) p =
      intoSet (slab k B R) (ContinuousMap.const _ (axisPoint k m, 0)) gp :=
    ContinuousMap.ext fun _ => Subtype.ext hp
  rw [e]
  refine homotopic_intoSet _ _ _ _
    ⟨fun q => (axisPoint k (m + ((1 - (q.1 : ℝ)) * L) * lobe k q.2),
      ((1 - (q.1 : ℝ)) * ε) • waist k q.2),
      ((continuous_axisPoint k).comp (continuous_const.add (((continuous_const.sub ht).mul
        continuous_const).mul ((continuous_lobe k).comp continuous_snd)))).prodMk
          (((continuous_const.sub ht).mul continuous_const).smul
            ((continuous_waist k).comp continuous_snd))⟩
    (fun a => ?_) (fun a => ?_) fun t a => ?_
  · change (axisPoint k (m + ((1 - (0 : ℝ)) * L) * lobe k a),
      ((1 - (0 : ℝ)) * ε) • waist k a) = _
    rw [sub_zero, one_mul, one_mul]
    rfl
  · change (axisPoint k (m + ((1 - (1 : ℝ)) * L) * lobe k a),
      ((1 - (1 : ℝ)) * ε) • waist k a) = (axisPoint k m, 0)
    rw [sub_self, zero_mul, zero_mul, zero_mul, add_zero, zero_smul]
  change (axisPoint k (m + ((1 - (t : ℝ)) * L) * lobe k a),
    ((1 - (t : ℝ)) * ε) • waist k a) ∈ slab k B R
  rcases eq_or_lt_of_le t.2.2 with h1 | h1
  · rw [h1, sub_self, zero_mul, zero_mul, zero_mul, add_zero, zero_smul]
    exact gp a
  have hs : 0 < 1 - (t : ℝ) := sub_pos.2 h1
  have conv : ∀ {y : ℝ} (s : Set ℝ), Convex ℝ s → y ∈ s → m ∈ s →
      m + (1 - (t : ℝ)) * (y - m) ∈ s := by
    intro y s hs' hy hm'
    have h := hs' hm' hy t.2.1 (sub_nonneg.2 t.2.2) (add_sub_cancel _ _)
    have e' : (t : ℝ) • m + (1 - (t : ℝ)) • y = m + (1 - (t : ℝ)) * (y - m) := by
      rw [smul_eq_mul, smul_eq_mul]
      ring
    rwa [e'] at h
  have eR : m + (1 - (t : ℝ)) * L = m + (1 - (t : ℝ)) * (m + L - m) := by ring
  have eL : m - (1 - (t : ℝ)) * L = m + (1 - (t : ℝ)) * (m - L - m) := by ring
  have adm : Admissible k D m ((1 - (t : ℝ)) * L) := by
    have r : m + (1 - (t : ℝ)) * L ∈ Ioo D.lo D.hi :=
      eR ▸ conv _ (convex_Ioo _ _) ⟨h.lo_right, h.right_hi⟩ hm
    have l : m - (1 - (t : ℝ)) * L ∈ Ioo D.lo D.hi :=
      eL ▸ conv _ (convex_Ioo _ _) ⟨h.lo_left, h.left_hi⟩ hm
    exact ⟨l.1, l.2, r.1, r.2⟩
  have side : ∀ (y x : ℝ), 0 < (y - x) * (m - x) → m + (1 - (t : ℝ)) * (y - m) ≠ x := by
    intro y x hy
    rcases mul_pos_iff.1 hy with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ne_of_gt (conv (Ioi x) (convex_Ioi x) (show y ∈ Ioi x from sub_pos.1 h₁)
        (show m ∈ Ioi x from sub_pos.1 h₂))
    · exact ne_of_lt (conv (Iio x) (convex_Iio x) (show y ∈ Iio x from sub_neg.1 h₁)
        (show m ∈ Iio x from sub_neg.1 h₂))
  exact ellipsoid_mem_slab adm (mul_ne_zero hs.ne' hε)
    (fun hx => side _ _ (hc _ hx).1 eR.symm) (fun hx => side _ _ (hc _ hx).2 eL.symm) a

end Ellipsoid

end Novikov.WallSurgery.Odd
