module

public import Novikov.Engulfing.Newman
public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module
open scoped Manifold ContDiff

namespace Novikov.Engulfing

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [MetricSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

structure Exhaustion (W : Set M) (K O : ℕ → Set M) : Prop where
  closed : ∀ k, IsClosed (K k)
  isOpen : ∀ k, IsOpen (O k)
  sub : ∀ k, K k ⊆ O k
  next : ∀ k, O k ⊆ K (k + 1)
  inside : ∀ k, K k ⊆ W
  cover : W ⊆ ⋃ k, O k
  sink : ∀ k, IsSink W (K k)

omit [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem Exhaustion.mono {W : Set M} {K O : ℕ → Set M} (X : Exhaustion W K O) :
    Monotone O :=
  monotone_nat_of_le_succ fun k => (X.next k).trans (X.sub (k + 1))

omit [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem Exhaustion.isOpen_total {W : Set M} {K O : ℕ → Set M} (X : Exhaustion W K O) :
    IsOpen W := by
  have e : W = ⋃ k, O k := X.cover.antisymm (iUnion_subset fun k => (X.next k).trans
    (X.inside (k + 1)))
  rw [e]
  exact isOpen_iUnion X.isOpen

omit [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem Exhaustion.conj {W : Set M} {K O : ℕ → Set M} (X : Exhaustion W K O) (e : M ≃ₜ M) :
    Exhaustion (e '' W) (fun k => e '' K k) fun k => e '' O k where
  closed k := e.isClosedMap _ (X.closed k)
  isOpen k := e.isOpenMap _ (X.isOpen k)
  sub k := image_mono (X.sub k)
  next k := image_mono (X.next k)
  inside k := image_mono (X.inside k)
  cover := by
    rw [← image_iUnion]
    exact image_mono X.cover
  sink k := (X.sink k).conj e

omit [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem exhaustion_below {Q : Type*} [TopologicalSpace Q] (e : M ≃ₜ Q × ℝ) {α : Q → ℝ}
    (hα : Continuous α) {ε : ℝ} (ε0 : 0 < ε) :
    Exhaustion {x | (e x).2 < α (e x).1} (fun k => {x | (e x).2 ≤ α (e x).1 - ε / (k + 1)})
      fun k => {x | (e x).2 < α (e x).1 - ε / (k + 2)} := by
  have tc : Continuous fun x => (e x).2 := continuous_snd.comp e.continuous
  have αc : Continuous fun x => α (e x).1 := hα.comp (continuous_fst.comp e.continuous)
  have pos : ∀ (k : ℕ) (c : ℝ), 0 < c → 0 < ε / (k + c) := fun k c hc =>
    div_pos ε0 (add_pos_of_nonneg_of_pos (Nat.cast_nonneg k) hc)
  have lt12 : ∀ k : ℕ, ε / (k + 2) < ε / (k + 1) := fun k =>
    div_lt_div_of_pos_left ε0 (by positivity) (by linarith)
  refine ⟨fun k => isClosed_le tc (αc.sub continuous_const),
    fun k => isOpen_lt tc (αc.sub continuous_const), fun k x hx => ?_, fun k x hx => ?_,
    fun k x hx => ?_, fun x hx => ?_, fun k => ?_⟩
  · have h : (e x).2 ≤ α (e x).1 - ε / (k + 1) := hx
    have := lt12 k
    change (e x).2 < α (e x).1 - ε / (k + 2)
    linarith
  · have h : (e x).2 < α (e x).1 - ε / (k + 2) := hx
    have c : ((k + 1 : ℕ) : ℝ) + 1 = k + 2 := by push_cast; ring
    change (e x).2 ≤ α (e x).1 - ε / (((k + 1 : ℕ) : ℝ) + 1)
    rw [c]
    exact h.le
  · have h : (e x).2 ≤ α (e x).1 - ε / (k + 1) := hx
    have := pos k 1 one_pos
    change (e x).2 < α (e x).1
    linarith
  · have h : (e x).2 < α (e x).1 := hx
    have lim : Tendsto (fun k : ℕ => ε / (k + 2)) atTop (𝓝 0) := by
      have h1 := (tendsto_add_atTop_iff_nat 2).2 (tendsto_const_div_atTop_nhds_zero_nat ε)
      simpa using h1
    obtain ⟨k, hk⟩ := (lim.eventually_lt_const (sub_pos.2 h)).exists
    refine mem_iUnion.2 ⟨k, ?_⟩
    change (e x).2 < α (e x).1 - ε / (k + 2)
    linarith
  · set δ := ε / (k + 1) with hδ
    have δ0 : 0 < δ := pos k 1 one_pos
    set D : ℝ → M → M := fun s x =>
      e.symm ((e x).1, (e x).2 - s * max 0 ((e x).2 - (α (e x).1 - δ / 2))) with hD
    have val : ∀ s x, e (D s x) =
        ((e x).1, (e x).2 - s * max 0 ((e x).2 - (α (e x).1 - δ / 2))) := fun s x => by
      simp [hD]
    have le : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x, (e (D s x)).2 ≤ (e x).2 := by
      intro s hs x
      rw [val]
      have := mul_nonneg hs.1 (le_max_left 0 ((e x).2 - (α (e x).1 - δ / 2)))
      change (e x).2 - s * max 0 ((e x).2 - (α (e x).1 - δ / 2)) ≤ (e x).2
      linarith
    refine ⟨D, ?_, fun x => ?_, fun x => ?_, fun s hs x hx => ?_, fun s hs x hx => ?_⟩
    · have c2 : Continuous fun p : ℝ × M => (e p.2).2 := tc.comp continuous_snd
      have c3 : Continuous fun p : ℝ × M => α (e p.2).1 := αc.comp continuous_snd
      exact e.symm.continuous.comp ((continuous_fst.comp (e.continuous.comp continuous_snd)).prodMk
        (c2.sub (continuous_fst.mul (continuous_const.max (c2.sub (c3.sub continuous_const))))))
    · simp [hD]
    · change (e (D 1 x)).2 < α (e (D 1 x)).1
      rw [val, one_mul]
      change (e x).2 - max 0 ((e x).2 - (α (e x).1 - δ / 2)) < α (e x).1
      have := le_max_right 0 ((e x).2 - (α (e x).1 - δ / 2))
      linarith
    · have h : (e x).2 < α (e x).1 := hx
      change (e (D s x)).2 < α (e (D s x)).1
      have h1 := le s hs x
      rw [val] at h1 ⊢
      exact h1.trans_lt h
    · change (e x).2 ≤ α (e x).1 - δ
      have h : (e (D s x)).2 ≤ α (e (D s x)).1 - δ := hx
      rw [val] at h
      change (e x).2 - s * max 0 ((e x).2 - (α (e x).1 - δ / 2)) ≤ α (e x).1 - δ at h
      by_contra hn
      push Not at hn
      rcases le_total ((e x).2 - (α (e x).1 - δ / 2)) 0 with h0 | h0
      · rw [max_eq_left h0, mul_zero, sub_zero] at h
        linarith
      · rw [max_eq_right h0] at h
        have := mul_le_mul_of_nonneg_right hs.2 h0
        linarith

theorem le_of_stationary {g : ℝ → ℝ} (gc : Continuous g) {z : ℝ}
    (h : ∀ t, g t = z → ∀ s, g s = z) (h0 : z ≤ g 0) (t : ℝ) : z ≤ g t := by
  by_contra hn
  push Not at hn
  have : z ∈ uIcc (g 0) (g t) := by
    rw [uIcc_of_ge (hn.le.trans h0)]
    exact ⟨hn.le, h0⟩
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc gc.continuousOn this
  exact hn.ne (h s hs t)

def SameHalfCells (δ x y : ℝ) : Prop :=
  ∀ k : ℤ, (δ * k / 2 ≤ x → δ * k / 2 ≤ y) ∧ (x ≤ δ * k / 2 → y ≤ δ * k / 2)

theorem SameHalfCells.refl (δ x : ℝ) : SameHalfCells δ x x := fun _ => ⟨id, id⟩

theorem SameHalfCells.trans {δ x y z : ℝ} (h : SameHalfCells δ x y) (h' : SameHalfCells δ y z) :
    SameHalfCells δ x z := fun k =>
  ⟨fun hx => (h' k).1 ((h k).1 hx), fun hx => (h' k).2 ((h k).2 hx)⟩

theorem SameHalfCells.dist_le {δ x y : ℝ} (hδ : 0 < δ) (h : SameHalfCells δ x y) :
    |x - y| ≤ δ / 2 := by
  set k := ⌊x / (δ / 2)⌋ with hk
  have h2 : (0 : ℝ) < δ / 2 := by positivity
  have l : δ * k / 2 ≤ x := by
    have := Int.floor_le (x / (δ / 2))
    rw [← hk, le_div_iff₀ h2] at this
    linarith
  have u : x ≤ δ * (k + 1 : ℤ) / 2 := by
    have := (Int.lt_floor_add_one (x / (δ / 2))).le
    rw [← hk, div_le_iff₀ h2] at this
    push_cast
    linarith
  have l' := (h k).1 l
  have u' := (h (k + 1)).2 u
  push_cast at u u'
  rw [abs_le]
  constructor <;> linarith

theorem SameHalfCells.abs_le {δ x y : ℝ} (h : SameHalfCells δ x y) {K : ℤ}
    (hx : |x| ≤ δ * K / 2) : |y| ≤ δ * K / 2 := by
  obtain ⟨h1, h2⟩ := _root_.abs_le.1 hx
  refine _root_.abs_le.2 ⟨?_, (h K).2 h2⟩
  have := (h (-K)).1 (by push_cast; linarith)
  push_cast at this
  linarith

theorem sameHalfCells_of_stationary {δ : ℝ} {g : ℝ → ℝ} (gc : Continuous g)
    (h : ∀ t (k : ℤ), g t = δ * k / 2 → ∀ s, g s = δ * k / 2) (t : ℝ) :
    SameHalfCells δ (g 0) (g t) := by
  intro k
  refine ⟨fun h0 => le_of_stationary gc (fun s hs => h s k hs) h0 t, fun h0 => ?_⟩
  have := le_of_stationary (g := fun s => -g s) gc.neg (z := -(δ * k / 2))
    (fun s hs u => by rw [h s k (by linarith) u]) (by linarith) t
  linarith

theorem sin_grid_eq_zero {δ : ℝ} (hδ : δ ≠ 0) (k : ℤ) :
    Real.sin (2 * Real.pi * (δ * k / 2) / δ) = 0 := by
  have : 2 * Real.pi * (δ * k / 2) / δ = k * Real.pi := by
    field_simp
  rw [this, Real.sin_int_mul_pi]

theorem exists_line_push {δ R : ℝ} (hδ : 0 < δ) (K : ℤ) (hR : R = δ * K / 2) {κ : ℝ → ℝ}
    (κ1 : ∀ y, |y| ≤ R → κ y = 1)
    (Φ : DirectionalFlow (fun y => κ y * Real.sin (2 * Real.pi * y / δ)) (1 : ℝ)) {η : ℝ}
    (η0 : 0 < η) (η1 : η < 1 / 4) :
    ∃ T : ℝ, ∀ y, |y| ≤ R → |y / δ - round (y / δ)| ≤ 1 / 2 - η →
      |Φ.map y (-T) / δ - round (Φ.map y (-T) / δ)| < η := by
  have π0 := Real.pi_pos
  have r0 : 0 < Real.sin (2 * Real.pi * η) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)
  set r := Real.sin (2 * Real.pi * η) with hr
  set T := δ / r with hT
  have T0 : 0 < T := div_pos hδ r0
  refine ⟨T, fun y hy hd => ?_⟩
  set j := round (y / δ) with hj
  have stat : ∀ t (k : ℤ), Φ.map y t = δ * k / 2 → ∀ s, Φ.map y s = δ * k / 2 := by
    intro t k h s
    have z : κ (δ * k / 2) * Real.sin (2 * Real.pi * (δ * k / 2) / δ) = 0 := by
      rw [sin_grid_eq_zero hδ.ne', mul_zero]
    have h1 := Φ.map_add y t (s - t)
    rw [h, Φ.map_of_zero z, show t + (s - t) = s by ring] at h1
    exact h1.symm
  have cont : Continuous fun t => Φ.map y t :=
    continuous_iff_continuousAt.2 fun t => (Φ.deriv y t).continuousAt
  have same : ∀ t, SameHalfCells δ y (Φ.map y t) := by
    intro t
    have := sameHalfCells_of_stationary cont stat t
    rwa [Φ.zero] at this
  have inR : ∀ t, |Φ.map y t| ≤ R := by
    intro t
    rw [hR]
    exact (same t).abs_le (hR ▸ hy)
  set σ : ℝ := if 0 ≤ y / δ - j then 1 else -1 with hσ
  have σ2 : σ = 1 ∨ σ = -1 := by
    rw [hσ]
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  set v : ℝ → ℝ := fun t => σ * (Φ.map y (-t) / δ - j) with hv
  have vd : ∀ t, HasDerivAt v (-(Real.sin (2 * Real.pi * v t) / δ)) t := by
    intro t
    have h1 := (Φ.deriv y (-t)).scomp t (hasDerivAt_neg t)
    have h2 := ((h1.div_const δ).sub_const (j : ℝ)).const_mul σ
    refine h2.congr_deriv ?_
    have e : Real.sin (2 * Real.pi * v t) = σ * Real.sin (2 * Real.pi * Φ.map y (-t) / δ) := by
      have e1 : Real.sin (2 * Real.pi * (Φ.map y (-t) / δ - j)) =
          Real.sin (2 * Real.pi * Φ.map y (-t) / δ) := by
        have e2 : 2 * Real.pi * (Φ.map y (-t) / δ - j) =
            2 * Real.pi * Φ.map y (-t) / δ - (j : ℝ) * (2 * Real.pi) := by ring
        rw [e2, Real.sin_sub_int_mul_two_pi]
      change Real.sin (2 * Real.pi * (σ * (Φ.map y (-t) / δ - j))) = _
      rcases σ2 with h | h
      · rw [h, one_mul, one_mul, e1]
      · rw [h, neg_one_mul, neg_one_mul, mul_neg, Real.sin_neg, e1]
    rw [e, κ1 _ (inR _)]
    simp only [smul_eq_mul]
    ring
  have vc : Continuous v := continuous_iff_continuousAt.2 fun t => (vd t).continuousAt
  have v0 : v 0 = σ * (y / δ - j) := by simp [hv, Φ.zero]
  have v00 : 0 ≤ v 0 := by
    rw [v0, hσ]
    split
    · rename_i h
      rwa [one_mul]
    · rename_i h
      rw [neg_one_mul]
      linarith [not_le.1 h]
  have v01 : v 0 ≤ 1 / 2 - η := by
    refine (le_abs_self _).trans ?_
    rw [v0, abs_mul]
    have : |σ| = 1 := by rcases σ2 with h | h <;> simp [h]
    rwa [this, one_mul]
  have half : ∀ t, 0 ≤ v t ∧ v t ≤ 1 / 2 := by
    intro t
    have stat' : ∀ s (k : ℤ), σ * (Φ.map y (-s) / δ - j) = k / 2 → ∀ u,
        σ * (Φ.map y (-u) / δ - j) = k / 2 := by
      intro s k h u
      have key : ∃ k' : ℤ, Φ.map y (-s) = δ * k' / 2 := by
        rcases σ2 with e | e
        · refine ⟨k + 2 * j, ?_⟩
          rw [e, one_mul, sub_eq_iff_eq_add, div_eq_iff hδ.ne'] at h
          rw [h]
          push_cast
          ring
        · refine ⟨-k + 2 * j, ?_⟩
          rw [e, neg_one_mul, neg_eq_iff_eq_neg, sub_eq_iff_eq_add, div_eq_iff hδ.ne'] at h
          rw [h]
          push_cast
          ring
      obtain ⟨k', hk'⟩ := key
      have := stat (-s) k' hk' (-u)
      rw [this, ← hk']
      exact h
    constructor
    · refine le_of_stationary (g := v) vc (z := 0) (fun s hs u => ?_) v00 t
      have := stat' s 0 (by rw [Int.cast_zero, zero_div]; exact hs) u
      rwa [Int.cast_zero, zero_div] at this
    · have := le_of_stationary (g := fun s => -v s) vc.neg (z := -(1 / 2)) (fun s hs u => by
        have h1 := stat' s 1 (by rw [Int.cast_one]; change v s = 1 / 2; linarith) u
        rw [Int.cast_one] at h1
        change -v u = -(1 / 2)
        rw [show v u = 1 / 2 from h1]) (by linarith) t
      linarith
  have anti : Antitone v := by
    refine antitone_of_deriv_nonpos (fun t => (vd t).differentiableAt) fun t => ?_
    rw [(vd t).deriv]
    have h := half t
    have : 0 ≤ Real.sin (2 * Real.pi * v t) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by positivity) h.1) (by nlinarith [h.2])
    exact neg_nonpos.2 (div_nonneg this hδ.le)
  have vT : v T < η := by
    by_contra hn
    push Not at hn
    have bound : ∀ t ∈ Icc 0 T, -(Real.sin (2 * Real.pi * v t) / δ) ≤ -(r / δ) := by
      intro t ht
      have h1 : η ≤ v t := hn.trans (anti ht.2)
      have h2 : v t ≤ 1 / 2 - η := (anti ht.1).trans v01
      have h3 : r ≤ Real.sin (2 * Real.pi * v t) := by
        have conc := strictConcaveOn_sin_Icc.concaveOn
        have m1 : 2 * Real.pi * η ∈ Icc 0 Real.pi := ⟨by positivity, by nlinarith⟩
        have m2 : Real.pi - 2 * Real.pi * η ∈ Icc 0 Real.pi :=
          ⟨by nlinarith, by nlinarith⟩
        have m3 : 2 * Real.pi * v t ∈ Icc (2 * Real.pi * η) (Real.pi - 2 * Real.pi * η) :=
          ⟨mul_le_mul_of_nonneg_left h1 (by positivity), by nlinarith⟩
        have := conc.min_le_of_mem_Icc m1 m2 m3
        rwa [Real.sin_pi_sub, min_self] at this
      exact neg_le_neg (div_le_div_of_nonneg_right h3 hδ.le)
    have := (convex_Icc (0 : ℝ) T).image_sub_le_mul_sub_of_deriv_le (f := v) vc.continuousOn
      (fun t _ => (vd t).differentiableAt.differentiableWithinAt) (C := -(r / δ))
      (fun t ht => by rw [(vd t).deriv]; exact bound t (interior_subset ht))
      0 (left_mem_Icc.2 T0.le) T (right_mem_Icc.2 T0.le) T0.le
    have e : -(r / δ) * (T - 0) = -1 := by
      rw [hT, sub_zero]
      field_simp
    rw [e] at this
    linarith
  have fin : |Φ.map y (-T) / δ - j| < η := by
    have h1 : |v T| = |Φ.map y (-T) / δ - j| := by
      have : |σ| = 1 := by rcases σ2 with h | h <;> simp [h]
      rw [hv]
      simp only [abs_mul, this, one_mul]
    rw [← h1, abs_of_nonneg (half T).1]
    exact vT
  exact (round_le _ j).trans_lt fin

theorem engulf_faces {𝔐 : Motion 𝓘(ℝ, E) M → Prop} (h𝔐 : IsMotionClass 𝔐) (hn : 3 ≤ finrank ℝ E)
    (V C : Set M) (hV : IsOpen V) (hC : IsClosed C)
    (hCV : C ⊆ V) (hsink : IsSink V C) (x0 : M) {κ : Type*} (s : Finset κ) (W D : κ → Finset E)
    (hW : ∀ a ∈ s, convexHull ℝ (W a : Set E) ⊆ (chartAt E x0).target)
    (hD : ∀ a ∈ s, (D a).card + 3 ≤ finrank ℝ E)
    (hspan : ∀ a ∈ s, vectorSpan ℝ (W a : Set E) ≤ Submodule.span ℝ (D a : Set E)) :
    ∃ h : Motion 𝓘(ℝ, E) M, 𝔐 h ∧ h.Fixes C ∧
      ∀ a ∈ s, (chartAt E x0).symm '' convexHull ℝ (W a : Set E) ⊆ h.homeomorph '' V := by
  classical
  set N : Finset (M × Finset E) := s.biUnion fun a =>
    ((W a).powerset.filter fun t : Finset E =>
      AffineIndependent ℝ (fun x : t => (x : E))).image (Prod.mk x0) with hN
  have memN : ∀ p ∈ N, p.1 = x0 ∧ PieceValid p ∧ p.2.card ≤ finrank ℝ E - 2 := by
    intro p hp
    obtain ⟨a, ha, hp⟩ := Finset.mem_biUnion.1 hp
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hp
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.1 ht
    rw [Finset.mem_powerset] at ht1
    have card : t.card + 2 ≤ finrank ℝ E := by
      rcases t.eq_empty_or_nonempty with rfl | hne
      · rw [Finset.card_empty]
        omega
      have h1 := ht2.finrank_vectorSpan (n := t.card - 1) (by
        have := hne.card_pos
        rw [Fintype.card_coe]
        omega)
      rw [Subtype.range_coe_subtype] at h1
      change finrank ℝ (vectorSpan ℝ (t : Set E)) = t.card - 1 at h1
      have h2 := Submodule.finrank_mono
        ((vectorSpan_mono ℝ (Finset.coe_subset.2 ht1)).trans (hspan a ha))
      have h3 := finrank_span_finset_le_card (R := ℝ) (D a)
      rw [Set.finrank] at h3
      have := hD a ha
      have := hne.card_pos
      omega
    refine ⟨rfl, ⟨(convexHull_mono (Finset.coe_subset.2 ht1)).trans (hW a ha), card⟩, ?_⟩
    change t.card ≤ _
    omega
  obtain ⟨h, h𝔪, hfix, himg, -⟩ := engulfs (E := E) (M := M) h𝔐 (finrank ℝ E - 2) (by omega)
    V C hV hC
    hCV hsink ∅ N (fun p hp => (memN p (hp.resolve_left (Finset.notMem_empty p))).2.1)
    (fun p hp q hq => by
      rw [Finset.coe_empty, empty_union] at hp hq
      exact Or.inr ((memN p hp).1.trans (memN q hq).1.symm))
    (fun p hp => absurd hp (Finset.notMem_empty p)) (fun p hp => (memN p hp).2.2) Empty
    (fun i => i.elim) (fun i => i.elim) 1 one_pos
  refine ⟨h, h𝔪, hfix, fun a ha => ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [convexHull_eq_union] at hx
  simp only [mem_iUnion] at hx
  obtain ⟨t, ht1, ht2, hx⟩ := hx
  have mem : (x0, t) ∈ N := Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_image_of_mem _
    (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.coe_subset.1 ht1), ht2⟩)⟩
  exact himg (x0, t) (Or.inr mem) ⟨x, hx, rfl⟩

theorem engulf_grid {𝔐 : Motion 𝓘(ℝ, E) M → Prop} (h𝔐 : IsMotionClass 𝔐) {n : ℕ}
    (hn : finrank ℝ E = n) (h3 : 3 ≤ n) (V C : Set M) (hV : IsOpen V)
    (hC : IsClosed C) (hCV : C ⊆ V) (hsink : IsSink V C) (x0 : M) (o : E)
    (L : E ≃L[ℝ] (Fin n → ℝ)) {δ R : ℝ} (B : ℕ)
    (htar : ∀ w, ‖w‖ ≤ R → o + L.symm w ∈ (chartAt E x0).target) (d : ℕ) (hd : d + 3 ≤ n)
    (base : ℝ) :
    ∃ h : Motion 𝓘(ℝ, E) M, 𝔐 h ∧ h.Fixes C ∧ ∀ (c : Fin n → ℤ) (J : Finset (Fin n)),
      (∀ i, c i ∈ Finset.Icc (-(B : ℤ)) B) → J.card ≤ d →
      (∀ w : Fin n → ℝ, (∀ i, w i ∈ (if i ∈ J then ({δ * (c i + base), δ * (c i + base + 1)} :
        Finset ℝ) else {δ * (c i + base)})) → ‖w‖ ≤ R) →
      ∀ w : Fin n → ℝ, (∀ i, w i ∈ convexHull ℝ (↑(if i ∈ J then
        ({δ * (c i + base), δ * (c i + base + 1)} : Finset ℝ) else {δ * (c i + base)}) : Set ℝ)) →
        (chartAt E x0).symm (o + L.symm w) ∈ h.homeomorph '' V := by
  classical
  set Z : (Fin n → ℝ) →ᵃ[ℝ] E :=
    (L.symm.toLinearEquiv : (Fin n → ℝ) →ₗ[ℝ] E).toAffineMap + AffineMap.const ℝ _ o with hZ
  have Zapp : ∀ w, Z w = o + L.symm w := fun w => add_comm _ _
  set vals : (Fin n → ℤ) → Finset (Fin n) → Fin n → Finset ℝ := fun c J i =>
    if i ∈ J then {δ * (c i + base), δ * (c i + base + 1)} else {δ * (c i + base)} with hvals
  set s := (Fintype.piFinset fun _ : Fin n => Finset.Icc (-(B : ℤ)) B) ×ˢ
    (Finset.univ.powerset.filter fun J : Finset (Fin n) => J.card ≤ d) with hs
  obtain ⟨s', hs'⟩ : ∃ s' : Finset ((Fin n → ℤ) × Finset (Fin n)),
      ∀ a, a ∈ s' ↔ a ∈ s ∧ ∀ w ∈ Fintype.piFinset (vals a.1 a.2), ‖w‖ ≤ R :=
    ⟨s.filter fun a => ∀ w ∈ Fintype.piFinset (vals a.1 a.2), ‖w‖ ≤ R, fun a => Finset.mem_filter⟩
  have hull : ∀ a : (Fin n → ℤ) × Finset (Fin n),
      convexHull ℝ (((Fintype.piFinset (vals a.1 a.2)).image Z : Finset E) : Set E) =
        Z '' univ.pi fun i => convexHull ℝ (vals a.1 a.2 i : Set ℝ) := by
    intro a
    rw [Finset.coe_image, ← Z.image_convexHull, Fintype.coe_piFinset,
      convexHull_pi univ (fun i => (vals a.1 a.2 i : Set ℝ))]
  obtain ⟨h, h𝔪, hfix, himg⟩ := engulf_faces (E := E) (M := M) h𝔐 (by omega) V C
    hV hC hCV hsink x0 s'
    (fun a => (Fintype.piFinset (vals a.1 a.2)).image Z)
    (fun a => a.2.image fun i => L.symm (Pi.single i 1)) (fun a ha => by
      obtain ⟨-, hR⟩ := (hs' a).1 ha
      rw [Finset.coe_image]
      refine (convexHull_min (t := Z '' closedBall 0 R) ?_
        ((convex_closedBall _ _).affine_image Z)).trans ?_
      · rintro _ ⟨w, hw, rfl⟩
        exact ⟨w, mem_closedBall_zero_iff.2 (hR w hw), rfl⟩
      · rintro _ ⟨w, hw, rfl⟩
        rw [Zapp]
        exact htar w (mem_closedBall_zero_iff.1 hw))
    (fun a ha => by
      obtain ⟨h1, -⟩ := (hs' a).1 ha
      obtain ⟨-, h2⟩ := Finset.mem_product.1 h1
      have h3 := (Finset.mem_filter.1 h2).2
      have := Finset.card_image_le (s := a.2) (f := fun i => L.symm (Pi.single i 1))
      omega)
    (fun a _ => by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨x, hx, y, hy, rfl⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hx)
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hy)
      have e : Z u -ᵥ Z v = ∑ i ∈ a.2, (u i - v i) • L.symm (Pi.single i 1) := by
        have h1 : Z u -ᵥ Z v = L.symm (u - v) := by
          rw [vsub_eq_sub, Zapp, Zapp, map_sub]
          abel
        have h2 : u - v = ∑ i ∈ a.2, (u i - v i) • (Pi.single i 1 : Fin n → ℝ) := by
          funext j
          rw [Finset.sum_apply]
          simp only [Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
            mul_zero, Finset.sum_ite_eq]
          split
          · rfl
          rename_i hj
          have h3 := Fintype.mem_piFinset.1 hu j
          have h4 := Fintype.mem_piFinset.1 hv j
          simp only [hvals, ite_eq_right hj, Finset.mem_singleton] at h3 h4
          rw [h3, h4, sub_self]
        rw [h1]
        conv_lhs => rw [h2]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
      change Z u -ᵥ Z v ∈ Submodule.span ℝ _
      rw [e]
      refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      exact Finset.mem_coe.2 (Finset.mem_image_of_mem _ hi))
  refine ⟨h, h𝔪, hfix, fun c J hc hJ hR w hw => ?_⟩
  have mem : (c, J) ∈ s' := by
    refine (hs' _).2 ⟨Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 hc,
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), hJ⟩⟩, fun v hv => ?_⟩
    exact hR v fun i => Fintype.mem_piFinset.1 hv i
  refine himg _ mem ⟨o + L.symm w, ?_, rfl⟩
  rw [hull, ← Zapp]
  exact mem_image_of_mem Z fun i _ => hw i

theorem engulf_cube {𝔐 : Motion 𝓘(ℝ, E) M → Prop} (h𝔐 : IsMotionClass 𝔐) {n : ℕ}
    (hnE : finrank ℝ E = n) (hn : 5 ≤ n) (x0 : M) (o : E) (L : E ≃L[ℝ] (Fin n → ℝ)) {ℓ : ℝ}
    (ℓ0 : 0 < ℓ) (htar : ∀ w, ‖w‖ ≤ 2 * ℓ → o + L.symm w ∈ (chartAt E x0).target)
    (h1 h2 : Motion 𝓘(ℝ, E) M) (h1𝔪 : 𝔐 h1) (h2𝔪 : 𝔐 h2) {V1 V2 : Set M}
    {K1 O1 K2 O2 : ℕ → Set M} (X1 : Exhaustion V1 K1 O1) (X2 : Exhaustion V2 K2 O2) (k : ℕ)
    (Y : Set M) (hY : Y ⊆ h1.homeomorph '' K1 k ∪ h2.homeomorph '' K2 k) :
    ∃ h1' h2' : Motion 𝓘(ℝ, E) M, 𝔐 h1' ∧ 𝔐 h2' ∧
      Y ∪ (fun w => (chartAt E x0).symm (o + L.symm w)) '' closedBall 0 (ℓ / 4)
        ⊆ h1'.homeomorph '' V1 ∪ h2'.homeomorph '' V2 := by
  classical
  set φ := chartAt E x0 with hφ
  set Θ : (Fin n → ℝ) → M := fun w => φ.symm (o + L.symm w) with hΘ
  have Zc : Continuous fun w : Fin n → ℝ => o + L.symm w :=
    continuous_const.add L.symm.continuous
  have Θc : ContinuousOn Θ (ball 0 (2 * ℓ)) := φ.continuousOn_symm.comp Zc.continuousOn
    fun w hw => htar w (mem_ball_zero_iff.1 hw).le
  have Y1 := X1.conj h1.homeomorph
  have Y2 := X2.conj h2.homeomorph
  set W1 := h1.homeomorph '' V1 with hW1
  set W2 := h2.homeomorph '' V2 with hW2
  set A1 := h1.homeomorph '' K1 k with hA1
  set A2 := h2.homeomorph '' K2 k with hA2
  set B1 := h1.homeomorph '' O1 k with hB1
  set C1 := h1.homeomorph '' K1 (k + 1) with hC1
  set C2 := h2.homeomorph '' K2 (k + 1) with hC2
  have W1o : IsOpen W1 := Y1.isOpen_total
  have W2o : IsOpen W2 := Y2.isOpen_total
  have C1c : IsClosed C1 := Y1.closed _
  have C2c : IsClosed C2 := Y2.closed _
  have C1W : C1 ⊆ W1 := Y1.inside _
  have C2W : C2 ⊆ W2 := Y2.inside _
  have S1 : IsSink W1 C1 := Y1.sink _
  have S2 : IsSink W2 C2 := Y2.sink _
  have A1B : A1 ⊆ B1 := Y1.sub k
  have B1C : B1 ⊆ C1 := Y1.next k
  have A2C : A2 ⊆ C2 := (Y2.sub k).trans (Y2.next k)
  have margin : ∀ (O Cl : Set M), IsOpen O → IsClosed Cl → Cl ⊆ O →
      ∃ μ > 0, ∀ w ∈ closedBall (0 : Fin n → ℝ) (3 / 2 * ℓ), Θ w ∈ Cl →
        ∀ w', dist w' w ≤ μ → ‖w'‖ < 2 * ℓ ∧ Θ w' ∈ O := by
    intro O Cl hO hCl hsub
    have sub : closedBall (0 : Fin n → ℝ) (3 / 2 * ℓ) ⊆ ball 0 (2 * ℓ) :=
      closedBall_subset_ball (by linarith)
    have Kc : IsCompact (closedBall (0 : Fin n → ℝ) (3 / 2 * ℓ) ∩ Θ ⁻¹' Cl) :=
      (isCompact_closedBall _ _).of_isClosed_subset
        ((Θc.mono sub).preimage_isClosed_of_isClosed isClosed_closedBall hCl) inter_subset_left
    have Uo : IsOpen (ball (0 : Fin n → ℝ) (2 * ℓ) ∩ Θ ⁻¹' O) :=
      Θc.isOpen_inter_preimage isOpen_ball hO
    obtain ⟨μ, μ0, h⟩ := Kc.exists_thickening_subset_open Uo
      fun w hw => ⟨sub hw.1, hsub hw.2⟩
    refine ⟨μ / 2, half_pos μ0, fun w hw hwC w' hd => ?_⟩
    have := h (mem_thickening_iff.2 ⟨w, ⟨hw, hwC⟩, hd.trans_lt (half_lt_self μ0)⟩)
    exact ⟨mem_ball_zero_iff.1 this.1, this.2⟩
  obtain ⟨μ1, μ10, hμ1⟩ := margin B1 A1 (Y1.isOpen k) (Y1.closed k) A1B
  obtain ⟨M0, hM0⟩ : ∃ M0 : ℕ, 0 < M0 ∧ ℓ / (4 * M0) < μ1 := by
    have lim : Tendsto (fun k : ℕ => ℓ / 4 * (k : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using tendsto_inv_atTop_nhds_zero_nat.const_mul (ℓ / 4)
    obtain ⟨k, hk⟩ := ((eventually_gt_atTop 0).and (lim.eventually_lt_const μ10)).exists
    refine ⟨k, hk.1, lt_of_eq_of_lt ?_ hk.2⟩
    ring
  obtain ⟨M00, δμ⟩ := hM0
  have M0' : (1 : ℝ) ≤ M0 := by exact_mod_cast M00
  set δ := ℓ / (4 * M0) with hδ
  have δ0 : 0 < δ := div_pos ℓ0 (by positivity)
  have ℓδ : ℓ = δ * (4 * M0) := by
    rw [hδ, div_mul_cancel₀]
    positivity
  have δℓ : δ ≤ ℓ / 4 := by
    rw [ℓδ]
    have := mul_le_mul_of_nonneg_left M0' δ0.le
    linarith
  set B := 4 * M0 + 2 with hB
  have R2 : ∀ w : Fin n → ℝ, ‖w‖ ≤ 2 * ℓ → o + L.symm w ∈ φ.target := htar
  obtain ⟨k1, k1𝔪, k1fix, hk1⟩ := engulf_grid (E := E) (M := M) h𝔐 hnE (by omega) W1 C1 W1o C1c
    C1W S1 x0 o L (δ := δ) (R := 2 * ℓ) B R2 (n - 3) (by omega) 0
  obtain ⟨k2, k2𝔪, k2fix, hk2⟩ := engulf_grid (E := E) (M := M) h𝔐 hnE (by omega) W2 C2 W2o C2c
    C2W S2 x0 o L (δ := δ) (R := 2 * ℓ) B R2 2 (by omega) (-(1 / 2))
  have cellbound : ∀ x : ℝ, |x| ≤ ℓ + δ → ∀ z : ℤ, |(z : ℝ) - x / δ| ≤ 1 →
      z ∈ Finset.Icc (-(B : ℤ)) B := by
    intro x hx z hz
    have h1' : |x / δ| ≤ 4 * M0 + 1 := by
      rw [abs_div, abs_of_pos δ0, div_le_iff₀ δ0]
      refine hx.trans (le_of_eq ?_)
      rw [ℓδ]
      ring
    have h2' : |(z : ℝ)| ≤ 4 * M0 + 2 := by
      have := abs_add_le ((z : ℝ) - x / δ) (x / δ)
      rw [sub_add_cancel] at this
      linarith
    have h3' : |z| ≤ (B : ℤ) := by
      rw [hB]
      exact_mod_cast h2'
    exact Finset.mem_Icc.2 (abs_le.1 h3')
  have vbound : ∀ x : ℝ, |x| ≤ ℓ + δ → ∀ y : ℝ, |y - x| ≤ δ → |y| ≤ 2 * ℓ := by
    intro x hx y hy
    have := abs_add_le (y - x) x
    rw [sub_add_cancel] at this
    linarith
  have Xsk : ∀ w : Fin n → ℝ, ‖w‖ ≤ ℓ + δ → ∀ I : Finset (Fin n), I.card = 3 →
      (∀ i ∈ I, ∃ z : ℤ, w i = δ * z) → Θ w ∈ k1.homeomorph '' W1 := by
    intro w hw I hI hint
    have wi : ∀ i, |w i| ≤ ℓ + δ := fun i => (norm_le_pi_norm w i).trans hw
    set c : Fin n → ℤ := fun i => ⌊w i / δ⌋ with hc
    have fl : ∀ i, δ * c i ≤ w i ∧ w i ≤ δ * (c i + 1) := by
      intro i
      have h1' := Int.floor_le (w i / δ)
      have h2' := (Int.lt_floor_add_one (w i / δ)).le
      rw [le_div_iff₀ δ0] at h1'
      rw [div_le_iff₀ δ0] at h2'
      exact ⟨(mul_comm _ _).trans_le h1', h2'.trans_eq (mul_comm _ _)⟩
    have exact : ∀ i ∈ I, w i = δ * c i := by
      intro i hi
      obtain ⟨z, hz⟩ := hint i hi
      have : c i = z := by
        simp only [hc, hz, mul_div_cancel_left₀ _ δ0.ne', Int.floor_intCast]
      rw [this, hz]
    refine hk1 c Iᶜ (fun i => cellbound _ (wi i) _ ?_) (by
      rw [Finset.card_compl, Fintype.card_fin, hI]) (fun v hv => ?_) w fun i => ?_
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 (Int.floor_le _))]
      linarith [Int.lt_floor_add_one (w i / δ)]
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      rw [Real.norm_eq_abs]
      refine vbound _ (wi i) _ ?_
      have h := hv i
      simp only [add_zero] at h
      have f := fl i
      split at h
      · rw [Finset.mem_insert, Finset.mem_singleton] at h
        rcases h with h | h <;> rw [h, abs_le] <;> constructor <;> linarith
      · rw [Finset.mem_singleton] at h
        rw [h, abs_le]
        constructor <;> linarith
    · simp only [add_zero]
      split
      · rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, segment_eq_Icc (by
          have := fl i
          linarith)]
        exact fl i
      · rename_i hi
        rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff]
        exact exact i (by simpa using hi)
  have Ysk : ∀ w : Fin n → ℝ, ‖w‖ ≤ ℓ + δ → ∀ I : Finset (Fin n), I.card = n - 2 →
      (∀ i ∈ I, ∃ z : ℤ, w i = δ * (z + 1 / 2)) → Θ w ∈ k2.homeomorph '' W2 := by
    intro w hw I hI hint
    have wi : ∀ i, |w i| ≤ ℓ + δ := fun i => (norm_le_pi_norm w i).trans hw
    set c : Fin n → ℤ := fun i => if i ∈ I then ⌊w i / δ⌋ + 1 else ⌊w i / δ + 1 / 2⌋ with hc
    have exact : ∀ i ∈ I, w i = δ * (c i + -(1 / 2)) := by
      intro i hi
      obtain ⟨z, hz⟩ := hint i hi
      have h1' : ⌊w i / δ⌋ = z := by
        rw [hz, mul_div_cancel_left₀ _ δ0.ne', Int.floor_intCast_add]
        norm_num
      simp only [hc, ite_eq_left hi, h1']
      rw [hz]
      push_cast
      ring
    have fl : ∀ i ∉ I, δ * (c i + -(1 / 2)) ≤ w i ∧ w i ≤ δ * (c i + -(1 / 2) + 1) := by
      intro i hi
      simp only [hc, ite_eq_right hi]
      have h1' := Int.floor_le (w i / δ + 1 / 2)
      have h2' := (Int.lt_floor_add_one (w i / δ + 1 / 2)).le
      have e1 : w i = δ * (w i / δ) := (mul_div_cancel₀ _ δ0.ne').symm
      constructor
      · conv_rhs => rw [e1]
        exact mul_le_mul_of_nonneg_left (by linarith) δ0.le
      · conv_lhs => rw [e1]
        exact mul_le_mul_of_nonneg_left (by linarith) δ0.le
    have near : ∀ i, |w i - δ * (c i + -(1 / 2))| ≤ δ := by
      intro i
      by_cases hi : i ∈ I
      · rw [← exact i hi, sub_self, abs_zero]
        exact δ0.le
      · have f := fl i hi
        rw [abs_le]
        constructor <;> linarith
    refine hk2 c Iᶜ (fun i => cellbound _ (wi i) _ ?_) (by
      rw [Finset.card_compl, Fintype.card_fin, hI]
      omega) (fun v hv => ?_) w fun i => ?_
    · have h1' := near i
      have e1 : w i = δ * (w i / δ) := (mul_div_cancel₀ _ δ0.ne').symm
      rw [e1, ← mul_sub, abs_mul, abs_of_pos δ0] at h1'
      have h2' : |w i / δ - (c i + -(1 / 2))| ≤ 1 :=
        le_of_mul_le_mul_left (h1'.trans_eq (mul_one δ).symm) δ0
      rw [abs_le] at h2' ⊢
      by_cases hi : i ∈ I
      · have h3' := exact i hi
        rw [e1] at h3'
        have h4' := mul_left_cancel₀ δ0.ne' h3'
        constructor <;> linarith
      · have h3' := Int.floor_le (w i / δ + 1 / 2)
        have h4' := Int.lt_floor_add_one (w i / δ + 1 / 2)
        have h5' : c i = ⌊w i / δ + 1 / 2⌋ := by simp only [hc, ite_eq_right hi]
        rw [h5']
        constructor <;> linarith
    · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
      rw [Real.norm_eq_abs]
      have h := hv i
      split at h
      · rename_i hi
        have hi' : i ∉ I := by simpa using hi
        have f := fl i hi'
        rw [Finset.mem_insert, Finset.mem_singleton] at h
        refine vbound _ (wi i) _ ?_
        rcases h with h | h <;> rw [h, abs_le] <;> constructor <;> linarith
      · rename_i hi
        have hi' : i ∈ I := by simpa using hi
        rw [Finset.mem_singleton] at h
        refine vbound _ (wi i) _ ?_
        rw [h, ← exact i hi', sub_self, abs_zero]
        exact δ0.le
    · split
      · rename_i hi
        have hi' : i ∉ I := by simpa using hi
        rw [Finset.coe_insert, Finset.coe_singleton, convexHull_pair, segment_eq_Icc (by
          have := fl i hi'
          linarith)]
        exact fl i hi'
      · rename_i hi
        rw [Finset.coe_singleton, convexHull_singleton, mem_singleton_iff]
        exact exact i (by simpa using hi)
  have Θsub : closedBall (0 : Fin n → ℝ) (ℓ + δ) ⊆ ball 0 (2 * ℓ) :=
    closedBall_subset_ball (by linarith)
  have nbhd : ∀ (O : Set M), IsOpen O → ∀ (m : ℕ) (g : ℝ → ℝ), Continuous g →
      (∀ w : Fin n → ℝ, ‖w‖ ≤ ℓ + δ → ∀ I : Finset (Fin n), I.card = m →
        (∀ i ∈ I, g (w i) = 0) → Θ w ∈ O) →
      ∃ μ > 0, ∀ w : Fin n → ℝ, ‖w‖ ≤ ℓ + δ → ∀ I : Finset (Fin n), I.card = m →
        (∀ i ∈ I, g (w i) = 0) → ∀ w', dist w' w ≤ μ → ‖w'‖ < 2 * ℓ ∧ Θ w' ∈ O := by
    intro O hO m g gc hsk
    set S := closedBall (0 : Fin n → ℝ) (ℓ + δ) ∩
      ⋃ I ∈ Finset.univ.powersetCard m, ⋂ i ∈ I, {w : Fin n → ℝ | g (w i) = 0} with hS
    have Sc : IsCompact S := by
      refine (isCompact_closedBall _ _).inter_right ?_
      refine (Finset.univ.powersetCard m).finite_toSet.isClosed_biUnion fun I _ => ?_
      exact isClosed_biInter fun i _ => isClosed_eq (gc.comp (continuous_apply i)) continuous_const
    have Uo : IsOpen (ball (0 : Fin n → ℝ) (2 * ℓ) ∩ Θ ⁻¹' O) :=
      Θc.isOpen_inter_preimage isOpen_ball hO
    have SU : S ⊆ ball (0 : Fin n → ℝ) (2 * ℓ) ∩ Θ ⁻¹' O := by
      rintro w ⟨hw, hI⟩
      obtain ⟨I, hI, hz⟩ := mem_iUnion₂.1 hI
      refine ⟨Θsub hw, hsk w (mem_closedBall_zero_iff.1 hw) I (Finset.mem_powersetCard.1 hI).2
        fun i hi => ?_⟩
      exact mem_iInter₂.1 hz i hi
    obtain ⟨μ, μ0, h⟩ := Sc.exists_thickening_subset_open Uo SU
    refine ⟨μ / 2, half_pos μ0, fun w hw I hI hz w' hd => ?_⟩
    have wS : w ∈ S := ⟨mem_closedBall_zero_iff.2 hw, mem_iUnion₂.2
      ⟨I, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, hI⟩, mem_iInter₂.2 hz⟩⟩
    have := h (mem_thickening_iff.2 ⟨w, wS, hd.trans_lt (half_lt_self μ0)⟩)
    exact ⟨mem_ball_zero_iff.1 this.1, this.2⟩
  have intsin : ∀ y : ℝ, Real.sin (Real.pi * y / δ) = 0 ↔ ∃ z : ℤ, y = δ * z := by
    intro y
    rw [Real.sin_eq_zero_iff]
    refine exists_congr fun z => ?_
    rw [eq_div_iff δ0.ne']
    constructor
    · intro h
      refine mul_left_cancel₀ Real.pi_ne_zero ?_
      rw [← h]
      ring
    · intro h
      rw [h]
      ring
  have halfcos : ∀ y : ℝ, Real.cos (Real.pi * y / δ) = 0 ↔ ∃ z : ℤ, y = δ * (z + 1 / 2) := by
    intro y
    rw [Real.cos_eq_zero_iff]
    refine exists_congr fun z => ?_
    rw [div_eq_iff δ0.ne']
    constructor
    · intro h
      refine mul_left_cancel₀ Real.pi_ne_zero ?_
      rw [h]
      ring
    · intro h
      rw [h]
      ring
  obtain ⟨μ3, μ30, hμ3⟩ := nbhd (k1.homeomorph '' W1) (k1.homeomorph.isOpenMap _ W1o) 3
    (fun y => Real.sin (Real.pi * y / δ))
    (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const _))
    fun w hw I hI hz => Xsk w hw I hI fun i hi => (intsin _).1 (hz i hi)
  obtain ⟨μ4, μ40, hμ4⟩ := nbhd (k2.homeomorph '' W2) (k2.homeomorph.isOpenMap _ W2o) (n - 2)
    (fun y => Real.cos (Real.pi * y / δ))
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const _))
    fun w hw I hI hz => Ysk w hw I hI fun i hi => (halfcos _).1 (hz i hi)
  obtain ⟨η, η0, η1, η3, η4⟩ : ∃ η > 0, η < 1 / 4 ∧ η * δ ≤ μ3 ∧ η * δ ≤ μ4 := by
    refine ⟨min (1 / 8) (min (μ3 / δ) (μ4 / δ)), lt_min (by norm_num)
      (lt_min (div_pos μ30 δ0) (div_pos μ40 δ0)), (min_le_left _ _).trans_lt (by norm_num), ?_, ?_⟩
    · rw [← le_div_iff₀ δ0]
      exact (min_le_right _ _).trans (min_le_left _ _)
    · rw [← le_div_iff₀ δ0]
      exact (min_le_right _ _).trans (min_le_right _ _)
  let χ : ContDiffBump (0 : Fin n → ℝ) := ⟨ℓ, 3 / 2 * ℓ, ℓ0, by linarith⟩
  let κ : ContDiffBump (0 : ℝ) := ⟨ℓ, 3 / 2 * ℓ, ℓ0, by linarith⟩
  have χ1 : ∀ w : Fin n → ℝ, ‖w‖ ≤ ℓ → χ w = 1 := fun w hw =>
    χ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hw)
  have κ1 : ∀ y : ℝ, |y| ≤ ℓ → κ y = 1 := fun y hy =>
    κ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hy)
  have ρ1s : ContDiff ℝ ∞ fun y : ℝ => κ y * Real.sin (2 * Real.pi * y / δ) :=
    κ.contDiff.mul (Real.contDiff_sin.comp ((contDiff_const.mul contDiff_id).div_const _))
  obtain ⟨Φ1⟩ := nonempty_directionalFlow ρ1s κ.hasCompactSupport.mul_right (1 : ℝ)
  have ℓK : ℓ = δ * ((8 * M0 : ℕ) : ℤ) / 2 := by
    rw [ℓδ]
    push_cast
    ring
  obtain ⟨T, hT⟩ := exists_line_push δ0 ((8 * M0 : ℕ) : ℤ) ℓK κ1 Φ1 η0 η1
  set Wc : E → (Fin n → ℝ) := fun z => L (z - o) with hWc
  have WZ : ∀ w, Wc (o + L.symm w) = w := fun w => by
    simp only [hWc, add_sub_cancel_left, L.apply_symm_apply]
  have ZW : ∀ z, o + L.symm (Wc z) = z := fun z => by
    simp only [hWc, L.symm_apply_apply, add_sub_cancel]
  have Wcs : ContDiff ℝ ∞ Wc := L.contDiff.comp (contDiff_id.sub contDiff_const)
  set ρ : Fin n → E → ℝ := fun i z => χ (Wc z) * Real.sin (2 * Real.pi * Wc z i / δ) with hρ
  have ρs : ∀ i, ContDiff ℝ ∞ (ρ i) := fun i =>
    (χ.contDiff.comp Wcs).mul (Real.contDiff_sin.comp
      ((contDiff_const.mul (contDiff_pi.1 Wcs i)).div_const _))
  have ρsub : ∀ i, tsupport (ρ i) ⊆ (fun w => o + L.symm w) '' closedBall 0 (3 / 2 * ℓ) := by
    intro i
    refine closure_minimal (fun z hz => ⟨Wc z, ?_, ZW z⟩)
      ((isCompact_closedBall _ _).image Zc).isClosed
    have h : χ (Wc z) ≠ 0 := left_ne_zero_of_mul hz
    have h' : Wc z ∈ support χ := h
    rw [χ.support_eq] at h'
    exact ball_subset_closedBall h'
  have ρc : ∀ i, HasCompactSupport (ρ i) := fun i =>
    ((isCompact_closedBall _ _).image Zc).of_isClosed_subset (isClosed_tsupport _) (ρsub i)
  have ρt : ∀ i, tsupport (ρ i) ⊆ φ.target := fun i z hz => by
    obtain ⟨w, hw, rfl⟩ := ρsub i hz
    exact htar w ((mem_closedBall_zero_iff.1 hw).trans (by linarith))
  set ev : Fin n → E := fun i => L.symm (Pi.single i 1) with hev
  have Φex : ∀ i, Nonempty (DirectionalFlow (ρ i) (ev i)) := fun i =>
    nonempty_directionalFlow (ρs i) (ρc i) (ev i)
  obtain ⟨Φ⟩ : Nonempty (∀ i, DirectionalFlow (ρ i) (ev i)) :=
    ⟨fun i => Classical.choice (Φex i)⟩
  have coord : ∀ (i : Fin n) (w : Fin n → ℝ) (t : ℝ), ∃ g : ℝ,
      (Φ i).map (o + L.symm w) t = o + L.symm (update w i g) ∧ SameHalfCells δ (w i) g ∧
        (‖w‖ ≤ ℓ → g = Φ1.map (w i) t) := by
    intro i w
    set z := o + L.symm w with hz
    set g : ℝ → ℝ := fun t => Wc ((Φ i).map z t) i with hg
    have line : ∀ t, Wc ((Φ i).map z t) = update w i (g t) := by
      intro t
      have key : ∀ s, HasDerivAt (fun s => Wc ((Φ i).map z s) -
          (Wc ((Φ i).map z s) i - w i) • (Pi.single i 1 : Fin n → ℝ)) 0 s := by
        intro s
        have h1' : HasDerivAt (fun s => Wc ((Φ i).map z s)) (L (ρ i ((Φ i).map z s) • ev i)) s :=
          L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s (((Φ i).deriv z s).sub_const o)
        rw [map_smul, show L (ev i) = Pi.single i 1 from L.apply_symm_apply _] at h1'
        have h2' := (hasDerivAt_pi.1 h1' i).sub_const (w i)
        have h3' := h1'.sub (h2'.smul_const (Pi.single i 1 : Fin n → ℝ))
        simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, sub_self] at h3'
        exact h3'
      have const := is_const_of_deriv_eq_zero (fun s => (key s).differentiableAt)
        (fun s => (key s).deriv) t 0
      simp only [(Φ i).zero] at const
      rw [show Wc z = w from WZ w, sub_self, zero_smul, sub_zero] at const
      funext j
      have h := congrFun const j
      by_cases hj : j = i
      · subst hj
        rw [update_self]
      · rw [update_of_ne hj]
        rwa [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero, sub_zero] at h
    have gd : ∀ t, HasDerivAt g (ρ i ((Φ i).map z t)) t := by
      intro t
      have h1' : HasDerivAt (fun s => Wc ((Φ i).map z s)) (L (ρ i ((Φ i).map z t) • ev i)) t :=
        L.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t (((Φ i).deriv z t).sub_const o)
      rw [map_smul, show L (ev i) = Pi.single i 1 from L.apply_symm_apply _] at h1'
      have h2' := hasDerivAt_pi.1 h1' i
      simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h2'
      exact h2'
    have gc : Continuous g := continuous_iff_continuousAt.2 fun t => (gd t).continuousAt
    have g0 : g 0 = w i := by
      simp only [hg, (Φ i).zero]
      rw [show Wc z = w from WZ w]
    have stat : ∀ t (k : ℤ), g t = δ * k / 2 → ∀ s, g s = δ * k / 2 := by
      intro t k h s
      have zero : ρ i ((Φ i).map z t) = 0 := by
        have : Wc ((Φ i).map z t) i = δ * k / 2 := h
        simp only [hρ, this, sin_grid_eq_zero δ0.ne', mul_zero]
      have h1' := (Φ i).map_add z t (s - t)
      rw [(Φ i).map_of_zero zero, show t + (s - t) = s by ring] at h1'
      change Wc ((Φ i).map z s) i = _
      rw [← h1']
      exact h
    have same : ∀ t, SameHalfCells δ (w i) (g t) := fun t =>
      g0 ▸ sameHalfCells_of_stationary gc stat t
    intro t
    refine ⟨g t, ?_, same t, fun hw => ?_⟩
    · rw [← line t, ZW]
    have inbox : ∀ s, ‖update w i (g s)‖ ≤ ℓ := by
      intro s
      refine (pi_norm_le_iff_of_nonneg ℓ0.le).2 fun j => ?_
      rw [Real.norm_eq_abs]
      by_cases hj : j = i
      · subst hj
        rw [update_self, ℓK]
        exact (same s).abs_le (ℓK ▸ (norm_le_pi_norm w j).trans hw)
      · rw [update_of_ne hj]
        exact (norm_le_pi_norm w j).trans hw
    have ode : ∀ s, HasDerivAt g
        ((κ (g s) * Real.sin (2 * Real.pi * g s / δ)) • (1 : ℝ)) s := by
      intro s
      refine (gd s).congr_deriv ?_
      have gs : |g s| ≤ ℓ := by
        have := (norm_le_pi_norm (update w i (g s)) i).trans (inbox s)
        rwa [update_self] at this
      simp only [hρ, line s, update_self, χ1 _ (inbox s), κ1 _ gs, smul_eq_mul, mul_one]
    have := Φ1.unique g ode t
    rwa [g0] at this
  have Fex : ∀ i, ∃ F : Motion 𝓘(ℝ, E) M, 𝔐 F ∧
      (∀ x ∈ φ.source, F.homeomorph.symm x = φ.symm ((Φ i).map (φ x) (-T))) ∧
      ∀ x, (x ∈ φ.source → ρ i (φ x) = 0) → ∀ t, F.toFun t x = x := by
    intro i
    obtain ⟨F, h1', -, h2', h3'⟩ := exists_chart_motion x0 (Φ i) (ρc i) (ρt i) T
    exact ⟨F, h𝔐.chart x0 (ρ i) (ev i) (Φ i) (ρc i) (ρt i) T F h1', h2', h3'⟩
  choose F F𝔪 Fsymm Ffix using Fex
  have stretch : ∀ I : Finset (Fin n), ∃ s : Motion 𝓘(ℝ, E) M, 𝔐 s ∧
      (∀ x, (x ∈ φ.source → χ (Wc (φ x)) = 0) → s.homeomorph x = x) ∧
      ∀ w : Fin n → ℝ, ‖w‖ ≤ 2 * ℓ → ∃ w' : Fin n → ℝ, s.homeomorph.symm (Θ w) = Θ w' ∧
        ‖w'‖ ≤ 2 * ℓ ∧ (∀ i, SameHalfCells δ (w i) (w' i)) ∧
        (‖w‖ ≤ ℓ → ∀ i, w' i = if i ∈ I then Φ1.map (w i) (-T) else w i) := by
    intro I
    induction I using Finset.induction with
    | empty =>
      exact ⟨Motion.refl, h𝔐.refl, fun _ _ => rfl, fun w hw => ⟨w, rfl, hw,
        fun _ => SameHalfCells.refl _ _, fun _ i => by simp⟩⟩
    | insert i I hi ih =>
      obtain ⟨s, s𝔪, sfix, sc⟩ := ih
      refine ⟨(F i).trans s, h𝔐.trans _ _ (F𝔪 i) s𝔪, fun x hx => ?_, fun w hw => ?_⟩
      · have h1' : (F i).homeomorph x = x := Ffix i x (fun hxs => by
          simp only [hρ, hx hxs, zero_mul]) 1
        change s.homeomorph ((F i).homeomorph x) = x
        rw [h1']
        exact sfix x hx
      obtain ⟨w1, e1, n1, same1, val1⟩ := sc w hw
      obtain ⟨g, eg, sameg, valg⟩ := coord i w1 (-T)
      have src : Θ w1 ∈ φ.source := φ.map_target (htar w1 n1)
      have same2 : ∀ j, SameHalfCells δ (w j) (update w1 i g j) := by
        intro j
        by_cases hj : j = i
        · subst hj
          rw [update_self]
          exact (same1 j).trans sameg
        · rw [update_of_ne hj]
          exact same1 j
      have twoℓ : 2 * ℓ = δ * ((16 * M0 : ℕ) : ℤ) / 2 := by
        rw [ℓδ]
        push_cast
        ring
      refine ⟨update w1 i g, ?_, ?_, same2, fun hwℓ j => ?_⟩
      · change (F i).homeomorph.symm (s.homeomorph.symm (Θ w)) = _
        rw [e1, Fsymm i _ src]
        change φ.symm ((Φ i).map (φ (φ.symm (o + L.symm w1))) (-T)) = φ.symm (o + L.symm _)
        rw [φ.right_inv (htar w1 n1), eg]
      · refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => ?_
        rw [Real.norm_eq_abs, twoℓ]
        exact (same2 j).abs_le (twoℓ ▸ (norm_le_pi_norm w j).trans hw)
      have w1ℓ : ‖w1‖ ≤ ℓ := by
        refine (pi_norm_le_iff_of_nonneg ℓ0.le).2 fun k => ?_
        rw [Real.norm_eq_abs, ℓK]
        exact (same1 k).abs_le (ℓK ▸ (norm_le_pi_norm w k).trans hwℓ)
      by_cases hj : j = i
      · subst hj
        rw [update_self, ite_eq_left (Finset.mem_insert_self _ _), valg w1ℓ, val1 hwℓ j,
          ite_eq_right hi]
      · rw [update_of_ne hj, val1 hwℓ j]
        simp only [Finset.mem_insert, hj, false_or]
  obtain ⟨s, s𝔪, sfix, sc⟩ := stretch Finset.univ
  refine ⟨(h1.trans k1).trans s, h2.trans k2, h𝔐.trans _ _ (h𝔐.trans _ _ h1𝔪 k1𝔪) s𝔪,
    h𝔐.trans _ _ h2𝔪 k2𝔪, ?_⟩
  have img1 : ((h1.trans k1).trans s).homeomorph '' V1 =
      s.homeomorph '' (k1.homeomorph '' W1) := by
    rw [Motion.image_trans, Motion.image_trans]
  have img2 : (h2.trans k2).homeomorph '' V2 = k2.homeomorph '' W2 := by
    rw [Motion.image_trans]
  rw [img1, img2]
  have viaS : ∀ x, s.homeomorph.symm x ∈ k1.homeomorph '' W1 →
      x ∈ s.homeomorph '' (k1.homeomorph '' W1) := fun x hx =>
    ⟨_, hx, s.homeomorph.apply_symm_apply x⟩
  have k1C : ∀ x ∈ C1, x ∈ k1.homeomorph '' W1 := fun x hx =>
    ⟨x, C1W hx, k1fix.homeomorph_apply hx⟩
  have k2C : ∀ x ∈ C2, x ∈ k2.homeomorph '' W2 := fun x hx =>
    ⟨x, C2W hx, k2fix.homeomorph_apply hx⟩
  rintro x (hx | ⟨w, hw, rfl⟩)
  · rcases hY hx with hx | hx
    swap
    · exact Or.inr (k2C x (A2C hx))
    left
    refine viaS x ?_
    have xC1 : x ∈ C1 := B1C (A1B hx)
    by_cases hbox : x ∈ Θ '' closedBall 0 (3 / 2 * ℓ)
    swap
    · have fix : s.homeomorph x = x := by
        refine sfix x fun hxs => ?_
        have : Wc (φ x) ∉ support χ := by
          rw [χ.support_eq]
          intro h
          refine hbox ⟨Wc (φ x), ball_subset_closedBall h, ?_⟩
          change φ.symm (o + L.symm (Wc (φ x))) = x
          rw [ZW, φ.left_inv hxs]
        exact notMem_support.1 this
      rw [s.homeomorph.symm_apply_eq.2 fix.symm]
      exact k1C x xC1
    obtain ⟨w, hw, rfl⟩ := hbox
    have wn := mem_closedBall_zero_iff.1 hw
    obtain ⟨w', ew, n', same, -⟩ := sc w (wn.trans (by linarith))
    rw [ew]
    refine k1C _ ?_
    have close : dist w' w ≤ μ1 := by
      refine (dist_pi_le_iff μ10.le).2 fun i => ?_
      rw [dist_comm, Real.dist_eq]
      exact ((same i).dist_le δ0).trans (by linarith)
    exact B1C (hμ1 w hw hx w' close).2
  · have wn : ‖w‖ ≤ ℓ / 4 := mem_closedBall_zero_iff.1 hw
    have wℓ : ‖w‖ ≤ ℓ := wn.trans (by linarith)
    have wi : ∀ i, |w i / δ| ≤ M0 := by
      intro i
      rw [abs_div, abs_of_pos δ0, div_le_iff₀ δ0]
      refine ((norm_le_pi_norm w i).trans wn).trans (le_of_eq ?_)
      rw [ℓδ]
      ring
    set low := Finset.univ.filter fun i => |w i / δ - round (w i / δ)| ≤ 1 / 2 - η with hlow
    by_cases h3' : 3 ≤ low.card
    · left
      refine viaS _ ?_
      obtain ⟨I, Isub, Icard⟩ := Finset.exists_subset_card_eq h3'
      obtain ⟨w', ew, n', same, val⟩ := sc w (wℓ.trans (by linarith))
      rw [ew]
      have w'ℓ : ‖w'‖ ≤ ℓ := by
        refine (pi_norm_le_iff_of_nonneg ℓ0.le).2 fun k => ?_
        rw [Real.norm_eq_abs, ℓK]
        exact (same k).abs_le (ℓK ▸ (norm_le_pi_norm w k).trans wℓ)
      set w'' : Fin n → ℝ := fun i => if i ∈ I then δ * round (w' i / δ) else w' i with hw''
      have w''n : ‖w''‖ ≤ ℓ + δ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
        rw [Real.norm_eq_abs]
        have h4 : |w' i| ≤ ℓ := (norm_le_pi_norm w' i).trans w'ℓ
        simp only [hw'']
        split
        swap
        · exact h4.trans (by linarith)
        have h5 := abs_sub_round (w' i / δ)
        have h6 : |δ * round (w' i / δ) - w' i| ≤ δ := by
          have e1 : w' i = δ * (w' i / δ) := (mul_div_cancel₀ _ δ0.ne').symm
          conv_lhs => arg 1; arg 2; rw [e1]
          rw [← mul_sub, abs_mul, abs_of_pos δ0, abs_sub_comm]
          exact mul_le_of_le_one_right δ0.le (h5.trans (by norm_num))
        have := abs_add_le (δ * round (w' i / δ) - w' i) (w' i)
        rw [sub_add_cancel] at this
        linarith
      have close : dist w' w'' ≤ μ3 := by
        refine (dist_pi_le_iff μ30.le).2 fun i => ?_
        simp only [hw'']
        split
        swap
        · rw [dist_self]
          exact μ30.le
        rename_i hi
        have h4 := (Finset.mem_filter.1 (Isub hi)).2
        have h5 := hT (w i) ((norm_le_pi_norm w i).trans wℓ) h4
        have e2 : w' i = Φ1.map (w i) (-T) := by
          rw [val wℓ i, ite_eq_left (Finset.mem_univ _)]
        rw [← e2] at h5
        have e1 : w' i = δ * (w' i / δ) := (mul_div_cancel₀ _ δ0.ne').symm
        rw [Real.dist_eq]
        conv_lhs => arg 1; arg 1; rw [e1]
        rw [← mul_sub, abs_mul, abs_of_pos δ0]
        refine le_trans ?_ η3
        rw [mul_comm η]
        exact mul_le_mul_of_nonneg_left h5.le δ0.le
      refine (hμ3 w'' w''n I Icard (fun i hi => ?_) w' close).2
      refine (intsin _).2 ⟨round (w' i / δ), ?_⟩
      simp only [hw'', ite_eq_left hi]
    · right
      have card : n - 2 ≤ lowᶜ.card := by
        rw [Finset.card_compl, Fintype.card_fin]
        omega
      obtain ⟨I, Isub, Icard⟩ := Finset.exists_subset_card_eq card
      set w'' : Fin n → ℝ := fun i => if i ∈ I then δ * (⌊w i / δ⌋ + 1 / 2) else w i with hw''
      have w''n : ‖w''‖ ≤ ℓ + δ := by
        refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
        rw [Real.norm_eq_abs]
        have h4 : |w i| ≤ ℓ := (norm_le_pi_norm w i).trans wℓ
        simp only [hw'']
        split
        swap
        · exact h4.trans (by linarith)
        have h6 : |δ * (⌊w i / δ⌋ + 1 / 2) - w i| ≤ δ := by
          have e1 : w i = δ * (w i / δ) := (mul_div_cancel₀ _ δ0.ne').symm
          conv_lhs => arg 1; arg 2; rw [e1]
          rw [← mul_sub, abs_mul, abs_of_pos δ0]
          refine mul_le_of_le_one_right δ0.le (abs_le.2 ?_)
          have := Int.floor_le (w i / δ)
          have := Int.lt_floor_add_one (w i / δ)
          constructor <;> linarith
        have := abs_add_le (δ * (⌊w i / δ⌋ + 1 / 2) - w i) (w i)
        rw [sub_add_cancel] at this
        linarith
      have close : dist w w'' ≤ μ4 := by
        refine (dist_pi_le_iff μ40.le).2 fun i => ?_
        simp only [hw'']
        split
        swap
        · rw [dist_self]
          exact μ40.le
        rename_i hi
        have h4 : 1 / 2 - η < |w i / δ - round (w i / δ)| := by
          have h5 := Finset.mem_compl.1 (Isub hi)
          rw [hlow, Finset.mem_filter] at h5
          exact not_le.1 fun h => h5 ⟨Finset.mem_univ _, h⟩
        rw [abs_sub_round_eq_min, lt_min_iff] at h4
        have h6 : |w i / δ - (⌊w i / δ⌋ + 1 / 2)| ≤ η := by
          rw [abs_le]
          have e3 := Int.floor_add_fract (w i / δ)
          constructor <;> linarith [h4.1, h4.2]
        have e1 : w i = δ * (w i / δ) := (mul_div_cancel₀ _ δ0.ne').symm
        rw [Real.dist_eq]
        conv_lhs => arg 1; arg 1; rw [e1]
        rw [← mul_sub, abs_mul, abs_of_pos δ0]
        refine le_trans ?_ η4
        rw [mul_comm η]
        exact mul_le_mul_of_nonneg_left h6 δ0.le
      refine (hμ4 w'' w''n I Icard (fun i hi => ?_) w close).2
      refine (halfcos _).2 ⟨⌊w i / δ⌋, ?_⟩
      simp only [hw'', ite_eq_left hi]

theorem exists_motions_engulfing {𝔐 : Motion 𝓘(ℝ, E) M → Prop} (h𝔐 : IsMotionClass 𝔐)
    (hn : 5 ≤ finrank ℝ E) {V1 V2 : Set M} {K1 O1 K2 O2 : ℕ → Set M} (X1 : Exhaustion V1 K1 O1)
    (X2 : Exhaustion V2 K2 O2) {R : Set M} (hR : IsCompact R)
    (hcov : (interior R)ᶜ ⊆ K1 0 ∪ K2 0) :
    ∃ h1 h2 : Motion 𝓘(ℝ, E) M, 𝔐 h1 ∧ 𝔐 h2 ∧ h1.homeomorph '' V1 ∪ h2.homeomorph '' V2 = univ := by
  classical
  set n := finrank ℝ E with hnE
  set Y0 := (interior R)ᶜ with hY0
  let L : E ≃L[ℝ] (Fin n → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_fin_fun])
  have boxes : ∀ x : M, ∃ ℓ > 0, ∀ w : Fin n → ℝ, ‖w‖ ≤ 2 * ℓ →
      chartAt E x x + L.symm w ∈ (chartAt E x).target := by
    intro x
    have c : Continuous fun w : Fin n → ℝ => chartAt E x x + L.symm w :=
      continuous_const.add L.symm.continuous
    have h0 : (0 : Fin n → ℝ) ∈ (fun w => chartAt E x x + L.symm w) ⁻¹' (chartAt E x).target := by
      rw [mem_preimage, map_zero, add_zero]
      exact mem_chart_target E x
    obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 ((chartAt E x).open_target.preimage c) 0 h0
    refine ⟨r / 4, by positivity, fun w hw => hr (mem_ball_zero_iff.2 (hw.trans_lt (by linarith)))⟩
  choose ℓ ℓ0 hℓ using boxes
  set Box : M → Set M := fun x =>
    (fun w => (chartAt E x).symm (chartAt E x x + L.symm w)) '' closedBall 0 (ℓ x / 4) with hBox
  set Int_ : M → Set M := fun x => (chartAt E x).source ∩
    chartAt E x ⁻¹' ((fun z => L (z - chartAt E x x)) ⁻¹' ball 0 (ℓ x / 4)) with hInt
  have Io : ∀ x, IsOpen (Int_ x) := fun x => (chartAt E x).isOpen_inter_preimage
    (isOpen_ball.preimage (L.continuous.comp (continuous_id.sub continuous_const)))
  have xI : ∀ x, x ∈ Int_ x := fun x => by
    refine ⟨mem_chart_source E x, ?_⟩
    rw [mem_preimage, mem_preimage, sub_self, map_zero]
    exact mem_ball_self (by have := ℓ0 x; positivity)
  have IB : ∀ x, Int_ x ⊆ Box x := by
    intro x y hy
    refine ⟨L (chartAt E x y - chartAt E x x), ball_subset_closedBall hy.2, ?_⟩
    change (chartAt E x).symm (chartAt E x x + L.symm (L (chartAt E x y - chartAt E x x))) = y
    rw [L.symm_apply_apply, add_sub_cancel, (chartAt E x).left_inv hy.1]
  have Bc : ∀ x, IsCompact (Box x) := by
    intro x
    have r0 := ℓ0 x
    refine (isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt E x).continuousOn_symm.comp
        (continuous_const.add L.symm.continuous).continuousOn fun w hw => hℓ x w ?_)
    exact (mem_closedBall_zero_iff.1 hw).trans (by linarith)
  obtain ⟨t, -, ht⟩ := hR.elim_nhds_subcover Int_ fun x _ => (Io x).mem_nhds (xI x)
  have run : ∀ s : Finset M, ∃ h1 h2 : Motion 𝓘(ℝ, E) M, 𝔐 h1 ∧ 𝔐 h2 ∧
      Y0 ∪ (⋃ x ∈ s, Box x) ⊆ h1.homeomorph '' V1 ∪ h2.homeomorph '' V2 := by
    intro s
    induction s using Finset.induction with
    | empty =>
      refine ⟨Motion.refl, Motion.refl, h𝔐.refl, h𝔐.refl, ?_⟩
      rw [Motion.image_refl, Motion.image_refl]
      rintro x (hx | hx)
      · rcases hcov hx with hx | hx
        · exact Or.inl (X1.inside 0 hx)
        · exact Or.inr (X2.inside 0 hx)
      · simp at hx
    | insert x0 s _ ih =>
      obtain ⟨h1, h2, h1𝔪, h2𝔪, hcv⟩ := ih
      set Y := Y0 ∪ (⋃ x ∈ s, Box x) with hY
      have Z1 := X1.conj h1.homeomorph
      have Z2 := X2.conj h2.homeomorph
      set O : ℕ → Set M := fun k => h1.homeomorph '' O1 k ∪ h2.homeomorph '' O2 k with hO
      set K := (Y ∩ (h1.support ∪ h2.support)) ∪ (⋃ x ∈ s, Box x) with hK
      have Yc : IsClosed Y := IsClosed.union isOpen_interior.isClosed_compl
        (s.finite_toSet.isClosed_biUnion fun x _ => (Bc x).isClosed)
      have Kc : IsCompact K :=
        ((h1.isCompact_support.union h2.isCompact_support).inter_left Yc).union
          (s.isCompact_biUnion fun x _ => Bc x)
      have KY : K ⊆ Y := union_subset inter_subset_left subset_union_right
      have Oo : ∀ k, IsOpen (O k) := fun k => (Z1.isOpen k).union (Z2.isOpen k)
      have mono : Monotone O := fun i j hij => union_subset_union (Z1.mono hij) (Z2.mono hij)
      have KO : K ⊆ ⋃ k, O k := by
        intro y hy
        rcases hcv (KY hy) with h | h
        · obtain ⟨k, hk⟩ := mem_iUnion.1 (Z1.cover h)
          exact mem_iUnion.2 ⟨k, Or.inl hk⟩
        · obtain ⟨k, hk⟩ := mem_iUnion.1 (Z2.cover h)
          exact mem_iUnion.2 ⟨k, Or.inr hk⟩
      obtain ⟨k, hk⟩ := Kc.elim_directed_cover O Oo KO
        (fun i j => ⟨max i j, mono (le_max_left _ _), mono (le_max_right _ _)⟩)
      have up : ∀ {K' O' : ℕ → Set M} {V : Set M}, Exhaustion V K' O' →
          O' k ⊆ K' (k + 1) ∧ K' 0 ⊆ K' (k + 1) := fun X =>
        ⟨X.next k, (X.sub 0).trans ((X.mono (Nat.zero_le k)).trans (X.next k))⟩
      have YK : Y ⊆ h1.homeomorph '' K1 (k + 1) ∪ h2.homeomorph '' K2 (k + 1) := by
        intro y hy
        by_cases hyK : y ∈ K
        · rcases hk hyK with h | h
          · exact Or.inl (image_mono (up X1).1 h)
          · exact Or.inr (image_mono (up X2).1 h)
        have hsupp : y ∉ h1.support ∪ h2.support := fun h => hyK (Or.inl ⟨hy, h⟩)
        rw [mem_union, not_or] at hsupp
        have hy0 : y ∈ Y0 := by
          rcases hy with hy | hy
          · exact hy
          · exact absurd (Or.inr hy) hyK
        rcases hcov hy0 with h | h
        · exact Or.inl ⟨y, (up X1).2 h, h1.apply_of_notMem hsupp.1⟩
        · exact Or.inr ⟨y, (up X2).2 h, h2.apply_of_notMem hsupp.2⟩
      obtain ⟨h1', h2', a1, a2, h⟩ := engulf_cube (E := E) (M := M) h𝔐 hnE.symm hn x0
        (chartAt E x0 x0) L (ℓ0 x0) (hℓ x0) h1 h2 h1𝔪 h2𝔪 X1 X2 (k + 1) Y YK
      refine ⟨h1', h2', a1, a2, fun y hy => h ?_⟩
      rcases hy with hy | hy
      · exact Or.inl (Or.inl hy)
      rw [Finset.set_biUnion_insert] at hy
      rcases hy with hy | hy
      · exact Or.inr hy
      · exact Or.inl (Or.inr hy)
  obtain ⟨h1, h2, a1, a2, h⟩ := run t
  refine ⟨h1, h2, a1, a2, eq_univ_of_forall fun x => h ?_⟩
  by_cases hx : x ∈ R
  · obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (ht hx)
    exact Or.inr (mem_iUnion₂.2 ⟨y, hy, IB y hxy⟩)
  exact Or.inl fun h => hx (interior_subset h)

end Novikov.Engulfing
