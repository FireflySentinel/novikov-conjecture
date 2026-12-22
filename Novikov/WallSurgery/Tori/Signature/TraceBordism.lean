module

public import Novikov.WallSurgery.Tori.Signature.TraceSmooth

@[expose] public section

noncomputable section

open CategoryTheory Set Function Metric Topology Filter TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Tori.SurgeryTrace

open SmoothCobordism (closedModel)
open PontryaginDef

attribute [local instance] ClosedOrientedManifold.charts instHausdorffSheet instCompactSheet
  instSecondCountableSheet

namespace Trace

variable {m r q : ℕ} (T : Trace m r q) (A : Attach T)

theorem isLocalDiffeomorphAt_lower
    [ChartedSpace (Fin (m + 1 + 1) → ℝ) (↥(T.boundaryᶜ))]
    [IsManifold (closedModel (m + 1 + 1)) ∞ (↥(T.boundaryᶜ))]
    (interior : ∀ (b : Bool) (f : Cyl (T.sheet b).space → ↥(T.boundaryᶜ)),
      (∀ v ∈ T.piece b, (f v).1 = T.collapse b v) → ∀ p ∈ T.piece b,
        IsLocalDiffeomorphAt (closedModel (m + 1 + 1)) (closedModel (m + 1 + 1)) ∞ f p)
    (z : (T.edge A).space) {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) 1) :
    IsLocalDiffeomorphAt (closedModel (m + 1 + 1)) (closedModel (m + 1 + 1)) ∞ (T.lower A)
      (cylMk τ z) := by
  classical
  have := A.smooth
  change IsManifold (closedModel (m + 1)) ∞ A.target.space at this
  have := T.smooth_edge A
  change IsManifold (closedModel (m + 1)) ∞ (T.edge A).space at this
  have half (b : Bool) (x : (T.sheet b).space) {t : ℝ} (t0 : 0 < t) (t1 : t < 1) :
      (cylMk t x : Cyl (T.sheet b).space) ∈ T.piece b := ⟨t0, Or.inl t1⟩
  set lifted : ∀ b, Cyl (T.sheet b).space → ↥(T.boundaryᶜ) := fun b p =>
    if h : p ∈ T.piece b then ⟨T.collapse b p, T.collapse_notMem_boundary h⟩
    else ⟨T.collapse b (cylMk (1 / 2) (cylBase p)),
      T.collapse_notMem_boundary (half b _ one_half_pos one_half_lt_one)⟩ with hlifted
  have value (b : Bool) (v : Cyl (T.sheet b).space) (hv : v ∈ T.piece b) :
      (lifted b v).1 = T.collapse b v := by
    change (dite _ _ _ : ↥(T.boundaryᶜ)).1 = _
    rw [dite_eq_left hv]
  have good (b : Bool) := interior b (lifted b) (value b)
  have τ0 := hτ.1
  have τ1 := hτ.2
  have near (b : Type) [TopologicalSpace b] (p : Cyl b) (hp : cylHeight p ∈ Ioo (0 : ℝ) 1) :
      ∀ᶠ v in 𝓝 p, cylHeight v ∈ Ioo (0 : ℝ) 1 :=
    continuous_cylHeight.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hp)
  have conclude {b : Bool} (g : Cyl (T.sheet b).space → Cyl (T.edge A).space)
      (k : Cyl (T.sheet b).space → Cyl (T.sheet b).space) (p : Cyl (T.sheet b).space)
      (hg : IsLocalDiffeomorphAt (closedModel (m + 1 + 1)) (closedModel (m + 1 + 1)) ∞ g p)
      (hk : IsLocalDiffeomorphAt (closedModel (m + 1 + 1)) (closedModel (m + 1 + 1)) ∞ k p)
      (mem : k p ∈ T.piece b)
      (e : ∀ᶠ v in 𝓝 p, T.lower A (g v) = lifted b (k v)) (target : g p = cylMk τ z) :
      IsLocalDiffeomorphAt (closedModel (m + 1 + 1)) (closedModel (m + 1 + 1)) ∞ (T.lower A)
        (cylMk τ z) := by
    rw [← target]
    refine isLocalDiffeomorphAt_of_comp hg (isLocalDiffeomorphAt_congr
      (IsLocalDiffeomorphAt.comp (K := closedModel (m + 1 + 1)) (P := ↥(T.boundaryᶜ)) hk
        (good b _ mem)) e)
  rcases T.edge_cases A z with ⟨b, x, rfl⟩ | ⟨y, rfl⟩
  · set g : Cyl (T.sheet b).space → Cyl (T.edge A).space := fun p =>
      cylMk (0 + 1 * cylHeight p) (T.wall A b (cylBase p)) with hg
    set k : Cyl (T.sheet b).space → Cyl (T.sheet b).space := fun p =>
      cylMk (0 + 4⁻¹ * cylHeight p) (id (cylBase p)) with hk
    have kp : k (cylMk τ x) ∈ T.piece b := by
      change (cylMk (0 + 4⁻¹ * τ) x : Cyl (T.sheet b).space) ∈ T.piece b
      exact half b x (by linarith) (by linarith)
    refine conclude g k (cylMk τ x)
      (isLocalDiffeomorphAt_cylMap (T.isLocalDiffeomorphAt_wall A b x) 0 τ one_ne_zero)
      (isLocalDiffeomorphAt_cylMap ((Diffeomorph.refl _ (T.sheet b).space ∞).isLocalDiffeomorph x)
        0 τ (inv_ne_zero four_ne_zero)) kp ?_ ?_
    · filter_upwards [near _ (cylMk τ x) hτ] with v hv
      have eg : cylHeight (g v) = cylHeight v := by
        change 0 + 1 * cylHeight v = cylHeight v
        rw [zero_add, one_mul]
      have ek : cylHeight (k v) = cylHeight v / 4 := by
        change 0 + 4⁻¹ * cylHeight v = cylHeight v / 4
        rw [zero_add, inv_mul_eq_div]
      have mem : k v ∈ T.piece b := by
        have e : k v = cylMk (cylHeight v / 4) (cylBase v) := by
          rw [← ek]
          exact (cylMk_eta (k v)).symm
        rw [e]
        exact half b _ (by linarith [hv.1]) (by linarith [hv.2])
      refine Subtype.ext ?_
      rw [value b _ mem, T.lower_val A (eg.symm ▸ hv), T.collapse_of_le
        (by rw [ek]; linarith [hv.2]), ek]
      change T.collarMap A (T.wall A b (cylBase v), _) = T.pt b (cylBase v) (cylHeight v / 4)
      rw [T.collarMap_wall]
      change T.pt b (cylBase v) (cylHeight (g v) / 4) = _
      rw [eg]
    · change (cylMk (0 + 1 * τ) (T.wall A b x) : Cyl (T.edge A).space) = _
      rw [zero_add, one_mul]
  obtain ⟨b, u, hu, out | ⟨t, w, eu, w₁, w₂, -⟩⟩ := T.side_cases A y ⟨τ, τ0.le, τ1.le⟩
  all_goals
    set f : (T.sheet b).space → A.target.space := fun x =>
      if h : x ∈ boxComplement (T.sheet b) (T.box b) then A.map b ⟨x, h⟩ else y with hf
    have fv (v : boxComplement (T.sheet b) (T.box b)) : f v.1 = A.map b v := dite_eq_left v.2
    set e : (T.sheet b).space → (T.edge A).space := fun x => T.cap A (f x) with he
    have le : IsLocalDiffeomorphAt (closedModel (m + 1)) (closedModel (m + 1)) ∞ e u.1 :=
      IsLocalDiffeomorphAt.comp (K := closedModel (m + 1)) (P := (T.edge A).space)
        (A.localDiffeo b f fv u.1 u.2) (T.isLocalDiffeomorphAt_cap A _)
    have eu' : e u.1 = T.cap A y := congrArg (T.cap A) ((fv u).trans hu)
    have capped (x : (T.sheet b).space) (h : x ∈ boxComplement (T.sheet b) (T.box b))
        (θ : I) : T.collarMap A (e x, θ) = T.half b x θ := by
      change T.collarMap A (T.cap A (f x), θ) = _
      rw [T.collarMap_cap, show f x = A.map b ⟨x, h⟩ from dite_eq_left h, T.side_map]
  · have far : u.1 ∉ T.box b '' (univ ×ˢ closedBall 0 (8 / 5)) ∨
        ∃ t w, u.1 = T.box b (t, w) ∧ Real.sqrt 2 ≤ ‖w‖ ∧ ‖w‖ < 2 := by
      by_cases h : u.1 ∈ T.box b '' (univ ×ˢ closedBall 0 (8 / 5))
      · obtain ⟨⟨t, w⟩, ⟨-, hw⟩, ew⟩ := h
        rw [mem_closedBall_zero_iff] at hw
        refine absurd ?_ out.1
        exact ⟨(t, w), ⟨mem_univ _, mem_ball_zero_iff.2 (hw.trans_lt (by norm_num))⟩, ew⟩
      · exact Or.inl h
    rcases far with far | ⟨t, w, eq, w₁, w₂⟩
    swap
    · refine absurd ?_ out.1
      rw [eq]
      exact T.box_mem_openBox.2 w₂
    set g : Cyl (T.sheet b).space → Cyl (T.edge A).space := fun p =>
      cylMk (0 + 1 * cylHeight p) (e (cylBase p)) with hg
    set k : Cyl (T.sheet b).space → Cyl (T.sheet b).space := fun p =>
      cylMk (1 + (-2⁻¹) * cylHeight p) (id (cylBase p)) with hk
    have kp : k (cylMk τ u.1) ∈ T.piece b := by
      change (cylMk (1 + (-2⁻¹) * τ) u.1 : Cyl (T.sheet b).space) ∈ T.piece b
      exact half b _ (by linarith) (by linarith)
    refine conclude g k (cylMk τ u.1) (isLocalDiffeomorphAt_cylMap le 0 τ one_ne_zero)
      (isLocalDiffeomorphAt_cylMap ((Diffeomorph.refl _ (T.sheet b).space ∞).isLocalDiffeomorph
        u.1) 1 τ (neg_ne_zero.2 (inv_ne_zero two_ne_zero))) kp ?_ ?_
    · have closed : IsClosed (T.box b '' (univ ×ˢ closedBall 0 (8 / 5))) :=
        ((isCompact_univ.prod (isCompact_closedBall _ _)).image (T.box b).continuous).isClosed
      have nb : ∀ᶠ v : Cyl (T.sheet b).space in 𝓝 (cylMk τ u.1),
          cylBase v ∉ T.box b '' (univ ×ˢ closedBall 0 (8 / 5)) :=
        (closed.isOpen_compl.preimage continuous_cylBase).mem_nhds far
      filter_upwards [near _ (cylMk τ u.1) hτ, nb] with v hv hfar
      have eg : cylHeight (g v) = cylHeight v := by
        change 0 + 1 * cylHeight v = cylHeight v
        rw [zero_add, one_mul]
      have ek : cylHeight (k v) = 1 - cylHeight v / 2 := by
        change 1 + (-2⁻¹) * cylHeight v = 1 - cylHeight v / 2
        ring
      have mem : k v ∈ T.piece b := by
        have e : k v = cylMk (1 - cylHeight v / 2) (cylBase v) := by
          rw [← ek]
          exact (cylMk_eta (k v)).symm
        rw [e]
        exact half b _ (by linarith [hv.2]) (by linarith [hv.1])
      have inside : cylBase v ∈ boxComplement (T.sheet b) (T.box b) := by
        rintro ⟨z, ⟨-, hz⟩, ez⟩
        refine hfar ⟨z, ⟨mem_univ _, ?_⟩, ez⟩
        rw [mem_closedBall_zero_iff] at hz ⊢
        linarith
      refine Subtype.ext ?_
      rw [value b _ mem, T.lower_val A (eg.symm ▸ hv), T.collapse_of_le
        (by rw [ek]; linarith [hv.1]), ek]
      change T.collarMap A (e (cylBase v), _) = T.pt b (cylBase v) (1 - cylHeight v / 2)
      rw [capped _ inside, T.half_far hfar]
      change T.pt b (cylBase v) (1 - cylHeight (g v) / 2) = _
      rw [eg]
    · change (cylMk (0 + 1 * τ) (e u.1) : Cyl (T.edge A).space) = _
      rw [zero_add, one_mul, eu']
  · obtain ⟨s, rfl⟩ := exists_torusLift t
    have wpos : 0 < ‖w‖ := lt_of_lt_of_le (Real.sqrt_pos.2 two_pos) w₁
    have w54 : 5 / 4 < ‖w‖ := lt_of_lt_of_le five_quarters_lt_sqrt_two w₁
    set j : (Fin r → ℝ) × EuclideanSpace ℝ (Fin q) → (T.sheet b).space :=
      fun p => T.box b (torusMk p.1, p.2) with hj
    have ejw : j (s, w) = u.1 := eu.symm
    have lj := T.box_smooth b (s, w)
    have lej : IsLocalDiffeomorphAt (𝓘(ℝ, Fin r → ℝ).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin q)))
        (closedModel (m + 1)) ∞ (e ∘ j) (s, w) :=
      IsLocalDiffeomorphAt.comp (K := closedModel (m + 1)) (P := (T.edge A).space) lj
        (show IsLocalDiffeomorphAt (closedModel (m + 1)) (closedModel (m + 1)) ∞ e (j (s, w)) by
          rw [ejw]
          exact le)
    set G₁ : Box r q → Cyl (T.edge A).space := fun v => cylMk v.2.2 ((e ∘ j) (v.1, v.2.1))
      with hG₁
    set G₂ : Box r q → Cyl (T.sheet b).space := fun v => cylMk v.2.2 (j (v.1, v.2.1)) with hG₂
    set v₀ : Box r q := (s, w, τ) with hv₀
    have h₁ : IsLocalDiffeomorphAt 𝓘(ℝ, Box r q) (closedModel (m + 1 + 1)) ∞ G₁ v₀ :=
      isLocalDiffeomorphAt_boxCyl lej τ
    have h₃ := isLocalDiffeomorphAt_bend (r := r) (q := q) s (w := w) (τ := τ) w₁ τ0 τ1
    have h₂ : IsLocalDiffeomorphAt 𝓘(ℝ, Box r q) (closedModel (m + 1 + 1)) ∞ G₂ (bend v₀) :=
      isLocalDiffeomorphAt_boxCyl (T.box_smooth b _) _
    set V : Set (Box r q) := {v | 1 < ‖v.2.1‖ ∧ ‖v.2.1‖ < 2 ∧ v.2.2 ∈ Ioo (0 : ℝ) 1 ∧
      -(1 / 4) < neckCoordinate ‖v.2.1‖ ∧ -neckCoordinate ‖v.2.1‖ < v.2.2 / 2} with hV
    have a0 : 0 ≤ neckCoordinate ‖w‖ := by
      rw [← neckCoordinate_sqrt_two]
      exact strictMonoOn_neckCoordinate.monotoneOn (Real.sqrt_pos.2 two_pos) wpos w₁
    have Vnear : ∀ᶠ v in 𝓝 v₀, v ∈ V := by
      have N : Continuous fun v : Box r q => ‖v.2.1‖ := (continuous_fst.comp continuous_snd).norm
      have h : Continuous fun v : Box r q => v.2.2 := continuous_snd.comp continuous_snd
      have nc : ContinuousAt (fun v : Box r q => neckCoordinate ‖v.2.1‖) v₀ :=
        ContinuousAt.comp (g := neckCoordinate) (f := fun v : Box r q => ‖v.2.1‖)
          (contDiffAt_neckCoordinate wpos.ne').continuousAt N.continuousAt
      have c₁ : ∀ᶠ v in 𝓝 v₀, 1 < ‖v.2.1‖ :=
        N.continuousAt.eventually_const_lt (show 1 < ‖w‖ by linarith)
      have c₂ : ∀ᶠ v in 𝓝 v₀, ‖v.2.1‖ < 2 := N.continuousAt.eventually_lt_const w₂
      have c₃ : ∀ᶠ v in 𝓝 v₀, v.2.2 ∈ Ioo (0 : ℝ) 1 :=
        h.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds hτ)
      have c₄ : ∀ᶠ v in 𝓝 v₀, -(1 / 4) < neckCoordinate ‖v.2.1‖ :=
        nc.eventually_const_lt (show -(1 / 4) < neckCoordinate ‖w‖ by linarith)
      have c₅ : ∀ᶠ v in 𝓝 v₀, -neckCoordinate ‖v.2.1‖ < v.2.2 / 2 :=
        nc.neg.eventually_lt (h.continuousAt.div_const 2)
          (show -neckCoordinate ‖w‖ < τ / 2 by linarith)
      filter_upwards [c₁, c₂, c₃, c₄, c₅] with v d₁ d₂ d₃ d₄ d₅
      exact ⟨d₁, d₂, d₃, d₄, d₅⟩
    have facts (v : Box r q) (hv : v ∈ V) :
        G₂ (bend v) ∈ T.piece b ∧ T.lower A (G₁ v) = lifted b (G₂ (bend v)) := by
      obtain ⟨d₁, d₂, d₃, d₄, d₅⟩ := hv
      obtain ⟨s', w', τ'⟩ := v
      change 1 < ‖w'‖ at d₁
      change ‖w'‖ < 2 at d₂
      change τ' ∈ Ioo (0 : ℝ) 1 at d₃
      change -(1 / 4) < neckCoordinate ‖w'‖ at d₄
      change -neckCoordinate ‖w'‖ < τ' / 2 at d₅
      set a := neckCoordinate ‖w'‖ with ha
      set c := τ' / 2 with hc
      have c0 : 0 < c := by
        rw [hc]
        linarith [d₃.1]
      have c1 : c < 1 / 2 := by
        rw [hc]
        linarith [d₃.2]
      have pos : 0 < ‖w'‖ := zero_lt_one.trans d₁
      have Rpos : 0 < radius a c := radius_pos a c0.le c1.le
      set z : EuclideanSpace ℝ (Fin q) := (radius a c / ‖w'‖) • w' with hz
      have nz : ‖z‖ = radius a c := by
        rw [hz, norm_smul, Real.norm_of_nonneg (div_nonneg Rpos.le pos.le),
          div_mul_cancel₀ _ pos.ne']
      set x : (T.sheet b).space := T.box b (torusMk s', z) with hx
      have point : G₂ (bend (s', w', τ')) = cylMk (1 - depth a c) x := rfl
      have small : a < 0 → a ^ 2 ≤ 1 / 16 ∧ -a < c := fun h => ⟨by nlinarith, d₅⟩
      have negative (h : a < 0) : depth a c = 2 * a * c ∧ depth (-a) c = -(2 * a * c) ∧
          radius (-a) c = radius a c ∧ radius a c < 1 := by
        have q₁ := (small h).1
        have q₂ : (-a) ^ 2 ≤ 1 / 16 := by rwa [neg_sq]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [depth, slope_eq_two_mul q₁]
          ring
        · rw [depth, slope_eq_two_mul q₂]
          ring
        · rw [radius, radius, damping_eq_one q₁, damping_eq_one q₂, neg_sq]
        · rw [radius, damping_eq_one q₁, one_mul]
          have := (small h).2
          nlinarith
      have member : (cylMk (1 - depth a c) x : Cyl (T.sheet b).space) ∈ T.piece b := by
        have core (h : radius a c < 1) : x ∈ T.core b := by
          rw [hx]
          exact T.box_mem_openBox.2 (show ‖z‖ < 1 by rw [nz]; exact h)
        change 0 < 1 - depth a c ∧ (1 - depth a c < 1 ∨ x ∈ T.core b ∧ 1 - depth a c < 2)
        rcases lt_or_ge a 0 with h | h
        · obtain ⟨e₁, -, -, e₄⟩ := negative h
          have low : -(1 / 4) * c ≤ a * c := mul_le_mul_of_nonneg_right d₄.le c0.le
          have neg : a * c < 0 := mul_neg_of_neg_of_pos h c0
          rw [e₁]
          exact ⟨by linarith, Or.inr ⟨core e₄, by linarith⟩⟩
        · have dle := depth_le a c0.le
          refine ⟨by linarith, ?_⟩
          rcases h.eq_or_lt with h0 | h0
          · have D : depth a c = 0 := by
              rw [← h0, depth, slope_eq_two_mul (by norm_num), mul_zero, mul_zero]
            have R : radius a c < 1 := by
              rw [← h0, radius, damping_eq_one (by norm_num)]
              nlinarith
            exact Or.inr ⟨core R, by linarith⟩
          · have : 0 < depth a c := mul_pos c0 (slope_pos h0)
            exact Or.inl (by linarith)
      refine ⟨point ▸ member, Subtype.ext ?_⟩
      have far : 1 < ‖w'‖ := d₁
      have inside : T.box b (torusMk s', w') ∈ boxComplement (T.sheet b) (T.box b) :=
        (T.mem_boxComplement (b := b) (z := (torusMk s', w'))).2 far
      have left : (T.lower A (G₁ (s', w', τ'))).1 =
          T.neckPoint (if 0 ≤ a then b else !b) (torusMk s') w' |a| c := by
        rw [T.lower_val A (show cylHeight (G₁ (s', w', τ')) ∈ Ioo (0 : ℝ) 1 from d₃)]
        change T.collarMap A (e (T.box b (torusMk s', w')), _) = _
        rw [capped _ inside, T.half_box (z := (torusMk s', w')) d₂]
        rfl
      rw [left, point, value b _ member]
      rcases le_or_gt 0 a with h | h
      · have height : (1 : ℝ) - depth a c ≤ 1 := by
          have := depth_nonneg h c0.le
          linarith
        rw [ite_eq_left h, abs_of_nonneg h, T.collapse_of_le (show cylHeight
          (cylMk (1 - depth a c) x : Cyl (T.sheet b).space) ≤ 1 from height)]
        rfl
      · obtain ⟨e₁, e₂, e₃, -⟩ := negative h
        have neg : a * c < 0 := mul_neg_of_neg_of_pos h c0
        have height : (1 : ℝ) < 1 - depth a c := by
          rw [e₁]
          linarith
        rw [ite_eq_right (not_le.2 h), abs_of_neg h, T.collapse_of_lt (show (1 : ℝ) < cylHeight
          (cylMk (1 - depth a c) x : Cyl (T.sheet b).space) from height)]
        change T.neckPoint (!b) (torusMk s') w' (-a) c =
          T.pt (!b) (T.transfer b (!b) x) (2 - (1 - depth a c))
        rw [hx, T.transfer_box, neckPoint, e₂, e₃, e₁]
        congr 1
        ring
    have target : G₁ v₀ = cylMk τ (T.cap A y) := by
      change (cylMk τ (e (j (s, w))) : Cyl (T.edge A).space) = _
      rw [ejw, eu']
    have mem₀ := (facts v₀ Vnear.self_of_nhds).1
    have chain : IsLocalDiffeomorphAt 𝓘(ℝ, Box r q) (closedModel (m + 1 + 1)) ∞
        (fun v => lifted b (G₂ (bend v))) v₀ :=
      IsLocalDiffeomorphAt.comp (K := closedModel (m + 1 + 1)) (P := ↥(T.boundaryᶜ))
        (IsLocalDiffeomorphAt.comp (K := closedModel (m + 1 + 1))
          (P := Cyl (T.sheet b).space) h₃ h₂) (good b _ mem₀)
    rw [← target]
    refine isLocalDiffeomorphAt_of_comp h₁ (isLocalDiffeomorphAt_congr chain ?_)
    filter_upwards [Vnear] with v hv
    exact (facts v hv).2

theorem isSmoothCollar
    [ChartedSpace (Fin (m + 1 + 1) → ℝ) (↥(T.boundaryᶜ))]
    [IsManifold (closedModel (m + 1 + 1)) ∞ (↥(T.boundaryᶜ))]
    (lower : ∀ (z : (T.edge A).space) (τ : ℝ), τ ∈ Ioo (0 : ℝ) 1 →
      IsLocalDiffeomorphAt (closedModel (m + 1 + 1)) (closedModel (m + 1 + 1)) ∞ (T.lower A)
        (cylMk τ z))
    (K : ManifoldCollar (TopCat.of T.Total) T.boundary)
    (h : (T.edge A).space ≅ TopCat.of T.boundary)
    (hK : ∀ z θ, K.embed (h.hom z, θ) = T.collarMap A (z, θ)) :
    PontryaginDef.IsSmoothCollar (W := TopCat.of T.Total) (A := T.boundary) K (T.edge A) h := by
  intro _ e he
  have := T.smooth_edge A
  change IsManifold (closedModel (m + 1)) ∞ (T.edge A).space at this
  have cp (z : (T.edge A).space) (τ : Ioo (0 : ℝ) 1) :
      PontryaginDef.collarPoint (W := TopCat.of T.Total) (A := T.boundary) K (T.edge A) h (z, τ) =
        T.lower A (cylMk τ.1 z) := by
    refine Subtype.ext ?_
    change K.embed (h.hom z, _) = (T.lower A (cylMk τ.1 z)).1
    rw [hK, T.lower_val A (show cylHeight (cylMk τ.1 z : Cyl (T.edge A).space) ∈ Ioo (0 : ℝ) 1
      from τ.2)]
    rfl
  set C := PontryaginDef.collarChart (W := TopCat.of T.Total) (A := T.boundary) K (T.edge A) h e
    with hC
  have es : ContMDiffOn (closedModel (m + 1)) (closedModel (m + 1)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas he
  have ei : ContMDiffOn (closedModel (m + 1)) (closedModel (m + 1)) ∞ e.symm e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas he
  have source (p) (hp : p ∈ C.source) : ∃ x τ, PontryaginDef.collarPoint
      (W := TopCat.of T.Total) (A := T.boundary) K (T.edge A) h (x, τ) = p ∧ x ∈ e.source :=
    exists_collarPoint_of_mem_source K (T.edge A) h e hp
  have target (w) (hw : w ∈ C.target) :
      Fin.init (α := fun _ => ℝ) w ∈ e.target ∧ w (Fin.last (m + 1)) ∈ Ioo (0 : ℝ) 1 := by
    obtain ⟨x, τ, hq, hx⟩ := source _ (C.map_target hw)
    have h₁ := C.right_inv hw
    rw [← hq, hC, PontryaginDef.collarChart_point] at h₁
    rw [← h₁, Fin.init_snoc, Fin.snoc_last]
    exact ⟨e.map_source hx, τ.2⟩
  refine (IsManifold.mem_maximalAtlas_iff_contMDiffOn _).mpr ⟨fun p hp => ?_, fun w hw => ?_⟩
  · refine ContMDiffAt.contMDiffWithinAt ?_
    obtain ⟨x, τ, hq, hx⟩ := source p hp
    have loc := lower x τ.1 τ.2
    set g := loc.localInverse with hg
    have ep : T.lower A (cylMk τ.1 x) = p := (cp x τ).symm.trans hq
    have back : g p = cylMk τ.1 x := by
      rw [← ep]
      exact loc.localInverse_left_inv loc.localInverse_mem_target
    have gs : ContMDiffAt (closedModel (m + 1 + 1)) (closedModel (m + 1 + 1)) ∞ g p :=
      ep ▸ loc.contMDiffAt_localInverse
    have nh : ∀ᶠ p' in 𝓝 p, cylHeight (g p') ∈ Ioo (0 : ℝ) 1 := by
      refine (continuous_cylHeight.continuousAt.comp gs.continuousAt).preimage_mem_nhds
        (isOpen_Ioo.mem_nhds ?_)
      change cylHeight (g p) ∈ Ioo (0 : ℝ) 1
      rw [back]
      exact τ.2
    have right : ∀ᶠ p' in 𝓝 p, T.lower A (g p') = p' :=
      ep ▸ loc.localInverse_eventuallyEq_right
    have formula : C =ᶠ[𝓝 p] fun p' => PontryaginDef.snocCoordinates (m + 1)
        (e (cylBase (g p')), cylHeight (g p')) := by
      filter_upwards [nh, right] with p' h₁ h₂
      have e' : p' = PontryaginDef.collarPoint (W := TopCat.of T.Total) (A := T.boundary) K
          (T.edge A) h (cylBase (g p'), ⟨cylHeight (g p'), h₁⟩) := by
        rw [cp]
        change p' = T.lower A (cylMk (cylHeight (g p')) (cylBase (g p')))
        rw [cylMk_eta, h₂]
      conv_lhs => rw [e']
      rw [hC, PontryaginDef.collarChart_point]
      rfl
    have basepoint : cylBase (g p) = x := by
      rw [back]
      rfl
    have first : ContMDiffAt (closedModel (m + 1 + 1)) (closedModel (m + 1)) ∞
        (fun p' => e (cylBase (g p'))) p := by
      refine ContMDiffAt.comp (g := e) (f := fun p' => cylBase (g p')) p
        (es.contMDiffAt (e.open_source.mem_nhds ?_))
        (contMDiff_cylBase.contMDiffAt.comp p gs)
      rw [basepoint]
      exact hx
    have second : ContMDiffAt (closedModel (m + 1 + 1)) 𝓘(ℝ, ℝ) ∞
        (fun p' => cylHeight (g p')) p := contMDiff_cylHeight.contMDiffAt.comp p gs
    exact ((PontryaginDef.snocCoordinates (m + 1)).toContinuousLinearMap.contMDiff.contMDiffAt.comp
      p (first.prodMk_space second)).congr_of_eventuallyEq formula
  · refine ContMDiffAt.contMDiffWithinAt ?_
    have d := target w hw
    have formula : C.symm =ᶠ[𝓝 w] fun w' => T.lower A
        (cylMk (w' (Fin.last (m + 1))) (e.symm (Fin.init (α := fun _ => ℝ) w'))) := by
      filter_upwards [C.open_target.mem_nhds hw] with w' hw'
      have d' := target w' hw'
      conv_lhs => rw [← Fin.snoc_init_self w']
      exact (PontryaginDef.collarChart_symm_snoc (W := TopCat.of T.Total) (A := T.boundary) K
        (T.edge A) h e _ d'.1 ⟨_, d'.2⟩).trans (cp _ ⟨_, d'.2⟩)
    have last : ContMDiffAt (closedModel (m + 1 + 1)) 𝓘(ℝ, ℝ) ∞
        (fun w' : Fin (m + 1 + 1) → ℝ => w' (Fin.last (m + 1))) w :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1 + 1) => ℝ)
        (Fin.last (m + 1))).contMDiff.contMDiffAt
    have init : ContDiff ℝ ∞ fun w' : Fin (m + 1 + 1) → ℝ => Fin.init (α := fun _ => ℝ) w' :=
      contDiff_pi.mpr fun i => (ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin (m + 1 + 1) => ℝ) i.castSucc).contDiff
    have inner : ContMDiffAt (closedModel (m + 1 + 1)) (closedModel (m + 1)) ∞
        (fun w' => e.symm (Fin.init (α := fun _ => ℝ) w')) w :=
      ContMDiffAt.comp (g := e.symm) w (ei.contMDiffAt (e.open_target.mem_nhds d.1))
        init.contMDiff.contMDiffAt
    have loc := lower (e.symm (Fin.init (α := fun _ => ℝ) w)) (w (Fin.last (m + 1))) d.2
    exact (ContMDiffAt.comp (g := T.lower A) w loc.contMDiffAt
      (contMDiffAt_cylMk last inner)).congr_of_eventuallyEq formula

theorem exists_bordism :
    ∃ (_ : ChartedSpace (Fin (m + 1 + 1) → ℝ) (↥(T.boundaryᶜ)))
      (_ : IsManifold (closedModel (m + 1 + 1)) ∞ (↥(T.boundaryᶜ)))
      (K : ManifoldCollar (TopCat.of T.Total) T.boundary)
      (h : (T.edge A).space ≅ TopCat.of T.boundary),
      PontryaginDef.IsSmoothCollar (W := TopCat.of T.Total) (A := T.boundary) K (T.edge A) h ∧
        ∀ z, ((h.hom z : T.boundary) : T.Total) = T.collarMap A (z, 0) := by
  obtain ⟨cs, sm, interior⟩ := T.exists_interior
  have range := T.range_collarMap_zero A
  have zi : Injective fun z => T.collarMap A (z, 0) := fun _ _ e =>
    congrArg Prod.fst (T.injective_collarMap A e)
  have zc : Continuous fun z => T.collarMap A (z, 0) :=
    (T.collarMap A).continuous.comp (continuous_id.prodMk continuous_const)
  have : CompactSpace (T.edge A).space := (T.edge A).compact
  have : T2Space (T.edge A).space := (T.edge A).hausdorff
  let h₀ : (T.edge A).space ≃ₜ T.boundary :=
    ((zc.isClosedEmbedding zi).isEmbedding.toHomeomorph).trans (Homeomorph.setCongr range)
  have h₀v (z) : (h₀ z).1 = T.collarMap A (z, 0) := rfl
  let k : (T.edge A).space × I ≃ₜ Set.range (T.collarMap A) :=
    ((T.collarMap A).continuous.isClosedEmbedding
      (T.injective_collarMap A)).isEmbedding.toHomeomorph
  let chart : (T.boundary × I) ≃ₜ Set.range (T.collarMap A) :=
    (h₀.symm.prodCongr (Homeomorph.refl I)).trans k
  have embed (a : T.boundary) (θ : I) : (chart (a, θ)).1 = T.collarMap A (h₀.symm a, θ) := rfl
  let K : ManifoldCollar (TopCat.of T.Total) T.boundary :=
    { carrier := Set.range (T.collarMap A)
      closed_carrier := (isCompact_range (T.collarMap A).continuous).isClosed
      chart := chart
      zero_apply := fun a => by
        rw [embed, ← h₀v, h₀.apply_symm_apply]
      open_initial := by
        have e : (Subtype.val ∘ chart) '' {p : T.boundary × I | (p.2 : ℝ) < 1} =
            T.collarMap A '' {p | (p.2 : ℝ) < 1} := by
          refine Subset.antisymm ?_ ?_
          · rintro _ ⟨⟨a, θ⟩, hθ, rfl⟩
            exact ⟨(h₀.symm a, θ), hθ, rfl⟩
          · rintro _ ⟨⟨z, θ⟩, hθ, rfl⟩
            refine ⟨(h₀ z, θ), hθ, ?_⟩
            change (chart (h₀ z, θ)).1 = _
            rw [embed, h₀.symm_apply_apply]
        exact e ▸ T.isOpen_collar A }
  let h : (T.edge A).space ≅ TopCat.of T.boundary := TopCat.isoOfHomeo h₀
  have hK (z) (θ : I) : K.embed (h.hom z, θ) = T.collarMap A (z, θ) := by
    change (chart (h₀ z, θ)).1 = _
    rw [embed, h₀.symm_apply_apply]
  refine ⟨cs, sm, K, h, ?_, h₀v⟩
  exact T.isSmoothCollar A (fun z τ hτ => T.isLocalDiffeomorphAt_lower A interior z hτ) K h hK

end Trace

end Novikov.WallSurgery.Tori.SurgeryTrace
