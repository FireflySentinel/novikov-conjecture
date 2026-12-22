module

public import Novikov.WallSurgery.Normal.BelowMiddle.Defs

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Normal

universe u v w

open SmoothCobordism (HandleSphere)

theorem exists_radialGlue {P : Type*} {Y : Type*} [TopologicalSpace P] [TopologicalSpace Y]
    {q : ℕ} (r : C(P, ℝ)) (hr : ∀ p, 1 / 2 ≤ r p)
    (A : C(P × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, Y))
    (B : C(P × ℝ × HandleSphere q, Y)) (h : ∀ p z, A (p, sphereToBall z) = B (p, r p, z)) :
    ∃ G : C(P × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, Y),
      (∀ p x y, ‖x.1‖ ≤ r p → r p • y.1 = x.1 → G (p, x) = A (p, y)) ∧
        ∀ p x z, r p ≤ ‖x.1‖ → ‖x.1‖ • z.1 = x.1 → G (p, x) = B (p, ‖x.1‖, z) := by
  classical
  have hr0 (p : P) : 0 < r p := lt_of_lt_of_le (by norm_num) (hr p)
  have hm (p : P) (x : EuclideanSpace ℝ (Fin q)) : 0 < max (r p) ‖x‖ :=
    lt_of_lt_of_le (hr0 p) (le_max_left _ _)
  have hb (w : P × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) :
      (max (r w.1) ‖w.2.1‖)⁻¹ • w.2.1 ∈ closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 := by
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hm _ _).le,
      inv_mul_le_one₀ (hm _ _)]
    exact le_max_right _ _
  let π : P × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 →
      closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 := fun w => ⟨_, hb w⟩
  have hπ : Continuous π := by
    refine Continuous.subtype_mk (Continuous.smul (Continuous.inv₀ ?_ fun w => (hm _ _).ne')
      (continuous_subtype_val.comp continuous_snd)) _
    exact (r.continuous.comp continuous_fst).max
      (continuous_subtype_val.comp continuous_snd).norm
  let C₁ : Set (P × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) := {w | ‖w.2.1‖ ≤ r w.1}
  let C₂ : Set (P × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) := {w | r w.1 ≤ ‖w.2.1‖}
  have hnorm : Continuous fun w : P × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 => ‖w.2.1‖ :=
    (continuous_subtype_val.comp continuous_snd).norm
  have hC₁ : IsClosed C₁ := isClosed_le hnorm (r.continuous.comp continuous_fst)
  have hC₂ : IsClosed C₂ := isClosed_le (r.continuous.comp continuous_fst) hnorm
  have hne (w : C₂) : ‖w.1.2.1‖ ≠ 0 := ((hr0 _).trans_le w.2).ne'
  have hs (w : C₂) : ‖w.1.2.1‖⁻¹ • w.1.2.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin q)) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hne w)]
  let g₂ : C₂ → Y := fun w => B (w.1.1, ‖w.1.2.1‖, ⟨_, hs w⟩)
  have hg₂ : Continuous g₂ := by
    have h₁ : Continuous fun w : C₂ => ‖w.1.2.1‖ := hnorm.comp continuous_subtype_val
    refine B.continuous.comp ((continuous_fst.comp continuous_subtype_val).prodMk
      (h₁.prodMk (Continuous.subtype_mk (Continuous.smul (h₁.inv₀ hne) ?_) _)))
    exact continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
  let G : P × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1 → Y := fun w =>
    if hw : ‖w.2.1‖ ≤ r w.1 then A (w.1, π w) else g₂ ⟨w, (not_le.1 hw).le⟩
  have h₁ : ∀ w ∈ C₁, G w = A (w.1, π w) := fun w hw => dite_eq_left hw
  have h₂ : ∀ w (hw : w ∈ C₂), G w = g₂ ⟨w, hw⟩ := by
    intro w hw
    by_cases hw' : ‖w.2.1‖ ≤ r w.1
    · have e : ‖w.2.1‖ = r w.1 := le_antisymm hw' hw
      have hz : π w = sphereToBall ⟨_, hs ⟨w, hw⟩⟩ := by
        refine Subtype.ext ?_
        change (max (r w.1) ‖w.2.1‖)⁻¹ • w.2.1 = ‖w.2.1‖⁻¹ • w.2.1
        rw [e, max_self]
      rw [h₁ w hw', hz, h]
      exact congrArg (fun a => B (w.1, a, ⟨_, hs ⟨w, hw⟩⟩)) e.symm
    · exact dite_eq_right hw'
  have hG : Continuous G := by
    have c₁ : ContinuousOn G C₁ :=
      (A.continuous.comp (continuous_fst.prodMk hπ)).continuousOn.congr h₁
    have c₂ : ContinuousOn G C₂ := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact hg₂.congr fun w => (h₂ w.1 w.2).symm
    have hu : C₁ ∪ C₂ = univ := eq_univ_of_forall fun w => le_total ‖w.2.1‖ (r w.1)
    rw [← continuousOn_univ, ← hu]
    exact (continuousOn_union_iff_of_isClosed hC₁ hC₂).2 ⟨c₁, c₂⟩
  refine ⟨⟨G, hG⟩, fun p x y hx hy => ?_, fun p x z hx hz => ?_⟩
  · change G (p, x) = A (p, y)
    rw [h₁ (p, x) hx]
    refine congrArg (fun y => A (p, y)) (Subtype.ext ?_)
    change (max (r p) ‖x.1‖)⁻¹ • x.1 = y.1
    rw [max_eq_left hx, ← hy, inv_smul_smul₀ (hr0 p).ne']
  · change G (p, x) = _
    rw [h₂ (p, x) hx]
    refine congrArg (fun z => B (p, ‖x.1‖, z)) (Subtype.ext ?_)
    change ‖x.1‖⁻¹ • x.1 = z.1
    have h0 : ‖x.1‖ ≠ 0 := hne ⟨(p, x), hx⟩
    rw [inv_smul_eq_iff₀ h0, hz]

theorem exists_radialGlue_cases {q : ℕ} {r : ℝ} (hr : 1 / 2 ≤ r)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1) :
    (∃ y : closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, ‖x.1‖ ≤ r ∧ r • y.1 = x.1) ∨
      ∃ z : HandleSphere q, r ≤ ‖x.1‖ ∧ ‖x.1‖ • z.1 = x.1 := by
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) hr
  rcases le_or_gt ‖x.1‖ r with h | h
  · refine Or.inl ⟨⟨r⁻¹ • x.1, ?_⟩, h, smul_inv_smul₀ hr0.ne' _⟩
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr0.le,
      inv_mul_le_one₀ hr0]
    exact h
  · have h0 : ‖x.1‖ ≠ 0 := (hr0.trans h).ne'
    refine Or.inr ⟨⟨‖x.1‖⁻¹ • x.1, ?_⟩, h.le, smul_inv_smul₀ h0 _⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0]

theorem norm_sphereToBall {q : ℕ} (z : HandleSphere q) : ‖(sphereToBall z).1‖ = 1 :=
  mem_sphere_zero_iff_norm.1 z.2

theorem homotopicRel_sphereToBall_of {q : ℕ} {Y : Type*} [TopologicalSpace Y]
    {f g : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, Y)}
    (F : C(I × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, Y)) (h₀ : ∀ x, F (0, x) = f x)
    (h₁ : ∀ x, F (1, x) = g x) (h : ∀ t z, F (t, sphereToBall z) = f (sphereToBall z)) :
    f.HomotopicRel g (range sphereToBall) := by
  refine ⟨⟨⟨F, h₀, h₁⟩, fun t x hx => ?_⟩⟩
  obtain ⟨z, rfl⟩ := hx
  exact h t z

def clampI : C(ℝ, I) := ⟨projIcc 0 1 zero_le_one, continuous_projIcc⟩

theorem clampI_of_eq {a : ℝ} (t : I) (h : a = t) : clampI a = t :=
  h ▸ projIcc_val zero_le_one t

theorem clampI_zero {a : ℝ} (h : a = 0) : clampI a = 0 := clampI_of_eq 0 h

theorem clampI_one {a : ℝ} (h : a = 1) : clampI a = 1 := clampI_of_eq 1 h

theorem exists_disc_homotopy {q : ℕ} {Y : Type*} [TopologicalSpace Y]
    (d : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, Y)) (T : C(I × HandleSphere q, Y))
    (h : ∀ z, T (0, z) = d (sphereToBall z)) :
    ∃ D : C(I × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, Y),
      (∀ x, D (0, x) = d x) ∧ ∀ t z, D (t, sphereToBall z) = T (t, z) := by
  let r : C(I, ℝ) := ⟨fun t => 1 - (t : ℝ) / 2, by fun_prop⟩
  have hr (t : I) : 1 / 2 ≤ r t := by
    change 1 / 2 ≤ 1 - (t : ℝ) / 2
    linarith [t.2.2]
  have hr1 (t : I) : r t ≤ 1 := by
    change 1 - (t : ℝ) / 2 ≤ 1
    linarith [t.2.1]
  let A : C(I × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, Y) := d.comp ⟨Prod.snd, continuous_snd⟩
  let B : C(I × ℝ × HandleSphere q, Y) :=
    ⟨fun w => T (clampI (2 * w.2.1 - 2 + w.1), w.2.2), by fun_prop⟩
  have hAB (t : I) (z : HandleSphere q) : A (t, sphereToBall z) = B (t, r t, z) := by
    change d (sphereToBall z) = T (clampI (2 * (1 - (t : ℝ) / 2) - 2 + t), z)
    rw [clampI_zero (by ring), h]
  obtain ⟨G, hG₁, hG₂⟩ := exists_radialGlue r hr A B hAB
  refine ⟨G, fun x => ?_, fun t z => ?_⟩
  · have r0 : r 0 = 1 := by
      change 1 - ((0 : I) : ℝ) / 2 = 1
      simp
    exact hG₁ 0 x x (by rw [r0]; exact mem_closedBall_zero_iff.1 x.2) (by rw [r0, one_smul])
  · rw [hG₂ t _ z (by rw [norm_sphereToBall]; exact hr1 t)
      (by rw [norm_sphereToBall, one_smul]; rfl), norm_sphereToBall]
    exact congrArg (fun s => T (s, z)) (clampI_of_eq t (by ring))

theorem SphereDatum.IsTrivial.of_homotopic {M : Type u} {X : Type v} [TopologicalSpace M]
    [TopologicalSpace X] {φ : C(M, X)} {q : ℕ} {α β : SphereDatum φ q} (h : α.Homotopic β)
    (t : α.IsTrivial) : β.IsTrivial := by
  obtain ⟨S, D, hS0, hS1, hD0, hD1, hSD⟩ := h
  obtain ⟨k, hk, ⟨E⟩⟩ := t
  let B : C(I × ℝ × HandleSphere q, X) :=
    ⟨fun w => φ (S (clampI (2 * w.2.1 - 1), w.2.2)), by fun_prop⟩
  let B' : C(I × ℝ × HandleSphere q, M) :=
    ⟨fun w => S (clampI (2 * w.2.1 - 1), w.2.2), by fun_prop⟩
  let r₁ : C(I, ℝ) := ⟨fun s => (1 + (s : ℝ)) / 2, by fun_prop⟩
  have hr₁ (s : I) : 1 / 2 ≤ r₁ s := by
    change 1 / 2 ≤ (1 + (s : ℝ)) / 2
    linarith [s.2.1]
  have hr₁' (s : I) : r₁ s ≤ 1 := by
    change (1 + (s : ℝ)) / 2 ≤ 1
    linarith [s.2.2]
  have m₁ (s : I) (z : HandleSphere q) : D (s, sphereToBall z) = B (s, r₁ s, z) := by
    change _ = φ (S (clampI (2 * ((1 + (s : ℝ)) / 2) - 1), z))
    rw [clampI_of_eq s (by ring), hSD]
  obtain ⟨G₁, a₁, b₁⟩ := exists_radialGlue r₁ hr₁ D B m₁
  let r₂ : C(I, ℝ) := ContinuousMap.const I (1 / 2)
  have hr₂ (s : I) : 1 / 2 ≤ r₂ s := le_rfl
  have m₂ (s : I) (z : HandleSphere q) : E.toContinuousMap (s, sphereToBall z) = B (s, r₂ s, z) :=
      by
    change E (s, sphereToBall z) = φ (S (clampI (2 * (1 / 2 : ℝ) - 1), z))
    rw [E.eq_snd s ⟨z, rfl⟩, clampI_zero (by norm_num), hS0]
    exact α.disc_sphere z
  obtain ⟨G₂, a₂, b₂⟩ := exists_radialGlue r₂ hr₂ E.toContinuousMap B m₂
  have m₃ (s : I) (z : HandleSphere q) :
      (k.comp ⟨Prod.snd, continuous_snd⟩ :
        C(I × closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, M)) (s, sphereToBall z) =
        B' (s, r₂ s, z) := by
    change k (sphereToBall z) = S (clampI (2 * (1 / 2 : ℝ) - 1), z)
    rw [clampI_zero (by norm_num), hS0, hk]
  obtain ⟨G₃, a₃, b₃⟩ := exists_radialGlue r₂ hr₂ (k.comp ⟨Prod.snd, continuous_snd⟩) B' m₃
  let k' : C(closedBall (0 : EuclideanSpace ℝ (Fin q)) 1, M) :=
    G₃.comp ⟨fun x => (0, x), by fun_prop⟩
  have hk' (z : HandleSphere q) : k' (sphereToBall z) = β.sphere z := by
    change G₃ (0, sphereToBall z) = _
    rw [b₃ 0 _ z (by rw [norm_sphereToBall]; exact (show (1 / 2 : ℝ) ≤ 1 by norm_num))
      (by rw [norm_sphereToBall, one_smul]; rfl), norm_sphereToBall]
    change S (clampI (2 * 1 - 1), z) = _
    rw [clampI_one (by norm_num), hS1]
  have e₂₀ (x) : G₂ (0, x) = φ (k' x) := by
    change _ = φ (G₃ (0, x))
    rcases exists_radialGlue_cases (le_refl (1 / 2 : ℝ)) x with ⟨y, hx, hy⟩ | ⟨z, hx, hz⟩
    · rw [a₂ 0 x y hx hy, a₃ 0 x y hx hy]
      exact E.apply_zero y
    · rw [b₂ 0 x z hx hz, b₃ 0 x z hx hz]
      rfl
  have e₂₁ (x) : G₂ (1, x) = G₁ (0, x) := by
    have hr0 : r₁ 0 = 1 / 2 := by
      change (1 + ((0 : I) : ℝ)) / 2 = 1 / 2
      norm_num
    rcases exists_radialGlue_cases (le_refl (1 / 2 : ℝ)) x with ⟨y, hx, hy⟩ | ⟨z, hx, hz⟩
    · rw [a₂ 1 x y hx hy, a₁ 0 x y (by rwa [hr0]) (by rwa [hr0]), hD0]
      exact E.apply_one y
    · rw [b₂ 1 x z hx hz, b₁ 0 x z (by rwa [hr0]) hz]
      rfl
  have e₁₁ (x) : G₁ (1, x) = β.disc x := by
    have hr1 : r₁ 1 = 1 := by
      change (1 + ((1 : I) : ℝ)) / 2 = 1
      norm_num
    rw [a₁ 1 x x (by rw [hr1]; exact mem_closedBall_zero_iff.1 x.2) (by rw [hr1, one_smul]), hD1]
  have bd₂ (s : I) (z : HandleSphere q) : G₂ (s, sphereToBall z) = β.disc (sphereToBall z) := by
    rw [b₂ s _ z (by rw [norm_sphereToBall]; exact (show (1 / 2 : ℝ) ≤ 1 by norm_num))
      (by rw [norm_sphereToBall, one_smul]; rfl), norm_sphereToBall, β.disc_sphere]
    change φ (S (clampI (2 * 1 - 1), z)) = _
    rw [clampI_one (by norm_num), hS1]
  have bd₁ (s : I) (z : HandleSphere q) : G₁ (s, sphereToBall z) = β.disc (sphereToBall z) := by
    rw [b₁ s _ z (by rw [norm_sphereToBall]; exact hr₁' s)
      (by rw [norm_sphereToBall, one_smul]; rfl), norm_sphereToBall, β.disc_sphere]
    change φ (S (clampI (2 * 1 - 1), z)) = _
    rw [clampI_one (by norm_num), hS1]
  refine ⟨k', hk', ?_⟩
  have h₂ : (φ.comp k').HomotopicRel (G₁.comp ⟨fun x => (0, x), by fun_prop⟩)
      (range sphereToBall) := by
    refine homotopicRel_sphereToBall_of G₂ e₂₀ e₂₁ fun s z => ?_
    rw [bd₂]
    change _ = φ (k' (sphereToBall z))
    rw [hk', β.disc_sphere]
  refine h₂.trans (homotopicRel_sphereToBall_of G₁ (fun _ => rfl) e₁₁ fun s z => ?_)
  change _ = G₁ (0, sphereToBall z)
  rw [bd₁, bd₁]

theorem isConnectedMap_congr {M : Type u} {X : Type v} [TopologicalSpace M] [TopologicalSpace X]
    {f g : C(M, X)} {q : ℕ} (h : f.Homotopic g) (c : IsConnectedMap q f) : IsConnectedMap q g := by
  intro p hp β
  obtain ⟨H⟩ := h
  have hβ (z : HandleSphere p) : β.disc (sphereToBall z) = g (β.sphere z) := β.disc_sphere z
  let r : C(I, ℝ) := ContinuousMap.const I (1 / 2)
  have hr (s : I) : 1 / 2 ≤ r s := le_rfl
  let B₀ : C(I × ℝ × HandleSphere p, X) :=
    ⟨fun w => H (clampI (2 - 2 * w.2.1), β.sphere w.2.2), by fun_prop⟩
  have m₀ (s : I) (z : HandleSphere p) :
      (β.disc.comp ⟨Prod.snd, continuous_snd⟩ :
        C(I × closedBall (0 : EuclideanSpace ℝ (Fin p)) 1, X)) (s, sphereToBall z) =
        B₀ (s, r s, z) := by
    change β.disc (sphereToBall z) = H (clampI (2 - 2 * (1 / 2 : ℝ)), β.sphere z)
    rw [clampI_one (by norm_num), H.apply_one, hβ]
  obtain ⟨G₀, a₀, b₀⟩ := exists_radialGlue r hr (β.disc.comp ⟨Prod.snd, continuous_snd⟩) B₀ m₀
  let d : C(closedBall (0 : EuclideanSpace ℝ (Fin p)) 1, X) := 
    G₀.comp ⟨fun x => (0, x), by fun_prop⟩
  have hd (z : HandleSphere p) : d (sphereToBall z) = f (β.sphere z) := by
    change G₀ (0, sphereToBall z) = _
    rw [b₀ 0 _ z (by rw [norm_sphereToBall]; exact (show (1 / 2 : ℝ) ≤ 1 by norm_num))
      (by rw [norm_sphereToBall, one_smul]; rfl), norm_sphereToBall]
    change H (clampI (2 - 2 * 1), β.sphere z) = _
    rw [clampI_zero (by norm_num), H.apply_zero]
  obtain ⟨k, hk, ⟨E⟩⟩ := c p hp ⟨β.sphere, d, hd⟩
  replace hk (z : HandleSphere p) : k (sphereToBall z) = β.sphere z := hk z
  let r₁ : C(I, ℝ) := ⟨fun s => (1 + (s : ℝ)) / 2, by fun_prop⟩
  have hr₁ (s : I) : 1 / 2 ≤ r₁ s := by
    change 1 / 2 ≤ (1 + (s : ℝ)) / 2
    linarith [s.2.1]
  have hr₁' (s : I) : r₁ s ≤ 1 := by
    change (1 + (s : ℝ)) / 2 ≤ 1
    linarith [s.2.2]
  have r₁0 : r₁ 0 = 1 / 2 := by
    change (1 + ((0 : I) : ℝ)) / 2 = 1 / 2
    norm_num
  have r₁1 : r₁ 1 = 1 := by
    change (1 + ((1 : I) : ℝ)) / 2 = 1
    norm_num
  let B : C(I × ℝ × HandleSphere p, X) :=
    ⟨fun w => H (clampI (2 * w.2.1 - 1), β.sphere w.2.2), by fun_prop⟩
  have half : clampI (2 * (1 / 2 : ℝ) - 1) = 0 := clampI_zero (by norm_num)
  have one : clampI (2 * (1 : ℝ) - 1) = 1 := clampI_one (by norm_num)
  have mid (s : I) : clampI (2 * r₁ s - 1) = s :=
    clampI_of_eq s (show 2 * ((1 + (s : ℝ)) / 2) - 1 = s by ring)
  have m₃ (s : I) (z : HandleSphere p) :
      (H.toContinuousMap.comp ((ContinuousMap.id I).prodMap k)) (s, sphereToBall z) =
        B (s, r₁ s, z) := by
    change H (s, k (sphereToBall z)) = H (clampI (2 * r₁ s - 1), β.sphere z)
    rw [mid, hk]
  obtain ⟨G₃, a₃, b₃⟩ :=
    exists_radialGlue r₁ hr₁ (H.toContinuousMap.comp ((ContinuousMap.id I).prodMap k)) B m₃
  have m₄ (s : I) (z : HandleSphere p) : E.toContinuousMap (s, sphereToBall z) = B (s, r s, z) := by
    change E (s, sphereToBall z) = H (clampI (2 * (1 / 2 : ℝ) - 1), β.sphere z)
    rw [E.eq_snd s ⟨z, rfl⟩, half, H.apply_zero, hd]
  obtain ⟨G₄, a₄, b₄⟩ := exists_radialGlue r hr E.toContinuousMap B m₄
  let B₅ : C(I × ℝ × HandleSphere p, X) :=
    ⟨fun w => H (clampI (1 - (1 - (w.1 : ℝ)) * (2 * w.2.1 - 1)), β.sphere w.2.2), by fun_prop⟩
  have m₅ (s : I) (z : HandleSphere p) :
      (β.disc.comp ⟨Prod.snd, continuous_snd⟩ :
        C(I × closedBall (0 : EuclideanSpace ℝ (Fin p)) 1, X)) (s, sphereToBall z) =
        B₅ (s, r s, z) := by
    change β.disc (sphereToBall z) =
      H (clampI (1 - (1 - (s : ℝ)) * (2 * (1 / 2 : ℝ) - 1)), β.sphere z)
    rw [clampI_one (by ring), H.apply_one, hβ]
  obtain ⟨A₅, a₅, b₅⟩ := exists_radialGlue r hr (β.disc.comp ⟨Prod.snd, continuous_snd⟩) B₅ m₅
  have A₅bd (s : I) (z : HandleSphere p) : A₅ (s, sphereToBall z) = H (s, β.sphere z) := by
    rw [b₅ s _ z (by rw [norm_sphereToBall]; exact (show (1 / 2 : ℝ) ≤ 1 by norm_num))
      (by rw [norm_sphereToBall, one_smul]; rfl), norm_sphereToBall]
    exact congrArg (fun t => H (t, β.sphere z)) (clampI_of_eq s (by ring))
  have m₆ (s : I) (z : HandleSphere p) : A₅ (s, sphereToBall z) = B (s, r₁ s, z) := by
    change _ = H (clampI (2 * r₁ s - 1), β.sphere z)
    rw [A₅bd, mid]
  obtain ⟨G₅, a₅', b₅'⟩ := exists_radialGlue r₁ hr₁ A₅ B m₆
  let B₇ : C(I × ℝ × HandleSphere p, X) := ⟨fun w => g (β.sphere w.2.2), by fun_prop⟩
  have m₇ (s : I) (z : HandleSphere p) :
      (β.disc.comp ⟨Prod.snd, continuous_snd⟩ :
        C(I × closedBall (0 : EuclideanSpace ℝ (Fin p)) 1, X)) (s, sphereToBall z) =
        B₇ (s, r₁ s, z) := hβ z
  obtain ⟨G₇, a₇, b₇⟩ := exists_radialGlue r₁ hr₁ (β.disc.comp ⟨Prod.snd, continuous_snd⟩) B₇ m₇
  have normle (z : HandleSphere p) {a : ℝ} (ha : a ≤ 1) : a ≤ ‖(sphereToBall z).1‖ := by
    rwa [norm_sphereToBall]
  have smulz (z : HandleSphere p) : ‖(sphereToBall z).1‖ • z.1 = (sphereToBall z).1 := by
    rw [norm_sphereToBall, one_smul]
    rfl
  have le1 (x : closedBall (0 : EuclideanSpace ℝ (Fin p)) 1) : ‖x.1‖ ≤ 1 :=
    mem_closedBall_zero_iff.1 x.2
  have halfle : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have bd₃ (s : I) (z : HandleSphere p) : G₃ (s, sphereToBall z) = g (β.sphere z) := by
    rw [b₃ s _ z (normle z (hr₁' s)) (smulz z), norm_sphereToBall]
    change H (clampI (2 * 1 - 1), β.sphere z) = _
    rw [one, H.apply_one]
  have bd₄ (s : I) (z : HandleSphere p) : G₄ (s, sphereToBall z) = g (β.sphere z) := by
    rw [b₄ s _ z (normle z halfle) (smulz z), norm_sphereToBall]
    change H (clampI (2 * 1 - 1), β.sphere z) = _
    rw [one, H.apply_one]
  have bd₅ (s : I) (z : HandleSphere p) : G₅ (s, sphereToBall z) = g (β.sphere z) := by
    rw [b₅' s _ z (normle z (hr₁' s)) (smulz z), norm_sphereToBall]
    change H (clampI (2 * 1 - 1), β.sphere z) = _
    rw [one, H.apply_one]
  have bd₇ (s : I) (z : HandleSphere p) : G₇ (s, sphereToBall z) = g (β.sphere z) := by
    rw [b₇ s _ z (normle z (hr₁' s)) (smulz z)]
    rfl
  have e₃₁ (x) : G₃ (1, x) = g (k x) := by
    rw [a₃ 1 x x (by rw [r₁1]; exact le1 x) (by rw [r₁1, one_smul])]
    exact H.apply_one (k x)
  have e₃₄ (x) : G₃ (0, x) = G₄ (0, x) := by
    rcases exists_radialGlue_cases (le_refl (1 / 2 : ℝ)) x with ⟨y, hx, hy⟩ | ⟨z, hx, hz⟩
    · rw [a₃ 0 x y (by rwa [r₁0]) (by rwa [r₁0]), a₄ 0 x y hx hy]
      change H (0, k y) = E (0, y)
      rw [H.apply_zero, E.apply_zero]
      rfl
    · rw [b₃ 0 x z (by rwa [r₁0]) hz, b₄ 0 x z hx hz]
  have e₄₅ (x) : G₄ (1, x) = G₅ (0, x) := by
    have A₅0 (y) : A₅ (0, y) = d y := by
      change _ = G₀ (0, y)
      rcases exists_radialGlue_cases (le_refl (1 / 2 : ℝ)) y with ⟨y', hy, hy'⟩ | ⟨z, hy, hz⟩
      · rw [a₅ 0 y y' hy hy', a₀ 0 y y' hy hy']
      · rw [b₅ 0 y z hy hz, b₀ 0 y z hy hz]
        refine congrArg (fun t => H (t, β.sphere z)) (congrArg clampI ?_)
        change 1 - (1 - ((0 : I) : ℝ)) * (2 * ‖y.1‖ - 1) = 2 - 2 * ‖y.1‖
        rw [Set.Icc.coe_zero]
        ring
    rcases exists_radialGlue_cases (le_refl (1 / 2 : ℝ)) x with ⟨y, hx, hy⟩ | ⟨z, hx, hz⟩
    · rw [a₄ 1 x y hx hy, a₅' 0 x y (by rwa [r₁0]) (by rwa [r₁0]), A₅0]
      exact E.apply_one y
    · rw [b₄ 1 x z hx hz, b₅' 0 x z (by rwa [r₁0]) hz]
      rfl
  have e₅₇ (x) : G₅ (1, x) = G₇ (0, x) := by
    rw [a₅' 1 x x (by rw [r₁1]; exact le1 x) (by rw [r₁1, one_smul])]
    rcases exists_radialGlue_cases (le_refl (1 / 2 : ℝ)) x with ⟨y, hx, hy⟩ | ⟨z, hx, hz⟩
    · rw [a₅ 1 x y hx hy, a₇ 0 x y (by rwa [r₁0]) (by rwa [r₁0])]
      rfl
    · rw [b₅ 1 x z hx hz, b₇ 0 x z (by rwa [r₁0]) hz]
      change H (clampI (1 - (1 - ((1 : I) : ℝ)) * (2 * ‖x.1‖ - 1)), β.sphere z) = g (β.sphere z)
      rw [clampI_one (by rw [Set.Icc.coe_one]; ring), H.apply_one]
  have e₇ (x) : G₇ (1, x) = β.disc x := by
    rw [a₇ 1 x x (by rw [r₁1]; exact le1 x) (by rw [r₁1, one_smul])]
    rfl
  refine ⟨k, hk, ?_⟩
  let at₀ (G : C(I × closedBall (0 : EuclideanSpace ℝ (Fin p)) 1, X)) :
      C(closedBall (0 : EuclideanSpace ℝ (Fin p)) 1, X) := G.comp ⟨fun x => (0, x), by fun_prop⟩
  have h₃ : (at₀ G₃).HomotopicRel (g.comp k) (range sphereToBall) := by
    refine homotopicRel_sphereToBall_of G₃ (fun _ => rfl) e₃₁ fun s z => ?_
    change _ = G₃ (0, sphereToBall z)
    rw [bd₃, bd₃]
  have h₄ : (at₀ G₄).HomotopicRel (at₀ G₅) (range sphereToBall) := by
    refine homotopicRel_sphereToBall_of G₄ (fun _ => rfl) e₄₅ fun s z => ?_
    change _ = G₄ (0, sphereToBall z)
    rw [bd₄, bd₄]
  have h₅ : (at₀ G₅).HomotopicRel (at₀ G₇) (range sphereToBall) := by
    refine homotopicRel_sphereToBall_of G₅ (fun _ => rfl) e₅₇ fun s z => ?_
    change _ = G₅ (0, sphereToBall z)
    rw [bd₅, bd₅]
  have h₇ : (at₀ G₇).HomotopicRel β.disc (range sphereToBall) := by
    refine homotopicRel_sphereToBall_of G₇ (fun _ => rfl) e₇ fun s z => ?_
    change _ = G₇ (0, sphereToBall z)
    rw [bd₇, bd₇]
  have e₀ : at₀ G₃ = at₀ G₄ := ContinuousMap.ext e₃₄
  rw [e₀] at h₃
  exact h₃.symm.trans (h₄.trans (h₅.trans h₇))

theorem isConnectedMap_comp {N : Type u} {Z : Type v} {X : Type w} [TopologicalSpace N]
    [TopologicalSpace Z] [TopologicalSpace X] {j : C(N, Z)} {Φ : C(Z, X)} {q : ℕ}
    (hj : IsConnectedMap q j) (hΦ : IsConnectedMap q Φ) : IsConnectedMap q (Φ.comp j) := by
  intro p hp α
  obtain ⟨k, hk, hk'⟩ := hΦ p hp ⟨j.comp α.sphere, α.disc, α.disc_sphere⟩
  obtain ⟨l, hl, hl'⟩ := hj p hp ⟨α.sphere, k, hk⟩
  exact ⟨l, hl, (ContinuousMap.HomotopicRel.comp_continuousMap hl' Φ).trans hk'⟩

def diskCollapse (s : ℕ) :
    C(closedBall (0 : EuclideanSpace ℝ (Fin s)) 1, HandleSphere (s + 1)) where
  toFun x := ⟨WithLp.toLp 2 (Fin.snoc (α := fun _ => ℝ)
    (fun i => 2 * Real.sqrt (1 - ‖x.1‖ ^ 2) * x.1 i) (2 * ‖x.1‖ ^ 2 - 1)), by
      rw [mem_sphere_zero_iff_norm, ← sq_eq_sq₀ (norm_nonneg _) zero_le_one,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
      have hx : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
      have h₁ : 0 ≤ 1 - ‖x.1‖ ^ 2 := by nlinarith [norm_nonneg x.1]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, mul_pow, Real.sq_sqrt h₁]
      rw [← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]
      ring⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      fun_prop
    | cast i =>
      simp only [Fin.snoc_castSucc]
      have hc : Continuous fun x : closedBall (0 : EuclideanSpace ℝ (Fin s)) 1 => x.1 i :=
        (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val
      exact (continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_const.sub ((continuous_norm.comp continuous_subtype_val).pow 2)))).mul hc

theorem diskCollapse_last (s : ℕ) (x : closedBall (0 : EuclideanSpace ℝ (Fin s)) 1) :
    (diskCollapse s x).1 (Fin.last s) = 2 * ‖x.1‖ ^ 2 - 1 := by
  change Fin.snoc (α := fun _ => ℝ) (fun i => 2 * Real.sqrt (1 - ‖x.1‖ ^ 2) * x.1 i)
    (2 * ‖x.1‖ ^ 2 - 1) (Fin.last s) = _
  exact Fin.snoc_last ..

theorem diskCollapse_castSucc (s : ℕ) (x : closedBall (0 : EuclideanSpace ℝ (Fin s)) 1)
    (i : Fin s) :
    (diskCollapse s x).1 i.castSucc = 2 * Real.sqrt (1 - ‖x.1‖ ^ 2) * x.1 i := by
  change Fin.snoc (α := fun _ => ℝ) (fun i => 2 * Real.sqrt (1 - ‖x.1‖ ^ 2) * x.1 i)
    (2 * ‖x.1‖ ^ 2 - 1) i.castSucc = _
  exact Fin.snoc_castSucc ..

theorem diskCollapse_of_norm_eq_one (s : ℕ) {x y : closedBall (0 : EuclideanSpace ℝ (Fin s)) 1}
    (hx : ‖x.1‖ = 1) (hy : ‖y.1‖ = 1) : diskCollapse s x = diskCollapse s y := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  induction i using Fin.lastCases with
  | last => rw [diskCollapse_last, diskCollapse_last, hx, hy]
  | cast i =>
    rw [diskCollapse_castSucc, diskCollapse_castSucc, hx, hy]
    simp

theorem eq_or_norm_eq_one_of_diskCollapse_eq (s : ℕ)
    {x y : closedBall (0 : EuclideanSpace ℝ (Fin s)) 1} (h : diskCollapse s x = diskCollapse s y) :
    x = y ∨ ‖x.1‖ = 1 ∧ ‖y.1‖ = 1 := by
  have hl := congrArg (fun z : HandleSphere (s + 1) => z.1 (Fin.last s)) h
  simp only [diskCollapse_last] at hl
  have hn : ‖x.1‖ = ‖y.1‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by linarith)
  have hx : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
  rcases hx.eq_or_lt with h1 | h1
  · exact Or.inr ⟨h1, hn ▸ h1⟩
  refine Or.inl (Subtype.ext (PiLp.ext fun i => ?_))
  have hc := congrArg (fun z : HandleSphere (s + 1) => z.1 i.castSucc) h
  simp only [diskCollapse_castSucc, ← hn] at hc
  have h₂ : 0 < 1 - ‖x.1‖ ^ 2 := by nlinarith [norm_nonneg x.1]
  exact mul_left_cancel₀ (mul_ne_zero two_ne_zero (Real.sqrt_pos.2 h₂).ne') hc

theorem surjective_diskCollapse {s : ℕ} (hs : 0 < s) : Surjective (diskCollapse s) := by
  intro u
  have hu : ∑ i : Fin s, u.1 i.castSucc ^ 2 + u.1 (Fin.last s) ^ 2 = 1 := by
    rw [← Fin.sum_univ_castSucc fun i => u.1 i ^ 2, ← EuclideanSpace.real_norm_sq_eq,
      mem_sphere_zero_iff_norm.1 u.2, one_pow]
  set t := u.1 (Fin.last s) with ht
  let v : EuclideanSpace ℝ (Fin s) := WithLp.toLp 2 fun i => u.1 i.castSucc
  have hv : ‖v‖ ^ 2 = 1 - t ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    change ∑ i : Fin s, u.1 i.castSucc ^ 2 = _
    linarith
  have ht1 : t ≤ 1 := by nlinarith [sq_nonneg ‖v‖]
  have ht0 : -1 ≤ t := by nlinarith [sq_nonneg ‖v‖]
  rcases ht1.eq_or_lt with h1 | h1
  · let e : EuclideanSpace ℝ (Fin s) := EuclideanSpace.single ⟨0, hs⟩ 1
    have he : ‖e‖ = 1 := by simp [e]
    refine ⟨⟨e, mem_closedBall_zero_iff.2 he.le⟩, Subtype.ext (PiLp.ext fun i => ?_)⟩
    have hv0 : v = 0 := by
      rw [← norm_eq_zero, ← sq_eq_zero_iff, hv, h1]
      ring
    induction i using Fin.lastCases with
    | last =>
      rw [diskCollapse_last, ← ht, he, h1]
      norm_num
    | cast i =>
      rw [diskCollapse_castSucc]
      have : u.1 i.castSucc = 0 := congrArg (fun w : EuclideanSpace ℝ (Fin s) => w i) hv0
      change 2 * Real.sqrt (1 - ‖e‖ ^ 2) * e i = u.1 i.castSucc
      rw [this, he]
      simp
  · set c := Real.sqrt ((1 - t) / 2) with hc
    have hc0 : 0 < c := Real.sqrt_pos.2 (by linarith)
    have hc2 : c ^ 2 = (1 - t) / 2 := Real.sq_sqrt (by linarith)
    have hx : ‖(2 * c)⁻¹ • v‖ ^ 2 = (1 + t) / 2 := by
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (by positivity), hv, inv_pow, mul_pow, hc2]
      have : 1 - t ≠ 0 := by linarith
      field_simp
      ring
    have hx1 : ‖(2 * c)⁻¹ • v‖ ≤ 1 := by
      have := norm_nonneg ((2 * c)⁻¹ • v)
      nlinarith
    refine ⟨⟨(2 * c)⁻¹ • v, mem_closedBall_zero_iff.2 hx1⟩, Subtype.ext (PiLp.ext fun i => ?_)⟩
    have hsq : Real.sqrt (1 - ‖(2 * c)⁻¹ • v‖ ^ 2) = c := by
      rw [hx, hc]
      congr 1
      ring
    induction i using Fin.lastCases with
    | last =>
      rw [diskCollapse_last, ← ht]
      change 2 * ‖(2 * c)⁻¹ • v‖ ^ 2 - 1 = t
      rw [hx]
      ring
    | cast i =>
      rw [diskCollapse_castSucc]
      change 2 * Real.sqrt (1 - ‖(2 * c)⁻¹ • v‖ ^ 2) * ((2 * c)⁻¹ * u.1 i.castSucc) = _
      rw [hsq, mul_inv_cancel_left₀ (by positivity)]

theorem exists_homotopy_lift_sphere {N : Type u} {Z : Type w} [TopologicalSpace N]
    [TopologicalSpace Z] {j : C(N, Z)} {q : ℕ} (hj : IsConnectedMap (q - 1) j)
    (τ : C(HandleSphere q, Z)) :
    ∃ (τ' : C(HandleSphere q, N)) (S : C(I × HandleSphere q, Z)),
      (∀ z, S (0, z) = j (τ' z)) ∧ ∀ z, S (1, z) = τ z := by
  have point (y : Z) : ∃ (n : N) (γ : Path (j n) y), True := by
    have e : IsEmpty (HandleSphere 0) :=
      ⟨fun z => by
        have h := mem_sphere_zero_iff_norm.1 z.2
        rw [Subsingleton.elim z.1 0, norm_zero] at h
        exact zero_ne_one h⟩
    obtain ⟨h, -, ⟨E⟩⟩ := hj 0 (Nat.zero_le _)
      ⟨⟨fun z => isEmptyElim z, continuous_of_discreteTopology⟩,
      ContinuousMap.const _ y, fun z => isEmptyElim z⟩
    let c : closedBall (0 : EuclideanSpace ℝ (Fin 0)) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
    exact ⟨h c, ⟨⟨fun t => E (t, c), by fun_prop⟩, E.apply_zero c, E.apply_one c⟩, trivial⟩
  match q, hj, τ, point with
  | 0, _, τ, _ =>
    have e : IsEmpty (HandleSphere 0) :=
      ⟨fun z => by
        have h := mem_sphere_zero_iff_norm.1 z.2
        rw [Subsingleton.elim z.1 0, norm_zero] at h
        exact zero_ne_one h⟩
    exact ⟨⟨fun z => isEmptyElim z, continuous_of_discreteTopology⟩,
      τ.comp ⟨Prod.snd, continuous_snd⟩, fun z => isEmptyElim z, fun _ => rfl⟩
  | 1, _, τ, point =>
    have : Finite (HandleSphere 1) := by
      have h : (sphere (0 : EuclideanSpace ℝ (Fin 1)) 1).Finite := by
        refine Set.Finite.subset ((Set.finite_singleton (EuclideanSpace.single 0 (-1))).insert
          (EuclideanSpace.single 0 1)) fun z hz => ?_
        have h := EuclideanSpace.real_norm_sq_eq z
        rw [mem_sphere_zero_iff_norm.1 hz, one_pow, Fin.sum_univ_one] at h
        rcases sq_eq_one_iff.1 h.symm with h | h
        · refine Or.inl (PiLp.ext fun i => ?_)
          rw [Fin.fin_one_eq_zero i, h]
          simp
        · refine Or.inr (PiLp.ext fun i => ?_)
          rw [Fin.fin_one_eq_zero i, h]
          simp
      exact h.to_subtype
    choose n γ _ using fun z : HandleSphere 1 => point (τ z)
    refine ⟨⟨n, continuous_of_discreteTopology⟩,
      ⟨fun w => γ w.2 w.1, continuous_prod_of_discrete_right.2 fun z => (γ z).continuous⟩,
      fun z => (γ z).source, fun z => (γ z).target⟩
  | s + 2, hj, τ, point =>
    let c := diskCollapse (s + 1)
    let e₀ : EuclideanSpace ℝ (Fin (s + 1)) := EuclideanSpace.single 0 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    let x₀ : closedBall (0 : EuclideanSpace ℝ (Fin (s + 1))) 1 :=
      ⟨e₀, mem_closedBall_zero_iff.2 he₀.le⟩
    let y₀ := τ (c x₀)
    obtain ⟨n₀, γ, -⟩ := point y₀
    let d : C(closedBall (0 : EuclideanSpace ℝ (Fin (s + 1))) 1, Z) := τ.comp c
    have hd (z : HandleSphere (s + 1)) : d (sphereToBall z) = y₀ :=
      congrArg τ (diskCollapse_of_norm_eq_one _ (norm_sphereToBall z) he₀)
    obtain ⟨D, hD0, hD⟩ := exists_disc_homotopy d
      ⟨fun w => γ.symm w.1, by fun_prop⟩ fun z => by
        rw [hd]
        exact γ.symm.source
    let d' : C(closedBall (0 : EuclideanSpace ℝ (Fin (s + 1))) 1, Z) :=
      D.comp ⟨fun x => (1, x), by fun_prop⟩
    have hd' (z : HandleSphere (s + 1)) : d' (sphereToBall z) = j n₀ := by
      change D (1, sphereToBall z) = _
      rw [hD]
      exact γ.symm.target
    obtain ⟨k, hk, ⟨E⟩⟩ := hj (s + 1) (by omega) ⟨ContinuousMap.const _ n₀, d', hd'⟩
    replace hk (z : HandleSphere (s + 1)) : k (sphereToBall z) = n₀ := hk z
    have bd (x : closedBall (0 : EuclideanSpace ℝ (Fin (s + 1))) 1) (hx : ‖x.1‖ = 1) :
        ∃ z : HandleSphere (s + 1), sphereToBall z = x :=
      ⟨⟨x.1, mem_sphere_zero_iff_norm.2 hx⟩, rfl⟩
    have hq : IsQuotientMap c :=
      IsQuotientMap.of_surjective_continuous (surjective_diskCollapse (by omega)) c.continuous
    have hfk : Function.FactorsThrough k c := by
      intro x y h
      rcases eq_or_norm_eq_one_of_diskCollapse_eq _ h with rfl | ⟨hx, hy⟩
      · rfl
      obtain ⟨z, rfl⟩ := bd x hx
      obtain ⟨z', rfl⟩ := bd y hy
      rw [hk, hk]
    let τ' := hq.lift k hfk
    have hτ' (x) : τ' (c x) = k x := DFunLike.congr_fun (hq.lift_comp k hfk) x
    let F₁ : (j.comp k).Homotopy d' := E.toHomotopy
    let F₂ : d'.Homotopy d :=
      { toFun := fun w => D (unitInterval.symm w.1, w.2)
        continuous_toFun := D.continuous.comp
          ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
        map_zero_left := fun x => by
          change D (unitInterval.symm 0, x) = D (1, x)
          rw [unitInterval.symm_zero]
        map_one_left := fun x => by
          change D (unitInterval.symm 1, x) = d x
          rw [unitInterval.symm_one, hD0] }
    let F := F₁.trans F₂
    have hF (t : I) (x y : closedBall (0 : EuclideanSpace ℝ (Fin (s + 1))) 1) (hx : ‖x.1‖ = 1)
        (hy : ‖y.1‖ = 1) : F (t, x) = F (t, y) := by
      obtain ⟨z, rfl⟩ := bd x hx
      obtain ⟨z', rfl⟩ := bd y hy
      have h₁ (u : I) : F₁ (u, sphereToBall z) = F₁ (u, sphereToBall z') := by
        change E (u, sphereToBall z) = E (u, sphereToBall z')
        rw [E.eq_snd u ⟨z, rfl⟩, E.eq_snd u ⟨z', rfl⟩, hd', hd']
      have h₂ (u : I) : F₂ (u, sphereToBall z) = F₂ (u, sphereToBall z') := by
        change D (unitInterval.symm u, sphereToBall z) = D (unitInterval.symm u, sphereToBall z')
        rw [hD, hD]
        rfl
      simp only [F, ContinuousMap.Homotopy.trans_apply]
      split
      · exact h₁ _
      · exact h₂ _
    let Q : C(I × closedBall (0 : EuclideanSpace ℝ (Fin (s + 1))) 1, I × HandleSphere (s + 2)) :=
      (ContinuousMap.id I).prodMap c
    have hQ : IsQuotientMap Q :=
      IsClosedMap.isQuotientMap Q.continuous.isClosedMap Q.continuous
        (surjective_id.prodMap (surjective_diskCollapse (by omega)))
    have hfF : Function.FactorsThrough F.toContinuousMap Q := by
      rintro ⟨t, x⟩ ⟨t', y⟩ h
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      change t = t' at h₁
      subst h₁
      rcases eq_or_norm_eq_one_of_diskCollapse_eq _ h₂ with rfl | ⟨hx, hy⟩
      · rfl
      exact hF t x y hx hy
    let S := hQ.lift F.toContinuousMap hfF
    have hS (t x) : S (t, c x) = F (t, x) :=
      DFunLike.congr_fun (hQ.lift_comp F.toContinuousMap hfF) (t, x)
    refine ⟨τ', S, fun u => ?_, fun u => ?_⟩
    · obtain ⟨x, rfl⟩ := surjective_diskCollapse (s := s + 1) (by omega) u
      change S (0, c x) = j (τ' (c x))
      rw [hS, hτ']
      exact F.apply_zero x
    · obtain ⟨x, rfl⟩ := surjective_diskCollapse (s := s + 1) (by omega) u
      change S (1, c x) = τ (c x)
      rw [hS]
      exact F.apply_one x

theorem exists_homotopic_push_of_pred {N : Type u} {Z : Type w} {X : Type v} [TopologicalSpace N]
    [TopologicalSpace Z] [TopologicalSpace X] {j : C(N, Z)} {Φ : C(Z, X)} {q : ℕ}
    (hj : IsConnectedMap (q - 1) j) (β : SphereDatum Φ q) :
    ∃ γ : SphereDatum (Φ.comp j) q, (γ.push j Φ rfl).Homotopic β := by
  obtain ⟨τ', S, hS0, hS1⟩ := exists_homotopy_lift_sphere hj β.sphere
  let T : C(I × HandleSphere q, X) := ⟨fun w => Φ (S (unitInterval.symm w.1, w.2)),
    Φ.continuous.comp (S.continuous.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd))⟩
  have hT (z : HandleSphere q) : T (0, z) = β.disc (sphereToBall z) := by
    change Φ (S (unitInterval.symm 0, z)) = _
    rw [unitInterval.symm_zero, hS1, β.disc_sphere]
  obtain ⟨D, hD0, hD⟩ := exists_disc_homotopy β.disc T hT
  have hγ (z : HandleSphere q) : D (1, sphereToBall z) = Φ (j (τ' z)) := by
    rw [hD]
    change Φ (S (unitInterval.symm 1, z)) = _
    rw [unitInterval.symm_one, hS0]
  refine ⟨⟨τ', D.comp ⟨fun x => (1, x), by fun_prop⟩, hγ⟩, S,
    D.comp ⟨fun w => (unitInterval.symm w.1, w.2),
      (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩,
    hS0, hS1, fun x => ?_, fun x => ?_, fun t z => ?_⟩
  · change D (unitInterval.symm 0, x) = D (1, x)
    rw [unitInterval.symm_zero]
  · change D (unitInterval.symm 1, x) = β.disc x
    rw [unitInterval.symm_one, hD0]
  · change D (unitInterval.symm t, sphereToBall z) = Φ (S (t, z))
    rw [hD]
    change Φ (S (unitInterval.symm (unitInterval.symm t), z)) = _
    rw [unitInterval.symm_symm]

theorem exists_homotopic_push {N : Type u} {Z : Type w} {X : Type v} [TopologicalSpace N]
    [TopologicalSpace Z] [TopologicalSpace X] {j : C(N, Z)} {Φ : C(Z, X)} {q : ℕ}
    (hj : IsConnectedMap q j) (β : SphereDatum Φ q) :
    ∃ γ : SphereDatum (Φ.comp j) q, (γ.push j Φ rfl).Homotopic β :=
  exists_homotopic_push_of_pred (fun p hp => hj p (hp.trans (Nat.sub_le _ _))) β

end Novikov.WallSurgery.Normal
