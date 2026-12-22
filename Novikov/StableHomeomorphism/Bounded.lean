module

public import Novikov.StableHomeomorphism.Stable
public import OAI.GeometricTopology.Schoenflies.BallCompression

@[expose] public section

noncomputable section

open Set Filter Topology Metric
open OAI.GeometricTopology.Schoenflies.BallCompression

namespace Novikov

theorem eq_of_integer_valued {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {f : X → ℝ}
    (hf : Continuous f) (h : ∀ x, ∃ k : ℤ, f x = k) (x y : X) : f x = f y := by
  have key : ∀ a b : X, ¬f a < f b := by
    intro a b hab
    obtain ⟨k, hk⟩ := h a
    obtain ⟨l, hl⟩ := h b
    have hkl : k < l := by
      rw [hk, hl] at hab
      exact_mod_cast hab
    have hkl' : (k : ℝ) + 1 ≤ l := by exact_mod_cast hkl
    obtain ⟨z, hz⟩ : (k : ℝ) + 1 / 2 ∈ range f :=
      intermediate_value_univ a b hf ⟨by rw [hk]; linarith, by rw [hl]; linarith⟩
    obtain ⟨j, hj⟩ := h z
    have h1 : (2 * j : ℝ) = 2 * k + 1 := by
      rw [← hj, hz]
      ring
    have h2 : 2 * j = 2 * k + 1 := by exact_mod_cast h1
    omega
  exact le_antisymm (not_lt.mp (key y x)) (not_lt.mp (key x y))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem norm_compress_sub_compress_le {a d C : ℝ} (ha : 0 < a) (had : a < d) {x y : E}
    (h : ‖y - x‖ ≤ C) :
    ‖compress a d y - compress a d x‖ ≤
      2 * C * (d + C) / (d * (d - a)) * (d - ‖compress a d x‖) := by
  have hd : 0 < d := ha.trans had
  have hC : 0 ≤ C := (norm_nonneg _).trans h
  set s : ℝ := d + max 0 (‖x‖ - a) with hs
  set t : ℝ := d + max 0 (‖y‖ - a) with ht
  have hsd : d ≤ s := le_add_of_nonneg_right (le_max_left _ _)
  have htd : d ≤ t := le_add_of_nonneg_right (le_max_left _ _)
  have hs0 : 0 < s := hd.trans_le hsd
  have ht0 : 0 < t := hd.trans_le htd
  have hxs : ‖x‖ + (d - a) ≤ s := by
    have := le_max_right 0 (‖x‖ - a)
    linarith
  have hst : |s - t| ≤ C := by
    have h1 : |s - t| ≤ |‖x‖ - ‖y‖| := by
      have h2 := abs_max_sub_max_le_abs (‖x‖ - a) (‖y‖ - a) 0
      rw [max_comm (‖x‖ - a), max_comm (‖y‖ - a)] at h2
      have h3 : s - t = max 0 (‖x‖ - a) - max 0 (‖y‖ - a) := by rw [hs, ht]; ring
      have h4 : ‖x‖ - a - (‖y‖ - a) = ‖x‖ - ‖y‖ := by ring
      rw [h3, ← h4]
      exact h2
    exact h1.trans ((abs_norm_sub_norm_le x y).trans (by rwa [norm_sub_rev]))
  have hcx : compress a d x = (d / s) • x := rfl
  have hcy : compress a d y = (d / t) • y := rfl
  have hdiff : compress a d y - compress a d x =
      (d / t) • (y - x) + (d * (s - t) / (s * t)) • x := by
    rw [hcx, hcy, smul_sub]
    have : d * (s - t) / (s * t) = d / t - d / s := by
      field_simp
    rw [this, sub_smul]
    abel
  have hnx : ‖x‖ ≤ s := le_trans (le_add_of_nonneg_right (sub_nonneg.mpr had.le)) hxs
  have h1 : ‖compress a d y - compress a d x‖ ≤ 2 * d * C / t := by
    rw [hdiff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hd.le ht0.le), Real.norm_eq_abs,
      abs_div, abs_mul, abs_of_pos hd, abs_of_pos (mul_pos hs0 ht0)]
    have h2 : d / t * ‖y - x‖ ≤ d * C / t := by
      rw [div_mul_eq_mul_div]
      gcongr
    have h3 : d * |s - t| / (s * t) * ‖x‖ ≤ d * C / t := by
      have h4 : d * |s - t| / (s * t) * ‖x‖ ≤ d * C / (s * t) * s := by
        gcongr
      refine h4.trans (le_of_eq ?_)
      field_simp
    calc _ ≤ d * C / t + d * C / t := add_le_add h2 h3
      _ = 2 * d * C / t := by ring
  have h5 : s * d ≤ t * (d + C) := by
    have h6 : s ≤ t + C := by
      have := (abs_le.mp hst).2
      linarith
    nlinarith [mul_le_mul_of_nonneg_right htd hC]
  have h7 : 2 * d * C / t ≤ 2 * C * (d + C) / s := by
    rw [div_le_div_iff₀ ht0 hs0]
    nlinarith [mul_le_mul_of_nonneg_left h5 (mul_nonneg zero_le_two hC)]
  have h8 : d * (d - a) / s ≤ d - ‖compress a d x‖ := by
    rw [hcx, norm_smul, Real.norm_of_nonneg (div_nonneg hd.le hs0.le)]
    have h9 : d - d / s * ‖x‖ = d * (s - ‖x‖) / s := by
      field_simp
    rw [h9]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hd.le) hs0.le
  have hda : 0 < d - a := sub_pos.mpr had
  have h10 : 2 * C * (d + C) / s =
      2 * C * (d + C) / (d * (d - a)) * (d * (d - a) / s) := by
    field_simp
  refine h1.trans (h7.trans (h10.le.trans ?_))
  have : 0 ≤ 2 * C * (d + C) / (d * (d - a)) := by
    have : 0 ≤ d + C := add_nonneg hd.le hC
    positivity
  exact mul_le_mul_of_nonneg_left h8 this

open scoped Classical in
def extendByIdentity (d : ℝ) (f : ball (0 : E) d → ball (0 : E) d) (y : E) : E :=
  if h : y ∈ ball (0 : E) d then f ⟨y, h⟩ else y

omit [NormedSpace ℝ E] in
theorem extendByIdentity_of_mem {d : ℝ} {f : ball (0 : E) d → ball (0 : E) d} {y : E}
    (h : y ∈ ball (0 : E) d) : extendByIdentity d f y = f ⟨y, h⟩ :=
  dite_eq_left h

omit [NormedSpace ℝ E] in
theorem extendByIdentity_of_notMem {d : ℝ} {f : ball (0 : E) d → ball (0 : E) d} {y : E}
    (h : y ∉ ball (0 : E) d) : extendByIdentity d f y = y :=
  dite_eq_right h

omit [NormedSpace ℝ E] in
theorem continuous_extendByIdentity {d K : ℝ} {f : ball (0 : E) d → ball (0 : E) d}
    (hf : Continuous f) (hK : ∀ y, ‖(f y : E) - y‖ ≤ K * (d - ‖(y : E)‖)) :
    Continuous (extendByIdentity d f) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  by_cases hz : z ∈ ball (0 : E) d
  · have h : ContinuousOn (extendByIdentity d f) (ball (0 : E) d) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine (continuous_subtype_val.comp hf).congr fun y => ?_
      exact (extendByIdentity_of_mem y.2).symm
    exact h.continuousAt (isOpen_ball.mem_nhds hz)
  have hz' : d ≤ ‖z‖ := not_lt.mp fun h => hz (mem_ball_zero_iff.mpr h)
  have h0 : Tendsto (fun y => extendByIdentity d f y - y) (𝓝 z) (𝓝 0) := by
    have hb : Tendsto (fun y : E => |K| * max 0 (d - ‖y‖)) (𝓝 z) (𝓝 0) := by
      have hc : Continuous fun y : E => |K| * max 0 (d - ‖y‖) := by fun_prop
      have := hc.tendsto z
      rwa [max_eq_left (sub_nonpos.mpr hz'), mul_zero] at this
    refine squeeze_zero_norm (fun y => ?_) hb
    by_cases hy : y ∈ ball (0 : E) d
    · rw [extendByIdentity_of_mem hy]
      refine (hK ⟨y, hy⟩).trans ?_
      have h1 : 0 ≤ d - ‖y‖ := sub_nonneg.mpr (mem_ball_zero_iff.mp hy).le
      exact (mul_le_mul_of_nonneg_right (le_abs_self K) h1).trans
        (mul_le_mul_of_nonneg_left (le_max_right _ _) (abs_nonneg K))
    · rw [extendByIdentity_of_notMem hy, sub_self, norm_zero]
      exact mul_nonneg (abs_nonneg K) (le_max_left _ _)
  have h1 := h0.add (tendsto_id (x := 𝓝 z))
  simp only [id_eq, sub_add_cancel, zero_add] at h1
  change Tendsto (extendByIdentity d f) (𝓝 z) (𝓝 (extendByIdentity d f z))
  rwa [extendByIdentity_of_notMem hz]

theorem isStableHomeomorph_of_bounded [Nontrivial E] (h : E ≃ₜ E) {C : ℝ}
    (hC : ∀ x, ‖h x - x‖ ≤ C) : IsStableHomeomorph h := by
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set a : ℝ := C + 2 with ha'
  set d : ℝ := C + 3 with hd'
  have ha : 0 < a := by positivity
  have had : a < d := by rw [ha', hd']; linarith
  have hd : 0 < d := ha.trans had
  let B : E ≃ₜ ball (0 : E) d := ballHomeomorph (E := E) ha had
  have hBa : ∀ x, (B x : E) = compress a d x := fun _ => rfl
  have key : ∀ k : E ≃ₜ E, (∀ x, ‖k x - x‖ ≤ C) →
      Continuous (extendByIdentity d fun y => B (k (B.symm y))) := by
    intro k hk
    refine continuous_extendByIdentity
      (B.continuous.comp (k.continuous.comp B.symm.continuous))
      (K := 2 * C * (d + C) / (d * (d - a))) fun y => ?_
    have h1 := norm_compress_sub_compress_le ha had (hk (B.symm y))
    have h2 : compress a d (B.symm y) = (y : E) := congrArg Subtype.val (B.apply_symm_apply y)
    rw [h2] at h1
    exact h1
  have hC' : ∀ x, ‖h.symm x - x‖ ≤ C := by
    intro x
    have h1 := hC (h.symm x)
    rwa [h.apply_symm_apply, norm_sub_rev] at h1
  have hinv : ∀ k : E ≃ₜ E, ∀ y,
      extendByIdentity d (fun z => B (k.symm (B.symm z)))
        (extendByIdentity d (fun z => B (k (B.symm z))) y) = y := by
    intro k y
    by_cases hy : y ∈ ball (0 : E) d
    · rw [extendByIdentity_of_mem hy, extendByIdentity_of_mem (Subtype.coe_prop _)]
      simp [B.symm_apply_apply, B.apply_symm_apply]
    · rw [extendByIdentity_of_notMem hy, extendByIdentity_of_notMem hy]
  let H : E ≃ₜ E :=
    { toFun := extendByIdentity d fun y => B (h (B.symm y))
      invFun := extendByIdentity d fun y => B (h.symm (B.symm y))
      left_inv := hinv h
      right_inv := fun y => by simpa only [h.symm_symm] using hinv h.symm y
      continuous_toFun := key h hC
      continuous_invFun := key h.symm hC' }
  have hH : IsStableHomeomorph H := by
    refine isStableHomeomorph_of_eqOn_id (U := (closedBall (0 : E) d)ᶜ)
      isClosed_closedBall.isOpen_compl ?_ fun y hy => ?_
    · obtain ⟨y, hy⟩ := NormedSpace.exists_lt_norm ℝ E d
      exact ⟨y, fun hmem => hy.not_ge (mem_closedBall_zero_iff.mp hmem)⟩
    · change extendByIdentity d (fun y => B (h (B.symm y))) y = y
      exact extendByIdentity_of_notMem fun h' => hy (ball_subset_closedBall h')
  refine IsStableHomeomorph.of_eqOn hH (U := ball (0 : E) 1) isOpen_ball
    (nonempty_ball.mpr one_pos) fun x hx => ?_
  have hx1 : ‖x‖ < 1 := mem_ball_zero_iff.mp hx
  have hxa : ‖x‖ ≤ a := by rw [ha']; linarith
  have hhx : ‖h x‖ ≤ a := by
    have h1 := norm_le_norm_add_norm_sub' (h x) x
    have h2 := hC x
    rw [ha']
    linarith
  have hBx : (B x : E) = x := (hBa x).trans (compress_eq_self ha had hxa)
  have hxd : x ∈ ball (0 : E) d := mem_ball_zero_iff.mpr (lt_of_le_of_lt hxa had)
  have hsymm : B.symm ⟨x, hxd⟩ = x := by
    rw [B.symm_apply_eq]
    exact Subtype.ext hBx.symm
  change h x = extendByIdentity d (fun y => B (h (B.symm y))) x
  rw [extendByIdentity_of_mem hxd, hsymm, hBa, compress_eq_self ha had hhx]

end Novikov
