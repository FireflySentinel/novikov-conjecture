module

public import Novikov.SmoothStructure.Handle.LayerBase
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Sqrt

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov

open DiffStructure EndCobordism Collaring Engulfing HandleDomain

open scoped Classical

theorem exists_bad_chart {k n q : ℕ} (h : k + n = q + 1 + 1) (c : ℝ) (hc1 : c < 1) (hn : n ≠ 0) :
    ∃ (Y : Opens (TorusDomain h)) (e : Y ≃ₜ EuclideanSpace ℝ (Fin (q + 1 + 1))),
      ContMDiff (manifoldModel (q + 1 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 1 + 1))) ∞ e ∧
      ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 1 + 1))) (manifoldModel (q + 1 + 1)) ∞ e.symm ∧
      (∀ p ∈ layerBad h c, ∃ hp : p ∈ Y, ‖e ⟨p, hp⟩‖ ≤ 1) ∧
      (∀ p ∈ Y, ‖first (torusConstraint h) p‖ < 1) ∧
      ∀ z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n), ‖z.1‖ < 2 → ‖z.2‖ < 2 →
        cover h z ∉ Y := by
  set X := EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) with hX
  set s : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ => 4 with hs
  set box : Set X := {z | ‖z.1‖ < 2 ∧ ∀ i, |z.2 i - 4| < 3 / 2} with hbox
  have boxo : IsOpen box := by
    have e : box = {z : X | ‖z.1‖ < 2} ∩ ⋂ i, {z : X | |z.2 i - 4| < 3 / 2} := by
      ext z
      simp [hbox]
    rw [e]
    exact (isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_iInter_of_finite fun i =>
      isOpen_lt (((EuclideanSpace.proj i).continuous.comp continuous_snd).sub
        continuous_const).abs continuous_const)
  set Y : Opens (TorusDomain h) := ⟨sheetDomain h s ∩ sheet h s ⁻¹' box,
    (contMDiffOn_sheet h s).continuousOn.isOpen_inter_preimage (isOpen_sheetDomain h s) boxo⟩
    with hY
  have p0 := Real.pi_pos
  have back : ∀ z ∈ box, cover h z ∈ Y ∧ sheet h s (cover h z) = z := by
    intro z hz
    have a : sheet h s (cover h z) = z :=
      sheet_cover h s hz.1 fun i => (hz.2 i).trans (by norm_num)
    have d : cover h z ∈ sheetDomain h s := by
      refine ⟨?_, fun i => ?_⟩
      · rw [first_cover h hz.1.le, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
        linarith [hz.1]
      · have a0 : angle (s i) ≠ 0 := Complex.exp_ne_zero _
        have e : second (torusConstraint h) (cover h z) i * (angle (s i))⁻¹
            = angle (z.2 i - 4) := by
          rw [second_cover, mul_inv_eq_iff_eq_mul₀ a0, ← angle_add]
          change _ = angle (z.2 i - 4 + 4)
          rw [sub_add_cancel]
        rw [e, angle, Complex.mem_slitPlane_iff_arg]
        have b := abs_lt.1 (hz.2 i)
        rw [Complex.arg_exp_mul_I, (toIocMod_eq_self _).2]
        · exact ⟨by nlinarith, Complex.exp_ne_zero _⟩
        · constructor <;> nlinarith
    exact ⟨⟨d, show sheet h s (cover h z) ∈ box by rw [a]; exact hz⟩, a⟩
  have fwd : ∀ p ∈ Y, sheet h s p ∈ box ∧ cover h (sheet h s p) = p := fun p hp =>
    ⟨hp.2, (cover_sheet h s hp.1).2⟩
  set u : ℝ → ℝ := fun a => a / Real.sqrt (9 / 4 - a ^ 2) with hu
  set ui : ℝ → ℝ := fun a => 3 / 2 * a / Real.sqrt (1 + a ^ 2) with hui
  set v : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
    fun x => (Real.sqrt (4 - ‖x‖ ^ 2))⁻¹ • x with hv
  set vi : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k) :=
    fun x => (2 / Real.sqrt (1 + ‖x‖ ^ 2)) • x with hvi
  have s1 : ∀ a : ℝ, 0 < 1 + a ^ 2 := fun a => by positivity
  have uib : ∀ a, |ui a| < 3 / 2 := by
    intro a
    have q0 := Real.sqrt_pos.2 (s1 a)
    have lt : |a| < Real.sqrt (1 + a ^ 2) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    change |3 / 2 * a / Real.sqrt (1 + a ^ 2)| < 3 / 2
    rw [abs_div, abs_mul, abs_of_pos q0, abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2),
      div_lt_iff₀ q0]
    exact mul_lt_mul_of_pos_left lt (by norm_num)
  have uui : ∀ a, u (ui a) = a := by
    intro a
    have q0 := Real.sqrt_pos.2 (s1 a)
    have e : 9 / 4 - (ui a) ^ 2 = (3 / 2 / Real.sqrt (1 + a ^ 2)) ^ 2 := by
      change 9 / 4 - (3 / 2 * a / Real.sqrt (1 + a ^ 2)) ^ 2 = _
      rw [div_pow, div_pow, Real.sq_sqrt (s1 a).le]
      field_simp
      ring
    change ui a / Real.sqrt (9 / 4 - (ui a) ^ 2) = a
    rw [e, Real.sqrt_sq (by positivity)]
    change 3 / 2 * a / Real.sqrt (1 + a ^ 2) / (3 / 2 / Real.sqrt (1 + a ^ 2)) = a
    field_simp
  have uiu : ∀ a, |a| < 3 / 2 → ui (u a) = a := by
    intro a ha
    have d : 0 < 9 / 4 - a ^ 2 := by
      have := abs_lt.1 ha
      nlinarith
    have q0 := Real.sqrt_pos.2 d
    have e : 1 + (u a) ^ 2 = (3 / 2 / Real.sqrt (9 / 4 - a ^ 2)) ^ 2 := by
      change 1 + (a / Real.sqrt (9 / 4 - a ^ 2)) ^ 2 = _
      rw [div_pow, div_pow, Real.sq_sqrt d.le, eq_div_iff d.ne', add_mul, div_mul_cancel₀ _ d.ne']
      ring
    change 3 / 2 * u a / Real.sqrt (1 + (u a) ^ 2) = a
    rw [e, Real.sqrt_sq (by positivity)]
    change 3 / 2 * (a / Real.sqrt (9 / 4 - a ^ 2)) / (3 / 2 / Real.sqrt (9 / 4 - a ^ 2)) = a
    have gen : ∀ r : ℝ, r ≠ 0 → 3 / 2 * (a / r) / (3 / 2 / r) = a := fun r hr => by field_simp
    exact gen _ q0.ne'
  have vib : ∀ x, ‖vi x‖ < 2 := by
    intro x
    have q0 := Real.sqrt_pos.2 (s1 ‖x‖)
    have lt : ‖x‖ < Real.sqrt (1 + ‖x‖ ^ 2) := by
      conv_lhs => rw [← Real.sqrt_sq (norm_nonneg x)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
    change ‖(2 / Real.sqrt (1 + ‖x‖ ^ 2)) • x‖ < 2
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_two q0.le), div_mul_eq_mul_div,
      div_lt_iff₀ q0]
    exact mul_lt_mul_of_pos_left lt two_pos
  have vvi : ∀ x, v (vi x) = x := by
    intro x
    have q0 := Real.sqrt_pos.2 (s1 ‖x‖)
    have nv : ‖vi x‖ = 2 / Real.sqrt (1 + ‖x‖ ^ 2) * ‖x‖ := by
      change ‖(2 / Real.sqrt (1 + ‖x‖ ^ 2)) • x‖ = _
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_two q0.le)]
    have e : 4 - ‖vi x‖ ^ 2 = (2 / Real.sqrt (1 + ‖x‖ ^ 2)) ^ 2 := by
      rw [nv, mul_pow, div_pow, Real.sq_sqrt (s1 ‖x‖).le]
      field_simp
      ring
    change (Real.sqrt (4 - ‖vi x‖ ^ 2))⁻¹ • vi x = x
    rw [e, Real.sqrt_sq (div_nonneg zero_le_two q0.le)]
    exact inv_smul_smul₀ (div_ne_zero two_ne_zero q0.ne') x
  have viv : ∀ x, ‖x‖ < 2 → vi (v x) = x := by
    intro x hx
    have d : 0 < 4 - ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
    have q0 := Real.sqrt_pos.2 d
    have nv : ‖v x‖ = (Real.sqrt (4 - ‖x‖ ^ 2))⁻¹ * ‖x‖ := by
      change ‖(Real.sqrt (4 - ‖x‖ ^ 2))⁻¹ • x‖ = _
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 q0.le)]
    have e : 1 + ‖v x‖ ^ 2 = (2 / Real.sqrt (4 - ‖x‖ ^ 2)) ^ 2 := by
      rw [nv, mul_pow, inv_pow, div_pow, Real.sq_sqrt d.le, inv_mul_eq_div, eq_div_iff d.ne',
        add_mul, div_mul_cancel₀ _ d.ne']
      ring
    change (2 / Real.sqrt (1 + ‖v x‖ ^ 2)) • v x = x
    rw [e, Real.sqrt_sq (div_nonneg zero_le_two q0.le)]
    change (2 / (2 / Real.sqrt (4 - ‖x‖ ^ 2))) • (Real.sqrt (4 - ‖x‖ ^ 2))⁻¹ • x = x
    rw [smul_smul]
    have : 2 / (2 / Real.sqrt (4 - ‖x‖ ^ 2)) * (Real.sqrt (4 - ‖x‖ ^ 2))⁻¹ = 1 := by
      field_simp
    rw [this, one_smul]
  set f : X → X := fun z => (v z.1, WithLp.toLp 2 fun i => u (z.2 i - 4)) with hf
  set g : X → X := fun z => (vi z.1, WithLp.toLp 2 fun i => 4 + ui (z.2 i)) with hg
  have gbox : ∀ z, g z ∈ box := fun z => ⟨vib _, fun i => by
    change |4 + ui (z.2 i) - 4| < 3 / 2
    rw [add_sub_cancel_left]
    exact uib _⟩
  have fg : ∀ z, f (g z) = z := fun z => Prod.ext (vvi _) (PiLp.ext fun i => by
    change u (4 + ui (z.2 i) - 4) = z.2 i
    rw [add_sub_cancel_left, uui])
  have gf : ∀ z ∈ box, g (f z) = z := fun z hz => Prod.ext (viv _ hz.1) (PiLp.ext fun i => by
    change 4 + ui (u (z.2 i - 4)) = z.2 i
    rw [uiu _ (hz.2 i), add_sub_cancel])
  have gs : ContDiff ℝ ∞ g := by
    have r : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : E → ℝ},
        ContDiff ℝ ∞ a → (∀ x, 0 < a x) → ContDiff ℝ ∞ fun x => Real.sqrt (a x) :=
      fun ha p => ha.sqrt fun x => (p x).ne'
    have a : ContDiff ℝ ∞ vi :=
      (contDiff_const.div (r (contDiff_const.add (contDiff_norm_sq ℝ)) fun x => s1 ‖x‖)
        fun x => (Real.sqrt_pos.2 (s1 ‖x‖)).ne').smul contDiff_id
    have b : ContDiff ℝ ∞ ui := (contDiff_const.mul contDiff_id).div
      (r (contDiff_const.add (contDiff_id.pow 2)) s1) fun x => (Real.sqrt_pos.2 (s1 x)).ne'
    exact (a.comp contDiff_fst).prodMk ((PiLp.continuousLinearEquiv 2 ℝ
      fun _ : Fin n => ℝ).symm.contDiff.comp (contDiff_pi' fun i => contDiff_const.add
        (b.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd))))
  have fs : ContDiffOn ℝ ∞ f box := by
    intro z hz
    refine ContDiffAt.contDiffWithinAt ?_
    have dx : 0 < 4 - ‖z.1‖ ^ 2 := by nlinarith [norm_nonneg z.1, hz.1]
    have a : ContDiffAt ℝ ∞ (fun z : X => v z.1) z := by
      have c : ContDiffAt ℝ ∞ (fun z : X => Real.sqrt (4 - ‖z.1‖ ^ 2)) z :=
        (contDiffAt_const.sub (contDiffAt_fst.norm_sq ℝ)).sqrt dx.ne'
      exact (c.inv (Real.sqrt_pos.2 dx).ne').smul contDiffAt_fst
    have b : ContDiffAt ℝ ∞ (fun z : X => WithLp.toLp 2 fun i => u (z.2 i - 4)) z := by
      refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ).symm.contDiff.contDiffAt.comp
        (f := fun z : X => fun i => u (z.2 i - 4)) z (contDiffAt_pi' fun i => ?_)
      have c : ContDiffAt ℝ ∞ (fun z : X => z.2 i - 4) z :=
        (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd).contDiffAt).sub
          contDiffAt_const
      have d : 0 < 9 / 4 - (z.2 i - 4) ^ 2 := by
        have := abs_lt.1 (hz.2 i)
        nlinarith
      exact c.div ((contDiffAt_const.sub (c.pow 2)).sqrt d.ne') (Real.sqrt_pos.2 d).ne'
    exact a.prodMk b
  set Lm : X ≃L[ℝ] EuclideanSpace ℝ (Fin (q + 1 + 1)) := ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
      finrank_euclideanSpace_fin, h]) with hLm
  have badsub : layerBad h c ⊆ Y := by
    intro p hp
    have lt : ‖first (torusConstraint h) p‖ < 1 := hp.2.1.trans_lt hc1
    have a4 : angle 4 = -1 := by
      rw [angle]
      have e : (4 : ℝ) * (Real.pi / 4) = Real.pi := by ring
      rw [e, Complex.exp_pi_mul_I]
    have ag : ∀ i, |Complex.arg (second (torusConstraint h) p i * (angle 4)⁻¹)|
        ≤ Real.pi / 4 := by
      intro i
      set w := second (torusConstraint h) p i * (angle 4)⁻¹ with hw
      have wv : w = -second (torusConstraint h) p i := by
        rw [hw, a4, inv_neg_one, mul_neg_one]
      have n1 : ‖w‖ = 1 := by
        rw [wv, norm_neg, norm_second h]
      have re : Real.sqrt 2 / 2 ≤ w.re := by
        rw [wv, Complex.neg_re]
        linarith [hp.2.2 i]
      have c : Real.cos (Complex.arg w) = w.re := by
        have w0 : w ≠ 0 := by
          rw [← norm_ne_zero_iff, n1]
          exact one_ne_zero
        rw [Complex.cos_arg w0, n1, div_one]
      by_contra big
      have b : Real.cos |Complex.arg w| < Real.cos (Real.pi / 4) :=
        Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (Complex.abs_arg_le_pi w)
          (not_le.1 big)
      rw [Real.cos_abs, c, Real.cos_pi_div_four] at b
      exact absurd re (not_le.2 b)
    have d : p ∈ sheetDomain h s := by
      refine ⟨lt, fun i => ?_⟩
      have w0 : second (torusConstraint h) p i * (angle 4)⁻¹ ≠ 0 := by
        rw [a4, inv_neg_one, mul_neg_one, neg_ne_zero, ← norm_ne_zero_iff, norm_second h]
        exact one_ne_zero
      change second (torusConstraint h) p i * (angle 4)⁻¹ ∈ Complex.slitPlane
      rw [Complex.mem_slitPlane_iff_arg]
      refine ⟨fun c => ?_, w0⟩
      have := ag i
      rw [c, abs_of_pos p0] at this
      linarith
    refine ⟨d, ?_, fun i => ?_⟩
    · change ‖(2 : ℝ) • first (torusConstraint h) p‖ < 2
      rw [norm_smul, Real.norm_of_nonneg zero_le_two]
      linarith [hp.2.1]
    · change |4 + 4 / Real.pi * Complex.arg (second (torusConstraint h) p i * (angle 4)⁻¹) - 4|
        < 3 / 2
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (div_pos (by norm_num) p0)]
      refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (ag i)
        (div_nonneg (by norm_num) p0.le)) ?_
      have e : 4 / Real.pi * (Real.pi / 4) = 1 := by field_simp
      rw [e]
      norm_num
  set e0 : Y → EuclideanSpace ℝ (Fin (q + 1 + 1)) := fun p => Lm (f (sheet h s p.1)) with he0
  have e0c : Continuous e0 := by
    refine Lm.continuous.comp (fs.continuousOn.comp_continuous ?_ fun p => (fwd p.1 p.2).1)
    exact (contMDiffOn_sheet h s).continuousOn.comp_continuous continuous_subtype_val
      fun p => p.2.1
  have bnd : ∃ R > 0, ∀ p : Y, p.1 ∈ layerBad h c → ‖e0 p‖ ≤ R := by
    have c : IsCompact (Subtype.val ⁻¹' layerBad h c : Set Y) := by
      have bc : IsCompact (layerBad h c) := (isClosed_layerBad h c).isCompact
      exact IsInducing.subtypeVal.isCompact_preimage' bc (by rw [Subtype.range_coe]; exact badsub)
    obtain ⟨R, hR⟩ := c.exists_bound_of_continuousOn e0c.continuousOn
    exact ⟨max R 1, lt_of_lt_of_le one_pos (le_max_right _ _),
      fun p hp => (hR p hp).trans (le_max_left _ _)⟩
  obtain ⟨R, R0, hR⟩ := bnd
  set e : Y ≃ₜ EuclideanSpace ℝ (Fin (q + 1 + 1)) :=
    { toFun := fun p => R⁻¹ • e0 p
      invFun := fun w => ⟨cover h (g (Lm.symm (R • w))), (back _ (gbox _)).1⟩
      left_inv := fun p => by
        refine Subtype.ext ?_
        change cover h (g (Lm.symm (R • R⁻¹ • e0 p))) = p.1
        rw [smul_inv_smul₀ R0.ne']
        change cover h (g (Lm.symm (Lm (f (sheet h s p.1))))) = p.1
        rw [Lm.symm_apply_apply, gf _ (fwd p.1 p.2).1, (fwd p.1 p.2).2]
      right_inv := fun w => by
        change R⁻¹ • Lm (f (sheet h s (cover h (g (Lm.symm (R • w)))))) = w
        rw [(back _ (gbox _)).2, fg, Lm.apply_symm_apply, inv_smul_smul₀ R0.ne']
      continuous_toFun := e0c.const_smul R⁻¹
      continuous_invFun := Continuous.subtype_mk ((continuous_cover h).comp
        (gs.continuous.comp (Lm.symm.continuous.comp (continuous_id.const_smul R)))) _ }
    with he
  have es : ContMDiff (manifoldModel (q + 1 + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 1 + 1))) ∞
      e := by
    have a : ContMDiff (manifoldModel (q + 1 + 1)) 𝓘(ℝ, X) ∞ (fun p : Y => sheet h s p.1) :=
      (contMDiffOn_sheet h s).comp_contMDiff contMDiff_subtype_val fun p => p.2.1
    have b : ContMDiff (manifoldModel (q + 1 + 1)) 𝓘(ℝ, X) ∞ (fun p : Y => f (sheet h s p.1)) :=
      (contMDiffOn_iff_contDiffOn.2 fs).comp_contMDiff a fun p => (fwd p.1 p.2).1
    have c : ContDiff ℝ ∞ fun w : X => R⁻¹ • Lm w := Lm.contDiff.const_smul R⁻¹
    exact c.contMDiff.comp b
  have ei : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 1 + 1))) (manifoldModel (q + 1 + 1)) ∞
      e.symm := by
    have a : ContDiff ℝ ∞ fun w => g (Lm.symm (R • w)) :=
      gs.comp (Lm.symm.contDiff.comp (contDiff_id.const_smul R))
    have b : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 1 + 1))) (manifoldModel (q + 1 + 1)) ∞
        (fun w => cover h (g (Lm.symm (R • w)))) :=
      (contMDiff_cover_on h).comp_contMDiff a.contMDiff fun w => (gbox _).1
    intro w
    have c : Continuous fun w => (e.symm w) := e.symm.continuous
    refine contMDiffAt_iff_target.2 ⟨c.continuousAt, ?_⟩
    exact (contMDiffAt_iff_target.1 (b w)).2
  refine ⟨Y, e, es, ei, fun p hp => ⟨badsub hp, ?_⟩, fun p hp => hp.1.1, fun z z1 z2 hz => ?_⟩
  · change ‖R⁻¹ • e0 ⟨p, badsub hp⟩‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 R0.le), inv_mul_le_one₀ R0]
    exact hR _ hp
  obtain ⟨i⟩ : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  obtain ⟨b, c⟩ := fwd _ hz
  have eq := (cover_eq_iff h b.1.le z1.le).1 c
  obtain ⟨m, hm⟩ := eq.2 i
  have zi : |z.2 i| < 2 := by
    have a := PiLp.norm_apply_le z.2 i
    rw [Real.norm_eq_abs] at a
    exact a.trans_lt z2
  have wi := abs_lt.1 (b.2 i)
  have zi' := abs_lt.1 zi
  have m1 : (0 : ℝ) < m := by linarith [wi.1, zi'.2]
  have m2 : (m : ℝ) < 1 := by linarith [wi.2, zi'.1]
  have m1' : 0 < m := by exact_mod_cast m1
  have m2' : m < 1 := by exact_mod_cast m2
  omega

end Novikov
