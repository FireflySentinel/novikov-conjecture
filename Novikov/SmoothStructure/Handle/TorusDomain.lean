module

public import Novikov.SmoothStructure.Handle.Domain
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Metric Module Complex
open scoped Manifold ContDiff Real

namespace Novikov.HandleDomain

variable {k n q : ℕ}

def torusConstraint (h : k + n = q + 1) : Constraint k n q (Fin n → ℂ) where
  dim_eq := by
    rw [finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Complex.finrank_real_complex, smul_eq_mul]
    omega
  map z i := normSq (z i) - 1
  contDiff := by
    refine contDiff_pi' fun i => ContDiff.sub ?_ contDiff_const
    have e : (fun z : Fin n → ℂ => normSq (z i)) = fun z => ‖z i‖ ^ 2 :=
      funext fun z => normSq_eq_norm_sq _
    rw [e]
    exact (contDiff_apply ℝ (fun _ : Fin n => ℂ) i).norm_sq ℝ
  isCompact := by
    have e : {y : Fin n → ℂ | (fun i => normSq (y i) - 1) = 0}
        = univ.pi fun _ => sphere (0 : ℂ) 1 := by
      ext y
      simp only [mem_ofPred_eq, mem_univ_pi, mem_sphere_zero_iff_norm, funext_iff, Pi.zero_apply,
        sub_eq_zero, normSq_eq_norm_sq]
      exact forall_congr' fun i => by
        rw [sq_eq_one_iff]
        constructor
        · rintro (h | h)
          · exact h
          · linarith [norm_nonneg (y i)]
        · exact Or.inl
    rw [e]
    exact isCompact_univ_pi fun _ => isCompact_sphere _ _
  surjective y hy w := by
    have d : HasFDerivAt (fun z : Fin n → ℂ => fun i => normSq (z i) - 1)
        (ContinuousLinearMap.pi fun i => (2 • innerSL ℝ (y i)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℂ) i)) y := by
      refine hasFDerivAt_pi.2 fun i => ?_
      have e : (fun z : Fin n → ℂ => normSq (z i) - 1) = fun z => ‖z i‖ ^ 2 - 1 :=
        funext fun z => by rw [normSq_eq_norm_sq]
      rw [e]
      exact ((hasStrictFDerivAt_norm_sq (y i)).hasFDerivAt.comp y
        (hasFDerivAt_apply (𝕜 := ℝ) i y)).sub_const 1
    rw [d.fderiv]
    refine ⟨fun i => (w i / 2) • y i, funext fun i => ?_⟩
    have n1 : ‖y i‖ ^ 2 = 1 := by
      have := congrFun hy i
      rw [Pi.zero_apply, sub_eq_zero, normSq_eq_norm_sq] at this
      exact this
    change 2 • inner ℝ (y i) ((w i / 2) • y i) = w i
    rw [real_inner_smul_right, real_inner_self_eq_norm_sq, n1, two_smul]
    ring

abbrev TorusDomain (h : k + n = q + 1) := Carrier (torusConstraint h)

variable (h : k + n = q + 1)

def clampBall (x : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) := (max 1 ‖x‖)⁻¹ • x

theorem norm_clampBall (x : EuclideanSpace ℝ (Fin k)) : ‖clampBall x‖ ≤ 1 := by
  have m : (0 : ℝ) < max 1 ‖x‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [clampBall, norm_smul, norm_inv, Real.norm_of_nonneg m.le, inv_mul_le_one₀ m]
  exact le_max_right _ _

theorem clampBall_of_le {x : EuclideanSpace ℝ (Fin k)} (hx : ‖x‖ ≤ 1) : clampBall x = x := by
  rw [clampBall, max_eq_left hx, inv_one, one_smul]

theorem continuous_clampBall : Continuous (clampBall (k := k)) :=
  ((continuous_const.max continuous_norm).inv₀ fun _ =>
    (lt_of_lt_of_le one_pos (le_max_left _ _)).ne').smul continuous_id

def angle (s : ℝ) : ℂ := Complex.exp ((s * (π / 4) : ℝ) * I)

theorem normSq_angle (s : ℝ) : normSq (angle s) - 1 = 0 := by
  rw [normSq_eq_norm_sq, angle, norm_exp_ofReal_mul_I, one_pow, sub_self]

theorem angle_add (s t : ℝ) : angle (s + t) = angle s * angle t := by
  rw [angle, angle, angle, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem angle_eq_iff (s t : ℝ) : angle s = angle t ↔ ∃ m : ℤ, s = t + 8 * m := by
  rw [angle, angle, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun m => ?_
  have e : ((t * (π / 4) : ℝ) : ℂ) * I + (m : ℂ) * (2 * π * I)
      = (((t + 8 * m) * (π / 4) : ℝ) : ℂ) * I := by
    push_cast
    ring
  rw [e, mul_left_inj' I_ne_zero, ofReal_inj,
    mul_left_inj' (div_ne_zero Real.pi_ne_zero four_ne_zero)]

theorem continuous_angle : Continuous angle := by
  unfold angle
  fun_prop

theorem contDiff_angle : ContDiff ℝ ∞ angle := by
  have e : ContDiff ℝ ∞ Complex.exp := Complex.contDiff_exp
  exact e.comp ((ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const)).mul contDiff_const)

def cover (z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) : TorusDomain h :=
  point (torusConstraint h) (clampBall ((2 : ℝ)⁻¹ • z.1)) (fun i => angle (z.2 i))
    (norm_clampBall _) (funext fun _ => normSq_angle _)

theorem norm_half_le {x : EuclideanSpace ℝ (Fin k)} (hx : ‖x‖ ≤ 2) : ‖(2 : ℝ)⁻¹ • x‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
  linarith

theorem first_cover {z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)} (hz : ‖z.1‖ ≤ 2) :
    first (torusConstraint h) (cover h z) = (2 : ℝ)⁻¹ • z.1 := by
  rw [cover, first_point, clampBall_of_le (norm_half_le hz)]

theorem second_cover (z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    second (torusConstraint h) (cover h z) i = angle (z.2 i) := by
  rw [cover, second_point]

theorem continuous_of_first_second {X : Type*} [TopologicalSpace X] {f : X → TorusDomain h}
    (h1 : Continuous fun a => first (torusConstraint h) (f a))
    (h2 : Continuous fun a => second (torusConstraint h) (f a)) : Continuous f := by
  refine continuous_induced_rng.2 ?_
  exact ((coords k (Fin n → ℂ)).symm.continuous.comp (h1.prodMk h2)).congr fun a =>
    (coords k (Fin n → ℂ)).symm_apply_apply (f a).1

theorem continuous_cover : Continuous (cover h) := by
  refine continuous_of_first_second h ?_ ?_
  · exact (continuous_clampBall.comp (continuous_fst.const_smul (2 : ℝ)⁻¹)).congr fun z =>
      (first_point (torusConstraint h) _ _).symm
  · exact (continuous_pi fun i => continuous_angle.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_snd)).congr fun z =>
      (second_point (torusConstraint h) _ _).symm

theorem cover_eq_iff {z w : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)} (hz : ‖z.1‖ ≤ 2)
    (hw : ‖w.1‖ ≤ 2) :
    cover h z = cover h w ↔ z.1 = w.1 ∧ ∀ i, ∃ m : ℤ, z.2 i = w.2 i + 8 * m := by
  constructor
  · intro e
    have e1 := congrArg (first (torusConstraint h)) e
    rw [first_cover h hz, first_cover h hw] at e1
    refine ⟨smul_right_injective (EuclideanSpace ℝ (Fin k)) (by norm_num : (2 : ℝ)⁻¹ ≠ 0) e1,
      fun i => (angle_eq_iff _ _).1 ?_⟩
    have e2 := congrFun (congrArg (second (torusConstraint h)) e) i
    rwa [second_cover, second_cover] at e2
  · rintro ⟨e1, e2⟩
    refine ext_first_second (torusConstraint h) ?_ (funext fun i => ?_)
    · rw [first_cover h hz, first_cover h hw, e1]
    · rw [second_cover, second_cover]
      exact (angle_eq_iff _ _).2 (e2 i)

theorem norm_second (v : TorusDomain h) (i : Fin n) : ‖second (torusConstraint h) v i‖ = 1 := by
  have := congrFun (map_second (torusConstraint h) v) i
  change normSq _ - 1 = 0 at this
  rw [sub_eq_zero, normSq_eq_norm_sq, sq_eq_one_iff] at this
  rcases this with this | this
  · exact this
  · linarith [norm_nonneg (second (torusConstraint h) v i)]

def sheet (s : EuclideanSpace ℝ (Fin n)) (v : TorusDomain h) :
    EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) :=
  ((2 : ℝ) • first (torusConstraint h) v,
    WithLp.toLp 2 fun i => s i + 4 / π * arg (second (torusConstraint h) v i * (angle (s i))⁻¹))

def sheetDomain (s : EuclideanSpace ℝ (Fin n)) : Set (TorusDomain h) :=
  {v | ‖first (torusConstraint h) v‖ < 1 ∧
    ∀ i, second (torusConstraint h) v i * (angle (s i))⁻¹ ∈ slitPlane}

theorem isOpen_sheetDomain (s : EuclideanSpace ℝ (Fin n)) : IsOpen (sheetDomain h s) := by
  have e : sheetDomain h s = {v | ‖first (torusConstraint h) v‖ < 1} ∩
      ⋂ i, {v | second (torusConstraint h) v i * (angle (s i))⁻¹ ∈ slitPlane} := by
    ext v
    simp [sheetDomain]
  rw [e]
  refine (isOpen_lt (continuous_first (torusConstraint h)).norm continuous_const).inter
    (isOpen_iInter_of_finite fun i => isOpen_slitPlane.preimage ?_)
  exact ((continuous_apply i).comp (continuous_second (torusConstraint h))).mul continuous_const

theorem cover_sheet (s : EuclideanSpace ℝ (Fin n)) {v : TorusDomain h} (hv : v ∈ sheetDomain h s) :
    ‖(sheet h s v).1‖ < 2 ∧ cover h (sheet h s v) = v := by
  have n2 : ‖(sheet h s v).1‖ < 2 := by
    change ‖(2 : ℝ) • first (torusConstraint h) v‖ < 2
    rw [norm_smul, Real.norm_of_nonneg zero_le_two]
    linarith [hv.1]
  refine ⟨n2, ext_first_second (torusConstraint h) ?_ (funext fun i => ?_)⟩
  · rw [first_cover h n2.le]
    exact inv_smul_smul₀ two_ne_zero _
  · rw [second_cover]
    change angle (s i + 4 / π * arg (second (torusConstraint h) v i * (angle (s i))⁻¹)) = _
    set w := second (torusConstraint h) v i * (angle (s i))⁻¹ with hw
    have n1 : ‖w‖ = 1 := by
      rw [hw, norm_mul, norm_inv, norm_second h, angle, norm_exp_ofReal_mul_I, inv_one, mul_one]
    have e : angle (4 / π * arg w) = w := by
      have c : 4 / π * arg w * (π / 4) = arg w := by
        field_simp
      rw [angle, c]
      have := norm_mul_exp_arg_mul_I w
      rwa [n1, ofReal_one, one_mul] at this
    rw [angle_add, e, hw]
    have a0 : angle (s i) ≠ 0 := Complex.exp_ne_zero _
    field_simp

theorem sheet_cover (s : EuclideanSpace ℝ (Fin n))
    {z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)} (hz : ‖z.1‖ < 2)
    (hs : ∀ i, |z.2 i - s i| < 4) : sheet h s (cover h z) = z := by
  refine Prod.ext ?_ (PiLp.ext fun i => ?_)
  · change (2 : ℝ) • first (torusConstraint h) (cover h z) = z.1
    rw [first_cover h hz.le, smul_inv_smul₀ two_ne_zero]
  · change s i + 4 / π * arg (second (torusConstraint h) (cover h z) i * (angle (s i))⁻¹) = z.2 i
    have e : second (torusConstraint h) (cover h z) i * (angle (s i))⁻¹ = angle (z.2 i - s i) := by
      have a0 : angle (s i) ≠ 0 := Complex.exp_ne_zero _
      rw [second_cover, mul_inv_eq_iff_eq_mul₀ a0, ← angle_add, sub_add_cancel]
    have b := abs_lt.1 (hs i)
    have p := Real.pi_pos
    rw [e, angle, arg_exp_mul_I, (toIocMod_eq_self _).2]
    · field_simp
      ring
    · constructor
      · nlinarith
      · nlinarith

theorem contMDiff_cover_on :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
      (manifoldModel (q + 1)) ∞ (cover h) {z | ‖z.1‖ < 2} := by
  have o : IsOpen {z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) | ‖z.1‖ < 2} :=
    isOpen_lt continuous_fst.norm continuous_const
  set U : Opens (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) := ⟨_, o⟩ with hU
  have s : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
      (manifoldModel (q + 1)) ∞ (fun z : U => cover h z.1) := by
    refine contMDiff_of_first_second (torusConstraint h) ?_ ?_
    · have c : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) =>
          (2 : ℝ)⁻¹ • z.1 := contDiff_fst.const_smul _
      exact (c.contMDiff.comp contMDiff_subtype_val).congr fun z => first_cover h z.2.le
    · have c : ContDiff ℝ ∞ fun z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) =>
          fun i => angle (z.2 i) := contDiff_pi' fun i =>
        contDiff_angle.comp ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd)
      exact (c.contMDiff.comp contMDiff_subtype_val).congr fun z =>
        funext fun i => second_cover h z.1 i
  intro z hz
  exact ((contMDiffAt_subtype_iff (U := U) (x := ⟨z, hz⟩)).1 (s ⟨z, hz⟩)).contMDiffWithinAt

theorem contMDiffOn_sheet (s : EuclideanSpace ℝ (Fin n)) :
    ContMDiffOn (manifoldModel (q + 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) ∞ (sheet h s)
      (sheetDomain h s) := by
  intro v hv
  refine ContMDiffAt.contMDiffWithinAt ?_
  have a : ContMDiffAt (manifoldModel (q + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞
      (fun v => (2 : ℝ) • first (torusConstraint h) v) v :=
    ((contDiff_id.const_smul (2 : ℝ)).contMDiff.comp (contMDiff_first (torusConstraint h))) v
  have b : ContMDiffAt (manifoldModel (q + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞
      (fun v => WithLp.toLp 2 fun i =>
        s i + 4 / π * arg (second (torusConstraint h) v i * (angle (s i))⁻¹)) v := by
    have g : ContDiffAt ℝ ∞ (fun w : Fin n → ℂ => WithLp.toLp 2 fun i =>
        s i + 4 / π * arg (w i * (angle (s i))⁻¹)) (second (torusConstraint h) v) := by
      refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ).symm.contDiff.contDiffAt.comp
        (f := fun w : Fin n → ℂ => fun i => s i + 4 / π * arg (w i * (angle (s i))⁻¹)) _
        (contDiffAt_pi' fun i => ?_)
      have l : ContDiffAt ℝ ∞ (fun w : ℂ => arg w)
          (second (torusConstraint h) v i * (angle (s i))⁻¹) := by
        have e : (fun w : ℂ => arg w) = fun w => imCLM (Complex.log w) :=
          funext fun w => (log_im w).symm
        rw [e]
        exact imCLM.contDiff.contDiffAt.comp _ ((contDiffAt_log (hv.2 i)).restrict_scalars ℝ)
      have m : ContDiffAt ℝ ∞ (fun w : Fin n → ℂ => w i * (angle (s i))⁻¹)
          (second (torusConstraint h) v) := ((contDiff_apply ℝ (fun _ : Fin n => ℂ) i).mul contDiff_const).contDiffAt
      exact contDiffAt_const.add (contDiffAt_const.mul
        (ContDiffAt.comp (second (torusConstraint h) v)
          (f := fun w : Fin n → ℂ => w i * (angle (s i))⁻¹) l m))
    exact g.contMDiffAt.comp v (contMDiff_second (torusConstraint h) v)
  exact a.prodMk_space b

theorem exists_local_cover (z₀ : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
    (hz : ‖z₀.1‖ < 2) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
        (TorusDomain h),
      z₀ ∈ e.source ∧ ⇑e = cover h ∧ e.source ⊆ {z | ‖z.1‖ < 2} ∧
        ContMDiffOn (manifoldModel (q + 1))
          𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) ∞ e.symm e.target := by
  set S : Set (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) :=
    {z | ‖z.1‖ < 2 ∧ ∀ i, |z.2 i - z₀.2 i| < 4} ∩ cover h ⁻¹' sheetDomain h z₀.2 with hS
  have o1 : IsOpen {z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) |
      ‖z.1‖ < 2 ∧ ∀ i, |z.2 i - z₀.2 i| < 4} := by
    have e : {z : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) |
        ‖z.1‖ < 2 ∧ ∀ i, |z.2 i - z₀.2 i| < 4}
        = {z | ‖z.1‖ < 2} ∩ ⋂ i, {z | |z.2 i - z₀.2 i| < 4} := by
      ext z
      simp
    rw [e]
    exact (isOpen_lt continuous_fst.norm continuous_const).inter (isOpen_iInter_of_finite fun i =>
      isOpen_lt (((EuclideanSpace.proj i).continuous.comp continuous_snd).sub
        continuous_const).abs continuous_const)
  have So : IsOpen S := o1.inter ((isOpen_sheetDomain h z₀.2).preimage (continuous_cover h))
  set T : Set (TorusDomain h) :=
    sheetDomain h z₀.2 ∩ sheet h z₀.2 ⁻¹' {z | ‖z.1‖ < 2 ∧ ∀ i, |z.2 i - z₀.2 i| < 4} with hT
  have To : IsOpen T :=
    (contMDiffOn_sheet h z₀.2).continuousOn.isOpen_inter_preimage (isOpen_sheetDomain h z₀.2) o1
  have m0 : z₀ ∈ S := by
    refine ⟨⟨hz, fun i => by rw [sub_self, abs_zero]; norm_num⟩, ?_, fun i => ?_⟩
    · rw [first_cover h hz.le]
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹)]
      linarith
    · rw [second_cover]
      have a0 : angle (z₀.2 i) ≠ 0 := Complex.exp_ne_zero _
      rw [mul_inv_cancel₀ a0]
      exact one_mem_slitPlane
  refine ⟨{ toFun := cover h
            invFun := sheet h z₀.2
            source := S
            target := T
            map_source' := fun z hz => ⟨hz.2,
              show sheet h z₀.2 (cover h z) ∈ {z | ‖z.1‖ < 2 ∧ ∀ i, |z.2 i - z₀.2 i| < 4} by
                rw [sheet_cover h z₀.2 hz.1.1 hz.1.2]
                exact hz.1⟩
            map_target' := fun v hv => ⟨hv.2,
              show cover h (sheet h z₀.2 v) ∈ sheetDomain h z₀.2 by
                rw [(cover_sheet h z₀.2 hv.1).2]
                exact hv.1⟩
            left_inv' := fun z hz => sheet_cover h z₀.2 hz.1.1 hz.1.2
            right_inv' := fun v hv => (cover_sheet h z₀.2 hv.1).2
            open_source := So
            open_target := To
            continuousOn_toFun := (continuous_cover h).continuousOn
            continuousOn_invFun :=
              (contMDiffOn_sheet h z₀.2).continuousOn.mono inter_subset_left },
    m0, rfl, fun z hz => hz.1.1, (contMDiffOn_sheet h z₀.2).mono inter_subset_left⟩

def torusHomeomorph : closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 × (Fin n → Circle) ≃ₜ
    TorusDomain h where
  toFun p := point (torusConstraint h) p.1.1 (fun i => (p.2 i : ℂ))
    (mem_closedBall_zero_iff.1 p.1.2) (funext fun i => by
      change normSq _ - 1 = 0
      rw [Circle.normSq_coe, sub_self])
  invFun v := (⟨first (torusConstraint h) v,
    mem_closedBall_zero_iff.2 (norm_first_le (torusConstraint h) v)⟩,
    fun i => ⟨second (torusConstraint h) v i,
      mem_sphere_zero_iff_norm.2 (norm_second h v i)⟩)
  left_inv p := Prod.ext (Subtype.ext (first_point (torusConstraint h) _ _))
    (funext fun i => Circle.coe_injective
      (congrFun (second_point (torusConstraint h) _ _) i))
  right_inv v := ext_first_second (torusConstraint h) (first_point (torusConstraint h) _ _)
    (second_point (torusConstraint h) _ _)
  continuous_toFun := by
    refine continuous_of_first_second h ?_ ?_
    · exact (continuous_subtype_val.comp continuous_fst).congr fun p =>
        (first_point (torusConstraint h) _ _).symm
    · exact (continuous_pi fun i => continuous_subtype_val.comp
        ((continuous_apply i).comp continuous_snd)).congr fun p =>
        (second_point (torusConstraint h) _ _).symm
  continuous_invFun := by
    refine ((continuous_first (torusConstraint h)).subtype_mk _).prodMk (continuous_pi fun i => ?_)
    exact ((continuous_apply i).comp (continuous_second (torusConstraint h))).subtype_mk _

theorem exists_fundamentalGroup_torusDomain (v : TorusDomain h) :
    PathConnectedSpace (TorusDomain h) ∧
      Nonempty (FundamentalGroup (TorusDomain h) v ≃* Multiplicative (Fin n → ℤ)) := by
  set B := closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 with hB
  have : ContractibleSpace B :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  set c : ℝ → Circle := fun s => Circle.exp (2 * π * s) with hc
  have cc : Continuous c := Circle.exp.continuous.comp (continuous_const.mul continuous_id)
  have p2 : (0 : ℝ) < 2 * π := by positivity
  have co : IsOpenMap c :=
    isLocalHomeomorph_circleExp.isOpenMap.comp (Homeomorph.mulLeft₀ (2 * π) p2.ne').isOpenMap
  have cs : Surjective c := fun w => by
    obtain ⟨t, ht⟩ := Circle.exp_surjective w
    refine ⟨t / (2 * π), ?_⟩
    change Circle.exp (2 * π * (t / (2 * π))) = w
    rw [mul_div_cancel₀ _ p2.ne', ht]
  have ce : ∀ a b : ℝ, c a = c b ↔ ∃ m : ℤ, a = b + m := by
    intro a b
    change Circle.exp (2 * π * a) = Circle.exp (2 * π * b) ↔ _
    rw [Circle.exp_eq_exp]
    refine exists_congr fun m => ?_
    have e : 2 * π * b + m * (2 * π) = 2 * π * (b + m) := by ring
    rw [e, mul_right_inj' p2.ne']
  set π' : B × (Fin n → ℝ) → TorusDomain h :=
    fun z => torusHomeomorph h (z.1, fun i => c (z.2 i)) with hπ
  let _ : AddAction (Fin n → ℤ) (B × (Fin n → ℝ)) :=
    { vadd := fun g z => (z.1, fun i => z.2 i + g i)
      zero_vadd := fun z => Prod.ext rfl (funext fun i => by
        change z.2 i + ((0 : Fin n → ℤ) i : ℝ) = z.2 i
        rw [Pi.zero_apply, Int.cast_zero, add_zero])
      add_vadd := fun a b z => Prod.ext rfl (funext fun i => by
        change z.2 i + ((a + b) i : ℝ) = z.2 i + (b i : ℝ) + (a i : ℝ)
        rw [Pi.add_apply, Int.cast_add]
        ring) }
  have qm : IsAddQuotientCoveringMap π' (Fin n → ℤ) := by
    have po : IsOpenMap π' := (torusHomeomorph h).isOpenMap.comp
      (IsOpenMap.id.prodMap (IsOpenMap.piMap (fun _ => co) (by simp)))
    have pc : Continuous π' := (torusHomeomorph h).continuous.comp
      (continuous_fst.prodMk (continuous_pi fun i =>
        cc.comp ((continuous_apply i).comp continuous_snd)))
    have ps : Surjective π' := (torusHomeomorph h).surjective.comp
      (surjective_id.prodMap (Surjective.piMap fun _ => cs))
    refine
      { toIsQuotientMap := po.isQuotientMap pc ps
        continuous_const_vadd := fun g => continuous_fst.prodMk (continuous_pi fun i =>
          ((continuous_apply i).comp continuous_snd).add continuous_const)
        apply_eq_iff_mem_orbit := fun {a b} => ?_
        disjoint := fun z => ?_ }
    · constructor
      · intro e
        have e' := (torusHomeomorph h).injective e
        have e1 : a.1 = b.1 := (Prod.ext_iff.1 e').1
        choose g hg using fun i => (ce (a.2 i) (b.2 i)).1 (congrFun (Prod.ext_iff.1 e').2 i)
        exact ⟨g, Prod.ext e1.symm (funext fun i => (hg i).symm)⟩
      · rintro ⟨g, rfl⟩
        refine congrArg (torusHomeomorph h) (Prod.ext rfl (funext fun i => ?_))
        exact (ce _ _).2 ⟨g i, rfl⟩
    · refine ⟨univ ×ˢ (univ.pi fun i => ball (z.2 i) (1 / 2)), ?_, fun g hg => ?_⟩
      · exact prod_mem_nhds Filter.univ_mem (set_pi_mem_nhds finite_univ fun i _ =>
          ball_mem_nhds _ (by norm_num))
      · obtain ⟨_, ⟨a, ha, rfl⟩, hb⟩ := hg
        refine funext fun i => ?_
        have d1 : dist (a.2 i) (z.2 i) < 1 / 2 := ha.2 i (mem_univ i)
        have d2 : dist (a.2 i + g i) (z.2 i) < 1 / 2 := hb.2 i (mem_univ i)
        have d3 := dist_triangle_right (a.2 i + g i) (a.2 i) (z.2 i)
        rw [dist_self_add_left, Real.norm_eq_abs] at d3
        have d4 : |(g i : ℝ)| < 1 := by linarith
        exact Int.abs_lt_one_iff.1 (by exact_mod_cast d4)
  have : PathConnectedSpace B := inferInstance
  have pc' : PathConnectedSpace (TorusDomain h) := by
    have ps : Surjective π' := (torusHomeomorph h).surjective.comp
      (surjective_id.prodMap (Surjective.piMap fun _ => cs))
    exact ps.pathConnectedSpace qm.toIsQuotientMap.continuous
  obtain ⟨e, he⟩ : ∃ e, π' e = v := by
    exact (torusHomeomorph h).surjective.comp
      (surjective_id.prodMap (Surjective.piMap fun _ => cs)) v
  have := qm.fundamentalGroupEquiv (x := v) ⟨e, he⟩
  refine ⟨pc', ⟨this.trans ?_⟩⟩
  exact MulOpposite.opMulEquiv.symm

end Novikov.HandleDomain
