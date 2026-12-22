module

public import Novikov.WallSurgery.Tori.Basic
public import Novikov.HomotopySphere.Gluing
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Analysis.Calculus.ContDiff.WithLp

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (CompactManifold HandleSphere)
open _root_.Novikov.WallSurgery.Normal (ProjectionBundle StableFraming appendStab)

variable {j n : ℕ}

def seamStretch (σ : ℝ) : ℝ := σ * (1 + Real.smoothTransition ((σ - 1 / 8) * (8 / 3)))

theorem contDiff_stretch : ContDiff ℝ ∞ seamStretch :=
  contDiff_id.mul (contDiff_const.add (Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).mul contDiff_const)))

theorem hasDerivAt_stretch (σ : ℝ) : HasDerivAt seamStretch (deriv seamStretch σ) σ :=
  ((contDiff_stretch.differentiable (by simp)) σ).hasDerivAt

theorem one_le_deriv_stretch {σ : ℝ} (h : 0 ≤ σ) : 1 ≤ deriv seamStretch σ := by
  set f : ℝ → ℝ := fun s => Real.smoothTransition ((s - 1 / 8) * (8 / 3)) with hf
  have fm : Monotone f := fun a b hab =>
    Real.smoothTransition.monotone (by linarith)
  have fd : DifferentiableAt ℝ f σ :=
    ((Real.smoothTransition.contDiff (n := (1 : ℕ∞))).comp
      ((contDiff_id.sub contDiff_const).mul contDiff_const)).differentiable (by simp) σ
  have d : HasDerivAt seamStretch (1 * (1 + f σ) + σ * deriv f σ) σ :=
    (hasDerivAt_id σ).mul (fd.hasDerivAt.const_add 1)
  rw [d.deriv]
  have f0 : 0 ≤ f σ := Real.smoothTransition.nonneg _
  have f1 : 0 ≤ deriv f σ := fm.deriv_nonneg
  nlinarith [mul_nonneg h f1]

theorem stretch_of_le {σ : ℝ} (h : σ ≤ 1 / 8) : seamStretch σ = σ := by
  rw [seamStretch, Real.smoothTransition.zero_of_nonpos (by linarith), add_zero, mul_one]

theorem stretch_of_half_le {σ : ℝ} (h : 1 / 2 ≤ σ) : seamStretch σ = 2 * σ := by
  rw [seamStretch, Real.smoothTransition.one_of_one_le (by linarith)]
  ring

theorem deriv_stretch_of_neg {σ : ℝ} (h : σ < 0) : deriv seamStretch σ = 1 := by
  have e : seamStretch =ᶠ[𝓝 σ] id := by
    filter_upwards [(isOpen_Iio (a := (0 : ℝ))).mem_nhds h] with s hs
    exact stretch_of_le (le_of_lt (lt_trans hs (by norm_num)))
  rw [e.deriv_eq, deriv_id]

theorem one_le_deriv_stretch_all (σ : ℝ) : 1 ≤ deriv seamStretch σ := by
  rcases le_or_gt 0 σ with h | h
  · exact one_le_deriv_stretch h
  · exact (deriv_stretch_of_neg h).ge

theorem strictMono_stretch : StrictMono seamStretch :=
  strictMono_of_deriv_pos fun σ => lt_of_lt_of_le one_pos (one_le_deriv_stretch_all σ)

theorem le_stretch {σ : ℝ} (h : 0 ≤ σ) : σ ≤ seamStretch σ := by
  have := Real.smoothTransition.nonneg ((σ - 1 / 8) * (8 / 3))
  rw [seamStretch]
  nlinarith [mul_nonneg h this]

theorem surjective_stretch : Surjective seamStretch := by
  refine contDiff_stretch.continuous.surjective ?_ ?_
  · refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    exact le_stretch hs
  · refine tendsto_atBot_mono' atBot ?_ tendsto_id
    filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
    exact (stretch_of_le (le_trans hs (by norm_num))).le

def stretchHomeomorph : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective seamStretch strictMono_stretch surjective_stretch).toHomeomorph

def seamSqueeze (s : ℝ) : ℝ := stretchHomeomorph.symm s

theorem stretch_squeeze (s : ℝ) : seamStretch (seamSqueeze s) = s := stretchHomeomorph.apply_symm_apply s

theorem squeeze_stretch (σ : ℝ) : seamSqueeze (seamStretch σ) = σ := stretchHomeomorph.symm_apply_apply σ

theorem contDiff_squeeze : ContDiff ℝ ∞ seamSqueeze :=
  stretchHomeomorph.contDiff_symm_deriv (f' := deriv seamStretch)
    (fun x => (lt_of_lt_of_le one_pos (one_le_deriv_stretch_all x)).ne') hasDerivAt_stretch
    contDiff_stretch

theorem strictMono_squeeze : StrictMono seamSqueeze := fun a b h =>
  strictMono_stretch.lt_iff_lt.1 (by rwa [stretch_squeeze, stretch_squeeze])

theorem stretch_zero : seamStretch 0 = 0 := stretch_of_le (by norm_num)

theorem stretch_half : seamStretch (1 / 2) = 1 := by
  rw [stretch_of_half_le le_rfl]
  norm_num

theorem squeeze_zero' : seamSqueeze 0 = 0 := by
  conv_lhs => rw [← stretch_zero]
  exact squeeze_stretch 0

theorem squeeze_one : seamSqueeze 1 = 1 / 2 := by
  conv_lhs => rw [← stretch_half]
  exact squeeze_stretch _

theorem squeeze_of_le {s : ℝ} (h : s ≤ 1 / 8) : seamSqueeze s = s := by
  conv_lhs => rw [← stretch_of_le h]
  exact squeeze_stretch s

def shrinkFactor (r : ℝ) : ℝ := (1 - seamStretch (2 * (1 - max r (3 / 4))) / 2) / max r (3 / 4)

def growFactor (ρ : ℝ) : ℝ := (1 - seamSqueeze (2 * (1 - max ρ (1 / 2))) / 2) / max ρ (1 / 2)

theorem max_shrink_pos (r : ℝ) : 0 < max r (3 / 4) :=
  lt_of_lt_of_le (by norm_num) (le_max_right _ _)

theorem max_grow_pos (ρ : ℝ) : 0 < max ρ (1 / 2) :=
  lt_of_lt_of_le (by norm_num) (le_max_right _ _)

theorem continuous_shrinkFactor : Continuous shrinkFactor := by
  have m : Continuous fun r : ℝ => max r (3 / 4) := continuous_id.max continuous_const
  refine (continuous_const.sub ((contDiff_stretch.continuous.comp
    (continuous_const.mul (continuous_const.sub m))).div_const 2)).div m fun r => ?_
  exact (max_shrink_pos r).ne'

theorem continuous_growFactor : Continuous growFactor := by
  have m : Continuous fun ρ : ℝ => max ρ (1 / 2) := continuous_id.max continuous_const
  refine (continuous_const.sub ((contDiff_squeeze.continuous.comp
    (continuous_const.mul (continuous_const.sub m))).div_const 2)).div m fun ρ => ?_
  exact (max_grow_pos ρ).ne'

theorem shrinkFactor_pos (r : ℝ) : 0 < shrinkFactor r := by
  refine div_pos ?_ (max_shrink_pos r)
  have h : (3 / 4 : ℝ) ≤ max r (3 / 4) := le_max_right _ _
  have := strictMono_stretch.monotone (show 2 * (1 - max r (3 / 4)) ≤ 1 / 2 by linarith)
  rw [stretch_half] at this
  linarith

theorem growFactor_pos (ρ : ℝ) : 0 < growFactor ρ := by
  refine div_pos ?_ (max_grow_pos ρ)
  have h : (1 / 2 : ℝ) ≤ max ρ (1 / 2) := le_max_right _ _
  have := strictMono_squeeze.monotone (show 2 * (1 - max ρ (1 / 2)) ≤ 1 by linarith)
  rw [squeeze_one] at this
  linarith

theorem shrinkFactor_of_le {r : ℝ} (h : r ≤ 3 / 4) : shrinkFactor r = 2 / 3 := by
  rw [shrinkFactor, max_eq_right h, show (2 : ℝ) * (1 - 3 / 4) = 1 / 2 by norm_num, stretch_half]
  norm_num

theorem shrinkFactor_mul {r : ℝ} (h : 3 / 4 ≤ r) :
    shrinkFactor r * r = 1 - seamStretch (2 * (1 - r)) / 2 := by
  have : r ≠ 0 := by linarith
  rw [shrinkFactor, max_eq_left h, div_mul_cancel₀ _ this]

theorem growFactor_of_le {ρ : ℝ} (h : ρ ≤ 1 / 2) : growFactor ρ = 3 / 2 := by
  rw [growFactor, max_eq_right h, show (2 : ℝ) * (1 - 1 / 2) = 1 by norm_num, squeeze_one]
  norm_num

theorem growFactor_mul {ρ : ℝ} (h : 1 / 2 ≤ ρ) :
    growFactor ρ * ρ = 1 - seamSqueeze (2 * (1 - ρ)) / 2 := by
  have : ρ ≠ 0 := by linarith
  rw [growFactor, max_eq_left h, div_mul_cancel₀ _ this]

theorem half_le_shrink {r : ℝ} (h : 3 / 4 ≤ r) : 1 / 2 ≤ shrinkFactor r * r := by
  rw [shrinkFactor_mul h]
  have := strictMono_stretch.monotone (show 2 * (1 - r) ≤ 1 / 2 by linarith)
  rw [stretch_half] at this
  linarith

theorem le_grow {ρ : ℝ} (h : 1 / 2 ≤ ρ) : 3 / 4 ≤ growFactor ρ * ρ := by
  rw [growFactor_mul h]
  have := strictMono_squeeze.monotone (show 2 * (1 - ρ) ≤ 1 by linarith)
  rw [squeeze_one] at this
  linarith

theorem grow_shrink (r : ℝ) : growFactor (shrinkFactor r * r) * shrinkFactor r = 1 := by
  rcases le_or_gt r (3 / 4) with h | h
  · rw [shrinkFactor_of_le h, growFactor_of_le (by linarith)]
    norm_num
  · have r0 : r ≠ 0 := by linarith
    have p := half_le_shrink h.le
    have e : growFactor (shrinkFactor r * r) * (shrinkFactor r * r) = r := by
      rw [growFactor_mul p, shrinkFactor_mul h.le,
        show 2 * (1 - (1 - seamStretch (2 * (1 - r)) / 2)) = seamStretch (2 * (1 - r)) by ring,
        squeeze_stretch]
      ring
    rw [← mul_assoc] at e
    exact mul_right_cancel₀ r0 (e.trans (one_mul r).symm)

theorem shrink_grow (ρ : ℝ) : shrinkFactor (growFactor ρ * ρ) * growFactor ρ = 1 := by
  rcases le_or_gt ρ (1 / 2) with h | h
  · rw [growFactor_of_le h, shrinkFactor_of_le (by linarith)]
    norm_num
  · have r0 : ρ ≠ 0 := by linarith
    have p := le_grow h.le
    have e : shrinkFactor (growFactor ρ * ρ) * (growFactor ρ * ρ) = ρ := by
      rw [shrinkFactor_mul p, growFactor_mul h.le,
        show 2 * (1 - (1 - seamSqueeze (2 * (1 - ρ)) / 2)) = seamSqueeze (2 * (1 - ρ)) by ring,
        stretch_squeeze]
      ring
    rw [← mul_assoc] at e
    exact mul_right_cancel₀ r0 (e.trans (one_mul ρ).symm)

def radialScale (κ : ℝ → ℝ) (v : EuclideanSpace ℝ (Fin j)) : EuclideanSpace ℝ (Fin j) :=
  κ ‖v‖ • v

theorem norm_radialScale {κ : ℝ → ℝ} (hκ : ∀ r, 0 < κ r) (v : EuclideanSpace ℝ (Fin j)) :
    ‖radialScale κ v‖ = κ ‖v‖ * ‖v‖ := by
  rw [radialScale, norm_smul, Real.norm_of_nonneg (hκ _).le]

theorem radialScale_cancel {κ κ' : ℝ → ℝ} (hκ : ∀ r, 0 < κ r)
    (h : ∀ r, κ' (κ r * r) * κ r = 1) (v : EuclideanSpace ℝ (Fin j)) :
    radialScale κ' (radialScale κ v) = v := by
  change κ' ‖radialScale κ v‖ • (κ ‖v‖ • v) = v
  rw [norm_radialScale hκ, smul_smul, h, one_smul]

def shrinkBall (v : Disc j) : Disc j :=
  ⟨radialScale shrinkFactor v.1, by
    rw [mem_closedBall_zero_iff, norm_radialScale shrinkFactor_pos]
    have h1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.1 v.2
    rcases le_total ‖v.1‖ (3 / 4) with h | h
    · rw [shrinkFactor_of_le h]
      linarith
    · rw [shrinkFactor_mul h]
      have := strictMono_stretch.monotone (show 0 ≤ 2 * (1 - ‖v.1‖) by linarith)
      rw [stretch_zero] at this
      linarith⟩

def growBall (v : Disc j) : Disc j :=
  ⟨radialScale growFactor v.1, by
    rw [mem_closedBall_zero_iff, norm_radialScale growFactor_pos]
    have h1 : ‖v.1‖ ≤ 1 := mem_closedBall_zero_iff.1 v.2
    rcases le_total ‖v.1‖ (1 / 2) with h | h
    · rw [growFactor_of_le h]
      linarith
    · rw [growFactor_mul h]
      have := strictMono_squeeze.monotone (show 0 ≤ 2 * (1 - ‖v.1‖) by linarith)
      rw [squeeze_zero'] at this
      linarith⟩

def shrinkTarget (j n : ℕ) : Target j n ≃ₜ Target j n :=
  Homeomorph.prodCongr
    { toFun := shrinkBall
      invFun := growBall
      left_inv := fun v => Subtype.ext (radialScale_cancel shrinkFactor_pos
        grow_shrink v.1)
      right_inv := fun v => Subtype.ext (radialScale_cancel growFactor_pos
        shrink_grow v.1)
      continuous_toFun := Continuous.subtype_mk ((continuous_shrinkFactor.comp
        continuous_subtype_val.norm).smul continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk ((continuous_growFactor.comp
        continuous_subtype_val.norm).smul continuous_subtype_val) _ }
    (Homeomorph.refl (Torus n))

theorem shrinkTarget_fst (z : Target j n) :
    ((shrinkTarget j n z).1 : EuclideanSpace ℝ (Fin j)) = radialScale shrinkFactor z.1.1 := rfl

theorem shrinkTarget_symm_fst (z : Target j n) :
    (((shrinkTarget j n).symm z).1 : EuclideanSpace ℝ (Fin j)) = radialScale growFactor z.1.1 := rfl

theorem shrinkTarget_of_norm_one (z : Target j n) (h : ‖(z.1 : EuclideanSpace ℝ (Fin j))‖ = 1) :
    shrinkTarget j n z = z := by
  refine Prod.ext (Subtype.ext ?_) rfl
  rw [shrinkTarget_fst, radialScale, h, shrinkFactor, max_eq_left (by norm_num), sub_self,
    mul_zero, stretch_zero, zero_div, sub_zero, div_one, one_smul]

def halfInterval (s : unitInterval) : unitInterval :=
  projIcc 0 1 zero_le_one (seamSqueeze s)

theorem squeeze_mem (s : unitInterval) : 0 ≤ seamSqueeze s ∧ seamSqueeze s ≤ 1 / 2 := by
  have h0 : (0 : ℝ) ≤ s := s.2.1
  have h1 : (s : ℝ) ≤ 1 := s.2.2
  have a := strictMono_squeeze.monotone h0
  have b := strictMono_squeeze.monotone h1
  rw [squeeze_zero'] at a
  rw [squeeze_one] at b
  exact ⟨a, b⟩

theorem coe_halfInterval (s : unitInterval) : (halfInterval s : ℝ) = seamSqueeze s := by
  have m := squeeze_mem s
  rw [halfInterval, projIcc_of_mem zero_le_one ⟨m.1, by linarith [m.2]⟩]

def twiceInterval (s : unitInterval) : unitInterval :=
  projIcc 0 1 zero_le_one (seamStretch s)

theorem coe_twiceInterval {s : unitInterval} (h : (s : ℝ) ≤ 1 / 2) :
    (twiceInterval s : ℝ) = seamStretch s := by
  have h0 : (0 : ℝ) ≤ s := s.2.1
  have a := strictMono_stretch.monotone h0
  have b := strictMono_stretch.monotone h
  rw [stretch_zero] at a
  rw [stretch_half] at b
  rw [twiceInterval, projIcc_of_mem zero_le_one ⟨a, b⟩]

theorem contMDiffAt_interval_map {c : ℝ → ℝ} (hc : ContDiff ℝ ∞ c) {s : unitInterval}
    (h : c s ∈ Icc (0 : ℝ) 1)
    (near : ∀ᶠ t : unitInterval in 𝓝 s, c t ∈ Icc (0 : ℝ) 1) :
    ContMDiffAt (𝓡∂ 1) (𝓡∂ 1) ∞ (fun t : unitInterval => projIcc 0 1 zero_le_one (c t)) s := by
  have v : ContMDiff (𝓡∂ 1) 𝓘(ℝ) ∞ fun t : unitInterval => c t :=
    hc.contMDiff.comp contMDiff_subtypeVal_Icc
  exact ((contMDiffOn_projIcc (x := 0) (y := 1) (n := ∞) _ h).comp s
    (v.contMDiffAt.contMDiffWithinAt (s := {t : unitInterval | c t ∈ Icc (0 : ℝ) 1}))
    fun t ht => ht).contMDiffAt near
variable {O : Opens (HandleSphere j)}

def halveCollar (a : collarDomain j n O) : collarDomain j n O :=
  ⟨(a.1.1, a.1.2.1, halfInterval a.1.2.2), a.2.1, by
    change (halfInterval a.1.2.2 : ℝ) < 1
    rw [coe_halfInterval]
    exact lt_of_le_of_lt (squeeze_mem _).2 (by norm_num)⟩

def doubleCollar (a₀ a : collarDomain j n O) : collarDomain j n O := by
  classical
  exact if h : (a.1.2.2 : ℝ) < 1 / 2 then
    ⟨(a.1.1, a.1.2.1, twiceInterval a.1.2.2), a.2.1, by
      change (twiceInterval a.1.2.2 : ℝ) < 1
      rw [coe_twiceInterval h.le, ← stretch_half]
      exact strictMono_stretch h⟩
  else a₀

theorem doubleCollar_val (a₀ a : collarDomain j n O) (h : (a.1.2.2 : ℝ) < 1 / 2) :
    (doubleCollar a₀ a).1 = (a.1.1, a.1.2.1, twiceInterval a.1.2.2) := by
  classical
  rw [doubleCollar, dite_eq_left h]

theorem halveCollar_lt (a : collarDomain j n O) : ((halveCollar a).1.2.2 : ℝ) < 1 / 2 := by
  change (halfInterval a.1.2.2 : ℝ) < 1 / 2
  rw [coe_halfInterval, ← squeeze_one]
  exact strictMono_squeeze a.2.2

theorem doubleCollar_halveCollar (a₀ a : collarDomain j n O) :
    doubleCollar a₀ (halveCollar a) = a := by
  refine Subtype.ext ?_
  rw [doubleCollar_val _ _ (halveCollar_lt a)]
  refine Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))
  change (twiceInterval (halfInterval a.1.2.2) : ℝ) = a.1.2.2
  rw [coe_twiceInterval (by
    have := halveCollar_lt a
    exact this.le), coe_halfInterval, stretch_squeeze]

theorem halveCollar_doubleCollar (a₀ a : collarDomain j n O) (h : (a.1.2.2 : ℝ) < 1 / 2) :
    halveCollar (doubleCollar a₀ a) = a := by
  refine Subtype.ext ?_
  change ((doubleCollar a₀ a).1.1, (doubleCollar a₀ a).1.2.1,
    halfInterval (doubleCollar a₀ a).1.2.2) = a.1
  rw [doubleCollar_val _ _ h]
  refine Prod.ext rfl (Prod.ext rfl (Subtype.ext ?_))
  change (halfInterval (twiceInterval a.1.2.2) : ℝ) = a.1.2.2
  rw [coe_halfInterval, coe_twiceInterval h.le, squeeze_stretch]

theorem contMDiff_handleSphere_val (j : ℕ) :
    ContMDiff (𝓡 (j - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) ∞
      (Subtype.val : HandleSphere j → EuclideanSpace ℝ (Fin j)) := by
  cases j with
  | zero =>
    exact fun c => (contMDiffAt_const (c := (0 : EuclideanSpace ℝ (Fin 0)))).congr_of_eventuallyEq
      (Eventually.of_forall fun c => Subsingleton.elim _ _)
  | succ j =>
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (j + 1))) = j + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    exact contMDiff_coe_sphere (n := j) (m := ∞)

theorem contMDiffAt_collarInterval (a : collarDomain j n O) (f : unitInterval → unitInterval)
    (hf : ContMDiffAt (𝓡∂ 1) (𝓡∂ 1) ∞ f a.1.2.2) :
    ContMDiffAt (collarModel j n) (collarModel j n) ∞
      (fun b : collarDomain j n O => (b.1.1, b.1.2.1, f b.1.2.2)) a := by
  have v : ContMDiff (collarModel j n) (collarModel j n) ∞
      (Subtype.val : collarDomain j n O → _) := contMDiff_subtype_val
  have p1 : ContMDiffAt (collarModel j n) (𝓡 (j - 1)) ∞
      (fun b : collarDomain j n O => b.1.1) a := contMDiffAt_fst.comp a v.contMDiffAt
  have p2 : ContMDiffAt (collarModel j n) 𝓘(ℝ, Fin n → ℝ) ∞
      (fun b : collarDomain j n O => b.1.2.1) a :=
    contMDiffAt_fst.comp a (contMDiffAt_snd.comp a v.contMDiffAt)
  have p3 : ContMDiffAt (collarModel j n) (𝓡∂ 1) ∞
      (fun b : collarDomain j n O => b.1.2.2) a :=
    contMDiffAt_snd.comp a (contMDiffAt_snd.comp a v.contMDiffAt)
  exact p1.prodMk (p2.prodMk (ContMDiffAt.comp (g := f) a hf p3))

theorem isLocalDiffeomorphAt_halveCollar (a : collarDomain j n O) :
    IsLocalDiffeomorphAt (collarModel j n) (collarModel j n) ∞ (halveCollar (j := j) (n := n))
      a := by
  have half : IsOpen {b : collarDomain j n O | (b.1.2.2 : ℝ) < 1 / 2} :=
    isOpen_lt (continuous_subtype_val.comp (continuous_snd.comp
      (continuous_snd.comp continuous_subtype_val))) continuous_const
  have smooth : ContMDiff (collarModel j n) (collarModel j n) ∞
      (halveCollar (j := j) (n := n) (O := O)) := fun b => by
    refine HomotopySphere.contMDiffAt_opens (contMDiffAt_collarInterval b halfInterval ?_)
    refine contMDiffAt_interval_map contDiff_squeeze
      ⟨(squeeze_mem _).1, le_trans (squeeze_mem _).2 (by norm_num)⟩
      (Eventually.of_forall fun t => ⟨(squeeze_mem t).1, le_trans (squeeze_mem t).2 (by norm_num)⟩)
  have inverse : ContMDiffOn (collarModel j n) (collarModel j n) ∞ (doubleCollar a)
      {b : collarDomain j n O | (b.1.2.2 : ℝ) < 1 / 2} := fun b hb => by
    refine ContMDiffAt.contMDiffWithinAt ?_
    have d : ContMDiffAt (𝓡∂ 1) (𝓡∂ 1) ∞ twiceInterval b.1.2.2 := by
      have h1 : (b.1.2.2 : ℝ) < 1 / 2 := hb
      have mem (t : unitInterval) (ht : (t : ℝ) < 1 / 2) : seamStretch t ∈ Icc (0 : ℝ) 1 := by
        have a := strictMono_stretch.monotone t.2.1
        have b := strictMono_stretch.monotone ht.le
        rw [stretch_zero] at a
        rw [stretch_half] at b
        exact ⟨a, b⟩
      have o : IsOpen {t : unitInterval | (t : ℝ) < 1 / 2} :=
        isOpen_lt continuous_subtype_val continuous_const
      refine contMDiffAt_interval_map contDiff_stretch (mem _ h1) ?_
      filter_upwards [o.mem_nhds h1] with t ht
      exact mem t ht
    refine HomotopySphere.contMDiffAt_opens
      ((contMDiffAt_collarInterval b twiceInterval d).congr_of_eventuallyEq ?_)
    filter_upwards [half.mem_nhds hb] with c hc
    exact doubleCollar_val a c hc
  let Φ : PartialDiffeomorph (collarModel j n) (collarModel j n) (collarDomain j n O)
      (collarDomain j n O) ∞ :=
    { toFun := halveCollar
      invFun := doubleCollar a
      source := univ
      target := {b | (b.1.2.2 : ℝ) < 1 / 2}
      map_source' := fun b _ => halveCollar_lt b
      map_target' := fun _ _ => mem_univ _
      left_inv' := fun b _ => doubleCollar_halveCollar a b
      right_inv' := fun b hb => halveCollar_doubleCollar a b hb
      open_source := isOpen_univ
      open_target := half
      contMDiffOn_toFun := smooth.contMDiffOn
      contMDiffOn_invFun := inverse }
  exact Φ.isLocalDiffeomorphAt _ _ _ (mem_univ a)

def shrinkWeight (r : ℝ) : ℝ := max 0 (min 1 (16 * r - 12))

def radialDerivative (r : ℝ) : ℝ := deriv seamStretch (2 * (1 - r))

def shrinkDerivative (v : Fin j → ℝ) : (Fin j → ℝ) →L[ℝ] (Fin j → ℝ) :=
  let r := ‖WithLp.toLp 2 v‖
  let r' := max r (3 / 4)
  (1 + shrinkWeight r * (shrinkFactor r' - 1)) • ContinuousLinearMap.id ℝ (Fin j → ℝ) +
    (shrinkWeight r * (radialDerivative r' - shrinkFactor r') * (r' ^ 2)⁻¹) •
      (∑ i, v i • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin j => ℝ) i).smulRight v

theorem shrinkDerivative_apply (v w : Fin j → ℝ) :
    shrinkDerivative v w =
      (1 + shrinkWeight ‖WithLp.toLp 2 v‖ * (shrinkFactor (max ‖WithLp.toLp 2 v‖ (3 / 4)) - 1)) •
          w +
        (shrinkWeight ‖WithLp.toLp 2 v‖ * (radialDerivative (max ‖WithLp.toLp 2 v‖ (3 / 4)) -
          shrinkFactor (max ‖WithLp.toLp 2 v‖ (3 / 4))) * ((max ‖WithLp.toLp 2 v‖ (3 / 4)) ^ 2)⁻¹ *
          ∑ i, v i * w i) • v := by
  simp only [shrinkDerivative, _root_.add_apply, _root_.smul_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, _root_.sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, smul_smul]

theorem shrinkFactor_le_one (r : ℝ) (h : 3 / 4 ≤ r) : shrinkFactor r ≤ 1 := by
  have r0 : (0 : ℝ) < r := lt_of_lt_of_le (by norm_num) h
  refine le_of_mul_le_mul_right ?_ r0
  rw [shrinkFactor_mul h, one_mul]
  rcases le_or_gt r 1 with h1 | h1
  · have := le_stretch (σ := 2 * (1 - r)) (by linarith)
    linarith
  · rw [stretch_of_le (by linarith)]
    linarith

theorem continuous_shrinkDerivative : Continuous (shrinkDerivative (j := j)) := by
  have r : Continuous fun v : Fin j → ℝ => ‖WithLp.toLp 2 v‖ := (PiLp.continuous_toLp 2 _).norm
  have r' : Continuous fun v : Fin j → ℝ => max ‖WithLp.toLp 2 v‖ (3 / 4) := r.max continuous_const
  have w : Continuous fun v : Fin j → ℝ => shrinkWeight ‖WithLp.toLp 2 v‖ :=
    continuous_const.max (continuous_const.min ((continuous_const.mul r).sub continuous_const))
  have κ : Continuous fun v : Fin j → ℝ => shrinkFactor (max ‖WithLp.toLp 2 v‖ (3 / 4)) :=
    continuous_shrinkFactor.comp r'
  have dc : Continuous (deriv seamStretch) := contDiff_stretch.continuous_deriv (by simp)
  have l : Continuous fun v : Fin j → ℝ => radialDerivative (max ‖WithLp.toLp 2 v‖ (3 / 4)) :=
    dc.comp (continuous_const.mul (continuous_const.sub r'))
  refine ((continuous_const.add (w.mul (κ.sub continuous_const))).smul continuous_const).add ?_
  refine ((w.mul (l.sub κ)).mul ((r'.pow 2).inv₀ fun v =>
    (pow_pos (max_shrink_pos _) 2).ne')).smul ?_
  refine continuous_clm_apply.2 fun u => ?_
  simp only [ContinuousLinearMap.smulRight_apply, _root_.sum_apply,
    _root_.smul_apply, ContinuousLinearMap.proj_apply]
  fun_prop

theorem bijective_shrinkDerivative (v : Fin j → ℝ) : Bijective (shrinkDerivative v) := by
  set r := ‖WithLp.toLp 2 v‖ with hr
  set r' := max r (3 / 4) with hr'
  have r'pos : 0 < r' := max_shrink_pos _
  have w0 : 0 ≤ shrinkWeight r := le_max_left _ _
  have w1 : shrinkWeight r ≤ 1 := max_le zero_le_one (min_le_left _ _)
  have κ0 : 0 < shrinkFactor r' := shrinkFactor_pos _
  have κ1 : shrinkFactor r' ≤ 1 := shrinkFactor_le_one _ (le_max_right _ _)
  have l1 : 1 ≤ radialDerivative r' := one_le_deriv_stretch_all _
  set β := 1 + shrinkWeight r * (shrinkFactor r' - 1) with hβ
  have βpos : 0 < β := by
    have e : β = (1 - shrinkWeight r) + shrinkWeight r * shrinkFactor r' := by rw [hβ]; ring
    rw [e]
    rcases lt_or_ge (shrinkWeight r) 1 with h | h
    · have := mul_nonneg w0 κ0.le
      linarith
    · have e1 : shrinkWeight r = 1 := le_antisymm w1 h
      rw [e1]
      linarith
  set γ := shrinkWeight r * (radialDerivative r' - shrinkFactor r') * (r' ^ 2)⁻¹ with hγ
  have γ0 : 0 ≤ γ :=
    mul_nonneg (mul_nonneg w0 (by linarith)) (inv_nonneg.2 (pow_nonneg r'pos.le 2))
  have inj : Injective (shrinkDerivative v) := by
    refine (injective_iff_map_eq_zero (shrinkDerivative v)).2 fun u hu => ?_
    rw [shrinkDerivative_apply, ← hr, ← hr', ← hβ, ← hγ] at hu
    have dot : β * (∑ i, v i * u i) + γ * (∑ i, v i * u i) * (∑ i, v i ^ 2) = 0 := by
      have h := congrArg (fun z : Fin j → ℝ => ∑ i, v i * z i) hu
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero] at h
      have e : ∀ i, v i * (β * u i + γ * (∑ i, v i * u i) * v i) =
          β * (v i * u i) + γ * (∑ i, v i * u i) * v i ^ 2 := fun i => by ring
      rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.mul_sum] at h
      exact h
    have sq : 0 ≤ ∑ i, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    have zero : ∑ i, v i * u i = 0 := by
      have : (β + γ * ∑ i, v i ^ 2) * (∑ i, v i * u i) = 0 := by linear_combination dot
      exact (mul_eq_zero.1 this).resolve_left (by
        have := mul_nonneg γ0 sq
        linarith)
    rw [zero, mul_zero, zero_smul, add_zero] at hu
    exact (smul_eq_zero.1 hu).resolve_left βpos.ne'
  exact ⟨inj, (LinearMap.injective_iff_surjective (f := (shrinkDerivative v).toLinearMap)).1 inj⟩

theorem hasFDerivAt_shrink {v : Fin j → ℝ} (hv : 13 / 16 < ‖WithLp.toLp 2 v‖) :
    HasFDerivAt (fun u : Fin j → ℝ => shrinkFactor ‖WithLp.toLp 2 u‖ • u) (shrinkDerivative v)
      v := by
  set S : (Fin j → ℝ) → ℝ := fun u => ∑ i, u i ^ 2 with hS
  have norm (u : Fin j → ℝ) : ‖WithLp.toLp 2 u‖ = √(S u) := by
    rw [EuclideanSpace.norm_eq]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs])
  have Spos : 0 < S v := by
    have h := hv
    rw [norm] at h
    exact Real.sqrt_pos.1 (lt_trans (by norm_num) h)
  have dS : HasFDerivAt S (∑ i, (2 * v i) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin j => ℝ) i) v := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin j => ℝ) i v).pow 2
    simpa [pow_one, two_smul, two_mul, add_smul] using this
  have dn := dS.sqrt Spos.ne'
  have near : ∀ᶠ u in 𝓝 v, shrinkFactor ‖WithLp.toLp 2 u‖ • u =
      ((1 - seamStretch (2 * (1 - √(S u))) / 2) / √(S u)) • u := by
    have c : Continuous fun u : Fin j → ℝ => ‖WithLp.toLp 2 u‖ := (PiLp.continuous_toLp 2 _).norm
    filter_upwards [(isOpen_lt continuous_const c).mem_nhds hv] with u hu
    have hu' : 3 / 4 ≤ ‖WithLp.toLp 2 u‖ := le_of_lt (lt_trans (by norm_num) hu)
    rw [shrinkFactor, max_eq_left hu', norm]
  have q0 : √(S v) ≠ 0 := (Real.sqrt_pos.2 Spos).ne'
  set r := √(S v) with hr
  have inner : HasDerivAt (fun t : ℝ => 2 * (1 - t)) (-2) r := by
    have := ((hasDerivAt_id r).const_sub 1).const_mul 2
    simpa using this
  have num : HasDerivAt (fun t : ℝ => 1 - seamStretch (2 * (1 - t)) / 2)
      (radialDerivative r) r := by
    have c := (hasDerivAt_stretch (2 * (1 - r))).comp r inner
    have d := (c.div_const 2).const_sub 1
    refine d.congr_deriv ?_
    rw [radialDerivative]
    ring
  have f : HasDerivAt (fun t : ℝ => (1 - seamStretch (2 * (1 - t)) / 2) / t)
      ((radialDerivative r * r - (1 - seamStretch (2 * (1 - r)) / 2) * 1) / r ^ 2) r :=
    num.div (hasDerivAt_id r) q0
  have d := (f.comp_hasFDerivAt v dn).smul (hasFDerivAt_id (𝕜 := ℝ) v)
  refine (d.congr_of_eventuallyEq near).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun w => ?_
  have r34 : 3 / 4 ≤ r := by
    have := hv
    rw [norm] at this
    linarith
  have weight : shrinkWeight ‖WithLp.toLp 2 v‖ = 1 := by
    rw [shrinkWeight, min_eq_left (by linarith), max_eq_right zero_le_one]
  have m : max ‖WithLp.toLp 2 v‖ (3 / 4) = r := by
    rw [norm, ← hr]
    exact max_eq_left r34
  have κ : (1 - seamStretch (2 * (1 - r)) / 2) / r = shrinkFactor r := by
    rw [shrinkFactor, max_eq_left r34]
  have value : (1 - seamStretch (2 * (1 - r)) / 2) = shrinkFactor r * r := by
    rw [← κ, div_mul_cancel₀ _ q0]
  have sum : (∑ i, 2 * v i * w i) = 2 * ∑ i, v i * w i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [shrinkDerivative_apply, weight, m, one_mul, one_mul]
  simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.id_apply, _root_.sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
    Function.comp_apply, id_eq, sum, ← hr, κ]
  refine congrArg₂ (· + ·) (by congr 1; ring) (congrArg (fun c : ℝ => c • v) ?_)
  rw [value]
  field_simp

def shrinkCoefficient (ξ : Coefficient j n O) : Coefficient j n O where
  bundle := ξ.bundle.pullback ⟨(shrinkTarget j n).symm, (shrinkTarget j n).symm.continuous⟩
  triv := ξ.triv.comp ⟨(shrinkTarget j n).symm, (shrinkTarget j n).symm.continuous⟩
  triv_proj z w := ξ.triv_proj ((shrinkTarget j n).symm z) w
  bijOn_triv z hz := by
    refine ξ.bijOn_triv ((shrinkTarget j n).symm z) ?_
    obtain ⟨u, hu, r, hr, e⟩ := hz
    refine ⟨u, hu, growFactor r * r, ?_, ?_⟩
    · have r0 : (1 / 2 : ℝ) ≤ r := le_trans (by norm_num) hr.1
      refine ⟨le_grow r0, ?_⟩
      rw [growFactor_mul r0]
      have := strictMono_squeeze.monotone (show 0 ≤ 2 * (1 - r) by linarith [hr.2])
      rw [squeeze_zero'] at this
      linarith
    · rw [shrinkTarget_symm_fst, e, radialScale, norm_smul,
        mem_sphere_zero_iff_norm.1 u.2, mul_one,
        Real.norm_of_nonneg (le_trans (by norm_num) hr.1), smul_smul]

def shrinkOutput (z : Target j n) : (Fin (j + n) → ℝ) →L[ℝ] (Fin (j + n) → ℝ) :=
  ((appendStab j n : _ →L[ℝ] _).comp ((shrinkDerivative (WithLp.ofLp z.1.1)).prodMap
    (ContinuousLinearMap.id ℝ (Fin n → ℝ)))).comp ((appendStab j n).symm : _ →L[ℝ] _)

theorem continuous_shrinkOutput : Continuous (shrinkOutput (j := j) (n := n)) := by
  have d : Continuous fun z : Target j n => shrinkDerivative (WithLp.ofLp z.1.1) :=
    continuous_shrinkDerivative.comp ((PiLp.continuous_ofLp 2 _).comp
      (continuous_subtype_val.comp continuous_fst))
  have inner : Continuous fun z : Target j n => (shrinkDerivative (WithLp.ofLp z.1.1)).prodMap
      (ContinuousLinearMap.id ℝ (Fin n → ℝ)) :=
    (ContinuousLinearMap.prodMapL ℝ (Fin j → ℝ) (Fin j → ℝ) (Fin n → ℝ)
      (Fin n → ℝ)).continuous.comp (d.prodMk continuous_const)
  exact (continuous_const.clm_comp inner).clm_comp continuous_const

theorem bijective_shrinkOutput (z : Target j n) : Bijective (shrinkOutput z) :=
  (appendStab j n).bijective.comp
    (((bijective_shrinkDerivative _).prodMap bijective_id).comp (appendStab j n).symm.bijective)

@[reducible] def shrinkRep {ξ : Coefficient j n O} (x : NormalRep ξ) : NormalRep (shrinkCoefficient ξ) := by
  let h := shrinkTarget j n
  let f : C(x.manifold, Target j n) := ⟨h ∘ x.map, h.continuous.comp x.map.continuous⟩
  have back (p : x.manifold) : h.symm (f p) = x.map p := h.symm_apply_apply _
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have value (a : collarDomain j n O) :
      h (collarPoint (halveCollar a).1) = collarPoint a.1 := by
    refine Prod.ext (Subtype.ext ?_) rfl
    have s0 : (0 : ℝ) ≤ a.1.2.2 := a.1.2.2.2.1
    have s1 : (a.1.2.2 : ℝ) ≤ 1 := a.1.2.2.2.2
    have sm := squeeze_mem a.1.2.2
    have r : (3 / 4 : ℝ) ≤ 1 - seamSqueeze a.1.2.2 / 2 := by linarith [sm.2]
    change radialScale shrinkFactor ((1 - (halfInterval a.1.2.2 : ℝ) / 2) •
        (a.1.1 : EuclideanSpace ℝ (Fin j))) =
      (1 - (a.1.2.2 : ℝ) / 2) • (a.1.1 : EuclideanSpace ℝ (Fin j))
    rw [coe_halfInterval, radialScale, norm_smul, mem_sphere_zero_iff_norm.1 a.1.1.2, mul_one,
      Real.norm_of_nonneg (le_trans (by norm_num) r), smul_smul, shrinkFactor_mul r,
      show 2 * (1 - (1 - seamSqueeze (a.1.2.2 : ℝ) / 2)) = seamSqueeze (a.1.2.2 : ℝ) by ring,
      stretch_squeeze]
  have preimage (p : x.manifold) (hp : f p ∈ collarImage j n O) :
      ∃ a : collarDomain j n O, x.collar.toFun (halveCollar a) = p := by
    obtain ⟨u, hu, r, hr, e⟩ := hp
    have r0 : (1 / 2 : ℝ) ≤ r := hr.1.le
    have old : x.map p ∈ collarImage j n O := by
      refine ⟨u, hu, growFactor r * r, ?_, ?_⟩
      · refine ⟨lt_of_lt_of_le (by norm_num) (le_grow r0), ?_⟩
        rw [growFactor_mul r0]
        have := strictMono_squeeze.monotone (show 0 ≤ 2 * (1 - r) by linarith [hr.2])
        rw [squeeze_zero'] at this
        linarith
      · rw [← back p, shrinkTarget_symm_fst, e, radialScale, norm_smul,
          mem_sphere_zero_iff_norm.1 u.2, mul_one,
          Real.norm_of_nonneg (le_trans (by norm_num) r0), smul_smul]
    have mem : p ∈ x.map ⁻¹' collarImage j n O := old
    rw [← x.collar.range_toFun] at mem
    obtain ⟨b, rfl⟩ := mem
    have small : (b.1.2.2 : ℝ) < 1 / 2 := by
      have t : (b.1.2.2 : ℝ) ≤ 1 := b.1.2.2.2.2
      have n1 : ‖((f (x.collar.toFun b)).1 : EuclideanSpace ℝ (Fin j))‖ = r := by
        rw [e, norm_smul, mem_sphere_zero_iff_norm.1 u.2, mul_one,
          Real.norm_of_nonneg (le_trans (by norm_num) r0)]
      have n2 : ‖((x.map (x.collar.toFun b)).1 : EuclideanSpace ℝ (Fin j))‖ =
          1 - (b.1.2.2 : ℝ) / 2 := by
        rw [x.collar.map_toFun]
        change ‖(1 - (b.1.2.2 : ℝ) / 2) • (b.1.1 : EuclideanSpace ℝ (Fin j))‖ = _
        rw [norm_smul, mem_sphere_zero_iff_norm.1 b.1.1.2, mul_one,
          Real.norm_of_nonneg (by linarith)]
      have n3 : ‖((x.map (x.collar.toFun b)).1 : EuclideanSpace ℝ (Fin j))‖ =
          growFactor r * r := by
        rw [← back, shrinkTarget_symm_fst, norm_radialScale growFactor_pos, n1]
      rw [growFactor_mul r0, n2] at n3
      have e : (b.1.2.2 : ℝ) = seamSqueeze (2 * (1 - r)) := by linarith
      rw [e, ← squeeze_one]
      exact strictMono_squeeze (by linarith [hr.1])
    exact ⟨doubleCollar b b, by rw [halveCollar_doubleCollar b b small]⟩
  let col : Collar f O :=
    { toFun := fun a => x.collar.toFun (halveCollar a)
      isLocalDiffeomorph := fun a =>
        IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorphAt_halveCollar a)
          (hg := x.collar.isLocalDiffeomorph _)
      eq_iff := fun a b => by
        rw [x.collar.eq_iff]
        refine and_congr Iff.rfl (and_congr Iff.rfl ⟨fun e => ?_, fun e => ?_⟩)
        · have := congrArg (fun s : unitInterval => (s : ℝ)) e
          change (halfInterval a.1.2.2 : ℝ) = halfInterval b.1.2.2 at this
          rw [coe_halfInterval, coe_halfInterval] at this
          exact Subtype.ext (strictMono_squeeze.injective this)
        · exact congrArg halfInterval e
      map_toFun := fun a => (congrArg h (x.collar.map_toFun _)).trans (value a)
      range_toFun := by
        refine Subset.antisymm ?_ fun p hp => ?_
        · rintro _ ⟨a, rfl⟩
          change h (x.map (x.collar.toFun (halveCollar a))) ∈ collarImage j n O
          rw [x.collar.map_toFun, value]
          have t : (a.1.2.2 : ℝ) < 1 := a.2.2
          have s0 : (0 : ℝ) ≤ a.1.2.2 := a.1.2.2.2.1
          exact ⟨a.1.1, a.2.1, 1 - (a.1.2.2 : ℝ) / 2, ⟨by linarith, by linarith⟩, rfl⟩
        · exact preimage p hp }
  let out (p : x.manifold) := shrinkOutput (x.map p)
  have outc : Continuous out := continuous_shrinkOutput.comp x.map.continuous
  let T (p : x.manifold) := (out p).prodMap
    (ContinuousLinearMap.id ℝ ((Fin ξ.bundle.rank → ℝ) × (Fin x.stab → ℝ)))
  have Tbij (p : x.manifold) : Bijective (T p) :=
    (bijective_shrinkOutput _).prodMap bijective_id
  have proj (p : x.manifold) (w : Fin ξ.bundle.amb → ℝ) :
      ξ.bundle.proj (h.symm (f p)) w = ξ.bundle.proj (x.map p) w := by rw [back]
  let framing : StableFraming (manifoldModel (j + n))
      ((shrinkCoefficient ξ).bundle.pullback f) x.stab :=
    { toFun := fun p => (T p).comp (x.framing.toFun p)
      continuous := by
        have base : Continuous fun q : TangentBundle (manifoldModel (j + n)) x.manifold ×
            (Fin ξ.bundle.amb → ℝ) × (Fin x.stab → ℝ) => q.1.proj :=
          (FiberBundle.continuous_proj _ _).comp continuous_fst
        have F := x.framing.continuous
        exact ((outc.comp base).clm_apply (continuous_fst.comp F)).prodMk (continuous_snd.comp F)
      apply_proj := fun p v w u => by
        change T p (x.framing.toFun p (v, ξ.bundle.proj (h.symm (f p)) w, u)) =
          T p (x.framing.toFun p (v, w, u))
        erw [proj]
        exact congrArg (T p) (x.framing.apply_proj p v w u)
      bijOn := fun p => by
        have old := x.framing.bijOn p
        have e : {q : TangentSpace (manifoldModel (j + n)) p × (Fin ξ.bundle.amb → ℝ) ×
              (Fin x.stab → ℝ) | ξ.bundle.proj (h.symm (f p)) q.2.1 = q.2.1} =
            {q | ξ.bundle.proj (x.map p) q.2.1 = q.2.1} := by
          ext q
          change (_ = _) ↔ (_ = _)
          rw [proj]
        change BijOn (T p ∘ x.framing.toFun p)
          {q : TangentSpace (manifoldModel (j + n)) p × (Fin ξ.bundle.amb → ℝ) × (Fin x.stab → ℝ) |
            ξ.bundle.proj (h.symm (f p)) q.2.1 = q.2.1} univ
        erw [e]
        exact (bijOn_univ.2 (Tbij p)).comp old }
  exact
    { manifold := x.manifold
      map := f
      norm_map := fun p hp => by
        change ‖((h (x.map p)).1 : EuclideanSpace ℝ (Fin j))‖ = 1
        rw [shrinkTarget_of_norm_one _ (x.norm_map p hp)]
        exact x.norm_map p hp
      collar := col
      stab := x.stab
      framing := framing
      framing_collar := fun a ha v w u => by
        set b := halveCollar a with hb
        have bsmall : (b.1.2.2 : ℝ) ≤ 1 / 2 := (halveCollar_lt a).le
        have dh : MDifferentiableAt (collarModel j n) (collarModel j n)
            (halveCollar (j := j) (n := n) (O := O)) a :=
          (isLocalDiffeomorphAt_halveCollar a).contMDiffAt.mdifferentiableAt h1
        have dc : MDifferentiableAt (collarModel j n) (manifoldModel (j + n)) x.collar.toFun b :=
          (x.collar.isLocalDiffeomorph b).contMDiffAt.mdifferentiableAt h1
        set v' := mfderiv (collarModel j n) (collarModel j n)
          (halveCollar (j := j) (n := n) (O := O)) a v with hv'
        have chain : mfderiv (collarModel j n) (manifoldModel (j + n)) col.toFun a v =
            mfderiv (collarModel j n) (manifoldModel (j + n)) x.collar.toFun b v' :=
          DFunLike.congr_fun (mfderiv_comp a dc dh) v
        have old := x.framing_collar b bsmall v' w u
        change T (col.toFun a) (x.framing.toFun (x.collar.toFun b)
            (mfderiv (collarModel j n) (manifoldModel (j + n)) col.toFun a v, w, u)) =
          (appendStab j n (mfderiv (collarModel j n) 𝓘(ℝ, (Fin j → ℝ) × (Fin n → ℝ))
            collarCoord a v), ξ.triv (h.symm (f (col.toFun a))) w, u)
        rw [chain]
        have val : x.framing.toFun (x.collar.toFun b)
            (mfderiv (collarModel j n) (manifoldModel (j + n)) x.collar.toFun b v', w, u) =
            (appendStab j n (mfderiv (collarModel j n) 𝓘(ℝ, (Fin j → ℝ) × (Fin n → ℝ))
              collarCoord b v'), ξ.triv (x.map (x.collar.toFun b)) w, u) := old
        rw [val, back]
        have z : x.map (col.toFun a) = collarPoint b.1 := x.collar.map_toFun b
        have z' : x.map (x.collar.toFun b) = x.map (col.toFun a) := rfl
        rw [z']
        refine Prod.ext ?_ rfl
        change shrinkOutput (x.map (col.toFun a)) (appendStab j n (mfderiv (collarModel j n)
            𝓘(ℝ, (Fin j → ℝ) × (Fin n → ℝ)) collarCoord b v')) =
          appendStab j n (mfderiv (collarModel j n) 𝓘(ℝ, (Fin j → ℝ) × (Fin n → ℝ))
            collarCoord a v)
        rw [z]
        set H : (Fin j → ℝ) × (Fin n → ℝ) → (Fin j → ℝ) × (Fin n → ℝ) :=
          fun q => (shrinkFactor ‖WithLp.toLp 2 q.1‖ • q.1, q.2) with hH
        have coordb : (collarCoord b).1 = WithLp.ofLp (collarPoint b.1 : Target j n).1.1 := rfl
        have normb : 13 / 16 < ‖WithLp.toLp 2 (collarCoord b).1‖ := by
          rw [coordb, WithLp.toLp_ofLp]
          change 13 / 16 < ‖(1 - (b.1.2.2 : ℝ) / 2) • (b.1.1 : EuclideanSpace ℝ (Fin j))‖
          have t0 : (0 : ℝ) ≤ b.1.2.2 := b.1.2.2.2.1
          have t1 : (b.1.2.2 : ℝ) < 3 / 8 := by
            have e : (b.1.2.2 : ℝ) = seamSqueeze (a.1.2.2 : ℝ) := coe_halfInterval a.1.2.2
            have q : seamSqueeze (1 / 2) < 3 / 8 := by
              have h := strictMono_stretch.lt_iff_lt (a := seamSqueeze (1 / 2)) (b := 3 / 8)
              rw [stretch_squeeze] at h
              refine h.1 ?_
              have mid : Real.smoothTransition (1 / 2) = 1 / 2 := by
                have p : 0 < expNegInvGlue (1 / 2) := expNegInvGlue.pos_of_pos (by norm_num)
                rw [Real.smoothTransition, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
                field_simp
                ring
              have le : (1 : ℝ) / 2 ≤ Real.smoothTransition (2 / 3) := by
                rw [← mid]
                exact Real.smoothTransition.monotone (by norm_num)
              rw [seamStretch, show ((3 : ℝ) / 8 - 1 / 8) * (8 / 3) = 2 / 3 by norm_num]
              linarith
            have := strictMono_squeeze.monotone ha
            linarith
          rw [norm_smul, mem_sphere_zero_iff_norm.1 b.1.1.2, mul_one,
            Real.norm_of_nonneg (by linarith)]
          linarith
        have eq : (collarCoord : collarDomain j n O → _) = H ∘ collarCoord ∘ halveCollar := by
          funext c
          have v := congrArg (fun z : Target j n => WithLp.ofLp z.1.1) (value c)
          change WithLp.ofLp (radialScale shrinkFactor (collarPoint (halveCollar c).1 :
            Target j n).1.1) = WithLp.ofLp (collarPoint c.1 : Target j n).1.1 at v
          refine Prod.ext ?_ rfl
          change WithLp.ofLp (collarPoint c.1 : Target j n).1.1 =
            shrinkFactor ‖WithLp.toLp 2 (WithLp.ofLp
              (collarPoint (halveCollar c).1 : Target j n).1.1)‖ •
              WithLp.ofLp (collarPoint (halveCollar c).1 : Target j n).1.1
          rw [WithLp.toLp_ofLp, ← v]
          rfl
        have dH : HasFDerivAt H ((shrinkDerivative (collarCoord b).1).prodMap
            (ContinuousLinearMap.id ℝ (Fin n → ℝ))) (collarCoord b) :=
          HasFDerivAt.prodMap (collarCoord b) (hasFDerivAt_shrink normb) (hasFDerivAt_id _)
        have coordsmooth : MDifferentiableAt (collarModel j n)
            𝓘(ℝ, (Fin j → ℝ) × (Fin n → ℝ)) (collarCoord (O := O)) b := by
          have v0 : ContMDiffAt (collarModel j n) (collarModel j n) ∞
              (Subtype.val : collarDomain j n O → _) b := contMDiff_subtype_val.contMDiffAt
          have p1 : ContMDiffAt (collarModel j n) (𝓡 (j - 1)) ∞
              (fun c : collarDomain j n O => c.1.1) b := contMDiffAt_fst.comp b v0
          have p2 : ContMDiffAt (collarModel j n) 𝓘(ℝ, Fin n → ℝ) ∞
              (fun c : collarDomain j n O => c.1.2.1) b :=
            contMDiffAt_fst.comp b (contMDiffAt_snd.comp b v0)
          have p3 : ContMDiffAt (collarModel j n) 𝓘(ℝ) ∞
              (fun c : collarDomain j n O => (c.1.2.2 : ℝ)) b :=
            (contMDiff_subtypeVal_Icc (x := (0 : ℝ)) (y := 1) (n := ∞)).contMDiffAt.comp b
              (contMDiffAt_snd.comp b (contMDiffAt_snd.comp b v0))
          have sphere : ContMDiffAt (collarModel j n) 𝓘(ℝ, EuclideanSpace ℝ (Fin j)) ∞
              (fun c : collarDomain j n O => (c.1.1 : EuclideanSpace ℝ (Fin j))) b :=
            (contMDiff_handleSphere_val j).contMDiffAt.comp b p1
          have scale : ContDiff ℝ ∞ fun s : ℝ => 1 - s / 2 :=
            contDiff_const.sub (contDiff_id.div_const 2)
          have prod := (scale.contMDiff.contMDiffAt.comp b p3).smul sphere
          have out : ContDiff ℝ ∞ fun w : EuclideanSpace ℝ (Fin j) => WithLp.ofLp w :=
            PiLp.contDiff_ofLp
          exact ((out.contMDiff.contMDiffAt.comp b prod).prodMk_space p2).mdifferentiableAt h1
        have inner : MDifferentiableAt (collarModel j n) 𝓘(ℝ, (Fin j → ℝ) × (Fin n → ℝ))
            (collarCoord ∘ halveCollar (j := j) (n := n) (O := O)) a :=
          MDifferentiableAt.comp a coordsmooth dh
        have total : mfderiv (collarModel j n) 𝓘(ℝ, (Fin j → ℝ) × (Fin n → ℝ)) collarCoord a v =
            (shrinkDerivative (collarCoord b).1).prodMap (ContinuousLinearMap.id ℝ (Fin n → ℝ))
              (mfderiv (collarModel j n) 𝓘(ℝ, (Fin j → ℝ) × (Fin n → ℝ)) collarCoord b v') := by
          have c1 := mfderiv_comp a coordsmooth dh
          have c2 := mfderiv_comp a (g := H) (f := collarCoord ∘ halveCollar)
            dH.differentiableAt.mdifferentiableAt inner
          have c3 := Filter.EventuallyEq.mfderiv_eq (I := collarModel j n)
            (I' := 𝓘(ℝ, (Fin j → ℝ) × (Fin n → ℝ))) (x := a)
            (show (collarCoord : collarDomain j n O → _) =ᶠ[𝓝 a] H ∘ collarCoord ∘ halveCollar from
              Eventually.of_forall (congrFun eq))
          rw [c3, c2, c1, mfderiv_eq_fderiv]
          change fderiv ℝ H (collarCoord b) _ = _
          rw [dH.fderiv]
          rfl
        rw [total]
        change appendStab j n _ = appendStab j n _
        exact congrArg (appendStab j n) (congrArg _ ((appendStab j n).symm_apply_apply _)) }

end Novikov.WallSurgery.Tori
