module

public import Novikov.WallSurgery.Tori.Signature.ClosureCharts
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

@[expose] public section

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff NNReal

namespace Novikov.WallSurgery.Tori

open Novikov.HomotopySphere
open SmoothCobordism (closedModel)
open Novikov.LefschetzDuality

theorem cpow_half_re_nonneg (w : ℂ) : 0 ≤ (w ^ (2⁻¹ : ℂ)).re := by
  rcases eq_or_ne w 0 with rfl | hw
  · rw [Complex.zero_cpow (inv_ne_zero two_ne_zero), Complex.zero_re]
  rw [Complex.cpow_def_of_ne_zero hw, Complex.exp_re]
  refine mul_nonneg (Real.exp_nonneg _) (Real.cos_nonneg_of_mem_Icc ?_)
  have e : (Complex.log w * 2⁻¹).im = w.arg / 2 := by
    rw [div_eq_mul_inv, ← Complex.log_im, show (2⁻¹ : ℂ) = ((2⁻¹ : ℝ) : ℂ) by norm_num,
      Complex.im_mul_ofReal]
  rw [e]
  have h₁ := Complex.neg_pi_lt_arg w
  have h₂ := Complex.arg_le_pi w
  constructor <;> linarith

theorem cpow_half_re_pos {w : ℂ} (hw : w ∈ Complex.slitPlane) : 0 < (w ^ (2⁻¹ : ℂ)).re := by
  refine lt_of_le_of_ne (cpow_half_re_nonneg w) fun h => ?_
  have e : w = -(((w ^ (2⁻¹ : ℂ)).im ^ 2 : ℝ) : ℂ) := by
    have c := cpow_half_sq w
    have i : w ^ (2⁻¹ : ℂ) = ((w ^ (2⁻¹ : ℂ)).im : ℂ) * Complex.I := by
      refine Complex.ext ?_ ?_
      · rw [← h]
        simp
      · simp
    rw [i, mul_pow, Complex.I_sq, mul_neg_one] at c
    rw [Complex.ofReal_pow]
    exact c.symm
  rcases Complex.mem_slitPlane_iff.1 hw with p | p
  · rw [e, Complex.neg_re, Complex.ofReal_re] at p
    nlinarith
  · rw [e, Complex.neg_im, Complex.ofReal_im, neg_zero] at p
    exact p rfl

theorem upperRoot_of_neg_mem {z : ℂ} (hz : -z ∈ Complex.slitPlane) :
    upperRoot z = Complex.I * (-z) ^ (2⁻¹ : ℂ) := by
  refine upperRoot_eq ?_ (Or.inl ?_)
  · rw [mul_pow, Complex.I_sq, cpow_half_sq, neg_one_mul, neg_neg]
  · rw [Complex.I_mul_im]
    exact cpow_half_re_pos hz

theorem neg_mem_slitPlane_of_upperRoot_im_pos {z : ℂ} (h : 0 < (upperRoot z).im) :
    -z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra c
  push Not at c
  obtain ⟨c₁, c₂⟩ := c
  rw [Complex.neg_re] at c₁
  rw [Complex.neg_im, neg_eq_zero] at c₂
  have zr : z = ((Real.sqrt z.re ^ 2 : ℝ) : ℂ) := by
    rw [Real.sq_sqrt (by linarith)]
    exact Complex.ext rfl (by rw [c₂, Complex.ofReal_im])
  have u : upperRoot z = (Real.sqrt z.re : ℂ) := by
    refine upperRoot_eq ?_ (Or.inr ⟨Complex.ofReal_im _, ?_⟩)
    · conv_rhs => rw [zr]
      rw [Complex.ofReal_pow]
    · rw [Complex.ofReal_re]
      exact Real.sqrt_nonneg _
  rw [u, Complex.ofReal_im] at h
  exact lt_irrefl 0 h

theorem upperRoot_re_nonneg_of_im {z : ℂ} (h : (upperRoot z).im = 0) : 0 ≤ (upperRoot z).re := by
  unfold upperRoot at h ⊢
  split_ifs with c
  · exact cpow_half_re_nonneg z
  · rw [ite_eq_right c, Complex.neg_im, neg_eq_zero] at h
    exact absurd (le_of_eq h.symm) c

theorem contDiffAt_cpow_half {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (fun z : ℂ => z ^ (2⁻¹ : ℂ)) w := by
  have a : AnalyticAt ℂ (fun z : ℂ => z ^ (2⁻¹ : ℂ)) w :=
    analyticAt_id.cpow analyticAt_const hw
  have h : ContDiffAt ℂ ∞ (fun z : ℂ => z ^ (2⁻¹ : ℂ)) w := a.contDiffAt
  exact h.restrict_scalars ℝ

theorem flatten_neg (ε x : ℝ) : flatten ε (-x) = -flatten ε x := by
  rw [flatten, flatten, neg_sq, mul_neg, neg_div]

theorem unflatten_nonneg {ε t : ℝ} (ht : 0 ≤ t) : 0 ≤ unflatten ε t :=
  div_nonneg ht (Real.sqrt_nonneg _)

theorem unflatten_zero (ε : ℝ) : unflatten ε 0 = 0 := zero_div _

theorem unflatten_neg (ε t : ℝ) : unflatten ε (-t) = -unflatten ε t := by
  rw [unflatten, unflatten, neg_sq, neg_div]

theorem unflatten_pos {ε t : ℝ} (ht : 0 < t) (h : t < ε) : 0 < unflatten ε t := by
  refine div_pos ht (Real.sqrt_pos.2 ?_)
  nlinarith

namespace SeamData

variable {N : ℕ} {M Y : Type} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (N + 1)) M]
  [IsManifold (manifoldModel (N + 1)) ∞ M] [TopologicalSpace Y] (D : SeamData N M Y)

theorem faceMap_pos (c : FaceChart D) (v : Fin N → ℝ) {r : ℝ} (hr : 0 ≤ r) :
    D.faceMap c (v, r) = D.pt (D.κ (c.χu v, timeLine (flatten D.ε r))) := by
  change D.pt (D.κ (if 0 ≤ r then c.χu v else c.χl v, timeLine (flatten D.ε |r|))) = _
  rw [ite_eq_left hr, abs_of_nonneg hr]

theorem faceMap_neg (c : FaceChart D) (v : Fin N → ℝ) {r : ℝ} (hr : r < 0) :
    D.faceMap c (v, r) = D.pt (D.κ (c.χl v, timeLine (flatten D.ε (-r)))) := by
  change D.pt (D.κ (if 0 ≤ r then c.χu v else c.χl v, timeLine (flatten D.ε |r|))) = _
  rw [ite_eq_right (not_le.2 hr), abs_of_neg hr]

theorem pt_χ_eq (c : FaceChart D) (v : Fin N → ℝ) : D.pt (c.χu v : M) = D.pt (c.χl v : M) := by
  rw [← c.upper_η, ← c.lower_η, D.pt_upper]

theorem faceMap_zero (c : FaceChart D) (v : Fin N → ℝ) : D.faceMap c (v, 0) = D.pt (c.χu v) := by
  rw [D.faceMap_pos c v le_rfl, (flatten_eq_zero_iff D.εpos).2 rfl, D.κ_timeLine_zero]

theorem seam_formula (a : D.S) (w : Fin D.j → ℝ) {θ s : ℝ} (hs : 0 ≤ s)
    (h : θ ^ 2 + s ^ 2 < D.ε ^ 2) :
    D.seamMap a (w, unsquash (D.ε ^ 2) ((⟨θ, s⟩ : ℂ) ^ 2)) =
      D.pt (D.κ (D.Θ a (w, θ), timeLine s)) := by
  have n : ‖(⟨θ, s⟩ : ℂ) ^ 2‖ < D.ε ^ 2 := by
    rw [norm_pow, Complex.sq_norm, Complex.normSq_mk]
    calc θ * θ + s * s = θ ^ 2 + s ^ 2 := by ring
      _ < D.ε ^ 2 := h
  have r : D.seamRoot (unsquash (D.ε ^ 2) ((⟨θ, s⟩ : ℂ) ^ 2)) = upperRoot ((⟨θ, s⟩ : ℂ) ^ 2) := by
    rw [seamRoot, squash_unsquash (pow_pos D.εpos 2) n]
  change D.pt (D.κ (D.Θ a (w, (D.seamRoot (unsquash _ _)).re),
    timeLine (D.seamRoot (unsquash _ _)).im)) = _
  rw [r]
  by_cases hc : 0 < s ∨ 0 ≤ θ
  · have u : upperRoot ((⟨θ, s⟩ : ℂ) ^ 2) = ⟨θ, s⟩ := by
      refine upperRoot_eq rfl ?_
      rcases hc with hc | hc
      · exact Or.inl hc
      · rcases eq_or_lt_of_le hs with h | h
        · exact Or.inr ⟨h.symm, hc⟩
        · exact Or.inl h
    rw [u]
  · push Not at hc
    have s0 : s = 0 := le_antisymm hc.1 hs
    have u : upperRoot ((⟨θ, s⟩ : ℂ) ^ 2) = ((-θ : ℝ) : ℂ) := by
      refine upperRoot_eq ?_ (Or.inr ⟨rfl, ?_⟩)
      · have e0 : (⟨θ, s⟩ : ℂ) = (θ : ℂ) := by
          refine Complex.ext rfl ?_
          rw [Complex.ofReal_im, s0]
        rw [e0, Complex.ofReal_neg, neg_sq]
      · rw [Complex.ofReal_re]
        linarith [hc.2]
    have hθ : |θ| < D.ε := abs_lt_of_sq_lt_sq (by nlinarith) D.εpos.le
    rw [u, Complex.ofReal_re, Complex.ofReal_im, s0, D.κ_timeLine_zero, D.κ_timeLine_zero,
      D.pt_fold a w hθ]

theorem κ_lift {x : (manifoldModel (N + 1)).boundary M} {s : EuclideanHalfSpace 1}
    (hs : s.1 0 < D.ε) :
    ∃ R : M → (manifoldModel (N + 1)).boundary M × EuclideanHalfSpace 1,
      ContMDiffAt (manifoldModel (N + 1)) ((closedModel N).prod (𝓡∂ 1)) ∞ R (D.κ (x, s)) ∧
        R (D.κ (x, s)) = (x, s) ∧ (∀ᶠ q in 𝓝 (D.κ (x, s)), D.κ (R q) = q) ∧
          ∀ᶠ v in 𝓝 (x, s), R (D.κ v) = v := by
  have d := D.κdiffeo (x, s) hs
  exact ⟨d.localInverse, d.contMDiffAt_localInverse,
    d.localInverse_left_inv d.localInverse_mem_target, d.localInverse_eventuallyEq_right,
    d.localInverse_eventuallyEq_left⟩

def InteriorLift (ψ : (Fin (N + 1) → ℝ) → D.Space) (x : Fin (N + 1) → ℝ) (p : M) : Prop :=
  (∃ P : (Fin (N + 1) → ℝ) → M, ContMDiffAt 𝓘(ℝ, Fin (N + 1) → ℝ) (manifoldModel (N + 1)) ∞ P x ∧
      P x = p ∧ ∀ᶠ u in 𝓝 x, D.pt (P u) = ψ u) ∧
    ∃ Q : M → (Fin (N + 1) → ℝ), ContMDiffAt (manifoldModel (N + 1)) 𝓘(ℝ, Fin (N + 1) → ℝ) ∞ Q p ∧
      Q p = x ∧ ∀ᶠ q in 𝓝 p, ψ (Q q) = D.pt q

theorem interiorLift_interior (c : InteriorChart N M) (x : Fin (N + 1) → ℝ) {p : M}
    (hp : p ∉ (manifoldModel (N + 1)).boundary M) (h : D.interiorChart c x = D.pt p) :
    D.InteriorLift (D.interiorChart c) x p := by
  have e : c.χ x = p := (D.pt_eq_of_interior hp).1 h
  have d := c.diffeo x
  refine ⟨⟨c.χ, d.contMDiffAt, e, Eventually.of_forall fun _ => rfl⟩,
    ⟨d.localInverse, ?_, ?_, ?_⟩⟩
  · rw [← e]
    exact d.contMDiffAt_localInverse
  · rw [← e]
    exact d.localInverse_left_inv d.localInverse_mem_target
  · rw [← e]
    filter_upwards [d.localInverse_eventuallyEq_right] with q hq
    exact congrArg D.pt hq

theorem interiorLift_face (c : FaceChart D) (x : Fin (N + 1) → ℝ) {p : M}
    (hp : p ∉ (manifoldModel (N + 1)).boundary M)
    (h : D.faceMap c (D.faceEquiv x) = D.pt p) :
    D.InteriorLift (D.faceMap c ∘ D.faceEquiv) x p := by
  obtain ⟨v, r, hx⟩ : ∃ v r, D.faceEquiv x = (v, r) := ⟨_, _, rfl⟩
  have r0 : r ≠ 0 := fun r0 => by
    rw [hx, r0, D.faceMap_zero] at h
    exact hp ((D.pt_boundary (c.χu v).2 h))
  obtain ⟨σ, χ, hσ, t0, χd, hf⟩ : ∃ (σ : ℝ) (χ : (Fin N → ℝ) →
      (manifoldModel (N + 1)).boundary M), σ * σ = 1 ∧ 0 < σ * r ∧
      (∀ v, IsLocalDiffeomorphAt 𝓘(ℝ, Fin N → ℝ) (closedModel N) ∞ χ v) ∧
      ∀ (u : Fin N → ℝ) (t : ℝ), 0 < t →
        D.faceMap c (u, σ * t) = D.pt (D.κ (χ u, timeLine (flatten D.ε t))) := by
    rcases lt_or_gt_of_ne r0 with n | n
    · refine ⟨-1, c.χl, by ring, by linarith, c.diffeol, fun u t ht => ?_⟩
      rw [D.faceMap_neg c u (by linarith), neg_one_mul, neg_neg]
    · refine ⟨1, c.χu, by ring, by rwa [one_mul], c.diffeou, fun u t ht => ?_⟩
      rw [one_mul, D.faceMap_pos c u ht.le]
  set t := σ * r with ht
  have rt : σ * t = r := by rw [ht, ← mul_assoc, hσ, one_mul]
  set s := flatten D.ε t with hs
  have s0 : 0 < s := lt_of_le_of_ne (flatten_nonneg D.εpos.le t0.le) fun e =>
    t0.ne' ((flatten_eq_zero_iff D.εpos).1 e.symm)
  have sε : s < D.ε := lt_of_abs_lt (abs_flatten_lt D.εpos _)
  have sc : (timeLine s).1 0 = s := max_eq_left s0.le
  have ep : D.κ (χ v, timeLine s) = p := by
    have e : D.faceMap c (v, r) = D.pt (D.κ (χ v, timeLine s)) := by
      rw [← rt, hf v t t0]
    rw [hx, e] at h
    exact ((D.pt_eq_of_interior (D.κ_timeLine_notMem _ s0 sε)).1 h.symm).symm
  have fc : ContinuousAt (fun u => D.faceEquiv u) x := D.faceEquiv.continuous.continuousAt
  have fs : ContMDiffAt 𝓘(ℝ, Fin (N + 1) → ℝ) 𝓘(ℝ, Fin N → ℝ) ∞
      (fun u => (D.faceEquiv u).1) x :=
    (contDiff_fst.comp D.faceEquiv.contDiff).contDiffAt.contMDiffAt
  have fr : ContMDiffAt 𝓘(ℝ, Fin (N + 1) → ℝ) 𝓘(ℝ) ∞
      (fun u => flatten D.ε (σ * (D.faceEquiv u).2)) x :=
    ((contDiff_flatten D.ε).comp
      (contDiff_const.mul (contDiff_snd.comp D.faceEquiv.contDiff))).contDiffAt.contMDiffAt
  have frx : flatten D.ε (σ * (D.faceEquiv x).2) = s := by rw [hx]
  constructor
  · refine ⟨fun u => D.κ (χ (D.faceEquiv u).1, timeLine (flatten D.ε (σ * (D.faceEquiv u).2))),
      ?_, ?_, ?_⟩
    · have a : ContMDiffAt 𝓘(ℝ, Fin (N + 1) → ℝ) ((closedModel N).prod (𝓡∂ 1)) ∞
          (fun u => (χ (D.faceEquiv u).1, timeLine (flatten D.ε (σ * (D.faceEquiv u).2)))) x := by
        refine ContMDiffAt.prodMk ?_ ?_
        · have g := (χd (D.faceEquiv x).1).contMDiffAt
          exact g.comp x fs
        · have g := contMDiffAt_timeLine s0
          rw [← frx] at g
          exact g.comp x fr
      have g := (D.κdiffeo (χ v, timeLine s) (sc.symm ▸ sε)).contMDiffAt
      refine ContMDiffAt.comp x ?_ a
      rw [frx, hx]
      exact g
    · change D.κ (χ (D.faceEquiv x).1, timeLine (flatten D.ε (σ * (D.faceEquiv x).2))) = p
      rw [frx, hx]
      exact ep
    · have pos : ∀ᶠ u in 𝓝 x, 0 < σ * (D.faceEquiv u).2 := by
        have c₁ : ContinuousAt (fun u => σ * (D.faceEquiv u).2) x :=
          continuousAt_const.mul (continuousAt_snd.comp fc)
        refine c₁.eventually_const_lt ?_
        change 0 < σ * (D.faceEquiv x).2
        rw [hx]
        exact t0
      filter_upwards [pos] with u hu
      have e := hf (D.faceEquiv u).1 _ hu
      rw [← mul_assoc, hσ, one_mul] at e
      exact e.symm
  · obtain ⟨R, Rs, Rx, Rr, -⟩ := D.κ_lift (x := χ v) (s := timeLine s) (sc.symm ▸ sε)
    rw [ep] at Rs Rx Rr
    have d := χd v
    have R1 : ContMDiffAt (manifoldModel (N + 1)) (closedModel N) ∞ (fun q => (R q).1) p :=
      contMDiffAt_fst.comp p Rs
    have R2 : ContMDiffAt (manifoldModel (N + 1)) 𝓘(ℝ) ∞ (fun q => (R q).2.1 0) p :=
      contMDiff_halfLineCoordinate.contMDiffAt.comp p (contMDiffAt_snd.comp p Rs :)
    have R10 : (R p).1 = χ v := by rw [Rx]
    have R20 : (R p).2.1 0 = s := by
      rw [Rx]
      exact sc
    set Q : M → Fin (N + 1) → ℝ := fun q =>
      D.faceEquiv.symm (d.localInverse (R q).1, σ * unflatten D.ε ((R q).2.1 0)) with hQ
    have li : d.localInverse (χ v) = v := d.localInverse_left_inv d.localInverse_mem_target
    have Q0 : Q p = x := by
      apply D.faceEquiv.injective
      change D.faceEquiv (D.faceEquiv.symm _) = _
      rw [D.faceEquiv.apply_symm_apply, R10, R20, li, hx, hs, unflatten_flatten D.εpos, rt]
    refine ⟨Q, ?_, Q0, ?_⟩
    · have a₁ : ContMDiffAt (manifoldModel (N + 1)) 𝓘(ℝ, Fin N → ℝ) ∞
          (fun q => d.localInverse (R q).1) p := by
        have g := d.contMDiffAt_localInverse
        rw [← R10] at g
        exact g.comp p R1
      have a₂ : ContMDiffAt (manifoldModel (N + 1)) 𝓘(ℝ) ∞
          (fun q => σ * unflatten D.ε ((R q).2.1 0)) p := by
        have g : ContDiffAt ℝ ∞ (fun t => σ * unflatten D.ε t) ((R p).2.1 0) := by
          rw [R20]
          exact contDiffAt_const.mul (contDiffAt_unflatten (by rwa [abs_of_pos s0]))
        exact (ContMDiffAt.comp p g.contMDiffAt R2 :)
      exact D.faceEquiv.symm.contDiff.contMDiff.contMDiffAt.comp p (a₁.prodMk_space a₂)
    · have h₁ : ∀ᶠ q in 𝓝 p, 0 < (R q).2.1 0 ∧ (R q).2.1 0 < D.ε := by
        have c₁ := R2.continuousAt
        refine (c₁.eventually_const_lt ?_).and (c₁.eventually_lt_const ?_)
        · change 0 < (R p).2.1 0
          rw [R20]
          exact s0
        · change (R p).2.1 0 < D.ε
          rw [R20]
          exact sε
      have h₂ : ∀ᶠ q in 𝓝 p, χ (d.localInverse (R q).1) = (R q).1 := by
        have g := d.localInverse_eventuallyEq_right
        rw [← R10] at g
        exact R1.continuousAt.eventually g
      filter_upwards [h₁, h₂, Rr] with q hq hq' hq''
      have u0 := unflatten_pos hq.1 hq.2
      change D.faceMap c (D.faceEquiv (D.faceEquiv.symm _)) = _
      rw [D.faceEquiv.apply_symm_apply, hf _ _ u0,
        flatten_unflatten D.εpos (by rw [abs_of_pos hq.1]; exact hq.2), hq',
        timeLine_coordinate_self, Prod.mk.eta, hq'']

theorem interiorLift_seam (a : D.S) (x : Fin (N + 1) → ℝ) {p : M}
    (hp : p ∉ (manifoldModel (N + 1)).boundary M)
    (h : D.seamMap a (D.seamEquiv x) = D.pt p) :
    D.InteriorLift (D.seamMap a ∘ D.seamEquiv) x p := by
  obtain ⟨w, ζ, hx⟩ : ∃ w ζ, D.seamEquiv x = (w, ζ) := ⟨_, _, rfl⟩
  have ρpos : 0 < D.ε ^ 2 := pow_pos D.εpos 2
  obtain ⟨q, hq⟩ : ∃ q, q = D.seamRoot ζ := ⟨_, rfl⟩
  have qb := D.seamRoot_bounds ζ
  rw [← hq] at qb
  have formula : D.seamMap a (w, ζ) = D.pt (D.κ (D.Θ a (w, q.re), timeLine q.im)) := by
    rw [hq]
    rfl
  rw [hx, formula] at h
  have q0 : 0 < q.im := by
    have n : 0 ≤ q.im := by
      rw [hq]
      exact upperRoot_im _
    refine lt_of_le_of_ne n fun e => ?_
    rw [← e, D.κ_timeLine_zero] at h
    exact hp (D.pt_boundary (D.Θ a (w, q.re)).2 h)
  have ep : D.κ (D.Θ a (w, q.re), timeLine q.im) = p :=
    ((D.pt_eq_of_interior (D.κ_timeLine_notMem _ q0 qb.2)).1 h.symm).symm
  have sc : (timeLine q.im).1 0 = q.im := max_eq_left q0.le
  have q2 : q ^ 2 = squash (D.ε ^ 2) ζ := by rw [hq, seamRoot, upperRoot_sq]
  have slit : -squash (D.ε ^ 2) ζ ∈ Complex.slitPlane :=
    neg_mem_slitPlane_of_upperRoot_im_pos (by rw [hq] at q0; exact q0)
  set root : (Fin (N + 1) → ℝ) → ℂ := fun u =>
    Complex.I * (-squash (D.ε ^ 2) (D.seamEquiv u).2) ^ (2⁻¹ : ℂ) with hroot
  have rootx : root x = q := by
    rw [hroot]
    change Complex.I * (-squash (D.ε ^ 2) (D.seamEquiv x).2) ^ (2⁻¹ : ℂ) = q
    rw [hx, hq, seamRoot, upperRoot_of_neg_mem slit]
  have sqz : ContDiffAt ℝ ∞ (fun u => -squash (D.ε ^ 2) (D.seamEquiv u).2) x :=
    ((contDiff_squash _).comp (contDiff_snd.comp D.seamEquiv.contDiff)).neg.contDiffAt
  have sqx : -squash (D.ε ^ 2) (D.seamEquiv x).2 = -squash (D.ε ^ 2) ζ := by rw [hx]
  have rs : ContDiffAt ℝ ∞ root x := by
    have g := contDiffAt_cpow_half slit
    rw [← sqx] at g
    have g' := ContDiffAt.comp x g sqz
    exact contDiffAt_const.mul g'
  have re_s : ContDiffAt ℝ ∞ (fun u => (root u).re) x := Complex.reCLM.contDiff.contDiffAt.comp x rs
  have im_s : ContDiffAt ℝ ∞ (fun u => (root u).im) x := Complex.imCLM.contDiff.contDiffAt.comp x rs
  have ev : ∀ᶠ u in 𝓝 x, D.seamRoot (D.seamEquiv u).2 = root u := by
    have o : ∀ᶠ u in 𝓝 x, -squash (D.ε ^ 2) (D.seamEquiv u).2 ∈ Complex.slitPlane :=
      sqz.continuousAt.preimage_mem_nhds (Complex.isOpen_slitPlane.mem_nhds (sqx ▸ slit))
    filter_upwards [o] with u hu
    rw [seamRoot, upperRoot_of_neg_mem hu]
  have dΘ := D.Θdiffeo a (w, q.re) qb.1
  constructor
  · refine ⟨fun u => D.κ (D.Θ a ((D.seamEquiv u).1, (root u).re), timeLine (root u).im), ?_, ?_, ?_⟩
    · have a₁ : ContMDiffAt 𝓘(ℝ, Fin (N + 1) → ℝ) 𝓘(ℝ, (Fin D.j → ℝ) × ℝ) ∞
          (fun u => ((D.seamEquiv u).1, (root u).re)) x :=
        ((contDiff_fst.comp D.seamEquiv.contDiff).contDiffAt.prodMk re_s).contMDiffAt
      have a₂ : ContMDiffAt 𝓘(ℝ, Fin (N + 1) → ℝ) (closedModel N) ∞
          (fun u => D.Θ a ((D.seamEquiv u).1, (root u).re)) x := by
        refine ContMDiffAt.comp x ?_ a₁
        rw [hx, rootx]
        exact dΘ.contMDiffAt
      have a₃ : ContMDiffAt 𝓘(ℝ, Fin (N + 1) → ℝ) (𝓡∂ 1) ∞ (fun u => timeLine (root u).im) x := by
        have g := contMDiffAt_timeLine q0
        rw [← rootx] at g
        exact g.comp x im_s.contMDiffAt
      refine ContMDiffAt.comp x ?_ (a₂.prodMk a₃)
      rw [hx, rootx]
      exact (D.κdiffeo (D.Θ a (w, q.re), timeLine q.im) (sc.symm ▸ qb.2)).contMDiffAt
    · change D.κ (D.Θ a ((D.seamEquiv x).1, (root x).re), timeLine (root x).im) = p
      rw [hx, rootx]
      exact ep
    · filter_upwards [ev] with u hu
      change _ = D.pt (D.κ (D.Θ a ((D.seamEquiv u).1, (D.seamRoot (D.seamEquiv u).2).re),
        timeLine (D.seamRoot (D.seamEquiv u).2).im))
      rw [hu]
  · obtain ⟨R, Rs, Rx, Rr, -⟩ :=
      D.κ_lift (x := D.Θ a (w, q.re)) (s := timeLine q.im) (sc.symm ▸ qb.2)
    rw [ep] at Rs Rx Rr
    have R1 : ContMDiffAt (manifoldModel (N + 1)) (closedModel N) ∞ (fun z => (R z).1) p :=
      contMDiffAt_fst.comp p Rs
    have R2 : ContMDiffAt (manifoldModel (N + 1)) 𝓘(ℝ) ∞ (fun z => (R z).2.1 0) p :=
      contMDiff_halfLineCoordinate.contMDiffAt.comp p (contMDiffAt_snd.comp p Rs :)
    have R10 : (R p).1 = D.Θ a (w, q.re) := by rw [Rx]
    have R20 : (R p).2.1 0 = q.im := by
      rw [Rx]
      exact sc
    have li : dΘ.localInverse (D.Θ a (w, q.re)) = (w, q.re) :=
      dΘ.localInverse_left_inv dΘ.localInverse_mem_target
    set z : M → ℂ := fun m =>
      (⟨(dΘ.localInverse (R m).1).2, (R m).2.1 0⟩ : ℂ) ^ 2 with hz
    have zp : z p = squash (D.ε ^ 2) ζ := by
      change (⟨(dΘ.localInverse (R p).1).2, (R p).2.1 0⟩ : ℂ) ^ 2 = _
      rw [R10, R20, li, ← q2]
    have zn : ‖z p‖ < D.ε ^ 2 := by
      rw [zp]
      exact norm_squash_lt ρpos ζ
    have a₁ : ContMDiffAt (manifoldModel (N + 1)) 𝓘(ℝ, (Fin D.j → ℝ) × ℝ) ∞
        (fun m => dΘ.localInverse (R m).1) p := by
      have g := dΘ.contMDiffAt_localInverse
      rw [← R10] at g
      exact g.comp p R1
    have zs : ContMDiffAt (manifoldModel (N + 1)) 𝓘(ℝ, ℂ) ∞ z p := by
      have l : ContDiff ℝ ∞ fun t : ℝ × ℝ => ((t.1 : ℂ) + (t.2 : ℂ) * Complex.I) ^ 2 :=
        ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
          ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).pow 2
      have b₁ : ContMDiffAt (manifoldModel (N + 1)) 𝓘(ℝ) ∞
          (fun m => (dΘ.localInverse (R m).1).2) p :=
        contDiff_snd.contMDiff.contMDiffAt.comp p a₁
      refine (l.contMDiff.contMDiffAt.comp p (b₁.prodMk_space R2)).congr_of_eventuallyEq
        (Eventually.of_forall fun m => ?_)
      change (⟨_, _⟩ : ℂ) ^ 2 = _
      rw [Complex.mk_eq_add_mul_I]
      rfl
    set Q : M → Fin (N + 1) → ℝ := fun m =>
      D.seamEquiv.symm ((dΘ.localInverse (R m).1).1, unsquash (D.ε ^ 2) (z m)) with hQ
    have Q0 : Q p = x := by
      apply D.seamEquiv.injective
      change D.seamEquiv (D.seamEquiv.symm _) = _
      rw [D.seamEquiv.apply_symm_apply, zp, unsquash_squash ρpos, R10, li, hx]
    refine ⟨Q, ?_, Q0, ?_⟩
    · have c₁ : ContMDiffAt (manifoldModel (N + 1)) 𝓘(ℝ, Fin D.j → ℝ) ∞
          (fun m => (dΘ.localInverse (R m).1).1) p := contDiff_fst.contMDiff.contMDiffAt.comp p a₁
      have c₂ : ContMDiffAt (manifoldModel (N + 1)) 𝓘(ℝ, ℂ) ∞
          (fun m => unsquash (D.ε ^ 2) (z m)) p :=
        (contDiffAt_unsquash ρpos zn).contMDiffAt.comp p zs
      exact D.seamEquiv.symm.contDiff.contMDiff.contMDiffAt.comp p (c₁.prodMk_space c₂)
    · have h₁ : ∀ᶠ m in 𝓝 p, 0 < (R m).2.1 0 := by
        refine R2.continuousAt.eventually_const_lt ?_
        change 0 < (R p).2.1 0
        rw [R20]
        exact q0
      have h₂ : ∀ᶠ m in 𝓝 p, D.Θ a (dΘ.localInverse (R m).1) = (R m).1 := by
        have g := dΘ.localInverse_eventuallyEq_right
        rw [← R10] at g
        exact R1.continuousAt.eventually g
      have h₃ : ∀ᶠ m in 𝓝 p, ‖z m‖ < D.ε ^ 2 := zs.continuousAt.norm.eventually_lt_const zn
      filter_upwards [h₁, h₂, h₃, Rr] with m m₁ m₂ m₃ m₄
      have n : (dΘ.localInverse (R m).1).2 ^ 2 + ((R m).2.1 0) ^ 2 < D.ε ^ 2 := by
        have e := m₃
        rw [hz] at e
        change ‖(⟨(dΘ.localInverse (R m).1).2, (R m).2.1 0⟩ : ℂ) ^ 2‖ < D.ε ^ 2 at e
        rw [norm_pow, Complex.sq_norm, Complex.normSq_mk] at e
        rwa [sq, sq ((R m).2.1 0)]
      change D.seamMap a (D.seamEquiv (D.seamEquiv.symm _)) = _
      rw [D.seamEquiv.apply_symm_apply]
      change D.seamMap a ((dΘ.localInverse (R m).1).1, unsquash (D.ε ^ 2)
        ((⟨(dΘ.localInverse (R m).1).2, (R m).2.1 0⟩ : ℂ) ^ 2)) = _
      rw [D.seam_formula a _ m₁.le n, Prod.mk.eta, m₂, timeLine_coordinate_self, Prod.mk.eta, m₄]

end SeamData

end Novikov.WallSurgery.Tori
