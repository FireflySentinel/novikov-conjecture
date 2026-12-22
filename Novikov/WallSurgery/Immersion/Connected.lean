module

public import Novikov.WallSurgery.Immersion.Pinching
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

@[expose] public section

noncomputable section

open Set Function Metric Module Topology
open scoped ContDiff unitInterval

namespace Novikov.WallSurgery

open Smale

variable {k n : ℕ}

theorem exists_bump_disk {Ω : Set (𝔼 k)} (hΩ : IsOpen Ω) (hDΩ : closedBall (0 : 𝔼 k) 1 ⊆ Ω) :
    ∃ χ : 𝔼 k → ℝ, ContDiff ℝ ∞ χ ∧ (∃ U, IsOpen U ∧ closedBall (0 : 𝔼 k) 1 ⊆ U ∧ EqOn χ 1 U) ∧
      ∀ (F : 𝔼 k → 𝔼 n), (∀ x ∈ Ω, ContDiffAt ℝ ∞ F x) → ContDiff ℝ ∞ fun x => χ x • F x := by
  obtain ⟨d, hd, hthick⟩ :=
    (isCompact_closedBall (0 : 𝔼 k) 1).exists_cthickening_subset_open hΩ hDΩ
  rw [cthickening_closedBall hd.le zero_le_one] at hthick
  let χ : ContDiffBump (0 : 𝔼 k) := ⟨1 + d / 3, 1 + d / 2, by linarith, by linarith⟩
  refine ⟨χ, χ.contDiff, ⟨ball 0 (1 + d / 3), isOpen_ball, closedBall_subset_ball (by linarith),
    fun x hx => χ.one_of_mem_closedBall (ball_subset_closedBall hx)⟩, fun F hF => ?_⟩
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x ∈ closedBall (0 : 𝔼 k) (d + 1)
  · exact χ.contDiff.contDiffAt.smul (hF x (hthick (by simpa [add_comm] using hx)))
  · have h0' : (fun y => χ y • F y) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy
      have hy' : d + 1 < dist y 0 := not_le.1 fun h => hy (mem_closedBall.2 h)
      have : χ y = 0 := χ.zero_of_le_dist (show 1 + d / 2 ≤ dist y 0 by linarith)
      simp only [this, zero_smul]
    exact contDiffAt_const.congr_of_eventuallyEq h0'

theorem exists_diskImm_of_contDiffAt {F : 𝔼 k → 𝔼 n} {Ω : Set (𝔼 k)} (hΩ : IsOpen Ω)
    (hDΩ : closedBall (0 : 𝔼 k) 1 ⊆ Ω) (hF : ∀ x ∈ Ω, ContDiffAt ℝ ∞ F x)
    (hinj : ∀ x ∈ closedBall (0 : 𝔼 k) 1, Injective (fderiv ℝ F x)) :
    ∃ h : DiskImm k n, EqOn F h.ext (closedBall 0 1) := by
  obtain ⟨χ, -, ⟨U, hU, hDU, hχ⟩, hs⟩ := exists_bump_disk (n := n) hΩ hDΩ
  have he : ∀ x ∈ closedBall (0 : 𝔼 k) 1, (fun y => χ y • F y) =ᶠ[𝓝 x] F := fun x hx => by
    filter_upwards [hU.mem_nhds (hDU hx)] with y hy
    simp only [hχ hy, Pi.one_apply, one_smul]
  let h : DiskImm k n := ⟨fun x => F x, fun x => χ x • F x, hs F hF, fun x => (he x x.2).eq_of_nhds,
    fun x hx => by
      rw [(he x hx).fderiv_eq]
      exact hinj x hx⟩
  exact ⟨h, fun x hx => (h.ext_apply ⟨x, hx⟩).symm⟩

theorem joined_of_smoothFamily {f g : DiskImm k n} (H : I → 𝔼 k → 𝔼 n) {Ω : Set (𝔼 k)}
    (hΩ : IsOpen Ω) (hDΩ : closedBall (0 : 𝔼 k) 1 ⊆ Ω) (hH : Smale.SmoothFamily H Ω)
    (hinj : ∀ t, ∀ x ∈ closedBall (0 : 𝔼 k) 1, Injective (fderiv ℝ (H t) x))
    (h0 : EqOn (H 0) f.ext (closedBall 0 1)) (h1 : EqOn (H 1) g.ext (closedBall 0 1)) :
    Joined f g := by
  obtain ⟨χ, -, ⟨U, hU, hDU, hχ⟩, hs⟩ := exists_bump_disk (n := n) hΩ hDΩ
  set G : I → 𝔼 k → 𝔼 n := fun t x => χ x • H t x with hG
  have he : ∀ x ∈ closedBall (0 : 𝔼 k) 1, ∀ t, G t =ᶠ[𝓝 x] H t := fun x hx t => by
    filter_upwards [hU.mem_nhds (hDU hx)] with y hy
    simp only [hG, hχ hy, Pi.one_apply, one_smul]
  have hGs : ∀ t, ContDiff ℝ ∞ (G t) := fun t => hs (H t) fun x hx => hH.contDiffAt t x hx
  have hGf : Smale.SmoothFamily G (closedBall (0 : 𝔼 k) 1) :=
    (hH.mono hDΩ).congr fun t x hx => he x hx t
  have hGe : ∀ t, ∀ x : Disk k, G t x = H t x := fun t x => (he x x.2 t).eq_of_nhds
  let γ : I → DiskImm k n := fun t =>
    ⟨fun x => H t x, G t, hGs t, hGe t, fun x hx => by
      rw [(he x hx t).fderiv_eq]
      exact hinj t x hx⟩
  have hγ : Continuous γ := continuous_diskImm (F := G) hGf hGs fun t x => hGe t x
  have hend : ∀ (t : I) (h : DiskImm k n), EqOn (H t) h.ext (closedBall 0 1) → γ t = h := by
    intro t h hth
    have : (γ t).toFun = h.toFun :=
      funext fun x => (hth x.2).trans (h.ext_apply x)
    cases h
    simp only [γ] at this ⊢
    subst this
    rfl
  exact ⟨⟨⟨γ, hγ⟩, hend 0 f h0, hend 1 g h1⟩⟩

def flatImm (h : k < n) : DiskImm k n :=
  ⟨fun x => coordinateInclusion k n x, coordinateInclusion k n,
    (coordinateInclusion k n).contDiff, fun _ => rfl, fun x _ => by
      rw [(coordinateInclusion k n).fderiv]
      exact coordinateInclusion_injective h⟩

theorem flatImm_ext_eqOn (h : k < n) :
    EqOn (coordinateInclusion k n) (flatImm h).ext (closedBall 0 1) := fun x hx =>
  ((flatImm h).ext_apply ⟨x, hx⟩).symm

theorem joined_flatImm (h : k < n) (g : DiskImm k n) : Joined g (flatImm h) := by
  set ι := coordinateInclusion k n with hι
  have hιi : Injective ι := coordinateInclusion_injective h
  have h0 : (0 : 𝔼 k) ∈ closedBall (0 : 𝔼 k) 1 := mem_closedBall_self zero_le_one
  obtain ⟨A, hA, hA0, hAinj, hA1⟩ := exists_path_linear h (L := fderiv ℝ g.ext 0) (M := ι)
    (g.injective_fderiv_ext h0) hιi
  set e : 𝔼 k → 𝔼 n := g.ext with he
  have hes : ContDiff ℝ ∞ e := g.contDiff_ext
  have hed : Differentiable ℝ e := hes.differentiable (by simp)
  set T : ℝ → 𝔼 k → 𝔼 n := fun t x => A t (e x - t • e 0) with hT
  have hTd : ∀ t x, fderiv ℝ (T t) x = (A t).comp (fderiv ℝ e x) := fun t x =>
    ((A t).hasFDerivAt.comp x ((hed x).hasFDerivAt.sub_const (t • e 0))).fderiv
  have hTs : ∀ t, ContDiff ℝ ∞ (T t) := fun t => (A t).contDiff.comp (hes.sub contDiff_const)
  have hTi : ∀ t, ∀ x ∈ closedBall (0 : 𝔼 k) 1, Injective (fderiv ℝ (T t) x) :=
    fun t x hx => by
      rw [hTd]
      exact (hAinj t).comp (g.injective_fderiv_ext hx)
  let gT : ℝ → DiskImm k n := fun t => ⟨fun x => T t x, T t, hTs t, fun _ => rfl, hTi t⟩
  have hgT : ∀ t, EqOn (T t) (gT t).ext (closedBall 0 1) := fun t x hx =>
    ((gT t).ext_apply ⟨x, hx⟩).symm
  have step1 : Joined g (gT 1) := by
    refine joined_of_smoothFamily (fun t => T t) isOpen_univ (subset_univ _) ?_
      (fun t => hTi t) (fun x _ => ?_) (hgT _)
    · have hAf : Smale.SmoothFamily (fun (t : I) (_ : 𝔼 k) => A t) univ :=
        Smale.SmoothFamily.param (hA.comp continuous_subtype_val)
      have hsub : Smale.SmoothFamily (fun (t : I) (x : 𝔼 k) => e x - (t : ℝ) • e 0) univ :=
        (Smale.SmoothFamily.of_contDiff hes).sub
          (Smale.SmoothFamily.param (continuous_subtype_val.smul continuous_const))
      exact hAf.clm_apply hsub
    · change A 0 (e x - (0 : ℝ) • e 0) = e x
      rw [hA0, zero_smul, sub_zero]
      rfl
  set g₁ : 𝔼 k → 𝔼 n := T 1 with hg₁
  have hg₁0 : g₁ 0 = 0 := by simp [hg₁, hT]
  have hg₁d : fderiv ℝ g₁ 0 = ι := by
    rw [hg₁, hTd 1 0]
    exact ContinuousLinearMap.ext hA1
  have hopen : IsOpen {x | Injective (fderiv ℝ g₁ x)} :=
    ContinuousLinearMap.isOpen_injective.preimage
      ((hTs 1).continuous_fderiv (by simp))
  obtain ⟨d, hd, hthick⟩ :=
    (isCompact_closedBall (0 : 𝔼 k) 1).exists_thickening_subset_open hopen (hTi 1)
  rw [thickening_closedBall hd zero_le_one] at hthick
  set Ω : Set (𝔼 k) := ball 0 (d + 1) with hΩ
  have hDΩ : closedBall (0 : 𝔼 k) 1 ⊆ Ω := closedBall_subset_ball (by linarith)
  have h0Ω : (0 : 𝔼 k) ∈ Ω := hDΩ h0
  have hGfam : ImmersionFamily ⊤ (fun _ : Unit => g₁) Ω := by
    have hs : ContDiffOn ℝ ∞ g₁ Ω := (hTs 1).contDiffOn
    refine ⟨fun _ => hs, fun _ x hx => hthick hx,
      hs.continuousOn.comp continuousOn_snd fun q hq => hq.2, ?_⟩
    exact ((hTs 1).continuous_fderiv (by simp)).comp_continuousOn continuousOn_snd
  have hFfam : ImmersionFamily ⊤ (fun _ : Unit => ⇑ι) Ω := by
    refine ⟨fun _ => ι.contDiff.contDiffOn, fun _ x _ => ?_,
      (ι.continuous.comp continuous_snd).continuousOn, ?_⟩
    · rw [ι.fderiv]
      exact hιi
    · simp only [ι.fderiv]
      exact continuousOn_const
  obtain ⟨H, hH⟩ := exists_pinch_face hFfam hGfam le_top isOpen_ball
    (ContinuousLinearMap.id ℝ (𝔼 k)) (fun _ => rfl) (fun _ => le_rfl) 0
    (K := {0}) (W := Ω) (U := ∅) isCompact_singleton (by simp) (by simpa using h0Ω)
    isOpen_ball (by simpa using h0Ω) isOpen_empty (fun _ => eqOn_empty _ _)
    (fun y _ hy => by
      have : {z : 𝔼 k | (ContinuousLinearMap.id ℝ (𝔼 k)) (z - 0) = 0 ∧ z ∉ ({0} : Set (𝔼 k))} =
          ∅ := by
        ext z
        simp
      rw [this, closure_empty] at hy
      exact hy.elim)
    (fun _ y hy => by
      rw [mem_singleton_iff.1 hy, hg₁0, map_zero])
    (fun _ y hy => by
      rw [mem_singleton_iff.1 hy, ι.fderiv, hg₁d])
  have hHf : Smale.SmoothFamily (fun t : I => H t ()) Ω := by
    have := hH.smoothFamily (Smale.SmoothFamily.of_contDiff ι.contDiff)
      (Smale.SmoothFamily.of_contDiff (hTs 1))
    exact this.reindex (φ := fun t : I => (t, ())) (continuous_id.prodMk continuous_const)
  have hHi : ∀ t, ∀ x ∈ closedBall (0 : 𝔼 k) 1, Injective (fderiv ℝ (H t ()) x) :=
    fun t x hx => hH.family.injective_fderiv (t, ()) x (hDΩ hx)
  obtain ⟨O, hO, h0O, -, -, hHF⟩ := hH.near
  set g₂ : 𝔼 k → 𝔼 n := H 1 () with hg₂
  obtain ⟨ρ, hρ, hρO⟩ := Metric.isOpen_iff.1 hO 0 (h0O rfl)
  set a : ℝ := min ρ 1 / 2 with ha
  have ha0 : 0 < a := by positivity
  have haρ : a < ρ := by
    have := min_le_left ρ 1
    linarith
  have ha1 : a < 1 := by
    have := min_le_right ρ 1
    linarith
  have hg₂s : ContDiffOn ℝ ∞ g₂ Ω := hH.family.contDiffOn (1, ())
  have hg₂d : ∀ x ∈ Ω, DifferentiableAt ℝ g₂ x := fun x hx =>
    (hg₂s.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by simp)
  set sc : ℝ → ℝ := fun t => 1 - t + t * a with hsc
  have hscmem : ∀ t : I, 0 < sc t ∧ sc t ≤ 1 := by
    intro t
    have h1 : 0 ≤ (t : ℝ) * (1 - a) := mul_nonneg t.2.1 (by linarith)
    have h2 : (t : ℝ) * (1 - a) ≤ 1 - a := mul_le_of_le_one_left (by linarith) t.2.2
    constructor <;> simp only [hsc] <;> nlinarith
  have hscale : ∀ t : I, ∀ x ∈ Ω, sc t • x ∈ Ω := by
    intro t x hx
    rw [hΩ, mem_ball_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg (hscmem t).1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hscmem t).2).trans_lt hx
  have hscaleD : ∀ t : I, ∀ x ∈ closedBall (0 : 𝔼 k) 1, sc t • x ∈ closedBall (0 : 𝔼 k) 1 := by
    intro t x hx
    rw [mem_closedBall_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg (hscmem t).1.le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hscmem t).2).trans hx
  set S : ℝ → 𝔼 k → 𝔼 n := fun t x => g₂ (sc t • x) with hS
  have hSd : ∀ t : I, ∀ x ∈ Ω, fderiv ℝ (S t) x = sc t • fderiv ℝ g₂ (sc t • x) := by
    intro t x hx
    have h1 : HasFDerivAt (fun y : 𝔼 k => sc t • y)
        (sc t • ContinuousLinearMap.id ℝ (𝔼 k)) x := (hasFDerivAt_id x).const_smul (sc t)
    have h2 : HasFDerivAt (S t)
        ((fderiv ℝ g₂ (sc t • x)).comp (sc t • ContinuousLinearMap.id ℝ (𝔼 k))) x :=
      ((hg₂d _ (hscale t x hx)).hasFDerivAt).comp x h1
    rw [h2.fderiv, ContinuousLinearMap.comp_smul, ContinuousLinearMap.comp_id]
  have hSi : ∀ t : I, ∀ x ∈ closedBall (0 : 𝔼 k) 1, Injective (fderiv ℝ (S t) x) := by
    intro t x hx u v huv
    rw [hSd t x (hDΩ hx)] at huv
    exact hHi 1 _ (hscaleD t x hx) (smul_right_injective (𝔼 n) (hscmem t).1.ne' huv)
  have hSf : Smale.SmoothFamily (fun t : I => S t) Ω := by
    have h1 : Smale.SmoothFamily (fun (t : I) (x : 𝔼 k) => sc t • x) Ω :=
      (Smale.SmoothFamily.param (by fun_prop : Continuous fun t : I => sc t)).smul
        (Smale.SmoothFamily.of_contDiff contDiff_id)
    have h2 : Smale.SmoothFamily (fun _ : I => g₂) Ω :=
      Smale.SmoothFamily.of_contDiffAt fun x hx => hg₂s.contDiffAt (isOpen_ball.mem_nhds hx)
    exact h2.comp h1 fun t x hx => hscale t x hx
  set τ : ℝ → ℝ := fun t => (1 - t) * a + t with hτ
  have hτpos : ∀ t : I, 0 < τ t := by
    intro t
    have h1 : 0 ≤ (t : ℝ) * (1 - a) := mul_nonneg t.2.1 (by linarith)
    simp only [hτ]
    nlinarith
  set R : ℝ → 𝔼 k → 𝔼 n := fun t x => τ t • ι x with hR
  have hRd : ∀ t x, fderiv ℝ (R t) x = τ t • ι := fun t x =>
    (ι.hasFDerivAt.const_smul (τ t)).fderiv
  have hRi : ∀ t : I, ∀ x ∈ closedBall (0 : 𝔼 k) 1, Injective (fderiv ℝ (R t) x) := by
    intro t x _ u v huv
    rw [hRd] at huv
    exact hιi (smul_right_injective (𝔼 n) (hτpos t).ne' huv)
  have hRs : ∀ t, ContDiff ℝ ∞ (R t) := fun t => ι.contDiff.const_smul (τ t)
  have hRf : Smale.SmoothFamily (fun t : I => R t) Ω :=
    (Smale.SmoothFamily.param (by fun_prop : Continuous fun t : I => τ t)).smul
      (Smale.SmoothFamily.of_contDiff ι.contDiff)
  let gR : I → DiskImm k n := fun t => ⟨fun x => R t x, R t, hRs t, fun _ => rfl, hRi t⟩
  have hgR : ∀ t : I, EqOn (R t) (gR t).ext (closedBall 0 1) := fun t x hx =>
    ((gR t).ext_apply ⟨x, hx⟩).symm
  have hR0 : EqOn (R 0) (S 1) (closedBall 0 1) := by
    intro x hx
    have hax : a • x ∈ O := hρO (by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ha0.le]
      exact (mul_le_of_le_one_right ha0.le (mem_closedBall_zero_iff.1 hx)).trans_lt haρ)
    simp only [hR, hS, hτ, hsc, sub_zero, one_mul, add_zero, sub_self, zero_add]
    rw [hg₂, hHF () hax, map_smul]
  obtain ⟨d₂, hd₂⟩ := exists_diskImm_of_contDiffAt (F := g₂) (Ω := Ω)
    isOpen_ball hDΩ (fun x hx => hg₂s.contDiffAt (isOpen_ball.mem_nhds hx)) (hHi 1)
  have step2 : Joined (gT 1) d₂ := by
    refine joined_of_smoothFamily (fun t => H t ()) isOpen_ball hDΩ hHf hHi (fun x hx => ?_) hd₂
    change H 0 () x = (gT 1).ext x
    rw [hH.zero ()]
    exact hgT 1 hx
  have step3 : Joined d₂ (gR 0) := by
    refine joined_of_smoothFamily (fun t => S t) isOpen_ball hDΩ hSf hSi (fun x hx => ?_)
      (fun x hx => ?_)
    · change g₂ (sc 0 • x) = d₂.ext x
      rw [show sc 0 = 1 by simp [hsc], one_smul]
      exact hd₂ hx
    · exact (hR0 hx).symm.trans (hgR 0 hx)
  have step4 : Joined (gR 0) (flatImm h) := by
    refine joined_of_smoothFamily (fun t => R t) isOpen_ball hDΩ hRf hRi (hgR _) ?_
    intro x hx
    change τ 1 • ι x = (flatImm h).ext x
    simp only [hτ, sub_self, zero_mul, zero_add, one_smul]
    exact flatImm_ext_eqOn h hx
  exact step1.trans (step2.trans (step3.trans step4))

theorem joined_diskImm (h : k < n) (f g : DiskImm k n) : Joined f g :=
  (joined_flatImm h f).trans (joined_flatImm h g).symm

end Novikov.WallSurgery
