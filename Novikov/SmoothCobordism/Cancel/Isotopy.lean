module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.MetricSpace.Thickening
import Novikov.SmoothCobordism.Whitney.GlobalFlow
import OAI.DifferentialTopology.MorseLemma
import Novikov.PositiveDeterminantPath

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric
open scoped ContDiff NNReal

namespace Novikov.SmoothCobordism.Cancel

section BallIsotopy

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

structure BallIsotopy (ρ : ℝ) where
  field : ℝ × E → E
  contDiff_field : ContDiff ℝ ∞ field
  field_supp : ∀ t w, field (t, w) ≠ 0 → t ∈ Icc (1 / 8 : ℝ) (7 / 8) ∧ ‖w‖ ≤ ρ
  flow : ℝ × E → E
  contDiff_flow : ContDiff ℝ ∞ flow
  flow_zero : ∀ w, flow (0, w) = w
  hasDerivAt_flow : ∀ w t, HasDerivAt (fun s => flow (s, w)) (field (t, flow (t, w))) t

theorem eq_of_field_zero_outside {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {ρ : ℝ}
    {u u' : ℝ → F} (hu : ∀ t, HasDerivAt u (u' t) t) (h : ∀ t, ρ < ‖u t‖ → u' t = 0) {a : ℝ}
    (ha : ρ < ‖u a‖) (t : ℝ) : u t = u a := by
  have hc : Continuous u := continuous_iff_continuousAt.mpr fun t => (hu t).continuousAt
  have hcl : IsClosed {τ | u τ = u a} := isClosed_eq hc continuous_const
  have hop : IsOpen {τ | u τ = u a} := by
    refine isOpen_iff_mem_nhds.mpr fun τ (hτ : u τ = u a) => ?_
    have hn : {s | ρ < ‖u s‖} ∈ 𝓝 τ :=
      (isOpen_lt continuous_const hc.norm).mem_nhds (by rwa [mem_ofPred_eq, hτ])
    obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.mp hn
    refine Metric.mem_nhds_iff.mpr ⟨δ, hδ, fun s hs => ?_⟩
    have := (convex_ball τ δ).norm_image_sub_le_of_norm_hasDerivWithin_le (f := u) (f' := u')
      (C := 0) (fun x _ => (hu x).hasDerivWithinAt)
      (fun x hx => by rw [h x (hb hx), norm_zero]) (mem_ball_self hδ) hs
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    exact this.trans hτ
  have := IsClopen.eq_univ ⟨hcl, hop⟩ ⟨a, rfl⟩
  exact (this.symm ▸ mem_univ t : t ∈ {τ | u τ = u a})

variable {E} in
theorem exists_ballIsotopy [FiniteDimensional ℝ E] {ρ : ℝ} (hρ : 0 ≤ ρ) (V : ℝ × E → E)
    (hV : ContDiff ℝ ∞ V)
    (hsupp : ∀ t w, V (t, w) ≠ 0 → t ∈ Icc (1 / 8 : ℝ) (7 / 8) ∧ ‖w‖ ≤ ρ) :
    ∃ I : BallIsotopy E ρ, I.field = V := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set a : ContDiffBump (0 : ℝ) := ⟨3, 4, by norm_num, by norm_num⟩ with ha
  obtain ⟨β, hβ1⟩ : ∃ β : ContDiffBump (0 : E), ρ ≤ β.rIn :=
    ⟨⟨ρ + 1, ρ + 2, by linarith, by linarith⟩, by change ρ ≤ ρ + 1; linarith⟩
  set F : ℝ × E → ℝ × E := fun p => (a p.1 * β p.2, V p) with hF
  have hFs : ContDiff ℝ ∞ F :=
    ((a.contDiff.comp contDiff_fst).mul (β.contDiff.comp contDiff_snd)).prodMk hV
  have hFc : HasCompactSupport F := by
    refine HasCompactSupport.intro ((isCompact_Icc (a := (-4 : ℝ)) (b := 4)).prod
      (isCompact_closedBall (0 : E) (max β.rOut ρ))) fun p hp => ?_
    have h₁ : a p.1 * β p.2 = 0 := by
      by_contra h
      have h₁ : p.1 ∈ support a := left_ne_zero_of_mul h
      have h₂ : p.2 ∈ support β := right_ne_zero_of_mul h
      rw [a.support_eq, mem_ball_zero_iff, Real.norm_eq_abs] at h₁
      rw [β.support_eq, mem_ball_zero_iff] at h₂
      change |p.1| < 4 at h₁
      exact hp ⟨⟨(abs_lt.mp h₁).1.le, (abs_lt.mp h₁).2.le⟩,
        mem_closedBall_zero_iff.mpr (h₂.le.trans (le_max_left _ _))⟩
    have h₂ : V p = 0 := by
      by_contra h
      have := hsupp p.1 p.2 h
      exact hp ⟨⟨by linarith [this.1.1], by linarith [this.1.2]⟩,
        mem_closedBall_zero_iff.mpr (this.2.trans (le_max_right _ _))⟩
    exact Prod.ext h₁ h₂
  obtain ⟨Θ, hΘ, hΘ0, hΘd⟩ := Whitney.exists_global_flow hFs hFc
  have hs : ∀ w t, HasDerivAt (fun τ => (Θ (0, w) τ).1)
      (a (Θ (0, w) t).1 * β (Θ (0, w) t).2) t := fun w t =>
    (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt t (hΘd (0, w) t)
  have hu : ∀ w t, HasDerivAt (fun τ => (Θ (0, w) τ).2) (V (Θ (0, w) t)) t := fun w t =>
    (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt t (hΘd (0, w) t)
  have hz : ∀ w t, ρ < ‖(Θ (0, w) t).2‖ → V (Θ (0, w) t) = 0 := fun w t h => by
    by_contra h'
    exact absurd (hsupp _ _ h').2 (not_le.mpr h)
  have hu0 : ∀ w, (Θ (0, w) 0).2 = w := fun w => by rw [hΘ0]
  have key : ∀ w t, V (Θ (0, w) t) = V (t, (Θ (0, w) t).2) := by
    intro w t
    by_cases hw : ρ < ‖w‖
    · have h := eq_of_field_zero_outside (hu w) (hz w) (a := 0) (by rwa [hu0]) t
      rw [hu0] at h
      have h0 : ∀ s, V (s, w) = 0 := fun s => by
        by_contra h'
        exact absurd (hsupp _ _ h').2 (not_le.mpr hw)
      rw [show V (t, (Θ (0, w) t).2) = 0 by rw [h]; exact h0 t]
      exact hz w t (by rwa [h])
    have inv : ∀ τ, ‖(Θ (0, w) τ).2‖ ≤ ρ := by
      intro τ
      by_contra h
      have h' := eq_of_field_zero_outside (hu w) (hz w) (not_le.mp h) 0
      rw [hu0] at h'
      exact hw (h' ▸ not_le.mp h)
    have hβ : ∀ τ, β (Θ (0, w) τ).2 = 1 := fun τ =>
      β.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr ((inv τ).trans hβ1))
    have hsd : ∀ τ, HasDerivAt (fun τ => (Θ (0, w) τ).1) (a (Θ (0, w) τ).1) τ := fun τ => by
      have := hs w τ
      rwa [hβ, mul_one] at this
    have ha1 : ∀ s : ℝ, |s| ≤ 3 → a s = 1 := fun s hs =>
      a.one_of_mem_closedBall (by
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs]
        exact hs)
    have hs0 : (Θ (0, w) 0).1 = 0 := by rw [hΘ0]
    obtain ⟨K, hK⟩ := (a.contDiff (n := 1)).lipschitzWith_of_hasCompactSupport a.hasCompactSupport
      one_ne_zero
    have hid : EqOn (fun τ => (Θ (0, w) τ).1) id (Icc (-3) 3) := by
      refine ODE_solution_unique_of_mem_Icc (v := fun _ => a) (s := fun _ => univ) (K := K)
        (t₀ := 0) (fun _ _ => hK.lipschitzOnWith) (by norm_num)
        (continuous_iff_continuousAt.mpr fun τ => (hsd τ).continuousAt).continuousOn
        (fun τ _ => hsd τ) (fun _ _ => mem_univ _) continuous_id.continuousOn (fun τ hτ => ?_)
        (fun _ _ => mem_univ _) hs0
      change HasDerivAt id (a τ) τ
      rw [ha1 τ (abs_le.mpr ⟨hτ.1.le, hτ.2.le⟩)]
      exact hasDerivAt_id τ
    have hmono : Monotone fun τ => (Θ (0, w) τ).1 :=
      monotone_of_deriv_nonneg (fun τ => (hsd τ).differentiableAt) fun τ => by
        rw [(hsd τ).deriv]
        exact a.nonneg
    by_cases ht : t ∈ Icc (-3 : ℝ) 3
    · rw [show V (t, (Θ (0, w) t).2) = V ((Θ (0, w) t).1, (Θ (0, w) t).2) by
        rw [show (Θ (0, w) t).1 = t from hid ht]]
    have far : ∀ s : ℝ, s ≤ -3 ∨ 3 ≤ s → V (s, (Θ (0, w) t).2) = 0 := fun s hs => by
      by_contra h'
      have := (hsupp _ _ h').1
      rcases hs with h | h
      · linarith [this.1]
      · linarith [this.2]
    have h₁ : t ≤ -3 ∨ 3 ≤ t := by
      rcases le_or_gt t (-3) with h | h
      · exact Or.inl h
      exact Or.inr (le_of_lt (not_le.mp fun h' => ht ⟨h.le, h'⟩))
    have h₂ : (Θ (0, w) t).1 ≤ -3 ∨ 3 ≤ (Θ (0, w) t).1 := by
      rcases h₁ with h | h
      · exact Or.inl ((hmono h).trans_eq (hid ⟨le_rfl, by norm_num⟩))
      · exact Or.inr ((hid ⟨by norm_num, le_rfl⟩).symm.trans_le (hmono h))
    rw [far t h₁]
    exact far _ h₂
  refine ⟨{
    field := V
    contDiff_field := hV
    field_supp := hsupp
    flow := fun p => (Θ (0, p.2) p.1).2
    contDiff_flow := ?_
    flow_zero := hu0
    hasDerivAt_flow := fun w t => (hu w t).congr_deriv (key w t) }, rfl⟩
  exact contDiff_snd.comp (hΘ.comp ((contDiff_const.prodMk contDiff_snd).prodMk contDiff_fst))

namespace BallIsotopy

variable {E} {ρ : ℝ} (I : BallIsotopy E ρ)

def map (w : E) : E :=
  I.flow (1, w)

theorem contDiff_map : ContDiff ℝ ∞ I.map :=
  I.contDiff_flow.comp (contDiff_const.prodMk contDiff_id)

variable [FiniteDimensional ℝ E]

theorem hasCompactSupport_field : HasCompactSupport I.field := by
  refine HasCompactSupport.intro ((isCompact_Icc (a := (1 / 8 : ℝ)) (b := 7 / 8)).prod
    (isCompact_closedBall (0 : E) ρ)) fun p hp => ?_
  by_contra h
  have := I.field_supp p.1 p.2 h
  exact hp ⟨this.1, mem_closedBall_zero_iff.mpr this.2⟩

theorem lipschitz_field : ∃ K : ℝ≥0, LipschitzWith K I.field :=
  I.contDiff_field.lipschitzWith_of_hasCompactSupport I.hasCompactSupport_field (by simp)

theorem unique {u v : ℝ → E} {t₀ : ℝ} (h : u t₀ = v t₀)
    (hu : ∀ t, HasDerivAt u (I.field (t, u t)) t)
    (hv : ∀ t, HasDerivAt v (I.field (t, v t)) t) : u = v := by
  obtain ⟨K, hK⟩ := I.lipschitz_field
  have hKt : ∀ t : ℝ, LipschitzWith K fun w => I.field (t, w) := fun t =>
    LipschitzWith.of_dist_le_mul fun x y => by
      have := hK.dist_le_mul (t, x) (t, y)
      simpa [Prod.dist_eq] using this
  exact ODE_solution_unique_univ (v := fun t w => I.field (t, w)) (s := fun _ => univ) (K := K)
    (fun t => (hKt t).lipschitzOnWith) (fun t => ⟨hu t, mem_univ _⟩)
    (fun t => ⟨hv t, mem_univ _⟩) h

omit [FiniteDimensional ℝ E] in
theorem flow_of_le {t : ℝ} (ht : t ≤ 1 / 8) (w : E) : I.flow (t, w) = w := by
  have h : ∀ s ∈ Iic (1 / 8 : ℝ), HasDerivWithinAt (fun s => I.flow (s, w)) 0 (Iic (1 / 8)) s := by
    have key : EqOn (fun s => I.field (s, I.flow (s, w))) 0 (Iio (1 / 8)) := fun s hs => by
      by_contra h
      exact absurd (I.field_supp _ _ h).1.1 (not_le.mpr hs)
    have hc : Continuous fun s => I.field (s, I.flow (s, w)) :=
      I.contDiff_field.continuous.comp (continuous_id.prodMk
        (I.contDiff_flow.continuous.comp (continuous_id.prodMk continuous_const)))
    intro s hs
    have h0 : I.field (s, I.flow (s, w)) = 0 := by
      have := key.closure hc continuous_const
      rw [closure_Iio] at this
      exact this hs
    exact h0 ▸ (I.hasDerivAt_flow w s).hasDerivWithinAt
  have := (convex_Iic (1 / 8 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le h (C := 0)
    (fun _ _ => by simp) (show (0 : ℝ) ∈ Iic (1 / 8 : ℝ) by norm_num [mem_Iic]) ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, I.flow_zero] at this
  exact this

omit [FiniteDimensional ℝ E] in
theorem flow_of_ge {t : ℝ} (ht : 7 / 8 ≤ t) (w : E) : I.flow (t, w) = I.map w := by
  have h : ∀ s ∈ Ici (7 / 8 : ℝ), HasDerivWithinAt (fun s => I.flow (s, w)) 0 (Ici (7 / 8)) s := by
    have key : EqOn (fun s => I.field (s, I.flow (s, w))) 0 (Ioi (7 / 8)) := fun s hs => by
      by_contra h
      exact absurd (I.field_supp _ _ h).1.2 (not_le.mpr hs)
    have hc : Continuous fun s => I.field (s, I.flow (s, w)) :=
      I.contDiff_field.continuous.comp (continuous_id.prodMk
        (I.contDiff_flow.continuous.comp (continuous_id.prodMk continuous_const)))
    intro s hs
    have h0 : I.field (s, I.flow (s, w)) = 0 := by
      have := key.closure hc continuous_const
      rw [closure_Ioi] at this
      exact this hs
    exact h0 ▸ (I.hasDerivAt_flow w s).hasDerivWithinAt
  have := (convex_Ici (7 / 8 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le h (C := 0)
    (fun _ _ => by simp) (show (1 : ℝ) ∈ Ici (7 / 8 : ℝ) by norm_num [mem_Ici]) ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
  exact this

theorem flow_of_norm_gt {w : E} (hw : ρ < ‖w‖) (t : ℝ) : I.flow (t, w) = w := by
  have h := I.unique (u := fun s => I.flow (s, w)) (v := fun _ => w) (t₀ := 0) (I.flow_zero w)
    (I.hasDerivAt_flow w) fun s => by
      have h0 : I.field (s, w) = 0 := by
        by_contra h
        exact absurd (I.field_supp _ _ h).2 (not_le.mpr hw)
      rw [h0]
      exact hasDerivAt_const s w
  exact congrFun h t

theorem map_of_norm_gt {w : E} (hw : ρ < ‖w‖) : I.map w = w :=
  I.flow_of_norm_gt hw 1

omit [FiniteDimensional ℝ E] in
def mono {ρ' : ℝ} (h : ρ ≤ ρ') : BallIsotopy E ρ' :=
  { I with field_supp := fun t w hw => ⟨(I.field_supp t w hw).1, (I.field_supp t w hw).2.trans h⟩ }

omit [FiniteDimensional ℝ E] in
theorem field_eq_zero_of_le {t : ℝ} (ht : t ≤ 1 / 8) (w : E) : I.field (t, w) = 0 := by
  have h : EqOn (fun s => I.field (s, w)) 0 (Iio (1 / 8)) := fun s hs => by
    by_contra h
    exact absurd (I.field_supp _ _ h).1.1 (not_le.mpr hs)
  have := h.closure (I.contDiff_field.continuous.comp (continuous_id.prodMk continuous_const))
    continuous_const
  rw [closure_Iio] at this
  exact this ht

omit [FiniteDimensional ℝ E] in
theorem field_eq_zero_of_ge {t : ℝ} (ht : 7 / 8 ≤ t) (w : E) : I.field (t, w) = 0 := by
  have h : EqOn (fun s => I.field (s, w)) 0 (Ioi (7 / 8)) := fun s hs => by
    by_contra h
    exact absurd (I.field_supp _ _ h).1.2 (not_le.mpr hs)
  have := h.closure (I.contDiff_field.continuous.comp (continuous_id.prodMk continuous_const))
    continuous_const
  rw [closure_Ioi] at this
  exact this ht

omit [FiniteDimensional ℝ E] in
def refl (ρ : ℝ) : BallIsotopy E ρ where
  field _ := 0
  contDiff_field := contDiff_const
  field_supp _ _ h := absurd rfl h
  flow p := p.2
  contDiff_flow := contDiff_snd
  flow_zero _ := rfl
  hasDerivAt_flow w t := hasDerivAt_const t w

omit [FiniteDimensional ℝ E] in
theorem map_refl (ρ : ℝ) (w : E) : (refl (E := E) ρ).map w = w :=
  rfl

omit [FiniteDimensional ℝ E] in
theorem exists_trans (J : BallIsotopy E ρ) :
    ∃ K : BallIsotopy E ρ, ∀ w, K.map w = J.map (I.map w) := by
  set F : ℝ × E → E := fun p =>
    (2 : ℝ) • I.field (2 * p.1 - 1 / 8, p.2) + (2 : ℝ) • J.field (2 * p.1 - 7 / 8, p.2) with hF
  set Ψ : ℝ × E → E := fun p =>
    J.flow (2 * p.1 - 7 / 8, I.flow (2 * p.1 - 1 / 8, p.2)) with hΨ
  have haff : ∀ a : ℝ, ContDiff ℝ ∞ fun p : ℝ × E => 2 * p.1 - a := fun a =>
    (contDiff_const.mul contDiff_fst).sub contDiff_const
  have haff' : ∀ a t : ℝ, HasDerivAt (fun s : ℝ => 2 * s - a) 2 t := fun a t => by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const a
  have hFs : ContDiff ℝ ∞ F :=
    ((I.contDiff_field.comp ((haff _).prodMk contDiff_snd)).const_smul (2 : ℝ)).add
      ((J.contDiff_field.comp ((haff _).prodMk contDiff_snd)).const_smul (2 : ℝ))
  have hΨs : ContDiff ℝ ∞ Ψ :=
    J.contDiff_flow.comp ((haff _).prodMk
      (I.contDiff_flow.comp ((haff _).prodMk contDiff_snd)))
  have left : ∀ w, ∀ t ∈ Iic (1 / 2 : ℝ), Ψ (t, w) = I.flow (2 * t - 1 / 8, w) := by
    intro w t (ht : t ≤ 1 / 2)
    exact J.flow_of_le (by linarith) _
  have right : ∀ w, ∀ t ∈ Ici (1 / 2 : ℝ), Ψ (t, w) = J.flow (2 * t - 7 / 8, I.map w) := by
    intro w t (ht : 1 / 2 ≤ t)
    exact congrArg (fun z => J.flow (2 * t - 7 / 8, z)) (I.flow_of_ge (by linarith) w)
  have dl : ∀ w, ∀ t ∈ Iic (1 / 2 : ℝ),
      HasDerivWithinAt (fun s => Ψ (s, w)) (F (t, Ψ (t, w))) (Iic (1 / 2)) t := by
    intro w t ht
    have h := (I.hasDerivAt_flow w (2 * t - 1 / 8)).scomp t (haff' (1 / 8) t)
    refine (h.hasDerivWithinAt.congr (left w) (left w t ht)).congr_deriv ?_
    have h0 : J.field (2 * t - 7 / 8, Ψ (t, w)) = 0 :=
      J.field_eq_zero_of_le (by linarith [show t ≤ 1 / 2 from ht]) _
    change _ = (2 : ℝ) • I.field (2 * t - 1 / 8, Ψ (t, w)) +
      (2 : ℝ) • J.field (2 * t - 7 / 8, Ψ (t, w))
    rw [h0, smul_zero, add_zero, left w t ht]
  have dr : ∀ w, ∀ t ∈ Ici (1 / 2 : ℝ),
      HasDerivWithinAt (fun s => Ψ (s, w)) (F (t, Ψ (t, w))) (Ici (1 / 2)) t := by
    intro w t ht
    have h := (J.hasDerivAt_flow (I.map w) (2 * t - 7 / 8)).scomp t (haff' (7 / 8) t)
    refine (h.hasDerivWithinAt.congr (right w) (right w t ht)).congr_deriv ?_
    have h0 : I.field (2 * t - 1 / 8, Ψ (t, w)) = 0 :=
      I.field_eq_zero_of_ge (by linarith [show 1 / 2 ≤ t from ht]) _
    change _ = (2 : ℝ) • I.field (2 * t - 1 / 8, Ψ (t, w)) +
      (2 : ℝ) • J.field (2 * t - 7 / 8, Ψ (t, w))
    rw [h0, smul_zero, zero_add, right w t ht]
  refine ⟨{
    field := F
    contDiff_field := hFs
    field_supp := fun t w h => ?_
    flow := Ψ
    contDiff_flow := hΨs
    flow_zero := fun w => ?_
    hasDerivAt_flow := fun w t => ?_ }, fun w => ?_⟩
  · by_cases hI : I.field (2 * t - 1 / 8, w) = 0
    · have hJ : J.field (2 * t - 7 / 8, w) ≠ 0 := fun hJ => h (by
        change (2 : ℝ) • I.field (2 * t - 1 / 8, w) + (2 : ℝ) • J.field (2 * t - 7 / 8, w) = 0
        rw [hI, hJ, smul_zero, add_zero])
      have := J.field_supp _ _ hJ
      exact ⟨⟨by linarith [this.1.1], by linarith [this.1.2]⟩, this.2⟩
    · have := I.field_supp _ _ hI
      exact ⟨⟨by linarith [this.1.1], by linarith [this.1.2]⟩, this.2⟩
  · rw [left w 0 (show (0 : ℝ) ≤ 1 / 2 by norm_num)]
    exact I.flow_of_le (by norm_num) w
  · rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
    · exact (dl w t ht.le).hasDerivAt (Iic_mem_nhds ht)
    · have := (dl w _ (show (1 / 2 : ℝ) ∈ Iic (1 / 2) from le_rfl)).union
        (dr w _ (show (1 / 2 : ℝ) ∈ Ici (1 / 2) from le_rfl))
      rwa [Iic_union_Ici, hasDerivWithinAt_univ] at this
    · exact (dr w t ht.le).hasDerivAt (Ici_mem_nhds ht)
  · change Ψ (1, w) = J.map (I.map w)
    rw [right w 1 (show (1 / 2 : ℝ) ≤ 1 by norm_num)]
    exact J.flow_of_ge (by norm_num) _

theorem exists_reverse (hρ : 0 ≤ ρ) :
    ∃ J : BallIsotopy E ρ, (∀ w, J.map (I.map w) = w) ∧ ∀ w, I.map (J.map w) = w := by
  have flip : ContDiff ℝ ∞ fun p : ℝ × E => (1 - p.1, p.2) :=
    (contDiff_const.sub contDiff_fst).prodMk contDiff_snd
  obtain ⟨J, hJ⟩ := exists_ballIsotopy hρ (fun p => -I.field (1 - p.1, p.2))
    (I.contDiff_field.comp flip).neg fun t w h => by
      have := I.field_supp (1 - t) w fun h0 => h (by simp [h0])
      exact ⟨⟨by linarith [this.1.2], by linarith [this.1.1]⟩, this.2⟩
  have hsub : ∀ t : ℝ, HasDerivAt (fun s : ℝ => 1 - s) (-1) t := fun t => by
    simpa using (hasDerivAt_id t).const_sub 1
  have rev : ∀ (A C : BallIsotopy E ρ), (∀ t w, C.field (t, w) = -A.field (1 - t, w)) →
      ∀ w, C.map (A.map w) = w := by
    intro A C h w
    have hd : ∀ t, HasDerivAt (fun s => A.flow (1 - s, w)) (C.field (t, A.flow (1 - t, w))) t := by
      intro t
      refine ((A.hasDerivAt_flow w (1 - t)).scomp t (hsub t)).congr_deriv ?_
      rw [h, neg_one_smul]
    have := C.unique (u := fun s => C.flow (s, A.map w)) (v := fun s => A.flow (1 - s, w))
      (t₀ := 0) (by rw [C.flow_zero, sub_zero]; rfl) (C.hasDerivAt_flow _) hd
    have := congrFun this 1
    rw [sub_self, A.flow_zero] at this
    exact this
  refine ⟨J, rev I J fun t w => by rw [hJ], rev J I fun t w => ?_⟩
  rw [hJ]
  change I.field (t, w) = - -I.field (1 - (1 - t), w)
  rw [neg_neg, sub_sub_cancel]

end BallIsotopy

end BallIsotopy

section Localization

variable {P Q : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

def blockP (L : P × Q →L[ℝ] P × Q) : P →L[ℝ] P :=
  (ContinuousLinearMap.fst ℝ P Q).comp (L.comp (ContinuousLinearMap.inl ℝ P Q))

theorem exists_step (H : ℝ × (P × Q) → P × Q) (hH : ContDiff ℝ ∞ H) (h0 : ∀ t, H (t, 0) = 0)
    (hinv : ∀ t ∈ Icc (0 : ℝ) 1, (fderiv ℝ (fun x => H (t, x)) 0).IsInvertible)
    (hblock : ∀ t ∈ Icc (0 : ℝ) 1,
      Injective (blockP (fderiv ℝ (fun x => H (t, x)) 0))) :
    ∃ h > (0 : ℝ), ∃ r > (0 : ℝ), ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ t₁ ∈ Icc (0 : ℝ) 1, |t₁ - t₀| ≤ h →
      ∀ ρ > (0 : ℝ), ∃ I : BallIsotopy (P × Q) ρ,
        (∀ᶠ x in 𝓝 (0 : P × Q), I.map (H (t₀, x)) = H (t₁, x)) ∧
        ∀ x : P, ‖x‖ < r → (I.map (H (t₀, (x, 0)))).1 = 0 → x = 0 := by
  have : CompleteSpace P := FiniteDimensional.complete ℝ P
  have : CompleteSpace Q := FiniteDimensional.complete ℝ Q
  set I01 := Icc (0 : ℝ) 1
  have hI01 : IsCompact I01 := isCompact_Icc
  set D : ℝ × (P × Q) → (P × Q →L[ℝ] P × Q) := fun z =>
    (fderiv ℝ H z).comp (ContinuousLinearMap.inr ℝ ℝ (P × Q)) with hD
  have hDs : ContDiff ℝ ∞ D :=
    (hH.fderiv_right (by simp)).clm_comp contDiff_const
  have hHd : ∀ z, HasFDerivAt H (fderiv ℝ H z) z := fun z =>
    (hH.differentiable (by simp) z).hasFDerivAt
  have hDx : ∀ t x, HasFDerivAt (fun x => H (t, x)) (D (t, x)) x := fun t x =>
    (hHd (t, x)).comp x (hasFDerivAt_prodMk_right t x)
  have hD0 : ∀ t, fderiv ℝ (fun x => H (t, x)) 0 = D (t, 0) := fun t => (hDx t 0).fderiv
  set dt : ℝ × (P × Q) → P × Q := fun z => fderiv ℝ H z (1, 0) with hdt
  have hdts : ContDiff ℝ ∞ dt := (hH.fderiv_right (by simp)).clm_apply contDiff_const
  have htime : ∀ t x, HasDerivAt (fun s => H (s, x)) (dt (t, x)) t := by
    intro t x
    have := (hHd (t, x)).comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
    exact this
  have hdt0 : ∀ t, dt (t, 0) = 0 := by
    intro t
    have h := htime t 0
    have e : (fun s => H (s, (0 : P × Q))) = fun _ => 0 := funext h0
    rw [e] at h
    exact h.unique (hasDerivAt_const t (0 : P × Q))
  set G : ℝ × (P × Q) → ℝ × (P × Q) := fun z => (z.1, H z) with hG
  have hGs : ContDiff ℝ ∞ G := contDiff_fst.prodMk hH
  set Inv : Set (ℝ × (P × Q)) := {z | (D z).IsInvertible} with hInv
  have hInvo : IsOpen Inv := by
    have : IsOpen {M : P × Q →L[ℝ] P × Q | M.IsInvertible} := by
      have e : {M : P × Q →L[ℝ] P × Q | M.IsInvertible} =
          range ((↑) : ((P × Q) ≃L[ℝ] (P × Q)) → (P × Q →L[ℝ] P × Q)) := rfl
      rw [e]
      exact ContinuousLinearEquiv.isOpen
    exact this.preimage hDs.continuous
  have hGd : ∀ z ∈ Inv, ∃ e : (ℝ × (P × Q)) ≃L[ℝ] (ℝ × (P × Q)),
      HasFDerivAt G (e : ℝ × (P × Q) →L[ℝ] ℝ × (P × Q)) z := by
    intro z hz
    obtain ⟨e, he⟩ := hz
    set a : P × Q := fderiv ℝ H z (1, 0)
    have hsplit : ∀ (τ : ℝ) (v : P × Q), fderiv ℝ H z (τ, v) = τ • a + e v := by
      intro τ v
      have h1 : (τ, v) = τ • ((1 : ℝ), (0 : P × Q)) + (0, v) := by simp
      rw [h1, map_add, map_smul]
      congr 1
      exact (DFunLike.congr_fun he v).symm
    set f₁ : ℝ × (P × Q) →ₗ[ℝ] ℝ × (P × Q) :=
      (LinearMap.fst ℝ ℝ (P × Q)).prod (fderiv ℝ H z).toLinearMap
    set g₁ : ℝ × (P × Q) →ₗ[ℝ] ℝ × (P × Q) :=
      (LinearMap.fst ℝ ℝ (P × Q)).prod (e.symm.toLinearEquiv.toLinearMap.comp
        (LinearMap.snd ℝ ℝ (P × Q) - (LinearMap.fst ℝ ℝ (P × Q)).smulRight a))
    have h12 : f₁.comp g₁ = LinearMap.id := by
      refine LinearMap.ext fun w => Prod.ext rfl ?_
      change fderiv ℝ H z (w.1, e.symm (w.2 - w.1 • a)) = w.2
      rw [hsplit, e.apply_symm_apply, add_sub_cancel]
    have h21 : g₁.comp f₁ = LinearMap.id := by
      refine LinearMap.ext fun w => Prod.ext rfl ?_
      change e.symm (fderiv ℝ H z (w.1, w.2) - w.1 • a) = w.2
      rw [hsplit, add_sub_cancel_left, e.symm_apply_apply]
    refine ⟨(LinearEquiv.ofLinearMap f₁ g₁ h12 h21).toContinuousLinearEquiv, ?_⟩
    exact hasFDerivAt_fst.prodMk (hHd z)
  have hz0 : ∀ t ∈ I01, ((t, 0) : ℝ × (P × Q)) ∈ Inv := fun t ht => by
    change (D (t, 0)).IsInvertible
    rw [← hD0]
    exact hinv t ht
  set K0 : Set (ℝ × (P × Q)) := I01 ×ˢ {0}
  have hK0 : IsCompact K0 := hI01.prod isCompact_singleton
  have hloc : ∀ t : I01, ∃ U : Set (ℝ × (P × Q)), IsOpen U ∧ ((t : ℝ), (0 : P × Q)) ∈ U ∧
      InjOn G U := by
    intro t
    obtain ⟨e, he⟩ := hGd _ (hz0 t t.2)
    set ψ := (hGs.contDiffAt (x := ((t : ℝ), (0 : P × Q)))).toOpenPartialHomeomorph G he
      (by simp)
    refine ⟨ψ.source, ψ.open_source,
      (hGs.contDiffAt).mem_toOpenPartialHomeomorph_source he (by simp), ?_⟩
    exact ψ.injOn
  choose U hUo hUm hUi using hloc
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric hK0 hUo fun z hz => by
    obtain ⟨a, x⟩ := z
    obtain ⟨h1, rfl : x = 0⟩ := hz
    exact mem_iUnion.mpr ⟨⟨a, h1⟩, hUm _⟩
  set O : Set (ℝ × (P × Q)) := (Ioo (-(δ / 2)) (1 + δ / 2) ×ˢ ball 0 δ) ∩ Inv with hO
  have hOo : IsOpen O := (isOpen_Ioo.prod isOpen_ball).inter hInvo
  have hGinj : InjOn G O := by
    rintro ⟨a, x⟩ hx ⟨a', x'⟩ hx' he
    obtain rfl : a = a' := congrArg Prod.fst he
    obtain ⟨b, hb, hab⟩ : ∃ b ∈ I01, |a - b| < δ := by
      have h := hx.1.1
      refine ⟨max 0 (min a 1), ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩,
        abs_lt.mpr ?_⟩
      rcases le_total a 0 with h1 | h1
      · rw [min_eq_left (h1.trans zero_le_one), max_eq_left h1]
        exact ⟨by linarith [h.1], by linarith⟩
      rcases le_total a 1 with h2 | h2
      · rw [min_eq_left h2, max_eq_right h1]
        exact ⟨by linarith, by linarith⟩
      · rw [min_eq_right h2, max_eq_right zero_le_one]
        exact ⟨by linarith, by linarith [h.2]⟩
    obtain ⟨i, hi⟩ := hleb (b, 0) ⟨hb, rfl⟩
    have m : ∀ y ∈ ball (0 : P × Q) δ, (a, y) ∈ U i := by
      intro y hy
      refine hi ?_
      rw [mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨by rwa [Real.dist_eq], hy⟩
    exact hUi i (m x hx.1.2) (m x' hx'.1.2) he
  have hsubO : K0 ⊆ O := by
    rintro ⟨a, x⟩ ⟨ha, rfl : x = 0⟩
    exact ⟨⟨⟨by linarith [ha.1], by linarith [ha.2]⟩, mem_ball_self hδ⟩, hz0 a ha⟩
  have hGO : IsOpen (G '' O) := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨e, he⟩ := hGd z hz.2
    have hs : HasStrictFDerivAt G (e : ℝ × (P × Q) →L[ℝ] ℝ × (P × Q)) z :=
      hGs.contDiffAt.hasStrictFDerivAt' he (by simp)
    rw [← hs.map_nhds_eq_of_equiv]
    exact image_mem_map (hOo.mem_nhds hz)
  set Gi : ℝ × (P × Q) → ℝ × (P × Q) := invFunOn G O with hGi
  have hGiG : ∀ z ∈ O, Gi (G z) = z := fun z hz => hGinj.leftInvOn_invFunOn hz
  have hGis : ContDiffOn ℝ ∞ Gi (G '' O) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨e, he⟩ := hGd z hz.2
    have hs : HasStrictFDerivAt G (e : ℝ × (P × Q) →L[ℝ] ℝ × (P × Q)) z :=
      hGs.contDiffAt.hasStrictFDerivAt' he (by simp)
    have hl : ContDiffAt ℝ ∞ (hs.localInverse G e z) (G z) :=
      (hGs.contDiffAt).to_localInverse he (by simp)
    refine (hl.congr_of_eventuallyEq ?_).contDiffWithinAt
    have h1 : ∀ᶠ w in 𝓝 (G z), hs.localInverse G e z w ∈ O := by
      have := hs.localInverse_continuousAt.tendsto
      rw [hs.localInverse_apply_image] at this
      exact this.eventually (hOo.mem_nhds hz)
    filter_upwards [h1, hs.eventually_right_inverse] with w hw hr
    calc Gi w = Gi (G (hs.localInverse G e z w)) := by rw [hr]
      _ = hs.localInverse G e z w := hGiG _ hw
  have hGK : G '' K0 = K0 := by
    have e : EqOn G id K0 := by
      rintro ⟨a, x⟩ ⟨-, rfl : x = 0⟩
      exact Prod.ext rfl (h0 a)
    rw [e.image_eq, image_id]
  obtain ⟨ε₁, hε₁, hthick⟩ := hK0.exists_cthickening_subset_open hGO
    (hGK ▸ image_mono hsubO)
  have hbox : ∀ a ∈ I01, ∀ y ∈ closedBall (0 : P × Q) ε₁, (a, y) ∈ G '' O := by
    intro a ha y hy
    refine hthick (mem_cthickening_of_dist_le _ (a, 0) _ _ ⟨ha, rfl⟩ ?_)
    rw [Prod.dist_eq, dist_self]
    exact max_le hε₁.le (mem_closedBall.mp hy)
  set X : ℝ × (P × Q) → P × Q := fun z => dt (z.1, (Gi z).2) with hX
  have hXs : ContDiffOn ℝ ∞ X (G '' O) :=
    hdts.comp_contDiffOn (contDiffOn_fst.prodMk (contDiff_snd.comp_contDiffOn hGis))
  have hXH : ∀ a x, (a, x) ∈ O → X (a, H (a, x)) = dt (a, x) := by
    intro a x h
    change dt (a, (Gi (G (a, x))).2) = _
    rw [hGiG _ h]
  have hX0 : ∀ a ∈ I01, X (a, 0) = 0 := by
    intro a ha
    have := hXH a 0 (hsubO ⟨ha, rfl⟩)
    rwa [h0, hdt0] at this
  obtain ⟨M, hM0, hM⟩ : ∃ M > (0 : ℝ), ∀ a ∈ I01, ∀ y ∈ closedBall (0 : P × Q) ε₁,
      ‖X (a, y)‖ ≤ M * ‖y‖ := by
    set DX : ℝ × (P × Q) → (P × Q →L[ℝ] P × Q) := fun z =>
      (fderiv ℝ X z).comp (ContinuousLinearMap.inr ℝ ℝ (P × Q))
    have hDXc : ContinuousOn DX (G '' O) :=
      (hXs.continuousOn_fderiv_of_isOpen hGO (by simp)).clm_comp continuousOn_const
    obtain ⟨M, hM⟩ := (hI01.prod (isCompact_closedBall (0 : P × Q) ε₁)).exists_bound_of_continuousOn
      (hDXc.mono fun z hz => hbox z.1 hz.1 z.2 hz.2)
    refine ⟨|M| + 1, by positivity, fun a ha y hy => ?_⟩
    have := (convex_closedBall (0 : P × Q) ε₁).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun y => X (a, y)) (f' := fun y => DX (a, y)) (C := |M| + 1)
      (fun w hw => by
        have h : HasFDerivAt X (fderiv ℝ X (a, w)) (a, w) :=
          ((hXs.contDiffAt (hGO.mem_nhds (hbox a ha w hw))).differentiableAt
            (by simp)).hasFDerivAt
        exact (h.comp w (hasFDerivAt_prodMk_right a w)).hasFDerivWithinAt)
      (fun w hw => (hM (a, w) ⟨ha, hw⟩).trans ((le_abs_self M).trans (by linarith)))
      (mem_closedBall_self hε₁.le) hy
    rwa [hX0 a ha, sub_zero, sub_zero] at this
  obtain ⟨δ₁, hδ₁, hδ₁O, hδ₁b⟩ : ∃ δ₁ > (0 : ℝ),
      (∀ a ∈ I01, ∀ x ∈ closedBall (0 : P × Q) δ₁, (a, x) ∈ O) ∧ δ₁ ≤ 1 := by
    obtain ⟨e, he, ht⟩ := hK0.exists_cthickening_subset_open hOo hsubO
    refine ⟨min e 1, lt_min he one_pos, fun a ha x hx => ?_, min_le_right _ _⟩
    refine ht (mem_cthickening_of_dist_le _ (a, 0) _ _ ⟨ha, rfl⟩ ?_)
    rw [Prod.dist_eq, dist_self]
    exact max_le he.le ((mem_closedBall.mp hx).trans (min_le_left _ _))
  obtain ⟨Cc, hCc0, hCc⟩ : ∃ Cc > (0 : ℝ), ∀ a ∈ I01, ∀ x ∈ closedBall (0 : P × Q) δ₁,
      ‖H (a, x)‖ ≤ Cc * ‖x‖ := by
    obtain ⟨C, hC⟩ := (hI01.prod (isCompact_closedBall (0 : P × Q) δ₁)).exists_bound_of_continuousOn
      (hDs.continuous.continuousOn (s := I01 ×ˢ closedBall (0 : P × Q) δ₁))
    refine ⟨|C| + 1, by positivity, fun a ha x hx => ?_⟩
    have := (convex_closedBall (0 : P × Q) δ₁).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun x => H (a, x)) (f' := fun x => D (a, x)) (C := |C| + 1)
      (fun w _ => (hDx a w).hasFDerivWithinAt)
      (fun w hw => (hC (a, w) ⟨ha, hw⟩).trans ((le_abs_self C).trans (by linarith)))
      (mem_closedBall_self hδ₁.le) hx
    rwa [h0, sub_zero, sub_zero] at this
  obtain ⟨c, hc0, hc⟩ : ∃ c > (0 : ℝ), ∀ a ∈ I01, ∀ x : P,
      2 * c * ‖x‖ ≤ ‖blockP (D (a, 0)) x‖ := by
    have hcont : Continuous fun z : ℝ × P => blockP (D (z.1, 0)) z.2 := by
      have h1 : Continuous fun z : ℝ × P => D (z.1, 0) :=
        hDs.continuous.comp (continuous_fst.prodMk continuous_const)
      exact ((continuous_const.clm_comp (h1.clm_comp continuous_const))).clm_apply continuous_snd
    have hcpt : IsCompact (I01 ×ˢ sphere (0 : P) 1) := hI01.prod (isCompact_sphere _ _)
    obtain ⟨m, hm0, hm⟩ : ∃ m > (0 : ℝ), ∀ z ∈ I01 ×ˢ sphere (0 : P) 1,
        m ≤ ‖blockP (D (z.1, 0)) z.2‖ := by
      rcases (I01 ×ˢ sphere (0 : P) 1).eq_empty_or_nonempty with he | hne
      · exact ⟨1, one_pos, by simp [he]⟩
      obtain ⟨z, hz, hmin⟩ := hcpt.exists_isMinOn hne hcont.norm.continuousOn
      refine ⟨_, norm_pos_iff.mpr fun h => ?_, fun w hw => hmin hw⟩
      have hi := hblock z.1 hz.1
      rw [hD0] at hi
      have : z.2 = 0 := hi (h.trans (map_zero _).symm)
      exact one_ne_zero ((mem_sphere_zero_iff_norm.mp hz.2).symm.trans (by rw [this, norm_zero]))
    refine ⟨m / 2, half_pos hm0, fun a ha x => ?_⟩
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    have hx' : (0 : ℝ) < ‖x‖ := norm_pos_iff.mpr hx
    have := hm (a, ‖x‖⁻¹ • x) ⟨ha, by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hx'.ne']⟩
    change m ≤ ‖blockP (D (a, 0)) (‖x‖⁻¹ • x)‖ at this
    rw [map_smul, norm_smul, norm_inv, norm_norm] at this
    rw [show 2 * (m / 2) = m by ring]
    rwa [le_inv_mul_iff₀ hx', mul_comm] at this
  obtain ⟨δ₂, hδ₂, hrem⟩ : ∃ δ₂ > (0 : ℝ), ∀ a ∈ I01, ∀ v ∈ closedBall (0 : P × Q) δ₂,
      ‖H (a, v) - D (a, 0) v‖ ≤ c * ‖v‖ := by
    have hu : UniformContinuousOn D (I01 ×ˢ closedBall (0 : P × Q) δ₁) :=
      (hI01.prod (isCompact_closedBall _ _)).uniformContinuousOn_of_continuous
        hDs.continuous.continuousOn
    obtain ⟨d, hd, hud⟩ := Metric.uniformContinuousOn_iff.mp hu c hc0
    refine ⟨min (d / 2) δ₁, lt_min (half_pos hd) hδ₁, fun a ha v hv => ?_⟩
    have := (convex_closedBall (0 : P × Q) (min (d / 2) δ₁)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun x => H (a, x) - D (a, 0) x) (f' := fun x => D (a, x) - D (a, 0)) (C := c)
      (fun w _ => ((hDx a w).sub (D (a, 0)).hasFDerivAt).hasFDerivWithinAt)
      (fun w hw => by
        rw [← dist_eq_norm]
        refine (hud (a, w) ⟨ha, closedBall_subset_closedBall (min_le_right _ _) hw⟩ (a, 0)
          ⟨ha, mem_closedBall_self hδ₁.le⟩ ?_).le
        rw [Prod.dist_eq, dist_self]
        refine max_lt hd (lt_of_le_of_lt ((mem_closedBall.mp hw).trans (min_le_left _ _)) ?_)
        linarith)
      (mem_closedBall_self (lt_min (half_pos hd) hδ₁).le) hv
    simpa only [h0, map_zero, sub_zero] using this
  set s : ℝ → ℝ := fun τ => Real.smoothTransition (2 * τ - 1 / 2) with hs
  have hss : ContDiff ℝ ∞ s :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  have hs01 : ∀ τ, s τ ∈ I01 := fun τ =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  have hs' : ∀ τ, deriv s τ ≠ 0 → τ ∈ Icc (1 / 8 : ℝ) (7 / 8) := by
    intro τ hτ
    by_contra h
    refine hτ ?_
    rcases not_and_or.mp h with h | h
    · have e : s =ᶠ[𝓝 τ] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds (lt_of_not_ge h)] with u (hu : u < 1 / 8)
        exact Real.smoothTransition.zero_of_nonpos (by linarith)
      rw [e.deriv_eq, deriv_const]
    · have e : s =ᶠ[𝓝 τ] fun _ => 1 := by
        filter_upwards [Ioi_mem_nhds (lt_of_not_ge h)] with u (hu : 7 / 8 < u)
        exact Real.smoothTransition.one_of_one_le (by linarith)
      rw [e.deriv_eq, deriv_const]
  have hdsc : Continuous (deriv s) := hss.continuous_deriv (by simp)
  obtain ⟨Bd, hBd0, hBd⟩ : ∃ Bd > (0 : ℝ), ∀ τ, |deriv s τ| ≤ Bd := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (1 / 8 : ℝ)) (b := 7 / 8)).exists_bound_of_continuousOn
      hdsc.continuousOn
    refine ⟨|C| + 1, by positivity, fun τ => ?_⟩
    by_cases h : deriv s τ = 0
    · rw [h, abs_zero]
      positivity
    exact (hC τ (hs' τ h)).trans ((le_abs_self C).trans (by linarith))
  set h : ℝ := min (1 / (Bd * M)) (c / (Bd * M * Real.exp 1 * Cc * 2)) with hh
  have hh0 : 0 < h := lt_min (by positivity) (by positivity)
  set r : ℝ := min (min δ₁ δ₂) (min 1 (min δ₁ δ₂)) with hr
  have hr0 : 0 < r := lt_min (lt_min hδ₁ hδ₂) (lt_min one_pos (lt_min hδ₁ hδ₂))
  refine ⟨h, hh0, r, hr0, fun t₀ ht₀ t₁ ht₁ hle ρ hρ => ?_⟩
  set t : ℝ → ℝ := fun τ => t₀ + (t₁ - t₀) * s τ with ht
  have htI : ∀ τ, t τ ∈ I01 := by
    intro τ
    have h1 := (hs01 τ).1
    have h2 := (hs01 τ).2
    have := (convex_Icc (0 : ℝ) 1).add_smul_sub_mem ht₀ ht₁ (t := s τ) ⟨h1, h2⟩
    rwa [smul_eq_mul, mul_comm] at this
  have hts : ContDiff ℝ ∞ t := contDiff_const.add (contDiff_const.mul hss)
  have htd : ∀ τ, HasDerivAt t ((t₁ - t₀) * deriv s τ) τ := fun τ =>
    ((hss.differentiable (by simp) τ).hasDerivAt.const_mul (t₁ - t₀)).const_add t₀
  set ε := min ε₁ ρ with hε
  have hε0 : 0 < ε := lt_min hε₁ hρ
  obtain ⟨β, hβ1, hβ2⟩ : ∃ β : P × Q → ℝ, (ContDiff ℝ ∞ β ∧ (∀ y, β y ∈ Icc (0 : ℝ) 1)) ∧
      ((∀ y, ‖y‖ ≤ ε / 4 → β y = 1) ∧ ∀ y, β y ≠ 0 → ‖y‖ < ε / 2) := by
    set b : ContDiffBump (0 : P × Q) := ⟨ε / 4, ε / 2, by linarith, by linarith⟩
    refine ⟨b, ⟨b.contDiff, fun y => ⟨b.nonneg, b.le_one⟩⟩, fun y hy =>
      b.one_of_mem_closedBall (mem_closedBall_zero_iff.mpr hy), fun y hy => ?_⟩
    have : y ∈ support b := hy
    rw [b.support_eq, mem_ball_zero_iff] at this
    exact this
  set Vf : ℝ × (P × Q) → P × Q := fun z =>
    ((t₁ - t₀) * deriv s z.1 * β z.2) • X (t z.1, z.2) with hVf
  have hVs : ContDiff ℝ ∞ Vf := by
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz : ‖z.2‖ < ε₁
    · have hmem : (t z.1, z.2) ∈ G '' O :=
        hbox _ (htI _) _ (mem_closedBall_zero_iff.mpr hz.le)
      have h1 : ContDiffAt ℝ ∞ (fun z : ℝ × (P × Q) => X (t z.1, z.2)) z :=
        ContDiffAt.comp (f := fun z : ℝ × (P × Q) => (t z.1, z.2)) z
          (hXs.contDiffAt (hGO.mem_nhds hmem))
          (((hts.comp contDiff_fst).prodMk contDiff_snd).contDiffAt)
      have h2 : ContDiff ℝ ∞ fun z : ℝ × (P × Q) => (t₁ - t₀) * deriv s z.1 * β z.2 :=
        (contDiff_const.mul (((contDiff_infty_iff_deriv.mp hss).2).comp contDiff_fst)).mul
          (hβ1.1.comp contDiff_snd)
      exact h2.contDiffAt.smul h1
    · have e : Vf =ᶠ[𝓝 z] fun _ => 0 := by
        have hz' : ε / 2 < ‖z.2‖ := lt_of_lt_of_le (half_lt_self hε0)
          ((min_le_left _ _).trans (not_lt.mp hz))
        have hn : ∀ᶠ w : ℝ × (P × Q) in 𝓝 z, ε / 2 < ‖w.2‖ :=
          (isOpen_lt continuous_const continuous_snd.norm).mem_nhds hz'
        filter_upwards [hn] with w hw
        have hw0 : β w.2 = 0 := by
          by_contra h
          exact absurd (hβ2.2 _ h) (not_lt.mpr hw.le)
        change ((t₁ - t₀) * deriv s w.1 * β w.2) • X (t w.1, w.2) = 0
        rw [hw0, mul_zero, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq e
  have hVsupp : ∀ τ y, Vf (τ, y) ≠ 0 → τ ∈ Icc (1 / 8 : ℝ) (7 / 8) ∧ ‖y‖ ≤ ρ := by
    intro τ y hV
    have h1 : (t₁ - t₀) * deriv s τ * β y ≠ 0 := left_ne_zero_of_smul hV
    refine ⟨hs' τ (right_ne_zero_of_mul (left_ne_zero_of_mul h1)), ?_⟩
    exact (hβ2.2 y (right_ne_zero_of_mul h1)).le.trans
      ((half_le_self hε0.le).trans (min_le_right _ _))
  obtain ⟨J, hJ⟩ := exists_ballIsotopy hρ.le Vf hVs hVsupp
  have hrate : ∀ τ y, ‖Vf (τ, y)‖ ≤ Bd * M * h * ‖y‖ := by
    intro τ y
    by_cases hβ : β y = 0
    · have : Vf (τ, y) = 0 := by
        change ((t₁ - t₀) * deriv s τ * β y) • X (t τ, y) = 0
        rw [hβ, mul_zero, zero_smul]
      rw [this, norm_zero]
      positivity
    have hy : y ∈ closedBall (0 : P × Q) ε₁ := mem_closedBall_zero_iff.mpr
      ((hβ2.2 y hβ).le.trans ((half_le_self hε0.le).trans (min_le_left _ _)))
    change ‖((t₁ - t₀) * deriv s τ * β y) • X (t τ, y)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (hβ1.2 y).1]
    calc |t₁ - t₀| * |deriv s τ| * β y * ‖X (t τ, y)‖
        ≤ h * Bd * 1 * (M * ‖y‖) := by
          gcongr
          · exact (hβ1.2 y).1
          · exact hBd τ
          · exact (hβ1.2 y).2
          · exact hM _ (htI τ) y hy
      _ = Bd * M * h * ‖y‖ := by ring
  have hmap : ∀ y, ‖J.map y - y‖ ≤ Bd * M * h * Real.exp 1 * ‖y‖ := by
    intro y
    set u : ℝ → P × Q := fun τ => J.flow (τ, y)
    have hud : ∀ τ, HasDerivAt u (Vf (τ, u τ)) τ := fun τ => hJ ▸ J.hasDerivAt_flow y τ
    have huc : Continuous u := continuous_iff_continuousAt.mpr fun τ => (hud τ).continuousAt
    have hK0' : 0 ≤ Bd * M * h := by positivity
    have hK1 : Bd * M * h ≤ 1 := by
      have : h ≤ 1 / (Bd * M) := min_le_left _ _
      rwa [le_div_iff₀' (by positivity)] at this
    have hg : ∀ τ ∈ Icc (0 : ℝ) 1, ‖u τ‖ ≤ Real.exp 1 * ‖y‖ := by
      intro τ hτ
      have := norm_le_gronwallBound_of_norm_deriv_right_le (f := u)
        (f' := fun τ => Vf (τ, u τ)) (δ := ‖y‖) (K := Bd * M * h) (ε := 0) (a := 0) (b := 1)
        huc.continuousOn (fun τ _ => (hud τ).hasDerivWithinAt)
        (by
          change ‖J.flow (0, y)‖ ≤ ‖y‖
          rw [J.flow_zero])
        (fun τ _ => by
          rw [add_zero]
          exact hrate _ _) τ hτ
      rw [gronwallBound_ε0, sub_zero, mul_comm] at this
      refine this.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
      calc Bd * M * h * τ ≤ 1 * 1 := mul_le_mul hK1 hτ.2 hτ.1 zero_le_one
        _ = 1 := one_mul _
    have := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (f := u)
      (f' := fun τ => Vf (τ, u τ)) (C := Bd * M * h * (Real.exp 1 * ‖y‖))
      (fun τ _ => (hud τ).hasDerivWithinAt)
      (fun τ hτ => (hrate _ _).trans (mul_le_mul_of_nonneg_left (hg τ hτ) hK0'))
      (show (0 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨le_rfl, zero_le_one⟩)
      (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
    have h0u : u 0 = y := J.flow_zero y
    rw [h0u, sub_zero, norm_one, mul_one] at this
    calc ‖J.map y - y‖ ≤ Bd * M * h * (Real.exp 1 * ‖y‖) := this
      _ = Bd * M * h * Real.exp 1 * ‖y‖ := by ring
  refine ⟨J, ?_, fun x hx hx0 => ?_⟩
  · have hn : ∀ᶠ x in 𝓝 (0 : P × Q), ‖x‖ < min δ₁ (ε / (4 * Cc)) := by
      have : 0 < min δ₁ (ε / (4 * Cc)) := lt_min hδ₁ (by positivity)
      filter_upwards [Metric.ball_mem_nhds (0 : P × Q) this] with x hx
      exact mem_ball_zero_iff.mp hx
    filter_upwards [hn] with x hx
    have hxc : x ∈ closedBall (0 : P × Q) δ₁ :=
      mem_closedBall_zero_iff.mpr (hx.le.trans (min_le_left _ _))
    have hHx : ∀ a ∈ I01, ‖H (a, x)‖ ≤ ε / 4 := by
      intro a ha
      refine (hCc a ha x hxc).trans ?_
      have : ‖x‖ ≤ ε / (4 * Cc) := hx.le.trans (min_le_right _ _)
      calc Cc * ‖x‖ ≤ Cc * (ε / (4 * Cc)) := mul_le_mul_of_nonneg_left this hCc0.le
        _ = ε / 4 := by field_simp
    have hcur : ∀ τ, HasDerivAt (fun τ => H (t τ, x)) (J.field (τ, H (t τ, x))) τ := by
      intro τ
      refine ((htime (t τ) x).scomp τ (htd τ)).congr_deriv ?_
      rw [hJ]
      change _ = ((t₁ - t₀) * deriv s τ * β (H (t τ, x))) • X (t τ, H (t τ, x))
      rw [hβ2.1 _ (hHx _ (htI τ)), mul_one, hXH _ _ (hδ₁O _ (htI τ) x hxc)]
    have s0 : t 0 = t₀ := by
      change t₀ + (t₁ - t₀) * Real.smoothTransition (2 * 0 - 1 / 2) = t₀
      rw [Real.smoothTransition.zero_of_nonpos (by norm_num), mul_zero, add_zero]
    have s1 : t 1 = t₁ := by
      change t₀ + (t₁ - t₀) * Real.smoothTransition (2 * 1 - 1 / 2) = t₁
      rw [Real.smoothTransition.one_of_one_le (by norm_num), mul_one, add_sub_cancel]
    have := J.unique (u := fun τ => J.flow (τ, H (t₀, x))) (v := fun τ => H (t τ, x)) (t₀ := 0)
      (by rw [J.flow_zero, s0]) (J.hasDerivAt_flow _) hcur
    have := congrFun this 1
    rwa [s1] at this
  · by_contra hx1
    have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx1
    have hn : ‖((x, 0) : P × Q)‖ = ‖x‖ := by
      rw [Prod.norm_def, norm_zero]
      exact max_eq_left (norm_nonneg _)
    have hxr : ((x, 0) : P × Q) ∈ closedBall (0 : P × Q) δ₁ := by
      rw [mem_closedBall_zero_iff, hn]
      exact hx.le.trans ((min_le_left _ _).trans (min_le_left _ _))
    have hxr2 : ((x, 0) : P × Q) ∈ closedBall (0 : P × Q) δ₂ := by
      rw [mem_closedBall_zero_iff, hn]
      exact hx.le.trans ((min_le_left _ _).trans (min_le_right _ _))
    set y := H (t₀, (x, 0))
    have hy : ‖y‖ ≤ Cc * ‖x‖ := hn ▸ hCc t₀ ht₀ _ hxr
    have hy1 : c * ‖x‖ ≤ ‖y.1‖ := by
      have h1 := hrem t₀ ht₀ _ hxr2
      rw [hn] at h1
      have h2 : ‖y.1 - blockP (D (t₀, 0)) x‖ ≤ c * ‖x‖ :=
        le_trans (norm_fst_le (y - D (t₀, 0) (x, 0))) h1
      have h3 := hc t₀ ht₀ x
      have h4 := norm_sub_norm_le (blockP (D (t₀, 0)) x) y.1
      rw [norm_sub_rev] at h4
      linarith
    have h5 : ‖J.map y - y‖ ≤ c / 2 * ‖x‖ := by
      refine (hmap y).trans ?_
      have h6 : h ≤ c / (Bd * M * Real.exp 1 * Cc * 2) := min_le_right _ _
      have h7 : Bd * M * h * Real.exp 1 * Cc ≤ c / 2 := by
        rw [le_div_iff₀ (by positivity)] at h6
        nlinarith
      calc Bd * M * h * Real.exp 1 * ‖y‖ ≤ Bd * M * h * Real.exp 1 * (Cc * ‖x‖) :=
            mul_le_mul_of_nonneg_left hy (by positivity)
        _ = Bd * M * h * Real.exp 1 * Cc * ‖x‖ := by ring
        _ ≤ c / 2 * ‖x‖ := mul_le_mul_of_nonneg_right h7 (norm_nonneg _)
    have h8 : ‖y.1‖ ≤ ‖J.map y - y‖ := by
      have := norm_fst_le (J.map y - y)
      rwa [Prod.fst_sub, hx0, zero_sub, norm_neg] at this
    nlinarith

end Localization

section LocalTheorem

variable {P Q : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]

def NoIntersection (R : ℝ) (g : P × Q → P × Q) : Prop :=
  ∀ x : P, ‖x‖ < R → (g (x, 0)).1 = 0 → x = 0

def Reach (A B : P × Q → P × Q) : Prop :=
  ∀ ρ > (0 : ℝ), ∀ (j : P × Q → P × Q) (m R : ℝ), 0 < m → 0 < R →
    (∀ x : P, ‖x‖ < R → m * ‖x‖ ≤ ‖j (x, 0)‖) → j 0 = 0 → ∀ I : BallIsotopy (P × Q) ρ,
      (∀ᶠ x in 𝓝 0, I.map (j x) = A x) → NoIntersection R (I.map ∘ j) → A 0 = 0 → B 0 = 0 →
        ∃ J : BallIsotopy (P × Q) ρ, (∀ᶠ x in 𝓝 0, J.map (j x) = B x) ∧
          NoIntersection R (J.map ∘ j)

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] in
theorem Reach.trans {A B C : P × Q → P × Q} (h₁ : Reach A B) (h₂ : Reach B C) (hB : B 0 = 0) :
    Reach A C := by
  intro ρ hρ j m R hm hR hj hj0 I hI hN hA hC
  obtain ⟨J, hJ, hJN⟩ := h₁ ρ hρ j m R hm hR hj hj0 I hI hN hA hB
  exact h₂ ρ hρ j m R hm hR hj hj0 J hJ hJN hB hC

theorem reach_of_family (H : ℝ × (P × Q) → P × Q) (hH : ContDiff ℝ ∞ H)
    (h0H : ∀ t, H (t, 0) = 0)
    (hinv : ∀ t ∈ Icc (0 : ℝ) 1, (fderiv ℝ (fun x => H (t, x)) 0).IsInvertible)
    (hblock : ∀ t ∈ Icc (0 : ℝ) 1,
      Injective (blockP (fderiv ℝ (fun x => H (t, x)) 0))) :
    Reach (fun x => H (0, x)) (fun x => H (1, x)) := by
  obtain ⟨h, hh, r, hr, step⟩ := exists_step H hH h0H hinv hblock
  intro ρ hρ j m R hm hR hj hj0 I hI hN hA hB
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / h)
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  have htI : ∀ i : ℕ, i ≤ n → (i : ℝ) / n ∈ Icc (0 : ℝ) 1 := fun i hi =>
    ⟨by positivity, (div_le_one hn0).mpr (Nat.cast_le.mpr hi)⟩
  have key : ∀ i : ℕ, i ≤ n → ∃ J : BallIsotopy (P × Q) ρ,
      (∀ᶠ x in 𝓝 0, J.map (j x) = H ((i : ℝ) / n, x)) ∧ NoIntersection R (J.map ∘ j) := by
    intro i
    induction i with
    | zero =>
      intro _
      refine ⟨I, ?_, hN⟩
      rw [Nat.cast_zero, zero_div]
      exact hI
    | succ i ih =>
      intro hi
      obtain ⟨J, hJ, hJN⟩ := ih (Nat.le_of_succ_le hi)
      set t₀ : ℝ := (i : ℝ) / n
      set t₁ : ℝ := ((i + 1 : ℕ) : ℝ) / n
      have hdt : |t₁ - t₀| ≤ h := by
        have e : t₁ - t₀ = 1 / n := by
          simp only [t₀, t₁]
          push_cast
          ring
        rw [e, abs_of_pos (by positivity), div_le_iff₀ hn0]
        have := (div_lt_iff₀ hh).mp hn
        linarith
      obtain ⟨σ, hσ, hg⟩ := Metric.eventually_nhds_iff.mp hJ
      set ε := min σ (min r R)
      have hε : 0 < ε := lt_min hσ (lt_min hr hR)
      obtain ⟨K, hK, -⟩ := J.exists_reverse hρ.le
      have hJ0 : J.map 0 = 0 := by
        have h1 := hg (show dist (0 : P × Q) 0 < σ by rwa [dist_self])
        rw [hj0] at h1
        rw [h1]
        exact h0H t₀
      have hK0 : K.map 0 = 0 := by
        have := hK 0
        rwa [hJ0] at this
      obtain ⟨ρ', hρ'0, hprop⟩ : ∃ ρ' > (0 : ℝ), ∀ x : P, ‖x‖ < R →
          ‖J.map (j (x, 0))‖ < ρ' → ‖x‖ < ε := by
        obtain ⟨d, hd, hcont⟩ := Metric.continuousAt_iff.mp
          (K.contDiff_map.continuous.continuousAt (x := 0)) (m * ε) (mul_pos hm hε)
        refine ⟨d, hd, fun x hx hn' => ?_⟩
        have h1 := hcont (x := J.map (j (x, 0))) (by rwa [dist_zero_right])
        rw [hK, hK0, dist_zero_right] at h1
        exact lt_of_mul_lt_mul_left ((hj x hx).trans_lt h1) hm.le
      set ρ₁ := min ρ (ρ' / 2)
      have hρ₁ : 0 < ρ₁ := lt_min hρ (half_pos hρ'0)
      obtain ⟨J₁, hJ₁, hJ₁N⟩ := step t₀ (htI i (Nat.le_of_succ_le hi)) t₁ (htI (i + 1) hi) hdt
        ρ₁ hρ₁
      obtain ⟨L, hL⟩ := J.exists_trans (J₁.mono (min_le_left _ _))
      have hL' : ∀ w, L.map w = J₁.map (J.map w) := hL
      refine ⟨L, ?_, fun x hx hx1 => ?_⟩
      · filter_upwards [hJ, hJ₁] with x h1 h2
        rw [hL', h1, h2]
      · change (L.map (j (x, 0))).1 = 0 at hx1
        rw [hL'] at hx1
        by_cases hsmall : ‖J.map (j (x, 0))‖ ≤ ρ₁
        · have hxε : ‖x‖ < ε := hprop x hx (hsmall.trans_lt
            (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hρ'0)))
          have he : J.map (j (x, 0)) = H (t₀, (x, 0)) := by
            refine hg ?_
            rw [dist_zero_right, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
            exact hxε.trans_le (min_le_left _ _)
          rw [he] at hx1
          exact hJ₁N x (hxε.trans_le ((min_le_right _ _).trans (min_le_left _ _))) hx1
        · rw [J₁.map_of_norm_gt (not_le.mp hsmall)] at hx1
          exact hJN x hx hx1
  obtain ⟨J, hJ, hJN⟩ := key n le_rfl
  refine ⟨J, ?_, hJN⟩
  rwa [div_self hn0.ne'] at hJ

def admissible : Set (P × Q →L[ℝ] P × Q) :=
  {L | L.IsInvertible ∧ Injective (blockP L)}

theorem isOpen_admissible : IsOpen (admissible (P := P) (Q := Q)) := by
  have : CompleteSpace P := FiniteDimensional.complete ℝ P
  have : CompleteSpace Q := FiniteDimensional.complete ℝ Q
  have h₁ : IsOpen {M : P × Q →L[ℝ] P × Q | M.IsInvertible} := by
    have e : {M : P × Q →L[ℝ] P × Q | M.IsInvertible} =
        range ((↑) : ((P × Q) ≃L[ℝ] (P × Q)) → (P × Q →L[ℝ] P × Q)) := rfl
    rw [e]
    exact ContinuousLinearEquiv.isOpen
  have h₂ : IsOpen {M : P →L[ℝ] P | Injective M} := ContinuousLinearMap.isOpen_injective
  have hc : Continuous (blockP : (P × Q →L[ℝ] P × Q) → P →L[ℝ] P) :=
    continuous_const.clm_comp (continuous_id.clm_comp continuous_const)
  exact h₁.inter (h₂.preimage hc)

theorem reach_segment {M N : P × Q →L[ℝ] P × Q}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • M + t • N ∈ admissible) : Reach (⇑M) (⇑N) := by
  set H : ℝ × (P × Q) → P × Q := fun z => (1 - z.1) • M z.2 + z.1 • N z.2 with hH
  have hHs : ContDiff ℝ ∞ H :=
    ((contDiff_const.sub contDiff_fst).smul (M.contDiff.comp contDiff_snd)).add
      (contDiff_fst.smul (N.contDiff.comp contDiff_snd))
  have hd : ∀ t, fderiv ℝ (fun x => H (t, x)) 0 = (1 - t) • M + t • N := fun t =>
    (((1 - t) • M + t • N).hasFDerivAt).fderiv
  have := reach_of_family H hHs (fun t => by simp [hH]) (fun t ht => by
    rw [hd]
    exact (h t ht).1) (fun t ht => by
    rw [hd]
    exact (h t ht).2)
  have e0 : (fun x => H (0, x)) = ⇑M := funext fun x => by simp [hH]
  have e1 : (fun x => H (1, x)) = ⇑N := funext fun x => by simp [hH]
  rwa [e0, e1] at this

theorem reach_of_joinedIn {M N : P × Q →L[ℝ] P × Q} (h : JoinedIn admissible M N) :
    Reach (⇑M) (⇑N) := by
  obtain ⟨γ, hγ⟩ := h
  obtain ⟨δ, hδ, hthick⟩ := (isCompact_range γ.continuous).exists_thickening_subset_open
    isOpen_admissible (range_subset_iff.mpr hγ)
  obtain ⟨d, hd, hu⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous γ.continuous) δ hδ
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / d)
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  set g : ℕ → (P × Q →L[ℝ] P × Q) := fun i => γ (projIcc (0 : ℝ) 1 zero_le_one (i / n))
  have seg : ∀ i : ℕ, i < n → Reach (⇑(g i)) (⇑(g (i + 1))) := by
    intro i hi
    have hdist : dist (g (i + 1)) (g i) < δ := by
      refine hu ?_
      rw [Subtype.dist_eq, Real.dist_eq]
      refine lt_of_le_of_lt (abs_projIcc_sub_projIcc _) ?_
      have e : ((i + 1 : ℕ) : ℝ) / n - (i : ℝ) / n = 1 / n := by
        push_cast
        ring
      rw [e, abs_of_pos (by positivity), div_lt_iff₀ hn0]
      have := (div_lt_iff₀ hd).mp hn
      linarith
    refine reach_segment fun t ht => hthick (mem_thickening_iff.mpr ⟨g i, mem_range_self _, ?_⟩)
    have hb : g i ∈ ball (g i) δ := mem_ball_self hδ
    have := (convex_ball (g i) δ).add_smul_sub_mem hb (mem_ball.mpr hdist) ht
    rw [mem_ball] at this
    have e : (1 - t) • g i + t • g (i + 1) = g i + t • (g (i + 1) - g i) := by module
    rwa [e]
  have chain : ∀ i : ℕ, i < n → Reach (⇑(g 0)) (⇑(g (i + 1))) := by
    intro i
    induction i with
    | zero => exact fun h => seg 0 h
    | succ i ih =>
      intro hi
      exact (ih (Nat.lt_of_succ_lt hi)).trans (seg _ hi) (map_zero _)
  have hn' : 0 < n := Nat.cast_pos.mp hn0
  have := chain (n - 1) (Nat.sub_lt hn' one_pos)
  rw [show n - 1 + 1 = n by omega] at this
  have e0 : g 0 = M := by
    change γ (projIcc (0 : ℝ) 1 zero_le_one ((0 : ℕ) / n)) = M
    rw [Nat.cast_zero, zero_div, projIcc_left]
    exact γ.source
  have e1 : g n = N := by
    change γ (projIcc (0 : ℝ) 1 zero_le_one ((n : ℝ) / n)) = N
    rw [div_self hn0.ne', projIcc_right]
    exact γ.target
  rwa [e0, e1] at this

theorem exists_path_GLpos {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (A : F →L[ℝ] F) (hA : 0 < LinearMap.det (A : F →ₗ[ℝ] F)) :
    ∃ γ : unitInterval → (F →L[ℝ] F), Continuous γ ∧ γ 0 = A ∧ γ 1 = ContinuousLinearMap.id ℝ F ∧
      ∀ t, LinearMap.det (γ t : F →ₗ[ℝ] F) ≠ 0 := by
  set b := Module.finBasis ℝ F
  set M := LinearMap.toMatrix b b (A : F →ₗ[ℝ] F)
  have hM : 0 < M.det := by rwa [LinearMap.det_toMatrix]
  obtain ⟨γ, hγ⟩ := (joinedIn_one_of_det_pos M hM).symm
  set e : Matrix (Fin (Module.finrank ℝ F)) (Fin (Module.finrank ℝ F)) ℝ →ₗ[ℝ] (F →L[ℝ] F) :=
    (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := F) (F' := F)).toLinearMap.comp
      (Matrix.toLin b b).toLinearMap
  have he : Continuous e := e.continuous_of_finiteDimensional
  have hdet : ∀ N, LinearMap.det (e N : F →ₗ[ℝ] F) = N.det := fun N => by
    change LinearMap.det (Matrix.toLin b b N) = N.det
    exact LinearMap.det_toLin b N
  refine ⟨fun t => e (γ t), he.comp γ.continuous, ?_, ?_, fun t => ?_⟩
  · change e (γ 0) = A
    rw [γ.source]
    refine ContinuousLinearMap.coe_injective ?_
    exact Matrix.toLin_toMatrix b b (A : F →ₗ[ℝ] F)
  · change e (γ 1) = ContinuousLinearMap.id ℝ F
    rw [γ.target]
    refine ContinuousLinearMap.coe_injective ?_
    exact Matrix.toLin_one b
  · change LinearMap.det (e (γ t) : F →ₗ[ℝ] F) ≠ 0
    rw [hdet]
    exact hγ t

omit [FiniteDimensional ℝ P] [FiniteDimensional ℝ Q] in
theorem blockP_prodMap (A : P →L[ℝ] P) (S : Q →L[ℝ] Q) : blockP (A.prodMap S) = A :=
  ContinuousLinearMap.ext fun _ => rfl

theorem prodMap_admissible {A : P →L[ℝ] P} {S : Q →L[ℝ] Q}
    (hA : LinearMap.det (A : P →ₗ[ℝ] P) ≠ 0) (hS : LinearMap.det (S : Q →ₗ[ℝ] Q) ≠ 0) :
    A.prodMap S ∈ admissible := by
  set eA := (LinearMap.equivOfDetNeZero (A : P →ₗ[ℝ] P) hA).toContinuousLinearEquiv
  set eS := (LinearMap.equivOfDetNeZero (S : Q →ₗ[ℝ] Q) hS).toContinuousLinearEquiv
  refine ⟨⟨eA.prodCongr eS, ContinuousLinearMap.ext fun _ => rfl⟩, ?_⟩
  rw [blockP_prodMap]
  exact eA.injective

theorem joinedIn_admissible_id (L : P × Q →L[ℝ] P × Q)
    (hL : 0 < LinearMap.det (L : P × Q →ₗ[ℝ] P × Q))
    (hA : 0 < LinearMap.det (blockP L : P →ₗ[ℝ] P)) :
    JoinedIn admissible L (ContinuousLinearMap.id ℝ (P × Q)) := by
  set i₁ := ContinuousLinearMap.inl ℝ P Q
  set i₂ := ContinuousLinearMap.inr ℝ P Q
  set p₁ := ContinuousLinearMap.fst ℝ P Q
  set p₂ := ContinuousLinearMap.snd ℝ P Q
  set A := blockP L
  set B₀ : Q →L[ℝ] P := p₁.comp (L.comp i₂)
  set C₀ : P →L[ℝ] Q := p₂.comp (L.comp i₁)
  set D₀ : Q →L[ℝ] Q := p₂.comp (L.comp i₂)
  set eA : P ≃L[ℝ] P := (LinearMap.equivOfDetNeZero (A : P →ₗ[ℝ] P) hA.ne').toContinuousLinearEquiv
  have heA : ∀ x, eA x = A x := fun _ => rfl
  set S : Q →L[ℝ] Q := D₀ - C₀.comp ((eA.symm : P →L[ℝ] P).comp B₀)
  set X : Q →L[ℝ] P := (eA.symm : P →L[ℝ] P).comp B₀
  set Y : P →L[ℝ] Q := C₀.comp (eA.symm : P →L[ℝ] P)
  set U : ℝ → (P × Q →L[ℝ] P × Q) := fun s =>
    ContinuousLinearMap.id ℝ (P × Q) + s • (i₂.comp (Y.comp p₁))
  set W : ℝ → (P × Q →L[ℝ] P × Q) := fun s =>
    ContinuousLinearMap.id ℝ (P × Q) + s • (i₁.comp (X.comp p₂))
  set Ls : ℝ → (P × Q →L[ℝ] P × Q) := fun s => (U s).comp ((A.prodMap S).comp (W s))
  have hU : ∀ s w, U s w = (w.1, w.2 + s • Y w.1) := fun s w => by
    refine Prod.ext ?_ ?_
    · change w.1 + s • (0 : P) = w.1
      rw [smul_zero, add_zero]
    · rfl
  have hW : ∀ s w, W s w = (w.1 + s • X w.2, w.2) := fun s w => by
    refine Prod.ext ?_ ?_
    · rfl
    · change w.2 + s • (0 : Q) = w.2
      rw [smul_zero, add_zero]
  have hLs : ∀ s w, Ls s w = (A (w.1 + s • X w.2), S w.2 + s • Y (A (w.1 + s • X w.2))) := by
    intro s w
    change U s (A.prodMap S (W s w)) = _
    rw [hW, hU]
    rfl
  have hAX : ∀ y, A (X y) = B₀ y := fun y => eA.apply_symm_apply _
  have hYA : ∀ x, Y (A x) = C₀ x := fun x => by
    change C₀ (eA.symm (A x)) = C₀ x
    rw [← heA, eA.symm_apply_apply]
  have hL1 : Ls 1 = L := by
    refine ContinuousLinearMap.ext fun w => ?_
    rw [hLs, one_smul, one_smul]
    have e : w = i₁ w.1 + i₂ w.2 := by
      refine Prod.ext ?_ ?_
      · change w.1 = w.1 + 0
        rw [add_zero]
      · change w.2 = 0 + w.2
        rw [zero_add]
    have e₁ : (L w).1 = A w.1 + B₀ w.2 := by
      conv_lhs => rw [e, map_add]
      rfl
    have e₂ : (L w).2 = C₀ w.1 + D₀ w.2 := by
      conv_lhs => rw [e, map_add]
      rfl
    refine Prod.ext ?_ ?_
    · change A (w.1 + X w.2) = (L w).1
      rw [map_add, hAX, e₁]
    · change S w.2 + Y (A (w.1 + X w.2)) = (L w).2
      rw [hYA, map_add, e₂]
      change D₀ w.2 - C₀ (X w.2) + (C₀ w.1 + C₀ (X w.2)) = C₀ w.1 + D₀ w.2
      abel
  have hL0 : Ls 0 = A.prodMap S := by
    refine ContinuousLinearMap.ext fun w => ?_
    rw [hLs, zero_smul, zero_smul, add_zero, add_zero]
    rfl
  have hLc : Continuous Ls := by
    have hUc : Continuous U := continuous_const.add (continuous_id.smul continuous_const)
    have hWc : Continuous W := continuous_const.add (continuous_id.smul continuous_const)
    exact hUc.clm_comp (continuous_const.clm_comp hWc)
  have hunit : ∀ s, (U s).IsInvertible ∧ (W s).IsInvertible := by
    intro s
    refine ⟨ContinuousLinearMap.IsInvertible.of_inverse (g := U (-s)) ?_ ?_,
      ContinuousLinearMap.IsInvertible.of_inverse (g := W (-s)) ?_ ?_⟩
    all_goals
      refine ContinuousLinearMap.ext fun w => ?_
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hU, hW]
      simp
  have hblock : ∀ s, blockP (Ls s) = A := fun s => by
    refine ContinuousLinearMap.ext fun x => ?_
    change (Ls s (x, 0)).1 = A x
    rw [hLs]
    change A (x + s • X 0) = A x
    rw [map_zero, smul_zero, add_zero]
  have hdetU : ∀ M : P × Q →L[ℝ] P × Q, M.IsInvertible → LinearMap.det (M : P × Q →ₗ[ℝ] P × Q) ≠ 0 := by
    rintro _ ⟨e, rfl⟩
    exact (LinearEquiv.isUnit_det' e.toLinearEquiv).ne_zero
  have hPS : LinearMap.det ((A.prodMap S : P × Q →L[ℝ] P × Q) : P × Q →ₗ[ℝ] P × Q) =
      LinearMap.det (A : P →ₗ[ℝ] P) * LinearMap.det (S : Q →ₗ[ℝ] Q) :=
    LinearMap.det_prodMap _ _
  have hdetL : ∀ s, LinearMap.det (Ls s : P × Q →ₗ[ℝ] P × Q) =
      LinearMap.det (U s : P × Q →ₗ[ℝ] P × Q) * (LinearMap.det (A : P →ₗ[ℝ] P) *
        LinearMap.det (S : Q →ₗ[ℝ] Q) * LinearMap.det (W s : P × Q →ₗ[ℝ] P × Q)) := by
    intro s
    rw [← hPS, ← LinearMap.det_comp, ← LinearMap.det_comp]
    rfl
  have hS : LinearMap.det (S : Q →ₗ[ℝ] Q) ≠ 0 := by
    intro h
    have := hdetL 1
    rw [hL1, h, mul_zero, zero_mul, mul_zero] at this
    exact hL.ne' this
  have hSpos : 0 < LinearMap.det (S : Q →ₗ[ℝ] Q) := by
    have hne : ∀ s, LinearMap.det (Ls s : P × Q →ₗ[ℝ] P × Q) ≠ 0 := fun s => by
      rw [hdetL]
      exact mul_ne_zero (hdetU _ (hunit s).1)
        (mul_ne_zero (mul_ne_zero hA.ne' hS) (hdetU _ (hunit s).2))
    have h0 : 0 < LinearMap.det (Ls 0 : P × Q →ₗ[ℝ] P × Q) := by
      by_contra h
      have hc : Continuous fun s => LinearMap.det (Ls s : P × Q →ₗ[ℝ] P × Q) :=
        ContinuousLinearMap.continuous_det.comp hLc
      obtain ⟨s, -, hs⟩ := intermediate_value_Icc (zero_le_one' ℝ) hc.continuousOn
        (show (0 : ℝ) ∈ Icc _ _ from ⟨not_lt.mp h, by
          change 0 ≤ LinearMap.det (Ls 1 : P × Q →ₗ[ℝ] P × Q)
          rw [hL1]
          exact hL.le⟩)
      exact hne s hs
    rw [hL0, hPS] at h0
    exact pos_of_mul_pos_right h0 hA.le
  have j₁ : JoinedIn admissible L (A.prodMap S) := by
    refine JoinedIn.symm ?_
    refine ⟨⟨⟨fun t => Ls t, hLc.comp continuous_subtype_val⟩, hL0, hL1⟩, fun t => ?_⟩
    refine ⟨?_, ?_⟩
    · exact (hunit t).1.comp (((prodMap_admissible hA.ne' hS).1).comp (hunit t).2)
    · change Injective (blockP (Ls t))
      rw [hblock]
      exact eA.injective
  obtain ⟨α, hα, hα0, hα1, hαd⟩ := exists_path_GLpos A hA
  obtain ⟨β, hβ, hβ0, hβ1, hβd⟩ := exists_path_GLpos S hSpos
  have j₂ : JoinedIn admissible (A.prodMap S) (ContinuousLinearMap.id ℝ (P × Q)) := by
    have hc : Continuous fun t => (α t).prodMap (β t) :=
      (ContinuousLinearMap.prodMapL ℝ P P Q Q).continuous.comp (hα.prodMk hβ)
    refine ⟨⟨⟨fun t => (α t).prodMap (β t), hc⟩, ?_, ?_⟩,
      fun t => prodMap_admissible (hαd t) (hβd t)⟩
    · change (α 0).prodMap (β 0) = A.prodMap S
      rw [hα0, hβ0]
    · change (α 1).prodMap (β 1) = ContinuousLinearMap.id ℝ (P × Q)
      rw [hα1, hβ1]
      exact ContinuousLinearMap.ext fun _ => rfl
  exact j₁.trans j₂

theorem exists_local_isotopy (j : P × Q → P × Q) {U : Set (P × Q)} (hU : IsOpen U) (h0U : 0 ∈ U)
    (hj : ContDiffOn ℝ ∞ j U) (hj0 : j 0 = 0)
    (hdet : 0 < LinearMap.det (fderiv ℝ j 0 : P × Q →ₗ[ℝ] P × Q))
    (hblock : 0 < LinearMap.det (blockP (fderiv ℝ j 0) : P →ₗ[ℝ] P)) :
    ∃ R > (0 : ℝ), ∀ ρ > (0 : ℝ), ∃ I : BallIsotopy (P × Q) ρ,
      (∀ᶠ x in 𝓝 0, I.map (j x) = x) ∧ NoIntersection R (I.map ∘ j) := by
  obtain ⟨a, ha, haU⟩ := Metric.isOpen_iff.mp hU 0 h0U
  obtain ⟨χ⟩ : Nonempty (ContDiffBump (0 : P × Q)) := ⟨⟨a / 4, a / 2, by linarith, by linarith⟩⟩
  obtain ⟨χ, hχ⟩ : ∃ χ : ContDiffBump (0 : P × Q), χ.rOut < a :=
    ⟨⟨a / 4, a / 2, by linarith, by linarith⟩, by change a / 2 < a; linarith⟩
  set f : P × Q → P × Q := fun x => χ x • j x with hf
  have hfj : f =ᶠ[𝓝 0] j := by
    filter_upwards [χ.eventuallyEq_one] with x hx
    change χ x • j x = j x
    rw [hx, Pi.one_apply, one_smul]
  have hfs : ContDiff ℝ ∞ f := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx : x ∈ ball (0 : P × Q) a
    · exact χ.contDiff.contDiffAt.smul (hj.contDiffAt (hU.mem_nhds (haU hx)))
    · have hx' : x ∉ tsupport χ := fun h => by
        rw [χ.tsupport_eq] at h
        exact hx (closedBall_subset_ball hχ h)
      have e : f =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx'] with y hy
        change χ y • j y = 0
        rw [image_eq_zero_of_notMem_tsupport hy, zero_smul]
      exact contDiffAt_const.congr_of_eventuallyEq e
  have hf0 : f 0 = 0 := by
    change χ 0 • j 0 = 0
    rw [hj0, smul_zero]
  set L := fderiv ℝ j 0 with hL
  have hfd : fderiv ℝ f 0 = L := hfj.fderiv_eq
  have hLad : L ∈ admissible := by
    have : LinearMap.det (L : P × Q →ₗ[ℝ] P × Q) ≠ 0 := hdet.ne'
    refine ⟨⟨(LinearMap.equivOfDetNeZero _ this).toContinuousLinearEquiv,
      ContinuousLinearMap.ext fun _ => rfl⟩, ?_⟩
    exact (LinearMap.equivOfDetNeZero (blockP L : P →ₗ[ℝ] P) hblock.ne').injective
  obtain ⟨g, hg, hg0, hfg⟩ := OAI.DifferentialTopology.hadamard_lemma (f := f)
    (fun z => .of_contDiff hfs)
  have hgs : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.mpr fun z =>
    (OAI.DifferentialTopology.smoothAt_iff.mp (hg z)).contDiffAt
  have hg0' : g 0 = L := by
    rw [hg0, OAI.DifferentialTopology.differential_eq_fderiv, hfd]
  set H : ℝ × (P × Q) → P × Q := fun z => g ((1 - z.1) • z.2) z.2 with hH
  have hHs : ContDiff ℝ ∞ H :=
    (hgs.comp ((contDiff_const.sub contDiff_fst).smul contDiff_snd)).clm_apply contDiff_snd
  have hHd : ∀ t, fderiv ℝ (fun x => H (t, x)) 0 = L := by
    intro t
    have h1 : HasFDerivAt (fun x : P × Q => g ((1 - t) • x))
        (fderiv ℝ (fun x : P × Q => g ((1 - t) • x)) 0) 0 :=
      ((hgs.comp (contDiff_id.const_smul (1 - t))).differentiable (by simp) 0).hasFDerivAt
    have h2 := h1.clm_apply (hasFDerivAt_id (0 : P × Q))
    refine h2.fderiv.trans ?_
    refine ContinuousLinearMap.ext fun v => ?_
    simp [hg0']
  have s1 : Reach (fun x => H (0, x)) (fun x => H (1, x)) :=
    reach_of_family H hHs (fun t => by simp [hH]) (fun t _ => by
      rw [hHd]
      exact hLad.1) (fun t _ => by
      rw [hHd]
      exact hLad.2)
  have e0 : (fun x => H (0, x)) = f := funext fun x => by
    change g ((1 - 0 : ℝ) • x) x = f x
    rw [sub_zero, one_smul, hfg x, hf0, zero_add]
  have e1 : (fun x => H (1, x)) = ⇑L := funext fun x => by
    change g ((1 - 1 : ℝ) • x) x = L x
    rw [sub_self, zero_smul, hg0']
  rw [e0, e1] at s1
  have s2 := reach_of_joinedIn (joinedIn_admissible_id L hdet hblock)
  have total : Reach f (⇑(ContinuousLinearMap.id ℝ (P × Q))) := s1.trans s2 (map_zero L)
  obtain ⟨m, hm, R, hR, hfm⟩ : ∃ m > (0 : ℝ), ∃ R > (0 : ℝ), ∀ x : P, ‖x‖ < R →
      m * ‖x‖ ≤ ‖(f (x, 0)).1‖ := by
    set eA := (LinearMap.equivOfDetNeZero (blockP L : P →ₗ[ℝ] P) hblock.ne').toContinuousLinearEquiv
    set C := ‖(eA.symm : P →L[ℝ] P)‖ + 1
    have hC : 0 < C := by positivity
    have hd : HasFDerivAt (fun x : P => (f (x, 0)).1) (blockP L) 0 := by
      have h1 : HasFDerivAt f L (0 : P × Q) :=
        hfd ▸ (hfs.differentiable (by simp) 0).hasFDerivAt
      have h2 := (ContinuousLinearMap.inl ℝ P Q).hasFDerivAt (x := (0 : P))
      have h3 := h1.comp (0 : P) h2
      exact (ContinuousLinearMap.fst ℝ P Q).hasFDerivAt.comp (0 : P) h3
    have ho := hd.isLittleO
    have := ho.def (show (0 : ℝ) < 1 / (2 * C) by positivity)
    obtain ⟨R, hR, hb⟩ := Metric.eventually_nhds_iff.mp this
    refine ⟨1 / (2 * C), by positivity, R, hR, fun x hx => ?_⟩
    have h1 := hb (show dist x 0 < R by rwa [dist_zero_right])
    have h2 : (f ((0 : P), (0 : Q))).1 = 0 := by
      change (f 0).1 = 0
      rw [hf0]
      rfl
    rw [h2, sub_zero, sub_zero] at h1
    have h3 : ‖x‖ ≤ C * ‖blockP L x‖ := by
      have := (eA.symm : P →L[ℝ] P).le_opNorm (eA x)
      change ‖eA.symm (eA x)‖ ≤ _ at this
      rw [eA.symm_apply_apply] at this
      exact this.trans (mul_le_mul_of_nonneg_right (by linarith [show C =
        ‖(eA.symm : P →L[ℝ] P)‖ + 1 from rfl]) (norm_nonneg _))
    have h4 := norm_sub_norm_le (blockP L x) ((f (x, 0)).1)
    rw [norm_sub_rev] at h4
    have h5 : ‖x‖ / C ≤ ‖blockP L x‖ := (div_le_iff₀' hC).mpr h3
    have h6 : ‖x‖ / C = 2 * (1 / (2 * C) * ‖x‖) := by field_simp
    linarith
  obtain ⟨a', ha', hfj'⟩ := Metric.eventually_nhds_iff.mp hfj
  refine ⟨min R a', lt_min hR ha', fun ρ hρ => ?_⟩
  have hfm' : ∀ x : P, ‖x‖ < R → m * ‖x‖ ≤ ‖f (x, 0)‖ := fun x hx =>
    (hfm x hx).trans (norm_fst_le _)
  have hN0 : NoIntersection R ((BallIsotopy.refl (E := P × Q) ρ).map ∘ f) := by
    intro x hx h
    change (f (x, 0)).1 = 0 at h
    have := hfm x hx
    rw [h, norm_zero] at this
    exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right this hm)
  obtain ⟨I, hI, hIN⟩ := total ρ hρ f m R hm hR hfm' hf0 (BallIsotopy.refl ρ)
    (Eventually.of_forall fun x => rfl) hN0 hf0 (map_zero _)
  refine ⟨I, ?_, fun x hx h => ?_⟩
  · filter_upwards [hI, hfj] with x h1 h2
    rw [← h2]
    exact h1
  · refine hIN x (hx.trans_le (min_le_left _ _)) ?_
    have e : f (x, 0) = j (x, 0) := by
      refine hfj' ?_
      rw [dist_zero_right, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)]
      exact hx.trans_le (min_le_right _ _)
    change (I.map (f (x, 0))).1 = 0
    rw [e]
    exact h

end LocalTheorem

end Novikov.SmoothCobordism.Cancel
