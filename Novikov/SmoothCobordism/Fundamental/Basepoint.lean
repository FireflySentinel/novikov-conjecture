module

public import Novikov.SmoothCobordism.Fundamental.Point
public import Novikov.SmoothCobordism.Fundamental.Nice
public import Novikov.SmoothCobordism.Rearrange.Order
public import Novikov.SmoothCobordism.Slide.Orbit
public import Novikov.SmoothCobordism.LevelGroup.Basic

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

def boxSweep {ξ : f.GradientLikeField} {p : c.total} (b : Rearrange.Box ξ p)
    (v : b.Stable) : c.total :=
  Rearrange.flow ξ (Real.log ‖v‖) (b.point ((b.radius / 2 / ‖v‖) • v, 0))

theorem contMDiffOn_boxSweep {ξ : f.GradientLikeField} {p : c.total} (b : Rearrange.Box ξ p) :
    ContMDiffOn 𝓘(ℝ, b.Stable) (cobordismModel (k + 1)) ∞ (boxSweep b) {v | v ≠ 0} := by
  intro v (hv : v ≠ 0)
  refine ContMDiffAt.contMDiffWithinAt ?_
  have hr := b.radius_pos
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hmem : (((b.radius / 2 / ‖v‖) • v, 0) : b.Stable × b.Unstable) ∈ b.chart.domain := by
    refine b.mem ((b.radius / 2 / ‖v‖) • v, 0) ?_ (by rw [norm_zero]; exact hr.le)
    rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hn]
    linarith
  have hnorm : ContDiffAt ℝ ∞ (fun w : b.Stable => ‖w‖) v := contDiffAt_norm ℝ hv
  have hlog : ContDiffAt ℝ ∞ (fun w : b.Stable => Real.log ‖w‖) v := hnorm.log hn
  have hsc : ContDiffAt ℝ ∞
      (fun w : b.Stable => (((b.radius / 2 / ‖w‖) • w, 0) : b.Stable × b.Unstable)) v :=
    ((contDiffAt_const.div hnorm hn).smul contDiffAt_id).prodMk contDiffAt_const
  have hpt : ContMDiffAt 𝓘(ℝ, b.Stable) (cobordismModel (k + 1)) ∞
      (fun w : b.Stable => b.point ((b.radius / 2 / ‖w‖) • w, 0)) v :=
    (b.contMDiffAt_point hmem).comp v hsc.contMDiffAt
  exact ((Rearrange.contMDiff_flow ξ) _).comp v (hlog.contMDiffAt.prodMk hpt)

theorem exists_boxSweep_eq {ξ : f.GradientLikeField} {p w : c.total} (b : Rearrange.Box ξ p)
    (hp : p ∈ f.criticalPoints) (hw : w ∉ f.criticalPoints)
    (h : Tendsto (fun t => Rearrange.flow ξ t w) atTop (𝓝 p)) :
    w ∈ boxSweep b '' {v | v ≠ 0} := by
  obtain ⟨z, hz, t, rfl⟩ := b.exists_sphere_of_tendsto hp hw h
  have hr := b.radius_pos
  have he := Real.exp_pos t
  set v : b.Stable := (Real.exp t / (b.radius / 2)) • z with hv
  have hn : ‖v‖ = Real.exp t := by
    rw [hv, norm_smul, Real.norm_of_nonneg (by positivity), hz,
      div_mul_cancel₀ _ (by positivity)]
  have hs : (b.radius / 2 / ‖v‖) • v = z := by
    rw [hn, hv, smul_smul]
    rw [show b.radius / 2 / Real.exp t * (Real.exp t / (b.radius / 2)) = 1 by
      field_simp, one_smul]
  refine ⟨v, norm_ne_zero_iff.1 (hn ▸ he.ne'), ?_⟩
  unfold boxSweep
  rw [hs, hn, Real.log_exp]

theorem exists_generic_point [Nonempty c.total] (ξ : f.GradientLikeField)
    (h₀ : ξ.criticalOfIndex 0 = ∅) (htop : ξ.criticalOfIndex (k + 2) = ∅) {a : ℝ}
    (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∃ x₀ : c.total, f x₀ = a ∧ (cobordismModel (k + 1)).IsInteriorPoint x₀ ∧
      ∀ r ∈ f.criticalPoints, x₀ ∉ ξ.leftHandSet r ∧ x₀ ∉ ξ.rightHandSet r := by
  have hfin : Finite f.criticalPoints := ξ.finite_criticalPoints.to_subtype
  have hrev : ∀ p : f.criticalPoints, p.1 ∈ f.reverse.criticalPoints := fun p => by
    rw [criticalPoints_reverse]
    exact p.2
  have hbl : ∀ p : f.criticalPoints, ∃ _ : Rearrange.Box ξ p.1, True := fun p => by
    obtain ⟨b, -⟩ := Rearrange.exists_box (ξ := ξ) p.2 one_pos
    exact ⟨b, trivial⟩
  have hbr : ∀ p : f.criticalPoints, ∃ _ : Rearrange.Box ξ.reverse p.1, True := fun p => by
    obtain ⟨b, -⟩ := Rearrange.exists_box (ξ := ξ.reverse) (hrev p) one_pos
    exact ⟨b, trivial⟩
  choose bl _ using hbl
  choose br _ using hbr
  have hidx : ∀ p : f.criticalPoints, 1 ≤ ξ.index p.1 p.2 ∧ ξ.index p.1 p.2 ≤ k + 1 := by
    intro p
    have hp : p.1 ∈ ξ.criticalOfIndex (ξ.index p.1 p.2) := ⟨p.2, rfl⟩
    have h2 := ξ.index_le p.1 p.2
    refine ⟨Nat.one_le_iff_ne_zero.2 fun h => ?_, Nat.lt_succ_iff.1 (lt_of_le_of_ne h2 fun h => ?_)⟩
    · rw [h, h₀] at hp
      exact hp
    · rw [h, htop] at hp
      exact hp
  set d : f.criticalPoints ⊕ f.criticalPoints ⊕ f.criticalPoints → ℕ :=
    Sum.elim (fun p => (bl p).chart.index)
      (Sum.elim (fun p => (br p).chart.index) fun _ => 0) with hd
  have hdle : ∀ i, d i ≤ k + 1 := by
    rintro (p | p | p)
    · change (bl p).chart.index ≤ k + 1
      rw [CriticalChart.index_eq_index ξ (bl p).chart p.2]
      exact (hidx p).2
    · change (br p).chart.index ≤ k + 1
      rw [CriticalChart.index_eq_index ξ.reverse (br p).chart (hrev p),
        ξ.index_reverse p.1 (hrev p) p.2]
      have := (hidx p).1
      omega
    · exact Nat.zero_le _
  obtain ⟨y, hyI, hint, havoid⟩ := f.exists_point_avoiding d hdle
    (fun i => match i with
      | .inl p => boxSweep (bl p)
      | .inr (.inl p) => (boxSweep (br p) : (br p).Stable → c.total)
      | .inr (.inr p) => fun _ => p.1)
    (fun i => match i with
      | .inl p => {v : (bl p).Stable | v ≠ 0}
      | .inr (.inl p) => {v : (br p).Stable | v ≠ 0}
      | .inr (.inr _) => univ)
    (fun i => by
      rcases i with p | p | p
      · exact isOpen_ne
      · exact isOpen_ne
      · exact isOpen_univ)
    (fun i => by
      rcases i with p | p | p
      · exact contMDiffOn_boxSweep (bl p)
      · exact contMDiffOn_boxSweep (br p)
      · exact contMDiffOn_const)
  have hync : y ∉ f.criticalPoints := fun h =>
    havoid (.inr (.inr ⟨y, h⟩)) ⟨0, mem_univ _, rfl⟩
  have hl : ∀ r ∈ f.criticalPoints, y ∉ ξ.leftHandSet r := fun r hr h =>
    havoid (.inl ⟨r, hr⟩) (exists_boxSweep_eq (bl ⟨r, hr⟩) hr hync
      ((Rearrange.mem_leftHandSet_iff ξ hyI hr).1 h))
  have hr' : ∀ r ∈ f.criticalPoints, y ∉ ξ.rightHandSet r := by
    intro r hr h
    have ht := (Rearrange.mem_rightHandSet_iff ξ hyI hr).1 h
    have ht' : Tendsto (fun t => Rearrange.flow ξ.reverse t y) atTop (𝓝 r) :=
      (ht.comp tendsto_neg_atTop_atBot).congr fun t => (Rearrange.flow_reverse ξ t y).symm
    have hnc : y ∉ f.reverse.criticalPoints := by rwa [criticalPoints_reverse]
    exact havoid (.inr (.inl ⟨r, hr⟩))
      (exists_boxSweep_eq (br ⟨r, hr⟩) (hrev ⟨r, hr⟩) hnc ht')
  have hcont : Continuous fun t => f (Rearrange.flow ξ t y) :=
    f.contMDiff.continuous.comp (Rearrange.continuous_flow_time ξ y)
  have htop' : Tendsto (fun t => f (Rearrange.flow ξ t y)) atTop (𝓝 1) := by
    rcases Rearrange.tendsto_criticalPoint_or_tendsto_one ξ hyI with ⟨p, hp, ht⟩ | ht
    · exact (hl p hp ((Rearrange.mem_leftHandSet_iff ξ hyI hp).2 ht)).elim
    · exact ht
  have hbot : Tendsto (fun t => f (Rearrange.flow ξ t y)) atBot (𝓝 0) := by
    rcases Rearrange.tendsto_criticalPoint_or_tendsto_zero ξ hyI with ⟨p, hp, ht⟩ | ht
    · exact (hr' p hp ((Rearrange.mem_rightHandSet_iff ξ hyI hp).2 ht)).elim
    · exact ht
  obtain ⟨t₁, ht₁⟩ := (htop'.eventually (lt_mem_nhds ha.2)).exists
  obtain ⟨t₀, ht₀⟩ := (hbot.eventually (gt_mem_nhds ha.1)).exists
  obtain ⟨t, ht⟩ : a ∈ range fun t => f (Rearrange.flow ξ t y) :=
    intermediate_value_univ t₀ t₁ hcont ⟨ht₀.le, ht₁.le⟩
  refine ⟨Rearrange.flow ξ t y, ht, ?_, fun r hr => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have hside : Rearrange.flow ξ t y ∉ range c.side := fun h => by
      have h' : y ∈ range c.side := (LevelGroup.flow_mem_side_iff ξ t y).1 h
      refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1 hint ?_
      change y ∈ (cobordismModel (k + 1)).boundary c.total
      rw [c.boundary_total]
      exact Or.inl (Or.inr h')
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).2 fun h => ?_
    change Rearrange.flow ξ t y ∈ (cobordismModel (k + 1)).boundary c.total at h
    rw [c.boundary_total] at h
    have hv : f (Rearrange.flow ξ t y) = a := ht
    rcases h with (h | h) | h
    · rw [← f.eq_zero_iff] at h
      exact ha.1.ne (h.symm.trans hv)
    · exact hside h
    · rw [← f.eq_one_iff] at h
      exact ha.2.ne (hv.symm.trans h)
  · exact hl r hr ((Slide.flow_mem_leftHandSet_iff hyI hr t).1 h)
  · exact hr' r hr ((Slide.flow_mem_rightHandSet_iff hyI hr t).1 h)

end Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField
