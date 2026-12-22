module

public import Novikov.SmoothCobordism.Fundamental.Basepoint
public import Novikov.SmoothCobordism.Slide.Eliminate.One.Interior
public import Novikov.SmoothCobordism.Slide.Separation
public import Novikov.SmoothCobordism.Slide.Interior

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level LevelGroup Whitney

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem exists_hand_cover (ξ : f.GradientLikeField) (b : ℝ) (t : ℕ)
    (hlow : ∀ r (hr : r ∈ f.criticalPoints), f r < b → ξ.index r hr ≤ t)
    (hhigh : ∀ r (hr : r ∈ f.criticalPoints), b < f r → k + 2 - ξ.index r hr ≤ t) :
    ∃ (n : ℕ) (d : Fin n → ℕ) (F : ∀ i, EuclideanSpace ℝ (Fin (d i)) → c.total)
      (W : ∀ i, Set (EuclideanSpace ℝ (Fin (d i)))),
      (∀ i, d i ≤ t) ∧ (∀ i, IsOpen (W i)) ∧
      (∀ i, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (d i))) (cobordismModel (k + 1)) ∞
        (F i) (W i)) ∧
      ∀ w ∈ (cobordismModel (k + 1)).interior c.total,
        (w ∈ f.criticalPoints ∨
          (∃ r ∈ f.criticalPoints, f r < b ∧ Tendsto (fun s => flow ξ s w) atTop (𝓝 r)) ∨
          ∃ r ∈ f.criticalPoints, b < f r ∧ Tendsto (fun s => flow ξ s w) atBot (𝓝 r)) →
        ∃ i, w ∈ F i '' W i := by
  have hfin : f.criticalPoints.Finite := ξ.finite_criticalPoints
  have : Finite f.criticalPoints := hfin.to_subtype
  have hrev : ∀ p : f.criticalPoints, p.1 ∈ f.reverse.criticalPoints := fun p => by
    rw [criticalPoints_reverse]
    exact p.2
  have hbl : ∀ p : f.criticalPoints, ∃ _ : Box ξ p.1, True := fun p => by
    obtain ⟨bx, -⟩ := exists_box (ξ := ξ) p.2 one_pos
    exact ⟨bx, trivial⟩
  have hbr : ∀ p : f.criticalPoints, ∃ _ : Box ξ.reverse p.1, True := fun p => by
    obtain ⟨bx, -⟩ := exists_box (ξ := ξ.reverse) (hrev p) one_pos
    exact ⟨bx, trivial⟩
  choose bl _ using hbl
  choose br _ using hbr
  have hbad : ∀ j : f.criticalPoints ⊕ f.criticalPoints ⊕ f.criticalPoints,
      ∃ (d : ℕ) (F : EuclideanSpace ℝ (Fin d) → c.total)
        (W : Set (EuclideanSpace ℝ (Fin d))), d ≤ t ∧ IsOpen W ∧
        ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (cobordismModel (k + 1)) ∞ F W ∧
        (∀ p, j = Sum.inl p → f p.1 < b → ∀ w ∉ f.criticalPoints,
          Tendsto (fun s => flow ξ s w) atTop (𝓝 p.1) → w ∈ F '' W) ∧
        (∀ p, j = Sum.inr (Sum.inl p) → b < f p.1 → ∀ w ∉ f.criticalPoints,
          Tendsto (fun s => flow ξ s w) atBot (𝓝 p.1) → w ∈ F '' W) ∧
        (∀ p, j = Sum.inr (Sum.inr p) → p.1 ∈ F '' W) := by
    rintro (p | p | p)
    · by_cases hp : f p.1 < b
      swap
      · exact ⟨0, fun _ => p.1, ∅, Nat.zero_le _, isOpen_empty, contMDiffOn_const,
          fun q hq h => absurd (Sum.inl.inj hq ▸ h) hp, fun q hq => (by cases hq),
          fun q hq => (by cases hq)⟩
      have hd : (bl p).chart.index ≤ t := by
        rw [CriticalChart.index_eq_index ξ (bl p).chart p.2]
        exact hlow p.1 p.2 hp
      refine ⟨(bl p).chart.index, boxSweep (bl p), {v : (bl p).Stable | v ≠ 0}, hd, isOpen_ne,
        contMDiffOn_boxSweep (bl p),
        fun q hq _ w hw h => ?_, fun q hq => (by cases hq), fun q hq => (by cases hq)⟩
      obtain rfl : p = q := Sum.inl.inj hq
      exact exists_boxSweep_eq (bl p) p.2 hw h
    · by_cases hp : b < f p.1
      swap
      · exact ⟨0, fun _ => p.1, ∅, Nat.zero_le _, isOpen_empty, contMDiffOn_const,
          fun q hq => (by cases hq),
          fun q hq h => absurd (Sum.inl.inj (Sum.inr.inj hq) ▸ h) hp, fun q hq => (by cases hq)⟩
      have hd : (br p).chart.index ≤ t := by
        rw [CriticalChart.index_eq_index ξ.reverse (br p).chart (hrev p),
          ξ.index_reverse p.1 (hrev p) p.2]
        exact hhigh p.1 p.2 hp
      refine ⟨(br p).chart.index, (boxSweep (br p) : (br p).Stable → c.total),
        {v : (br p).Stable | v ≠ 0}, hd, isOpen_ne, contMDiffOn_boxSweep (br p),
        fun q hq => (by cases hq), fun q hq _ w hw h => ?_, fun q hq => (by cases hq)⟩
      obtain rfl : p = q := Sum.inl.inj (Sum.inr.inj hq)
      have h' : Tendsto (fun s => flow ξ.reverse s w) atTop (𝓝 p.1) :=
        (h.comp tendsto_neg_atTop_atBot).congr fun s => (flow_reverse ξ s w).symm
      have hnc : w ∉ f.reverse.criticalPoints := by rwa [criticalPoints_reverse]
      exact exists_boxSweep_eq (br p) (hrev p) hnc h'
    · refine ⟨0, fun _ => p.1, univ, Nat.zero_le _, isOpen_univ, contMDiffOn_const,
        fun q hq => (by cases hq), fun q hq => (by cases hq), fun q hq => ?_⟩
      obtain rfl : p = q := Sum.inr.inj (Sum.inr.inj hq)
      exact ⟨0, mem_univ _, rfl⟩
  choose d F W hd hWo hFs hFl hFr hFc using hbad
  obtain ⟨n, ⟨eJ⟩⟩ :=
    Finite.exists_equiv_fin (f.criticalPoints ⊕ f.criticalPoints ⊕ f.criticalPoints)
  refine ⟨n, fun i => d (eJ.symm i), fun i => F (eJ.symm i), fun i => W (eJ.symm i),
    fun i => hd _, fun i => hWo _, fun i => hFs _, fun w _ hw => ?_⟩
  have key : ∃ j, w ∈ F j '' W j := by
    by_cases hc : w ∈ f.criticalPoints
    · exact ⟨_, hFc (Sum.inr (Sum.inr ⟨w, hc⟩)) ⟨w, hc⟩ rfl⟩
    rcases hw with h | ⟨r, hr, hrb, h⟩ | ⟨r, hr, hrb, h⟩
    · exact absurd h hc
    · exact ⟨_, hFl (Sum.inl ⟨r, hr⟩) ⟨r, hr⟩ rfl hrb w hc h⟩
    · exact ⟨_, hFr (Sum.inr (Sum.inl ⟨r, hr⟩)) ⟨r, hr⟩ rfl hrb w hc h⟩
  obtain ⟨j, hj⟩ := key
  obtain ⟨i, rfl⟩ := eJ.symm.surjective j
  exact ⟨i, hj⟩

end Novikov.SmoothCobordism.Slide
