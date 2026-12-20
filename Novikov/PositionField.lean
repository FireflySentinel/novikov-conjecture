module

public import NovikovDefinitions.ProjectionMesh
public import NovikovDefinitions.KernelEstimates

public import Novikov.RowPartition

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Set Filter MeasureTheory Function Cut
open scoped Classical Topology

variable {G : Type*} {k n N : ℕ}



def closeCuts (v : OpenCuts k) : closedCuts k :=
  ⟨v.val,interior_closedCuts k v.property⟩



instance compact_closedCuts (k : ℕ) : CompactSpace (closedCuts k) :=
  isCompact_iff_compactSpace.mp (closedCuts_compact k)

theorem PathContinuous.oscillation [SeminormedGroup G] {Y : Type*} [PseudoMetricSpace Y]
    {f : Path G → Y} (hf : PathContinuous f)
    (hball : (Metric.closedBall (1:G) ((n:ℝ)^2)).Finite) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ (hδ : 0 < δ) (i : RowSample G n hδ), ∀ x ∈ RowSample.cell i,
      ∀ y ∈ RowSample.cell i, dist (f x.path) (f y.path) < ε := by
  have hm : ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ b ∈ retainedLabels G n, ∀ v w : closedCuts b.1,
      dist v w < δ → dist (f (closedChart b.2.1.val v).path) (f (closedChart b.2.1.val w).path) < ε := by
    apply (eventually_all_finite (retainedLabels_finite hball)).mpr
    intro b _
    obtain ⟨r,hr,he⟩ := Metric.uniformContinuous_iff.mp
      (CompactSpace.uniformContinuous_of_continuous (hf b.1 b.2.1.val)) ε hε
    filter_upwards [(eventually_lt_nhds hr).filter_mono nhdsWithin_le_nhds] with δ hδ v w hvw
    exact he (hvw.trans hδ)
  filter_upwards [hm] with δ h hδ i x hx y hy
  obtain ⟨v,w,rfl,rfl,hvw⟩ := RowSample.cell_diameter i hx hy
  exact h i.1.val i.1.property (closeCuts v) (closeCuts w) hvw



theorem dist_positions_sq (x y : Positions G) :
    dist x y ^ 2 = ∑' i, (x i - y i)^2 := by
  have h := lp.norm_rpow_eq_tsum (p:=2) (by norm_num) (x-y)
  rw [dist_eq_norm]
  simpa [Real.rpow_two,Real.norm_eq_abs,sq_abs] using h

theorem dist_positions_of_efin {x y : Positions G} {a b : EFin G}
    (ha : a.val = fun i => x i) (hb : b.val = fun i => y i) :
    dist2 a b = dist x y := by
  have hs : support (fun i => (a.val i - b.val i)^2) ⊆ (supportPair a b : Set G) := by
    intro i hi
    by_contra hn
    exact hi (by simp [notMem_support.mp (fun h => hn (mem_supportPair_left a b h)),
      notMem_support.mp (fun h => hn (mem_supportPair_right a b h))])
  have he : (∑' i, (a.val i - b.val i)^2) = ∑ i ∈ supportPair a b, (a.val i - b.val i)^2 :=
    tsum_eq_sum fun i hi => Function.notMem_support.mp fun h => hi (hs h)
  rw [dist2,finsum_eq_sum_of_support_subset _ hs,← he,ha,hb,← dist_positions_sq,Real.sqrt_sq dist_nonneg]



namespace PositionField

section

variable [Group G] (s : PositionField G N)

theorem translate_μ (x : Path G) (g : G) (hx : 0.70 < s.q x) :
    (translate g (s.sample.μ x)).val = fun i => s.π (x.translate g) i := by
  funext i
  rw [Cut.translate_apply,s.sample.μ_eq _ hx,s.equivariant]
  rfl

theorem dist_μ (x y : Path G) (hx : 0.70 < s.q x) (hy : 0.70 < s.q y) :
    dist2 (s.sample.μ x) (s.sample.μ y) = dist (s.π x) (s.π y) :=
  dist_positions_of_efin (s.sample.μ_eq x hx) (s.sample.μ_eq y hy)



theorem bad_iff (x y : Path G) (g h : G) (r : ℝ) :
    s.bad r (x.translate g) (y.translate h) ↔
      min (s.q x) (s.q y) ≤ 0.72 ∨
      r/2 < dist2 (translate g (s.sample.μ x)) (translate h (s.sample.μ y)) := by
  rw [bad,s.invariant,s.invariant]
  by_cases e : min (s.q x) (s.q y) ≤ 0.72
  · exact iff_of_true (Or.inl e) (Or.inl e)
  · obtain ⟨hx,hy⟩ := lt_min_iff.mp (lt_of_not_ge e)
    rw [dist_positions_of_efin (s.translate_μ x g (by linarith)) (s.translate_μ y h (by linarith))]

end

variable [SeminormedGroup G] (s : PositionField G N)

theorem partition_oscillation (hball : (Metric.closedBall (1:G) ((n:ℝ)^2)).Finite)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ (hδ : 0 < δ) (i : RowSample G n hδ),
      ∀ x ∈ RowSample.cell i, ∀ y ∈ RowSample.cell i,
      |s.q x.path - s.q y.path| < 0.01 ∧ dist (s.π x.path) (s.π y.path) < r/4 := by
  filter_upwards [s.continuous_q.oscillation hball (show (0:ℝ) < 0.01 by norm_num),
    s.continuous_π.oscillation hball (show 0 < r/4 by positivity)] with δ hq hπ hδ i x hx y hy
  exact ⟨by simpa only [Real.dist_eq] using hq hδ i x hx y hy,hπ hδ i x hx y hy⟩

theorem sample_smallCells (hball : (Metric.closedBall (1:G) ((n:ℝ)^2)).Finite)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ (hδ : 0 < δ),
    s.sample.smallCells r (RowSample.cell (G:=G) (n:=n) (hδ:=hδ)) RowSample.point := by
  filter_upwards [s.partition_oscillation hball hr] with δ h hδ i x hx
  obtain ⟨hq,hπ⟩ := h hδ i (RowSample.point i) (RowSample.point_mem i) x hx
  refine ⟨hq,?_⟩
  change 0.72 < s.q x.path → _
  intro hq'
  have hl : 0.70 < s.q (RowSample.point i).path := by linarith [(abs_lt.mp hq).1]
  rw [s.dist_μ _ _ (by linarith) hl,dist_comm]
  exact hπ.le

end PositionField

end Novikov.PathCalculus
