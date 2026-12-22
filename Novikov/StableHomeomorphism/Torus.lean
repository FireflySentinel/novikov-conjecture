module

public import Novikov.StableHomeomorphism.Pullback
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.Topology.Covering.AddCircle
public import Mathlib.Topology.Instances.AddCircle.Real

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Novikov

theorem isLocalHomeomorph_piMap {ι : Type*} [Finite ι] {X Y : ι → Type*}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)] {f : ∀ i, X i → Y i}
    (hf : ∀ i, IsLocalHomeomorph (f i)) : IsLocalHomeomorph (Pi.map f) := by
  intro x
  choose c hc hcf using fun i => hf i (x i)
  refine ⟨OpenPartialHomeomorph.pi c, fun i _ => hc i, ?_⟩
  funext y i
  exact congrFun (hcf i) (y i)

def torusChart {n : ℕ} (a : Fin n → ℝ) :
    OpenPartialHomeomorph (UnitAddTorus (Fin n)) (Fin n → ℝ) :=
  OpenPartialHomeomorph.pi fun i => (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (a i)).symm

def torusChartCenter {n : ℕ} (x : UnitAddTorus (Fin n)) : Fin n → ℝ :=
  fun i => (AddCircle.equivIco (1 : ℝ) 0 (x i) : ℝ) - 1 / 2

theorem mem_torusChart_source {n : ℕ} (x : UnitAddTorus (Fin n)) :
    x ∈ (torusChart (torusChartCenter x)).source := by
  intro i _
  change x i ≠ ((torusChartCenter x i : ℝ) : UnitAddCircle)
  intro h
  set t : ℝ := (AddCircle.equivIco (1 : ℝ) 0 (x i) : ℝ) with ht
  have hx : ((t : ℝ) : UnitAddCircle) = x i := (AddCircle.equivIco (1 : ℝ) 0).symm_apply_apply (x i)
  have h' : ((t : ℝ) : UnitAddCircle) = ((t - 1 / 2 : ℝ) : UnitAddCircle) := hx.trans h
  have h'' : (((1 / 2 : ℝ)) : UnitAddCircle) = 0 := by
    have := sub_eq_zero.mpr h'
    rwa [← AddCircle.coe_sub, sub_sub_cancel] at this
  have h0 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (p := (1 : ℝ)) (a := 0) (x := 1 / 2) (y := 0)
    (by constructor <;> norm_num) (by constructor <;> norm_num)).mp
    (h''.trans (AddCircle.coe_zero (1 : ℝ)).symm)
  norm_num at h0

instance (n : ℕ) : ChartedSpace (Fin n → ℝ) (UnitAddTorus (Fin n)) where
  atlas := range torusChart
  chartAt x := torusChart (torusChartCenter x)
  mem_chart_source := mem_torusChart_source
  chart_mem_atlas x := mem_range_self (torusChartCenter x)

theorem contDiffOn_of_sub_integer {n : ℕ} {t : (Fin n → ℝ) → (Fin n → ℝ)}
    {s : Set (Fin n → ℝ)} (ht : ContinuousOn t s)
    (h : ∀ y ∈ s, ∀ i, ∃ k : ℤ, t y i - y i = k) : ContDiffOn ℝ ∞ t s := by
  intro x hx
  have hd : ContinuousWithinAt (fun y => t y - y) s x :=
    (ht x hx).sub continuousWithinAt_id
  have hev : ∀ᶠ y in 𝓝[s] x, t y = y + (t x - x) := by
    filter_upwards [hd.eventually (Metric.ball_mem_nhds (t x - x) one_half_pos),
      self_mem_nhdsWithin] with y hy hys
    have hc : t y - y = t x - x := by
      funext i
      obtain ⟨k, hk⟩ := h y hys i
      obtain ⟨l, hl⟩ := h x hx i
      have hkl : dist (k : ℝ) (l : ℝ) < 1 / 2 := by
        rw [← hk, ← hl]
        exact lt_of_le_of_lt (dist_le_pi_dist (t y - y) (t x - x) i) hy
      have : k = l := by
        rw [Real.dist_eq, ← Int.cast_sub, ← Int.cast_abs] at hkl
        have h1 : |k - l| < 1 := by
          have : ((|k - l| : ℤ) : ℝ) < 1 := hkl.trans one_half_lt_one
          exact_mod_cast this
        have h2 := Int.abs_lt_one_iff.mp h1
        omega
      change t y i - y i = t x i - x i
      rw [hk, hl, this]
    rw [← hc]
    abel
  have hs : ContDiffWithinAt ℝ ∞ (fun y => y + (t x - x)) s x :=
    (contDiff_id.add contDiff_const).contDiffWithinAt
  exact hs.congr_of_eventuallyEq hev (by abel)

instance (n : ℕ) : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ (UnitAddTorus (Fin n)) := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  obtain ⟨a, rfl⟩ := he
  obtain ⟨b, rfl⟩ := he'
  have key : ContDiffOn ℝ ∞ ((torusChart a).symm.trans (torusChart b))
      ((torusChart a).symm.trans (torusChart b)).source := by
    refine contDiffOn_of_sub_integer (OpenPartialHomeomorph.continuousOn _) ?_
    intro y hy i
    have h : ((((torusChart a).symm.trans (torusChart b)) y i : ℝ) : UnitAddCircle) =
        ((y i : ℝ) : UnitAddCircle) :=
      (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (b i)).right_inv (hy.2 i (mem_univ i))
    obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp
      (show (((((torusChart a).symm.trans (torusChart b)) y i - y i : ℝ)) : UnitAddCircle) = 0 by
        rw [AddCircle.coe_sub, h, sub_self])
    exact ⟨k, by rw [← hk, zsmul_eq_mul, mul_one]⟩
  simpa using key

def torusProjection (n : ℕ) (x : Fin n → ℝ) : UnitAddTorus (Fin n) :=
  fun i => (x i : UnitAddCircle)

def torusCovering (n k : ℕ) (x : UnitAddTorus (Fin n)) : UnitAddTorus (Fin n) := k • x

theorem isLocalHomeomorph_torusCovering (n : ℕ) {k : ℕ} (hk : k ≠ 0) :
    IsLocalHomeomorph (torusCovering n k) := by
  have : NeZero k := ⟨hk⟩
  have h : IsLocalHomeomorph fun x : UnitAddCircle => k • x :=
    (AddCircle.isAddQuotientCoveringMap_nsmul_of_ne_zero (1 : ℝ) k).isCoveringMap.isLocalHomeomorph
  exact isLocalHomeomorph_piMap (ι := Fin n) (f := fun _ x => k • x) fun _ => h

end Novikov
