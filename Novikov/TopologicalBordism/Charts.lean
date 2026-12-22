module

public import Novikov.Transversality.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

noncomputable section

open Set Topology

namespace Novikov

@[instance_reducible]
def boundarylessCharts {m : ℕ} {H M : Type*} [TopologicalSpace H] [TopologicalSpace M]
    [ChartedSpace H M] (h : H ≃ₜ (Fin m → ℝ)) : ChartedSpace (ManifoldHalfSpace m) M where
  atlas := range fun x : M =>
    (chartAt H x).trans (h.transOpenPartialHomeomorph (halfSpaceChart m))
  chartAt x := (chartAt H x).trans (h.transOpenPartialHomeomorph (halfSpaceChart m))
  mem_chart_source x := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨mem_chart_source H x, mem_univ _⟩
  chart_mem_atlas x := mem_range_self x

theorem manifoldBoundary_boundarylessCharts {m : ℕ} {H M : Type} [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (h : H ≃ₜ (Fin m → ℝ)) :
    letI := boundarylessCharts (M := M) h
    manifoldBoundary m M = ∅ := by
  refine eq_empty_of_forall_notMem fun x hx => ?_
  obtain ⟨i, hi, h0⟩ := hx
  change (if i.val = 0 then Real.exp (h (chartAt H x x) i) else h (chartAt H x x) i) = 0 at h0
  rw [ite_eq_left hi] at h0
  exact (Real.exp_pos _).ne' h0

def finSnocHomeomorph (m : ℕ) : (Fin m → ℝ) × ℝ ≃ₜ (Fin (m + 1) → ℝ) where
  toFun p := Fin.snoc p.1 p.2
  invFun v := (Fin.init v, v (Fin.last m))
  left_inv p := by simp
  right_inv v := Fin.snoc_init_self v
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    induction i using Fin.lastCases with
    | last =>
      simp only [Fin.snoc_last]
      exact continuous_snd
    | cast j =>
      simp only [Fin.snoc_castSucc]
      exact (continuous_apply j).comp continuous_fst
  continuous_invFun :=
    (continuous_pi fun i => continuous_apply i.castSucc).prodMk (continuous_apply _)

def halfSpaceProdChart (a : ℕ) :
    OpenPartialHomeomorph (ManifoldHalfSpace a × ℝ) (ManifoldHalfSpace (a + 1)) where
  toFun p := ⟨Fin.snoc p.1.val (if a = 0 then Real.exp p.2 else p.2), fun i hi => by
    induction i using Fin.lastCases with
    | last =>
      have ha : a = 0 := hi
      rw [Fin.snoc_last, ite_eq_left ha]
      exact (Real.exp_pos _).le
    | cast j =>
      rw [Fin.snoc_castSucc]
      exact p.1.property j hi⟩
  invFun w := (⟨Fin.init w.val, fun i hi => w.property i.castSucc hi⟩,
    if a = 0 then Real.log (w.val (Fin.last a)) else w.val (Fin.last a))
  source := univ
  target := {w | a = 0 → 0 < w.val (Fin.last a)}
  map_source' p _ ha := by
    change 0 < (Fin.snoc p.1.val (if a = 0 then Real.exp p.2 else p.2) : Fin (a + 1) → ℝ)
      (Fin.last a)
    rw [Fin.snoc_last, ite_eq_left ha]
    exact Real.exp_pos _
  map_target' _ _ := mem_univ _
  left_inv' p _ := by
    refine Prod.ext (Subtype.ext ?_) ?_
    · change Fin.init (Fin.snoc p.1.val (if a = 0 then Real.exp p.2 else p.2) : Fin (a + 1) → ℝ) =
        p.1.val
      exact Fin.init_snoc _ _
    · change (if a = 0 then Real.log ((Fin.snoc p.1.val (if a = 0 then Real.exp p.2 else p.2) :
        Fin (a + 1) → ℝ) (Fin.last a)) else (Fin.snoc p.1.val (if a = 0 then Real.exp p.2 else p.2) :
        Fin (a + 1) → ℝ) (Fin.last a)) = p.2
      rw [Fin.snoc_last]
      by_cases ha : a = 0 <;> simp [ha]
  right_inv' w hw := by
    apply Subtype.ext
    change Fin.snoc (Fin.init w.val) (if a = 0 then Real.exp (if a = 0 then
      Real.log (w.val (Fin.last a)) else w.val (Fin.last a)) else (if a = 0 then
      Real.log (w.val (Fin.last a)) else w.val (Fin.last a))) = w.val
    have e : (if a = 0 then Real.exp (if a = 0 then Real.log (w.val (Fin.last a))
        else w.val (Fin.last a)) else (if a = 0 then Real.log (w.val (Fin.last a))
        else w.val (Fin.last a))) = w.val (Fin.last a) := by
      by_cases ha : a = 0
      · simp only [ite_eq_left ha]
        exact Real.exp_log (hw ha)
      · simp only [ite_eq_right ha]
    rw [e, Fin.snoc_init_self]
  open_source := isOpen_univ
  open_target := by
    by_cases ha : a = 0
    · simp only [ha, forall_const]
      exact isOpen_lt continuous_const ((continuous_apply _).comp continuous_subtype_val)
    · simp [ha]
  continuousOn_toFun := by
    refine (Continuous.subtype_mk ?_ _).continuousOn
    have hc : Continuous fun p : ManifoldHalfSpace a × ℝ =>
        (p.1.val, if a = 0 then Real.exp p.2 else p.2) := by
      refine (continuous_subtype_val.comp continuous_fst).prodMk ?_
      by_cases ha : a = 0
      · simp only [ite_eq_left ha]
        exact Real.continuous_exp.comp continuous_snd
      · simp only [ite_eq_right ha]
        exact continuous_snd
    exact (finSnocHomeomorph a).continuous.comp hc
  continuousOn_invFun := by
    have hl : Continuous fun w : ManifoldHalfSpace (a + 1) => w.val (Fin.last a) :=
      (continuous_apply _).comp continuous_subtype_val
    refine ContinuousOn.prodMk (Continuous.subtype_mk ?_ _).continuousOn ?_
    · exact continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_subtype_val
    · by_cases ha : a = 0
      · simp only [ite_eq_left ha]
        exact Real.continuousOn_log.comp hl.continuousOn fun w hw => (hw ha).ne'
      · simp only [ite_eq_right ha]
        exact hl.continuousOn

end Novikov
