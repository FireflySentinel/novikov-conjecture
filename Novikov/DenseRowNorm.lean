module

public import Novikov.RowMass

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Sampling MeasureTheory Function Set Filter IntegratedWords TopologicalSpace
open scoped Classical ENNReal Topology

theorem exists_countable_rows {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (U : Set X) :
    ∃ D : Set X, D.Countable ∧ ∀ V : Set X, U ⊆ V → V ⊆ U ∪ interior V → V ⊆ closure (V ∩ D) := by
  obtain ⟨D,hD,hd⟩ := exists_countable_dense X
  obtain ⟨E,hE,he,hU⟩ := exists_countable_dense_subset U
  refine ⟨D ∪ E,hD.union hE,?_⟩
  intro V hu hv x hx
  rcases hv hx with hx'|hx'
  · exact closure_mono (show E ⊆ V ∩ (D ∪ E) from fun _ hy => ⟨hu (he hy),Or.inr hy⟩) (hU hx')
  · have h : x ∈ closure (interior V ∩ D) := isOpen_interior.inter_closure ⟨hx',hd x⟩
    exact closure_mono (show interior V ∩ D ⊆ V ∩ (D ∪ E) from fun _ hy => ⟨interior_subset hy.1,Or.inl hy.2⟩) h

variable {G : Type*} [Group G] [Countable G] {N : ℕ}
    (s : PositionField G N) (k : RowLabel G) (r : ℝ) (b : Option Side) (t : Side)
    (h : G) (p : Path G)

def lowRows : Set (OpenCuts k.1) :=
  {v | s.q (RowIndex.path ⟨k,v⟩) ≤ 0.72}

def rowsFor : Set (OpenCuts k.1) :=
  {v | s.keepRow r b t h (⟨k,v⟩ : RowIndex G) p}

omit [Countable G] in
theorem lowRows_subset : lowRows s k ⊆ rowsFor s k r b t h p := by
  intro v hv
  apply Or.inr
  cases t with
  | x => exact Or.inl ((min_le_left _ _).trans hv)
  | y =>
    apply Or.inl
    rw [s.invariant]
    exact (min_le_left _ _).trans hv

omit [Countable G] in
theorem rowsFor_subset : rowsFor s k r b t h p ⊆
    lowRows s k ∪ interior (rowsFor s k r b t h p) := by
  intro v hv
  by_cases hl : v ∈ lowRows s k
  · exact Or.inl hl
  apply Or.inr
  have hq : 0.72 < s.q (RowIndex.path ⟨k,v⟩) := lt_of_not_ge hl
  apply mem_interior_iff_mem_nhds.mpr
  rcases hv with he | he
  · exact Filter.mem_of_superset Filter.univ_mem fun _ _ => Or.inl he
  cases t with
  | x =>
    rcases he with hm|hd
    · have hp := (min_le_iff.mp hm).resolve_left (not_le.mpr hq)
      exact Filter.mem_of_superset Filter.univ_mem fun _ _ =>
        Or.inr (Or.inl ((min_le_right _ _).trans hp))
    · have hc := (s.continuous_π.row k).dist (continuous_const (y:=s.π (p.translate h)))
      exact Filter.mem_of_superset (isOpen_lt continuous_const hc |>.mem_nhds hd)
        fun _ hu => Or.inr (Or.inr hu)
  | y =>
    rcases he with hm|hd
    · rw [s.invariant] at hm
      have hp := (min_le_iff.mp hm).resolve_left (not_le.mpr hq)
      exact Filter.mem_of_superset Filter.univ_mem fun _ _ =>
        Or.inr (Or.inl ((min_le_right _ _).trans hp))
    · have hc := ((s.continuous_π.translate h).row k).dist (continuous_const (y:=s.π p))
      exact Filter.mem_of_superset (isOpen_lt continuous_const hc |>.mem_nhds hd)
        fun _ hu => Or.inr (Or.inr hu)

theorem rowMass_continuous (w : SmoothedWord G) (C : ChartConnection G)
    (d : G → G → ℝ) (κ ζ : ℝ) (n : ℕ) :
    Continuous fun v : OpenCuts k.1 =>
      (w.weightedRows C (RowIndex.weight κ ζ n (pathVariation d)) ⟨k,v⟩).variation univ := by
  simp only [w.weightedRows_mass_eq]
  apply continuous_finsetSum
  intro J _
  simp only [SmoothedWord.weightedRowCoefficient,pathWeight_label]
  exact (((w.rowCoefficient_continuous C k J).mul continuous_const).div_const _).enorm

omit [Countable G] in
theorem exists_row_dense :
    ∃ D : ∀ k : RowLabel G, Set (OpenCuts k.1), (∀ k, (D k).Countable) ∧
      ∀ k r b t h p, rowsFor s k r b t h p ⊆ closure (rowsFor s k r b t h p ∩ D k) := by
  choose D hD he using fun k => exists_countable_rows (lowRows s k)
  exact ⟨D,hD,fun k r b t h p => he k _ (lowRows_subset s k r b t h p)
    (rowsFor_subset s k r b t h p)⟩

theorem rowNorm_dense (w : SmoothedWord G) (C : ChartConnection G)
    (d : G → G → ℝ) (κ ζ : ℝ) (n : ℕ)
    (D : ∀ k : RowLabel G, Set (OpenCuts k.1))
    (hD : ∀ k, rowsFor s k r b t h p ⊆ closure (rowsFor s k r b t h p ∩ D k)) :
    w.rowNorm C (RowIndex.weight κ ζ n (pathVariation d)) (fun i => s.keepRow r b t h i p) =
    ⨆ (a : RowLabel G) (v : D a), if s.keepRow r b t h ⟨a,v.val⟩ p then
      (w.weightedRows C (RowIndex.weight κ ζ n (pathVariation d)) ⟨a,v.val⟩).variation univ else 0 := by
  refine le_antisymm ?_ (iSup_le fun a => iSup_le fun v => ?_)
  · unfold SmoothedWord.rowNorm
    apply iSup_le
    rintro ⟨a,v⟩
    apply iSup_le
    intro hv
    refine closure_minimal ?_ (isClosed_le (rowMass_continuous a w C d κ ζ n) continuous_const)
      (hD a hv)
    rintro u ⟨hu,hd⟩
    simp only [mem_ofPred_eq]
    apply le_iSup_of_le a
    apply le_iSup_of_le (⟨u,hd⟩ : D a)
    rw [ite_eq_left (show s.keepRow r b t h ⟨a,u⟩ p from hu)]
  · split
    next hv => exact le_iSup₂_of_le _ hv le_rfl
    · exact bot_le

end Novikov.PathCalculus
