module

public import NovikovDefinitions.RowPartition

public import Novikov.RetainedRows
public import Novikov.SampledWord

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Set Function MeasureTheory
open scoped Classical

variable {G : Type*} [SeminormedGroup G] {n : ℕ} {δ : ℝ}

namespace RowSample

variable {hδ : 0 < δ}

theorem finite (hδ : 0 < δ) (hball : (Metric.closedBall (1:G) ((n:ℝ)^2)).Finite) :
    Finite (RowSample G n hδ) := by
  let _ := (retainedLabels_finite hball).fintype
  unfold RowSample
  infer_instance

theorem point_mem (i : RowSample G n hδ) : point i ∈ cell i :=
  ⟨_,(mesh hδ _).mem i.2,rfl⟩

theorem cell_measurable (i : RowSample G n hδ) : MeasurableSet (cell i) := by
  apply MeasurableSpace.measurableSet_iInf.mpr
  intro k
  change MeasurableSet ((Sigma.mk (β := fun l : RowLabel G => OpenCuts l.1) k) ⁻¹' cell i)
  by_cases e : k = i.1.val
  · subst k
    rw [cell, Set.preimage_image_eq _ sigma_mk_injective]
    exact measurable_subtype_coe ((mesh hδ _).measurable i.2)
  · have he : ((Sigma.mk (β := fun l : RowLabel G => OpenCuts l.1) k) ⁻¹' cell i) = ∅ := by
      ext v
      exact iff_false_intro fun ⟨_,_,h⟩ => e (congrArg Sigma.fst h.symm)
    rw [he]
    exact MeasurableSet.empty

theorem disjoint : Pairwise (Disjoint on (cell (G := G) (n := n) (hδ := hδ))) := by
  rintro ⟨b,i⟩ ⟨c,j⟩ hij
  apply Set.disjoint_left.mpr
  rintro z ⟨v,hv,ev⟩ ⟨w,hw,ew⟩
  have he : b = c := Subtype.ext (congrArg Sigma.fst (ev.trans ew.symm))
  subst c
  have evw : v = w := eq_of_heq (Sigma.mk.inj (ev.trans ew.symm)).2
  subst w
  exact Set.disjoint_left.mp ((mesh hδ b.val.1).disjoint (show i ≠ j from fun e =>
    hij (by rw [e]))) hv hw

theorem label_eq {i : RowSample G n hδ} {x : RowIndex G} (h : x ∈ cell i) :
    x.1 = i.1.val := by
  obtain ⟨v,_,rfl⟩ := h
  rfl

theorem cell_subset (i : RowSample G n hδ) : cell i ⊆ retainRows G n := by
  intro x hx
  rw [mem_retainRows,label_eq hx]
  exact i.1.property

theorem cover (G : Type*) [SeminormedGroup G] (n : ℕ) (hδ : 0 < δ) :
    (⋃ i : RowSample G n hδ, cell i) = retainRows G n := by
  apply Set.Subset.antisymm (Set.iUnion_subset cell_subset)
  rintro ⟨l,v⟩ h
  let b : retainedLabels G n := ⟨l,(mem_retainRows n ⟨l,v⟩).mp h⟩
  have hv : v.val ∈ ⋃ i, (mesh hδ l.1).cells i := by
    rw [(mesh hδ l.1).cover]
    exact v.property
  obtain ⟨i,hi⟩ := mem_iUnion.mp hv
  exact mem_iUnion.mpr ⟨⟨b,i⟩,v,hi,rfl⟩

theorem parity {i : RowSample G n hδ} {x : RowIndex G} (h : x ∈ cell i) :
    x.degree = (point i).degree := by
  obtain ⟨v,_,rfl⟩ := h
  rfl

theorem singleton_of_constant (i : RowSample G n hδ) (h : (point i).1.1 = 0) :
    cell i = {point i} := by
  apply Set.Subset.antisymm _ (Set.singleton_subset_iff.mpr (point_mem _))
  rintro _ ⟨v,_,rfl⟩
  apply Set.mem_singleton_iff.mpr
  have he : IsEmpty (Fin i.1.val.1) := ⟨fun j => Nat.not_lt_zero _ (j.isLt.trans_eq h)⟩
  have hv : v = (mesh hδ i.1.val.1).point i.2 := Subtype.ext (funext fun j => (he.false j).elim)
  rw [hv]
  rfl

theorem cell_diameter (i : RowSample G n hδ) {x y : RowIndex G} (hx : x ∈ cell i) (hy : y ∈ cell i) :
    ∃ v w : OpenCuts i.1.val.1,
      x = ⟨i.1.val,v⟩ ∧ y = ⟨i.1.val,w⟩ ∧ dist v.val w.val < δ := by
  obtain ⟨v,hv,rfl⟩ := hx
  obtain ⟨w,hw,rfl⟩ := hy
  exact ⟨v,w,rfl,rfl,(mesh hδ _).small _ _ hv _ hw⟩

theorem remonomial_path (i : RowSample G n hδ) (J : Finset (Fin i.1.val.1)) :
    (point (remonomial i J)).path = (point i).path := rfl

theorem remonomial_cell (i : RowSample G n hδ) (J : Finset (Fin i.1.val.1)) :
    RowIndex.path '' cell (remonomial i J) = RowIndex.path '' cell i := by
  rw [cell,cell,Set.image_image,Set.image_image]
  rfl

end RowSample

end Novikov.PathCalculus
