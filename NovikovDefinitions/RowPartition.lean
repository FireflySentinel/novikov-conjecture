module

public import NovikovDefinitions.KernelEstimates

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Set Function MeasureTheory Metric
open scoped Classical

structure CutMesh (k : ℕ) (δ : ℝ) where
  size : ℕ
  cells : Fin size → Set (Fin k → ℝ)
  point : Fin size → OpenCuts k
  measurable : ∀ i, MeasurableSet (cells i)
  disjoint : Pairwise (Disjoint on cells)
  cover : (⋃ i, cells i) = {v | Chart.Interior v}
  mem : ∀ i, (point i).val ∈ cells i
  small : ∀ i, ∀ x ∈ cells i, ∀ y ∈ cells i, dist x y < δ

def mesh {δ : ℝ} (hδ : 0 < δ) (k : ℕ) : CutMesh k δ := by
  have openCuts_open (n : ℕ) : IsOpen {v : Fin n → ℝ | Chart.Interior v} := by
    have eq : {v : Fin n → ℝ | Chart.Interior v} =
        (⋂ i : Fin n, ⋂ j : Fin n, ⋂ (_ : i < j), {v | v i < v j}) ∩
          (⋂ i : Fin n, {v | v i ∈ Ioo (-1 : ℝ) 0}) := by
      ext v
      simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, Chart.Interior, mem_Ioo]
      exact ⟨fun h => ⟨fun _ _ hij => h.1 hij,h.2⟩,fun h => ⟨fun i j => h.1 i j,h.2⟩⟩
    rw [eq]
    apply IsOpen.inter
    · refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
        isOpen_iInter_of_finite fun _ => ?_
      exact isOpen_lt (continuous_apply i) (continuous_apply j)
    · exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (continuous_apply i)
  have closedCuts_compact (k : ℕ) : IsCompact (closedCuts k) :=
    isCompact_Icc.inter_right isClosed_monotone
  have interior_closedCuts (k : ℕ) : {v : Fin k → ℝ | Chart.Interior v} ⊆ closedCuts k := by
    intro v h
    exact ⟨⟨fun i => (h.2 i).1.le,fun i => (h.2 i).2.le⟩,h.1.monotone⟩
  have sample_subset {T : Set Unit} {K E : Set (Fin k → ℝ)}
      (hT : IsCompact T) (hK : IsCompact K) (hE : MeasurableSet E) (hEK : E ⊆ K)
      {f : Unit × (Fin k → ℝ) → (Fin k → ℝ)} (hf : ContinuousOn f (T ×ˢ K)) {ε : ℝ} (hε : 0 < ε) :
      ∃ (n : ℕ) (C : Fin n → Set (Fin k → ℝ)) (x : Fin n → (Fin k → ℝ)),
        (∀ i, MeasurableSet (C i)) ∧ Pairwise (fun i j => Disjoint (C i) (C j)) ∧
        (⋃ i, C i) = E ∧ (∀ i, x i ∈ C i) ∧
        ∀ t ∈ T, ∀ i, ∀ y ∈ C i, dist (f (t,y)) (f (t,x i)) < ε := by
    classical
    have hu := (hT.prod hK).uniformContinuousOn_of_continuous hf
    obtain ⟨δ, hδ, hsmall⟩ := Metric.uniformContinuousOn_iff.mp hu ε hε
    obtain ⟨D, hDK, hD, hcover⟩ := hK.finite_cover_balls (half_pos hδ)
    let : Fintype D := hD.fintype
    let e : Fin (Fintype.card D) ≃ D := (Fintype.equivFin D).symm
    let A : Fin (Fintype.card D) → Set (Fin k → ℝ) := fun i => E ∩ ball (e i).val (δ/2)
    have hA : (⋃ i, A i) = E := by
      ext y
      constructor
      · rintro hy
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
        exact hi.1
      · intro hy
        obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hcover (hEK hy))
        obtain ⟨hzD, hzy⟩ := Set.mem_iUnion.mp hz
        exact Set.mem_iUnion.mpr ⟨e.symm ⟨z,hzD⟩, hy, by simpa [A] using hzy⟩
    let B := disjointed A
    have hsub (i : Fin (Fintype.card D)) : B i ⊆ A i := disjointed_le A i
    have hB : (⋃ i, B i) = E := by
      rw [← hA]
      exact iSup_disjointed A
    let J := {i : Fin (Fintype.card D) // (B i).Nonempty}
    let r : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
    let C : Fin (Fintype.card J) → Set (Fin k → ℝ) := fun i => B (r i).val
    let x : Fin (Fintype.card J) → (Fin k → ℝ) := fun i => (r i).property.choose
    have hx (i : Fin (Fintype.card J)) : x i ∈ C i := (r i).property.choose_spec
    refine ⟨_,C,x,?_,?_,?_,hx,?_⟩
    · intro i
      rw [show C i = disjointed A (r i).val from rfl, disjointed_apply]
      have hM (j : Fin (Fintype.card D)) : MeasurableSet (A j) := hE.inter isOpen_ball.measurableSet
      exact (hM _).diff (by
        rw [Finset.sup_set_eq_biUnion]
        exact MeasurableSet.iUnion fun j => MeasurableSet.iUnion fun _ => hM j)
    · intro i j hij
      exact disjoint_disjointed A (fun he => hij (r.injective (Subtype.ext he)))
    · ext y
      constructor
      · intro hy
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
        have h' : y ∈ ⋃ j, B j := Set.mem_iUnion.mpr ⟨(r i).val,hi⟩
        rwa [hB] at h'
      · intro hy
        rw [← hB] at hy
        obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
        exact Set.mem_iUnion.mpr ⟨r.symm ⟨j,⟨y,hj⟩⟩, by simpa [C] using hj⟩
    · intro t ht i y hy
      have h1 := hsub (r i).val hy
      have h2 := hsub (r i).val (hx i)
      refine hsmall (t,y) ⟨ht,hEK h1.1⟩ (t,x i) ⟨ht,hEK h2.1⟩ ?_
      rw [Prod.dist_eq, dist_self, max_lt_iff]
      refine ⟨hδ, (dist_triangle y (e (r i).val).val (x i)).trans_lt ?_⟩
      have h2' := h2.2
      rw [Metric.mem_ball, dist_comm] at h2'
      exact (add_lt_add h1.2 h2').trans_eq (add_halves _)
  have hm : Nonempty (CutMesh k δ) := by
    obtain ⟨N,C,x,hC,hd,hcover,hmem,hsmall⟩ := sample_subset
      (T := (univ : Set Unit)) isCompact_univ (closedCuts_compact k)
      (openCuts_open k).measurableSet (interior_closedCuts k)
      (f := fun p => p.2) continuous_snd.continuousOn (half_pos hδ)
    have hx (i : Fin N) : Chart.Interior (x i) := by
      change x i ∈ {v | Chart.Interior v}
      rw [← hcover]
      exact mem_iUnion.mpr ⟨i,hmem i⟩
    refine ⟨⟨N,C,fun i => ⟨x i,hx i⟩,hC,hd,hcover,hmem,?_⟩⟩
    intro i v hv w hw
    exact (dist_triangle_right v w (x i)).trans_lt
      ((add_lt_add (hsmall () trivial i v hv) (hsmall () trivial i w hw)).trans_eq (add_halves δ))
  exact Classical.choice hm

def retainRows (G : Type*) [SeminormedGroup G] (n : ℕ) : Set (RowIndex G) :=
  {i | i.path.jumps.card ≤ n^2 ∧ pathVariation dist i.path ≤ (n:ℝ)^2}

def retainedLabels (G : Type*) [SeminormedGroup G] (n : ℕ) : Set (RowLabel G) :=
  {b | b.1 ≤ n^2 ∧ labelsVariation dist b.2.1.val ≤ (n:ℝ)^2}

abbrev RowSample (G : Type*) [SeminormedGroup G] (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :=
  Σ b : retainedLabels G n, Fin (mesh hδ b.val.1).size

namespace RowSample

variable {G : Type*} [SeminormedGroup G] {n : ℕ} {δ : ℝ} {hδ : 0 < δ}

def point (i : RowSample G n hδ) : RowIndex G :=
  ⟨i.1.val,(mesh hδ i.1.val.1).point i.2⟩

def cell (i : RowSample G n hδ) : Set (RowIndex G) :=
  (Sigma.mk (β:= fun k : RowLabel G => OpenCuts k.1) i.1.val) ''
    {v : OpenCuts i.1.val.1 | v.val ∈ (mesh hδ i.1.val.1).cells i.2}

def remonomial (i : RowSample G n hδ) (J : Finset (Fin i.1.val.1)) : RowSample G n hδ :=
  ⟨⟨⟨i.1.val.1,i.1.val.2.1,J⟩,i.1.property⟩,i.2⟩

end RowSample

end Novikov.PathCalculus
