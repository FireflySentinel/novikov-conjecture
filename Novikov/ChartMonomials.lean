module

public import Novikov.ChartReduction

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

variable {n k r : ℕ} {G : Type*}

def axesMonomial (I : Finset (Fin n)) : Finset ℤ := I.map (axisIndex n)

theorem axesMonomial_inj : Function.Injective (axesMonomial (n := n)) :=
  Finset.map_injective _

theorem axes_range (n : ℕ) : chartAxes n = (Finset.univ.image fun i : Fin n => (i.val:ℤ)) := by
  ext i
  simp only [chartAxes, Finset.mem_Ico, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · intro hi
    exact ⟨⟨i.toNat,by omega⟩, by simp; omega⟩
  · rintro ⟨j,rfl⟩
    omega

theorem axes_powerset (n : ℕ) :
    (chartAxes n).powerset = Finset.univ.image (axesMonomial (n := n)) := by
  rw [axes_range, Finset.powerset_image, Finset.powerset_univ]
  congr 1
  funext I
  rw [axesMonomial,Finset.map_eq_image]
  rfl

theorem axes_order (J : Finset (Fin k)) (h : (axesMonomial J).card = r) (i : Fin r) :
    (axesMonomial J).orderEmbOfFin h i =
      ((J.orderEmbOfFin ((Finset.card_map (f := axisIndex _) (s := J)).symm.trans h) i).val:ℤ) := by
  have hj : J.card = r := (Finset.card_map (f := axisIndex _) (s := J)).symm.trans h
  let f := fun i => ((J.orderEmbOfFin hj i).val:ℤ)
  have hf : f = (axesMonomial J).orderEmbOfFin h := by
    apply Finset.orderEmbOfFin_unique
    · intro j
      exact Finset.mem_map.mpr ⟨_,J.orderEmbOfFin_mem hj j,rfl⟩
    · intro a b hab
      have hm := (J.orderEmbOfFin hj).strictMono hab
      unfold f
      omega
  exact congrFun hf.symm i

@[simp] theorem cutCoordinates_axis (z : Fin k → ℝ) (i : Fin k) :
    cutCoordinates z i.val = z i := by simp [cutCoordinates,i.isLt]

def axisVectors (I : Finset (Fin n)) : Fin I.card → Fin n → ℝ :=
  fun j i => if i = I.orderEmbOfFin rfl j then 1 else 0

theorem inclusion_minor (e : Fin k ↪o Fin n) (I : Finset (Fin n)) (J : Finset (Fin k))
    (h : J.card = I.card) :
    Matrix.det (fun i j : Fin I.card => axisVectors I j (e (J.orderEmbOfFin h i))) =
      if J.map e.toEmbedding = I then 1 else 0 := by
  split
  · rename_i he
    have hu : (fun i => e (J.orderEmbOfFin h i)) = I.orderEmbOfFin rfl :=
      Finset.orderEmbOfFin_unique _ (fun i => by
        exact Finset.mem_of_subset (show J.map e.toEmbedding ⊆ I from he.subset)
          (Finset.mem_map.mpr ⟨_,J.orderEmbOfFin_mem h i,rfl⟩))
        (e.strictMono.comp (J.orderEmbOfFin h).strictMono)
    have hm : (fun i j : Fin I.card => axisVectors I j (e (J.orderEmbOfFin h i))) =
        (1 : Matrix (Fin I.card) (Fin I.card) ℝ) := by
      ext i j
      simp only [axisVectors, congrFun hu i, EmbeddingLike.apply_eq_iff_eq, Matrix.one_apply]
    rw [hm, Matrix.det_one]
  · rename_i he
    have hn : ¬ J.map e.toEmbedding ⊆ I := fun hs => he (Finset.eq_of_subset_of_card_le hs
      (by rw [Finset.card_map,h]))
    obtain ⟨a,ha,ha'⟩ := Finset.not_subset.mp hn
    obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨i,rfl⟩ : ∃ i, J.orderEmbOfFin h i = b := by
      change b ∈ Set.range (J.orderEmbOfFin h)
      rwa [Finset.range_orderEmbOfFin]
    apply Matrix.det_eq_zero_of_row_eq_zero i
    intro j
    unfold axisVectors
    apply ite_eq_right
    intro hj
    exact ha' (hj.symm ▸ I.orderEmbOfFin_mem rfl j)

theorem evaluate_axisVectors (e : Fin k ↪o Fin n) (I : Finset (Fin n)) (f : Gr ℝ) :
    evaluateDifferentialForm f (fun j => axisVectors I j ∘ e) =
      ∑ J : Finset (Fin k), if J.map e.toEmbedding = I then f (axesMonomial J) else 0 := by
  unfold evaluateDifferentialForm
  rw [axes_powerset, Finset.sum_image axesMonomial_inj.injOn]
  refine Finset.sum_congr rfl fun J _ => ?_
  split
  · rename_i h
    have hj : J.card = I.card := (Finset.card_map (f := axisIndex _) (s := J)).symm.trans h
    simp only [axes_order, cutCoordinates_axis, Function.comp_apply]
    rw [inclusion_minor e I J hj]
    split <;> simp
  · rename_i h
    have hn : J.map e.toEmbedding ≠ I := by
      intro hi
      apply h
      rw [← hi,axesMonomial,Finset.card_map,Finset.card_map]
    rw [ite_eq_right hn]

theorem evaluate_axisVectors_id (I : Finset (Fin n)) (f : Gr ℝ) :
    evaluateDifferentialForm f (axisVectors I) = f (axesMonomial I) := by
  have h := evaluate_axisVectors (Chart.identityEmbedding n) I f
  have he : (Chart.identityEmbedding n).toEmbedding = Function.Embedding.refl _ := rfl
  rw [he] at h
  simp only [Finset.map_refl, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  exact h

def basisMonomial (I : Finset (Fin n)) : Gr ℝ :=
  ⟨fun J => if J = axesMonomial I then 1 else 0⟩

theorem test_chart_expansion [Group G] (f : TestForm G) (c : Chart G n) (hc : Chart.Regular c.cuts) :
    f.charts n c.labels (cutCoordinates c.cuts) =
    ∑ J : Finset (Fin c.path.jumps.card),
      (RowIndex.ofPath c.path J).eval f.charts •
        basisMonomial (J.map (c.survivor hc).toEmbedding) := by
  ext K
  by_cases hK : K ⊆ chartAxes n
  · have hk := Finset.mem_powerset.mpr hK
    rw [axes_powerset] at hk
    obtain ⟨I,_,rfl⟩ := Finset.mem_image.mp hk
    rw [← evaluate_axisVectors_id, Chart.reduce_differential f c hc, evaluate_axisVectors,
      Gr.sum_apply]
    refine Finset.sum_congr rfl fun J _ => ?_
    simp only [Gr.smul_apply, basisMonomial, axesMonomial_inj.eq_iff,
      smul_eq_mul, eq_comm (a := I)]
    split
    · rw [mul_one]
      rfl
    · rw [mul_zero]
  · rw [f.finiteAxes _ _ _ _ hK, Gr.sum_apply]
    symm
    apply Finset.sum_eq_zero
    intro J _
    have hn : K ≠ axesMonomial (J.map (c.survivor hc).toEmbedding) := by
      intro he
      apply hK
      rw [← Finset.mem_powerset,axes_powerset,he]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
    simp [basisMonomial,hn]

end Novikov.PathCalculus
