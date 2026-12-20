module

public import Novikov.RowIndex

@[expose] public section

noncomputable section

namespace Novikov.Sampling

open Set MeasureTheory Matrix
open Novikov.PathCalculus

variable {G : Type*} [Group G] [Countable G]

def differentialProduct {k : ℕ} (a : Fin k → G × RationalTestInterval)
    (i : RowIndex G) : ℝ := by
  classical
  exact if h : i.1.2.2.card = k then
    (Matrix.of fun r s : Fin k =>
      cutDifferential i.chart.labels (a r).1 (a r).2 i.chart.cuts
        (i.1.2.2.orderEmbOfFin h s)).det else 0

omit [Group G] [Countable G] in
theorem differentialProduct_measurable {k : ℕ} (a : Fin k → G × RationalTestInterval) :
    Measurable (differentialProduct a) := by
  classical
  apply measurable_of_sigma
  intro K
  by_cases h : K.2.2.card = k
  · simp only [differentialProduct, h, dite_true]
    apply Continuous.measurable
    simp only [Matrix.det_apply]
    apply continuous_finsetSum
    intro σ _
    apply Continuous.const_smul
    apply continuous_finsetProd
    intro s _
    exact (cutDifferential_continuous K.2.1.val (a (σ s)).1 (a (σ s)).2
      (K.2.2.orderEmbOfFin h s)).comp continuous_subtype_val
  · simp only [differentialProduct, h, dite_false]
    exact measurable_const

abbrev SelectorIndex (G : Type*) :=
  Σ K : RowLabel G, Fin K.1 → RationalTestInterval

def selectorTests (j : SelectorIndex G) :
    Fin j.1.2.2.card → G × RationalTestInterval :=
  fun r => (j.1.2.1.val (j.1.2.2.orderEmbOfFin rfl r).castSucc,
    j.2 (j.1.2.2.orderEmbOfFin rfl r))

def selectorCuts (j : SelectorIndex G) : Set (OpenCuts j.1.1) :=
  {v | (∀ i, cutDifferential j.1.2.1.val (j.1.2.1.val i.castSucc) (j.2 i) v.val i ≠ 0) ∧
    ∀ i k, i ≠ k →
      cutDifferential j.1.2.1.val (j.1.2.1.val i.castSucc) (j.2 i) v.val k = 0}

omit [Group G] [Countable G] in
theorem selectorCuts_measurable (j : SelectorIndex G) : MeasurableSet (selectorCuts j) := by
  change MeasurableSet {v : OpenCuts j.1.1 | _}
  have h : selectorCuts j = (⋂ i : Fin j.1.1,
        {v | cutDifferential j.1.2.1.val (j.1.2.1.val i.castSucc) (j.2 i) v.val i ≠ 0}) ∩
      ⋂ i : Fin j.1.1, ⋂ k : Fin j.1.1, ⋂ _ : i ≠ k,
        {v | cutDifferential j.1.2.1.val (j.1.2.1.val i.castSucc) (j.2 i) v.val k = 0} := by
    ext v
    simp [selectorCuts]
  rw [show {v : OpenCuts j.1.1 | _} = selectorCuts j from rfl, h]
  apply MeasurableSet.inter
  · apply MeasurableSet.iInter
    intro i
    exact ((cutDifferential_continuous _ _ _ i).comp continuous_subtype_val).measurable
      (measurableSet_singleton (0:ℝ)).compl
  · apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro k
    apply MeasurableSet.iInter
    intro _
    exact ((cutDifferential_continuous _ _ _ k).comp continuous_subtype_val).measurable
      (measurableSet_singleton (0:ℝ))

def selectorPaths (j : SelectorIndex G) : Set (Path G) :=
  (fun v => (labelChart j.1.2.1 v).path) '' selectorCuts j

theorem selectorPaths_measurable (j : SelectorIndex G) : MeasurableSet (selectorPaths j) :=
  (selectorCuts_measurable j).image_of_measurable_injOn (labelChart_path_measurable _)
    (labelChart_path_injective _).injOn

omit [Group G] [Countable G] in
theorem selectorMonomial (j : SelectorIndex G) (i : RowIndex G)
    (hi : i.path ∈ selectorPaths j) :
    differentialProduct (selectorTests j) i ≠ 0 ↔
    i.monomial = j.1.2.2.map (axisIndex j.1.1) := by
  classical
  obtain ⟨v,hv,hpath⟩ := hi
  let i' : RowIndex G := ⟨j.1,v⟩
  have hp : i'.path = i.path := hpath
  have hn := i'.card_jumps.symm.trans ((congrArg (fun p : Path G => p.jumps.card) hp).trans i.card_jumps)
  rcases j with ⟨⟨n,l,I⟩,ab⟩
  rcases i with ⟨⟨m,l',J⟩,w⟩
  change n=m at hn
  subst m
  have he := (labelChart_reduced l v).unique (labelChart_reduced l' w) hpath
  have hl : l = l' := Subtype.ext (congrArg Chart.labels he)
  have hw : v = w := Subtype.ext (congrArg Chart.cuts he)
  subst l' w
  let A : Matrix (Fin n) (Fin n) ℝ := fun r s =>
    cutDifferential l.val (l.val r.castSucc) (ab r) v.val s
  have H := wedgeMinor_selector A I J hv.1 hv.2
  have hD : differentialProduct (selectorTests (⟨⟨n,l,I⟩,ab⟩ : SelectorIndex G))
      (⟨⟨n,l,J⟩,v⟩ : RowIndex G) = wedgeMinor A I J := rfl
  rw [hD,H]
  exact ⟨fun h => by subst J; rfl, fun he => Finset.map_injective (axisIndex n) he⟩

omit [Group G] [Countable G] in
theorem exists_selector (i : RowIndex G) :
    ∃ j : SelectorIndex G, i.path ∈ selectorPaths j ∧
      differentialProduct (selectorTests j) i ≠ 0 := by
  obtain ⟨ab,U,hU,hi,h⟩ := exists_differential_selector_neighborhood i.chart.labels i.reduced.2
    i.chart.cuts i.reduced.1.1.injective i.reduced.1.2
  let j : SelectorIndex G := ⟨i.1,ab⟩
  have hv : i.2 ∈ selectorCuts j :=
    ⟨fun r => (h _ hi r r).1 rfl,fun r s hne => (h _ hi r s).2 hne⟩
  have hp : i.path ∈ selectorPaths j := ⟨i.2,hv,rfl⟩
  exact ⟨j,hp,(selectorMonomial j i hp).2 rfl⟩

omit [Group G] [Countable G] in
theorem cutDifferential_norm_le_one {n : ℕ} (labels : Fin (n+1) → G)
    (g : G) (ab : RationalTestInterval) (v : Fin n → ℝ) (j : Fin n) :
    ‖cutDifferential labels g ab v j‖ ≤ 1 := by
  classical
  unfold cutDifferential
  rw [norm_mul, Real.norm_eq_abs,
    abs_of_nonneg (smoothIntervalBump_nonneg _ _ _)]
  by_cases h : labels j.castSucc = g <;> by_cases h' : labels j.succ = g <;>
    simp [h,h',smoothIntervalBump_le_one]

omit [Group G] [Countable G] in
theorem differentialProduct_bound {k : ℕ} (a : Fin k → G × RationalTestInterval) (i : RowIndex G) :
    ‖differentialProduct a i‖ ≤ Fintype.card (Equiv.Perm (Fin k)) := by
  classical
  unfold differentialProduct
  split_ifs with h
  · rw [Matrix.det_apply]
    refine (norm_sum_le _ _).trans ?_
    have hcard : (∑ _ : Equiv.Perm (Fin k), (1:ℝ)) = Fintype.card (Equiv.Perm (Fin k)) := by simp
    rw [← hcard]
    apply Finset.sum_le_sum
    intro σ _
    have h1 : ‖∏ j : Fin k, Matrix.of (fun r s : Fin k =>
        cutDifferential i.chart.labels (a r).1 (a r).2 i.chart.cuts
          (i.1.2.2.orderEmbOfFin h s)) (σ j) j‖ ≤ 1 := by
      refine (Finset.norm_prod_le _ _).trans ?_
      calc
        _ ≤ ∏ _ : Fin k, (1:ℝ) := Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ =>
          cutDifferential_norm_le_one _ _ _ _ _)
        _ = 1 := by simp
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hσ | hσ
    · simpa [hσ] using h1
    · simpa [hσ] using h1
  · simp

def selectorPairDensity (j : SelectorIndex G × SelectorIndex G)
    (i : RowIndex G × RowIndex G) : ℝ :=
  differentialProduct (selectorTests j.1) i.1 * differentialProduct (selectorTests j.2) i.2

def selectorPairPaths (j : SelectorIndex G × SelectorIndex G) : Set (Path G × Path G) :=
  selectorPaths j.1 ×ˢ selectorPaths j.2

def rowPairPaths (i : RowIndex G × RowIndex G) : Path G × Path G :=
  (i.1.path,i.2.path)

omit [Group G] [Countable G] in
theorem rowPairPaths_measurable : Measurable (rowPairPaths (G := G)) :=
  (RowIndex.measurable_path.comp measurable_fst).prodMk (RowIndex.measurable_path.comp measurable_snd)

omit [Group G] [Countable G] in
theorem selectorPairDensity_measurable (j : SelectorIndex G × SelectorIndex G) :
    Measurable (selectorPairDensity j) :=
  ((differentialProduct_measurable _).comp measurable_fst).mul
    ((differentialProduct_measurable _).comp measurable_snd)

theorem selectorPairPaths_measurable (j : SelectorIndex G × SelectorIndex G) :
    MeasurableSet (selectorPairPaths j) :=
  (selectorPaths_measurable _).prod (selectorPaths_measurable _)

omit [Group G] [Countable G] in
theorem selectorPair_monomial (j : SelectorIndex G × SelectorIndex G)
    (i : RowIndex G × RowIndex G)
    (hi : rowPairPaths i ∈ selectorPairPaths j)
    (hη : selectorPairDensity j i ≠ 0) :
    i.1.monomial = j.1.1.2.2.map (axisIndex j.1.1.1) ∧
      i.2.monomial = j.2.1.2.2.map (axisIndex j.2.1.1) := by
  have hh := mul_ne_zero_iff.mp hη
  exact ⟨(selectorMonomial _ _ hi.1).mp hh.1,(selectorMonomial _ _ hi.2).mp hh.2⟩

theorem selectorPair_embedding (j : SelectorIndex G × SelectorIndex G) :
    MeasurableEmbedding
      (fun x : {x // x ∈ rowPairPaths ⁻¹' selectorPairPaths j ∩
        {x | selectorPairDensity j x ≠ 0}} => rowPairPaths x.val) := by
  let S := rowPairPaths ⁻¹' selectorPairPaths j ∩ {x | selectorPairDensity j x ≠ 0}
  have hS : MeasurableSet S :=
    (rowPairPaths_measurable (selectorPairPaths_measurable j)).inter
      (selectorPairDensity_measurable j (measurableSet_singleton 0).compl)
  let e : RowIndex G × RowIndex G → (Path G × Finset ℤ) × (Path G × Finset ℤ) :=
    Prod.map (fun i => (i.path,i.monomial)) (fun i => (i.path,i.monomial))
  have he : MeasurableEmbedding e := RowIndex.embedding.prodMap RowIndex.embedding
  let a := j.1.1.2.2.map (axisIndex j.1.1.1)
  let b := j.2.1.2.2.map (axisIndex j.2.1.1)
  let f : Path G × Path G → (Path G × Finset ℤ) × (Path G × Finset ℤ) :=
    fun p => ((p.1,a),(p.2,b))
  have hf : Measurable f := (measurable_fst.prodMk measurable_const).prodMk
    (measurable_snd.prodMk measurable_const)
  have hfe (x : S) : f (rowPairPaths x.val) = e x.val := by
    have hx := selectorPair_monomial j x.val x.property.1 x.property.2
    simp [f,e,Prod.map,rowPairPaths,a,b,hx.1,hx.2]
  refine ⟨?_,rowPairPaths_measurable.comp measurable_subtype_coe,?_⟩
  · intro x y h
    exact Subtype.ext (he.injective ((hfe x).symm.trans ((congrArg f h).trans (hfe y))))
  · intro U hU
    have hM : MeasurableSet (e '' (Subtype.val '' U)) :=
      he.measurableSet_image' ((MeasurableEmbedding.subtype_coe hS).measurableSet_image' hU)
    have eq : (fun x : S => rowPairPaths x.val) '' U =
        f ⁻¹' (e '' (Subtype.val '' U)) := by
      ext p
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x.val,⟨x,hx,rfl⟩,(hfe x).symm⟩
      · rintro ⟨_,⟨x,hx,rfl⟩,hxp⟩
        refine ⟨x,hx,?_⟩
        have hh := (hfe x).trans hxp
        exact Prod.ext (congrArg (fun z => z.1.1) hh) (congrArg (fun z => z.2.1) hh)
    rw [eq]
    exact hf hM

omit [Group G] [Countable G] in
theorem selectorPair_cover :
    (⋃ j : SelectorIndex G × SelectorIndex G, rowPairPaths ⁻¹' selectorPairPaths j ∩
      {x | selectorPairDensity j x ≠ 0}) = univ := by
  apply eq_univ_of_forall
  intro x
  obtain ⟨j,hj,hj'⟩ := exists_selector x.1
  obtain ⟨k,hk,hk'⟩ := exists_selector x.2
  exact mem_iUnion.mpr ⟨(j,k),⟨hj,hk⟩,mul_ne_zero hj' hk'⟩

end Novikov.Sampling

namespace Novikov

open Set MeasureTheory MeasureTheory.VectorMeasure Sampling
open scoped VectorMeasure
open Novikov.PathCalculus

theorem separation_of_differential_polynomials
    {G D : Type*} [Group G] [Countable G] [NormedAddCommGroup D] [NormedSpace ℝ D]
    [CompleteSpace D] (μ ν : VectorMeasure (RowIndex G × RowIndex G) D)
    [IsFiniteMeasure μ.variation] [IsFiniteMeasure ν.variation]
    (htests : ∀ (k l : ℕ) (a : Fin k → G × RationalTestInterval)
      (b : Fin l → G × RationalTestInterval)
      (L : D →L[ℝ] ℝ) (f : BoundedContinuousFunction (CylinderCoordinates (PathTestIndex G ⊕ PathTestIndex G)) ℝ),
      f ∈ cylinderPolynomials (PathTestIndex G ⊕ PathTestIndex G) →
      ∫ᵛ x, f x ∂<•((((differentialMeasure (μ-ν)
        (fun i => differentialProduct a i.1 * differentialProduct b i.2)).map rowPairPaths).map
          pathPairCoordinates).mapRange (L : D →+ ℝ) L.continuous) = 0) :
    μ = ν := by
  have : IsFiniteMeasure (μ-ν).variation :=
    isFiniteMeasure_of_le _ variation_sub_le
  apply separation_on_paths rowPairPaths rowPairPaths_measurable selectorPairDensity selectorPairPaths
    selectorPairDensity_measurable selectorPairPaths_measurable selectorPair_embedding selectorPair_cover μ ν
  · intro j
    apply Integrable.of_bound (selectorPairDensity_measurable j).aestronglyMeasurable
      ((Fintype.card (Equiv.Perm (Fin j.1.1.2.2.card)) : ℝ) *
        Fintype.card (Equiv.Perm (Fin j.2.1.2.2.card)))
    exact ae_of_all _ (fun i => by
      rw [selectorPairDensity,norm_mul]
      exact mul_le_mul (differentialProduct_bound _ _) (differentialProduct_bound _ _)
        (norm_nonneg _) (by positivity))
  · intro j L f hf
    exact htests _ _ (selectorTests j.1) (selectorTests j.2) L f hf

end Novikov


end
