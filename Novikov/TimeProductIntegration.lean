module

public import Novikov.TimeIntegration
public import Novikov.WordIntegralSeries

@[expose] public section

noncomputable section

namespace Novikov.IntegratedWords

open MeasureTheory Set

variable (m n : ℕ)

def splitTimesEquiv : Times (m+n) ≃ᵐ Times m × Times n :=
  (MeasurableEquiv.piCongrLeft (fun _ : Fin (m+n) => ℝ) (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m+n))).symm.trans
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => ℝ))

@[simp] theorem splitTimesEquiv_apply (u : Times (m+n)) : splitTimesEquiv m n u = (frontTimes u,backTimes u) := by
  rfl

theorem splitTimesEquiv_measurePreserving : MeasurePreserving (splitTimesEquiv m n)
    (volume.restrict (orthant (m+n))) ((volume.restrict (orthant m)).prod (volume.restrict (orthant n))) := by
  rw [orthant_measure,orthant_measure,orthant_measure]
  exact (measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin n => (volume : Measure ℝ).restrict (Ici 0))).comp
    ((measurePreserving_piCongrLeft (fun _ : Fin (m+n) => (volume : Measure ℝ).restrict (Ici 0))
      (finSumFinEquiv : Fin m ⊕ Fin n ≃ Fin (m+n))).symm _)

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

omit [CompleteSpace D] in
theorem integral_splitTimes (f : Times m × Times n → D)
    (hf : Integrable f ((volume.restrict (orthant m)).prod (volume.restrict (orthant n)))) :
    (∫ u in orthant (m+n), f (frontTimes u,backTimes u)) =
      ∫ x in orthant m, ∫ y in orthant n, f (x,y) := by
  change (∫ u in orthant (m+n), f (splitTimesEquiv m n u)) = _
  rw [(splitTimesEquiv_measurePreserving m n).integral_comp' f,integral_prod f hf]

end Novikov.IntegratedWords

namespace Novikov.PathCalculus

open MeasureTheory Set IntegratedWords Function
open scoped ENNReal

variable {G : Type*} [Countable G] {l r : RawSeries}

def wordFiberMeasure (i : WordIndex G l) : Measure (WordPoint G l) :=
  (volume.restrict (orthant i.1)).map (Sigma.mk (β:=fun j : WordIndex G l => Times j.1) i)

instance wordFiberMeasure_sigmaFinite (i : WordIndex G l) : SigmaFinite (wordFiberMeasure i) :=
  (sigma_mk_embedding i).sigmaFinite_map

def wordPairFiberEmbedding (p : WordIndex G l × WordIndex G r) :
    Times p.1.1 × Times p.2.1 → WordPoint G l × WordPoint G r :=
  fun t => (⟨p.1,t.1⟩,⟨p.2,t.2⟩)

omit [Countable G] in
theorem wordPairFiberEmbedding_measurableEmbedding (p : WordIndex G l × WordIndex G r) :
    MeasurableEmbedding (wordPairFiberEmbedding p) :=
  (sigma_mk_embedding (U:=fun j : WordIndex G l => Times j.1) p.1).prodMap
    (sigma_mk_embedding (U:=fun j : WordIndex G r => Times j.1) p.2)

theorem wordMeasure_prod_eq :
    (wordMeasure G l).prod (wordMeasure G r) = Measure.sum (fun p : WordIndex G l × WordIndex G r =>
      ((volume.restrict (orthant p.1.1)).prod (volume.restrict (orthant p.2.1))).map (wordPairFiberEmbedding p)) := by
  change (Measure.sum (wordFiberMeasure (l:=l) (G:=G))).prod (Measure.sum (wordFiberMeasure (l:=r) (G:=G))) = _
  rw [Measure.prod_sum]
  congr 1
  funext p
  exact Measure.map_prod_map _ _ (sigma_mk_embedding (U:=fun j : WordIndex G l => Times j.1) p.1).measurable
    (sigma_mk_embedding (U:=fun j : WordIndex G r => Times j.1) p.2).measurable

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]
    {f : WordPoint G l × WordPoint G r → D}

omit [CompleteSpace D] in
theorem integral_wordMeasure_prod (hf : Integrable f ((wordMeasure G l).prod (wordMeasure G r))) :
    ∫ z, f z ∂((wordMeasure G l).prod (wordMeasure G r)) =
      ∑' p : WordIndex G l × WordIndex G r,
        ∫ t, f (⟨p.1,t.1⟩,⟨p.2,t.2⟩) ∂((volume.restrict (orthant p.1.1)).prod (volume.restrict (orthant p.2.1))) := by
  rw [wordMeasure_prod_eq] at hf ⊢
  rw [integral_sum_measure hf]
  apply tsum_congr
  intro p
  exact (wordPairFiberEmbedding_measurableEmbedding p).integral_map f

omit [NormedSpace ℝ D] [CompleteSpace D] in
theorem integrable_wordMeasure_prod_fiber (hf : Integrable f ((wordMeasure G l).prod (wordMeasure G r)))
    (p : WordIndex G l × WordIndex G r) :
    Integrable (fun t : Times p.1.1 × Times p.2.1 => f (⟨p.1,t.1⟩,⟨p.2,t.2⟩))
      ((volume.restrict (orthant p.1.1)).prod (volume.restrict (orthant p.2.1))) := by
  rw [wordMeasure_prod_eq] at hf
  exact (wordPairFiberEmbedding_measurableEmbedding p).integrable_map_iff.mp (hf.mono_measure (Measure.le_sum (fun p : WordIndex G l × WordIndex G r =>
    ((volume.restrict (orthant p.1.1)).prod (volume.restrict (orthant p.2.1))).map (wordPairFiberEmbedding p)) p))

omit [NormedSpace ℝ D] [CompleteSpace D] in
theorem summable_wordMeasure_prod_integral_norm (hf : Integrable f ((wordMeasure G l).prod (wordMeasure G r))) :
    Summable (fun p : WordIndex G l × WordIndex G r =>
      ∫ t : Times p.1.1 × Times p.2.1, ‖f (⟨p.1,t.1⟩,⟨p.2,t.2⟩)‖ ∂
        ((volume.restrict (orthant p.1.1)).prod (volume.restrict (orthant p.2.1)))) := by
  rw [wordMeasure_prod_eq] at hf
  convert hf.summable_integral using 1
  funext p
  exact ((wordPairFiberEmbedding_measurableEmbedding p).integral_map (fun x : WordPoint G l × WordPoint G r => ‖f x‖)).symm

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open MeasureTheory Set IntegratedWords Function

variable {G : Type*} [Countable G] {l r : RawSeries}

theorem ae_wordMeasure_prod_iff {P : WordPoint G l × WordPoint G r → Prop} :
    (∀ᵐ x ∂(wordMeasure G l).prod (wordMeasure G r), P x) ↔
      ∀ p : WordIndex G l × WordIndex G r, ∀ᵐ u ∂((volume.restrict (orthant p.1.1)).prod (volume.restrict (orthant p.2.1))),
        P (⟨p.1,u.1⟩,⟨p.2,u.2⟩) := by
  rw [wordMeasure_prod_eq,Measure.ae_sum_iff]
  exact forall_congr' fun p => (wordPairFiberEmbedding_measurableEmbedding p).ae_map_iff

theorem aestronglyMeasurable_wordMeasure_prod_iff {D : Type*} [TopologicalSpace D] [TopologicalSpace.PseudoMetrizableSpace D]
    {f : WordPoint G l × WordPoint G r → D} :
    AEStronglyMeasurable f ((wordMeasure G l).prod (wordMeasure G r)) ↔
      ∀ p : WordIndex G l × WordIndex G r, AEStronglyMeasurable (fun u : Times p.1.1 × Times p.2.1 => f (⟨p.1,u.1⟩,⟨p.2,u.2⟩))
        ((volume.restrict (orthant p.1.1)).prod (volume.restrict (orthant p.2.1))) := by
  rw [wordMeasure_prod_eq,aestronglyMeasurable_sum_measure_iff]
  exact forall_congr' fun p => (wordPairFiberEmbedding_measurableEmbedding p).aestronglyMeasurable_map_iff

instance wordMeasure_sfinite (G : Type*) [Countable G] (l : RawSeries) : SFinite (wordMeasure G l) := by
  change SFinite (Measure.sum (wordFiberMeasure (l:=l) (G:=G)))
  infer_instance

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open MeasureTheory Set IntegratedWords Function
open scoped Classical

variable {G : Type*} [Countable G] {l r : RawSeries}

abbrev ProductWordIndex (l r : RawSeries) :=
  Σ k : ℕ, Σ p : Finset.HasAntidiagonal.antidiagonal k, Fin (l p.val.1).length × Fin (r p.val.2).length

abbrev ProductWordGroups (p : ProductWordIndex l r) := (Fin (p.2.1.val.1+1)→G) × (Fin (p.2.1.val.2+1)→G)

abbrev ProductWordTimes (p : ProductWordIndex l r) := Times p.2.1.val.1 × Times p.2.1.val.2

def productWordFiber (G : Type*) (l r : RawSeries) : (Σ p : ProductWordIndex l r, ProductWordGroups (G:=G) p) ≃
    (WordIndex G l × WordIndex G r) where
  toFun z := (⟨z.1.2.1.val.1,z.1.2.2.1,z.2.1⟩,⟨z.1.2.1.val.2,z.1.2.2.2,z.2.2⟩)
  invFun z := ⟨⟨z.1.1+z.2.1,⟨(z.1.1,z.2.1),Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl⟩,(z.1.2.1,z.2.2.1)⟩,z.1.2.2,z.2.2.2⟩
  left_inv z := by
    rcases z with ⟨⟨k,⟨⟨m,n⟩,hmn⟩,j,j'⟩,g,h⟩
    obtain rfl := Finset.HasAntidiagonal.mem_antidiagonal.mp hmn
    rfl
  right_inv z := rfl

def productWordTimeMeasure (p : ProductWordIndex l r) : Measure (ProductWordTimes p) :=
  (volume.restrict (orthant p.2.1.val.1)).prod (volume.restrict (orthant p.2.1.val.2))

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D] [CompleteSpace D]

def productWordFiberValue (f : WordPoint G l × WordPoint G r → D) (p : ProductWordIndex l r)
    (g : ProductWordGroups (G:=G) p) (u : ProductWordTimes p) : D :=
  f (⟨(productWordFiber G l r ⟨p,g⟩).1,u.1⟩,⟨(productWordFiber G l r ⟨p,g⟩).2,u.2⟩)

def productWordFiberIntegral (f : WordPoint G l × WordPoint G r → D) (p : ProductWordIndex l r) : D :=
  ∫ u, ∑' g, productWordFiberValue f p g u ∂productWordTimeMeasure p

variable {f : WordPoint G l × WordPoint G r → D}

omit [NormedSpace ℝ D] [CompleteSpace D] in
theorem productWordFiberValue_integrable (hf : Integrable f ((wordMeasure G l).prod (wordMeasure G r)))
    (p : ProductWordIndex l r) (g : ProductWordGroups (G:=G) p) :
    Integrable (productWordFiberValue f p g) (productWordTimeMeasure p) :=
  integrable_wordMeasure_prod_fiber hf (productWordFiber G l r ⟨p,g⟩)

omit [NormedSpace ℝ D] [CompleteSpace D] in
theorem productWordFiber_norm_summable (hf : Integrable f ((wordMeasure G l).prod (wordMeasure G r))) :
    Summable (fun p : Σ a : ProductWordIndex l r, ProductWordGroups (G:=G) a =>
      ∫ u, ‖productWordFiberValue f p.1 p.2 u‖ ∂productWordTimeMeasure p.1) := by
  exact (productWordFiber G l r).summable_iff.mpr (summable_wordMeasure_prod_integral_norm hf)

omit [CompleteSpace D] in
theorem productWordFiberIntegral_eq (hf : Integrable f ((wordMeasure G l).prod (wordMeasure G r))) (p : ProductWordIndex l r) :
    productWordFiberIntegral f p = ∑' g, ∫ u, productWordFiberValue f p g u ∂productWordTimeMeasure p := by
  exact (integral_tsum_of_summable_integral_norm (productWordFiberValue_integrable hf p)
    ((productWordFiber_norm_summable hf).sigma_factor p)).symm

theorem productWordFiberIntegral_summable (hf : Integrable f ((wordMeasure G l).prod (wordMeasure G r))) :
    Summable (productWordFiberIntegral f) := by
  have hN := productWordFiber_norm_summable hf
  have hM : Summable (fun p : ProductWordIndex l r => ∑' g, ∫ u, ‖productWordFiberValue f p g u‖ ∂productWordTimeMeasure p) :=
    ((summable_sigma_of_nonneg (fun _ => integral_nonneg (fun _ => norm_nonneg _))).mp hN).2
  apply hM.of_norm_bounded
  intro p
  rw [productWordFiberIntegral_eq hf p]
  have hs := hN.sigma_factor p
  exact (norm_tsum_le_tsum_norm (hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_integral_le_integral_norm _))).trans
    ((hs.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_integral_le_integral_norm _)).tsum_le_tsum (fun _ => norm_integral_le_integral_norm _) hs)

theorem integral_wordMeasure_prod_grouped (hf : Integrable f ((wordMeasure G l).prod (wordMeasure G r))) :
    ∫ z, f z ∂((wordMeasure G l).prod (wordMeasure G r)) =
      ∑' k, ∑ p : Finset.HasAntidiagonal.antidiagonal k, ∑ j : Fin (l p.val.1).length, ∑ j' : Fin (r p.val.2).length,
        productWordFiberIntegral f ⟨k,p,j,j'⟩ := by
  have hN := productWordFiber_norm_summable hf
  have hI : Summable (fun p : Σ a : ProductWordIndex l r, ProductWordGroups (G:=G) a =>
    ∫ u, productWordFiberValue f p.1 p.2 u ∂productWordTimeMeasure p.1) :=
    hN.of_norm_bounded fun _ => norm_integral_le_integral_norm _
  rw [integral_wordMeasure_prod hf]
  change (∑' p, _) = _
  rw [← (productWordFiber G l r).tsum_eq]
  change (∑' p : Σ a : ProductWordIndex l r, ProductWordGroups (G:=G) a, ∫ u, productWordFiberValue f p.1 p.2 u ∂productWordTimeMeasure p.1) = _
  rw [hI.tsum_sigma]
  simp_rw [← productWordFiberIntegral_eq hf]
  have hB := productWordFiberIntegral_summable hf
  rw [hB.tsum_sigma]
  refine tsum_congr fun k => ?_
  rw [(hB.sigma_factor k).tsum_sigma,tsum_fintype]
  apply Finset.sum_congr rfl
  intro p _
  rw [tsum_fintype,Fintype.sum_prod_type]

end Novikov.PathCalculus

namespace Novikov.IntegratedWords

open MeasureTheory Set

theorem splitTimesEquiv_symm_front (m n : ℕ) (u : Times m×Times n) :
    frontTimes ((splitTimesEquiv m n).symm u) = u.1 := by
  exact congrArg Prod.fst (by simpa only [splitTimesEquiv_apply] using (splitTimesEquiv m n).apply_symm_apply u)

theorem splitTimesEquiv_symm_back (m n : ℕ) (u : Times m×Times n) :
    backTimes ((splitTimesEquiv m n).symm u) = u.2 := by
  exact congrArg Prod.snd (by simpa only [splitTimesEquiv_apply] using (splitTimesEquiv m n).apply_symm_apply u)

end Novikov.IntegratedWords
