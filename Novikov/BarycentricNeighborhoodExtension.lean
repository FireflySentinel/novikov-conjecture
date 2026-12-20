module

public import Novikov.BarycentricDualCells
public import Novikov.FiniteOrderRealization
public import Mathlib.Topology.TietzeExtension
public import Mathlib.Topology.Order.Lattice

@[expose] public section

noncomputable section

open Convexity Function Set Topology
open scoped Classical

namespace Novikov

section Retraction

variable {ι : Type*} [Preorder ι] [Fintype ι]

private def incomparableWeight (w : ι → ℝ) (ab : ι × ι) : ℝ :=
  if ab.1 ≤ ab.2 ∨ ab.2 ≤ ab.1 then 0 else max 0 (min (w ab.1) (w ab.2))

private def incomparableWeightSum (w : ι → ℝ) : ℝ := ∑ ab, incomparableWeight w ab

private def retractionWeight (w : ι → ℝ) (i : ι) : ℝ := max (w i - incomparableWeightSum w) 0

private def retractionWeightSum (w : ι → ℝ) : ℝ := ∑ i, retractionWeight w i

private def chainSimplexNeighborhood : Set (ι → ℝ) := {w | 0 < retractionWeightSum w}

private theorem continuous_incomparableWeightSum :
    Continuous (incomparableWeightSum (ι:=ι)) := by
  unfold incomparableWeightSum
  apply continuous_finsetSum
  intro ab _
  by_cases h : ab.1 ≤ ab.2 ∨ ab.2 ≤ ab.1
  · simpa [incomparableWeight, h] using
      (continuous_const : Continuous (fun _ : ι → ℝ => (0 : ℝ)))
  · simpa [incomparableWeight, h] using
      continuous_const.max ((continuous_apply ab.1).min (continuous_apply ab.2))

private theorem continuous_retractionWeight (i : ι) :
    Continuous (fun w : ι → ℝ => retractionWeight w i) :=
  ((continuous_apply i).sub continuous_incomparableWeightSum).max continuous_const

private theorem continuous_retractionWeightSum : Continuous (retractionWeightSum (ι:=ι)) :=
  continuous_finsetSum _ (fun i _ => continuous_retractionWeight i)

private theorem chainSimplexNeighborhood_isOpen : IsOpen (chainSimplexNeighborhood (ι:=ι)) :=
  isOpen_lt continuous_const continuous_retractionWeightSum

private theorem incomparableWeightSum_ge_min (w : ι → ℝ) {a b : ι}
    (hab : ¬ (a ≤ b ∨ b ≤ a)) : min (w a) (w b) ≤ incomparableWeightSum w := by
  have hsum : incomparableWeight w (a,b) ≤ incomparableWeightSum w :=
    Finset.single_le_sum (fun ab _ => by unfold incomparableWeight; split <;> positivity)
      (Finset.mem_univ (a,b))
  exact (le_max_right 0 (min (w a) (w b))).trans
    (by simpa [incomparableWeight, hab] using hsum)

private def retractionSimplex (w : chainSimplexNeighborhood (ι:=ι)) : StdSimplex ℝ ι where
  weights := Finsupp.equivFunOnFinite.symm (fun i => retractionWeight w.val i / retractionWeightSum w.val)
  nonneg i := by
    change 0 ≤ retractionWeight w.val i / retractionWeightSum w.val
    exact div_nonneg (le_max_right _ _) w.property.le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    change (∑ i, retractionWeight w.val i / retractionWeightSum w.val) = 1
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
    change retractionWeightSum w.val * (retractionWeightSum w.val)⁻¹ = 1
    exact mul_inv_cancel₀ w.property.ne'

private theorem retractionSimplex_chain (w : chainSimplexNeighborhood (ι:=ι)) (a b : ι)
    (ha : (retractionSimplex w).weights a ≠ 0) (hb : (retractionSimplex w).weights b ≠ 0) :
    a ≤ b ∨ b ≤ a := by
  have hpos (i : ι) (hi : (retractionSimplex w).weights i ≠ 0) : incomparableWeightSum w.val < w.val i := by
    by_contra h
    apply hi
    change max (w.val i - incomparableWeightSum w.val) 0 / retractionWeightSum w.val = 0
    rw [max_eq_right (sub_nonpos.mpr (le_of_not_gt h)), zero_div]
  by_contra hab
  exact (not_lt_of_ge (incomparableWeightSum_ge_min w.val hab)) (lt_min (hpos a ha) (hpos b hb))

private theorem retractionSimplex_continuous : Continuous (retractionSimplex (ι:=ι)) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous_iff]
  apply continuous_pi
  intro i
  change Continuous (fun w : chainSimplexNeighborhood (ι:=ι) =>
    retractionWeight w.val i / retractionWeightSum w.val)
  exact ((continuous_retractionWeight i).comp continuous_subtype_val).div
    (continuous_retractionWeightSum.comp continuous_subtype_val) (fun w => w.property.ne')

private theorem retractionWeight_eq_of_chain (s : StdSimplex ℝ ι)
    (h : ∀ a b, s.weights a ≠ 0 → s.weights b ≠ 0 → a ≤ b ∨ b ≤ a) (i : ι) :
    retractionWeight (⇑s.weights) i = s.weights i := by
  have hzero : incomparableWeightSum (⇑s.weights) = 0 := by
    apply Finset.sum_eq_zero
    intro ab _
    rcases ab with ⟨a,b⟩
    by_cases hc : a ≤ b ∨ b ≤ a
    · simp [incomparableWeight, hc]
    · have hz : s.weights a = 0 ∨ s.weights b = 0 := by
        by_cases ha : s.weights a = 0
        · exact Or.inl ha
        · exact Or.inr (by by_contra hb; exact hc (h a b ha hb))
      rcases hz with ha | hb
      · simp [incomparableWeight, hc, ha]
      · simp [incomparableWeight, hc, hb]
  simp only [retractionWeight, hzero, sub_zero, max_eq_left (s.weights_nonneg i)]

private theorem retractionWeightSum_eq_of_chain (s : StdSimplex ℝ ι)
    (h : ∀ a b, s.weights a ≠ 0 → s.weights b ≠ 0 → a ≤ b ∨ b ≤ a) :
    retractionWeightSum (⇑s.weights) = 1 := by
  unfold retractionWeightSum
  simp only [retractionWeight_eq_of_chain s h]
  exact s.total_of_fintype

private theorem retractionSimplex_eq_of_chain (s : StdSimplex ℝ ι)
    (h : ∀ a b, s.weights a ≠ 0 → s.weights b ≠ 0 → a ≤ b ∨ b ≤ a)
    (hw : (⇑s.weights) ∈ chainSimplexNeighborhood (ι:=ι)) : retractionSimplex ⟨⇑s.weights,hw⟩ = s := by
  ext i
  change retractionWeight (⇑s.weights) i / retractionWeightSum (⇑s.weights) = s.weights i
  rw [retractionWeight_eq_of_chain s h, retractionWeightSum_eq_of_chain s h, div_one]

end Retraction

theorem orderComplex_extend_of_closedEmbedding {ι X Y : Type*} [Preorder ι] [Finite ι]
    [TopologicalSpace X] [TopologicalSpace Y] [NormalSpace Y]
    (e : C(X,Y)) (he : IsClosedEmbedding e)
    (f : C(X,{s : StdSimplex ℝ ι | ∀ a b, s.weights a ≠ 0 → s.weights b ≠ 0 → a ≤ b ∨ b ≤ a})) :
    ∃ W : Set Y, IsOpen W ∧ ∃ himage : ∀ x, e x ∈ W,
      ∃ F : C(W,{s : StdSimplex ℝ ι | ∀ a b, s.weights a ≠ 0 → s.weights b ≠ 0 → a ≤ b ∨ b ≤ a}),
        ∀ x, F ⟨e x,himage x⟩ = f x := by
  let := Fintype.ofFinite ι
  let g : C(X, ι → ℝ) := ⟨fun x i => (f x).val.weights i,
    continuous_pi fun i => (StdSimplex.continuous_weights_apply ℝ i).comp
      (continuous_subtype_val.comp f.continuous)⟩
  obtain ⟨G,hG⟩ := g.exists_extension' he
  let W := G ⁻¹' chainSimplexNeighborhood (ι:=ι)
  have himage (x : X) : e x ∈ W := by
    change G (e x) ∈ chainSimplexNeighborhood
    rw [show G (e x) = g x from congrFun hG x]
    change 0 < retractionWeightSum (⇑(f x).val.weights)
    rw [retractionWeightSum_eq_of_chain (f x).val (f x).property]
    exact zero_lt_one
  let lift (y : W) : chainSimplexNeighborhood (ι:=ι) := ⟨G y.val,y.property⟩
  have hlift : Continuous lift := (G.continuous.comp continuous_subtype_val).subtype_mk _
  refine ⟨W, chainSimplexNeighborhood_isOpen.preimage G.continuous, himage,
    ⟨fun y => ⟨retractionSimplex (lift y),retractionSimplex_chain (lift y)⟩,
      (retractionSimplex_continuous.comp hlift).subtype_mk _⟩, ?_⟩
  intro x
  apply Subtype.ext
  have hl : (lift ⟨e x,himage x⟩).val = ⇑(f x).val.weights := congrFun hG x
  have heq : lift ⟨e x,himage x⟩ =
      ⟨⇑(f x).val.weights, hl ▸ (lift ⟨e x,himage x⟩).property⟩ := Subtype.ext hl
  change retractionSimplex (lift ⟨e x,himage x⟩) = (f x).val
  rw [heq]
  exact retractionSimplex_eq_of_chain (f x).val (f x).property _

theorem barycentricRealization_extend_of_closedEmbedding {V X Y : Type*} [Finite V]
    [TopologicalSpace X] [TopologicalSpace Y] [NormalSpace Y]
    (K : PreAbstractSimplicialComplex V) (e : C(X,Y)) (he : IsClosedEmbedding e)
    (f : C(X,barycentricRealization K)) :
    ∃ W : Set Y, IsOpen W ∧ ∃ himage : ∀ x, e x ∈ W,
      ∃ F : C(W,barycentricRealization K), ∀ x, F ⟨e x,himage x⟩ = f x := by
  let := simplicialFace_finite K
  exact orderComplex_extend_of_closedEmbedding e he f

theorem orderChainWeightSpace_extend_of_closedEmbedding {P X Y : Type*} [PartialOrder P] [Finite P]
    [TopologicalSpace X] [TopologicalSpace Y] [NormalSpace Y]
    (e : C(X,Y)) (he : IsClosedEmbedding e) (f : C(X,orderChainWeightSpace P)) :
    ∃ W : Set Y, IsOpen W ∧ ∃ himage : ∀ x, e x ∈ W,
      ∃ F : C(W,orderChainWeightSpace P), ∀ x, F ⟨e x,himage x⟩ = f x := by
  have hs : {s : StdSimplex ℝ P | ∀ a b, s.weights a ≠ 0 → s.weights b ≠ 0 → a ≤ b ∨ b ≤ a} =
      orderChainWeightSpace P := by
    ext s
    constructor
    · intro h a ha b hb
      exact h a b (Finsupp.mem_support_iff.mp ha) (Finsupp.mem_support_iff.mp hb)
    · intro h a b ha hb
      exact h a (Finsupp.mem_support_iff.mpr ha) b (Finsupp.mem_support_iff.mpr hb)
  let h := Homeomorph.setCongr hs
  obtain ⟨W,hW,himage,F,hF⟩ :=
    orderComplex_extend_of_closedEmbedding e he ⟨fun x => h.symm (f x),h.symm.continuous.comp f.continuous⟩
  refine ⟨W,hW,himage,⟨fun y => h (F y),h.continuous.comp F.continuous⟩,?_⟩
  intro x
  change h (F ⟨e x,himage x⟩) = f x
  exact (congrArg h (hF x)).trans (h.apply_symm_apply (f x))

end Novikov
