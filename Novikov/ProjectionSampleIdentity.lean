module

public import Novikov.ProjectionWeightedProduct
public import Novikov.SamplingProjection

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut IntegratedWords MeasureTheory Sampling Set Function
open scoped Matrix Matrix.Norms.Operator Classical ENNReal Novikov.Cut

section Probe

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

local instance projectionProbeRealAlgebra : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

private def projectionOperatorProbe (R : RegularPathConnection G) (τ : Icc (0:ℝ) 1)
    (α : IsometricAction ℂ G A) (p : CrossedProduct α) (x y : ChartTestValue G) (g : G) :
    OperatorAlgebra R τ α p →ₗ[ℝ] A where
  toFun a := a.1 x y g
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end Probe

variable {G A : Type*} [Group G] [Countable G] [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A} {d : Type} [Fintype d] [DecidableEq d]
    {p : Matrix d d (CutAlgebra α)} {W : ProjectionWeightedProduct}
    (H : ProjectionWeightedRepresentation (wordAction α d) (coefficientLift α d p) W)
    (R : RegularPathConnection G) (v : ProjectionPathTime)

local notation "τ" => projectionConnectionTime v
local notation "C₀" => R.connection (projectionConnectionTime v)
local notation "A₀" => wordAction α d
local notation "p₀" => coefficientLift α d p

include H in
theorem ProjectionWeightedRepresentation.scalarIdentity_row
    (hc : ∀ t,TestMulCongruence R t A₀ p₀) (hs : ∀ t,TestStarCongruence R t A₀ p₀)
    (hp : p₀*p₀=p₀) (i j : Fin 4) (g : ParityIndex) (x y : ChartTestValue G) (q : G) :
    (∑ k : Fin 4, ∑ a : Fin (W.terms i k).length, ∑ b : Fin (W.terms k j).length,
      if (W.terms i k)[a].1 * (W.terms k j)[b].1 = g then
        ((W.terms i k)[a].2.1 v * (W.terms k j)[b].2.1 v) • evaluateSeries C₀ A₀ p₀ (W.product i k j a b).1 x y q
      else 0) = (1-(if i=3 then 1 else 0)-(if j=3 then 1 else 0):ℝ) •
        (∑ a : Fin (W.terms i j).length, if (W.terms i j)[a].1=g then
          (W.terms i j)[a].2.1 v • evaluateSeries C₀ A₀ p₀ (W.terms i j)[a].2.2.1 x y q else 0) := by
  let φ := projectionOperatorProbe R τ A₀ p₀ x y q
  have he := congrArg (fun a => φ a) (H.projectionIdentity_scalarCoeff R hc hs hp v i j g)
  have hite (P : Prop) [Decidable P] (a b : OperatorAlgebra R τ A₀ p₀) :
      φ (if P then a else b) = if P then φ a else φ b := by
    by_cases h : P <;> simp [h]
  have heval (a : AdmissibleSeries) : φ (ofSeries R τ A₀ p₀ a) = evaluateSeries C₀ A₀ p₀ a.1 x y q := rfl
  simp only [_root_.map_sum,_root_.map_smul,_root_.map_zero,hite,heval] at he
  exact he

variable {N : ℕ} (s : PositionField G N) (r : ℝ) (dG : G → G → ℝ) (κ ζ : ℝ) (n : ℕ)
    {X : Type*} [Fintype X] [DecidableEq X] (cells : X → Set (RowIndex G)) (pt : X → RowIndex G)

local notation "wt" => RowIndex.weight κ ζ n (pathVariation dG)
local notation "S" => seriesSample C₀ wt s cells pt p
local notation "M" => TransferMatrix α X d

private theorem sum_negScale_if {I B : Type*} [Fintype I] [AddCommGroup B] [Module ℝ B]
    (q : I → Prop) [∀ i, Decidable (q i)] (θ : ℝ) (a : I → ℝ) (b : I → B) :
    (∑ i, (if q i then -(θ*a i) else 0) • b i) = -(θ • ∑ i, if q i then a i • b i else 0) := by
  rw [Finset.smul_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : q i <;> simp [h,neg_smul,mul_smul]

include H in
theorem ProjectionWeightedRepresentation.scalarIdentity_sample
    (hc : ∀ t,TestMulCongruence R t A₀ p₀) (hs : ∀ t,TestStarCongruence R t A₀ p₀)
    (hp : p₀*p₀=p₀) (hcell : ∀ j, MeasurableSet (cells j)) (hdis : Pairwise (Disjoint on cells))
    (hw : ∀ t,1≤wt t)
    (hentry : ∀ i j (a : Fin (W.terms i j).length),
      absoluteSum C₀ wt p s r none (W.terms i j)[a].2.2.1 ≠ ∞)
    (hprod : ∀ i k j a b, absoluteSum C₀ wt p s r none (W.product i k j a b).1 ≠ ∞)
    (i j : Fin 4) (g : ParityIndex) :
    (∑ k : Fin 4, ∑ a : Fin (W.terms i k).length, ∑ b : Fin (W.terms k j).length,
      if (W.terms i k)[a].1*(W.terms k j)[b].1=g then
        ((W.terms i k)[a].2.1 v * (W.terms k j)[b].2.1 v) • S (W.product i k j a b).1 else 0) =
      (1-(if i=3 then 1 else 0)-(if j=3 then 1 else 0):ℝ) •
        (∑ a : Fin (W.terms i j).length, if (W.terms i j)[a].1=g then
          (W.terms i j)[a].2.1 v • S (W.terms i j)[a].2.2.1 else 0) := by
  let K := Σ k : Fin 4, Fin (W.terms i k).length × Fin (W.terms k j).length
  let L := Fin (W.terms i j).length
  let q (x : K ⊕ L) : AdmissibleSeries := match x with
    | .inl ⟨k,a,b⟩ => W.product i k j a b
    | .inr a => (W.terms i j)[a].2.2
  let θ : ℝ := 1-(if i=3 then 1 else 0)-(if j=3 then 1 else 0)
  let a (x : K ⊕ L) : ℝ := match x with
    | .inl ⟨k,a,b⟩ => if (W.terms i k)[a].1*(W.terms k j)[b].1=g then
        (W.terms i k)[a].2.1 v*(W.terms k j)[b].2.1 v else 0
    | .inr a => if (W.terms i j)[a].1=g then -(θ*(W.terms i j)[a].2.1 v) else 0
  have hn : ∀ x m u, u∈(q x).1 m → NormalWord u.word := by
    rintro (⟨k,b,c⟩|b)
    · exact W.product_normal i k j b c
    · exact W.normal i j _ (List.getElem_mem _)
  have hh : ∀ x t, HasSideSupport (q x).1 t 2 := by
    rintro (⟨k,b,c⟩|b)
    · exact W.product_support i k j b c
    · exact W.support i j _ (List.getElem_mem _)
  have hb : ∀ x, absoluteSum C₀ wt p s r none (q x).1 ≠ ∞ := by
    rintro (⟨k,b,c⟩|b)
    · exact hprod i k j b c
    · exact hentry i j b
  have hzero (z : RowIndex G × RowIndex G) (F U : TestForm G) (b : G) :
      ∑ x, a x • evaluateSeries C₀ A₀ p₀ (q x).1 (z.1.test F) (z.2.test U) b = 0 := by
    simp only [Fintype.sum_sum_type,K,L,Fintype.sum_sigma,Fintype.sum_prod_type,a,q]
    rw [sum_negScale_if,← sub_eq_add_neg,sub_eq_zero]
    simpa only [ite_smul,zero_smul,θ] using H.scalarIdentity_row R v hc hs hp i j g (z.1.test F) (z.2.test U) b
  have hz := seriesSample_weightedSum_eq_zero R τ p s r dG κ ζ n (fun x => (q x).1) a
    (fun x => (q x).2) hn hh hb hw cells pt hcell hdis hzero
  simp only [Fintype.sum_sum_type,K,L,Fintype.sum_sigma,Fintype.sum_prod_type,a,q] at hz
  rw [sum_negScale_if,← sub_eq_add_neg,sub_eq_zero] at hz
  simpa only [ite_smul,zero_smul,θ] using hz

include H in
theorem ProjectionWeightedRepresentation.identity_sampleBlocks
    (hc : ∀ t,TestMulCongruence R t A₀ p₀) (hs : ∀ t,TestStarCongruence R t A₀ p₀)
    (hp : p₀*p₀=p₀) (hcell : ∀ j, MeasurableSet (cells j)) (hdis : Pairwise (Disjoint on cells))
    (hw : ∀ t,1≤wt t)
    (hentry : ∀ i j (a : Fin (W.terms i j).length),
      absoluteSum C₀ wt p s r none (W.terms i j)[a].2.2.1 ≠ ∞)
    (hprod : ∀ i k j a b, absoluteSum C₀ wt p s r none (W.product i k j a b).1 ≠ ∞) :
    let deg := fun j => RowIndex.degree (pt j)
    let F : Matrix (Fin 4) (Fin 4) M := Matrix.of fun i j =>
      weightedSample deg (W.terms i j) (fun a _ => S a.1) v
    let Z : Matrix (Fin 4) (Fin 4) M := projectionZero
    weightedBlockProducts deg W.terms (fun i k j a b => S (W.product i k j a b).1) v = F-Z*F-F*Z := by
  let deg := fun j => RowIndex.degree (pt j)
  let F : Matrix (Fin 4) (Fin 4) M := Matrix.of fun i j => weightedSample deg (W.terms i j) (fun a _ => S a.1) v
  let Z : Matrix (Fin 4) (Fin 4) M := projectionZero
  change weightedBlockProducts deg W.terms (fun i k j a b => S (W.product i k j a b).1) v = F-Z*F-F*Z
  apply Matrix.ext
  intro i j
  rw [projectionDifference_linear_entry,weightedBlockProducts_by_grade]
  change _ = _ • weightedSample deg (W.terms i j) (fun a _ => S a.1) v
  rw [weightedSample_by_grade]
  unfold sampledParitySum
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro g _
  have h := H.scalarIdentity_sample R v s r dG κ ζ n cells pt hc hs hp hcell hdis hw hentry hprod i j g
  exact (congrArg (fun a : M => a*sampleParityMatrix deg g) h).trans (smul_mul_assoc _ _ _)

end Novikov.PathCalculus
