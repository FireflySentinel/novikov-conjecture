module

public import Novikov.ProjectionMesh
public import Novikov.SampleSideParity

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus.ProjectionWeightedProduct

open Bost Cut Sampling IntegratedWords Filter
open scoped Matrix.Norms.Operator Classical ENNReal

variable (W : ProjectionWeightedProduct)

abbrev SeriesIndex := W.EntryIndex ⊕ W.ProductIndex ⊕ W.ProductIndex

def series : W.SeriesIndex → AdmissibleSeries :=
  Sum.elim (fun a => (W.entryTerm a).2.2) (Sum.elim W.rightTransformed W.productTerm)

theorem series_normal (i : W.SeriesIndex) :
    ∀ m q, q ∈ (W.series i).1 m → NormalWord q.word := by
  rcases i with ⟨i,j,a⟩|⟨i,k,j,a,b⟩|⟨i,k,j,a,b⟩
  · exact W.normal i j _ (List.getElem_mem (l:=W.terms i j) (n:=a.val) a.isLt)
  · exact parityTransform_normalWord (W.terms i k)[a].1
      (W.normal k j _ (List.getElem_mem (l:=W.terms k j) (n:=b.val) b.isLt))
  · exact W.product_normal i k j a b

theorem series_time (i : W.SeriesIndex) (t : Side) : HasSideSupport (W.series i).1 t 2 := by
  rcases i with ⟨i,j,a⟩|⟨i,k,j,a,b⟩|⟨i,k,j,a,b⟩
  · exact W.support i j _ (List.getElem_mem (l:=W.terms i j) (n:=a.val) a.isLt) t
  · exact parityTransform_support (W.terms i k)[a].1 (W.terms k j)[b].2.2 t
      (W.support k j _ (List.getElem_mem _) t)
  · exact W.product_support i k j a b t

theorem series_syntax {D T : ℝ} {s : ℕ} (hs : W.SyntaxBounds D T s) (i : W.SeriesIndex) :
    KernelSyntax D T s (W.series i).1 := by
  rcases i with ⟨i,j,a⟩|⟨i,k,j,a,b⟩|⟨i,k,j,a,b⟩
  · exact hs.entry i j a
  · exact (hs.entry k j b).parityTransform (W.terms i k)[a].1
  · exact hs.product i k j a b

def meshError (d : Type) [Fintype d] (γ c : ℝ) (n : ℕ) :=
  Real.exp (-(c*(n:ℝ)^2)) + 4*(Fintype.card d : ℝ)^2 * Real.exp (γ*n) *
    Real.exp (-c*(n:ℝ)^2)

theorem meshError_nonneg (d : Type) [Fintype d] (γ c : ℝ) (n : ℕ) :
    0 ≤ meshError d γ c n := by unfold meshError; positivity

variable {G A : Type*} [SeminormedGroup G] [DecidableEq G] [Countable G]
    [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A} {d : Type} [Fintype d] [DecidableEq d]
    {p : Matrix d d (CutAlgebra α)} {κ₀ D H T ζ γ c : ℝ} {s N n : ℕ}
    (h : KernelControl p κ₀ D H T ζ γ c s N n)
    {δ : ℝ} (hδ : 0 < δ) [Fintype (RowSample G n hδ)]

local notation "cell" => (RowSample.cell (G:=G) (n:=n) (hδ:=hδ))
local notation "pt" => RowSample.point
local notation "s₀" => h.rows.position
local notation "R" => h.rows.regular
local notation "wt" => RowIndex.weight (κ₀/12) ζ n (pathVariation dist)
local notation "S" => sampleTermAt h hδ

structure MeshEstimates : Prop where
  oscillation : ∀ (j : RowSample G n hδ) (x y : RowIndex G),
    x ∈ RowSample.cell j → y ∈ RowSample.cell j →
      |(s₀).q x.path - (s₀).q y.path| < 0.01 ∧ dist ((s₀).π x.path) ((s₀).π y.path) < radius n/4
  continuous : ∀ i j (a : Fin (W.terms i j).length), Continuous (S (W.terms i j)[a].2.2)
  product : ∀ v i k j (a : Fin (W.terms i k).length) (b : Fin (W.terms k j).length),
    domNorm (S (W.terms i k)[a].2.2 v *
      S (parityTransform (W.terms i k)[a].1 (W.terms k j)[b].2.2) v -
      S (W.product i k j a b) v) ≤ meshError d γ c n

theorem commonMesh (rep : ProjectionWeightedRepresentation (wordAction α d) (coefficientLift α d p) W)
    (hp : p*p=p) (hs : W.SyntaxBounds D T s)
    (hball : (Metric.closedBall (1:G) ((n:ℝ)^2)).Finite) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (_ : Fintype (RowSample G n hδ)), W.MeshEstimates h hδ := by
  let L := fun i => (W.series i).1
  let i : W.ProductIndex → W.SeriesIndex := fun t => .inl (W.leftIndex t)
  let j : W.ProductIndex → W.SeriesIndex := fun t => .inr (.inl t)
  let k : W.ProductIndex → W.SeriesIndex := fun t => .inr (.inr t)
  have he (t : W.ProductIndex) (τ : Set.Icc (0:ℝ) 1) (z : RowIndex G × RowIndex G)
      (F K : TestForm G) (g : G) :
      evaluateSeries ((R).connection τ) (wordAction α d) (coefficientLift α d p)
        (mulRaw (L (i t)) (L (j t))) (z.1.test F) (z.2.test K) g =
      evaluateSeries ((R).connection τ) (wordAction α d) (coefficientLift α d p)
        (L (k t)) (z.1.test F) (z.2.test K) g := by
    rcases t with ⟨u,w,v,a,b⟩
    exact rep.product R τ u w v a b (z.1.test F) (z.2.test K) g
  obtain ⟨δ,hδ,inst,hosc,hcont,hprod⟩ :=
    h.common_sample_product_mesh hball L i j k (W.series_syntax hs) (fun x => (W.series x).2)
      W.series_normal W.series_time hp he (Real.exp_pos (-(c*(n:ℝ)^2)))
  exact ⟨δ,hδ,inst,⟨hosc,fun u v a => (hcont (.inl ⟨u,v,a⟩)).comp projectionConnectionTime_continuous,
    fun t u w v a b => hprod ⟨u,w,v,a,b⟩ (projectionConnectionTime t)⟩⟩

end Novikov.PathCalculus.ProjectionWeightedProduct
