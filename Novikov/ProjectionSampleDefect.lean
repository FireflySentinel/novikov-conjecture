module

public import Novikov.ProjectionDefectRate
public import Novikov.ProjectionSampleIdentity

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus.ProjectionWeightedProduct

open Bost Cut Sampling IntegratedWords Filter
open scoped Matrix Matrix.Norms.Operator Classical ENNReal

variable (W : ProjectionWeightedProduct)
    {G A : Type*} [SeminormedGroup G] [DecidableEq G] [Countable G]
    [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A} {d : Type} [Fintype d] [DecidableEq d]
    {p : Matrix d d (CutAlgebra α)} {κ₀ D H T ζ γ c : ℝ} {s N n : ℕ}
    (h : KernelControl p κ₀ D H T ζ γ c s N n)
    {δ : ℝ} (hδ : 0 < δ) [Fintype (RowSample G n hδ)] [DecidableEq (RowSample G n hδ)]

local notation "X" => RowSample G n hδ
local notation "cell" => (RowSample.cell (G:=G) (n:=n) (hδ:=hδ))
local notation "pt" => RowSample.point
local notation "s₀" => h.rows.position
local notation "R" => h.rows.regular
local notation "wt" => RowIndex.weight (κ₀/12) ζ n (pathVariation dist)
local notation "S" => sampleTermAt h hδ
local notation "deg" => (fun x : RowSample G n hδ => RowIndex.degree (pt x))
local notation "P" => sampleParityMatrix (A:=Matrix d d (CutAlgebra α)) deg
local notation "B" => TransferMatrix α (RowSample G n hδ) d
local notation "E₀" => (projectionZero : Matrix (Fin 4) (Fin 4) B)

theorem sampleTermAt_parity (g : ParityIndex) (l : AdmissibleSeries) (v : ProjectionPathTime)
    (hs : KernelSyntax D T s l.1) (hn : ∀ m q, q∈l.1 m → NormalWord q.word)
    (ht : ∀ t, HasSideSupport l.1 t 2) :
    P g * S l v * P g = S (parityTransform g l) v := by
  let τ := projectionConnectionTime v
  have hn' := parityTransform_normalWord g hn
  have ha := (h.absolute hs hn τ).1
  have hb := (h.absolute (hs.parityTransform g) hn' τ).1
  exact seriesSample_parityTransform R τ p s₀ (radius n) dist (κ₀/12) ζ n g l hn hn'
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top ha) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb)
    ht (pathWeight_ge_one _ _ n (by linarith [h.moment]) h.degree) cell pt
    RowSample.cell_measurable RowSample.disjoint (fun _ _ hz => RowSample.parity hz)

theorem sampledBlocks_continuous (hm : W.MeshEstimates h hδ) :
    Continuous (W.sampledBlocks h hδ) := by
  refine continuous_const.add ?_
  apply continuous_matrix
  intro i j
  exact continuous_weightedSample deg (W.terms i j) S (hm.continuous i j)

def sampledProduct (v : ProjectionPathTime) (i k j : Fin 4)
    (a : Fin (W.terms i k).length) (b : Fin (W.terms k j).length) : B :=
  S (W.product i k j a b) v

theorem sampledProduct_error (hs : W.SyntaxBounds D T s) (hm : W.MeshEstimates h hδ)
    (v : ProjectionPathTime) (i k j : Fin 4)
    (a : Fin (W.terms i k).length) (b : Fin (W.terms k j).length) :
    domNorm (S (W.terms i k)[a].2.2 v *
      (P (W.terms i k)[a].1 * S (W.terms k j)[b].2.2 v * P (W.terms i k)[a].1)
      - W.sampledProduct h hδ v i k j a b) ≤ meshError d γ c n := by
  have hx := W.normalTerms k j (W.terms k j)[b] (List.getElem_mem _)
  rw [sampleTermAt_parity h hδ _ _ _ (hs.entry k j b) hx.1 hx.2]
  exact hm.product v i k j a b

theorem sampledProduct_formula
    (rep : ProjectionWeightedRepresentation (wordAction α d) (coefficientLift α d p) W)
    (hc : ∀ t, TestMulCongruence R t (wordAction α d) (coefficientLift α d p))
    (ht : ∀ t, TestStarCongruence R t (wordAction α d) (coefficientLift α d p))
    (hp : p*p=p) (hs : W.SyntaxBounds D T s) (v : ProjectionPathTime) :
    let F := W.sampledDifference h hδ v
    weightedBlockProducts deg W.terms (W.sampledProduct h hδ v) v = F-E₀*F-F*E₀ := by
  have hq : coefficientLift α d p * coefficientLift α d p = coefficientLift α d p := by
    rw [← map_mul,hp]
  exact rep.identity_sampleBlocks R v s₀ (radius n) dist (κ₀/12) ζ n cell pt hc ht hq
    RowSample.cell_measurable RowSample.disjoint
    (pathWeight_ge_one _ _ n (by linarith [h.moment]) h.degree)
    (fun i j a => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.absolute (hs.entry i j a)
      (W.normal i j (W.terms i j)[a] (List.getElem_mem _)) (projectionConnectionTime v)).1)
    (fun i k j a b => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (h.absolute (hs.product i k j a b)
      (W.product_normal i k j a b) (projectionConnectionTime v)).1)

theorem sampledBlocks_defect [α.PreservesStar]
    (rep : ProjectionWeightedRepresentation (wordAction α d) (coefficientLift α d p) W)
    (J : Matrix d d ℂ) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (ho : pᴴ*Moment.scalarPairing J=Moment.scalarPairing J*p) (hp : p*p=p)
    (hs : W.SyntaxBounds D T s) (hm : W.MeshEstimates h hδ)
    {K : ℕ} {M : ℝ} (hM : 0 ≤ M) (hK : ∀ i j, (W.terms i j).length ≤ K)
    (v : ProjectionPathTime) (hw : ∀ i j (a : Fin (W.terms i j).length), ‖(W.terms i j)[a].2.1 v‖ ≤ M) :
    let E := sampledFour (W.sampledBlocks h hδ v)
    domNorm (E*E-E) ≤ defectBound d K M γ c n := by
  have h₀ : E₀*E₀=E₀ := by rw [projectionZero_single]; simp
  have he := W.sampledProduct_formula h hδ rep (operator_test_mul p J hJ hJJ ho hp R)
    (operator_test_star p J hJ hJJ ho R) hp hs v
  exact weightedSampleProjection_defect (fourSlot d) deg E₀ h₀ W.terms S v
    (W.sampledProduct h hδ v) (meshError_nonneg d γ c n) hM hK hw
    (W.sampledProduct_error h hδ hs hm v) he

end Novikov.PathCalculus.ProjectionWeightedProduct
