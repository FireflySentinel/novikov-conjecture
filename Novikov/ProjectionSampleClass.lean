module

public import Novikov.SampledFour
public import Novikov.SampleTransfer
public import Novikov.SamplingCommonMesh
public import Novikov.SampleParityMatrix

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut Sampling Filter IntegratedWords Matrix HermitianFormData
open scoped Matrix.Norms.Operator Topology Novikov.Cut

universe u v

variable {G : Type u} {A : Type v} [SeminormedGroup G] [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A} [α.PreservesStar]
    (b : HermitianForm (CutAlgebra α)) (P : InitialProjection b norm)
    {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    [∀ n, Fintype (RowSample G n (hδ n))] [∀ n, DecidableEq (RowSample G n (hδ n))]

abbrev ProjectionBlocks (b : HermitianForm (CutAlgebra α)) (X : Type*) :=
  Matrix (Fin 4) (Fin 4) (TransferMatrix α X (OriginalIndex b))

local notation "Jb" => (freeHyperbolicPairing (ι:=Fin b.size) (R:=CutAlgebra α))
local notation "deg" => sampleDegree (G:=G) hδ
local notation "d" => OriginalIndex b

variable {κ ζ γ c : ℝ} {T : Type*} [TopologicalSpace T]
    

theorem samplePath_of_blocks (V : ∀ k : ℕ, T → ProjectionBlocks b (RowSample G k (hδ k)))
    (tflat : T) (n : ℕ)
    (hcont : Continuous (V n))
    (hdef : ∀ t : T, let e : TransferSample b hδ n := sampledFour (V n t)
                4*domNorm (e*e-e) < 1)
    (ho : ∀ t : T, star (V n t) * sampledBlockPairing (pair (deg n) Jb) =
      sampledBlockPairing (pair (deg n) Jb) * V n t)
    (hf : V n tflat = projectionFlat (A:=TransferMatrix α (RowSample G n (hδ n)) d)
      (RowSample.actualSampleRxy (n:=n) (hδ n) (RowIndex.weight κ ζ n (pathVariation dist)) Jb
        (projectionCoefficient P.p))) :
    SamplePath b P hδ κ ζ (fun n t => sampledFour (V n t)) tflat n := by
  have hsmall (t : T) :
      let e : TransferSample b hδ n := sampledFour (V n t)
      4 * domNorm (e-e*e) < 1 := by
    dsimp only
    rw [← neg_sub,domNorm_neg]
    exact hdef t
  have hstart := congrArg (fun W : ProjectionBlocks b (RowSample G n (hδ n)) =>
    rearrangeFour (sampledFour W)) hf
  exact ⟨continuous_sampledFour.comp hcont,hsmall,
    fun t => sampledFour_orthogonal (deg n) Jb (V n t) (ho t),
    hstart.trans (rearrangeFour_sampledFour_flat _)⟩

variable [Countable G] [DecidableEq G] {N n s : ℕ} {D H U : ℝ}

local notation "wt" => RowIndex.weight (P.κ₀/12) ζ n (pathVariation dist)
local notation "cell" => (RowSample.cell (G:=G) (n:=n) (hδ:=hδ n))
local notation "pt" => RowSample.point
local notation "τ₁" => (⟨1,by norm_num⟩ : Set.Icc (0:ℝ) 1)

theorem sampleExpansion_of_blocks
    (h : KernelControl P.p P.κ₀ D H U ζ γ c s N n)
    (W : ProjectionBlocks b (RowSample G n (hδ n)))
    (l : Fin 4 → Fin 4 → ParityIndex → RawSeries) {c' : ℝ}
    (hdef : (Fintype.card (FourIndex d) : ℝ)^2 *
      domNorm (sampledFour W * sampledFour W - sampledFour W) ≤ Real.exp (-(c'*(n:ℝ)^2)))
    (hosc : ∀ (j : RowSample G n (hδ n)) (x y : RowIndex G), x ∈ RowSample.cell j → y ∈ RowSample.cell j →
      |h.rows.position.q x.path - h.rows.position.q y.path| < 0.01 ∧
        dist (h.rows.position.π x.path) (h.rows.position.π y.path) < radius n/4)
    (ha : ∀ i j g, IsAdmissible (l i j g))
    (hs : ∀ i j g, KernelSyntax D U s (l i j g))
    (hn : ∀ i j g m, ∀ q ∈ l i j g m, NormalWord q.word)
    (hw : ∀ i j, (W-(projectionZero : ProjectionBlocks b (RowSample G n (hδ n)))) i j =
      ∑ g, seriesSample (h.rows.regular.connection τ₁) wt h.rows.position cell pt P.p (l i j g) *
        sampleParityMatrix (deg n) g) :
    SampleExpansion b P hδ (P.κ₀/12) ζ γ c' N n (sampledFour W) := by
  refine ⟨(pairNorm_le_domNorm _).trans hdef,h.rows.regular.connection τ₁,h.rows.position,
    fun t => l (fourNumber t.1) (fourNumber t.2),h.rows.regular.invariant τ₁,?_,
    fun t => ha _ _,fun t => hn _ _,?_,?_⟩
  · intro j x hx
    obtain ⟨hq,hπ⟩ := hosc j (pt j) x (RowSample.point_mem j) hx
    refine ⟨hq,?_⟩
    change 0.72 < h.rows.position.q x.path → _
    intro he
    have hlo : 0.70 < h.rows.position.q (pt j).path := by linarith [(abs_lt.mp hq).1]
    rw [h.rows.position.dist_μ _ _ (by linarith) hlo,dist_comm]
    exact hπ.le
  · intro t g
    exact ⟨(h.absolute (hs _ _ g) (hn _ _ g) τ₁).1,h.bad (hs _ _ g) (hn _ _ g)⟩
  · intro t
    rw [← sampledFour_initial,← map_sub,blockSlice_sampledFour]
    exact hw _ _

end Novikov.PathCalculus
