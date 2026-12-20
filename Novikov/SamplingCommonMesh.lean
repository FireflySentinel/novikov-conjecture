module

public import Novikov.ProductSamplingEstimate

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus.KernelControl

open Bost Cut Sampling Set IntegratedWords Filter
open scoped Classical ENNReal Topology Matrix.Norms.Operator

variable {G A : Type*} [SeminormedGroup G] [DecidableEq G] [Countable G]
    [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A} {d : Type} [Fintype d] [DecidableEq d]
    {p : Matrix d d (CutAlgebra α)} {κ₀ D H T ζ γ c : ℝ} {s N n : ℕ}
    (h : KernelControl p κ₀ D H T ζ γ c s N n)
    (hball : (Metric.closedBall (1:G) ((n:ℝ)^2)).Finite)

local notation "R" => h.rows.regular
local notation "s₀" => h.rows.position
local notation "wt" => RowIndex.weight (κ₀/12) ζ n (pathVariation dist)

include hball in
theorem common_sample_product_mesh {I J : Type*} [Finite J]
    (L : I → RawSeries) (i j k : J → I)
    (hSyntax : ∀ x, KernelSyntax D T s (L x)) (ha : ∀ x, IsAdmissible (L x))
    (hNormal : ∀ x m, ∀ q∈L x m, NormalWord q.word) (hTime : ∀ x t, HasSideSupport (L x) t 2)
    (hp : p*p=p)
    (he : ∀ (b : J) (τ : Icc (0:ℝ) 1) (z : RowIndex G×RowIndex G) (F K : TestForm G) (g : G),
      evaluateSeries (h.rows.regular.connection τ) (wordAction α d) (coefficientLift α d p) (mulRaw (L (i b)) (L (j b))) (z.1.test F) (z.2.test K) g =
      evaluateSeries (h.rows.regular.connection τ) (wordAction α d) (coefficientLift α d p) (L (k b)) (z.1.test F) (z.2.test K) g)
    {ε : ℝ} (hε : 0<ε) :
    ∃ (δ : ℝ) (hδ : 0<δ) (_ : Fintype (RowSample G n hδ)),
      (∀ (c₀ : RowSample G n hδ) (x y : RowIndex G), x ∈ RowSample.cell c₀ → y ∈ RowSample.cell c₀ →
        |h.rows.position.q x.path - h.rows.position.q y.path| < 0.01 ∧ dist (h.rows.position.π x.path) (h.rows.position.π y.path) < radius n/4) ∧
      (∀ x, Continuous (fun τ => seriesSample (h.rows.regular.connection τ) wt s₀ (RowSample.cell (G:=G) (n:=n) (hδ:=hδ)) RowSample.point p (L x))) ∧
      ∀ b τ, domNorm (seriesSample (h.rows.regular.connection τ) wt s₀ (RowSample.cell (G:=G) (n:=n) (hδ:=hδ)) RowSample.point p (L (i b)) *
        seriesSample (h.rows.regular.connection τ) wt s₀ (RowSample.cell (G:=G) (n:=n) (hδ:=hδ)) RowSample.point p (L (j b)) -
        seriesSample (h.rows.regular.connection τ) wt s₀ (RowSample.cell (G:=G) (n:=n) (hδ:=hδ)) RowSample.point p (L (k b))) ≤
        ε + 4*(Fintype.card d : ℝ)^2 * Real.exp (γ*n) * Real.exp (-c*(n:ℝ)^2) := by
  have hn : 0<n := by
    by_contra! hzero
    have he : n=0 := by omega
    have hbad := h.degree
    simp only [he,Nat.cast_zero,mul_zero] at hbad
    linarith
  have hRadius : 0 < radius n := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  let δ : ℕ→ℝ := fun m => 1/((m:ℝ)+1)
  have hδ (m : ℕ) : 0<δ m := by unfold δ; positivity
  have hlim : Tendsto δ atTop (𝓝[>] (0:ℝ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within δ tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hδ)
  have hprod (b : J) := h.sample_product_normalRepresentative (hSyntax (i b)) (hSyntax (j b)) (ha (i b)) (ha (j b))
    (hNormal (i b)) (hNormal (j b)) hball hp (hTime (i b)) (hTime (j b)) (L (k b)) (ha (k b)) (hSyntax (k b)) (hNormal (k b)) (hTime (k b)) (he b) hε
  obtain ⟨m,hm,hp'⟩ := ((hlim.eventually (h.rows.position.partition_oscillation hball hRadius)).and (eventually_all.mpr hprod)).exists
  let _ := RowSample.finite (G:=G) (n:=n) (hδ m) hball
  let _ : Fintype (RowSample G n (hδ m)) := Fintype.ofFinite _
  refine ⟨δ m,hδ m,inferInstance,?_,?_,?_⟩
  · intro c₀ x y hx hy
    exact hm (hδ m) c₀ x hx y hy
  · intro x
    exact h.sampleContinuous (hSyntax x) (hNormal x) RowSample.cell RowSample.point RowSample.cell_measurable RowSample.disjoint (ha x)
  · intro b τ
    exact hp' b (hδ m) τ

end Novikov.PathCalculus.KernelControl
