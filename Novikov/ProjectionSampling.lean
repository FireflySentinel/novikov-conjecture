module

public import NovikovDefinitions.Sampling

public import Novikov.ProjectionSampleDefect
public import Novikov.KernelSelection

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut Sampling IntegratedWords Filter
open scoped Matrix Matrix.Norms.Operator Classical

variable {G A : Type*} [SeminormedGroup G] [DecidableEq G] [Countable G]
    [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A} {d : Type} [Fintype d] [DecidableEq d]

namespace ProjectionSampling

variable (S : ProjectionSampling α d) (p : Matrix d d (CutAlgebra α)) (κ₀ : ℝ)

structure IsSampling : Prop where
  zeta : 0 < S.ζ
  gamma : 0 < S.γ
  rate : 0 < S.c
  dimension : 0 < S.N
  rep : ProjectionWeightedRepresentation (wordAction α d) (coefficientLift α d p) S.W
  bounds : S.W.SyntaxBounds S.D S.T S.s
  good : ∀ᶠ n : ℕ in atTop, S.GoodAt p κ₀ n

end ProjectionSampling

namespace ProjectionWeightedProduct

variable (W : ProjectionWeightedProduct)
  {p : Matrix d d (CutAlgebra α)} {κ₀ D H T ζ γ c : ℝ} {s N : ℕ}

theorem chooseMesh (rep : ProjectionWeightedRepresentation (wordAction α d) (coefficientLift α d p) W)
    (hp : p*p=p) (hs : W.SyntaxBounds D T s) (n : ℕ)
    (hball : (Metric.closedBall (1:G) ((n:ℝ)^2)).Finite) :
    ∃ (δ : ℝ) (hδ : 0 < δ) (_ : Fintype (RowSample G n hδ)) (_ : DecidableEq (RowSample G n hδ))
      (V : ProjectionPathTime → Matrix (Fin 4) (Fin 4) (TransferMatrix α (RowSample G n hδ) d)),
      Nonempty (KernelControl p κ₀ D H T ζ γ c s N n) →
      ∃ h : KernelControl p κ₀ D H T ζ γ c s N n, V = W.sampledBlocks h hδ ∧ W.MeshEstimates h hδ := by
  by_cases hk : Nonempty (KernelControl p κ₀ D H T ζ γ c s N n)
  · obtain ⟨h⟩ := hk
    obtain ⟨δ,hδ,sz,hm⟩ := W.commonMesh h rep hp hs hball
    exact ⟨δ,hδ,sz,inferInstance,W.sampledBlocks h hδ,fun _ => ⟨h,rfl,hm⟩⟩
  · have := RowSample.finite zero_lt_one hball
    exact ⟨1,zero_lt_one,Fintype.ofFinite _,Classical.typeDecidableEq _,0,fun h => (hk h).elim⟩

end ProjectionWeightedProduct

end Novikov.PathCalculus

namespace Novikov

open Bost Cut PathCalculus IntegratedWords Filter Sampling
open scoped Matrix Matrix.Norms.Operator Classical

variable {G K A : Type*} [Group G] [DecidableEq G] [Fintype K]
    [NonUnitalCStarAlgebra A] {α : IsometricAction ℂ G A} [α.PreservesStar]
    {d : Type} [Fintype d] [DecidableEq d] {κ₀ : ℝ}

omit [DecidableEq G] in
theorem closedBall_sampling (Q : Group.Generators G K) :
    letI := Q.normedGroup
    ∀ n : ℕ, (Metric.closedBall (1:G) ((n:ℝ)^2)).Finite := by
  let := Q.normedGroup
  intro n
  exact (scoreWordMetric_ball_finite Q (1:G) ((n:ℝ)^2 + 1)).subset
    (Metric.closedBall_subset_ball (by linarith))

theorem exists_sampling (Q : Group.Generators G K) (p : Matrix d d (CutAlgebra α))
    (J : Matrix d d ℂ) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (ho : pᴴ*Moment.scalarPairing J=Moment.scalarPairing J*p) (hp : p*p=p)
    (hκ : 0 < κ₀)
    (hm : letI := Q.normedGroup
          Summable fun g => Real.exp (κ₀*‖g‖) * pointWeight p g) :
    letI := Q.normedGroup
    letI := countable_of_generators Q
    ∃ S : ProjectionSampling α d, S.IsSampling p κ₀ := by
  let := Q.normedGroup
  let := countable_of_generators Q
  obtain ⟨W,rep⟩ := Cut.exists_projectionWeightedProduct p hp
  obtain ⟨D,T,s,hD,hT,hs⟩ := W.syntaxBounds
  obtain ⟨K',M,hM,hK,hw⟩ := W.weightBounds
  obtain ⟨ζ,γ,c,H,hζ,hγ,hc,N,he⟩ := kernelControl_eventually Q p hκ hm s hD hT
  have hN : 0 < N := by
    obtain ⟨_,⟨h⟩⟩ := he.exists
    exact h.rows.dimension
  choose δ hδ sz dec V hreal using fun n =>
    W.chooseMesh (κ₀:=κ₀) (H:=H) (ζ:=ζ) (γ:=γ) (c:=c) (N:=N) rep hp hs n (closedBall_sampling Q n)
  let := sz
  let := dec
  let S : ProjectionSampling α d := ⟨W,D,H,T,ζ,γ,c,s,N,δ,hδ,sz,dec,V⟩
  refine ⟨S,hζ,hγ,hc,hN,rep,hs,?_⟩
  filter_upwards [he,ProjectionWeightedProduct.eventually_defectBound d K' M hγ hc] with n hn hr
  obtain ⟨h,hV,hmesh⟩ := hreal n hn
  have hcont : Continuous (V n) := hV.symm ▸ W.sampledBlocks_continuous h (hδ n) hmesh
  refine ⟨h,hV,hmesh.oscillation,hcont,continuous_sampledFour.comp hcont,?_⟩
  intro t
  have hd := W.sampledBlocks_defect h (hδ n) rep J hJ hJJ ho hp hs hmesh hM hK t (hw t)
  rw [← hV] at hd
  exact ⟨hd.trans hr.1,(mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 4)).trans_lt hr.2.1,
    (mul_le_mul_of_nonneg_left hd (sq_nonneg _)).trans hr.2.2⟩

end Novikov
