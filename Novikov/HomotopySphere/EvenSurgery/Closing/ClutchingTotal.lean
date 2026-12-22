module

public import Novikov.HomotopySphere.EvenSurgery.Closing.ClutchingPlane
public import Novikov.HomotopySphere.EvenSurgery.Closing.ComplementHomotopy

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Novikov.PontryaginDef Novikov.ThomSpace Novikov.Serre
open Novikov.Serre.VectorK
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization HandleSphere
  IsSmoothOpenEmbedding)
open WallSurgery.Normal (ProjectionBundle StableFraming)

theorem exists_clutched_total {n s Q k : ℕ} {M : CompactManifold.{0} (closedModel (n + 1))}
    {d : Disc M} {V : Type} [TopologicalSpace V] [CompactSpace V] [Nonempty V] {ι : V → M}
    (ιe : IsEmbedding ι) (ιr : range ι = (d.toFun '' ball 0 1)ᶜ)
    (i : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → V)
    (hi : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ι (i u) = d.toFun (u : EuclideanSpace ℝ (Fin (n + 1))))
    (D : C(HandleSphere (n + 1), Matrix.specialOrthogonalGroup (Fin (n + 1 + s)) ℝ))
    {f : M → Fin Q → ℝ}
    (G : GluedFrame s d ι i
      (fun u => (D u : Matrix (Fin (n + 1 + s)) (Fin (n + 1 + s)) ℝ)) f)
    (g : C(OnePoint (Fin (n + 1) → ℝ),
      OrientedPlane (n + 1 + s + (n + 1 + s)) (n + 1 + s)))
    (cmap : C(M, OnePoint (Fin (n + 1) → ℝ)))
    (cin : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      g (cmap (d.toFun y)) =
        clutchPlane (D (direction y)) (Real.pi / 2 * (collarProfile ‖y‖ : ℝ)))
    (cout : ∀ v, g (cmap (ι v)) = basePlane (n + 1 + s))
    (rank : n + 1 + s + k = Q + s) (kpos : 0 < k) (kle : k ≤ Q + s)
    (mle : n + 1 + s ≤ n + 1 + s + (n + 1 + s))
    (c : ∀ j : ℕ, LinearStableCochain (4 * (j + 1)))
    (hc : ∀ j, IsLinearStableCocycle (c j)) (hcn : ∀ j, LinearNormalizedPontryagin j (c j)) :
    ∃ γ'' : C(M, OrientedPlane (Q + s) k),
      (∀ x, ∃ (A : Matrix (Fin (Q + s)) (Fin (n + 1 + s)) ℝ)
        (hA : IsStableTangent (n + 1) s f x A),
        γ'' x = orientedComplement rank kpos A hA.injective) ∧
      total c kle γ'' * total c mle (g.comp cmap) = 1 := by
  have Ddet : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (D u : Matrix (Fin (n + 1 + s)) (Fin (n + 1 + s)) ℝ).det = 1 :=
    fun u => (mem_specialOrthogonalGroup_iff.mp (D u).2).2
  have mpos : 0 < n + 1 + s := by omega
  obtain ⟨γu, γin, γout⟩ := exists_gluedComplement d ιe ιr i hi (X := Unit) rank kpos
    (fun p => G.inner p.1) (fun p => G.outer p.1) (G.continuous_inner.comp continuous_fst)
    (G.continuous_outer.comp continuous_fst) (fun p => (G.inner_tangent p.1).injective)
    (fun p => (G.outer_tangent p.1).injective)
    (fun u => (D u : Matrix (Fin (n + 1 + s)) (Fin (n + 1 + s)) ℝ)) Ddet (fun u _ => G.agree u)
  set γ'' : C(M, OrientedPlane (Q + s) k) :=
    γu.comp ((ContinuousMap.id M).prodMk (ContinuousMap.const M ())) with hγ''
  have inner : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      γ'' (d.toFun y) = orientedComplement rank kpos (G.inner y) (G.inner_tangent y).injective :=
    fun y hy => γin y hy ()
  have outer : ∀ v,
      γ'' (ι v) = orientedComplement rank kpos (G.outer v) (G.outer_tangent v).injective :=
    fun v => γout v ()
  refine ⟨γ'', fun x => ?_, ?_⟩
  · by_cases mem : x ∈ d.toFun '' ball 0 1
    · obtain ⟨y, hy, rfl⟩ := mem
      exact ⟨_, G.inner_tangent y, inner y (ball_subset_closedBall hy)⟩
    · obtain ⟨v, rfl⟩ : x ∈ range ι := ιr ▸ mem
      exact ⟨_, G.outer_tangent v, outer v⟩
  obtain ⟨Fh, F1, hFh, hF1, Fhc, Fhagree, H, Hin, Hout, product⟩ :=
    exists_clutching_plane ιe ιr i hi D mpos g cmap cin cout mle c hc hcn
  have same : total c kle γ'' = total c mle H :=
    total_complement_eq ιe ιr i hi rank rfl kpos mpos G.inner G.outer Fh (fun _ => F1)
      G.continuous_inner G.continuous_outer Fhc continuous_const
      (fun y => (G.inner_tangent y).injective) (fun v => (G.outer_tangent v).injective)
      hFh (fun _ => hF1) (fun u => (D u : Matrix (Fin (n + 1 + s)) (Fin (n + 1 + s)) ℝ)) Ddet
      G.agree Fhagree γ'' H inner outer Hin Hout c hc hcn kle mle
  rw [same]
  exact product

end Novikov.HomotopySphere.EvenSurgery.Closing
