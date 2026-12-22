module

public import Novikov.HomotopySphere.EvenSurgery.Closing.GaussPlanes
public import Novikov.HomotopySphere.EvenSurgery.Closing.CappedCollapse

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Novikov.PontryaginDef Novikov.ThomSpace Novikov.Serre
open Novikov.Serre.VectorK
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization HandleSphere
  IsSmoothOpenEmbedding)
open WallSurgery.Normal (ProjectionBundle StableFraming)

theorem exists_clutching_plane {n m : ℕ} {M : CompactManifold.{0} (closedModel (n + 1))}
    {d : Disc M} {V : Type} [TopologicalSpace V] [CompactSpace V] [Nonempty V] {ι : V → M}
    (ιe : IsEmbedding ι) (ιr : range ι = (d.toFun '' ball 0 1)ᶜ)
    (i : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → V)
    (hi : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ι (i u) = d.toFun (u : EuclideanSpace ℝ (Fin (n + 1))))
    (D : C(HandleSphere (n + 1), Matrix.specialOrthogonalGroup (Fin m) ℝ)) (mpos : 0 < m)
    (g : C(OnePoint (Fin (n + 1) → ℝ), OrientedPlane (m + m) m))
    (cmap : C(M, OnePoint (Fin (n + 1) → ℝ)))
    (cin : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      g (cmap (d.toFun y)) =
        clutchPlane (D (direction y)) (Real.pi / 2 * (collarProfile ‖y‖ : ℝ)))
    (cout : ∀ v, g (cmap (ι v)) = basePlane m) (mle : m ≤ m + m)
    (c : ∀ j : ℕ, LinearStableCochain (4 * (j + 1)))
    (hc : ∀ j, IsLinearStableCocycle (c j)) (hcn : ∀ j, LinearNormalizedPontryagin j (c j)) :
    ∃ (Fh : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (m + m)) (Fin m) ℝ)
      (F1 : Matrix (Fin (m + m)) (Fin m) ℝ) (hFh : ∀ y, Injective (Fh y).mulVec)
      (hF1 : Injective F1.mulVec), Continuous Fh ∧
      (∀ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
        Fh (u : EuclideanSpace ℝ (Fin (n + 1))) = F1 * (D u : Matrix (Fin m) (Fin m) ℝ)) ∧
      ∃ H : C(M, OrientedPlane (m + m) m),
        (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
          H (d.toFun y) = orientedComplement rfl mpos (Fh y) (hFh y)) ∧
        (∀ v, H (ι v) = orientedComplement rfl mpos F1 hF1) ∧
        total c mle H * total c mle (g.comp cmap) = 1 := by
  have Ddet : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (D u : Matrix (Fin m) (Fin m) ℝ).det = 1 :=
    fun u => (mem_specialOrthogonalGroup_iff.mp (D u).2).2
  have near0 : ball (0 : EuclideanSpace ℝ (Fin (n + 1))) (1 / 4) ∈ 𝓝 0 :=
    ball_mem_nhds _ (by norm_num)
  set Fh : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin (m + m)) (Fin m) ℝ :=
    fun y => clutchMatrix (D (direction y) : Matrix (Fin m) (Fin m) ℝ)
      (Real.pi / 2 * (collarProfile ‖y‖ : ℝ)) with hFh
  have dirc : ∀ y : EuclideanSpace ℝ (Fin (n + 1)), y ≠ 0 →
      ContinuousAt (direction (n := n)) y := fun y hy =>
    contMDiffOn_direction.continuousOn.continuousAt (isOpen_compl_singleton.mem_nhds hy)
  have Fhc : Continuous Fh := by
    refine continuous_iff_continuousAt.mpr fun y => ?_
    by_cases hy : y = 0
    · subst hy
      have near : Fh =ᶠ[𝓝 0] fun _ => stack 1 0 := by
        filter_upwards [near0] with w hw
        change clutchMatrix _ (Real.pi / 2 * (collarProfile ‖w‖ : ℝ)) = _
        rw [collarProfile_of_lt (mem_ball_zero_iff.mp hw), Set.Icc.coe_one, mul_one]
        unfold clutchMatrix
        simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
      exact continuousAt_const.congr near.symm
    have pair : ContinuousAt (fun w : EuclideanSpace ℝ (Fin (n + 1)) =>
        ((D (direction w) : Matrix (Fin m) (Fin m) ℝ), Real.pi / 2 * (collarProfile ‖w‖ : ℝ))) y :=
      ((continuous_subtype_val.comp D.continuous).continuousAt.comp (dirc y hy)).prodMk
        (continuous_const.mul (continuous_subtype_val.comp
          (continuous_collarProfile.comp continuous_norm))).continuousAt
    have both : Continuous fun q : Matrix (Fin m) (Fin m) ℝ × ℝ => clutchMatrix q.1 q.2 :=
      continuous_clutchMatrix continuous_fst continuous_snd
    change ContinuousAt (fun w => clutchMatrix
      (D (direction w) : Matrix (Fin m) (Fin m) ℝ) (Real.pi / 2 * (collarProfile ‖w‖ : ℝ))) y
    exact ContinuousAt.comp
      (g := fun q : Matrix (Fin m) (Fin m) ℝ × ℝ => clutchMatrix q.1 q.2)
      (f := fun w => ((D (direction w) : Matrix (Fin m) (Fin m) ℝ),
        Real.pi / 2 * (collarProfile ‖w‖ : ℝ))) both.continuousAt pair
  have orth : ∀ y, (Fh y)ᵀ * Fh y = 1 := fun y =>
    clutchMatrix_orthonormal ((mem_orthogonalGroup_iff' (Fin m) ℝ).mp
      (mem_specialOrthogonalGroup_iff.mp (D (direction y)).2).1) _
  set F1 : Matrix (Fin (m + m)) (Fin m) ℝ := stack 1 0 with hF1
  have F1orth : F1ᵀ * F1 = 1 := by
    rw [hF1, stack_transpose_mul_stack, transpose_one, Matrix.one_mul, transpose_zero,
      Matrix.zero_mul, add_zero]
  have unitnorm : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      collarProfile ‖(u : EuclideanSpace ℝ (Fin (n + 1)))‖ = 0 := by
    intro u
    rw [mem_sphere_zero_iff_norm.mp u.2]
    exact collarProfile_one
  have Fhagree : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      Fh (u : EuclideanSpace ℝ (Fin (n + 1))) =
        F1 * (D u : Matrix (Fin m) (Fin m) ℝ) := by
    intro u
    change clutchMatrix (D (direction (u : EuclideanSpace ℝ (Fin (n + 1)))) :
      Matrix (Fin m) (Fin m) ℝ) (Real.pi / 2 *
        (collarProfile ‖(u : EuclideanSpace ℝ (Fin (n + 1)))‖ : ℝ)) = _
    rw [unitnorm, direction_coe, Set.Icc.coe_zero, mul_zero, hF1, stack_mul, Matrix.one_mul,
      Matrix.zero_mul]
    unfold clutchMatrix
    simp
  have Hrank : m + m = m + m := rfl
  obtain ⟨Hu, Hin, Hout⟩ := exists_gluedComplement d ιe ιr i hi (X := Unit) Hrank
    mpos (fun p => Fh p.1) (fun _ => F1) (Fhc.comp continuous_fst)
    continuous_const (fun p => injective_of_orthonormal (orth p.1))
    (fun _ => injective_of_orthonormal F1orth)
    (fun u => (D u : Matrix (Fin m) (Fin m) ℝ)) Ddet (fun u _ => Fhagree u)
  set H : C(M, OrientedPlane (m + m) m) :=
    Hu.comp ((ContinuousMap.id M).prodMk (ContinuousMap.const M ())) with hH
  have Hin' : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      H (d.toFun y) = orientedComplement Hrank mpos (Fh y) (injective_of_orthonormal (orth y)) :=
    fun y hy => Hin y hy ()
  have Hout' : ∀ v, H (ι v) = orientedComplement Hrank mpos F1 (injective_of_orthonormal F1orth) :=
    fun v => Hout v ()
  refine ⟨Fh, F1, fun y => injective_of_orthonormal (orth y), injective_of_orthonormal F1orth,
    Fhc, Fhagree, H, Hin', Hout', ?_⟩
  set h : C(M, OrientedPlane (m + m) m) := g.comp cmap with hh
  have op_h : ∀ x : M, planeOperator true (H x) = 1 - planeOperator true (h x) := by
    intro x
    have piece : ∀ (A : Matrix (Fin (m + m)) (Fin m) ℝ) (hA : Aᵀ * A = 1),
        H x = orientedComplement Hrank mpos A (injective_of_orthonormal hA) →
        planeOperator true (h x) = A * Aᵀ →
        planeOperator true (H x) = 1 - planeOperator true (h x) := by
      intro A hA e1 e2
      rw [e1, e2, planeOperator_orientedComplement Hrank _ hA]
    by_cases mem : x ∈ d.toFun '' ball 0 1
    · obtain ⟨y, hy, rfl⟩ := mem
      have hy' := ball_subset_closedBall hy
      refine piece (Fh y) (orth y) (Hin' y hy') ?_
      change planeOperator true (g (cmap (d.toFun y))) = _
      rw [cin y hy', planeOperator_clutchPlane]
    · obtain ⟨v, rfl⟩ : x ∈ range ι := ιr ▸ mem
      refine piece F1 F1orth (Hout' v) ?_
      change planeOperator true (g (cmap (ι v))) = _
      rw [cout, basePlane, planeOperator_clutchPlane]
      have e1 : clutchMatrix ((1 : Matrix.specialOrthogonalGroup (Fin m) ℝ) :
          Matrix (Fin m) (Fin m) ℝ) 0 = F1 := by
        rw [hF1]
        unfold clutchMatrix
        simp
      rw [e1]
  exact total_complement_mul c hc hcn (show m + m = m + m from rfl) mle mle H h op_h

end Novikov.HomotopySphere.EvenSurgery.Closing
