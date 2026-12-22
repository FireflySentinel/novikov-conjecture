module

public import Novikov.HomotopySphere.EvenSurgery.Closing.CappedFrame
public import Novikov.HomotopySphere.EvenSurgery.Closing.Capped

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Novikov.PontryaginDef Novikov.ThomSpace Novikov.Serre
open Novikov.Serre.VectorK
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization HandleSphere
  IsSmoothOpenEmbedding)
open WallSurgery.Normal (ProjectionBundle StableFraming)

theorem capped_boundary_compatibility {n : ℕ} (S : OrientedHomotopySphere.{0} n)
    (e : S.space ≃ₘ⟮closedModel n, 𝓡 n⟯ HandleSphere (n + 1))
    (V : CompactManifold.{0} (manifoldModel (n + 1)))
    (β : BoundaryParametrization S.toCompactManifold V)
    (κ : S.space × EuclideanHalfSpace 1 → V)
    (hκ : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ)
    (hκ0 : ∀ x, κ (x, halfLine 0 le_rfl) = β.toFun x)
    (ν : (u : HandleSphere (n + 1)) →
      TangentSpace (manifoldModel (n + 1)) (β.toFun (e.symm u)))
    (hνκ : ∀ u, (show Fin (n + 1) → ℝ from ν u) =
      mfderiv ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) κ
        (e.symm u, halfLine 0 le_rfl) (0, EuclideanSpace.single 0 1))
    {M : CompactManifold.{0} (closedModel (n + 1))} (ι : C(V, M)) (d : Disc M)
    (ιs : ContMDiff (manifoldModel (n + 1)) (closedModel (n + 1)) ∞ ι)
    (ικ : ∀ x t, 0 ≤ t → ι (κ (x, collarTime t)) =
      d.toFun (Real.exp t • (e x : EuclideanSpace ℝ (Fin (n + 1))))) :
    (∀ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ι (β.toFun (e.symm u)) = d.toFun (u : EuclideanSpace ℝ (Fin (n + 1)))) ∧
    ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      (show Fin (n + 1) → ℝ from mfderiv (manifoldModel (n + 1)) (closedModel (n + 1)) ι
        (β.toFun (e.symm u)) (ν u)) =
        mfderiv (𝓡 (n + 1)) (closedModel (n + 1)) d.toFun
          (u : EuclideanSpace ℝ (Fin (n + 1))) (u : EuclideanSpace ℝ (Fin (n + 1))) := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set i : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → V :=
    fun u => β.toFun (e.symm u) with hi_def
  have zeroTime : collarTime 0 = halfLine 0 le_rfl := by
    refine Subtype.ext ?_
    change timeCoordinate (max 0 0) = timeCoordinate 0
    rw [max_self]
  have hi : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ι (i u) = d.toFun (u : EuclideanSpace ℝ (Fin (n + 1))) := by
    intro u
    have h := ικ (e.symm u) 0 le_rfl
    rw [zeroTime, hκ0, Real.exp_zero, one_smul, e.apply_symm_apply] at h
    exact h
  refine ⟨hi, fun u => ?_⟩
  change (show Fin (n + 1) → ℝ from mfderiv (manifoldModel (n + 1)) (closedModel (n + 1)) ι (i u)
    (ν u)) = _
  set w : EuclideanSpace ℝ (Fin (n + 1)) :=
    (u : EuclideanSpace ℝ (Fin (n + 1))) with hw
  set h₀ : EuclideanHalfSpace 1 := halfLine 0 le_rfl with hh₀
  set p : S.space × EuclideanHalfSpace 1 := (e.symm u, h₀) with hp
  set G : S.space × EuclideanHalfSpace 1 → EuclideanSpace ℝ (Fin (n + 1)) :=
    fun q => Real.exp (q.2.1 0) •
      ((e q.1 : HandleSphere (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)))
    with hG
  have Gsmooth : ContMDiff ((closedModel (n)).prod (𝓡∂ 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞ G := by
    have first : ContMDiff ((closedModel (n)).prod (𝓡∂ 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) ∞
        (fun q : S.space × EuclideanHalfSpace 1 => (𝓡∂ 1) q.2) :=
      (𝓡∂ 1).contMDiff.comp contMDiff_snd
    have second : ContMDiff ((closedModel (n)).prod (𝓡∂ 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) ∞
        (fun q : S.space × EuclideanHalfSpace 1 =>
          ((e q.1 : HandleSphere (n + 1)) :
            EuclideanSpace ℝ (Fin (n + 1)))) :=
      (contMDiff_coe_sphere (m := ∞)).comp (e.contMDiff.comp contMDiff_fst)
    have scalar : ContDiff ℝ ∞ fun a : EuclideanSpace ℝ (Fin 1) => Real.exp (a 0) :=
      Real.contDiff_exp.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
    exact (scalar.contMDiff.comp first).smul second
  have value : G p = w := by
    change Real.exp 0 • ((e (e.symm u) : HandleSphere (n + 1)) :
      EuclideanSpace ℝ (Fin (n + 1))) = w
    rw [Real.exp_zero, one_smul, e.apply_symm_apply]
  have same : ι ∘ κ = d.toFun ∘ G := funext fun q => by
    have h := ικ q.1 (q.2.1 0) q.2.2
    have t : collarTime (q.2.1 0) = q.2 := by
      refine Subtype.ext ?_
      change timeCoordinate (max (q.2.1 0) 0) = q.2.1
      rw [max_eq_left q.2.2]
      exact congrArg Subtype.val (halfLine_coordinate q.2)
    rw [t] at h
    exact h
  have dG : (show EuclideanSpace ℝ (Fin (n + 1)) from
      mfderiv ((closedModel (n)).prod (𝓡∂ 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) G p
        (0, EuclideanSpace.single 0 1)) = w := by
    have curve : (G ∘ fun t : EuclideanHalfSpace 1 => (e.symm u, t)) =
        fun t : EuclideanHalfSpace 1 => Real.exp (t.1 0) • w := funext fun t => by
      change Real.exp (t.1 0) • ((e (e.symm u) : HandleSphere (n + 1)) :
        EuclideanSpace ℝ (Fin (n + 1))) = _
      rw [e.apply_symm_apply]
    have c := mfderiv_comp (I' := (closedModel (n)).prod (𝓡∂ 1))
      (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) (g := G)
      (f := fun t : EuclideanHalfSpace 1 => (e.symm u, t)) h₀
      (Gsmooth.mdifferentiableAt h1) (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    rw [curve, (hasMFDerivAt_exp_smul w).mfderiv, mfderiv_prod_right] at c
    have a := DFunLike.congr_fun c (EuclideanSpace.single 0 1)
    refine a.symm.trans ?_
    change (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 • w = w
    rw [PiLp.single_eq_same, one_smul]
  have base : κ p = i u := hκ0 (e.symm u)
  have left := mfderiv_comp (I' := manifoldModel (n + 1)) p
    (ιs.mdifferentiableAt (x := κ p) h1)
    (hκ.isLocalDiffeomorph.contMDiff.mdifferentiableAt h1)
  have right := mfderiv_comp (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1)))) p
    (d.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff.mdifferentiableAt (x := G p) h1)
    (Gsmooth.mdifferentiableAt h1)
  rw [same] at left
  have both := DFunLike.congr_fun (left.symm.trans right)
    ((0 : Fin (n) → ℝ), EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
  have move : ∀ y : V, y = i u → ∀ a : Fin (n + 1) → ℝ,
      (show Fin (n + 1) → ℝ from mfderiv (manifoldModel (n + 1))
        (closedModel (n + 1)) ι y a) =
        mfderiv (manifoldModel (n + 1)) (closedModel (n + 1)) ι (i u) a := by
    rintro y rfl a
    rfl
  have move' : ∀ (y : EuclideanSpace ℝ (Fin (n + 1))), y = w →
      ∀ a : EuclideanSpace ℝ (Fin (n + 1)),
      (show Fin (n + 1) → ℝ from mfderiv (𝓡 (n + 1))
        (closedModel (n + 1)) d.toFun y a) =
        mfderiv (𝓡 (n + 1)) (closedModel (n + 1)) d.toFun w a := by
    rintro y rfl a
    rfl
  refine (congrArg (fun a : Fin (n + 1) → ℝ =>
    (show Fin (n + 1) → ℝ from mfderiv (manifoldModel (n + 1))
      (closedModel (n + 1)) ι (i u) a)) (hνκ u)).trans ?_
  refine (move _ base _).symm.trans (both.trans ?_)
  exact (move' _ value _).trans (congrArg _ dG)

end Novikov.HomotopySphere.EvenSurgery.Closing
