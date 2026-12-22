module

public import Novikov.WallSurgery.Tori.Signature.Bordism

@[expose] public section

noncomputable section

open CategoryTheory Set Function Topology
open OAI.Topology.SingularHomology
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

attribute [local instance] ClosedOrientedManifold.charts

open PontryaginDef

variable {d : ℕ}

theorem cupNumber_eq_of_fundamentalClass {Z : TopCat.{0}} [T2Space Z] [CompactSpace Z]
    [SecondCountableTopology Z] {A : Set Z} [ChartedSpace (Fin (d + 1) → ℝ) (↥(Aᶜ))]
    [IsManifold 𝓘(ℝ, Fin (d + 1) → ℝ) ∞ (↥(Aᶜ))] (K : ManifoldCollar Z A)
    (Q : ClosedOrientedManifold.{0} d) (hQ : IsSmoothAtlas Q) (h : Q.space ≅ TopCat.of A)
    (hK : IsSmoothCollar K Q h) (X P Y : ClosedOrientedManifold.{0} d)
    (hX : IsSmoothAtlas X) (hP : IsSmoothAtlas P) (hY : IsSmoothAtlas Y)
    (inX : X.space ⟶ Q.space) (inP : P.space ⟶ Q.space) (inY : Y.space ⟶ Q.space)
    (hinX : IsOpenEmbedding inX) (hinP : IsOpenEmbedding inP) (hinY : IsOpenEmbedding inY)
    (hsX : IsLocalDiffeomorph 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ inX)
    (hsP : IsLocalDiffeomorph 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ inP)
    (hsY : IsLocalDiffeomorph 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ inY)
    (ε : ℤ)
    (hom : rationalHomologyMap (inY ≫ h.hom ≫ singularSubspaceIncl A) d Y.rationalFundamentalClass =
      rationalHomologyMap (inX ≫ h.hom ≫ singularSubspaceIncl A) d X.rationalFundamentalClass +
        (ε : ℚ) • rationalHomologyMap (inP ≫ h.hom ≫ singularSubspaceIncl A) d
          P.rationalFundamentalClass)
    {T : TopCat.{0}} (g : Z ⟶ T) (k i : ℕ) (hk : k + 4 * i = d) (x : rationalCohomology T k)
    (LX : rationalCohomology X.space (4 * i)) (hLX : IsSmoothHirzebruchLClass X i LX)
    (LP : rationalCohomology P.space (4 * i)) (hLP : IsSmoothHirzebruchLClass P i LP)
    (LY : rationalCohomology Y.space (4 * i)) (hLY : IsSmoothHirzebruchLClass Y i LY) :
    rationalCupProduct Y.space k (4 * i) d hk
        (rationalCohomologyMap (inY ≫ h.hom ≫ singularSubspaceIncl A ≫ g) k x) LY
        Y.rationalFundamentalClass =
      rationalCupProduct X.space k (4 * i) d hk
          (rationalCohomologyMap (inX ≫ h.hom ≫ singularSubspaceIncl A ≫ g) k x) LX
          X.rationalFundamentalClass +
        (ε : ℚ) * rationalCupProduct P.space k (4 * i) d hk
          (rationalCohomologyMap (inP ≫ h.hom ≫ singularSubspaceIncl A ≫ g) k x) LP
          P.rationalFundamentalClass := by
  obtain ⟨LQ, hLQ, -⟩ := isSmoothHirzebruchLClass_existsUnique Q hQ i
  obtain ⟨c, hc⟩ := exists_collaredLClass_extension K Q h hQ hK i LQ hLQ
  have key (M : ClosedOrientedManifold.{0} d) (hM : IsSmoothAtlas M) (inM : M.space ⟶ Q.space)
      (hinM : IsOpenEmbedding inM)
      (hsM : IsLocalDiffeomorph 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) ∞ inM)
      (LM : rationalCohomology M.space (4 * i)) (hLM : IsSmoothHirzebruchLClass M i LM) :
      rationalCupProduct M.space k (4 * i) d hk
          (rationalCohomologyMap (inM ≫ h.hom ≫ singularSubspaceIncl A ≫ g) k x) LM
          M.rationalFundamentalClass =
        rationalCupProduct Z k (4 * i) d hk (rationalCohomologyMap g k x) c
          (rationalHomologyMap (inM ≫ h.hom ≫ singularSubspaceIncl A) d
            M.rationalFundamentalClass) := by
    have hr := isSmoothHirzebruchLClass_restrict inM hinM hM hQ hsM i LQ hLQ
    have hu := (isSmoothHirzebruchLClass_existsUnique M hM i).unique hr hLM
    have hcL : rationalCohomologyMap (inM ≫ h.hom ≫ singularSubspaceIncl A) (4 * i) c = LM := by
      rw [← hu, ← hc]
      exact LinearMap.ext fun v =>
        congrArg c (LinearMap.congr_fun (rationalHomologyMap_comp _ _ _) v)
    have hx : rationalCohomologyMap (inM ≫ h.hom ≫ singularSubspaceIncl A) k
          (rationalCohomologyMap g k x) =
        rationalCohomologyMap (inM ≫ h.hom ≫ singularSubspaceIncl A ≫ g) k x :=
      LinearMap.ext fun v =>
        (congrArg x (LinearMap.congr_fun (rationalHomologyMap_comp _ _ _) v)).symm
    have he : rationalCohomologyMap (inM ≫ h.hom ≫ singularSubspaceIncl A) d
          (rationalCupProduct Z k (4 * i) d hk (rationalCohomologyMap g k x) c) =
        rationalCupProduct M.space k (4 * i) d hk
          (rationalCohomologyMap (inM ≫ h.hom ≫ singularSubspaceIncl A ≫ g) k x) LM := by
      refine (rationalCupProduct_pullback _ _ _ _ _ _ _).trans ?_
      rw [hx, hcL]
    exact (LinearMap.congr_fun he M.rationalFundamentalClass).symm
  rw [key Y hY inY hinY hsY LY hLY, key X hX inX hinX hsX LX hLX, key P hP inP hinP hsP LP hLP,
    hom, map_add, map_smul, smul_eq_mul]

end Novikov.WallSurgery.Tori
