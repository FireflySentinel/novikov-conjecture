module

public import Novikov.HomotopySphere.Framed.Parallelizable.FillingEmbedding
public import Novikov.HomotopySphere.Framed.Parallelizable.FillingFrame
public import Novikov.HomotopySphere.Framed.Parallelizable.FillingPerturb
public import Novikov.HomotopySphere.Framed.Parallelizable.FillingCollar
public import Novikov.HomotopySphere.Framed.Parallelizable.FillingInterior
public import Novikov.HomotopySphere.Framed.Parallelizable.FillingLocal
public import Novikov.HomotopySphere.Framed.Parallelizable.FillingInjective
public import Novikov.HomotopySphere.Framed.Parallelizable.FillingTube
public import Novikov.HomotopySphere.Framed.Parallelizable.FillingClass

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff unitInterval Topology.Homotopy RealInnerProductSpace

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization IsSmoothOpenEmbedding)

namespace Framed

theorem one_mem_of_filling {n : ℕ} (hn : 1 ≤ n) (M : OrientedHomotopySphere.{u} n)
    (V : CompactManifold.{u} (manifoldModel (n + 1)))
    (β : BoundaryParametrization M.toCompactManifold V) (hV : IsParallelizable V) :
    (1 : StableStem n) ∈ pontryaginThomSet M := by
  obtain ⟨k, hk⟩ : ∃ k, k = n + 2 := ⟨_, rfl⟩
  obtain ⟨j₀, hj, hjinj, hjd, hjc⟩ :=
    exists_cube_embedding (n := n) (M := M.space) (n + k) (by omega)
  obtain ⟨c, f, δ, hc, hc0, hfs, hfinj, hfd, hδ, hfc, hfcube, hfI, hf0, hf1⟩ :=
    exists_embeddedFilling hn (by omega : n + k = 2 * n + 2) M V β hj hjinj hjd hjc
  have := M.pathConnectedSpace hn
  have : Nonempty M.space := PathConnectedSpace.nonempty
  have : Nonempty V := ⟨β (Classical.arbitrary M.space)⟩
  obtain ⟨Pn, B, C, cl, hBc, hC0, hcl0, hC, hlow, hPB, hPdf, hhor⟩ :=
    exists_normalFrame_filling hk rfl M V hV hc hj hfs hfd hδ hfc
  obtain ⟨δ', A₀, A, hδ'0, hδ'δ, hA₀s, hAs, hAcol, htr⟩ :=
    exists_collaredPerturbation M V hc hδ hBc hC0 hcl0 hC hlow hPB hhor
  have hcol : ∀ x (s : EuclideanHalfSpace 1) (v : Fin k → ℝ), s.1 0 ≤ 2 * δ' →
      f (c (x, s)) + A (c (x, s)) v = (j₀ x + A₀ x v, s.1 0) := by
    intro x s v hs
    rw [hfc x s (by linarith), hAcol x s hs]
    exact Prod.ext rfl (add_zero _)
  have hzero₀ := exists_collarSum_partialDiffeomorph rfl M V β hc0 hj hjd hfs hδ hfc hδ'0 hA₀s
    hAcol hPdf htr
  have hint := exists_open_injOn_interior rfl V hfs hfd hAs hPdf htr
  have hlocal := exists_open_injOn_relative M V β hc hc0 hδ'0
    (Ψ₀ := fun p => j₀ p.1 + A₀ p.1 p.2) (Ψ := fun p => f p.1 + A p.1 p.2) hcol hzero₀ hint
  obtain ⟨ρ, hρ, hSinj, hSgood, hSH, hsub₂⟩ :=
    exists_radius_injOn M V hc (β := β) hc0 hj hjc hfs hfinj hfI hf0 hδ'0 hA₀s hAs hcol hzero₀
      hlocal
  have hinj₀ : ∀ x y (a b : Fin k → ℝ), ‖a‖ < ρ → ‖b‖ < ρ →
      j₀ x + A₀ x a = j₀ y + A₀ y b → x = y ∧ a = b := by
    intro x y a b ha hb h
    have h3 : f (c (x, halfLine 0 le_rfl)) + A (c (x, halfLine 0 le_rfl)) a =
        f (c (y, halfLine 0 le_rfl)) + A (c (y, halfLine 0 le_rfl)) b := by
      rw [hcol x _ _ (show (0 : ℝ) ≤ 2 * δ' by positivity),
        hcol y _ _ (show (0 : ℝ) ≤ 2 * δ' by positivity), h]
    have h4 := hSinj (x₁ := (c (x, halfLine 0 le_rfl), a)) ⟨mem_univ _, mem_ball_zero_iff.2 ha⟩
      (x₂ := (c (y, halfLine 0 le_rfl), b)) ⟨mem_univ _, mem_ball_zero_iff.2 hb⟩ h3
    obtain ⟨h5, h6⟩ := Prod.mk.inj h4
    exact ⟨(Prod.mk.inj (hc.isOpenEmbedding.injective h5)).1, h6⟩
  obtain ⟨comp, uncomp, r, Fr, hcompn, huc, hrange'o, huncompd, hcomp0, hcubeF⟩ :=
    exists_framedEmbedding_of_radius hn (by omega : 1 ≤ k) M hj hA₀s hρ hsub₂ hinj₀
  have : NeZero (n + k) := ⟨by omega⟩
  have : Nonempty (Fin (n + k)) := ⟨⟨0, by omega⟩⟩
  have hfinal := cls_pontryaginThomLoop_of_radius M V (β := β) hc0 hfs hδ hfc hfcube hfI hf0 hf1
    hδ'0 hAs hcol hρ hSinj hSgood hSH hcompn huc hrange'o huncompd hcomp0 r Fr hcubeF
  subst hk
  have h2 : (1 : StableStem n) = Quotient.mk _ GenLoop.const := HomotopyGroup.one_def
  exact ⟨Fr, hfinal.trans h2.symm⟩

end Framed

end Novikov.HomotopySphere
