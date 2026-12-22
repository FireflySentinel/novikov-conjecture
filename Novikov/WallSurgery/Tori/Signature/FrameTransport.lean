module

public import Novikov.WallSurgery.Even.Defs

@[expose] public section

noncomputable section

open Set Function Topology

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Even (UniversalCover BundleOrientation IsNormalFrame)
open _root_.Novikov.WallSurgery.Normal (ProjectionBundle)

section Transport

universe v

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {U : UniversalCover π Y}

def pullbackOrientation {w : π →* ℤˣ} (ξ : ProjectionBundle Y) (f : C(Y, Y))
    (g : U.space → U.space) (gc : Continuous g) (hg : ∀ u, U.proj (g u) = f (U.proj u))
    (ge : ∀ (a : π) u, g (a • u) = a • g u) (ε : BundleOrientation w U ξ) :
    BundleOrientation w U (ξ.pullback f) where
  sign u β := ε.sign (g u) β
  frame_change u β k h := ε.frame_change (g u) β k (by
    rw [hg]
    exact h)
  isLocallyConstant := by
    let t : {p : U.space × ((Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) //
          IsNormalFrame (ξ.pullback f) (U.proj p.1) p.2} →
        {p : U.space × ((Fin ξ.rank → ℝ) →L[ℝ] (Fin ξ.amb → ℝ)) //
          IsNormalFrame ξ (U.proj p.1) p.2} :=
      fun p => ⟨(g p.1.1, p.1.2), by
        change IsNormalFrame ξ (U.proj (g p.1.1)) p.1.2
        rw [hg]
        exact p.2⟩
    have tc : Continuous t :=
      ((gc.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _
    exact ε.isLocallyConstant.comp_continuous tc
  equivariant a u β h := by
    rw [ge]
    exact ε.equivariant a (g u) β (by
      rw [hg]
      exact h)

theorem frameSign_pullback (ξ₀ ξ₁ : ProjectionBundle Y) (S : Y ≃ₜ Y) (g g' : U.space → U.space)
    (g'c : Continuous g') (hg' : ∀ u, U.proj (g' u) = S.symm (U.proj u))
    (g'e : ∀ (a : π) u, g' (a • u) = a • g' u) (inv : ∀ u, g' (g u) = u)
    (hg : ∀ u, U.proj (g u) = S (U.proj u))
    (F : ((Fin ξ₀.rank → ℝ) →L[ℝ] (Fin ξ₀.amb → ℝ)) →
      (Fin ξ₁.rank → ℝ) →L[ℝ] (Fin ξ₁.amb → ℝ))
    (good : Y → Prop)
    (frames : ∀ (ε : BundleOrientation 1 U (ξ₀.pullback ⟨S.symm, S.symm.continuous⟩))
        (ε' : BundleOrientation 1 U ξ₁), ∃ δ : ℤˣ, ∀ u : U.space, good (U.proj u) → ∀ β,
      IsNormalFrame (ξ₀.pullback ⟨S.symm, S.symm.continuous⟩) (U.proj u) β →
        (ξ₁.proj (U.proj u)).comp (F β) = F β ∧ ε'.sign u (F β) = δ * ε.sign u β)
    (ε₀ : BundleOrientation 1 U ξ₀) (ε₁ : BundleOrientation 1 U ξ₁) :
    ∃ δ : ℤˣ, ∀ u : U.space, good (S (U.proj u)) → ∀ β, IsNormalFrame ξ₀ (U.proj u) β →
      ε₁.sign (g u) ((ξ₁.proj (U.proj (g u))).comp (F β)) = δ * ε₀.sign u β := by
  obtain ⟨δ, hδ⟩ := frames
    (pullbackOrientation ξ₀ ⟨S.symm, S.symm.continuous⟩ g' g'c hg' g'e ε₀) ε₁
  refine ⟨δ, fun u hu β hβ => ?_⟩
  have hu' : good (U.proj (g u)) := by
    rw [hg]
    exact hu
  have hβ' : IsNormalFrame (ξ₀.pullback ⟨S.symm, S.symm.continuous⟩) (U.proj (g u)) β := by
    change IsNormalFrame ξ₀ (S.symm (U.proj (g u))) β
    rw [hg, S.symm_apply_apply]
    exact hβ
  obtain ⟨flat, sgn⟩ := hδ (g u) hu' β hβ'
  have s : (pullbackOrientation ξ₀ ⟨S.symm, S.symm.continuous⟩ g' g'c hg' g'e ε₀).sign (g u) β =
      ε₀.sign u β := congrArg (fun x => ε₀.sign x β) (inv u)
  exact (congrArg (ε₁.sign (g u)) flat).trans (sgn.trans (congrArg (δ * ·) s))

end Transport

end Novikov.WallSurgery.Tori
