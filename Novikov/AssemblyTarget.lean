module

public import Novikov.AssemblyLocalization
public import Novikov.KKOddSuspension
public import Novikov.FiniteRestrictionVanishing

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Bost.KK Bost.MeyerNest

namespace Novikov.KK

variable {G : Type} [Group G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]

theorem projectiveLiftExactFamily :
    ConeExactFamily (projectiveLift (G := G)) := by
  intro j A B f
  have ht : KKCone.coneClass.mem (KKCone.tri f) :=
    (KKCone.coneClass_mem_iff _).mpr
      ⟨_,⟨A,B,f,rfl⟩,⟨Stable.CTri.Iso.refl _⟩⟩
  obtain ⟨h₁,h₂,h₃⟩ := projectiveLift_coneExact j ht
  exact ⟨h₃,h₁,h₂⟩

theorem TrivialOnFinite.projectiveLift {X : Obj.{0} ℂ G} (h : TrivialOnFinite X)
    (j : ℤ) : Subsingleton ((projectiveLift (G := G) j).obj X) := by
  by_cases hj : j % 2 = 0
  · rw [Novikov.KK.projectiveLift,ite_eq_left hj]
    change Subsingleton (ULift.{1} ((Novikov.KK.F0Lift (G := G)).obj X))
    have := h.F0Lift
    infer_instance
  · rw [Novikov.KK.projectiveLift,ite_eq_right hj]
    change Subsingleton (ULift.{1} ((Novikov.KK.F0Lift (G := G)).obj (X.suspN 1)))
    have := h.suspendedF0Lift 1
    infer_instance

end Novikov.KK
