module

public import Novikov.CompactInductionResolution
public import Novikov.WeakPeriodicity

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Bost.KK Bost.MeyerNest

namespace Novikov.KK

universe u

variable {G : Type} [Group G] [Countable G] [TopologicalSpace G] [DiscreteTopology G]
    {X Y : Obj.{u} ℂ G}

local notation "L" => (F0Lift (G:=G))

theorem exists_resolution_iso (A : Obj.{u} ℂ G) :
    ∃ (P N : Obj.{u} ℂ G) (f : EquivHom P A), CompactGenerated P ∧ WeakMap (ofHom f) ∧
      Nonempty (N.susp ≅ KKCone.obj f) ∧ TrivialOnFinite N ∧
      ∀ n : ℕ, IsIso ((L).map ((suspensionN n).map (ofHom f))) := by
  obtain ⟨P,N,f,hP,hf,e,hN⟩ := exists_localizing_triangle A
  exact ⟨P,N,f,hP,hf,e,hN,F0Lift_inverts_suspensions hf⟩

end Novikov.KK
