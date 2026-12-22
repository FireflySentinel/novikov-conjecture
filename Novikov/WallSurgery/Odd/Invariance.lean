module

public import Novikov.WallSurgery.Odd.MiddleHandles
public import Novikov.WallSurgery.Odd.HandleSurgeries
public import Novikov.WallSurgery.Odd.SurgeryEffect
public import Novikov.WallSurgery.Normal.BordismConnected

@[expose] public section

noncomputable section

open Set Function Topology Matrix MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel IsPoincarePair)
open Novikov.SmoothCobordism (CompactManifold closedModel RelativeCobordism SurgeryTube Surgery)

universe u

section Invariance

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

theorem exists_common_invariant (hk : 3 ≤ k) (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    (P Q : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) (hP : IsConnectedMap k P.map)
    (hQ : IsConnectedMap k Q.map) (h : NormalBordant P.toNormalMap Q.toNormalMap) :
    ∃ θ, P.HasInvariant θ ∧ Q.HasInvariant θ := by
  obtain ⟨B, c, G, hG⟩ := h.exists_isConnectedMap (d := k + 1) (by omega)
  obtain ⟨B', c', G', hG', f, η, hη, hind⟩ := exists_middle_handles hk P Q hP hQ G hG
  have key : ∀ R S : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z,
      Relation.EqvGen IsMiddleSurgery R S → ∀ θ, R.HasInvariant θ ↔ S.HasInvariant θ := by
    intro R S hRS
    induction hRS with
    | rel R S hRS =>
      intro θ
      obtain ⟨θ₀, hR, hS⟩ := hRS.exists_common_invariant (by omega) hX
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rwa [hasInvariant_unique (by omega) hX h hR]
      · rwa [hasInvariant_unique (by omega) hX h hS]
    | refl R => exact fun _ => Iff.rfl
    | symm R S _ ih => exact fun θ => (ih θ).symm
    | trans R S T _ _ ih ih' => exact fun θ => (ih θ).trans (ih' θ)
  have := finite_surgeryKernel_odd P
  obtain ⟨r, g, hg⟩ := Module.Finite.exists_fin
    (R := (OrientedGroupRing w)ᵐᵒᵖ) (M := surgeryKernel w U P.map k)
  have hv : surgeryKernel w U P.map k =
      Submodule.span (OrientedGroupRing w)ᵐᵒᵖ (range fun i => (g i).1) := by
    have h := congrArg (Submodule.map (surgeryKernel w U P.map k).subtype) hg
    rw [Submodule.map_span, ← range_comp, Submodule.map_subtype_top] at h
    exact h.symm
  obtain ⟨θ, s, hθ⟩ := exists_hasStableClass (by omega) hX hP _ hv
  have hPθ : P.HasInvariant θ := by
    refine hθ.hasInvariant hP ?_
    rw [Set.Sum.elim_range, Submodule.span_union, ← hv]
    refine (sup_eq_left.2 (Submodule.span_le.2 ?_)).symm
    rintro _ ⟨i, rfl⟩
    exact zero_mem _
  exact ⟨θ, hPθ, (key P Q (eqvGen_isMiddleSurgery_of_middle_handles (by omega) P Q hP hQ G' hG' f η
    hη hind) θ).1 hPθ⟩

end Invariance

end Novikov.WallSurgery.Odd
