module

public import Novikov.WallSurgery.Odd.Invariance
public import Novikov.WallSurgery.Odd.Transfer
public import Novikov.WallSurgery.Normal.BelowMiddle

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.SmoothCobordism (HandleSphere CompactManifold closedModel cobordismModel
  RelativeCobordism IsSmoothOpenEmbedding)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel Orientation DegreeOneData
  IsPoincarePair sphereClass sphereSign FramingExtendsIn twistRelations IsOrientationChain
  identityNormalMap)

universe u

section Theorem64

variable {n k : ℕ} {Y : Type u} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin n → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin n → ℤ) →* ℤˣ)

theorem exists_hasInvariant (hk : 2 ≤ k) (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) (hP : IsConnectedMap k P.map) :
    ∃ θ, P.HasInvariant θ := by
  have := finite_surgeryKernel_odd P
  obtain ⟨r, g, hg⟩ := Module.Finite.exists_fin
    (R := (OrientedGroupRing w)ᵐᵒᵖ) (M := surgeryKernel w U P.map k)
  have hv : surgeryKernel w U P.map k =
      Submodule.span (OrientedGroupRing w)ᵐᵒᵖ (range fun i => (g i).1) := by
    have h := congrArg (Submodule.map (surgeryKernel w U P.map k).subtype) hg
    rw [Submodule.map_span, ← range_comp, Submodule.map_subtype_top] at h
    exact h.symm
  obtain ⟨θ, s, hθ⟩ := exists_hasStableClass hk hX hP _ hv
  refine ⟨θ, hθ.hasInvariant hP ?_⟩
  rw [Set.Sum.elim_range, Submodule.span_union, ← hv]
  refine (sup_eq_left.2 (Submodule.span_le.2 ?_)).symm
  rintro _ ⟨i, rfl⟩
  exact zero_mem _

theorem exists_hasObstruction (hk : 2 ≤ k) (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) : ∃ θ, P.HasObstruction θ := by
  obtain ⟨Q, hPQ, hQ⟩ := exists_normalBordant_isConnectedMap P.toNormalMap (d := k) (by omega)
  obtain ⟨d, hd⟩ := nonempty_degreeOneData_of_normalBordant P.toNormalMap Q hPQ P.degreeOne
    P.isFramingOrientation
  obtain ⟨θ, hθ⟩ := exists_hasInvariant hk hX
    ({ toNormalMap := Q, degreeOne := d, isFramingOrientation := hd } :
      DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) hQ
  exact ⟨θ, _, hPQ, hθ⟩

theorem hasInvariant_eq_of_normalBordant (hk : 3 ≤ k)
    (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    (P Q : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z)
    (h : NormalBordant P.toNormalMap Q.toNormalMap)
    {θ θ' : OddLGroup w k}
    (hθ : P.HasInvariant θ) (hθ' : Q.HasInvariant θ') : θ = θ' := by
  obtain ⟨θ₀, hP₀, hQ₀⟩ := exists_common_invariant hk hX P Q hθ.1 hθ'.1 h
  exact (hasInvariant_unique (by omega) hX hθ hP₀).trans
    (hasInvariant_unique (by omega) hX hQ₀ hθ')

end Theorem64

end Novikov.WallSurgery.Odd
