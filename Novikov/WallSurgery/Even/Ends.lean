module

public import Novikov.WallSurgery.Even.Defs

@[expose] public section

noncomputable section

open Set Function Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

universe u v

namespace Novikov.WallSurgery.Even

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.SmoothCobordism (CompactManifold RelativeCobordism closedModel)
open Novikov.WallSurgery.Normal

section Equivariant

variable {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y] {M N : Type u}
  [TopologicalSpace M] [TopologicalSpace N] {U : UniversalCover π Y} {φ : C(M, Y)} {ψ : C(N, Y)}

theorem homologyMap_smul_of_equivariant (f : C(Cover U φ, Cover U ψ))
    (hf : ∀ (g : π) x, f (g • x) = g • f x) (k : ℕ) (a : (OrientedGroupRing w)ᵐᵒᵖ)
    (x : Homology ℤ (Cover U φ) k) :
    (inducedMap ℤ f).homologyMap k (a • x) = a • (inducedMap ℤ f).homologyMap k x := by
  obtain ⟨b, rfl⟩ : ∃ b : MonoidAlgebra ℤ π, a = op (OrientedGroupRing.toGroupRing.symm b) :=
    ⟨OrientedGroupRing.toGroupRing a.unop, rfl⟩
  induction b using MonoidAlgebra.induction_linear with
  | zero =>
    rw [map_zero, op_zero, zero_smul, zero_smul, map_zero]
  | add b c hb hc =>
    rw [map_add, op_add, add_smul, add_smul, map_add, hb, hc]
  | single g n =>
    have e : ∀ {M : Type u} [TopologicalSpace M] (φ : C(M, Y)) (y : Homology ℤ (Cover U φ) k),
        (op (OrientedGroupRing.toGroupRing.symm (MonoidAlgebra.single g n)) :
          (OrientedGroupRing w)ᵐᵒᵖ) • y = n • deckAction U φ k g⁻¹ y := by
      intro M _ φ y
      change (MonoidAlgebra.lift ℤ (Module.End ℤ (Homology ℤ (Cover U φ) k))ᵐᵒᵖ π _
        (MonoidAlgebra.single g n)).unop y = _
      rw [MonoidAlgebra.lift_single]
      rfl
    have hc : f.comp (translate π g⁻¹) = (translate π g⁻¹ : C(Cover U ψ, Cover U ψ)).comp f :=
      ContinuousMap.ext fun x => hf g⁻¹ x
    have h : (inducedMap ℤ f).homologyMap k (deckAction U φ k g⁻¹ x) =
        deckAction U ψ k g⁻¹ ((inducedMap ℤ f).homologyMap k x) := by
      change ((inducedMap ℤ f).homologyMap k).comp
          ((inducedMap ℤ (translate π g⁻¹)).homologyMap k) x =
        ((inducedMap ℤ (translate π g⁻¹)).homologyMap k).comp
          ((inducedMap ℤ f).homologyMap k) x
      rw [← ChainMap.homologyMap_comp, ← ChainMap.homologyMap_comp, ← inducedMap_comp,
        ← inducedMap_comp, hc]
    rw [e, e, map_zsmul, h]

end Equivariant

section Ends

variable {π : Type} [Group π] {Y : Type u} [TopologicalSpace Y] (U : UniversalCover π Y)
  {ξ : ProjectionBundle Y} {k : ℕ} {P Q : NormalMap.{u} ξ (k + 1)}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism P.manifold Q.manifold B}
  (G : NormalBordism P Q c)

def lowerCover : C(Cover U P.map, Cover U G.map) :=
  ⟨fun x => ⟨(c.lower x.1.1, x.1.2), (G.map_lower x.1.1).trans x.2⟩,
    Continuous.subtype_mk ((c.lower_isSmoothEmbedding.isEmbedding.continuous.comp
      (Cover.base U P.map).continuous).prodMk (Cover.map U P.map).continuous) _⟩

def upperCover : C(Cover U Q.map, Cover U G.map) :=
  ⟨fun x => ⟨(c.upper x.1.1, x.1.2), (G.map_upper x.1.1).trans x.2⟩,
    Continuous.subtype_mk ((c.upper_isSmoothEmbedding.isEmbedding.continuous.comp
      (Cover.base U Q.map).continuous).prodMk (Cover.map U Q.map).continuous) _⟩

theorem lowerCover_smul (g : π) (x : Cover U P.map) :
    lowerCover U G (g • x) = g • lowerCover U G x :=
  rfl

theorem upperCover_smul (g : π) (x : Cover U Q.map) :
    upperCover U G (g • x) = g • upperCover U G x :=
  rfl

def IsGeneratedByEnds (w : π →* ℤˣ) (d : ℕ) : Prop :=
  ∀ z ∈ surgeryKernel w U G.map d, ∃ x ∈ surgeryKernel w U P.map d,
    ∃ y ∈ surgeryKernel w U Q.map d,
      z = (inducedMap ℤ (lowerCover U G)).homologyMap d x +
        (inducedMap ℤ (upperCover U G)).homologyMap d y

def endsRelation (w : π →* ℤˣ) (d : ℕ) :
    Submodule (OrientedGroupRing w)ᵐᵒᵖ (surgeryKernel w U P.map d × surgeryKernel w U Q.map d) where
  carrier := {p | (inducedMap ℤ (lowerCover U G)).homologyMap d p.1.1 =
    (inducedMap ℤ (upperCover U G)).homologyMap d p.2.1}
  zero_mem' := by
    change (inducedMap ℤ (lowerCover U G)).homologyMap d 0 =
      (inducedMap ℤ (upperCover U G)).homologyMap d 0
    rw [map_zero, map_zero]
  add_mem' {a b} ha hb := by
    change (inducedMap ℤ (lowerCover U G)).homologyMap d (a.1.1 + b.1.1) =
      (inducedMap ℤ (upperCover U G)).homologyMap d (a.2.1 + b.2.1)
    rw [map_add, map_add]
    exact congrArg₂ _ ha hb
  smul_mem' s p hp := by
    change (inducedMap ℤ (lowerCover U G)).homologyMap d (s • p.1.1) =
      (inducedMap ℤ (upperCover U G)).homologyMap d (s • p.2.1)
    rw [homologyMap_smul_of_equivariant _ (lowerCover_smul U G),
      homologyMap_smul_of_equivariant _ (upperCover_smul U G)]
    exact congrArg _ hp

end Ends

section Obstruction

variable {r j : ℕ} {Y : Type u} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin r → ℤ)) Y}
  {z : Chains ℤ U.space (j + 1 + j + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin r → ℤ) →* ℤˣ)

local notation "Λ" => OrientedGroupRing w

def DegreeOneNormalMap.HasKernelForm (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ j z)
    {ι : Type} (N : Wall.HermitianForm w (j + 1) ι) : Prop :=
  ∃ lam mu, IsIntersectionForm P.framing P.degreeOne.orientation
      (ContinuousLinearEquiv.refl ℝ (Fin (j + 1 + (j + 1)) → ℝ)) lam mu ∧
    ∃ b : (ι → Λ) ≃ₗ[Λᵐᵒᵖ] surgeryKernel w U P.map (j + 1),
      (∀ x y, lam (b x) (b y) = N.pairing x y) ∧ ∀ x, mu (b x) = N.selfInt x

def DegreeOneNormalMap.AddsPlanes (P Q : DegreeOneNormalMap.{u} w U (A : Set Y) ξ j z)
    (s : ℕ) : Prop :=
  ∀ lam mu, IsIntersectionForm P.framing P.degreeOne.orientation
      (ContinuousLinearEquiv.refl ℝ (Fin (j + 1 + (j + 1)) → ℝ)) lam mu →
    ∃ lam' mu', IsIntersectionForm Q.framing Q.degreeOne.orientation
        (ContinuousLinearEquiv.refl ℝ (Fin (j + 1 + (j + 1)) → ℝ)) lam' mu' ∧
      ∃ b : (surgeryKernel w U P.map (j + 1) × (Fin s ⊕ Fin s → Λ)) ≃ₗ[Λᵐᵒᵖ]
          surgeryKernel w U Q.map (j + 1),
        (∀ x y, lam' (b x) (b y) = lam x.1 y.1 +
          (Wall.HermitianForm.hyperbolic w (j + 1) s).pairing x.2 y.2) ∧
        ∀ x, mu' (b x) = mu x.1 + (Wall.HermitianForm.hyperbolic w (j + 1) s).selfInt x.2

end Obstruction

end Novikov.WallSurgery.Even
