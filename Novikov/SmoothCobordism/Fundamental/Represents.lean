module

public import Novikov.SmoothCobordism.Slide.Presentation
public import Novikov.SmoothCobordism.Slide.InversePairs
public import Novikov.SmoothCobordism.Slide.InverseSphere
public import Novikov.SmoothCobordism.HandleHomology.Disc

@[expose] public section

noncomputable section

open Set Function Filter Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

universe u

open Novikov.Fibering HandleHomology Whitney Inverse

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField} {q s α β : ℕ} {x : c.total}

def sphereIncl (n : ℕ) : C(HandleSphere n, Disc n) :=
  ⟨fun y => ⟨y.1, Metric.sphere_subset_closedBall y.2⟩, continuous_subtype_val.subtype_mk _⟩

def coverDeck (g : FundamentalGroup c.total x) :
    C(PathCover x, PathCover x) :=
  have := stronglyLocallyContractibleSpace_total c
  ⟨fun a => g • a, continuous_const_smul g⟩

theorem mapsTo_coverDeck (A : Set c.total) (g : FundamentalGroup c.total x) :
    MapsTo (coverDeck g) (coverProj c x ⁻¹' A) (coverProj c x ⁻¹' A) := fun _ h => h

def coverAct (A : Set c.total) (n : ℕ) (g : FundamentalGroup c.total x) :
    Relative.Homology ℤ (coverProj c x ⁻¹' A) n →ₗ[ℤ]
      Relative.Homology ℤ (coverProj c x ⁻¹' A) n :=
  (Relative.inducedMap ℤ _ _ (coverDeck g) (mapsTo_coverDeck A g)).homologyMap n

def coverCombination (A : Set c.total) (n : ℕ) {ι : Type*} [Fintype ι]
    (u : ι → MonoidAlgebra ℤ (FundamentalGroup c.total x))
    (e : ι → Relative.Homology ℤ (coverProj c x ⁻¹' A) n) :
    Relative.Homology ℤ (coverProj c x ⁻¹' A) n :=
  ∑ i, (u i).coeff.sum fun g a => a • coverAct A n g (e i)

namespace Marking

def IsCoreMap (m : Marking ξ q s α β x) (i : Fin α) (F : C(Disc (q + 3), PathCover x)) : Prop :=
  (∀ (y : HandleSphere (q + 3)) (ρ : Path m.spherePoint y),
      F (sphereIncl _ y) = ⟨m.level.incl (m.sphere i y),
        .mk ((m.arc i).trans (ρ.map (m.continuous_incl_sphere i)))⟩) ∧
    ∀ z, (F z).1 ∈ ξ.leftHandSet (m.high i) ∧ m.value ≤ f (F z).1

def IsSphereCycle (m : Marking ξ q s α β x) (i : Fin α)
    (a : Chains ℤ (HandleSphere (q + 3)) (q + 2)) : Prop :=
  ∃ h : (Submodule.Quotient.mk a : (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).M
      (q + 2)) ∈ (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycles (q + 2),
    ∀ y, pointRestriction q y
        ((Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycleClass _ h) =
      ((m.orient i).sign y : ℤ) • chartClass q y

def IsCoreClass (m : Marking ξ q s α β x) (i : Fin α)
    (e : Relative.Homology ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value}) (q + 3)) : Prop :=
  ∃ (F : C(Disc (q + 3), PathCover x)) (a : Chains ℤ (HandleSphere (q + 3)) (q + 2))
      (d : Chains ℤ (Disc (q + 3)) (q + 3)),
    m.IsCoreMap i F ∧ m.IsSphereCycle i a ∧
      boundary ℤ (q + 2) d = push ℤ (sphereIncl (q + 3)) (q + 2) a ∧
      ∃ h : (Submodule.Quotient.mk (push ℤ F (q + 3) d) :
          (Relative.complex ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value})).M (q + 3)) ∈
            (Relative.complex ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value})).cycles (q + 3),
        e = (Relative.complex ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value})).cycleClass _ h

theorem mapsTo_lower_level (m : Marking ξ q s α β x) :
    MapsTo (ContinuousMap.id (PathCover x)) (coverProj c x ⁻¹' range c.lower)
      (coverProj c x ⁻¹' {y | f y ≤ m.value}) := fun a ha => by
  change f (coverProj c x a) ≤ m.value
  rw [(f.eq_zero_iff _).2 ha]
  exact m.value_pos.le

def toLevel (m : Marking ξ q s α β x) (n : ℕ) :
    Relative.Homology ℤ (coverProj c x ⁻¹' range c.lower) n →ₗ[ℤ]
      Relative.Homology ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value}) n :=
  (Relative.inducedMap ℤ _ _ (ContinuousMap.id (PathCover x)) m.mapsTo_lower_level).homologyMap n

def Represents (m : Marking ξ q s α β x)
    (u : Fin α → MonoidAlgebra ℤ (FundamentalGroup c.total x))
    (z : Relative.Homology ℤ (coverProj c x ⁻¹' range c.lower) (q + 3)) : Prop :=
  ∃ e : Fin α → Relative.Homology ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value}) (q + 3),
    (∀ i, m.IsCoreClass i (e i)) ∧ m.toLevel (q + 3) z = coverCombination _ (q + 3) u e

end Marking

end Novikov.SmoothCobordism.Slide
