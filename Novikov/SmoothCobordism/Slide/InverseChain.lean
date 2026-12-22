module

public import Novikov.SmoothCobordism.Slide.InversePairs
public import Novikov.SmoothCobordism.Slide.InverseSphere

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Matrix
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

open Whitney HandleHomology RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Novikov.Fibering Inverse

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {q s α β : ℕ}
  {x : c.total}

theorem coverProj_smul [ConnectedSpace c.total] (a : FundamentalGroup c.total x)
    (y : PathCover x) : coverProj c x (a • y) = coverProj c x y :=
  rfl

theorem exists_orientedSphereClass
    (o : ManifoldOrientation (EuclideanSpace ℝ (Fin (q + 2))) (HandleSphere (q + 3))) :
    ∃ z : Relative.Homology ℤ (∅ : Set (HandleSphere (q + 3))) (q + 2),
      (∀ w, ∃ n : ℤ, w = n • z) ∧
        ∀ y, pointRestriction q y z = (o.sign y : ℤ) • chartClass q y := by
  obtain ⟨z₀, σ, w, hgen, hres, hsign⟩ := exists_sphere_class q o
  refine ⟨(w : ℤ) • z₀, fun t => ?_, fun y => ?_⟩
  · obtain ⟨n, hn⟩ := hgen t
    refine ⟨n * w, ?_⟩
    rw [smul_smul, mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one]
    exact hn
  · have h : σ y = (w : ℤ) * (o.sign y : ℤ) := by
      rw [← hsign y, mul_assoc, ← Units.val_mul, Int.units_mul_self, Units.val_one, mul_one]
    rw [map_zsmul, hres, smul_smul, h, ← mul_assoc, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, one_mul]

def orientedSphereClass
    (o : ManifoldOrientation (EuclideanSpace ℝ (Fin (q + 2))) (HandleSphere (q + 3))) :
    Relative.Homology ℤ (∅ : Set (HandleSphere (q + 3))) (q + 2) :=
  (exists_orientedSphereClass o).choose

section Pair

variable [ConnectedSpace c.total] {ι : Type} (A U : Set c.total) (n : ℕ)

def IsPairBasis (b : ι → Relative.Homology ℤ (sublevelPair (coverProj c x) A U) n) : Prop :=
  Bijective (Finsupp.linearCombination ℤ fun y : FundamentalGroup c.total x × ι =>
    translateHom (coverProj c x) coverProj_smul A U n y.1 (b y.2))

def pairSum [Fintype ι] (a : ι → MonoidAlgebra ℤ (FundamentalGroup c.total x))
    (b : ι → Relative.Homology ℤ (sublevelPair (coverProj c x) A U) n) :
    Relative.Homology ℤ (sublevelPair (coverProj c x) A U) n :=
  ∑ j, MonoidAlgebra.lift ℤ (Module.End ℤ _) _ (translateHom (coverProj c x) coverProj_smul A U n)
    (a j) (b j)

end Pair

namespace Marking

variable {f : c.MorseFunction} {ξ : f.GradientLikeField} (m : Marking ξ q s α β x)

theorem exists_liftedSphere [ConnectedSpace c.total] (i : Fin α) :
    ∃ S : C(HandleSphere (q + 3), PathCover x),
      (∀ a, coverProj c x (S a) = m.level.incl (m.sphere i a)) ∧
        S m.spherePoint =
          ⟨m.level.incl (m.sphere i m.spherePoint), Path.Homotopic.Quotient.mk (m.arc i)⟩ := by
  have := stronglyLocallyContractibleSpace_total c
  have : PathConnectedSpace c.total := RelativeCobordism.pathConnectedSpace_total
  have : SimplyConnectedSpace (HandleSphere (q + 3)) :=
    simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)
  have : LocallyPathConnectedSpace (HandleSphere (q + 3)) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (q + 2))) _
  have hcov : IsCoveringMap (coverProj c x) :=
    (isQuotientCoveringMap_pathCover (x₀ := x)).isCoveringMap
  obtain ⟨S, ⟨h₀, hS⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
    ⟨m.level.incl ∘ m.sphere i, m.continuous_incl_sphere i⟩ m.spherePoint
    ⟨m.level.incl (m.sphere i m.spherePoint), Path.Homotopic.Quotient.mk (m.arc i)⟩ rfl
  exact ⟨S, fun a => congrFun hS a, h₀⟩

def liftedSphere [ConnectedSpace c.total] (i : Fin α) :
    C(HandleSphere (q + 3), PathCover x) :=
  (m.exists_liftedSphere i).choose

theorem proj_liftedSphere [ConnectedSpace c.total] (i : Fin α) (a : HandleSphere (q + 3)) :
    coverProj c x (m.liftedSphere i a) = m.level.incl (m.sphere i a) :=
  (m.exists_liftedSphere i).choose_spec.1 a

theorem liftedSphere_spherePoint [ConnectedSpace c.total] (i : Fin α) :
    m.liftedSphere i m.spherePoint =
      ⟨m.level.incl (m.sphere i m.spherePoint), Path.Homotopic.Quotient.mk (m.arc i)⟩ :=
  (m.exists_liftedSphere i).choose_spec.2

theorem value_incl (y : m.level.manifold) : f (m.level.incl y) = m.value := by
  have h : m.level.incl y ∈ range m.level.incl := mem_range_self y
  rwa [m.level.range_eq] at h

def attachingMap [ConnectedSpace c.total] (i : Fin α) :
    C(HandleSphere (q + 3), coverProj c x ⁻¹' (f ⁻¹' Iic m.value)) :=
  ⟨fun a => ⟨m.liftedSphere i a, show f (coverProj c x (m.liftedSphere i a)) ≤ m.value by
    rw [m.proj_liftedSphere, m.value_incl]⟩, (m.liftedSphere i).continuous.subtype_mk _⟩

def attachingClass [ConnectedSpace c.total] (i : Fin α) (A : Set c.total) :
    Relative.Homology ℤ (sublevelPair (coverProj c x) A (f ⁻¹' Iic m.value)) (q + 2) :=
  (Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3)))
    (sublevelPair (coverProj c x) A (f ⁻¹' Iic m.value)) (m.attachingMap i)
    (mapsTo_empty _ _)).homologyMap (q + 2) (orientedSphereClass (m.orient i))

theorem attachingClass_eq_cycleClass [ConnectedSpace c.total] (i : Fin α)
    {a : Chains ℤ (HandleSphere (q + 3)) (q + 2)}
    (h₁ : (supportedComplex ℤ (∅ : Set (HandleSphere (q + 3)))).projection.f (q + 2) a ∈
      (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycles (q + 2))
    (h₂ : ∀ y, pointRestriction q y
        ((Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycleClass _ h₁) =
      ((m.orient i).sign y : ℤ) • chartClass q y) (A : Set c.total) :
    ∃ h : (supportedComplex ℤ (sublevelPair (coverProj c x) A (f ⁻¹' Iic m.value))).projection.f
        (q + 2) (push ℤ (m.attachingMap i) (q + 2) a) ∈
          (Relative.complex ℤ (sublevelPair (coverProj c x) A (f ⁻¹' Iic m.value))).cycles (q + 2),
      m.attachingClass i A =
        (Relative.complex ℤ (sublevelPair (coverProj c x) A (f ⁻¹' Iic m.value))).cycleClass _ h := by
  have horient : orientedSphereClass (m.orient i) =
      (Relative.complex ℤ (∅ : Set (HandleSphere (q + 3)))).cycleClass _ h₁ := by
    refine (bijective_pointRestriction q m.spherePoint).1 ?_
    rw [h₂]
    exact (exists_orientedSphereClass (m.orient i)).choose_spec.2 m.spherePoint
  have hmap : MapsTo (m.attachingMap i) (∅ : Set (HandleSphere (q + 3)))
      (sublevelPair (coverProj c x) A (f ⁻¹' Iic m.value)) := mapsTo_empty _ _
  have h₃ := (Relative.inducedMap ℤ _ _ (m.attachingMap i) hmap).maps_cycles h₁
  have h₄ := ChainMap.homologyMap_cycleClass (Relative.inducedMap ℤ _ _ (m.attachingMap i) hmap)
    h₁
  refine ⟨h₃, ?_⟩
  change (Relative.inducedMap ℤ _ _ (m.attachingMap i) hmap).homologyMap (q + 2)
    (orientedSphereClass (m.orient i)) = _
  rw [horient]
  exact h₄

end Marking

end Novikov.SmoothCobordism.Slide
