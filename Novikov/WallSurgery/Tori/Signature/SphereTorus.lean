module

public import Novikov.ClosedFundamentalClass
public import Novikov.ProjectiveProductManifold
public import Novikov.SymmetricSignatureNaturality
public import Novikov.HomotopySphere.StandardSphere
public import Novikov.WallSurgery.Tori.Normal.TorusManifold
public import Novikov.WallSurgery.Tori.Signature.TopClass
public import Novikov.WallSurgery.Tori.Signature.SphereTorusChart

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace CategoryTheory
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open HomotopySphere (orientedSphereCharts northChart southChart transition_data
  isManifold_orientedSphereCharts)

variable {k n : ℕ}

theorem exists_sphereTorusManifold (k n : ℕ) :
    ∃ (_ : ChartedSpace (Fin (k + n + 1) → ℝ) (SphereModel k × Torus n))
      (z : integralHomology (TopCat.of (SphereModel k × Torus n)) (k + n + 1)),
      ∀ x : TopCat.of (SphereModel k × Torus n),
        ∃ e : localIntegralHomology (TopCat.of (SphereModel k × Torus n)) x (k + n + 1) ≃ₗ[ℤ] ℤ,
          e (localIntegralHomologyMap _ x (k + n + 1) z) = 1 := by
  let j : Fin (k + 1) := 0
  let := orientedSphereCharts (k + 1) j
  have := isManifold_orientedSphereCharts j
  have hs : PositivelyOriented (k + 1) (SphereModel k) := fun e he e' he' z hz =>
    (transition_data j e he e' he' z hz).2
  have h : (k + 1) + n = k + n + 1 := by omega
  let := productChartedSpace h (X := SphereModel k) (Y := Torus n)
  have hp := productChartedSpace_positive h (X := SphereModel k) (Y := Torus n) hs
    (torus_positivelyOriented n)
  exact ⟨inferInstance, exists_orientedIntegralFundamentalClass (k + n + 1)
    (TopCat.of (SphereModel k × Torus n)) hp⟩

theorem preconnectedSpace_sphereModel (k : ℕ) : PreconnectedSpace (SphereModel k) := by
  refine isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere ?_ _ _)
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast Nat.le_add_left 2 k

theorem sphereTorusReflection_homology (a : Homology ℤ (SphereModel k × Torus n) (k + n + 1)) :
    (inducedMap ℤ (sphereTorusReflection k n : C(SphereModel k × Torus n,
      SphereModel k × Torus n))).homologyMap (k + n + 1) a = -a := by
  obtain ⟨_, -⟩ := exists_sphereTorusManifold k n
  have := preconnectedSpace_sphereModel k
  set r : C(SphereModel k × Torus n, SphereModel k × Torus n) :=
    (sphereTorusReflection k n : C(SphereModel k × Torus n, SphereModel k × Torus n)) with hr
  set g : C(Fin (k + n + 1) → ℝ, SphereModel k × Torus n) :=
    ⟨sphereTorusChart k n, continuous_sphereTorusChart k n⟩ with hg
  have hgo : IsOpenEmbedding g := isOpenEmbedding_of_injective_chartedSpace _
    (continuous_sphereTorusChart k n) (injective_sphereTorusChart k n)
  set R : C(Fin (k + n + 1) → ℝ, Fin (k + n + 1) → ℝ) :=
    (reflectionEquiv (k + n) : C(Fin (k + n + 1) → ℝ, Fin (k + n + 1) → ℝ)) with hR
  have hR0 : R 0 = 0 := map_zero (reflectionEquiv (k + n))
  have hrg : r.comp g = g.comp R := ContinuousMap.ext fun v =>
    (sphereTorusChart_reflection v).symm
  have hrx : r (g 0) = g 0 := by
    have h := DFunLike.congr_fun hrg 0
    change r (g 0) = g (R 0) at h
    rwa [hR0] at h
  have hg0 : MapsTo g ({0}ᶜ : Set (Fin (k + n + 1) → ℝ)) ({g 0}ᶜ : Set _) :=
    mapsTo_compl_point g hgo.injective 0
  have hrm : MapsTo r ({g 0}ᶜ : Set (SphereModel k × Torus n)) ({g 0}ᶜ : Set _) :=
    fun y hy c => hy ((sphereTorusReflection k n).injective (c.trans hrx.symm))
  have hpre : ({0}ᶜ : Set (Fin (k + n + 1) → ℝ)) = g ⁻¹' ({g 0}ᶜ) := by
    ext v
    exact ⟨fun hv => hg0 hv, fun hv c => hv (congrArg g c)⟩
  have hcov : range g ∪ ({g 0}ᶜ : Set (SphereModel k × Torus n)) = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y = g 0
    · exact Or.inl ⟨0, hy.symm⟩
    · exact Or.inr hy
  have hex := relativeExcision_of_preimage g hpre hg0 isOpen_compl_singleton hgo hcov
  obtain ⟨β, hβ⟩ := (hex (k + n + 1)).2 (localRestriction (k + n + 1) (g 0) a)
  have key : localRestriction (k + n + 1) (g 0) ((inducedMap ℤ r).homologyMap (k + n + 1) a) =
      -localRestriction (k + n + 1) (g 0) a := by
    have h₁ : localRestriction (k + n + 1) (g 0) ((inducedMap ℤ r).homologyMap (k + n + 1) a) =
        (Relative.inducedMap ℤ ({g 0}ᶜ : Set (SphereModel k × Torus n)) ({g 0}ᶜ : Set _) r
          hrm).homologyMap (k + n + 1) (localRestriction (k + n + 1) (g 0) a) := by
      obtain ⟨u, hu, rfl⟩ := (singularComplex ℤ (SphereModel k × Torus n)).exists_representative
        (k + n + 1) a
      unfold localRestriction
      erw [ChainMap.homologyMap_cycleClass]
    rw [h₁, ← hβ, relativeInducedMap_comp]
    have hRm : MapsTo R ({0}ᶜ : Set (Fin (k + n + 1) → ℝ)) ({0}ᶜ : Set _) :=
      mapsTo_punctured (reflectionEquiv (k + n))
    have h₂ : ∀ (q : C(Fin (k + n + 1) → ℝ, SphereModel k × Torus n))
        (hq : MapsTo q ({0}ᶜ : Set (Fin (k + n + 1) → ℝ)) ({g 0}ᶜ : Set _)), q = g.comp R →
        (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (k + n + 1) → ℝ)) ({g 0}ᶜ : Set _) q
          hq).homologyMap (k + n + 1) β =
        (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (k + n + 1) → ℝ)) ({g 0}ᶜ : Set _) (g.comp R)
          (hg0.comp hRm)).homologyMap (k + n + 1) β := by
      intro q hq e
      subst e
      rfl
    rw [h₂ _ _ hrg, ← relativeInducedMap_comp R g hRm hg0]
    exact (congrArg _ (relative_reflection (k + n) β)).trans (map_neg _ β)
  refine eq_neg_of_add_eq_zero_left (eq_zero_of_localRestriction_eq_zero _ (g 0) ?_)
  rw [map_add, key, neg_add_cancel]

def sphereTorusManifold (k n : ℕ) : ClosedOrientedManifold.{0} (k + n + 1) where
  space := TopCat.of (SphereModel k × Torus n)
  hausdorff := inferInstanceAs (T2Space (SphereModel k × Torus n))
  compact := inferInstanceAs (CompactSpace (SphereModel k × Torus n))
  secondCountable := inferInstanceAs (SecondCountableTopology (SphereModel k × Torus n))
  charts := (exists_sphereTorusManifold k n).choose
  fundamentalClass := (exists_sphereTorusManifold k n).choose_spec.choose
  localOrientation := (exists_sphereTorusManifold k n).choose_spec.choose_spec

theorem pathConnectedSpace_sphereTorus (k n : ℕ) :
    PathConnectedSpace (SphereModel k × Torus n) := by
  have : PathConnectedSpace (SphereModel k) := by
    refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ _ zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.le_add_left 2 k
  infer_instance

theorem complexSymmetricSignature_sphereTorusManifold_neg {G : Type} [Group G]
    (f : TopCat.of (Torus n) ⟶ classifyingSpace G) (a : ℤ) (ha : IsUnit a) :
    complexSymmetricSignature (unitOrientation (sphereTorusManifold k n) a ha)
        (TopCat.ofHom (ContinuousMap.snd : C(SphereModel k × Torus n, Torus n)) ≫ f) =
      complexSymmetricSignature (unitOrientation (sphereTorusManifold k n) (-a) ha.neg)
        (TopCat.ofHom (ContinuousMap.snd : C(SphereModel k × Torus n, Torus n)) ≫ f) := by
  have h : OrientationPreserving (unitOrientation (sphereTorusManifold k n) (-a) ha.neg)
      (unitOrientation (sphereTorusManifold k n) a ha)
      (sphereTorusReflection k n).toHomotopyEquiv := by
    refine orientationPreserving_unitOrientation (sphereTorusManifold k n)
      (sphereTorusManifold k n) _ a (-a) ha ha.neg ?_
    have e : (inducedMap ℤ (sphereTorusReflection k n).toHomotopyEquiv.toFun).homologyMap
        (k + n + 1) (sphereTorusManifold k n).homologyClass =
          -(sphereTorusManifold k n).homologyClass :=
      sphereTorusReflection_homology _
    exact (congrArg (a • ·) e).trans ((smul_neg _ _).trans (neg_smul _ _).symm)
  exact complexSymmetricSignature_natural (M := unitOrientation (sphereTorusManifold k n) (-a) ha.neg)
    (M' := unitOrientation (sphereTorusManifold k n) a ha)
    (f := TopCat.ofHom (ContinuousMap.snd : C(SphereModel k × Torus n, Torus n)) ≫ f)
    (sphereTorusReflection k n).toHomotopyEquiv h

theorem complexSymmetricSignature_unitOrientation_neg_of_sphereTorus {G : Type} [Group G]
    (M : ClosedOrientedManifold.{0} (k + n + 1))
    (ψ : ContinuousMap.HomotopyEquiv M.space (SphereModel k × Torus n))
    (f : TopCat.of (Torus n) ⟶ classifyingSpace G) (e : ℤ) (he : IsUnit e) :
    complexSymmetricSignature (unitOrientation M e he)
        (TopCat.ofHom (ContinuousMap.snd.comp ψ.toFun) ≫ f) =
      complexSymmetricSignature (unitOrientation M (-e) he.neg)
        (TopCat.ofHom (ContinuousMap.snd.comp ψ.toFun) ≫ f) := by
  have := pathConnectedSpace_sphereTorus k n
  have : PathConnectedSpace M.space := pathConnectedSpace_of_homotopyEquivalence ψ
  have : PathConnectedSpace (sphereTorusManifold k n).space := pathConnectedSpace_sphereTorus k n
  obtain ⟨m, hm, h₁⟩ := exists_isUnit_homologyClass M (sphereTorusManifold k n) ψ
  have nat : ∀ (e : ℤ) (he : IsUnit e),
      complexSymmetricSignature (unitOrientation M e he)
          (TopCat.ofHom (ContinuousMap.snd.comp ψ.toFun) ≫ f) =
        complexSymmetricSignature (unitOrientation (sphereTorusManifold k n) (e * m) (he.mul hm))
          (TopCat.ofHom (ContinuousMap.snd : C(SphereModel k × Torus n, Torus n)) ≫ f) := by
    intro e he
    have h : OrientationPreserving (unitOrientation (sphereTorusManifold k n) (e * m) (he.mul hm))
        (unitOrientation M e he) ψ := by
      refine orientationPreserving_unitOrientation M (sphereTorusManifold k n) ψ e (e * m) he
        (he.mul hm) ?_
      rw [h₁, smul_smul]
    exact complexSymmetricSignature_natural
      (M := unitOrientation (sphereTorusManifold k n) (e * m) (he.mul hm))
      (M' := unitOrientation M e he)
      (f := TopCat.ofHom (ContinuousMap.snd : C(SphereModel k × Torus n, Torus n)) ≫ f) ψ h
  have e' : ∀ (a b : ℤ) (ha : IsUnit a) (hb : IsUnit b), a = b →
      complexSymmetricSignature (unitOrientation (sphereTorusManifold k n) a ha)
          (TopCat.ofHom (ContinuousMap.snd : C(SphereModel k × Torus n, Torus n)) ≫ f) =
        complexSymmetricSignature (unitOrientation (sphereTorusManifold k n) b hb)
          (TopCat.ofHom (ContinuousMap.snd : C(SphereModel k × Torus n, Torus n)) ≫ f) := by
    rintro a b ha hb rfl
    rfl
  rw [nat e he, nat (-e) he.neg, complexSymmetricSignature_sphereTorusManifold_neg f (e * m)
    (he.mul hm)]
  exact e' _ _ _ _ (neg_mul e m).symm

end Novikov.WallSurgery.Tori
