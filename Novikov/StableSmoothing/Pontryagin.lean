module

public import Novikov.PontryaginTangentComparison
public import Novikov.SmoothPontryagin
public import Novikov.StableSmoothing.RationalEquivalence

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Simplicial

namespace Novikov.StableSmoothing

open Novikov.PontryaginDef

theorem exists_stableOrthogonal_pontryaginClass (i : ℕ) :
    ∃ Q : simplicialFreeCohomology stableOrthogonalBundleClassifyingSimplicialSet (4*(i+1)),
      ∀ r, simplicialClassPullback (torusStableOrthogonalClassifying r) (4*(i+1)) Q =
        simplicialFreeCohomologyClass (torusElementaryPontryaginCochain r (i+1)) := by
  obtain ⟨c,hc,hn⟩ := exists_linearNormalizedPontryagin i
  let u (d : ℕ) : orthogonalBundleClassifyingSimplicialSet d ⟶ monoidClassifying (OrthogonalMatrices d) :=
    simplicialMonoidClassifyingSpace_map (singularOrthogonalFiberHomeomorphisms_matrices d).hom
  let v (d : ℕ) : monoidClassifying (OrthogonalMatrices d) ⟶ orthogonalBundleClassifyingSimplicialSet d :=
    simplicialMonoidClassifyingSpace_map (singularOrthogonalFiberHomeomorphisms_matrices d).inv
  let w (d : ℕ) := monoidClassifyingMap (orthogonalToLinear d)
  have huv (d : ℕ) : u d ≫ v d = 𝟙 (orthogonalBundleClassifyingSimplicialSet d) := by
    refine (simplicialMonoidClassifyingSpace_map_comp _ _).symm.trans ?_
    rw [Iso.hom_inv_id]
    exact simplicialMonoidClassifyingSpace_map_identity _
  have hvu (d : ℕ) : v d ≫ u d = 𝟙 (monoidClassifying (OrthogonalMatrices d)) := by
    refine (simplicialMonoidClassifyingSpace_map_comp _ _).symm.trans ?_
    rw [Iso.inv_hom_id]
    exact simplicialMonoidClassifyingSpace_map_identity _
  let b (d : ℕ) : simplicialCochains (orthogonalBundleClassifyingSimplicialSet d) (4*(i+1)) :=
    cochainPullback (u d ≫ w d) (linearCocycle c d)
  have hb (d : ℕ) : simplicialCoboundary (b d) = 0 :=
    cochainPullback_cocycle _ _ (linearCocycle_closed hc d)
  have hbc (d : ℕ) : cochainPullback (orthogonalBundleClassifying_stabilize d) (b (d+1)) = b d := by
    have h₁ : orthogonalBundleClassifying_stabilize d ≫ u (d+1) =
        u d ≫ monoidClassifyingMap (orthogonalStabilize d) :=
      square_transport (huv d) (hvu (d+1)) (orthogonalStabilize_classifying_square d)
    have h₂ : monoidClassifyingMap (orthogonalStabilize d) ≫ w (d+1) =
        w d ≫ monoidClassifyingMap (linearStabilize d) := by
      dsimp only [w]
      rw [←monoidClassifyingMap_comp,←monoidClassifyingMap_comp,orthogonalToLinear_stabilize]
    have h₃ : orthogonalBundleClassifying_stabilize d ≫ u (d+1) ≫ w (d+1) =
        (u d ≫ w d) ≫ monoidClassifyingMap (linearStabilize d) := by
      rw [←Category.assoc,h₁,Category.assoc,h₂,Category.assoc]
    change cochainPullback (orthogonalBundleClassifying_stabilize d ≫ u (d+1) ≫ w (d+1))
      (linearCocycle c (d+1)) = cochainPullback (u d ≫ w d) (linearCocycle c d)
    rw [h₃]
    change cochainPullback (u d ≫ w d)
      (cochainPullback (monoidClassifyingMap (linearStabilize d)) (linearCocycle c (d+1))) = _
    rw [linearCocycle_stabilize hc]
  obtain ⟨Q,hQ⟩ := exists_colimit_class (T := orthogonalBundleClassifyingSimplicialSet)
    orthogonalBundleClassifying_stabilize (4*i+3) b hb hbc
  refine ⟨Q,fun r => ?_⟩
  have h₁ : torusStableOrthogonalClassifying r = torusRotationClassifying r ≫ v (2*r) ≫
      colimit.ι (Functor.ofSequence orthogonalBundleClassifying_stabilize) (2*r) := by
    have h₂ : monoidClassifyingMap (unitaryRealificationHom r) ≫ v (2*r) =
        unitaryRealificationClassifying r := by
      have hr : singularTopologicalMonoid_map (unitaryRealificationHom r).toMonoidHom
          (unitaryRealificationHom r).continuous_toFun ≫
          (singularOrthogonalFiberHomeomorphisms_matrices (2*r)).inv = unitaryRealificationSingular r := by
        apply NatTrans.ext
        funext q
        apply MonCat.hom_ext
        apply MonoidHom.ext
        intro f
        apply Subtype.ext
        apply Subtype.ext
        apply Homeomorph.ext
        intro z
        let f' : C(SimplexWeight q.unop,UnitaryMatrices r) := f
        change (z.1,(unitaryRealificationMatrix r (f' z.1)).val.mulVec z.2) =
          (z.1,unitaryRealifiedAction (f' z.1) z.2)
        exact Prod.ext rfl (unitaryRealificationMatrix_mulVec r (f' z.1) z.2)
      exact (simplicialMonoidClassifyingSpace_map_comp _ _).symm.trans
        (congrArg simplicialMonoidClassifyingSpace_map hr)
    have h₃ : torusRotationClassifying r ≫ v (2*r) = torusOrthogonalClassifying r :=
      ((Category.assoc _ _ _).trans (congrArg (fun m => torusDiagonalClassifying r ≫ m) h₂)).trans
        (torusOrthogonalClassifying_realification r)
    unfold torusStableOrthogonalClassifying
    rw [←h₃]
    exact Category.assoc _ _ _
  rw [h₁]
  refine (simplicialClassPullback_comp _ _ _ _).symm.trans ?_
  refine (congrArg _ (simplicialClassPullback_comp _ _ _ _).symm).trans ?_
  refine (congrArg (fun z => simplicialClassPullback (torusRotationClassifying r) (4*(i+1))
    (simplicialClassPullback (v (2*r)) (4*(i+1)) z)) (hQ (2*r))).trans ?_
  have h₂ : v (2*r) ≫ u (2*r) ≫ w (2*r) = w (2*r) := by
    rw [←Category.assoc,hvu,Category.id_comp]
  dsimp only [b]
  rw [←simplicialClassPullback_classes (u (2*r) ≫ w (2*r)) _ (linearCocycle_closed hc (2*r)),
    simplicialClassPullback_comp (v (2*r)),h₂,simplicialClassPullback_comp]
  exact linearCocycle_torus i hc hn r

theorem exists_normalizedGermPontryagin (i : ℕ) :
    ∃ c : StableCochain (4*(i+1)), IsStableCocycle c ∧ NormalizedPontryagin i c := by
  obtain ⟨Q,hQ⟩ := exists_stableOrthogonal_pontryaginClass i
  obtain ⟨P,hP⟩ := (bijective_simplicialClassPullback_orthogonalToGerm (4*(i+1))).surjective Q
  let φ := simplicialCohomologyRepresentative P
  have hφ : simplicialCoboundary φ = 0 := simplicialCohomologyRepresentative_cocycle P
  refine ⟨stableCochainOfGlobal φ,stableCochainOfGlobal_closed φ hφ,fun r => ?_⟩
  have h₁ : simplicialFreeCohomologyClass (cochainPullback (torusStableGermClassifying r) φ) =
      simplicialFreeCohomologyClass (torusElementaryPontryaginCochain r (i+1)) := by
    rw [←simplicialClassPullback_classes _ _ hφ,simplicialFreeCohomologyClass_representative,
      ←torusStableGermClassifying_factor]
    change simplicialClassPullback (torusStableOrthogonalClassifying r ≫ orthogonalToGerm) _ P = _
    rw [←simplicialClassPullback_comp,hP,hQ]
  obtain ⟨a,ha⟩ := exists_coboundary_of_equal_simplicialClass (q := 4*i+3)
    (cochainPullback (torusStableGermClassifying r) φ) (torusElementaryPontryaginCochain r (i+1))
    (cochainPullback_cocycle _ _ hφ) (torusElementaryPontryaginCochain_closed r (i+1)) h₁
  refine ⟨fun p => a p.toAdditive,fun p g _ hg => ?_⟩
  have h₂ : GermEquivalent g p.rotationGerms := fun j k => by
    filter_upwards [hg j k,p.rotationGerms_isRotation j k] with z h h'
    exact h.trans h'.symm
  have h₃ : stableCochainOfGlobal φ (2*r) g =
      cochainPullback (torusStableGermClassifying r) φ p.toAdditive := by
    unfold stableCochainOfGlobal
    rw [GermBarSimplex.arrows_congr h₂,p.rotationGerms_arrows]
    rfl
  rw [h₃]
  exact congrFun ha p.toAdditive

theorem germPontryagin_classes_eq (i : ℕ) {c c' : StableCochain (4*(i+1))}
    (hc : IsStableCocycle c) (hn : NormalizedPontryagin i c)
    (hc' : IsStableCocycle c') (hn' : NormalizedPontryagin i c') :
    simplicialFreeCohomologyClass (stableCochainDesc c' hc') =
      simplicialFreeCohomologyClass (stableCochainDesc c hc) := by
  apply (bijective_simplicialClassPullback_orthogonalToGerm (4*(i+1))).injective
  apply stableOrthogonal_torus_detection (4*(i+1))
  funext r
  have h : torusStableOrthogonalClassifying r ≫ orthogonalToGerm = torusStableGermClassifying r :=
    torusStableGermClassifying_factor r
  change simplicialClassPullback (torusStableOrthogonalClassifying r) _
      (simplicialClassPullback orthogonalToGerm _ _) =
    simplicialClassPullback (torusStableOrthogonalClassifying r) _
      (simplicialClassPullback orthogonalToGerm _ _)
  rw [simplicialClassPullback_comp,simplicialClassPullback_comp,h,
    normalizedPontryagin_restrict i r c' hc' hn',normalizedPontryagin_restrict i r c hc hn]

end Novikov.StableSmoothing
