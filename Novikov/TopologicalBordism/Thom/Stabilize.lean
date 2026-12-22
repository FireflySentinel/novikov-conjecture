module

public import Novikov.TopologicalBordism.RationalOrientation
public import Novikov.RealizationSubcomplex

@[expose] public section

noncomputable section

open CategoryTheory Opposite Set Topology
open OAI.Topology.SingularHomology OAI.AlgebraicGeometry.CycleClass.Geometric
open Novikov.RealizationComparison (homologyπ_eq_zero_iff)
open scoped Simplicial

namespace Novikov

theorem preservesLocalOrientation_of_localDegree_eq_one {k : ℕ}
    (h : RealFiber k ≃ₜ RealFiber k) (h0 : h 0 = 0)
    (f : C(Fin k → ℝ, Fin k → ℝ)) (hf : PunctureMap f) (hfh : ∀ v, f v = h v)
    (hδ : localDegree f hf = 1) : PreservesLocalOrientation h h0 := by
  let X : TopCat.{0} := TopCat.of (Fin k → ℝ)
  let U : Set X := ({0}ᶜ : Set (Fin k → ℝ))
  let F : X ⟶ X := TopCat.ofHom f
  let z := modelChain k
  have hz := modelChain_cycle k
  have h₁ : (Relative.complex ℤ ({0}ᶜ : Set (Fin k → ℝ))).cycleClass _
      ((Relative.inducedMap ℤ _ _ f hf).maps_cycles hz) =
      (Relative.complex ℤ ({0}ᶜ : Set (Fin k → ℝ))).cycleClass _ hz := by
    refine Eq.trans (b := localStandardClass k) ?_ (modelChain_class k).symm
    refine Eq.trans ?_ ((punctureHomologyMap_eq_localDegree_smul f hf (localStandardClass k)).trans
      (by rw [hδ, one_smul]))
    rw [← modelChain_class k]
    rfl
  obtain ⟨β, hβ⟩ := ((Relative.complex ℤ ({0}ᶜ : Set (Fin k → ℝ))).cycleClass_eq_iff _ _).mp h₁
  obtain ⟨b, hb⟩ := (Chains.supportedComplex ℤ
    ({0}ᶜ : Set (Fin k → ℝ))).shortExact.surjective (k + 1) β
  set a := Chains.push ℤ f k z - z - Chains.boundary ℤ k b with ha
  have haS : a ∈ Chains.supportedIn ℤ ({0}ᶜ : Set (Fin k → ℝ)) k := by
    refine (Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin k → ℝ))).projection_eq_zero_iff.mp ?_
    have e : (Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin k → ℝ))).projection.f k
        (Chains.boundary ℤ k b) =
        (Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin k → ℝ))).projection.f k
          (Chains.push ℤ f k z - z) := by
      have h₀ : (Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin k → ℝ))).projection.f k
          (Chains.boundary ℤ k b) = (Relative.complex ℤ ({0}ᶜ : Set (Fin k → ℝ))).d k β := by
        rw [← hb]
        exact (Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin k → ℝ))).projection.comm k b
      exact h₀.trans (hβ.trans
        (map_sub ((Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin k → ℝ))).projection.f k) _ _).symm)
    exact (map_sub ((Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin k → ℝ))).projection.f k)
      _ _).trans (sub_eq_zero.mpr e.symm)
  set w := relativeRationalization X U k z with hw
  have hpush : relativePairDegreeMap F U U k w =
      w + relativeSingularBoundary U k (relativeRationalization X U (k + 1) b) := by
    have e : Chains.push ℤ f k z = z + Chains.boundary ℤ k b + a := by
      rw [ha]
      abel
    rw [hw, ← relativeRationalization_push F U U hf]
    change relativeRationalization X U k (Chains.push ℤ f k z) = _
    rw [e, map_add, map_add, (relativeRationalization_eq_zero_iff X U k a).mpr haS, add_zero]
    exact congrArg₂ (· + ·) rfl (relativeRationalization_boundary X U k b).symm
  have hcyc : (relativeSingularComplex (X := X) U).d k ((ComplexShape.down ℕ).next k) w = 0 := by
    cases k with
    | zero =>
      rw [(relativeSingularComplex (X := X) U).shape 0 _ (by simp)]
      rfl
    | succ j =>
      rw [ChainComplex.next_nat_succ, relativeSingularComplex_d]
      change relativeSingularBoundary U j w = 0
      rw [hw, relativeRationalization_boundary]
      exact (relativeRationalization_eq_zero_iff X U j _).mpr
        ((Chains.supportedComplex ℤ U).projection_mem_cycles.mp hz)
  let C := relativeSingularComplex (X := X) U
  let c : C.cycles k := C.cyclesMk w _ rfl hcyc
  have hc : C.iCycles k c = w := C.i_cyclesMk w _ rfl hcyc
  have hmap : fiberRelativeMap h h0 = relativePairComplexMap F U U hf := by
    have e : (TopCat.ofHom ⟨h, h.continuous⟩ : X ⟶ X) = F :=
      TopCat.hom_ext (ContinuousMap.ext fun v => (hfh v).symm)
    unfold fiberRelativeMap
    congr 1
  have hcm : C.iCycles k (HomologicalComplex.cyclesMap (fiberRelativeMap h h0) k c) =
      relativePairDegreeMap F U U k w := by
    have e := ConcreteCategory.congr_hom
      (HomologicalComplex.cyclesMap_i (fiberRelativeMap h h0) k) c
    change C.iCycles k (HomologicalComplex.cyclesMap (fiberRelativeMap h h0) k c) =
      (fiberRelativeMap h h0).f k (C.iCycles k c) at e
    rw [e, hc, hmap]
    rfl
  have hfix : HomologicalComplex.homologyMap (fiberRelativeMap h h0) k (C.homologyπ k c) =
      C.homologyπ k c := by
    have e := ConcreteCategory.congr_hom
      (HomologicalComplex.homologyπ_naturality (fiberRelativeMap h h0) k) c
    change HomologicalComplex.homologyMap (fiberRelativeMap h h0) k (C.homologyπ k c) =
      C.homologyπ k (HomologicalComplex.cyclesMap (fiberRelativeMap h h0) k c) at e
    refine e.trans (sub_eq_zero.mp ?_)
    refine (map_sub (C.homologyπ k).hom _ _).symm.trans ((homologyπ_eq_zero_iff C k _).mpr ?_)
    refine ⟨relativeRationalization X U (k + 1) b, ?_⟩
    change (relativeSingularComplex (X := X) U).d (k + 1) k (relativeRationalization X U (k + 1) b) = _
    rw [relativeSingularComplex_d]
    change relativeSingularBoundary U k (relativeRationalization X U (k + 1) b) =
      C.iCycles k (HomologicalComplex.cyclesMap (fiberRelativeMap h h0) k c - c)
    rw [map_sub, hcm, hc]
    exact ((congrArg (· - w) hpush).trans (add_sub_cancel_left _ _)).symm
  have hne : C.homologyπ k c ≠ 0 := by
    intro hzero
    obtain ⟨y', hy⟩ := (homologyπ_eq_zero_iff C k c).mp hzero
    let y : relativeSingularDegree U (k + 1) := y'
    rw [hc] at hy
    change (relativeSingularComplex (X := X) U).d (k + 1) k y = w at hy
    rw [relativeSingularComplex_d] at hy
    change relativeSingularBoundary U k y = w at hy
    obtain ⟨N, hN, d, hd⟩ := exists_integerFreeChain_multiple (S := TopCat.toSSet.obj X) (k + 1)
      y.val
    set e := integerFreeChainToOAI X (k + 1) d with he
    have hre : relativeRationalization X U (k + 1) e = (N : ℚ) • y := by
      have h1 : relativeRationalization X U (k + 1) e =
          relativeSingularProject U (k + 1) (integerFreeChainToRational (k + 1) d) := by
        change relativeSingularProject U (k + 1) (integerFreeChainToRational (k + 1)
          ((integerFreeChainToOAI X (k + 1)).symm (integerFreeChainToOAI X (k + 1) d))) = _
        rw [LinearEquiv.symm_apply_apply]
      rw [h1, hd, map_smul, basisProjection_retract]
    have hfinal : (N : ℤ) • z - Chains.boundary ℤ k e ∈ Chains.supportedIn ℤ U k := by
      refine (relativeRationalization_eq_zero_iff X U k _).mp ?_
      rw [map_sub, map_zsmul, ← relativeRationalization_boundary, hre, map_smul, hy, ← hw,
        ← Int.cast_smul_eq_zsmul ℚ, Int.cast_natCast, sub_self]
    have hN0 : (N : ℤ) • localStandardClass k = 0 := by
      rw [← modelChain_class k]
      have hcy : (Chains.supportedComplex ℤ ({0}ᶜ : Set (Fin k → ℝ))).projection.f k
          ((N : ℤ) • z) ∈ (Relative.complex ℤ ({0}ᶜ : Set (Fin k → ℝ))).cycles k :=
        modelChain_smul_cycle k N
      have h0' := relative_cycleClass_eq_zero_of_decomposition ({0}ᶜ : Set (Fin k → ℝ)) k
        ((N : ℤ) • z) hcy e ((N : ℤ) • z - Chains.boundary ℤ k e) hfinal
        (add_sub_cancel _ _).symm
      refine Eq.trans ?_ h0'
      change (N : ℤ) • (Relative.complex ℤ _).quotientMap k ⟨_, modelChain_cycle k⟩ =
        (Relative.complex ℤ _).quotientMap k ⟨_, hcy⟩
      rw [← map_zsmul]
      exact congrArg _ (Subtype.ext (map_zsmul _ (N : ℤ) (modelChain k)).symm)
    have hN1 := congrArg (RealLocalHomology.Cycles.topEquiv k) hN0
    rw [map_zsmul, localStandardClass, LinearEquiv.apply_symm_apply, map_zero, smul_eq_mul,
      mul_one] at hN1
    exact hN (by exact_mod_cast hN1)
  unfold PreservesLocalOrientation
  refine ModuleCat.hom_ext (LinearMap.ext fun x => ?_)
  have hspan := (finrank_eq_one_iff_of_nonzero' (C.homologyπ k c) hne).mp (by
    refine (euclideanLocalHomologyTopEquiv k).finrank_eq.trans (Module.finrank_self ℚ))
  obtain ⟨q, rfl⟩ := hspan x
  change HomologicalComplex.homologyMap (fiberRelativeMap h h0) k (q • C.homologyπ k c) =
    q • C.homologyπ k c
  rw [map_smul, hfix]

def snocHomeomorph {k : ℕ} (h : RealFiber k ≃ₜ RealFiber k) : RealFiber (k + 1) ≃ₜ RealFiber (k + 1) where
  toFun v := Fin.snoc (h (Fin.init v)) (v (Fin.last k))
  invFun v := Fin.snoc (h.symm (Fin.init v)) (v (Fin.last k))
  left_inv v := by
    change Fin.snoc (h.symm (Fin.init (Fin.snoc (α := fun _ => ℝ) (h (Fin.init v)) (v (Fin.last k)))))
      (Fin.snoc (α := fun _ => ℝ) (h (Fin.init v)) (v (Fin.last k)) (Fin.last k)) = v
    rw [Fin.init_snoc, Fin.snoc_last, h.symm_apply_apply, Fin.snoc_init_self]
  right_inv v := by
    change Fin.snoc (h (Fin.init (Fin.snoc (α := fun _ => ℝ) (h.symm (Fin.init v)) (v (Fin.last k)))))
      (Fin.snoc (α := fun _ => ℝ) (h.symm (Fin.init v)) (v (Fin.last k)) (Fin.last k)) = v
    rw [Fin.init_snoc, Fin.snoc_last, h.apply_symm_apply, Fin.snoc_init_self]
  continuous_toFun := Continuous.finSnoc
    (h.continuous.comp (continuous_pi fun i => continuous_apply i.castSucc))
    (continuous_apply (Fin.last k))
  continuous_invFun := Continuous.finSnoc
    (h.symm.continuous.comp (continuous_pi fun i => continuous_apply i.castSucc))
    (continuous_apply (Fin.last k))

theorem snocHomeomorph_zero {k : ℕ} (h : RealFiber k ≃ₜ RealFiber k) (h0 : h 0 = 0) :
    snocHomeomorph h 0 = 0 := by
  have e : (Fin.init (α := fun _ => ℝ) (0 : RealFiber (k + 1)) : RealFiber k) = 0 := rfl
  funext i
  change Fin.snoc (α := fun _ => ℝ) (h (Fin.init (α := fun _ => ℝ) (0 : RealFiber (k + 1)))) (0 : ℝ) i = 0
  rw [e, h0]
  induction i using Fin.lastCases with
  | last => exact Fin.snoc_last (α := fun _ => ℝ) _ _
  | cast i => exact Fin.snoc_castSucc (α := fun _ => ℝ) _ _ i

theorem preservesLocalOrientation_snoc {k : ℕ} (h : RealFiber k ≃ₜ RealFiber k) (h0 : h 0 = 0)
    (hh : PreservesLocalOrientation h h0) :
    PreservesLocalOrientation (snocHomeomorph h) (snocHomeomorph_zero h h0) := by
  let f : C(Fin k → ℝ, Fin k → ℝ) := ⟨h, h.continuous⟩
  have hf : PunctureMap f := mapsTo_compl_zero h h0
  let g : C(Fin (k + 1) → ℝ, Fin (k + 1) → ℝ) := ⟨snocHomeomorph h, (snocHomeomorph h).continuous⟩
  have hg : PunctureMap g := mapsTo_compl_zero _ (snocHomeomorph_zero h h0)
  refine preservesLocalOrientation_of_localDegree_eq_one _ _ g hg (fun _ => rfl) ?_
  have hrot (u : Fin (k + 1) → ℝ) : g u = coordinatePerm (finRotate (k + 1))
      (consMap f (coordinatePerm (finRotate (k + 1)).symm u)) := by
    let v := coordinatePerm (finRotate (k + 1)).symm u
    have h0v : v 0 = u (Fin.last k) := by
      refine congrArg u ((finRotate (k + 1)).symm_apply_eq.mpr ?_)
      rw [finRotate_apply, Fin.last_add_one]
    have htail : Fin.tail v = Fin.init u := by
      funext i
      refine congrArg u ((finRotate (k + 1)).symm_apply_eq.mpr ?_)
      rw [finRotate_apply, Fin.coeSucc_eq_succ]
    funext i
    change Fin.snoc (α := fun _ => ℝ) (h (Fin.init u)) (u (Fin.last k)) i =
      Fin.cons (α := fun _ => ℝ) (v 0) (f (Fin.tail v)) (finRotate (k + 1) i)
    rw [h0v, htail, finRotate_apply]
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last, Fin.last_add_one, Fin.cons_zero]
    | cast i =>
      rw [Fin.snoc_castSucc, Fin.coeSucc_eq_succ, Fin.cons_succ]
      rfl
  refine (localDegree_conj (finRotate (k + 1)) (consMap f) g (punctureMap_consMap hf) hg
    hrot).trans ((localDegree_consMap f hf).trans
      (localDegree_eq_one_of_preservesLocalOrientation h h0 hh f hf fun _ => rfl))

theorem snocHomeomorph_snoc {k : ℕ} (h : RealFiber k ≃ₜ RealFiber k) (v : RealFiber k) (s : ℝ) :
    snocHomeomorph h (Fin.snoc v s) = Fin.snoc (h v) s := by
  change Fin.snoc (α := fun _ => ℝ) (h (Fin.init (α := fun _ => ℝ) (Fin.snoc (α := fun _ => ℝ) v s)))
    (Fin.snoc (α := fun _ => ℝ) v s (Fin.last k)) = Fin.snoc (α := fun _ => ℝ) (h v) s
  rw [Fin.init_snoc, Fin.snoc_last]

def orientationPreservingStabilize (X : Type) [TopologicalSpace X] (k : ℕ) :
    orientationPreservingGroup X k →* orientationPreservingGroup X (k + 1) :=
  ((FiberHomeomorphism.realStabilize (X := X) k).comp
    (orientationPreservingGroup X k).subtype).codRestrict _ fun f x => by
      have e : fiberAt (FiberHomeomorphism.realStabilize k f.val) x =
          snocHomeomorph (fiberAt f.val x) := Homeomorph.ext fun _ => rfl
      change PreservesLocalOrientation (fiberAt (FiberHomeomorphism.realStabilize k f.val) x)
        (fiberAt_zero _ x)
      have h := preservesLocalOrientation_snoc (fiberAt f.val x) (fiberAt_zero f.val x) (f.property x)
      revert h
      generalize fiberAt_zero (FiberHomeomorphism.realStabilize k f.val) x = h0
      revert h0
      rw [e]
      exact fun _ h => h

def singularOrientedStabilize (k : ℕ) :
    singularOrientedFiberHomeomorphisms k ⟶ singularOrientedFiberHomeomorphisms (k + 1) where
  app n := MonCat.ofHom (orientationPreservingStabilize (SimplexWeight n.unop) k)
  naturality _ _ f := by
    refine MonCat.hom_ext (MonoidHom.ext fun e => Subtype.ext ?_)
    exact DFunLike.congr_fun
      (FiberHomeomorphism.realStabilize_changeBase k (simplexWeightsMap f.unop)).symm e.val

def orientedClassifyingStabilize (k : ℕ) :
    orientedBundleClassifyingSimplicialSet k ⟶ orientedBundleClassifyingSimplicialSet (k + 1) :=
  simplicialMonoidClassifyingSpace_map (singularOrientedStabilize k)

def orientedBaseStabilize (k : ℕ) : C(OrientedBase k, OrientedBase (k + 1)) :=
  ⟨realizationModelMap (orientedClassifyingStabilize k),
    realizationModelMap_continuous (orientedClassifyingStabilize k)⟩

theorem orientedTransition_stabilize (k : ℕ) {m n : SimplexCategory} (α : m ⟶ n)
    (x : (orientedBundleClassifyingSimplicialSet k).obj (op n)) (t : Delta m) (v : RealFiber k)
    (s : ℝ) :
    (orientedUniversalTwist (k + 1)).transition α ((orientedClassifyingStabilize k).app (op n) x) t
        (Fin.snoc v s) =
      Fin.snoc ((orientedUniversalTwist k).transition α x t v) s := by
  have e : (orientedUniversalTwist (k + 1)).transition α
        ((orientedClassifyingStabilize k).app (op n) x) t =
      snocHomeomorph ((orientedUniversalTwist k).transition α x t) :=
    Homeomorph.ext fun _ => rfl
  rw [e]
  exact snocHomeomorph_snoc _ v s

def orientedTotalStabilizeRaw (k : ℕ) (s : ℝ) (r : (orientedUniversalTwist k).Raw) :
    (orientedUniversalTwist (k + 1)).Total :=
  (orientedUniversalTwist (k + 1)).point r.1 ((orientedClassifyingStabilize k).app (op r.1) r.2.1)
    r.2.2.1 (Fin.snoc r.2.2.2 s)

theorem orientedTotalStabilizeRaw_glue (k : ℕ) (s : ℝ) (a b : (orientedUniversalTwist k).Raw)
    (h : (orientedUniversalTwist k).Glue a b) :
    orientedTotalStabilizeRaw k s a = orientedTotalStabilizeRaw k s b := by
  cases h with
  | step α x t v =>
    have hx := ConcreteCategory.congr_hom ((orientedClassifyingStabilize k).naturality α.op) x
    refine Eq.trans ?_ ((orientedUniversalTwist (k + 1)).point_step α
      ((orientedClassifyingStabilize k).app (op _) x) t (Fin.snoc v s))
    rw [orientedTransition_stabilize]
    exact congrArg (fun y => (orientedUniversalTwist (k + 1)).point _ y t
      (Fin.snoc ((orientedUniversalTwist k).transition α x t v) s)) hx

def orientedTotalStabilize (k : ℕ) :
    C((orientedUniversalTwist k).Total × ℝ, (orientedUniversalTwist (k + 1)).Total) :=
  ⟨fun p => Quot.lift (orientedTotalStabilizeRaw k p.2) (orientedTotalStabilizeRaw_glue k p.2) p.1, by
    refine (isQuotientMap_quot_mk (r := (orientedUniversalTwist k).Glue)).continuous_lift_prod_left ?_
    change Continuous fun p : (Σ n : SimplexCategory,
        Σ _ : (orientedBundleClassifyingSimplicialSet k).obj (op n), Delta n × RealFiber k) × ℝ =>
      orientedTotalStabilizeRaw k p.2 p.1
    refine Homeomorph.sigmaProdDistrib.symm.comp_continuous_iff'.mp ?_
    refine continuous_sigma fun n => ?_
    refine Homeomorph.sigmaProdDistrib.symm.comp_continuous_iff'.mp ?_
    refine continuous_sigma fun x => ?_
    change Continuous fun a : (Delta n × RealFiber k) × ℝ =>
      (orientedUniversalTwist (k + 1)).point n ((orientedClassifyingStabilize k).app (op n) x) a.1.1
        (Fin.snoc (α := fun _ => ℝ) a.1.2 a.2)
    exact ((orientedUniversalTwist (k + 1)).continuous_point n _).comp
      ((continuous_fst.comp continuous_fst).prodMk
        (Continuous.finSnoc (continuous_snd.comp continuous_fst) continuous_snd))⟩

end Novikov
