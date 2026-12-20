module

public import Novikov.ManifoldPoincareDuality
public import Novikov.HomologyConnectingClass
public import Novikov.FreeCapClass

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial Topology

namespace Novikov

universe u

variable {X : TopCat.{u}}

def relativeBoundaryHomology (A : Set X) (n : ℕ) : (relativeSingularComplex A).homology (n+1) →ₗ[ℚ] rationalHomology (TopCat.of A) n :=
  (freeSingularHomologyIso (TopCat.of A) n).toLinearEquiv.toLinearMap.comp (relativeHomologyConnecting A n).hom

def relativeBoundaryCohomology (A : Set X) (n : ℕ) : rationalCohomology (TopCat.of A) n →ₗ[ℚ] relativeCohomology A (n+1) :=
  (relativeCohomologyDualEquiv A (n+1)).symm.toLinearMap.comp (relativeBoundaryHomology A n).dualMap

set_option backward.isDefEq.respectTransparency false in
theorem relativeBoundaryHomology_exact (A : Set X) (n : ℕ) :
    LinearMap.range (relativeBoundaryHomology A n) = LinearMap.ker (rationalHomologyMap (singularSubspaceIncl A) n) := by
  let e := (freeSingularHomologyIso (TopCat.of A) n).toLinearEquiv
  let g := (homologyMap (singularSubspaceChainMap A) n).hom
  have h := relativeSingularHomology_exact_subspace A n
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker] at h
  change LinearMap.range (relativeHomologyConnecting A n).hom = LinearMap.ker g at h
  have hn (a : _) : rationalHomologyMap (singularSubspaceIncl A) n (e a) = (freeSingularHomologyIso X n).hom (g a) :=
    (ConcreteCategory.congr_hom (freeSingularHomologyIso_natural (singularSubspaceIncl A) n) a).symm
  ext v
  rw [LinearMap.mem_range,LinearMap.mem_ker]
  constructor
  · rintro ⟨z,rfl⟩
    change rationalHomologyMap (singularSubspaceIncl A) n (e ((relativeHomologyConnecting A n) z)) = 0
    rw [hn,show g ((relativeHomologyConnecting A n) z) = 0 from LinearMap.mem_ker.mp (h ▸ LinearMap.mem_range_self _ z),map_zero]
  · intro hv
    let a := e.symm v
    have ha : g a = 0 := by
      apply (freeSingularHomologyIso X n).toLinearEquiv.injective
      change (freeSingularHomologyIso X n).hom (g a) = (freeSingularHomologyIso X n).hom 0
      rw [←hn,map_zero,show e a = v from e.apply_symm_apply v,hv]
    have ha' : a ∈ LinearMap.range (relativeHomologyConnecting A n).hom := h.symm ▸ LinearMap.mem_ker.mpr ha
    obtain ⟨z,hz⟩ := ha'
    exact ⟨z,(congrArg e hz).trans (e.apply_symm_apply v)⟩

set_option backward.isDefEq.respectTransparency false in
theorem relativeBoundaryCohomology_exact (A : Set X) (n : ℕ) :
    LinearMap.range (rationalCohomologyMap (singularSubspaceIncl A) n) = LinearMap.ker (relativeBoundaryCohomology A n) := by
  rw [rationalCohomologyMap,LinearMap.range_dualMap_eq_dualAnnihilator_ker,←relativeBoundaryHomology_exact]
  ext b
  rw [LinearMap.mem_ker,Submodule.mem_dualAnnihilator]
  constructor
  · intro hb
    apply (relativeCohomologyDualEquiv A (n+1)).injective
    rw [map_zero]
    ext z
    change relativeCohomologyDualEquiv A (n+1) ((relativeCohomologyDualEquiv A (n+1)).symm _) z = 0
    rw [LinearEquiv.apply_symm_apply]
    exact hb _ (LinearMap.mem_range_self _ z)
  · intro hb y hy
    obtain ⟨z,rfl⟩ := hy
    have he := congrArg (relativeCohomologyDualEquiv A (n+1)) hb
    rw [map_zero] at he
    change relativeCohomologyDualEquiv A (n+1) ((relativeCohomologyDualEquiv A (n+1)).symm _) = 0 at he
    rw [LinearEquiv.apply_symm_apply] at he
    exact LinearMap.congr_fun he z

set_option backward.isDefEq.respectTransparency false in
theorem relativeBoundaryHomology_on_cycles (A : Set X) (n : ℕ) (z : relativeCycle A (n+1)) :
    ∃ b : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex (TopCat.toSSet.obj (TopCat.of A))) n).g.hom,
      freeSimplicialMap (singularSubspaceMap A) n b.1 = freeSimplicialBoundary (TopCat.toSSet.obj X) n z.1.1 ∧
      relativeBoundaryHomology A n (relativeHomologyClass A (n+1) z) =
        (freeSingularHomologyIso (TopCat.of A) n).hom (chainClass _ n b) := by
  have hz : relativeSingularBoundary A n z.1 = 0 := by
    have hh := LinearMap.mem_ker.mp z.2
    change (relativeSingularComplex A).d (n+1) ((n+1)-1) z.1 = 0 at hh
    rw [Nat.add_sub_cancel,relativeSingularComplex_d] at hh
    exact hh
  have hb : freeSimplicialBoundary (TopCat.toSSet.obj X) n z.1.1 ∈ LinearMap.range (freeSimplicialMap (singularSubspaceMap A) n) := by
    rw [singularSubspaceChain_range,←basisProjection_eq_zero_iff,←relativeSingularBoundary_project,basisProjection_retract,hz]
  obtain ⟨b,hb⟩ := hb
  have hc : b ∈ LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex (TopCat.toSSet.obj (TopCat.of A))) n).g.hom := by
    apply LinearMap.mem_ker.mpr
    cases n with
    | zero =>
      change (freeSimplicialComplex (TopCat.toSSet.obj (TopCat.of A))).d 0 0 b = 0
      rw [(freeSimplicialComplex (TopCat.toSSet.obj (TopCat.of A))).shape _ _ (by simp)]
      rfl
    | succ n =>
      change (freeSimplicialComplex (TopCat.toSSet.obj (TopCat.of A))).d (n+1) n b = 0
      have hinj : Function.Injective (freeSimplicialMap (singularSubspaceMap A) n) := by
        intro x y h
        rw [freeSimplicialMap_eq_mapDomain,freeSimplicialMap_eq_mapDomain] at h
        exact Finsupp.mapDomain_injective (singularSubspaceMap_injective A n) h
      rw [freeSimplicialComplex_d]
      change freeSimplicialBoundary (TopCat.toSSet.obj (TopCat.of A)) n b = 0
      apply hinj
      rw [map_zero,←freeSimplicialMap_boundary]
      rw [hb]
      exact freeSimplicialBoundary_sq_zero _ n z.1.1
  let b' := (⟨b,hc⟩ : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex (TopCat.toSSet.obj (TopCat.of A))) n).g.hom)
  refine ⟨b',hb,?_⟩
  change (freeSingularHomologyIso (TopCat.of A) n).hom ((relativeHomologyConnecting A n) (chainClass _ (n+1) z)) = _
  congr 1
  apply homologyConnecting_on_classes (relativeSingularShortComplex A) (relativeSingularShortExact A) n z z.1.1 b'
  · exact basisProjection_retract (singularInside A (n+1)) z.1
  · change freeSimplicialMap (singularSubspaceMap A) n b = (freeSimplicialComplex (TopCat.toSSet.obj X)).d (n+1) n z.1.1
    rw [freeSimplicialComplex_d]
    exact hb

set_option backward.isDefEq.respectTransparency false in
theorem rationalCochain_subspace_lift (A : Set X) (q : ℕ) (φ : (rationalCochainComplex (TopCat.of A)).X q) :
    ∃ η : (rationalCochainComplex X).X q, (rationalCochainPullback (singularSubspaceIncl A)).f q η = φ := by
  let η := simplicialCochainOfValues (TopCat.toSSet.obj X) q (fun s =>
    if h : s ∈ singularInside A q then simplicialCochainValues _ q φ ((singularSubspaceMap_exists_lift A q s h).choose) else 0)
  refine ⟨η,?_⟩
  apply simplicialCochainValues_injective
  rw [simplicialCochainValues_pullback]
  funext s
  change simplicialCochainValues _ q η ((singularSubspaceMap A).app _ s) = _
  unfold η
  have hs := singularSubspaceMap_mem_inside A q s
  rw [simplicialCochainValues_ofValues, dite_eq_left hs]
  exact congrArg (simplicialCochainValues (TopCat.toSSet.obj (TopCat.of A)) q φ) (singularSubspaceMap_injective A q (singularSubspaceMap_exists_lift A q _ hs).choose_spec)

set_option backward.isDefEq.respectTransparency false in
lemma rationalCochain_relative_of_pullback_zero (A : Set X) (q : ℕ) (φ : (rationalCochainComplex X).X q)
    (hφ : (rationalCochainPullback (singularSubspaceIncl A)).f q φ = 0) : IsRelativeCochain A q φ := by
  intro s hs
  obtain ⟨t,rfl⟩ := singularSubspaceMap_exists_lift A q s hs
  have he := congrArg (simplicialCochainValues (TopCat.toSSet.obj (TopCat.of A)) q) hφ
  rw [simplicialCochainValues_pullback] at he
  exact congrFun he t

set_option backward.isDefEq.respectTransparency false in
lemma rationalCupCochainsAt_pullback_pair {Y : TopCat.{u}} (f : X ⟶ Y) (p q r : ℕ) (h : p+q=r)
    (a : (rationalCochainComplex Y).X p) (b : (rationalCochainComplex Y).X q) :
    (rationalCochainPullback f).f r (rationalCupCochainsAt Y p q r h a b) =
      rationalCupCochainsAt X p q r h ((rationalCochainPullback f).f p a) ((rationalCochainPullback f).f q b) := by
  apply simplicialCochainValues_injective
  rw [simplicialCochainValues_pullback]
  unfold rationalCupCochainsAt
  simp only [simplicialCochainValues_ofValues]
  funext x
  rw [congrFun (simplicialCochainValues_pullback f p a) (simplexRestriction (TopCat.toSSet.obj X) 0 p r (by omega) x),
    congrFun (simplicialCochainValues_pullback f q b) (simplexRestriction (TopCat.toSSet.obj X) p q r (by omega) x),
    simplexRestriction_map,simplexRestriction_map]

set_option backward.isDefEq.respectTransparency false in
def relativeBoundaryCocycle (A : Set X) (q : ℕ) (φ : rationalCocycle (TopCat.of A) q)
    (η : (rationalCochainComplex X).X q) (hη : (rationalCochainPullback (singularSubspaceIncl A)).f q η = φ.1) : relativeCocycle A (q+1) := by
  let δ := (rationalCochainComplex X).d q (q+1) η
  have hδ : IsRelativeCochain A (q+1) δ := by
    apply rationalCochain_relative_of_pullback_zero
    have he := (ConcreteCategory.congr_hom ((rationalCochainPullback (singularSubspaceIncl A)).comm q (q+1)) η).symm
    change (rationalCochainPullback (singularSubspaceIncl A)).f (q+1) δ =
      (rationalCochainComplex (TopCat.of A)).d q (q+1) ((rationalCochainPullback (singularSubspaceIncl A)).f q η) at he
    have hφ : (rationalCochainComplex (TopCat.of A)).d q (q+1) φ.1 = 0 := LinearMap.mem_ker.mp φ.2
    rw [hη,hφ] at he
    exact he
  let ω : rationalCocycle X (q+1) := ⟨δ,LinearMap.mem_ker.mpr (by
    change (rationalCochainComplex X).d (q+1) (q+1+1) ((rationalCochainComplex X).d q (q+1) η) = 0
    rw [←ConcreteCategory.comp_apply,HomologicalComplex.d_comp_d]
    rfl)⟩
  exact ⟨relativeCochainRestrictionDegree A (q+1) δ,LinearMap.mem_ker.mpr (relativeCochainRestriction_cocycle A (q+1) ω hδ)⟩

set_option backward.isDefEq.respectTransparency false in
lemma relativeBoundaryCocycle_inclusion (A : Set X) (q : ℕ) (φ : rationalCocycle (TopCat.of A) q)
    (η : (rationalCochainComplex X).X q) (hη : (rationalCochainPullback (singularSubspaceIncl A)).f q η = φ.1) :
    relativeCochainInclusionDegree A (q+1) (relativeBoundaryCocycle A q φ η hη).1 = (rationalCochainComplex X).d q (q+1) η := by
  apply relativeCochainInclusionRestriction
  apply rationalCochain_relative_of_pullback_zero
  have he := (ConcreteCategory.congr_hom ((rationalCochainPullback (singularSubspaceIncl A)).comm q (q+1)) η).symm
  change (rationalCochainPullback (singularSubspaceIncl A)).f (q+1) ((rationalCochainComplex X).d q (q+1) η) =
    (rationalCochainComplex (TopCat.of A)).d q (q+1) ((rationalCochainPullback (singularSubspaceIncl A)).f q η) at he
  have hφ : (rationalCochainComplex (TopCat.of A)).d q (q+1) φ.1 = 0 := LinearMap.mem_ker.mp φ.2
  rw [hη,hφ] at he
  exact he

set_option backward.isDefEq.respectTransparency false in
lemma rationalCohomologyClass_eval_freeClass (Y : TopCat.{u}) (n : ℕ) (φ : rationalCocycle Y n)
    (b : LinearMap.ker (chainDegreeShortComplex (freeSimplicialComplex (TopCat.toSSet.obj Y)) n).g.hom) :
    rationalCohomologyClass Y n φ ((freeSingularHomologyIso Y n).hom (chainClass _ n b)) =
      (show (rationalCochainComplex Y).X n from φ.1) (freeToSimpChain (TopCat.toSSet.obj Y) n b.1) := by
  let e := simpChainFreeComplexIso (TopCat.toSSet.obj Y)
  let c := shortComplexCycleMap ((shortComplexFunctor' _ _ (n+1) n (n-1)).map e.inv) b
  have h := chainClass_natural e.inv n b
  change (freeSingularHomologyIso Y n).hom (chainClass _ n b) = rationalHomologyClass Y n c at h
  rw [h,rationalCohomologyClass_eval_homologyClass]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem relativeBoundaryCohomology_on_cocycle (A : Set X) (q : ℕ) (φ : rationalCocycle (TopCat.of A) q)
    (η : (rationalCochainComplex X).X q) (hη : (rationalCochainPullback (singularSubspaceIncl A)).f q η = φ.1) :
    relativeBoundaryCohomology A q (rationalCohomologyClass (TopCat.of A) q φ) =
      cochainClass (relativeCochainComplex A) (q+1) (relativeBoundaryCocycle A q φ η hη) := by
  apply (relativeCohomologyDualEquiv A (q+1)).injective
  ext z
  obtain ⟨z,rfl⟩ := relativeHomologyClass_surjective A (q+1) z
  obtain ⟨b,hb,hz⟩ := relativeBoundaryHomology_on_cycles A q z
  rw [relativeCohomologyDualEquiv_on_class]
  change (relativeCohomologyDualEquiv A (q+1)) ((relativeCohomologyDualEquiv A (q+1)).symm _) _ = _
  rw [LinearEquiv.apply_symm_apply]
  change rationalCohomologyClass (TopCat.of A) q φ (relativeBoundaryHomology A q (relativeHomologyClass A (q+1) z)) = _
  rw [hz,rationalCohomologyClass_eval_freeClass]
  have hι := congrArg (fun f : (rationalCochainComplex X).X (q+1) => f (freeToSimpChain (TopCat.toSSet.obj X) (q+1) z.1.1)) (relativeBoundaryCocycle_inclusion A q φ η hη)
  rw [relativeCochainInclusionDegree_apply] at hι
  have hret : simpChainToFree (TopCat.toSSet.obj X) (q+1) (freeToSimpChain (TopCat.toSSet.obj X) (q+1) z.1.1) = z.1.1 :=
    ConcreteCategory.congr_hom (simpChainFreeIso (TopCat.toSSet.obj X) (q+1)).inv_hom_id z.1.1
  rw [hret,basisProjection_retract] at hι
  rw [hι]
  change (show (rationalCochainComplex (TopCat.of A)).X q from φ.1) (freeToSimpChain (TopCat.toSSet.obj (TopCat.of A)) q b.1) =
    η ((rationalSingularChains X).d (q+1) q (freeToSimpChain (TopCat.toSSet.obj X) (q+1) z.1.1))
  rw [←show freeToSimpChain (TopCat.toSSet.obj X) q (freeSimplicialBoundary (TopCat.toSSet.obj X) q z.1.1) =
    (rationalSingularChains X).d (q+1) q (freeToSimpChain (TopCat.toSSet.obj X) (q+1) z.1.1) from freeToSimpChain_boundary _ q z.1.1]
  rw [←hb]
  change _ = η (freeToSimpChain (TopCat.toSSet.obj X) q (freeSimplicialMap (TopCat.toSSet.map (singularSubspaceIncl A)) q b.1))
  rw [←freeToSimpChain_natural (singularSubspaceIncl A)]
  exact (congrArg (fun f : (rationalCochainComplex (TopCat.of A)).X q => f (freeToSimpChain (TopCat.toSSet.obj (TopCat.of A)) q b.1)) hη).symm

set_option backward.isDefEq.respectTransparency false in
theorem relativeBoundaryCap_pairing (A : Set X) (p q : ℕ) (z : (relativeSingularComplex A).homology (p+q+1))
    (a : rationalCohomology X p) (b : rationalCohomology (TopCat.of A) q) :
    (-1 : ℚ)^p * a (relativeCapProduct A p (q+1) (p+q+1) (by omega) z (relativeBoundaryCohomology A q b)) =
      rationalCupProduct (TopCat.of A) p q (p+q) rfl (rationalCohomologyMap (singularSubspaceIncl A) p a) b (relativeBoundaryHomology A (p+q) z) := by
  obtain ⟨φ,rfl⟩ := rationalCohomologyClass_surjective (TopCat.of A) q b
  obtain ⟨ψ,rfl⟩ := rationalCohomologyClass_surjective X p a
  obtain ⟨z,rfl⟩ := relativeHomologyClass_surjective A (p+q+1) z
  obtain ⟨η,hη⟩ := rationalCochain_subspace_lift A q φ.1
  obtain ⟨c,hc,hz⟩ := relativeBoundaryHomology_on_cycles A (p+q) z
  rw [relativeBoundaryCohomology_on_cocycle A q φ η hη,relativeCapProduct_on_classes,relativeCapOnAbsoluteClass_pairing,
    relativeBoundaryCocycle_inclusion,←rationalCohomologyClass_pullback,rationalCupProduct_classes,hz,rationalCohomologyClass_eval_freeClass]
  have h := congrArg (fun f : (rationalCochainComplex X).X (p+q+1) => f (freeToSimpChain (TopCat.toSSet.obj X) (p+q+1) z.1.1))
    (rationalCupCochainsAt_right_boundary X p q ψ.1 η (LinearMap.mem_ker.mp ψ.2))
  change (-1 : ℚ)^p * rationalCupCochainsAt X p (q+1) (p+q+1) (by omega) ψ.1 ((rationalCochainComplex X).d q (q+1) η)
    (freeToSimpChain (TopCat.toSSet.obj X) (p+q+1) z.1.1) =
      rationalCupCochainsAt X p q (p+q) rfl ψ.1 η ((rationalSingularChains X).d (p+q+1) (p+q) (freeToSimpChain (TopCat.toSSet.obj X) (p+q+1) z.1.1)) at h
  rw [h,←show freeToSimpChain (TopCat.toSSet.obj X) (p+q) (freeSimplicialBoundary (TopCat.toSSet.obj X) (p+q) z.1.1) =
    (rationalSingularChains X).d (p+q+1) (p+q) (freeToSimpChain (TopCat.toSSet.obj X) (p+q+1) z.1.1) from freeToSimpChain_boundary _ (p+q) z.1.1]
  rw [←hc]
  change rationalCupCochainsAt X p q (p+q) rfl ψ.1 η (freeToSimpChain (TopCat.toSSet.obj X) (p+q)
    (freeSimplicialMap (TopCat.toSSet.map (singularSubspaceIncl A)) (p+q) c.1)) = _
  rw [←freeToSimpChain_natural (singularSubspaceIncl A)]
  change ((rationalCochainPullback (singularSubspaceIncl A)).f (p+q) (rationalCupCochainsAt X p q (p+q) rfl ψ.1 η)) _ = _
  rw [rationalCupCochainsAt_pullback_pair,hη]
  rfl

theorem relativeBoundaryCap_pairing_at (A : Set X) (p q r : ℕ) (h : p+q=r) (z : (relativeSingularComplex A).homology (r+1))
    (a : rationalCohomology X p) (b : rationalCohomology (TopCat.of A) q) :
    (-1 : ℚ)^p * a (relativeCapProduct A p (q+1) (r+1) (by omega) z (relativeBoundaryCohomology A q b)) =
      rationalCupProduct (TopCat.of A) p q r h (rationalCohomologyMap (singularSubspaceIncl A) p a) b (relativeBoundaryHomology A r z) := by
  subst r
  exact relativeBoundaryCap_pairing A p q z a b

end Novikov
