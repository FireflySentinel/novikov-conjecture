module

public import NovikovDefinitions.HigherSignature

@[expose] public section

noncomputable section

namespace Novikov

open CategoryTheory AlgebraicTopology

universe u

@[simp] theorem rationalHomologyMap_comp {X Y Z : TopCat.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) :
    rationalHomologyMap (f ≫ g) n = (rationalHomologyMap g n).comp (rationalHomologyMap f n) := by
  unfold rationalHomologyMap
  rw [Functor.map_comp, ModuleCat.hom_comp]

@[simp] theorem rationalCohomologyMap_apply {X Y : TopCat.{u}}
    (f : X ⟶ Y) (n : ℕ) (x : rationalCohomology Y n) (z : rationalHomology X n) :
    rationalCohomologyMap f n x z = x (rationalHomologyMap f n z) := rfl

theorem rationalHomology_eq_of_pairings_eq {X : TopCat.{u}} {n : ℕ}
    (a b : rationalHomology X n) (h : ∀ x : rationalCohomology X n, x a = x b) : a = b := by
  exact Module.eval_apply_injective ℚ (LinearMap.ext h)

section DualHomology

open ShortComplex

variable (S : ShortComplex (ModuleCat.{u} ℚ))

attribute [local implicit_reducible] ShortComplex.moduleCatMk ShortComplex.moduleCatLeftHomologyData

theorem cycleEvaluation_boundary :
    LinearMap.range (dualShortComplex S).moduleCatToCycles ≤ LinearMap.ker (cycleEvaluation S) := by
  rintro _ ⟨φ, rfl⟩
  apply LinearMap.mem_ker.mpr
  ext z
  induction z using Submodule.Quotient.induction_on with
  | H z =>
    change (show Module.Dual ℚ S.X₃ from φ) (S.g z.1) = 0
    rw [LinearMap.mem_ker.mp z.2, map_zero]

theorem cohomologyEvaluation_bijective : Function.Bijective (cohomologyEvaluation S) := by
  constructor
  · intro a b hab
    induction a using Submodule.Quotient.induction_on with
    | H φ =>
      induction b using Submodule.Quotient.induction_on with
      | H ψ =>
        rw [Submodule.Quotient.eq]
        have hv : (φ - ψ).1 ∈ (LinearMap.ker S.g.hom).dualAnnihilator := by
          rw [Submodule.mem_dualAnnihilator]
          intro z hz
          change (show Module.Dual ℚ S.X₂ from φ.1) z -
            (show Module.Dual ℚ S.X₂ from ψ.1) z = 0
          exact sub_eq_zero.mpr (LinearMap.congr_fun hab (Submodule.Quotient.mk ⟨z, hz⟩))
        rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at hv
        obtain ⟨η, hη⟩ := hv
        exact ⟨η, Subtype.ext hη⟩
  · intro α
    let φ : Module.Dual ℚ S.X₂ := Subspace.dualLift (LinearMap.ker S.g.hom)
      (α.comp (LinearMap.range S.moduleCatToCycles).mkQ)
    have hφ : φ ∈ LinearMap.ker S.f.hom.dualMap := by
      apply LinearMap.mem_ker.mpr
      ext a
      change φ (S.f a) = 0
      dsimp only [φ]
      rw [Subspace.dualLift_of_mem (show S.f a ∈ LinearMap.ker S.g.hom by simp [S.moduleCat_zero_apply])]
      change α (Submodule.Quotient.mk (S.moduleCatToCycles a)) = 0
      rw [(Submodule.Quotient.mk_eq_zero _).2 (S.moduleCatToCycles.mem_range_self a), map_zero]
    refine ⟨Submodule.Quotient.mk ⟨φ, hφ⟩, ?_⟩
    ext z
    induction z using Submodule.Quotient.induction_on with
    | H z =>
      change φ z.1 = α (Submodule.Quotient.mk z)
      exact Subspace.dualLift_of_subtype z

end DualHomology

section CW

open Set Topology CWComplex

variable {X : Type u} [TopologicalSpace X] [T2Space X] {C K : Set X} [CWComplex C]

theorem compact_meets_finitely_many_openCells (hK : IsCompact K) (hKC : K ⊆ C) :
    {i : Σ n, cell C n | (K ∩ openCell i.1 i.2).Nonempty}.Finite := by
  classical
  let I : Set (Σ n, cell C n) := {i | (K ∩ openCell i.1 i.2).Nonempty}
  let point : I → X := fun i => i.2.choose
  have hpoint (i : I) : point i ∈ K ∩ openCell i.1.1 i.1.2 := i.2.choose_spec
  have hinj : Function.Injective point := by
    intro i j hij
    by_contra hne
    have hd := CWComplex.disjoint_openCell_of_ne (C := C) (fun h => hne (Subtype.ext h))
    exact Set.disjoint_left.mp hd (hpoint i).2 (hij ▸ (hpoint j).2)
  have hsub : range point ⊆ K := by
    rintro _ ⟨i, rfl⟩
    exact (hpoint i).1
  have hclosed (S : Set X) (hS : S ⊆ range point) : IsClosed S := by
    apply CWComplex.isClosed_of_isClosed_inter_openCell_or_isClosed_inter_closedCell
      (hS.trans (hsub.trans hKC))
    intro n hn j
    left
    apply Set.Finite.isClosed
    apply Set.Subsingleton.finite
    intro x hx y hy
    obtain ⟨i, rfl⟩ := hS hx.1
    obtain ⟨k, rfl⟩ := hS hy.1
    have heq₁ : i.1 = ⟨n, j⟩ := by
      by_contra hne
      exact Set.disjoint_left.mp (CWComplex.disjoint_openCell_of_ne (C := C) hne)
        (hpoint i).2 hx.2
    have heq₂ : k.1 = ⟨n, j⟩ := by
      by_contra hne
      exact Set.disjoint_left.mp (CWComplex.disjoint_openCell_of_ne (C := C) hne)
        (hpoint k).2 hy.2
    exact congrArg point (Subtype.ext (heq₁.trans heq₂.symm))
  have hdisc : IsDiscrete (range point) := by
    apply isDiscrete_iff_forall_mem_exists_isClosed.mpr
    intro S hS
    exact ⟨S, hclosed S hS, Set.inter_eq_left.mpr hS⟩
  have hfin : (range point).Finite :=
    (hK.of_isClosed_subset (hclosed _ (Subset.rfl)) hsub).finite hdisc
  exact Set.finite_coe_iff.mp ((Set.finite_range_iff hinj).mp hfin)

abbrev openCellUnion (I : Set (Σ n, cell C n)) : Set X :=
  ⋃ i ∈ I, openCell (C := C) i.1 i.2

omit [T2Space X] in
lemma openCellUnion_mono {I J : Set (Σ n, cell C n)} (h : I ⊆ J) :
    openCellUnion I ⊆ openCellUnion J := by
  intro x hx
  simp only [openCellUnion, mem_iUnion, exists_prop] at hx ⊢
  obtain ⟨i, hi, hxi⟩ := hx
  exact ⟨i, h hi, hxi⟩

omit [T2Space X] in
theorem finite_cell_subcomplex_support (n : ℕ) (i : cell C n) :
    ∃ I : Set (Σ n, cell C n), I.Finite ∧ (⟨n, i⟩ : Σ n, cell C n) ∈ I ∧
      ∀ j ∈ I, closedCell (C := C) j.1 j.2 ⊆ openCellUnion I := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    obtain ⟨A, hA⟩ := CWComplex.cellFrontier_subset_finite_openCell n i
    let J : Set (Σ n, cell C n) := ⋃ m ∈ Iio n, Sigma.mk m '' (A m : Set (cell C m))
    have hJ : J.Finite := (Set.finite_lt_nat n).biUnion fun m _ => (A m).finite_toSet.image _
    have hlt (j : J) : j.1.1 < n := by
      rcases mem_iUnion.mp j.2 with ⟨m, hm⟩
      rcases mem_iUnion.mp hm with ⟨hlt, hj⟩
      rcases hj with ⟨k, hk, heq⟩
      exact heq ▸ hlt
    choose B hB using fun j : J => ih j.1.1 (hlt j) j.1.2
    let I : Set (Σ n, cell C n) := insert ⟨n, i⟩ (⋃ j : J, B j)
    have hBsub (j : J) : B j ⊆ I := fun k hk => Or.inr (mem_iUnion.mpr ⟨j, hk⟩)
    refine ⟨I, ?_, Or.inl rfl, ?_⟩
    · let : Finite J := hJ.to_subtype
      exact (Set.finite_iUnion fun j => (hB j).1).insert _
    · intro j hj
      rcases hj with hji | hj
      · subst j
        rw [← CWComplex.cellFrontier_union_openCell_eq_closedCell]
        apply union_subset
        · intro x hx
          specialize hA hx
          simp only [mem_iUnion, exists_prop] at hA
          obtain ⟨m, hm, k, hk, hxk⟩ := hA
          let j : J := ⟨⟨m,k⟩, mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨hm, ⟨k,hk,rfl⟩⟩⟩⟩
          exact openCellUnion_mono (hBsub j) ((hB j).2.2 _ (hB j).2.1
            (CWComplex.openCell_subset_closedCell _ _ hxk))
        · intro x hx
          exact mem_iUnion.mpr ⟨⟨n,i⟩, mem_iUnion.mpr ⟨Or.inl rfl, hx⟩⟩
      · obtain ⟨k, hk⟩ := mem_iUnion.mp hj
        exact ((hB k).2.2 j hk).trans (openCellUnion_mono (hBsub k))

theorem compact_subset_finite_subcomplex (hK : IsCompact K) (hKC : K ⊆ C) :
    ∃ E : CWComplex.Subcomplex C, K ⊆ E ∧
      {i : Σ n, cell C n | i.2 ∈ E.I i.1}.Finite := by
  classical
  let J : Set (Σ n, cell C n) := {i | (K ∩ openCell i.1 i.2).Nonempty}
  have hJ : J.Finite := compact_meets_finitely_many_openCells hK hKC
  choose B hB using fun j : J => finite_cell_subcomplex_support (C := C) j.1.1 j.1.2
  let I : Set (Σ n, cell C n) := ⋃ j : J, B j
  let E : Set X := openCellUnion I
  have hclos (j : Σ n, cell C n) (hj : j ∈ I) : closedCell j.1 j.2 ⊆ E := by
    obtain ⟨k, hk⟩ := mem_iUnion.mp hj
    exact ((hB k).2.2 j hk).trans (openCellUnion_mono (subset_iUnion B k))
  let F : CWComplex.Subcomplex C := CWComplex.Subcomplex.mk' C E
    (fun n => {j | (⟨n,j⟩ : Σ n, cell C n) ∈ I})
    (fun n j => hclos ⟨n,j.1⟩ j.2) (by
      ext x
      simp only [mem_iUnion, openCellUnion, exists_prop, E, mem_ofPred_eq, Subtype.exists, Sigma.exists])
  refine ⟨F, ?_, ?_⟩
  · intro x hx
    have hxc := hKC hx
    rw [← CWComplex.iUnion_openCell_eq_complex (C := C)] at hxc
    simp only [mem_iUnion] at hxc
    obtain ⟨n, i, hxi⟩ := hxc
    let j : J := ⟨⟨n,i⟩, ⟨x,hx,hxi⟩⟩
    have hj : (⟨n,i⟩ : Σ n, cell C n) ∈ I := mem_iUnion.mpr ⟨j, (hB j).2.1⟩
    change x ∈ E
    exact mem_iUnion.mpr ⟨⟨n,i⟩, mem_iUnion.mpr ⟨hj, hxi⟩⟩
  · change I.Finite
    let : Finite J := hJ.to_subtype
    exact Set.finite_iUnion fun j => (hB j).1

end CW

section FiniteGroupLabels

open Set

variable {G : Type u} [Group G] {ι : Type*} [Finite ι]

theorem finitely_generated_subgroup_carries_simplices
    (n : ι → ℕ) (σ : ∀ i, ComposableArrows (SingleObj G) (n i)) :
    ∃ H : Subgroup G, Group.FG H ∧ ∀ i, ∃ τ : ComposableArrows (SingleObj H) (n i),
      (((SingleObj.mapHom H G) H.subtype).mapComposableArrows (n i)).obj τ = σ i := by
  classical
  let Labels := Σ i : ι, Σ a : Fin (n i + 1), {b : Fin (n i + 1) // a ≤ b}
  let s : Set G := range (fun t : Labels => (show G from (σ t.1).map (homOfLE t.2.2.2)))
  let H : Subgroup G := Subgroup.closure s
  have hlabels (i : ι) {a b : Fin (n i + 1)} (f : a ⟶ b) :
      (show G from (σ i).map f) ∈ H := by
    apply Subgroup.subset_closure
    exact ⟨⟨i,a,⟨b,leOfHom f⟩⟩, by congr⟩
  let : Finite s := (Set.finite_range _).to_subtype
  refine ⟨H, inferInstanceAs (Group.FG (Subgroup.closure s)), ?_⟩
  intro i
  let τ : ComposableArrows (SingleObj H) (n i) :=
    { obj := fun _ => SingleObj.star H
      map := fun f => ⟨(σ i).map f, hlabels i f⟩
      map_id := fun a => Subtype.ext ((σ i).map_id a)
      map_comp := fun f g => Subtype.ext ((σ i).map_comp f g) }
  refine ⟨τ, ?_⟩
  apply ComposableArrows.ext (fun _ => Subsingleton.elim _ _)
  intro j hj
  change _ = _ ≫ _ ≫ _
  change (show G from (σ i).map' j (j+1)) = _
  simp

omit [Finite ι] in
theorem countable_of_finitely_generated (h : Group.FG G) : Countable G := by
  obtain ⟨S, hS, f, hf⟩ := Group.fg_iff_exists_freeGroup_hom_surjective.mp h
  let : Finite S := hS.to_subtype
  exact hf.countable

open scoped Simplicial

def classifyingSimplex {n : ℕ} (σ : ComposableArrows (SingleObj G) n) :
    SSet.toTop.obj (SSet.stdSimplex.{u}.obj ⦋n⦌) ⟶ classifyingSpace G :=
  SSet.toTop.map ((SSet.yonedaEquiv (X := nerve (SingleObj G)) (n := ⦋n⦌)).symm σ)

set_option backward.isDefEq.respectTransparency false in
theorem finitely_generated_subgroup_carries_geometric_simplices
    (n : ι → ℕ) (σ : ∀ i, ComposableArrows (SingleObj G) (n i)) :
    ∃ H : Subgroup G, Group.FG H ∧ Countable H ∧ ∀ i,
      ∃ τ : ComposableArrows (SingleObj H) (n i),
        classifyingSimplex τ ≫ classifyingSpaceMap H.subtype = classifyingSimplex (σ i) := by
  obtain ⟨H, hH, hσ⟩ := finitely_generated_subgroup_carries_simplices n σ
  refine ⟨H, hH, countable_of_finitely_generated hH, ?_⟩
  intro i
  obtain ⟨τ, hτ⟩ := hσ i
  refine ⟨τ, ?_⟩
  unfold classifyingSimplex classifyingSpaceMap
  rw [← Functor.map_comp, SSet.yonedaEquiv_symm_comp]
  congr 2

end FiniteGroupLabels

section PeriodicHomology

open scoped DirectSum

theorem fourPeriodicDegrees_subset_two (d : ℤ) : periodicDegrees 4 d ⊆ periodicDegrees 2 d := by
  rintro n ⟨k, hk⟩
  exact ⟨2*k, by omega⟩

def fourToTwoPeriodicHomology (X : TopCat.{u}) (d : ℤ) :
    rationalPeriodicHomology X 4 d →ₗ[ℚ] rationalPeriodicHomology X 2 d :=
  DirectSum.lsetToSet (R := ℚ) (M := fun n : ℕ => rationalHomology X n)
    (periodicDegrees 4 d) (periodicDegrees 2 d) (fourPeriodicDegrees_subset_two d)

def twoToFourPeriodicHomology (X : TopCat.{u}) (d : ℤ) :
    rationalPeriodicHomology X 2 d →ₗ[ℚ] rationalPeriodicHomology X 4 d where
  toFun := DFinsupp.comapDomain (Set.inclusion (fourPeriodicDegrees_subset_two d))
    (Set.inclusion_injective _)
  map_add' := DFinsupp.comapDomain_add _ _
  map_smul' := DFinsupp.comapDomain_smul _ _

theorem fourToTwoPeriodicHomology_split (X : TopCat.{u}) (d : ℤ) :
    (twoToFourPeriodicHomology X d).comp (fourToTwoPeriodicHomology X d) = LinearMap.id := by
  apply DirectSum.linearMap_ext
  intro i
  ext x : 1
  change twoToFourPeriodicHomology X d (fourToTwoPeriodicHomology X d (DirectSum.lof ℚ _ _ i x)) = _
  rw [show fourToTwoPeriodicHomology X d (DirectSum.lof ℚ _ _ i x) =
      DirectSum.lof ℚ (periodicDegrees 2 d) (fun j => rationalHomology X j.1)
        (Set.inclusion (fourPeriodicDegrees_subset_two d) i) x by
    simp [fourToTwoPeriodicHomology, DirectSum.lsetToSet]]
  exact DFinsupp.comapDomain_single
    (β := fun j : periodicDegrees 2 d => (rationalHomology X j.1 : Type u))
    (Set.inclusion (fourPeriodicDegrees_subset_two d)) (Set.inclusion_injective _) i x

theorem fourToTwoPeriodicHomology_injective (X : TopCat.{u}) (d : ℤ) :
    Function.Injective (fourToTwoPeriodicHomology X d) := by
  apply Function.LeftInverse.injective (g := twoToFourPeriodicHomology X d)
  intro a
  exact LinearMap.congr_fun (fourToTwoPeriodicHomology_split X d) a

theorem assembly_diagram_injective {X : TopCat.{u}} {d : ℤ}
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (a : rationalPeriodicHomology X 4 d →ₗ[ℚ] V)
    (b : rationalPeriodicHomology X 2 d →ₗ[ℚ] V)
    (hb : Function.Injective b) (h : a = b.comp (fourToTwoPeriodicHomology X d)) :
    Function.Injective a := by
  rw [h]
  exact hb.comp (fourToTwoPeriodicHomology_injective X d)

theorem periodic_homology_components_recovery {X : TopCat.{u}} {d : ℤ}
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (a : rationalPeriodicHomology X 4 d →ₗ[ℚ] V) (ha : Function.Injective a) :
    ∃ recover : ∀ n : periodicDegrees 4 d, V →ₗ[ℚ] rationalHomology X n.1,
      ∀ c n, recover n (a c) = c n := by
  obtain ⟨g, hg⟩ := a.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr ha)
  refine ⟨fun n => (DirectSum.component ℚ _ _ n).comp g, ?_⟩
  intro c n
  change (g (a c)) n = c n
  rw [show g (a c) = c from LinearMap.congr_fun hg c]

end PeriodicHomology

section Orientation

open Limits
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma ι_integralToRationalChainDegree (X : TopCat.{u}) (n : ℕ)
    (x : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex x (R := integralCoefficient.{u}) ≫
      integralToRationalChainDegree X n = integralToRationalCoefficient ≫
      rationalScalarRestriction.map ((TopCat.toSSet.obj X).ιChainComplex x (R := rationalCoefficient.{u})) := by
  exact Sigma.ι_comp_desc _ _

set_option backward.isDefEq.respectTransparency false in
lemma integralToRationalChainMap_natural {X Y : TopCat.{u}} (f : X ⟶ Y) :
    integralSingularChainFunctor.map f ≫ integralToRationalChainMap Y = integralToRationalChainMap X ≫
      (rationalScalarRestriction.mapHomologicalComplex (ComplexShape.down ℕ)).map
        (rationalSingularChainFunctor.map f) := by
  ext1 n
  apply SSet.chainComplex_hom_ext
  intro x
  change (TopCat.toSSet.obj X).ιChainComplex (R := integralCoefficient.{u}) x ≫
      (SSet.chainComplexMap (TopCat.toSSet.map f) integralCoefficient.{u}).f n ≫ integralToRationalChainDegree Y n =
    (TopCat.toSSet.obj X).ιChainComplex (R := integralCoefficient.{u}) x ≫
      integralToRationalChainDegree X n ≫ rationalScalarRestriction.map
        ((SSet.chainComplexMap (TopCat.toSSet.map f) rationalCoefficient.{u}).f n)
  rw [SSet.ι_chainComplexMap_f_assoc, ι_integralToRationalChainDegree,
    ι_integralToRationalChainDegree_assoc, ← Functor.map_comp, SSet.ι_chainComplexMap_f]

set_option backward.isDefEq.respectTransparency false in
lemma integralToRationalHomology_natural {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    integralToRationalHomology X n ≫ rationalScalarRestriction.map
      (ModuleCat.ofHom (rationalHomologyMap f n)) =
    ModuleCat.ofHom (integralHomologyMap f n) ≫ integralToRationalHomology Y n := by
  unfold integralToRationalHomology
  rw [Category.assoc]
  change _ ≫ _ ≫ rationalScalarRestriction.map
    (HomologicalComplex.homologyMap (rationalSingularChainFunctor.map f) n) =
    HomologicalComplex.homologyMap (integralSingularChainFunctor.map f) n ≫ _ ≫ _
  have hnat := ShortComplex.mapHomologyIso_hom_naturality
    ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) n).map
      (rationalSingularChainFunctor.map f)) rationalScalarRestriction
  change HomologicalComplex.homologyMap ((rationalScalarRestriction.mapHomologicalComplex
      (ComplexShape.down ℕ)).map (rationalSingularChainFunctor.map f)) n ≫
        (((rationalSingularChainFunctor.obj Y).sc n).mapHomologyIso rationalScalarRestriction).hom =
    (((rationalSingularChainFunctor.obj X).sc n).mapHomologyIso rationalScalarRestriction).hom ≫
      rationalScalarRestriction.map (HomologicalComplex.homologyMap (rationalSingularChainFunctor.map f) n) at hnat
  rw [← hnat]
  rw [← Category.assoc, ← Category.assoc, ← HomologicalComplex.homologyMap_comp,
    ← HomologicalComplex.homologyMap_comp, integralToRationalChainMap_natural]

set_option backward.isDefEq.respectTransparency false in
lemma ClosedOrientedManifold.orientationPreserving_rational {d : ℕ}
    (M M' : ClosedOrientedManifold.{u} d) (ψ : ContinuousMap.HomotopyEquiv M'.space M.space)
    (hψ : OrientationPreserving M M' ψ) :
    rationalHomologyMap (TopCat.ofHom ψ.toFun) d M'.rationalFundamentalClass = M.rationalFundamentalClass := by
  have h := ConcreteCategory.congr_hom (integralToRationalHomology_natural (TopCat.ofHom ψ.toFun) d)
    M'.fundamentalClass
  change rationalHomologyMap (TopCat.ofHom ψ.toFun) d (integralToRationalHomology M'.space d M'.fundamentalClass) =
    integralToRationalHomology M.space d (integralHomologyMap (TopCat.ofHom ψ.toFun) d M'.fundamentalClass) at h
  rw [hψ] at h
  exact h

theorem novikov_degree_zero {d : ℕ} {G : Type u} [Group G] (M M' : ClosedOrientedManifold.{u} d)
    (ψ : ContinuousMap.HomotopyEquiv M'.space M.space) (hψ : OrientationPreserving M M' ψ)
    (f : M.space ⟶ classifyingSpace G) (x : rationalCohomology (classifyingSpace G) d) :
    higherSignatureZero M' (TopCat.ofHom ψ.toFun ≫ f) x = higherSignatureZero M f x := by
  simp only [higherSignatureZero, rationalHomologyMap_comp, LinearMap.comp_apply,
    ClosedOrientedManifold.orientationPreserving_rational M M' ψ hψ]

end Orientation

section CupProduct

open scoped Simplicial
open Opposite SimplexCategory

lemma simplexInterval_comp_face_before (a l n : ℕ) (h : a+l ≤ n)
    (i : Fin (n+2)) (hi : i.val ≤ a) :
    simplexInterval a l n h ≫ SimplexCategory.δ i =
      simplexInterval (a+1) l (n+1) (by omega) := by
  apply SimplexCategory.Hom.ext
  ext k
  change Fin (l+1) at k
  change (i.succAbove ⟨a+k.val, by omega⟩).val = a+1+k.val
  rw [Fin.succAbove_of_le_castSucc]
  · simp; omega
  · change i.val ≤ a + k.val
    omega

lemma simplexInterval_comp_face_after (a l n : ℕ) (h : a+l ≤ n)
    (i : Fin (n+2)) (hi : a+l < i.val) :
    simplexInterval a l n h ≫ SimplexCategory.δ i = simplexInterval a l (n+1) (by omega) := by
  apply SimplexCategory.Hom.ext
  ext k
  change Fin (l+1) at k
  change (i.succAbove ⟨a+k.val, by omega⟩).val = a+k.val
  rw [Fin.succAbove_of_castSucc_lt]
  · rfl
  · change a + k.val < i.val
    omega

lemma simplexInterval_comp_face_within (a l n : ℕ) (h : a+l ≤ n)
    (k : Fin (l+2)) :
    simplexInterval a l n h ≫ SimplexCategory.δ ⟨a+k.val, by omega⟩ =
      SimplexCategory.δ k ≫ simplexInterval a (l+1) (n+1) (by omega) := by
  apply SimplexCategory.Hom.ext
  ext j
  change Fin (l+1) at j
  change ((⟨a+k.val, by omega⟩ : Fin (n+2)).succAbove ⟨a+j.val, by omega⟩).val = a + (k.succAbove j).val
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp_all; omega

lemma simplexRestriction_face_before (S : SSet.{u}) (a l n : ℕ) (h : a+l ≤ n)
    (i : Fin (n+2)) (hi : i.val ≤ a) (x : S _⦋n+1⦌) :
    simplexRestriction S a l n h (S.δ i x) =
      simplexRestriction S (a+1) l (n+1) (by omega) x := by
  unfold simplexRestriction
  change S.map (simplexInterval a l n h).op (S.map (SimplexCategory.δ i).op x) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
    simplexInterval_comp_face_before a l n h i hi]

lemma simplexRestriction_face_after (S : SSet.{u}) (a l n : ℕ) (h : a+l ≤ n)
    (i : Fin (n+2)) (hi : a+l < i.val) (x : S _⦋n+1⦌) :
    simplexRestriction S a l n h (S.δ i x) =
      simplexRestriction S a l (n+1) (by omega) x := by
  unfold simplexRestriction
  change S.map (simplexInterval a l n h).op (S.map (SimplexCategory.δ i).op x) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp,
    simplexInterval_comp_face_after a l n h i hi]

lemma simplexRestriction_face_within (S : SSet.{u}) (a l n : ℕ) (h : a+l ≤ n)
    (k : Fin (l+2)) (x : S _⦋n+1⦌) :
    simplexRestriction S a l n h (S.δ ⟨a+k.val, by omega⟩ x) =
      S.δ k (simplexRestriction S a (l+1) (n+1) (by omega) x) := by
  unfold simplexRestriction
  change S.map (simplexInterval a l n h).op (S.map (SimplexCategory.δ ⟨a+k.val, by omega⟩).op x) =
    S.map (SimplexCategory.δ k).op (S.map (simplexInterval a (l+1) (n+1) (by omega)).op x)
  rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    ← Functor.map_comp, ← op_comp, ← op_comp, simplexInterval_comp_face_within a l n h k]

lemma faceLast_comp_interval (a l n : ℕ) (h : a+l+1 ≤ n) :
    SimplexCategory.δ (Fin.last (l+1)) ≫ simplexInterval a (l+1) n (by omega) =
      simplexInterval a l n (by omega) := by
  apply SimplexCategory.Hom.ext
  ext j
  change Fin (l+1) at j
  change a + ((Fin.last (l+1)).succAbove j).val = a+j.val
  rw [Fin.succAbove_of_castSucc_lt]
  · rfl
  · change j.val < l+1
    omega

lemma faceFirst_comp_interval (a l n : ℕ) (h : a+l+1 ≤ n) :
    SimplexCategory.δ (0 : Fin (l+2)) ≫ simplexInterval a (l+1) n (by omega) =
      simplexInterval (a+1) l n (by omega) := by
  apply SimplexCategory.Hom.ext
  ext j
  change Fin (l+1) at j
  change a + ((0 : Fin (l+2)).succAbove j).val = a+1+j.val
  rw [Fin.succAbove_of_le_castSucc]
  · simp; omega
  · simp

lemma faceLast_restriction (S : SSet.{u}) (a l n : ℕ) (h : a+l+1 ≤ n) (x : S _⦋n⦌) :
    S.δ (Fin.last (l+1)) (simplexRestriction S a (l+1) n (by omega) x) =
      simplexRestriction S a l n (by omega) x := by
  unfold simplexRestriction
  change S.map (SimplexCategory.δ (Fin.last (l+1))).op
    (S.map (simplexInterval a (l+1) n (by omega)).op x) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, faceLast_comp_interval]

lemma faceFirst_restriction (S : SSet.{u}) (a l n : ℕ) (h : a+l+1 ≤ n) (x : S _⦋n⦌) :
    S.δ (0 : Fin (l+2)) (simplexRestriction S a (l+1) n (by omega) x) =
      simplexRestriction S (a+1) l n (by omega) x := by
  unfold simplexRestriction
  change S.map (SimplexCategory.δ (0 : Fin (l+2))).op
    (S.map (simplexInterval a (l+1) n (by omega)).op x) = _
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, faceFirst_comp_interval]

lemma split_fin_sum (p q : ℕ) (f : Fin (p+q+2) → ℚ) :
    (∑ i, f i) = (∑ i : Fin (p+1), f ⟨i.val, by omega⟩) +
      ∑ i : Fin (q+1), f ⟨p+1+i.val, by omega⟩ := by
  have h : p+q+2 = (p+1)+(q+1) := by omega
  calc
    _ = ∑ i : Fin ((p+1)+(q+1)), f (Fin.cast h.symm i) :=
      Fintype.sum_equiv (Fin.castOrderIso h).toEquiv _ _ (fun i => by simp)
    _ = _ := by rw [Fin.sum_univ_add]; rfl

theorem simplicialCup_leibniz {S : SSet.{u}} {p q : ℕ}
    (c : simplicialCochains S p) (d : simplicialCochains S q) (x : S _⦋p+q+1⦌) :
    simplicialCoboundary (simplicialCup c d) x =
      simplicialCoboundary c (simplexRestriction S 0 (p+1) (p+q+1) (by omega) x) *
        d (simplexRestriction S (p+1) q (p+q+1) (by omega) x) +
      (-1 : ℚ)^p * c (simplexRestriction S 0 p (p+q+1) (by omega) x) *
        simplicialCoboundary d (simplexRestriction S p (q+1) (p+q+1) (by omega) x) := by
  let F := simplexRestriction S 0 (p+1) (p+q+1) (by omega) x
  let B := simplexRestriction S (p+1) q (p+q+1) (by omega) x
  let F' := simplexRestriction S 0 p (p+q+1) (by omega) x
  let B' := simplexRestriction S p (q+1) (p+q+1) (by omega) x
  change _ = simplicialCoboundary c F * d B + (-1 : ℚ)^p * c F' * simplicialCoboundary d B'
  unfold simplicialCoboundary simplicialCup
  rw [split_fin_sum p q]
  have hA : (∑ i : Fin (p+1), (-1 : ℚ)^i.val *
      (c (simplexRestriction S 0 p (p+q) (by omega) (S.δ ⟨i.val, by omega⟩ x)) *
       d (simplexRestriction S p q (p+q) (by omega) (S.δ ⟨i.val, by omega⟩ x)))) =
        (∑ i : Fin (p+1), (-1 : ℚ)^i.val * c (S.δ i.castSucc F)) * d B := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    have hfront := simplexRestriction_face_within S 0 p (p+q) (by omega) i.castSucc x
    simp only [zero_add, Fin.val_castSucc] at hfront
    rw [hfront, simplexRestriction_face_before S p q (p+q) (by omega)
      ⟨i.val, by omega⟩ (by change i.val ≤ p; omega) x]
    dsimp only [F,B]
    ring
  have hD : (∑ i : Fin (q+1), (-1 : ℚ)^(p+1+i.val) *
      (c (simplexRestriction S 0 p (p+q) (by omega) (S.δ ⟨p+1+i.val, by omega⟩ x)) *
       d (simplexRestriction S p q (p+q) (by omega) (S.δ ⟨p+1+i.val, by omega⟩ x)))) =
        (-1 : ℚ)^p * c F' * ∑ i : Fin (q+1), (-1 : ℚ)^i.succ.val * d (S.δ i.succ B') := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    have hback := simplexRestriction_face_within S p q (p+q) (by omega) i.succ x
    have hi : (⟨p+i.succ.val, by omega⟩ : Fin (p+q+2)) = ⟨p+1+i.val, by omega⟩ := by
      ext; simp; omega
    rw [hi] at hback
    rw [hback, simplexRestriction_face_after S 0 p (p+q) (by omega)
      ⟨p+1+i.val, by omega⟩ (by change 0+p < p+1+i.val; omega) x]
    dsimp only [F',B']
    have hpow : (-1 : ℚ)^(p+1+i.val) = (-1 : ℚ)^p * (-1 : ℚ)^i.succ.val := by
      rw [show p+1+i.val = p+i.succ.val by simp; omega, pow_add]
    rw [hpow]
    ring
  rw [hA, hD]
  have hFsum := Fin.sum_univ_castSucc (fun i : Fin (p+2) => (-1 : ℚ)^i.val * c (S.δ i F))
  have hBsum := Fin.sum_univ_succ (fun i : Fin (q+2) => (-1 : ℚ)^i.val * d (S.δ i B'))
  rw [hFsum, hBsum]
  have hF := faceLast_restriction S 0 p (p+q+1) (by omega) x
  have hB := faceFirst_restriction S p q (p+q+1) (by omega) x
  change S.δ (Fin.last (p+1)) F = F' at hF
  change S.δ (0 : Fin (q+2)) B' = B at hB
  rw [hF, hB, Fin.val_last, Fin.val_zero, pow_zero, pow_succ]
  simp only [Fin.val_castSucc]
  ring

open Limits

set_option backward.isDefEq.respectTransparency false in
@[simp] theorem simplicialCochainValues_ofValues (S : SSet.{u}) (n : ℕ) (c : simplicialCochains S n) :
    simplicialCochainValues S n (simplicialCochainOfValues S n c) = c := by
  funext x
  have h := ConcreteCategory.congr_hom (show S.ιChainComplex x (R := rationalCoefficient.{u}) ≫
      simplicialCochainLift S n c = ModuleCat.ofHom (X := rationalCoefficient.{u}) (Y := rationalCoefficient.{u})
        ((LinearMap.toSpanSingleton ℚ _ (ULift.up (c x))).comp ULift.moduleEquiv.toLinearMap) from
    Sigma.ι_comp_desc _ _) (ULift.up 1)
  change (simplicialCochainLift S n c) ((S.ιChainComplex x (R := rationalCoefficient.{u})) (ULift.up 1)) = ULift.up (1 • c x) at h
  simp only [one_smul] at h
  exact congrArg ULift.down h

set_option backward.isDefEq.respectTransparency false in
theorem simplicialCochainValues_injective (S : SSet.{u}) (n : ℕ) :
    Function.Injective (simplicialCochainValues S n) := by
  intro φ ψ h
  have h' : ModuleCat.ofHom (X := (S.chainComplex rationalCoefficient.{u}).X n) (Y := rationalCoefficient.{u})
      (ULift.moduleEquiv.symm.toLinearMap.comp φ) =
    ModuleCat.ofHom (X := (S.chainComplex rationalCoefficient.{u}).X n) (Y := rationalCoefficient.{u})
      (ULift.moduleEquiv.symm.toLinearMap.comp ψ) := by
    apply SSet.chainComplex_hom_ext
    intro x
    apply ModuleCat.hom_ext
    ext a
    change φ ((S.ιChainComplex x (R := rationalCoefficient.{u})) a) = ψ ((S.ιChainComplex x (R := rationalCoefficient.{u})) a)
    have ha : a = a.down • (ULift.up 1 : ULift.{u} ℚ) := by ext; simp
    rw [ha]
    simp only [map_smul, smul_eq_mul]
    exact congrArg (a.down * ·) (congrFun h x)
  apply LinearMap.ext
  intro a
  exact congrArg ULift.down (ConcreteCategory.congr_hom h' a)

set_option backward.isDefEq.respectTransparency false in
theorem simplicialCochainValues_coboundary (S : SSet.{u}) (n : ℕ)
    (φ : Module.Dual ℚ ((S.chainComplex rationalCoefficient.{u}).X n)) :
    simplicialCochainValues S (n+1) (((S.chainComplex rationalCoefficient.{u}).d (n+1) n).hom.dualMap φ) =
      simplicialCoboundary (simplicialCochainValues S n φ) := by
  funext x
  have h := ConcreteCategory.congr_hom (S.ιChainComplex_d rationalCoefficient.{u} x) (ULift.up 1)
  change ((S.chainComplex rationalCoefficient.{u}).d (n+1) n) ((S.ιChainComplex x (R := rationalCoefficient.{u})) (ULift.up 1)) = _ at h
  change φ (((S.chainComplex rationalCoefficient.{u}).d (n+1) n) ((S.ιChainComplex x (R := rationalCoefficient.{u})) (ULift.up 1))) = _
  rw [h]
  simp [simplicialCoboundary, simplicialCochainValues, ModuleCat.hom_sum, LinearMap.sum_apply, zsmul_eq_mul]

theorem simplicialCup_cocycle {S : SSet.{u}} {p q : ℕ}
    (c : simplicialCochains S p) (d : simplicialCochains S q)
    (hc : simplicialCoboundary c = 0) (hd : simplicialCoboundary d = 0) :
    simplicialCoboundary (simplicialCup c d) = 0 := by
  funext x
  rw [simplicialCup_leibniz c d x, hc, hd]
  simp

set_option backward.isDefEq.respectTransparency false in
theorem rationalCupCochains_cocycle (X : TopCat.{u}) (p q : ℕ)
    (c : (rationalCochainComplex X).X p) (d : (rationalCochainComplex X).X q)
    (hc : (rationalCochainComplex X).d p (p+1) c = 0)
    (hd : (rationalCochainComplex X).d q (q+1) d = 0) :
    (rationalCochainComplex X).d (p+q) (p+q+1) (rationalCupCochains X p q c d) = 0 := by
  let S := TopCat.toSSet.obj X
  apply simplicialCochainValues_injective S (p+q+1)
  change simplicialCochainValues S (p+q+1)
    (((S.chainComplex rationalCoefficient.{u}).d (p+q+1) (p+q)).hom.dualMap
      (rationalCupCochains X p q c d)) = 0
  rw [simplicialCochainValues_coboundary]
  change simplicialCoboundary (simplicialCochainValues S (p+q) (simplicialCochainOfValues S (p+q) _)) = 0
  rw [simplicialCochainValues_ofValues]
  apply simplicialCup_cocycle
  · rw [← simplicialCochainValues_coboundary]
    change simplicialCochainValues S (p+1) ((rationalCochainComplex X).d p (p+1) c) = 0
    rw [hc]
    rfl
  · rw [← simplicialCochainValues_coboundary]
    change simplicialCochainValues S (q+1) ((rationalCochainComplex X).d q (q+1) d) = 0
    rw [hd]
    rfl

set_option backward.isDefEq.respectTransparency false in
lemma rationalCupCochainsAt_left_boundary (X : TopCat.{u}) (p q : ℕ)
    (c : (rationalCochainComplex X).X p) (d : (rationalCochainComplex X).X q)
    (hd : (rationalCochainComplex X).d q (q+1) d = 0) :
    rationalCupCochainsAt X (p+1) q (p+q+1) (by omega) ((rationalCochainComplex X).d p (p+1) c) d =
      (rationalCochainComplex X).d (p+q) (p+q+1) (rationalCupCochains X p q c d) := by
  let S := TopCat.toSSet.obj X
  apply simplicialCochainValues_injective S (p+q+1)
  change simplicialCochainValues S (p+q+1) (simplicialCochainOfValues S (p+q+1) _) =
    simplicialCochainValues S (p+q+1)
      (((S.chainComplex rationalCoefficient.{u}).d (p+q+1) (p+q)).hom.dualMap
        (simplicialCochainOfValues S (p+q) _))
  rw [simplicialCochainValues_ofValues, simplicialCochainValues_coboundary, simplicialCochainValues_ofValues]
  funext x
  rw [simplicialCup_leibniz]
  have hzero : simplicialCoboundary (simplicialCochainValues S q d) = 0 := by
    rw [← simplicialCochainValues_coboundary]
    change simplicialCochainValues S (q+1) ((rationalCochainComplex X).d q (q+1) d) = 0
    rw [hd]
    rfl
  rw [hzero]
  change simplicialCochainValues S (p+1)
    (((S.chainComplex rationalCoefficient.{u}).d (p+1) p).hom.dualMap c) _ * _ = _
  rw [simplicialCochainValues_coboundary]
  simp [S]

set_option backward.isDefEq.respectTransparency false in
lemma rationalCupCochainsAt_right_boundary (X : TopCat.{u}) (p q : ℕ)
    (c : (rationalCochainComplex X).X p) (d : (rationalCochainComplex X).X q)
    (hc : (rationalCochainComplex X).d p (p+1) c = 0) :
    ((-1 : ℚ)^p) • rationalCupCochainsAt X p (q+1) (p+q+1) (by omega) c
      ((rationalCochainComplex X).d q (q+1) d) =
        (rationalCochainComplex X).d (p+q) (p+q+1) (rationalCupCochains X p q c d) := by
  let S := TopCat.toSSet.obj X
  apply simplicialCochainValues_injective S (p+q+1)
  change (fun x => (-1 : ℚ)^p * simplicialCochainValues S (p+q+1)
    (simplicialCochainOfValues S (p+q+1) _) x) =
    simplicialCochainValues S (p+q+1)
      (((S.chainComplex rationalCoefficient.{u}).d (p+q+1) (p+q)).hom.dualMap
        (simplicialCochainOfValues S (p+q) _))
  rw [simplicialCochainValues_ofValues, simplicialCochainValues_coboundary, simplicialCochainValues_ofValues]
  funext x
  rw [simplicialCup_leibniz]
  have hzero : simplicialCoboundary (simplicialCochainValues S p c) = 0 := by
    rw [← simplicialCochainValues_coboundary]
    change simplicialCochainValues S (p+1) ((rationalCochainComplex X).d p (p+1) c) = 0
    rw [hc]
    rfl
  rw [hzero]
  change (-1 : ℚ)^p * (_ * simplicialCochainValues S (q+1)
    (((S.chainComplex rationalCoefficient.{u}).d (q+1) q).hom.dualMap d) _) = _
  rw [simplicialCochainValues_coboundary]
  simp
  ring

open ShortComplex

attribute [local implicit_reducible] HomologicalComplex.shortComplexFunctor ShortComplex.moduleCatLeftHomologyData

theorem rationalCohomologyClass_surjective (X : TopCat.{u}) (n : ℕ) :
    Function.Surjective (rationalCohomologyClass X n) := by
  exact (rationalCohomologyClassEquiv X n).surjective.comp
    (Submodule.Quotient.mk_surjective (LinearMap.range (rationalDegreeShortComplex X n).moduleCatToCycles))

theorem rationalCohomologyClass_eq_iff (X : TopCat.{u}) (n : ℕ) (a b : rationalCocycle X n) :
    rationalCohomologyClass X n a = rationalCohomologyClass X n b ↔
      a-b ∈ LinearMap.range (rationalDegreeShortComplex X n).moduleCatToCycles := by
  unfold rationalCohomologyClass
  change rationalCohomologyClassEquiv X n (Submodule.Quotient.mk a) =
    rationalCohomologyClassEquiv X n (Submodule.Quotient.mk b) ↔ _
  rw [(rationalCohomologyClassEquiv X n).injective.eq_iff, Submodule.Quotient.eq]

set_option backward.isDefEq.respectTransparency false in
lemma rationalCupCocyclesAt_sub_left (X : TopCat.{u}) (p q r : ℕ) (h : p+q = r)
    (a b : rationalCocycle X p) (d : rationalCocycle X q) :
    rationalCupCocyclesAt X p q r h (a-b) d =
      rationalCupCocyclesAt X p q r h a d - rationalCupCocyclesAt X p q r h b d := by
  apply Subtype.ext
  apply simplicialCochainValues_injective (TopCat.toSSet.obj X) r
  change simplicialCochainValues _ r (simplicialCochainOfValues _ r _) =
    (fun x => simplicialCochainValues _ r (simplicialCochainOfValues _ r _) x -
      simplicialCochainValues _ r (simplicialCochainOfValues _ r _) x)
  simp only [simplicialCochainValues_ofValues]
  funext x
  exact sub_mul _ _ _

set_option backward.isDefEq.respectTransparency false in
lemma rationalCupCocyclesAt_sub_right (X : TopCat.{u}) (p q r : ℕ) (h : p+q = r)
    (c : rationalCocycle X p) (a b : rationalCocycle X q) :
    rationalCupCocyclesAt X p q r h c (a-b) =
      rationalCupCocyclesAt X p q r h c a - rationalCupCocyclesAt X p q r h c b := by
  apply Subtype.ext
  apply simplicialCochainValues_injective (TopCat.toSSet.obj X) r
  change simplicialCochainValues _ r (simplicialCochainOfValues _ r _) =
    (fun x => simplicialCochainValues _ r (simplicialCochainOfValues _ r _) x -
      simplicialCochainValues _ r (simplicialCochainOfValues _ r _) x)
  simp only [simplicialCochainValues_ofValues]
  funext x
  exact mul_sub _ _ _

set_option backward.isDefEq.respectTransparency false in
lemma rationalCupCocyclesAt_boundary_left (X : TopCat.{u}) (p q r : ℕ) (h : p+q = r)
    (c : rationalCocycle X p) (d : rationalCocycle X q)
    (hc : c ∈ LinearMap.range (rationalDegreeShortComplex X p).moduleCatToCycles) :
    rationalCupCocyclesAt X p q r h c d ∈ LinearMap.range (rationalDegreeShortComplex X r).moduleCatToCycles := by
  rcases p with _ | p
  · obtain ⟨η, hη⟩ := hc
    have hc0 : c = 0 := by
      apply Subtype.ext
      rw [← hη]
      change (rationalCochainComplex X).d 0 0 η = 0
      rw [(rationalCochainComplex X).shape 0 0 (by simp)]
      rfl
    rw [hc0]
    have h0 : rationalCupCocyclesAt X 0 q r h 0 d = 0 := by
      apply Subtype.ext
      apply simplicialCochainValues_injective (TopCat.toSSet.obj X) r
      change simplicialCochainValues _ r (simplicialCochainOfValues _ r _) = 0
      rw [simplicialCochainValues_ofValues]
      funext x
      simp [simplicialCochainValues]
    rw [h0]
    exact Submodule.zero_mem _
  · have hr : r = p+q+1 := by omega
    cases hr
    obtain ⟨η,hη⟩ := hc
    have hη' : (rationalCochainComplex X).d p (p+1) η = c.1 := congrArg Subtype.val hη
    refine ⟨rationalCupCochains X p q η d.1, Subtype.ext ?_⟩
    change (rationalCochainComplex X).d (p+q) (p+q+1) (rationalCupCochains X p q η d.1) =
      rationalCupCochainsAt X (p+1) q (p+q+1) (by omega) c.1 d.1
    rw [← hη']
    exact (rationalCupCochainsAt_left_boundary X p q η d.1 (LinearMap.mem_ker.mp d.2)).symm

set_option backward.isDefEq.respectTransparency false in
lemma rationalCupCocyclesAt_boundary_right (X : TopCat.{u}) (p q r : ℕ) (h : p+q = r)
    (c : rationalCocycle X p) (d : rationalCocycle X q)
    (hd : d ∈ LinearMap.range (rationalDegreeShortComplex X q).moduleCatToCycles) :
    rationalCupCocyclesAt X p q r h c d ∈ LinearMap.range (rationalDegreeShortComplex X r).moduleCatToCycles := by
  rcases q with _ | q
  · obtain ⟨η, hη⟩ := hd
    have hd0 : d = 0 := by
      apply Subtype.ext
      rw [← hη]
      change (rationalCochainComplex X).d 0 0 η = 0
      rw [(rationalCochainComplex X).shape 0 0 (by simp)]
      rfl
    rw [hd0]
    have h0 : rationalCupCocyclesAt X p 0 r h c 0 = 0 := by
      apply Subtype.ext
      apply simplicialCochainValues_injective (TopCat.toSSet.obj X) r
      change simplicialCochainValues _ r (simplicialCochainOfValues _ r _) = 0
      rw [simplicialCochainValues_ofValues]
      funext x
      simp [simplicialCochainValues]
    rw [h0]
    exact Submodule.zero_mem _
  · have hr : r = p+q+1 := by omega
    cases hr
    obtain ⟨η,hη⟩ := hd
    have hη' : (rationalCochainComplex X).d q (q+1) η = d.1 := congrArg Subtype.val hη
    refine ⟨(-1 : ℚ)^p • rationalCupCochains X p q c.1 η, Subtype.ext ?_⟩
    change (rationalCochainComplex X).d (p+q) (p+q+1) ((-1 : ℚ)^p • rationalCupCochains X p q c.1 η) =
      rationalCupCochainsAt X p (q+1) (p+q+1) (by omega) c.1 d.1
    rw [← hη', map_smul, ← rationalCupCochainsAt_right_boundary X p q c.1 η (LinearMap.mem_ker.mp c.2), smul_smul]
    rw [show (-1 : ℚ)^p * (-1 : ℚ)^p = 1 by rw [← mul_pow]; norm_num, one_smul]

lemma rationalCupCocyclesAt_class_congr_left (X : TopCat.{u}) (p q r : ℕ) (h : p+q = r)
    (a b : rationalCocycle X p) (d : rationalCocycle X q)
    (hab : rationalCohomologyClass X p a = rationalCohomologyClass X p b) :
    rationalCohomologyClass X r (rationalCupCocyclesAt X p q r h a d) =
      rationalCohomologyClass X r (rationalCupCocyclesAt X p q r h b d) := by
  apply (rationalCohomologyClass_eq_iff X r _ _).mpr
  rw [← rationalCupCocyclesAt_sub_left]
  exact rationalCupCocyclesAt_boundary_left X p q r h (a-b) d ((rationalCohomologyClass_eq_iff X p a b).mp hab)

lemma rationalCupCocyclesAt_class_congr_right (X : TopCat.{u}) (p q r : ℕ) (h : p+q = r)
    (c : rationalCocycle X p) (a b : rationalCocycle X q)
    (hab : rationalCohomologyClass X q a = rationalCohomologyClass X q b) :
    rationalCohomologyClass X r (rationalCupCocyclesAt X p q r h c a) =
      rationalCohomologyClass X r (rationalCupCocyclesAt X p q r h c b) := by
  apply (rationalCohomologyClass_eq_iff X r _ _).mpr
  rw [← rationalCupCocyclesAt_sub_right]
  exact rationalCupCocyclesAt_boundary_right X p q r h c (a-b) ((rationalCohomologyClass_eq_iff X q a b).mp hab)

@[simp] theorem rationalCohomologyClass_representative (X : TopCat.{u}) (n : ℕ) (a : rationalCohomology X n) :
    rationalCohomologyClass X n (rationalCohomologyRepresentative X n a) = a :=
  (rationalCohomologyClass_surjective X n a).choose_spec

theorem rationalCupProduct_classes (X : TopCat.{u}) (p q r : ℕ) (h : p+q=r)
    (a : rationalCocycle X p) (b : rationalCocycle X q) :
    rationalCupProduct X p q r h (rationalCohomologyClass X p a) (rationalCohomologyClass X q b) =
      rationalCohomologyClass X r (rationalCupCocyclesAt X p q r h a b) := by
  unfold rationalCupProduct
  rw [rationalCupCocyclesAt_class_congr_left X p q r h _ a _ (rationalCohomologyClass_representative _ _ _),
    rationalCupCocyclesAt_class_congr_right X p q r h a _ b (rationalCohomologyClass_representative _ _ _)]

lemma simplexInterval_id (n : ℕ) : simplexInterval 0 n n (by omega) = 𝟙 ⦋n⦌ := by
  apply SimplexCategory.Hom.ext
  ext j
  change 0+j.val = j.val
  omega

set_option backward.isDefEq.respectTransparency false in
theorem rationalCupProduct_unit_right (X : TopCat.{u}) (p : ℕ) (a : rationalCohomology X p) :
    rationalCupProduct X p 0 p (by omega) a (rationalCohomologyUnit X) = a := by
  obtain ⟨c,rfl⟩ := rationalCohomologyClass_surjective X p a
  rw [rationalCohomologyUnit, rationalCupProduct_classes]
  congr 1
  apply Subtype.ext
  let S := TopCat.toSSet.obj X
  apply simplicialCochainValues_injective S p
  change simplicialCochainValues S p (simplicialCochainOfValues S p
    (fun x => simplicialCochainValues S p c.1 (simplexRestriction S 0 p p (by omega) x) *
      simplicialCochainValues S 0 (simplicialCochainOfValues S 0 (fun _ => 1))
        (simplexRestriction S p 0 p (by omega) x))) = simplicialCochainValues S p c.1
  rw [simplicialCochainValues_ofValues, simplicialCochainValues_ofValues]
  funext x
  simp [simplexRestriction, simplexInterval_id]

theorem cupCharacteristicNumber_degree_zero {d : ℕ} {G : Type u} [Group G]
    (M : ClosedOrientedManifold.{u} d) (f : M.space ⟶ classifyingSpace G)
    (x : rationalCohomology (classifyingSpace G) d) :
    cupCharacteristicNumber M f d 0 (by omega) x (rationalCohomologyUnit M.space) = higherSignatureZero M f x := by
  unfold cupCharacteristicNumber higherSignatureZero
  rw [rationalCupProduct_unit_right, rationalCohomologyMap_apply]

end CupProduct

section CohomologyNaturality

open ShortComplex

attribute [local implicit_reducible] ShortComplex.moduleCatMk ShortComplex.moduleCatLeftHomologyData

def shortComplexHomologyClass (S : ShortComplex (ModuleCat.{u} ℚ)) :
    LinearMap.ker S.g.hom →ₗ[ℚ] S.homology :=
  S.moduleCatHomologyIso.inv.hom.comp (LinearMap.range S.moduleCatToCycles).mkQ

theorem shortComplexHomologyClass_surjective (S : ShortComplex (ModuleCat.{u} ℚ)) :
    Function.Surjective (shortComplexHomologyClass S) :=
  S.moduleCatHomologyIso.toLinearEquiv.symm.surjective.comp (Submodule.mkQ_surjective _)

set_option backward.isDefEq.respectTransparency false in
def shortComplexCycleMap {S T : ShortComplex (ModuleCat.{u} ℚ)} (f : S ⟶ T) :
    LinearMap.ker S.g.hom →ₗ[ℚ] LinearMap.ker T.g.hom :=
  f.τ₂.hom.restrict (fun z hz => by
    change T.g.hom (f.τ₂.hom z) = 0
    have hf := ConcreteCategory.congr_hom f.comm₂₃ z
    change T.g.hom (f.τ₂.hom z) = f.τ₃.hom (S.g.hom z) at hf
    rw [LinearMap.mem_ker.mp hz, map_zero] at hf
    exact hf)

set_option backward.isDefEq.respectTransparency false in
lemma shortComplexCyclesIso_natural {S T : ShortComplex (ModuleCat.{u} ℚ)} (f : S ⟶ T) :
    S.moduleCatCyclesIso.inv ≫ cyclesMap f = ModuleCat.ofHom (shortComplexCycleMap f) ≫ T.moduleCatCyclesIso.inv := by
  rw [← cancel_mono T.iCycles]
  simp only [Category.assoc, ShortComplex.cyclesMap_i, moduleCatCyclesIso_inv_iCycles_assoc,
    moduleCatCyclesIso_inv_iCycles]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma shortComplexHomologyClass_natural {S T : ShortComplex (ModuleCat.{u} ℚ)} (f : S ⟶ T)
    (z : LinearMap.ker S.g.hom) :
    (homologyMap f).hom (shortComplexHomologyClass S z) = shortComplexHomologyClass T (shortComplexCycleMap f z) := by
  have h : S.moduleCatCyclesIso.inv ≫ S.homologyπ ≫ homologyMap f =
      ModuleCat.ofHom (shortComplexCycleMap f) ≫ T.moduleCatCyclesIso.inv ≫ T.homologyπ := by
    rw [ShortComplex.homologyπ_naturality, ← Category.assoc, shortComplexCyclesIso_natural, Category.assoc]
  exact ConcreteCategory.congr_hom h z

set_option backward.isDefEq.respectTransparency false in
def dualShortComplexMap {S T : ShortComplex (ModuleCat.{u} ℚ)} (f : S ⟶ T) :
    dualShortComplex T ⟶ dualShortComplex S where
  τ₁ := ModuleCat.ofHom f.τ₃.hom.dualMap
  τ₂ := ModuleCat.ofHom f.τ₂.hom.dualMap
  τ₃ := ModuleCat.ofHom f.τ₁.hom.dualMap
  comm₁₂ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    change Module.Dual ℚ T.X₃ at φ
    apply LinearMap.ext
    intro z
    exact congrArg φ (ConcreteCategory.congr_hom f.comm₂₃ z).symm
  comm₂₃ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    change Module.Dual ℚ T.X₂ at φ
    apply LinearMap.ext
    intro z
    exact congrArg φ (ConcreteCategory.congr_hom f.comm₁₂ z).symm

set_option backward.isDefEq.respectTransparency false in
lemma dualHomologyEquiv_on_class (S : ShortComplex (ModuleCat.{u} ℚ))
    (φ : LinearMap.ker S.f.hom.dualMap) (z : LinearMap.ker S.g.hom) :
    dualHomologyEquiv S (shortComplexHomologyClass (dualShortComplex S) φ)
      (shortComplexHomologyClass S z) = φ.1 z.1 := by
  change cohomologyEvaluation S
    ((dualShortComplex S).moduleCatHomologyIso.hom.hom ((dualShortComplex S).moduleCatHomologyIso.inv.hom
      (Submodule.Quotient.mk φ)))
    (S.moduleCatHomologyIso.hom.hom (S.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk z))) = _
  rw [show (dualShortComplex S).moduleCatHomologyIso.hom.hom ((dualShortComplex S).moduleCatHomologyIso.inv.hom
      (Submodule.Quotient.mk φ)) = Submodule.Quotient.mk φ from
    ConcreteCategory.congr_hom (dualShortComplex S).moduleCatHomologyIso.inv_hom_id _,
    show S.moduleCatHomologyIso.hom.hom (S.moduleCatHomologyIso.inv.hom (Submodule.Quotient.mk z)) =
      Submodule.Quotient.mk z from ConcreteCategory.congr_hom S.moduleCatHomologyIso.inv_hom_id _]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem dualHomologyEquiv_natural {S T : ShortComplex (ModuleCat.{u} ℚ)} (f : S ⟶ T)
    (a : (dualShortComplex T).homology) :
    dualHomologyEquiv S ((homologyMap (dualShortComplexMap f)).hom a) =
      (homologyMap f).hom.dualMap (dualHomologyEquiv T a) := by
  obtain ⟨φ,rfl⟩ := shortComplexHomologyClass_surjective (dualShortComplex T) a
  ext z
  obtain ⟨x,rfl⟩ := shortComplexHomologyClass_surjective S z
  change dualHomologyEquiv S ((homologyMap (dualShortComplexMap f)).hom
    (shortComplexHomologyClass (dualShortComplex T) φ)) (shortComplexHomologyClass S x) =
    dualHomologyEquiv T (shortComplexHomologyClass (dualShortComplex T) φ)
      ((homologyMap f).hom (shortComplexHomologyClass S x))
  rw [shortComplexHomologyClass_natural, shortComplexHomologyClass_natural,
    dualHomologyEquiv_on_class, dualHomologyEquiv_on_class]
  rfl

set_option backward.isDefEq.respectTransparency false in
def rationalCochainPullback {X Y : TopCat.{u}} (f : X ⟶ Y) :
    rationalCochainComplex Y ⟶ rationalCochainComplex X where
  f n := ModuleCat.ofHom ((rationalSingularChainFunctor.map f).f n).hom.dualMap
  comm' i j hij := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro z
    exact congrArg φ (ConcreteCategory.congr_hom ((rationalSingularChainFunctor.map f).comm j i) z).symm

set_option backward.isDefEq.respectTransparency false in
def rationalDualShortComplexIso (X : TopCat.{u}) (n : ℕ) :
    (rationalCochainComplex X).sc n ≅ dualShortComplex ((rationalSingularChainFunctor.obj X).sc n) :=
  have hprev : (ComplexShape.up ℕ).prev n = (ComplexShape.down ℕ).next n := by cases n <;> simp
  have hnext : (ComplexShape.up ℕ).next n = (ComplexShape.down ℕ).prev n := by simp
  (rationalCochainComplex X).isoSc' (c := ComplexShape.up ℕ) _ _ _ hprev hnext

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma rationalDualShortComplexIso_natural {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℚ) (.up ℕ) n).map (rationalCochainPullback f) ≫
      (rationalDualShortComplexIso X n).hom =
    (rationalDualShortComplexIso Y n).hom ≫
      dualShortComplexMap ((HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℚ) (.down ℕ) n).map
        (rationalSingularChainFunctor.map f)) := rfl

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem rationalCohomologyEquiv_natural {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ)
    (a : (rationalCochainComplex Y).homology n) :
    rationalCohomologyEquiv X n (HomologicalComplex.homologyMap (rationalCochainPullback f) n a) =
      rationalCohomologyMap f n (rationalCohomologyEquiv Y n a) := by
  have h := congrArg (ShortComplex.homologyFunctor (ModuleCat.{u} ℚ)).map (rationalDualShortComplexIso_natural f n)
  rw [Functor.map_comp, Functor.map_comp] at h
  have ha := ConcreteCategory.congr_hom h a
  let S := (rationalSingularChainFunctor.obj X).sc n
  let T := (rationalSingularChainFunctor.obj Y).sc n
  let g : S ⟶ T := (HomologicalComplex.shortComplexFunctor (ModuleCat.{u} ℚ) (.down ℕ) n).map
    (rationalSingularChainFunctor.map f)
  change dualHomologyEquiv S
    (ShortComplex.homologyMap (rationalDualShortComplexIso X n).hom
      (HomologicalComplex.homologyMap (rationalCochainPullback f) n a)) =
    (ShortComplex.homologyMap g).hom.dualMap
      (dualHomologyEquiv T (ShortComplex.homologyMap (rationalDualShortComplexIso Y n).hom a))
  rw [show ShortComplex.homologyMap (rationalDualShortComplexIso X n).hom
      (HomologicalComplex.homologyMap (rationalCochainPullback f) n a) =
    ShortComplex.homologyMap (dualShortComplexMap g)
      (ShortComplex.homologyMap (rationalDualShortComplexIso Y n).hom a) from ha]
  exact dualHomologyEquiv_natural g _

end CohomologyNaturality

section CapProduct

open scoped Simplicial
open Limits ShortComplex

attribute [local implicit_reducible] ShortComplex.moduleCatLeftHomologyData

def rationalCapChainMapAt (X : TopCat.{u}) (p q r : ℕ) (h : p+q=r)
    (φ : (rationalCochainComplex X).X q) :
    (rationalSingularChainFunctor.obj X).X r ⟶ (rationalSingularChainFunctor.obj X).X p :=
  let S := TopCat.toSSet.obj X
  Sigma.desc fun x : S _⦋r⦌ => ModuleCat.ofHom (X := rationalCoefficient.{u})
    (Y := (rationalSingularChainFunctor.obj X).X p)
    ((LinearMap.toSpanSingleton ℚ _ ((simplicialCochainValues S q φ (simplexRestriction S p q r (by omega) x)) •
      (S.ιChainComplex (simplexRestriction S 0 p r (by omega) x) (R := rationalCoefficient.{u})) (ULift.up 1))).comp
      ULift.moduleEquiv.toLinearMap)

set_option backward.isDefEq.respectTransparency false in
lemma rationalCapChainMapAt_on_simplex (X : TopCat.{u}) (p q r : ℕ) (h : p+q=r)
    (φ : (rationalCochainComplex X).X q) (x : (TopCat.toSSet.obj X) _⦋r⦌) :
    rationalCapChainMapAt X p q r h φ
      ((TopCat.toSSet.obj X).ιChainComplex x (R := rationalCoefficient.{u}) (ULift.up 1)) =
        (simplicialCochainValues (TopCat.toSSet.obj X) q φ (simplexRestriction (TopCat.toSSet.obj X) p q r (by omega) x)) •
        ((TopCat.toSSet.obj X).ιChainComplex (R := rationalCoefficient.{u})
          (simplexRestriction (TopCat.toSSet.obj X) 0 p r (by omega) x) (ULift.up 1)) := by
  let S := TopCat.toSSet.obj X
  have h' : S.ιChainComplex x (R := rationalCoefficient.{u}) ≫ rationalCapChainMapAt X p q r h φ =
      ModuleCat.ofHom (X := rationalCoefficient.{u}) (Y := (rationalSingularChainFunctor.obj X).X p)
        ((LinearMap.toSpanSingleton ℚ _ ((simplicialCochainValues S q φ (simplexRestriction S p q r (by omega) x)) •
          (S.ιChainComplex (simplexRestriction S 0 p r (by omega) x) (R := rationalCoefficient.{u})) (ULift.up 1))).comp
          ULift.moduleEquiv.toLinearMap) := Sigma.ι_comp_desc _ _
  have heval := ConcreteCategory.congr_hom h' (ULift.up 1)
  change rationalCapChainMapAt X p q r h φ (S.ιChainComplex x (R := rationalCoefficient.{u}) (ULift.up 1)) =
    (1 : ℚ) • ((simplicialCochainValues S q φ (simplexRestriction S p q r (by omega) x)) •
      (S.ιChainComplex (simplexRestriction S 0 p r (by omega) x) (R := rationalCoefficient.{u})) (ULift.up 1)) at heval
  simpa only [one_smul, S] using heval

set_option backward.isDefEq.respectTransparency false in
theorem rationalCapChainMapAt_pairing (X : TopCat.{u}) (p q r : ℕ) (h : p+q=r)
    (φ : (rationalCochainComplex X).X q) (ψ : (rationalCochainComplex X).X p)
    (z : (rationalSingularChainFunctor.obj X).X r) :
    ψ (rationalCapChainMapAt X p q r h φ z) = rationalCupCochainsAt X p q r h ψ φ z := by
  let S := TopCat.toSSet.obj X
  have hlin : ψ.comp (rationalCapChainMapAt X p q r h φ).hom = rationalCupCochainsAt X p q r h ψ φ := by
    apply simplicialCochainValues_injective S r
    change simplicialCochainValues S r _ = simplicialCochainValues S r (simplicialCochainOfValues S r _)
    rw [simplicialCochainValues_ofValues]
    funext x
    change ψ (rationalCapChainMapAt X p q r h φ (S.ιChainComplex x (R := rationalCoefficient.{u}) (ULift.up 1))) = _
    rw [rationalCapChainMapAt_on_simplex, map_smul, smul_eq_mul]
    exact mul_comm _ _
  exact LinearMap.congr_fun hlin z

abbrev rationalChainDegreeShortComplex (X : TopCat.{u}) (n : ℕ) : ShortComplex (ModuleCat.{u} ℚ) :=
  (rationalSingularChainFunctor.obj X).sc' (n+1) n (n-1)

abbrev rationalCycle (X : TopCat.{u}) (n : ℕ) : Type u :=
  LinearMap.ker (rationalChainDegreeShortComplex X n).g.hom

def rationalHomologyClass (X : TopCat.{u}) (n : ℕ) : rationalCycle X n →ₗ[ℚ] rationalHomology X n :=
  (ShortComplex.homologyMapIso ((rationalSingularChainFunctor.obj X).isoSc'
    (c := ComplexShape.down ℕ) (n+1) n (n-1) (by simp) (by cases n <;> simp)).symm).hom.hom.comp
      (shortComplexHomologyClass (rationalChainDegreeShortComplex X n))

theorem rationalHomologyClass_surjective (X : TopCat.{u}) (n : ℕ) :
    Function.Surjective (rationalHomologyClass X n) :=
  (ShortComplex.homologyMapIso ((rationalSingularChainFunctor.obj X).isoSc'
      (c := ComplexShape.down ℕ) (n+1) n (n-1) (by simp) (by cases n <;> simp)).symm).toLinearEquiv.surjective.comp
        (shortComplexHomologyClass_surjective (rationalChainDegreeShortComplex X n))

set_option backward.isDefEq.respectTransparency false in
def rationalCapCycleMapAt (X : TopCat.{u}) (p q r : ℕ) (h : p+q=r)
    (φ : rationalCocycle X q) (z : rationalCycle X r) : rationalCycle X p := by
  refine ⟨rationalCapChainMapAt X p q r h φ.1 z.1, LinearMap.mem_ker.mpr ?_⟩
  rcases p with _ | p
  · change (rationalSingularChainFunctor.obj X).d 0 0 _ = 0
    rw [(rationalSingularChainFunctor.obj X).shape 0 0 (by simp)]
    rfl
  · have hr : r = p+q+1 := by omega
    cases hr
    apply (Module.eval_apply_injective ℚ)
    ext ψ
    change Module.Dual ℚ ((rationalSingularChainFunctor.obj X).X p) at ψ
    change (ψ (((rationalSingularChainFunctor.obj X).d (p+1) p)
      (rationalCapChainMapAt X (p+1) q (p+q+1) h φ.1 z.1))) = ψ 0
    rw [map_zero]
    change ((((rationalSingularChainFunctor.obj X).d (p+1) p).hom.dualMap ψ)
      (rationalCapChainMapAt X (p+1) q (p+q+1) h φ.1 z.1)) = 0
    have hp := rationalCapChainMapAt_pairing X (p+1) q (p+q+1) h φ.1
      (show (rationalCochainComplex X).X (p+1) from
        ((rationalSingularChainFunctor.obj X).d (p+1) p).hom.dualMap ψ) z.1
    refine hp.trans ?_
    change rationalCupCochainsAt X (p+1) q (p+q+1) h
      ((rationalCochainComplex X).d p (p+1) ψ) φ.1 z.1 = 0
    rw [rationalCupCochainsAt_left_boundary X p q ψ φ.1 (LinearMap.mem_ker.mp φ.2)]
    change (rationalCupCochains X p q ψ φ.1) (((rationalSingularChainFunctor.obj X).d (p+q+1) (p+q)) z.1) = 0
    have hz : ((rationalSingularChainFunctor.obj X).d (p+q+1) (p+q)) z.1 = 0 := LinearMap.mem_ker.mp z.2
    rw [hz, map_zero]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem rationalCohomologyClass_eval_homologyClass (X : TopCat.{u}) (n : ℕ)
    (φ : rationalCocycle X n) (z : rationalCycle X n) :
    rationalCohomologyClass X n φ (rationalHomologyClass X n z) =
      (show Module.Dual ℚ ((rationalSingularChainFunctor.obj X).X n) from φ.1) z.1 := by
  let S := (rationalSingularChainFunctor.obj X).sc n
  let A := rationalDegreeShortComplex X n
  let B := rationalChainDegreeShortComplex X n
  let eC : (rationalCochainComplex X).sc n ≅ A := (rationalCochainComplex X).isoSc'
    (c := .up ℕ) (n-1) n (n+1) (by cases n <;> simp) (by simp)
  let eH : S ≅ B := (rationalSingularChainFunctor.obj X).isoSc'
    (c := .down ℕ) (n+1) n (n-1) (by simp) (by cases n <;> simp)
  let eD := rationalDualShortComplexIso X n
  change dualHomologyEquiv S (ShortComplex.homologyMap eD.hom
    (ShortComplex.homologyMap eC.inv (shortComplexHomologyClass A φ)))
      (ShortComplex.homologyMap eH.inv (shortComplexHomologyClass B z)) = _
  rw [← ConcreteCategory.comp_apply, ← ShortComplex.homologyMap_comp]
  rw [shortComplexHomologyClass_natural, shortComplexHomologyClass_natural, dualHomologyEquiv_on_class]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem rationalCapCycleMapAt_pairing (X : TopCat.{u}) (p q r : ℕ) (h : p+q=r)
    (φ : rationalCocycle X q) (ψ : rationalCocycle X p) (z : rationalCycle X r) :
    rationalCohomologyClass X p ψ (rationalHomologyClass X p (rationalCapCycleMapAt X p q r h φ z)) =
      rationalCupProduct X p q r h (rationalCohomologyClass X p ψ) (rationalCohomologyClass X q φ)
        (rationalHomologyClass X r z) := by
  rw [rationalCupProduct_classes, rationalCohomologyClass_eval_homologyClass,
    rationalCohomologyClass_eval_homologyClass]
  all_goals exact rationalCapChainMapAt_pairing X p q r h φ.1 ψ.1 z.1

def rationalHomologyRepresentative (X : TopCat.{u}) (n : ℕ) (z : rationalHomology X n) : rationalCycle X n :=
  (rationalHomologyClass_surjective X n z).choose

@[simp] theorem rationalHomologyClass_representative (X : TopCat.{u}) (n : ℕ) (z : rationalHomology X n) :
    rationalHomologyClass X n (rationalHomologyRepresentative X n z) = z :=
  (rationalHomologyClass_surjective X n z).choose_spec

def rationalCapProduct (X : TopCat.{u}) (p q r : ℕ) (h : p+q=r)
    (φ : rationalCohomology X q) (z : rationalHomology X r) : rationalHomology X p :=
  rationalHomologyClass X p (rationalCapCycleMapAt X p q r h
    (rationalCohomologyRepresentative X q φ) (rationalHomologyRepresentative X r z))

theorem rationalCapProduct_pairing (X : TopCat.{u}) (p q r : ℕ) (h : p+q=r)
    (φ : rationalCohomology X q) (ψ : rationalCohomology X p) (z : rationalHomology X r) :
    ψ (rationalCapProduct X p q r h φ z) = rationalCupProduct X p q r h ψ φ z := by
  obtain ⟨ψ', rfl⟩ := rationalCohomologyClass_surjective X p ψ
  unfold rationalCapProduct
  rw [rationalCapCycleMapAt_pairing, rationalCohomologyClass_representative, rationalHomologyClass_representative]

theorem rationalCapProduct_classes (X : TopCat.{u}) (p q r : ℕ) (h : p+q=r)
    (φ : rationalCocycle X q) (z : rationalCycle X r) :
    rationalCapProduct X p q r h (rationalCohomologyClass X q φ) (rationalHomologyClass X r z) =
      rationalHomologyClass X p (rationalCapCycleMapAt X p q r h φ z) := by
  apply rationalHomology_eq_of_pairings_eq
  intro ψ
  obtain ⟨ψ',rfl⟩ := rationalCohomologyClass_surjective X p ψ
  rw [rationalCapProduct_pairing, rationalCapCycleMapAt_pairing]

theorem cupCharacteristicNumber_cap {d : ℕ} {G : Type u} [Group G]
    (M : ClosedOrientedManifold.{u} d) (f : M.space ⟶ classifyingSpace G)
    (p q : ℕ) (h : p+q=d) (x : rationalCohomology (classifyingSpace G) p) (c : rationalCohomology M.space q) :
    cupCharacteristicNumber M f p q h x c =
      x (rationalHomologyMap f p (rationalCapProduct M.space p q d h c M.rationalFundamentalClass)) := by
  unfold cupCharacteristicNumber
  rw [← rationalCapProduct_pairing, rationalCohomologyMap_apply]

end CapProduct

end Novikov
