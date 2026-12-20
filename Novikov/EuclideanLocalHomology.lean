module

public import Novikov.EuclideanPuncturedHomology
public import Novikov.RelativeExcision

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u

abbrev euclideanSpace (d : ℕ) := TopCat.of (Fin d → ℝ)

abbrev euclideanPuncture (d : ℕ) : Set (euclideanSpace d) := {x | x ≠ 0}

def freeSingularHomologyIso (X : TopCat.{u}) (n : ℕ) :
    (freeSimplicialComplex (TopCat.toSSet.obj X)).homology n ≅ rationalHomology X n :=
  (homologyFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) n).mapIso (simpChainFreeComplexIso (TopCat.toSSet.obj X)).symm

lemma contractibleFreeSingularHomologyIsZero (X : TopCat.{u}) [ContractibleSpace X] (n : ℕ) :
    IsZero ((freeSimplicialComplex (TopCat.toSSet.obj X)).homology (n+1)) :=
  IsZero.of_iso (contractibleHomologySuccIsZero X n) (freeSingularHomologyIso X (n+1))

def euclideanLocalHomologyShift (d n : ℕ) :
    (relativeSingularComplex (X := euclideanSpace d) (euclideanPuncture d)).homology (n+2) ≅ rationalHomology (puncturedEuclideanSpace d) (n+1) :=
  (relativeSingularShortExact (euclideanPuncture d)).δIso (n+2) (n+1) (by simp)
    (contractibleFreeSingularHomologyIsZero (euclideanSpace d) (n+1)) (contractibleFreeSingularHomologyIsZero (euclideanSpace d) n) ≪≫
  freeSingularHomologyIso (puncturedEuclideanSpace d) (n+1)

def euclideanLocalTopHomologyEquiv (d : ℕ) : (relativeSingularComplex (X := euclideanSpace (d+2)) (euclideanPuncture (d+2))).homology (d+2) ≃ₗ[ℚ] ℚ :=
  (euclideanLocalHomologyShift (d+2) d).toLinearEquiv.trans (puncturedEuclideanTopHomologyEquiv d)

theorem euclideanLocalHigherOffTop (d n : ℕ) (hne : n+2 ≠ d+1) :
    IsZero ((relativeSingularComplex (X := euclideanSpace (d+1)) (euclideanPuncture (d+1))).homology (n+2)) :=
  IsZero.of_iso (puncturedEuclideanHomologyOffTop d n (by omega)) (euclideanLocalHomologyShift (d+1) n)

def euclideanPointHomotopyEquiv (d : ℕ) (x : euclideanSpace d) :
    ContinuousMap.HomotopyEquiv homologyPoint.{0} (euclideanSpace d) where
  toFun := ContinuousMap.const _ x
  invFun := ContinuousMap.const _ PUnit.unit
  left_inv := by
    have h : (ContinuousMap.const (euclideanSpace d) PUnit.unit).comp (ContinuousMap.const homologyPoint.{0} x) = ContinuousMap.id homologyPoint.{0} := by
      ext y
    rw [h]
  right_inv := ⟨{
    toFun := fun p => (1-(p.1:ℝ)) • x+(p.1:ℝ) • p.2
    continuous_toFun := by fun_prop
    map_zero_left := by intro y; simp
    map_one_left := by intro y; simp
  }⟩

lemma euclideanPunctureMap_zero_surjective (d : ℕ) (hd : 0<d) : Function.Surjective (rationalHomologyMap (singularSubspaceIncl (euclideanPuncture d)) 0) := by
  let x : euclideanSpace d := fun _ => 1
  have hx : x ≠ 0 := by
    intro h
    have hi := congrFun h (⟨0,hd⟩ : Fin d)
    exact one_ne_zero hi
  let p : homologyPoint.{0} ⟶ TopCat.of (euclideanPuncture d) := TopCat.ofHom (ContinuousMap.const _ ⟨x,hx⟩)
  have he : p ≫ singularSubspaceIncl (euclideanPuncture d) = TopCat.ofHom (euclideanPointHomotopyEquiv d x).toFun := rfl
  have hs := (rationalHomologyEquivOfHomotopy (euclideanPointHomotopyEquiv d x) 0).surjective
  change Function.Surjective (rationalHomologyMap (TopCat.ofHom (euclideanPointHomotopyEquiv d x).toFun) 0) at hs
  rw [←he,rationalHomologyMap_comp] at hs
  exact Function.Surjective.of_comp hs

lemma freeSingularHomologyIso_natural {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) :
    homologyMap (freeSimplicialComplexMap (TopCat.toSSet.map f)) n ≫ (freeSingularHomologyIso Y n).hom =
      (freeSingularHomologyIso X n).hom ≫ ModuleCat.ofHom (rationalHomologyMap f n) := by
  have he := simpChainFreeComplexIso_natural (TopCat.toSSet.map f)
  have he' : freeSimplicialComplexMap (TopCat.toSSet.map f) ≫ (simpChainFreeComplexIso (TopCat.toSSet.obj Y)).inv =
      (simpChainFreeComplexIso (TopCat.toSSet.obj X)).inv ≫ SSet.chainComplexMap (TopCat.toSSet.map f) rationalCoefficient := by
    rw [←cancel_mono (simpChainFreeComplexIso (TopCat.toSSet.obj Y)).hom]
    simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id,he,Iso.inv_hom_id_assoc]
  change homologyMap (freeSimplicialComplexMap (TopCat.toSSet.map f)) n ≫ homologyMap (simpChainFreeComplexIso (TopCat.toSSet.obj Y)).inv n =
    homologyMap (simpChainFreeComplexIso (TopCat.toSSet.obj X)).inv n ≫ homologyMap (SSet.chainComplexMap (TopCat.toSSet.map f) rationalCoefficient) n
  rw [←homologyMap_comp,←homologyMap_comp,he']

lemma euclideanPunctureFreeMap_zero_epi (d : ℕ) (hd : 0<d) : Epi (homologyMap (singularSubspaceChainMap (euclideanPuncture d)) 0) := by
  have h := freeSingularHomologyIso_natural (singularSubspaceIncl (euclideanPuncture d)) 0
  have : Epi (ModuleCat.ofHom (rationalHomologyMap (singularSubspaceIncl (euclideanPuncture d)) 0)) :=
    (ModuleCat.epi_iff_surjective _).mpr (euclideanPunctureMap_zero_surjective d hd)
  have h' : Epi (homologyMap (singularSubspaceChainMap (euclideanPuncture d)) 0 ≫ (freeSingularHomologyIso (euclideanSpace d) 0).hom) := by
    change Epi (homologyMap (freeSimplicialComplexMap (TopCat.toSSet.map (singularSubspaceIncl (euclideanPuncture d)))) 0 ≫ (freeSingularHomologyIso (euclideanSpace d) 0).hom)
    rw [h]
    infer_instance
  exact (epi_comp_iff_of_isIso _ (freeSingularHomologyIso (euclideanSpace d) 0).hom).mp h'

lemma euclideanLocalHomologyZeroIsZero (d : ℕ) (hd : 0<d) :
    IsZero ((relativeSingularComplex (X := euclideanSpace d) (euclideanPuncture d)).homology 0) := by
  let A := euclideanPuncture d
  have hs := relativeSingularShortExact A
  have : Epi (homologyMap (singularSubspaceChainMap A) 0) := euclideanPunctureFreeMap_zero_epi d hd
  have := hs.mono_f
  have := hs.epi_g
  have hh : Epi ((relativeSingularComplexProjection A).f 0) := (hs.map (eval (ModuleCat ℚ) (ComplexShape.down ℕ) 0)).epi_g
  have : Epi (homologyMap (relativeSingularComplexProjection A) 0) := epi_homologyMap_of_epi_of_not_rel _ 0 (by intro j; simp)
  have hzero : homologyMap (relativeSingularComplexProjection A) 0 = 0 := by
    rw [←cancel_epi (homologyMap (singularSubspaceChainMap A) 0),comp_zero,←homologyMap_comp,singularSubspaceChainMap_projection,homologyMap_zero]
  rw [IsZero.iff_id_eq_zero,←cancel_epi (homologyMap (relativeSingularComplexProjection A) 0),hzero]
  simp

lemma euclideanLocalOneHomologyFinrank (d : ℕ) (hd : 0<d)
    [Module.Finite ℚ (rationalHomology (puncturedEuclideanSpace d) 0)] :
    Module.finrank ℚ ((relativeSingularComplex (X := euclideanSpace d) (euclideanPuncture d)).homology 1)+1 =
      Module.finrank ℚ (rationalHomology (puncturedEuclideanSpace d) 0) := by
  let A := euclideanPuncture d
  let f := relativeHomologyConnecting A 0
  let g := homologyMap (singularSubspaceChainMap A) 0
  have hf : Mono f := (relativeSingularShortExact A).mono_δ 1 0 (by simp) (contractibleFreeSingularHomologyIsZero (euclideanSpace d) 0)
  have hg : Epi g := euclideanPunctureFreeMap_zero_epi d hd
  have hrel := (relativeSingularHomology_exact_subspace A 0).moduleCat_range_eq_ker
  have hrange := LinearMap.finrank_range_of_inj ((ModuleCat.mono_iff_injective f).mp hf)
  have e : (freeSimplicialComplex (TopCat.toSSet.obj (TopCat.of A))).homology 0 ≃ₗ[ℚ] rationalHomology (puncturedEuclideanSpace d) 0 :=
    (freeSingularHomologyIso (puncturedEuclideanSpace d) 0).toLinearEquiv
  have : Module.Finite ℚ ((freeSimplicialComplex (TopCat.toSSet.obj (TopCat.of A))).homology 0) := Module.Finite.of_injective e.toLinearMap e.injective
  have hrank := LinearMap.finrank_range_add_finrank_ker g.hom
  have htop : LinearMap.range g.hom = ⊤ := LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective g).mp hg)
  have e' : (freeSimplicialComplex (TopCat.toSSet.obj (euclideanSpace d))).homology 0 ≃ₗ[ℚ] ℚ :=
    (freeSingularHomologyIso (euclideanSpace d) 0).toLinearEquiv.trans (contractibleHomologyZeroEquiv (euclideanSpace d))
  change LinearMap.range f.hom = LinearMap.ker g.hom at hrel
  rw [hrel] at hrange
  rw [htop,finrank_top,e'.finrank_eq,Module.finrank_self ℚ,e.finrank_eq,hrange] at hrank
  change 1 + Module.finrank ℚ ((relativeSingularComplex (X := euclideanSpace d) (euclideanPuncture d)).homology 1) = Module.finrank ℚ (rationalHomology (puncturedEuclideanSpace d) 0) at hrank
  omega

def euclideanLocalOneHomologyEquiv : (relativeSingularComplex (X := euclideanSpace 1) (euclideanPuncture 1)).homology 1 ≃ₗ[ℚ] ℚ := by
  have : Module.Finite ℚ (rationalHomology (puncturedEuclideanSpace 1) 0) :=
    Module.Finite.of_injective puncturedEuclideanOneHomologyZeroEquiv.toLinearMap puncturedEuclideanOneHomologyZeroEquiv.injective
  have hrank := euclideanLocalOneHomologyFinrank 1 zero_lt_one
  rw [puncturedEuclideanOneHomologyZeroEquiv.finrank_eq,Module.finrank_pi] at hrank
  have h : Module.finrank ℚ ((relativeSingularComplex (X := euclideanSpace 1) (euclideanPuncture 1)).homology 1) = 1 := by simpa using hrank
  have hf : Mono (relativeHomologyConnecting (euclideanPuncture 1) 0) :=
    (relativeSingularShortExact (euclideanPuncture 1)).mono_δ 1 0 (by simp) (contractibleFreeSingularHomologyIsZero (euclideanSpace 1) 0)
  have : Module.Finite ℚ ((freeSimplicialComplex (TopCat.toSSet.obj (TopCat.of (euclideanPuncture 1)))).homology 0) :=
    Module.Finite.of_injective (freeSingularHomologyIso (puncturedEuclideanSpace 1) 0).toLinearEquiv.toLinearMap (freeSingularHomologyIso (puncturedEuclideanSpace 1) 0).toLinearEquiv.injective
  have : Module.Finite ℚ ((relativeSingularComplex (X := euclideanSpace 1) (euclideanPuncture 1)).homology 1) :=
    Module.Finite.of_injective (relativeHomologyConnecting (euclideanPuncture 1) 0).hom ((ModuleCat.mono_iff_injective _).mp hf)
  exact LinearEquiv.ofFinrankEq _ _ (h.trans (Module.finrank_self ℚ).symm)

theorem euclideanLocalOneHomologyIsZero (d : ℕ) :
    IsZero ((relativeSingularComplex (X := euclideanSpace (d+2)) (euclideanPuncture (d+2))).homology 1) := by
  have e := puncturedEuclideanHomologyZeroEquiv d
  have : Module.Finite ℚ (rationalHomology (puncturedEuclideanSpace (d+2)) 0) := Module.Finite.of_injective e.toLinearMap e.injective
  have hrank := euclideanLocalOneHomologyFinrank (d+2) (by omega)
  rw [e.finrank_eq,Module.finrank_self ℚ] at hrank
  have h : Module.finrank ℚ ((relativeSingularComplex (X := euclideanSpace (d+2)) (euclideanPuncture (d+2))).homology 1) = 0 := by omega
  have hf : Mono (relativeHomologyConnecting (euclideanPuncture (d+2)) 0) :=
    (relativeSingularShortExact (euclideanPuncture (d+2))).mono_δ 1 0 (by simp) (contractibleFreeSingularHomologyIsZero (euclideanSpace (d+2)) 0)
  have : Module.Finite ℚ ((freeSimplicialComplex (TopCat.toSSet.obj (TopCat.of (euclideanPuncture (d+2))))).homology 0) :=
    Module.Finite.of_injective (freeSingularHomologyIso (puncturedEuclideanSpace (d+2)) 0).toLinearEquiv.toLinearMap (freeSingularHomologyIso (puncturedEuclideanSpace (d+2)) 0).toLinearEquiv.injective
  have : Module.Finite ℚ ((relativeSingularComplex (X := euclideanSpace (d+2)) (euclideanPuncture (d+2))).homology 1) :=
    Module.Finite.of_injective (relativeHomologyConnecting (euclideanPuncture (d+2)) 0).hom ((ModuleCat.mono_iff_injective _).mp hf)
  exact ModuleCat.isZero_iff_subsingleton.mpr (Module.finrank_zero_iff.mp h)

lemma singularInside_empty (X : TopCat.{u}) (n : ℕ) : singularInside (∅ : Set X) n = ∅ := by
  ext s
  constructor
  · intro hs
    let t : Convexity.StdSimplex ℝ (Fin (n+1)) := Convexity.StdSimplex.single 0
    exact hs (Set.mem_range_self t)
  · exact False.elim

instance relativeSingularEmptyProjectionIsIso (X : TopCat.{u}) :
    IsIso (relativeSingularComplexProjection (∅ : Set X)) := by
  have (n : ℕ) : IsIso ((relativeSingularComplexProjection (∅ : Set X)).f n) := by
    apply (ConcreteCategory.isIso_iff_bijective _).mpr
    change Function.Bijective (relativeSingularProject (∅ : Set X) n)
    constructor
    · apply LinearMap.ker_eq_bot.mp
      rw [basisProjection_ker,singularInside_empty,Finsupp.supported_empty]
    · exact fun c => ⟨c.1,basisProjection_retract _ c⟩
  exact HomologicalComplex.Hom.isIso_of_components _

lemma euclideanPuncture_zero : euclideanPuncture 0 = ∅ := by
  ext x
  constructor
  · intro hx
    exact hx (Subsingleton.elim _ _)
  · exact False.elim

def euclideanLocalZeroHomologyEquiv : (relativeSingularComplex (X := euclideanSpace 0) (euclideanPuncture 0)).homology 0 ≃ₗ[ℚ] ℚ := by
  rw [euclideanPuncture_zero]
  have : IsIso (relativeSingularComplexProjection (∅ : Set (euclideanSpace 0))) := relativeSingularEmptyProjectionIsIso (euclideanSpace 0)
  have : IsIso (homologyMap (relativeSingularComplexProjection (∅ : Set (euclideanSpace 0))) 0) := (homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) 0).map_isIso _
  exact (asIso (homologyMap (relativeSingularComplexProjection (∅ : Set (euclideanSpace 0))) 0)).symm.toLinearEquiv.trans
    ((freeSingularHomologyIso (euclideanSpace 0) 0).toLinearEquiv.trans (contractibleHomologyZeroEquiv (euclideanSpace 0)))

theorem euclideanLocalZeroHomologySuccIsZero (n : ℕ) :
    IsZero ((relativeSingularComplex (X := euclideanSpace 0) (euclideanPuncture 0)).homology (n+1)) := by
  rw [euclideanPuncture_zero]
  have : IsIso (relativeSingularComplexProjection (∅ : Set (euclideanSpace 0))) := relativeSingularEmptyProjectionIsIso (euclideanSpace 0)
  have : IsIso (homologyMap (relativeSingularComplexProjection (∅ : Set (euclideanSpace 0))) (n+1)) := (homologyFunctor (ModuleCat ℚ) (ComplexShape.down ℕ) (n+1)).map_isIso _
  exact IsZero.of_iso (contractibleFreeSingularHomologyIsZero (euclideanSpace 0) n)
    (asIso (homologyMap (relativeSingularComplexProjection (∅ : Set (euclideanSpace 0))) (n+1))).symm

def euclideanLocalHomologyTopEquiv (d : ℕ) :
    (relativeSingularComplex (X := euclideanSpace d) (euclideanPuncture d)).homology d ≃ₗ[ℚ] ℚ := by
  cases d with
  | zero => exact euclideanLocalZeroHomologyEquiv
  | succ d =>
    cases d with
    | zero => exact euclideanLocalOneHomologyEquiv
    | succ d => exact euclideanLocalTopHomologyEquiv d

theorem euclideanLocalHomologyOffTop (d n : ℕ) (hne : n ≠ d) :
    IsZero ((relativeSingularComplex (X := euclideanSpace d) (euclideanPuncture d)).homology n) := by
  cases d with
  | zero =>
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
    exact euclideanLocalZeroHomologySuccIsZero k
  | succ d =>
    cases n with
    | zero => exact euclideanLocalHomologyZeroIsZero (d+1) (by omega)
    | succ n =>
      cases n with
      | zero =>
        have hd : d ≠ 0 := by omega
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
        exact euclideanLocalOneHomologyIsZero k
      | succ n => exact euclideanLocalHigherOffTop d n hne

end Novikov
