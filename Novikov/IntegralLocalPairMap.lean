module

public import Novikov.IntegralRationalComparison
public import Novikov.IntegralLocalHomologyComparison
public import Novikov.RelativePairMap

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set Topology
open scoped Classical TensorProduct ChangeOfRings

namespace Novikov

open OAI.Topology.SingularHomology

variable {X Y : TopCat.{0}} {x : X} {y : Y}

attribute [local implicit_reducible] localIntegralChainComplex

def puncturedPairMap (f : X ⟶ Y) (h : Set.MapsTo f ({x}ᶜ : Set X) ({y}ᶜ : Set Y)) :
    TopCat.of ({x}ᶜ : Set X) ⟶ TopCat.of ({y}ᶜ : Set Y) :=
  TopCat.ofHom ⟨fun a => ⟨f a.val,h a.property⟩,(f.hom.continuous.comp continuous_subtype_val).subtype_mk _⟩

theorem puncturedPairMap_comm (f : X ⟶ Y) (h : Set.MapsTo f ({x}ᶜ : Set X) ({y}ᶜ : Set Y)) :
    puncturedSpaceInclusion X x ≫ f = puncturedPairMap f h ≫ puncturedSpaceInclusion Y y := rfl

def localIntegralPairChainMap (f : X ⟶ Y) (h : Set.MapsTo f ({x}ᶜ : Set X) ({y}ᶜ : Set Y)) :
    localIntegralChainComplex X x ⟶ localIntegralChainComplex Y y :=
  cokernel.desc (integralSingularChainFunctor.map (puncturedSpaceInclusion X x))
    (integralSingularChainFunctor.map f ≫ cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion Y y)))
    (by
      rw [←Category.assoc,←Functor.map_comp,puncturedPairMap_comm f h,Functor.map_comp,
        Category.assoc,cokernel.condition,comp_zero])

@[reassoc]
theorem localIntegralPairChainMap_projection (f : X ⟶ Y)
    (h : Set.MapsTo f ({x}ᶜ : Set X) ({y}ᶜ : Set Y)) :
    cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion X x)) ≫ localIntegralPairChainMap f h =
      integralSingularChainFunctor.map f ≫ cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion Y y)) :=
  cokernel.π_desc _ _ _

@[reassoc]
theorem localIntegralPairChainMap_oai (f : X ⟶ Y)
    (h : Set.MapsTo f ({x}ᶜ : Set X) ({y}ᶜ : Set Y)) :
    localIntegralPairChainMap f h ≫ (integralLocalChainOAI_iso Y y).hom =
      (integralLocalChainOAI_iso X x).hom ≫ oaiIntegralChainMap (Relative.inducedMap ℤ _ _ f.hom h) := by
  rw [←cancel_epi (cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion X x))),
    ←Category.assoc,localIntegralPairChainMap_projection,Category.assoc,integralLocalChainOAI_iso_projection,
    ←Category.assoc,integralSingularOAI_iso_natural,Category.assoc,
    ←Category.assoc (cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion X x))),
    integralLocalChainOAI_iso_projection]
  simp only [Category.assoc]
  congr 1

theorem localIntegralPairHomology_natural (f : X ⟶ Y)
    (h : Set.MapsTo f ({x}ᶜ : Set X) ({y}ᶜ : Set Y)) (q : ℕ) (a : localIntegralHomology X x q) :
    integralLocalHomologyEquiv Y y q (homologyMap (localIntegralPairChainMap f h) q a) =
      (Relative.inducedMap ℤ _ _ f.hom h).homologyMap q (integralLocalHomologyEquiv X x q a) := by
  let F := homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) q
  have he := congrArg F.map (localIntegralPairChainMap_oai f h)
  rw [F.map_comp,F.map_comp] at he
  change oaiIntegralHomologyEquiv (Relative.complex ℤ ({y}ᶜ : Set Y)) q
    ((F.map (localIntegralPairChainMap f h) ≫ F.map (integralLocalChainOAI_iso Y y).hom) a) =
      (Relative.inducedMap ℤ _ _ f.hom h).homologyMap q
        (oaiIntegralHomologyEquiv (Relative.complex ℤ ({x}ᶜ : Set X)) q (F.map (integralLocalChainOAI_iso X x).hom a))
  rw [he]
  exact oaiIntegralHomologyEquiv_natural (Relative.inducedMap ℤ _ _ f.hom h) q _

theorem localIntegralPair_isIso_of_openEmbedding [T1Space Y] (f : X ⟶ Y)
    (hf : IsOpenEmbedding f) (he : f x=y)
    (h : Set.MapsTo f ({x}ᶜ : Set X) ({y}ᶜ : Set Y)) (q : ℕ) :
    IsIso (homologyMap (localIntegralPairChainMap f h) q) := by
  have hs : (f : X → Y) ⁻¹' ({y}ᶜ : Set Y)=({x}ᶜ : Set X) := by
    ext a
    change f a≠y ↔ a≠x
    rw [←he,hf.isEmbedding.injective.ne_iff]
  have hcov : Set.range (f : X → Y) ∪ ({y}ᶜ : Set Y)=Set.univ := by
    ext a
    simp only [Set.mem_union,Set.mem_compl_iff,Set.mem_singleton_iff,Set.mem_univ,iff_true]
    by_cases ha : a=y
    · exact Or.inl ⟨x,he.trans ha.symm⟩
    · exact Or.inr ha
  have hex : ∀ (s : Set X) (hm : Set.MapsTo f s ({y}ᶜ : Set Y)), (f : X → Y) ⁻¹' ({y}ᶜ : Set Y)=s →
      (Relative.inducedMap ℤ s ({y}ᶜ : Set Y) f.hom hm).QuasiIso := by
    intro s hm e
    subst e
    exact Relative.excision ℤ f.hom isOpen_compl_singleton hf hcov
  have hiso : (Relative.inducedMap ℤ ({x}ᶜ : Set X) ({y}ᶜ : Set Y) f.hom h).QuasiIso :=
    hex _ h hs
  apply (ConcreteCategory.isIso_iff_bijective _).mpr
  have hn := localIntegralPairHomology_natural f h q
  have hb (a : localIntegralHomology X x q) := hn a
  refine ⟨fun a b hab => ?_,fun b => ?_⟩
  · apply (integralLocalHomologyEquiv X x q).injective
    apply (hiso q).1
    rw [←hb a,←hb b,hab]
  · obtain ⟨a,ha⟩ := (hiso q).2 (integralLocalHomologyEquiv Y y q b)
    let a' := (integralLocalHomologyEquiv X x q).symm a
    refine ⟨a',(integralLocalHomologyEquiv Y y q).injective ?_⟩
    rw [hb a']
    exact (congrArg ((Relative.inducedMap ℤ _ _ f.hom h).homologyMap q)
      ((integralLocalHomologyEquiv X x q).apply_symm_apply a)).trans ha

@[reassoc]
theorem rationalizedLocalIntegralPairChainMap_natural (f : X ⟶ Y)
    (h : Set.MapsTo f ({x}ᶜ : Set X) ({y}ᶜ : Set Y)) :
    rationalizationComplexFunctor.map (localIntegralPairChainMap f h) ≫
      (rationalizedLocalIntegralChainIso Y y).hom =
    (rationalizedLocalIntegralChainIso X x).hom ≫ relativePairComplexMap f _ _ h := by
  let D := rationalizationComplexFunctor.{0}
  let u := integralSingularChainFunctor.map (puncturedSpaceInclusion X x)
  let v := integralSingularChainFunctor.map (puncturedSpaceInclusion Y y)
  have : Epi (D.map (cokernel.π u)) := by
    rw [←epi_comp_iff_of_isIso _ (PreservesCokernel.iso D u).hom,PreservesCokernel.π_iso_hom]
    infer_instance
  rw [←cancel_epi (D.map (cokernel.π u))]
  change D.map (cokernel.π u) ≫ D.map (localIntegralPairChainMap f h) ≫
      (rationalizedLocalIntegralChainIso Y y).hom =
    D.map (cokernel.π u) ≫ (rationalizedLocalIntegralChainIso X x).hom ≫ relativePairComplexMap f _ _ h
  have hn : D.map (integralSingularChainFunctor.map f) ≫ (rationalizedIntegralSingularChainIso.app Y).hom =
    (rationalizedIntegralSingularChainIso.app X).hom ≫ rationalSingularChainFunctor.map f :=
    rationalizedIntegralSingularChainIso.hom.naturality f
  calc
    _ = D.map (cokernel.π u ≫ localIntegralPairChainMap f h) ≫ (rationalizedLocalIntegralChainIso Y y).hom := by
      rw [D.map_comp,Category.assoc]
    _ = D.map (integralSingularChainFunctor.map f) ≫ D.map (cokernel.π v) ≫
        (rationalizedLocalIntegralChainIso Y y).hom := by
      rw [localIntegralPairChainMap_projection,D.map_comp,Category.assoc]
    _ = _ := by
      rw [rationalizedLocalIntegralChainIso_projection,←Category.assoc,hn,Category.assoc,
        ←Category.assoc (D.map (cokernel.π u)),rationalizedLocalIntegralChainIso_projection]
      simp only [Category.assoc]
      have hfree : rationalSingularChainFunctor.map f ≫ (simpChainFreeComplexIso (TopCat.toSSet.obj Y)).hom =
          (simpChainFreeComplexIso (TopCat.toSSet.obj X)).hom ≫ freeSimplicialComplexMap (TopCat.toSSet.map f) :=
        simpChainFreeComplexIso_natural _
      rw [←Category.assoc (rationalSingularChainFunctor.map f),hfree,Category.assoc,
        relativePairComplexMap_projection]

theorem localIntegralPairHomology_rationalized (f : X ⟶ Y)
    (h : Set.MapsTo f ({x}ᶜ : Set X) ({y}ᶜ : Set Y)) (q : ℕ) (a : localIntegralHomology X x q) :
    homologyMap (relativePairComplexMap f _ _ h) q
      ((integralRationalLocalHomologyIso X x q).hom ((1:ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ] a)) =
    (integralRationalLocalHomologyIso Y y q).hom ((1:ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ]
      (homologyMap (localIntegralPairChainMap f h) q a)) := by
  let L := localIntegralPairChainMap f h
  let R := relativePairComplexMap f _ _ h
  have he : rationalizationFunctor.map (homologyMap L q) ≫ (integralRationalLocalHomologyIso Y y q).hom =
      (integralRationalLocalHomologyIso X x q).hom ≫ homologyMap R q := by
    change rationalizationFunctor.map (homologyMap L q) ≫
      ((rationalizedComplexHomologyIso (localIntegralChainComplex Y y) q).hom ≫
        homologyMap (rationalizedLocalIntegralChainIso Y y).hom q) =
      ((rationalizedComplexHomologyIso (localIntegralChainComplex X x) q).hom ≫
        homologyMap (rationalizedLocalIntegralChainIso X x).hom q) ≫ homologyMap R q
    rw [rationalizedComplexHomologyIso_natural_assoc,Category.assoc,←homologyMap_comp,
      rationalizedLocalIntegralPairChainMap_natural f h,homologyMap_comp]
  have h' := ConcreteCategory.congr_hom he.symm ((1:ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ] a)
  change _ = (integralRationalLocalHomologyIso Y y q).hom
    (rationalizationFunctor.map (homologyMap L q) ((1:ℚ) ⊗ₜ[ℤ,Int.castRingHom ℚ] a)) at h'
  rw [ModuleCat.ExtendScalars.map_tmul] at h'
  exact h'

end Novikov
