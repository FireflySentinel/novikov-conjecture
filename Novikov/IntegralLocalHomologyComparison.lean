module

public import Novikov.IntegralSingularComparison

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical

namespace Novikov

open OAI.Topology.SingularHomology

def oaiIntegralRelativeProjection (X : TopCat.{0}) (U : Set X) :
    oaiIntegralChain (singularComplex ℤ X) ⟶ oaiIntegralChain (Relative.complex ℤ U) :=
  oaiIntegralChainMap (Chains.supportedComplex ℤ U).projection

def oaiIntegralRelativeInclusion (X : TopCat.{0}) (U : Set X) :
    oaiIntegralChain (singularComplex ℤ U) ⟶ oaiIntegralChain (singularComplex ℤ X) :=
  oaiIntegralChainMap (inducedMap ℤ (Chains.inclusion U))

lemma oaiIntegralRelativeInclusion_projection (X : TopCat.{0}) (U : Set X) :
    oaiIntegralRelativeInclusion X U ≫ oaiIntegralRelativeProjection X U = 0 := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change (Chains.supportedIn ℤ U n).mkQ (Chains.push ℤ (Chains.inclusion U) n z) = 0
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Chains.push_inclusion_mem ℤ U z)

def oaiIntegralRelativeShortComplex (X : TopCat.{0}) (U : Set X) :
    ShortComplex (ChainComplex (ModuleCat ℤ) ℕ) :=
  ShortComplex.mk (oaiIntegralRelativeInclusion X U) (oaiIntegralRelativeProjection X U)
    (oaiIntegralRelativeInclusion_projection X U)

theorem oaiIntegralRelativeShortExact (X : TopCat.{0}) (U : Set X) :
    (oaiIntegralRelativeShortComplex X U).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    change LinearMap.range (Chains.push ℤ (Chains.inclusion U) n) =
      LinearMap.ker (Chains.supportedIn ℤ U n).mkQ
    rw [Chains.range_push_inclusion,Submodule.ker_mkQ]
  · apply (ModuleCat.mono_iff_injective _).mpr
    exact Chains.injective_push ℤ (Chains.inclusion U) Subtype.val_injective n
  · apply (ModuleCat.epi_iff_surjective _).mpr
    exact (Chains.supportedIn ℤ U n).mkQ_surjective

def oaiIntegralRelativeCokernelIso (X : TopCat.{0}) (U : Set X) :
    cokernel (oaiIntegralRelativeInclusion X U) ≅ oaiIntegralChain (Relative.complex ℤ U) :=
  IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _) (oaiIntegralRelativeShortExact X U).gIsCokernel

lemma oaiIntegralRelativeCokernelIso_projection (X : TopCat.{0}) (U : Set X) :
    cokernel.π (oaiIntegralRelativeInclusion X U) ≫ (oaiIntegralRelativeCokernelIso X U).hom =
      oaiIntegralRelativeProjection X U :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _) (oaiIntegralRelativeShortExact X U).gIsCokernel WalkingParallelPair.one

def integralLocalChainOAI_iso (X : TopCat.{0}) (x : X) :
    localIntegralChainComplex X x ≅ oaiIntegralChain (Relative.complex ℤ ({x}ᶜ : Set X)) :=
  cokernel.mapIso _ _ (integralSingularOAI_iso (TopCat.of ({x}ᶜ : Set X))) (integralSingularOAI_iso X)
    (integralSingularOAI_iso_natural (puncturedSpaceInclusion X x)) ≪≫
      oaiIntegralRelativeCokernelIso X ({x}ᶜ : Set X)

lemma integralLocalChainOAI_iso_projection (X : TopCat.{0}) (x : X) :
    cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion X x)) ≫ (integralLocalChainOAI_iso X x).hom =
      (integralSingularOAI_iso X).hom ≫ oaiIntegralRelativeProjection X ({x}ᶜ : Set X) := by
  let f := integralSingularChainFunctor.map (puncturedSpaceInclusion X x)
  let g := oaiIntegralRelativeInclusion X ({x}ᶜ : Set X)
  let p := integralSingularOAI_iso (TopCat.of ({x}ᶜ : Set X))
  let q := integralSingularOAI_iso X
  have hn : f ≫ q.hom = p.hom ≫ g := integralSingularOAI_iso_natural (puncturedSpaceInclusion X x)
  let β := cokernel.mapIso f g p q hn
  change cokernel.π f ≫ (β.hom ≫ (oaiIntegralRelativeCokernelIso X ({x}ᶜ : Set X)).hom) = _
  have hw : f ≫ (q.hom ≫ cokernel.π g) = 0 := by
    rw [←Category.assoc,hn,Category.assoc,cokernel.condition,comp_zero]
  have hb : β.hom = cokernel.desc f (q.hom ≫ cokernel.π g) hw := rfl
  rw [hb,cokernel.π_desc_assoc,Category.assoc]
  exact congrArg (fun t => q.hom ≫ t) (oaiIntegralRelativeCokernelIso_projection X ({x}ᶜ : Set X))

def integralLocalHomologyEquiv (X : TopCat.{0}) (x : X) (n : ℕ) :
    localIntegralHomology X x n ≃ₗ[ℤ] Relative.Homology ℤ ({x}ᶜ : Set X) n :=
  ((homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n).mapIso (integralLocalChainOAI_iso X x)).toLinearEquiv.trans
    (oaiIntegralHomologyEquiv (Relative.complex ℤ ({x}ᶜ : Set X)) n)

lemma integralLocalHomologyEquiv_projection (X : TopCat.{0}) (x : X) (n : ℕ) (z : integralHomology X n) :
    integralLocalHomologyEquiv X x n (localIntegralHomologyMap X x n z) =
      (Chains.supportedComplex ℤ ({x}ᶜ : Set X)).projection.homologyMap n (integralAbsoluteHomologyEquiv X n z) := by
  let F := homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n
  let π : integralSingularChainFunctor.obj X ⟶ localIntegralChainComplex X x :=
    cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion X x))
  let f := (integralLocalChainOAI_iso X x).hom
  let g := (integralSingularOAI_iso X).hom
  let p := oaiIntegralRelativeProjection X ({x}ᶜ : Set X)
  have h : π ≫ f = g ≫ p := integralLocalChainOAI_iso_projection X x
  have hh : F.map π ≫ F.map f = F.map g ≫ F.map p :=
    (F.map_comp π f).symm.trans ((congrArg F.map h).trans (F.map_comp g p))
  apply (Eq.trans ?_ (oaiIntegralHomologyEquiv_natural (Chains.supportedComplex ℤ ({x}ᶜ : Set X)).projection n _))
  unfold integralLocalHomologyEquiv localIntegralHomologyMap
  exact congrArg (oaiIntegralHomologyEquiv (Relative.complex ℤ ({x}ᶜ : Set X)) n)
    (ConcreteCategory.congr_hom hh z)

end Novikov
