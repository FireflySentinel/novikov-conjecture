module

public import Novikov.IntegralOAIComplex
public import OAI.Topology.SingularHomology.Excision
public import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex Convexity
open scoped Classical Simplicial

namespace Novikov

open OAI.Topology.SingularHomology

def singularFunctionSimplexHomeomorph (n : ℕ) : StdSimplex ℝ (Fin (n+1)) ≃ₜ Simplex n where
  toFun t := ⟨t.weights, fun i => t.nonneg i, by
    rw [←Finsupp.sum_fintype t.weights (fun _ r => r) (by simp)]
    exact t.total⟩
  invFun t := ⟨Finsupp.equivFunOnFinite.symm t.val, fun i => t.property.1 i, by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    exact t.property.2⟩
  left_inv t := by
    ext i
    rfl
  right_inv t := Subtype.ext rfl
  continuous_toFun := (continuous_pi (fun i => StdSimplex.continuous_weights_apply ℝ i)).subtype_mk _
  continuous_invFun := by
    apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n+1))).continuous_iff.mpr
    exact continuous_subtype_val

lemma singularFunctionSimplexHomeomorph_face (n : ℕ) (i : Fin (n+2))
    (t : StdSimplex ℝ (Fin (n+1))) :
    singularFunctionSimplexHomeomorph (n+1) (StdSimplex.map i.succAbove t) =
      facet i (singularFunctionSimplexHomeomorph n t) := by
  apply Subtype.ext
  funext j
  change (StdSimplex.map i.succAbove t).weights j =
    FunOnFinite.linearMap ℝ ℝ i.succAbove t.weights j
  rw [StdSimplex.weights_map,Finsupp.mapDomain_apply,Finsupp.sum_fintype _ _ (by simp),
    FunOnFinite.linearMap_apply_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite]
  simp [eq_comm]

def integralSingularSimplexEquiv (X : TopCat.{0}) (n : ℕ) :
    (TopCat.toSSet.obj X) _⦋n⦌ ≃ SingularSimplex X n :=
  (X.toSSetObjEquiv (op ⦋n⦌)).trans
    ((singularFunctionSimplexHomeomorph n).continuousMapCongr (Homeomorph.refl X))

lemma integralSingularSimplexEquiv_face (X : TopCat.{0}) (n : ℕ)
    (i : Fin (n+2)) (s : (TopCat.toSSet.obj X) _⦋n+1⦌) :
    integralSingularSimplexEquiv X n ((TopCat.toSSet.obj X).δ i s) =
      (integralSingularSimplexEquiv X (n+1) s).comp (facet i) := by
  apply ContinuousMap.ext
  intro t
  obtain ⟨t,rfl⟩ := (singularFunctionSimplexHomeomorph n).surjective t
  change X.toSSetObjEquiv _ ((TopCat.toSSet.obj X).δ i s)
      ((singularFunctionSimplexHomeomorph n).symm (singularFunctionSimplexHomeomorph n t)) =
    X.toSSetObjEquiv _ s ((singularFunctionSimplexHomeomorph (n+1)).symm
      (facet i (singularFunctionSimplexHomeomorph n t)))
  rw [Homeomorph.symm_apply_apply,TopCat.toSSetObjEquiv_δ_apply,
    ←singularFunctionSimplexHomeomorph_face,Homeomorph.symm_apply_apply]

lemma integralSingularSimplexEquiv_natural {X Y : TopCat.{0}} (f : X ⟶ Y)
    (n : ℕ) (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    integralSingularSimplexEquiv Y n ((TopCat.toSSet.map f).app _ s) =
      f.hom.comp (integralSingularSimplexEquiv X n s) := by
  apply ContinuousMap.ext
  intro t
  rfl

def integralSingularToOAI (X : TopCat.{0}) (n : ℕ) :
    (integralSingularChainFunctor.obj X).X n ⟶ ModuleCat.of ℤ (Chains ℤ X n) :=
  Sigma.desc fun s : (TopCat.toSSet.obj X) _⦋n⦌ =>
    ModuleCat.ofHom ((Finsupp.lsingle (integralSingularSimplexEquiv X n s)).comp ULift.moduleEquiv.toLinearMap)

def oaiToIntegralSingular (X : TopCat.{0}) (n : ℕ) :
    ModuleCat.of ℤ (Chains ℤ X n) ⟶ (integralSingularChainFunctor.obj X).X n :=
  ModuleCat.ofHom (Finsupp.linearCombination ℤ (fun s : SingularSimplex X n =>
    (TopCat.toSSet.obj X).ιChainComplex ((integralSingularSimplexEquiv X n).symm s)
      (R := integralCoefficient) (ULift.up 1)))

@[reassoc] lemma integralSingularToOAI_ι (X : TopCat.{0}) (n : ℕ) (s : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.obj X).ιChainComplex s (R := integralCoefficient) ≫ integralSingularToOAI X n =
      ModuleCat.ofHom ((Finsupp.lsingle (integralSingularSimplexEquiv X n s)).comp ULift.moduleEquiv.toLinearMap) :=
  Sigma.ι_comp_desc _ _

lemma integralSingularToOAI_ι_apply (X : TopCat.{0}) (n : ℕ) (s : (TopCat.toSSet.obj X) _⦋n⦌) (a : ℤ) :
    integralSingularToOAI X n ((TopCat.toSSet.obj X).ιChainComplex s (R := integralCoefficient) (ULift.up a)) =
      Finsupp.single (integralSingularSimplexEquiv X n s) a :=
  ConcreteCategory.congr_hom (integralSingularToOAI_ι X n s) (ULift.up a)

lemma oaiToIntegralSingular_single (X : TopCat.{0}) (n : ℕ) (s : SingularSimplex X n) (a : ℤ) :
    oaiToIntegralSingular X n (Finsupp.single s a) = (TopCat.toSSet.obj X).ιChainComplex
      ((integralSingularSimplexEquiv X n).symm s) (R := integralCoefficient) (ULift.up a) := by
  change Finsupp.linearCombination ℤ (fun t : SingularSimplex X n =>
    (TopCat.toSSet.obj X).ιChainComplex ((integralSingularSimplexEquiv X n).symm t)
      (R := integralCoefficient) (ULift.up 1)) (Finsupp.single s a) = _
  rw [Finsupp.linearCombination_single]
  let f := ((TopCat.toSSet.obj X).ιChainComplex ((integralSingularSimplexEquiv X n).symm s)
    (R := integralCoefficient)).hom
  have h : a • (ULift.up (1:ℤ)) = ULift.up a := ULift.ext (by simp)
  exact (f.map_smul a (ULift.up 1)).symm.trans (congrArg f h)

def integralSingularOAI_isoDegree (X : TopCat.{0}) (n : ℕ) :
    (integralSingularChainFunctor.obj X).X n ≅ ModuleCat.of ℤ (Chains ℤ X n) where
  hom := integralSingularToOAI X n
  inv := oaiToIntegralSingular X n
  hom_inv_id := by
    apply SSet.chainComplex_hom_ext
    intro s
    rw [←Category.assoc,integralSingularToOAI_ι]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨a⟩
    change oaiToIntegralSingular X n (Finsupp.single (integralSingularSimplexEquiv X n s) a) =
      (TopCat.toSSet.obj X).ιChainComplex s (R := integralCoefficient) (ULift.up a)
    rw [oaiToIntegralSingular_single,Equiv.symm_apply_apply]
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add c d hc hd =>
      change integralSingularToOAI X n (oaiToIntegralSingular X n (c+d)) = c+d
      change integralSingularToOAI X n (oaiToIntegralSingular X n c) = c at hc
      change integralSingularToOAI X n (oaiToIntegralSingular X n d) = d at hd
      rw [map_add,map_add,hc,hd]
    | single s a =>
      change integralSingularToOAI X n (oaiToIntegralSingular X n (Finsupp.single s a)) = Finsupp.single s a
      rw [oaiToIntegralSingular_single,integralSingularToOAI_ι_apply,Equiv.apply_symm_apply]

lemma integralSingularToOAI_boundary (X : TopCat.{0}) (n : ℕ) :
    integralSingularToOAI X (n+1) ≫ ModuleCat.ofHom (Chains.boundary ℤ n) =
      (integralSingularChainFunctor.obj X).d (n+1) n ≫ integralSingularToOAI X n := by
  apply SSet.chainComplex_hom_ext
  intro s
  change ((TopCat.toSSet.obj X).ιChainComplex s ≫ integralSingularToOAI X (n+1)) ≫
    ModuleCat.ofHom (Chains.boundary ℤ n) =
    ((TopCat.toSSet.obj X).ιChainComplex s ≫
      ((TopCat.toSSet.obj X).chainComplex integralCoefficient).d (n+1) n) ≫ integralSingularToOAI X n
  rw [integralSingularToOAI_ι,SSet.ιChainComplex_d]
  simp only [Preadditive.sum_comp,Preadditive.zsmul_comp]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨a⟩
  change Chains.boundary ℤ n (Finsupp.single (integralSingularSimplexEquiv X (n+1) s) a) = _
  rw [show (Finsupp.single (integralSingularSimplexEquiv X (n+1) s) a : Chains ℤ X (n+1)) =
      a • Chains.generator (integralSingularSimplexEquiv X (n+1) s) by simp [Chains.generator]]
  rw [map_smul,Chains.boundary_generator]
  simp only [Finset.smul_sum,ModuleCat.hom_sum,LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [ModuleCat.hom_zsmul,LinearMap.smul_apply]
  change a • ((-1 : ℤ)^i.val • Chains.generator ((integralSingularSimplexEquiv X (n+1) s).comp (facet i))) =
    (-1 : ℤ)^i.val • integralSingularToOAI X n ((TopCat.toSSet.obj X).ιChainComplex
      ((TopCat.toSSet.obj X).δ i s) (R := integralCoefficient) (ULift.up a))
  rw [integralSingularToOAI_ι_apply,integralSingularSimplexEquiv_face,smul_comm]
  simp [Chains.generator]

def integralSingularOAI_iso (X : TopCat.{0}) :
    integralSingularChainFunctor.obj X ≅ oaiIntegralChain (singularComplex ℤ X) :=
  HomologicalComplex.Hom.isoOfComponents (integralSingularOAI_isoDegree X) (by
    intro i j hij
    obtain rfl : i=j+1 := by simpa [eq_comm] using hij
    rw [oaiIntegralChain_d]
    exact integralSingularToOAI_boundary X j)

lemma integralSingularOAI_iso_natural {X Y : TopCat.{0}} (f : X ⟶ Y) :
    integralSingularChainFunctor.map f ≫ (integralSingularOAI_iso Y).hom =
      (integralSingularOAI_iso X).hom ≫ oaiIntegralChainMap (inducedMap ℤ f.hom) := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply SSet.chainComplex_hom_ext
  intro s
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  rintro ⟨a⟩
  change integralSingularToOAI Y n
      ((SSet.chainComplexMap (TopCat.toSSet.map f) integralCoefficient).f n
        ((TopCat.toSSet.obj X).ιChainComplex s (R := integralCoefficient) (ULift.up a))) =
    Chains.push ℤ f.hom n (integralSingularToOAI X n ((TopCat.toSSet.obj X).ιChainComplex s (R := integralCoefficient) (ULift.up a)))
  have hs := ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f (TopCat.toSSet.obj X) (TopCat.toSSet.obj Y)
    (TopCat.toSSet.map f) s (R := integralCoefficient)) (ULift.up a)
  rw [show (SSet.chainComplexMap (TopCat.toSSet.map f) integralCoefficient).f n
      ((TopCat.toSSet.obj X).ιChainComplex s (R := integralCoefficient) (ULift.up a)) =
    (TopCat.toSSet.obj Y).ιChainComplex ((TopCat.toSSet.map f).app _ s) (R := integralCoefficient) (ULift.up a) from hs]
  rw [integralSingularToOAI_ι_apply,integralSingularToOAI_ι_apply,integralSingularSimplexEquiv_natural]
  simp [Chains.push,Chains.linearExtend,Chains.generator]

def integralAbsoluteHomologyEquiv (X : TopCat.{0}) (n : ℕ) :
    integralHomology X n ≃ₗ[ℤ] Homology ℤ X n :=
  ((homologyFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) n).mapIso (integralSingularOAI_iso X)).toLinearEquiv.trans
    (oaiIntegralHomologyEquiv (singularComplex ℤ X) n)

theorem integralAbsoluteHomologyEquiv_push {X Z : TopCat.{0}} (g : X ⟶ Z) (n : ℕ)
    (a : integralHomology X n) :
    integralAbsoluteHomologyEquiv Z n (integralHomologyMap g n a) =
      (inducedMap ℤ g.hom).homologyMap n (integralAbsoluteHomologyEquiv X n a) := by
  have hm := congrArg (fun φ => HomologicalComplex.homologyMap φ n) (integralSingularOAI_iso_natural g)
  simp only [HomologicalComplex.homologyMap_comp] at hm
  refine Eq.trans ?_ (oaiIntegralHomologyEquiv_natural (inducedMap ℤ g.hom) n _)
  exact congrArg (oaiIntegralHomologyEquiv (singularComplex ℤ Z) n) (ConcreteCategory.congr_hom hm a)

end Novikov
