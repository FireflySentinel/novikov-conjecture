module

public import Mathlib.CategoryTheory.Limits.MonoCoprod
public import OAI.Geometry.Foundations.ConvexStdSimplexMetric
public import OAI.AlgebraicGeometry.CycleClass.Geometric.RelativeHomologyExact
public import OAI.AlgebraicTopology.DeRham.Comparison.SmallSingularSet
public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

@[expose] public section

namespace OAI.AlgebraicGeometry.CycleClass.Geometric.SmallMayerVietoris.Cycles

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open scoped Simplicial

abbrev integralSimplicialChainFunctor : SSet.{0} ⥤ ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  (SSet.chainComplexFunctor (ModuleCat.{0} ℤ)).obj (ModuleCat.of ℤ ℤ)

instance integralSimplicialChainFunctor_preservesColimits :
    PreservesColimits integralSimplicialChainFunctor where
  preservesColimitsOfShape {J _} := by
    apply HomologicalComplex.preservesColimitsOfShape_of_eval
    intro n
    change PreservesColimitsOfShape J
      ((evaluation SimplexCategoryᵒᵖ (Type)).obj (.op ⦋n⦌) ⋙
        sigmaConst.obj (ModuleCat.of ℤ ℤ))
    infer_instance

instance integralSimplicialChainFunctor_preservesMonomorphisms :
    integralSimplicialChainFunctor.PreservesMonomorphisms where
  preserves f _ := by
    dsimp [integralSimplicialChainFunctor, SSet.chainComplexFunctor]
    apply +allowSynthFailures Functor.map_mono

def subsetInclusion (X : TopCat.{0}) {U V : Set X} (h : U ⊆ V) :
    TopCat.of U ⟶ TopCat.of V :=
  TopCat.ofHom ⟨Set.inclusion h, continuous_inclusion h⟩

instance subsetInclusion_mono (X : TopCat.{0}) {U V : Set X} (h : U ⊆ V) :
    Mono (subsetInclusion X h) :=
  (TopCat.mono_iff_injective _).mpr (Set.inclusion_injective h)

abbrev subspaceSingularSubcomplex (X : TopCat.{0}) (U : Set X) :
    (TopCat.toSSet.obj X).Subcomplex :=
  SSet.Subcomplex.range (TopCat.toSSet.map (LocalHomology.Cycles.subspaceInclusion X U))

theorem mem_subspaceSingularSubcomplex (X : TopCat.{0}) (U : Set X)
    (n : SimplexCategoryᵒᵖ) (σ : (TopCat.toSSet.obj X).obj n) :
    σ ∈ (subspaceSingularSubcomplex X U).obj n ↔
      Set.range (X.toSSetObjEquiv n σ) ⊆ U := by
  constructor
  · rintro ⟨τ, rfl⟩ y ⟨z, rfl⟩
    exact (((TopCat.of U).toSSetObjEquiv n τ) z).property
  · intro hσ
    let τ : C(Convexity.StdSimplex ℝ (Fin (n.unop.len + 1)), U) :=
      ⟨fun z => ⟨X.toSSetObjEquiv n σ z, hσ ⟨z, rfl⟩⟩,
        (X.toSSetObjEquiv n σ).continuous.subtype_mk _⟩
    refine ⟨((TopCat.of U).toSSetObjEquiv n).symm τ, ?_⟩
    apply (X.toSSetObjEquiv n).injective
    ext z
    rfl

def subspaceSingularSetIso (X : TopCat.{0}) (U : Set X) :
    TopCat.toSSet.obj (TopCat.of U) ≅ (subspaceSingularSubcomplex X U : SSet) :=
  asIso (SSet.Subcomplex.toRange (TopCat.toSSet.map (LocalHomology.Cycles.subspaceInclusion X U)))

theorem subspaceSingularSubcomplex_inter (X : TopCat.{0}) (U V : Set X) :
    subspaceSingularSubcomplex X (U ∩ V) =
      subspaceSingularSubcomplex X U ⊓ subspaceSingularSubcomplex X V := by
  ext n σ
  change σ ∈ (subspaceSingularSubcomplex X (U ∩ V)).obj n ↔
    σ ∈ (subspaceSingularSubcomplex X U).obj n ∧
      σ ∈ (subspaceSingularSubcomplex X V).obj n
  rw [mem_subspaceSingularSubcomplex, mem_subspaceSingularSubcomplex,
    mem_subspaceSingularSubcomplex]
  exact Set.subset_inter_iff

abbrev binarySmallSingularSubcomplex (X : TopCat.{0}) (U V : Set X) :
    (TopCat.toSSet.obj X).Subcomplex :=
  subspaceSingularSubcomplex X U ⊔ subspaceSingularSubcomplex X V

theorem binarySmallSingularSubcomplex_eq (X : TopCat.{0}) (U V : Set X) :
    binarySmallSingularSubcomplex X U V =
      OAI.AlgebraicTopology.DeRham.Comparison.SmallSingularSet.smallSingularSubcomplex X (fun b : Bool => if b then V else U) := by
  ext n σ
  change (σ ∈ (subspaceSingularSubcomplex X U).obj n ∨
      σ ∈ (subspaceSingularSubcomplex X V).obj n) ↔
    ∃ b : Bool, Set.range (X.toSSetObjEquiv n σ) ⊆ if b then V else U
  rw [mem_subspaceSingularSubcomplex, mem_subspaceSingularSubcomplex]
  constructor
  · rintro (h | h)
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  · rintro ⟨b, h⟩
    cases b
    · exact Or.inl h
    · exact Or.inr h

def binarySmallSingularLeft (X : TopCat.{0}) (U V : Set X) :
    TopCat.toSSet.obj (TopCat.of U) ⟶ (binarySmallSingularSubcomplex X U V : SSet) :=
  (subspaceSingularSetIso X U).hom ≫ SSet.Subcomplex.homOfLE le_sup_left

def binarySmallSingularRight (X : TopCat.{0}) (U V : Set X) :
    TopCat.toSSet.obj (TopCat.of V) ⟶ (binarySmallSingularSubcomplex X U V : SSet) :=
  (subspaceSingularSetIso X V).hom ≫ SSet.Subcomplex.homOfLE le_sup_right

theorem binarySmallSingular_isPushout (X : TopCat.{0}) (U V : Set X) :
    IsPushout (TopCat.toSSet.map (subsetInclusion X (Set.inter_subset_left : U ∩ V ⊆ U)))
      (TopCat.toSSet.map (subsetInclusion X (Set.inter_subset_right : U ∩ V ⊆ V)))
      (binarySmallSingularLeft X U V) (binarySmallSingularRight X U V) := by
  let sq : SSet.Subcomplex.BicartSq (subspaceSingularSubcomplex X (U ∩ V))
      (subspaceSingularSubcomplex X U) (subspaceSingularSubcomplex X V)
      (binarySmallSingularSubcomplex X U V) :=
    ⟨rfl, (subspaceSingularSubcomplex_inter X U V).symm⟩
  exact sq.isPushout.of_iso'
    (subspaceSingularSetIso X (U ∩ V)) (subspaceSingularSetIso X U)
    (subspaceSingularSetIso X V) (Iso.refl _)
    (by ext n σ; rfl) (by ext n σ; rfl) (by simp [binarySmallSingularLeft])
    (by simp [binarySmallSingularRight])

abbrev binarySmallSingularChains (X : TopCat.{0}) (U V : Set X) :
    ChainComplex (ModuleCat.{0} ℤ) ℕ :=
  integralSimplicialChainFunctor.obj (binarySmallSingularSubcomplex X U V : SSet)

abbrev binarySmallSingularHomology (X : TopCat.{0}) (U V : Set X) (n : ℕ) :
    ModuleCat.{0} ℤ := (binarySmallSingularChains X U V).homology n

theorem binarySmallChain_isPushout (X : TopCat.{0}) (U V : Set X) :
    IsPushout
      (LocalHomology.Cycles.integralSingularChainFunctor.map
        (subsetInclusion X (Set.inter_subset_left : U ∩ V ⊆ U)))
      (LocalHomology.Cycles.integralSingularChainFunctor.map
        (subsetInclusion X (Set.inter_subset_right : U ∩ V ⊆ V)))
      (integralSimplicialChainFunctor.map (binarySmallSingularLeft X U V))
      (integralSimplicialChainFunctor.map (binarySmallSingularRight X U V)) :=
  integralSimplicialChainFunctor.map_isPushout (binarySmallSingular_isPushout X U V)

def smallMayerVietorisSequence (X : TopCat.{0}) (U V : Set X) :
    ShortComplex (ChainComplex (ModuleCat.{0} ℤ) ℕ) :=
  (binarySmallChain_isPushout X U V).shortComplex

@[simp]
theorem smallMayerVietorisSequence_f (X : TopCat.{0}) (U V : Set X) :
    (smallMayerVietorisSequence X U V).f =
      biprod.lift
        (LocalHomology.Cycles.integralSingularChainFunctor.map
          (subsetInclusion X (Set.inter_subset_left : U ∩ V ⊆ U)))
        (-LocalHomology.Cycles.integralSingularChainFunctor.map
          (subsetInclusion X (Set.inter_subset_right : U ∩ V ⊆ V))) := rfl

@[simp]
theorem smallMayerVietorisSequence_g (X : TopCat.{0}) (U V : Set X) :
    (smallMayerVietorisSequence X U V).g =
      biprod.desc
        (integralSimplicialChainFunctor.map (binarySmallSingularLeft X U V))
        (integralSimplicialChainFunctor.map (binarySmallSingularRight X U V)) := rfl

theorem smallMayerVietorisSequence_shortExact (X : TopCat.{0}) (U V : Set X) :
    (smallMayerVietorisSequence X U V).ShortExact := by
  have hm : Mono (LocalHomology.Cycles.integralSingularChainFunctor.map
      (subsetInclusion X (Set.inter_subset_left : U ∩ V ⊆ U))) := by
    change Mono (integralSimplicialChainFunctor.map
      (TopCat.toSSet.map (subsetInclusion X (Set.inter_subset_left : U ∩ V ⊆ U))))
    infer_instance
  have : Mono (smallMayerVietorisSequence X U V).f := by
    rw [smallMayerVietorisSequence_f]
    exact @mono_of_mono_fac _ _ _ _ _ _ _ _ hm (biprod.lift_fst _ _)
  have : Epi (smallMayerVietorisSequence X U V).g :=
    (binarySmallChain_isPushout X U V).epi_shortComplex_g
  exact { exact := (binarySmallChain_isPushout X U V).exact_shortComplex }

theorem smallMayerVietorisSequence_degreewiseShortExact
    (X : TopCat.{0}) (U V : Set X) (n : ℕ) :
    ((smallMayerVietorisSequence X U V).map
      (HomologicalComplex.eval (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n)).ShortExact :=
  (HomologicalComplex.shortExact_iff_degreewise_shortExact _).mp
    (smallMayerVietorisSequence_shortExact X U V) n

def smallMayerVietorisMiddleHomologyIso (X : TopCat.{0}) (U V : Set X) (n : ℕ) :
    (smallMayerVietorisSequence X U V).X₂.homology n ≅
      RelativeHomologyExact.Cycles.integralSingularHomology (TopCat.of U) n ⊞
        RelativeHomologyExact.Cycles.integralSingularHomology (TopCat.of V) n := by
  let F := HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n
  letI : PreservesBinaryBiproduct
      (LocalHomology.Cycles.integralSingularChains (TopCat.of U)) (LocalHomology.Cycles.integralSingularChains (TopCat.of V)) F :=
    preservesBinaryBiproduct_of_preservesBiproduct F _ _
  exact F.mapBiprod _ _

set_option backward.isDefEq.respectTransparency false in

@[reassoc]
theorem smallMayerVietoris_homology_f_fst (X : TopCat.{0}) (U V : Set X) (n : ℕ) :
    HomologicalComplex.homologyMap (smallMayerVietorisSequence X U V).f n ≫
      (smallMayerVietorisMiddleHomologyIso X U V n).hom ≫ biprod.fst =
        RelativeHomologyExact.Cycles.integralSingularHomologyMap
          (subsetInclusion X (Set.inter_subset_left : U ∩ V ⊆ U)) n := by
  have h : (smallMayerVietorisMiddleHomologyIso X U V n).hom ≫ biprod.fst =
      HomologicalComplex.homologyMap biprod.fst n := by
    exact biprod.lift_fst _ _
  rw [h, ← HomologicalComplex.homologyMap_comp, smallMayerVietorisSequence_f,
    biprod.lift_fst]

set_option backward.isDefEq.respectTransparency false in

@[reassoc]
theorem smallMayerVietoris_homology_f_snd (X : TopCat.{0}) (U V : Set X) (n : ℕ) :
    HomologicalComplex.homologyMap (smallMayerVietorisSequence X U V).f n ≫
      (smallMayerVietorisMiddleHomologyIso X U V n).hom ≫ biprod.snd =
        -RelativeHomologyExact.Cycles.integralSingularHomologyMap
          (subsetInclusion X (Set.inter_subset_right : U ∩ V ⊆ V)) n := by
  have h : (smallMayerVietorisMiddleHomologyIso X U V n).hom ≫ biprod.snd =
      HomologicalComplex.homologyMap biprod.snd n := by
    exact biprod.lift_snd _ _
  rw [h, ← HomologicalComplex.homologyMap_comp, smallMayerVietorisSequence_f,
    biprod.lift_snd, HomologicalComplex.homologyMap_neg]

def smallMayerVietorisBoundary (X : TopCat.{0}) (U V : Set X) (n : ℕ) :
    binarySmallSingularHomology X U V (n + 1) ⟶
      RelativeHomologyExact.Cycles.integralSingularHomology (TopCat.of (U ∩ V : Set X)) n :=
  (smallMayerVietorisSequence_shortExact X U V).δ (n + 1) n rfl

def smallMayerVietorisHomologySequence (X : TopCat.{0}) (U V : Set X) (n : ℕ) :
    ComposableArrows (ModuleCat.{0} ℤ) 5 :=
  HomologicalComplex.HomologySequence.composableArrows₅
    (smallMayerVietorisSequence_shortExact X U V) (n + 1) n rfl

theorem smallMayerVietorisHomologySequence_exact
    (X : TopCat.{0}) (U V : Set X) (n : ℕ) :
    (smallMayerVietorisHomologySequence X U V n).Exact :=
  HomologicalComplex.HomologySequence.composableArrows₅_exact
    (smallMayerVietorisSequence_shortExact X U V) (n + 1) n rfl

theorem smallMayerVietoris_range_left (X : TopCat.{0}) (U V : Set X) (n : ℕ) :
    LinearMap.range (HomologicalComplex.homologyMap (smallMayerVietorisSequence X U V).f n).hom =
      LinearMap.ker (HomologicalComplex.homologyMap (smallMayerVietorisSequence X U V).g n).hom :=
  ((smallMayerVietorisSequence_shortExact X U V).homology_exact₂ n).moduleCat_range_eq_ker

theorem smallMayerVietoris_range_middle (X : TopCat.{0}) (U V : Set X) (n : ℕ) :
    LinearMap.range
      (HomologicalComplex.homologyMap (smallMayerVietorisSequence X U V).g (n + 1)).hom =
        LinearMap.ker (smallMayerVietorisBoundary X U V n).hom :=
  ((smallMayerVietorisSequence_shortExact X U V).homology_exact₃
    (n + 1) n rfl).moduleCat_range_eq_ker

theorem smallMayerVietoris_range_boundary (X : TopCat.{0}) (U V : Set X) (n : ℕ) :
    LinearMap.range (smallMayerVietorisBoundary X U V n).hom =
      LinearMap.ker
        (HomologicalComplex.homologyMap (smallMayerVietorisSequence X U V).f n).hom :=
  ((smallMayerVietorisSequence_shortExact X U V).homology_exact₁
    (n + 1) n rfl).moduleCat_range_eq_ker

end

end OAI.AlgebraicGeometry.CycleClass.Geometric.SmallMayerVietoris.Cycles
