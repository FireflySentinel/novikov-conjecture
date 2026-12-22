module

public import Novikov.Microbundle.ComparisonOrthogonal
public import Novikov.OrthogonalUnitaryHomology
public import Novikov.ChainClassNaturality

@[expose] public section

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

namespace Novikov

open PontryaginDef

theorem exists_stage_eq_of_colimit_eq {X : ℕ → SSet.{0}} (s : ∀ d, X d ⟶ X (d + 1))
    (hs : ∀ d n, Injective ((s d).app n)) (e n : ℕ)
    (a b : (freeSimplicialComplex (X e)).homology n)
    (h : freeHomologyMap (colimitStage s e) n a = freeHomologyMap (colimitStage s e) n b) :
    ∃ d, ∀ e' (he : e ≤ e'), d ≤ e' →
      freeHomologyMap (stageMap s e e' he) n a = freeHomologyMap (stageMap s e e' he) n b := by
  obtain ⟨za, rfl⟩ := chainClass_surjective _ n a
  obtain ⟨zb, rfl⟩ := chainClass_surjective _ n b
  rw [← simplicialCycleMap_class, ← simplicialCycleMap_class] at h
  obtain ⟨w, hw⟩ := (chainClass_eq_iff_boundary _ n _ _).mp h
  obtain ⟨d, hd⟩ := exists_stage_chain s (n + 1) w
  refine ⟨d, fun e' he hde => ?_⟩
  obtain ⟨w', hw'⟩ := hd e' hde
  rw [← simplicialCycleMap_class, ← simplicialCycleMap_class]
  refine (chainClass_eq_iff_boundary _ n _ _).mpr ⟨w', ?_⟩
  apply injective_freeSimplicialMap (colimitStage s e') (injective_colimit_ι s hs e') n
  have hcomm := ConcreteCategory.congr_hom
    ((freeSimplicialComplexMap (colimitStage s e')).comm (n + 1) n) w'
  change (freeSimplicialComplex _).d (n + 1) n (freeSimplicialMap (colimitStage s e') (n + 1) w') =
    freeSimplicialMap (colimitStage s e') n ((freeSimplicialComplex (X e')).d (n + 1) n w') at hcomm
  have hcomp (c : freeSimplicialChain (X e) n) :
      freeSimplicialMap (colimitStage s e') n (freeSimplicialMap (stageMap s e e' he) n c) =
        freeSimplicialMap (colimitStage s e) n c := by
    induction c using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | single x r =>
      simp only [freeSimplicialMap_single]
      refine congrArg (fun t => Finsupp.single t r) ?_
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (stageMap_ι s e e' he) (op ⦋n⦌)) x
  change freeSimplicialMap (colimitStage s e') n ((freeSimplicialComplex (X e')).d (n + 1) n w') =
    freeSimplicialMap (colimitStage s e') n
      (freeSimplicialMap (stageMap s e e' he) n za.1 -
        freeSimplicialMap (stageMap s e e' he) n zb.1)
  rw [← hcomm, hw', map_sub]
  exact hw.trans (congrArg₂ (· - ·) (hcomp za.1).symm (hcomp zb.1).symm)

theorem injective_orientedClassifyingStabilize (d : ℕ) (n : SimplexCategoryᵒᵖ) :
    Injective ((orientedClassifyingStabilize d).app n) :=
  injective_groupBarMap (orientedTopGroup_stabilize d)
    (fun _ _ _ h => Subtype.ext (injective_realStabilize d (congrArg Subtype.val h))) n

theorem injective_orientedOrthogonalClassifyingStabilize (d : ℕ) (n : SimplexCategoryᵒᵖ) :
    Injective ((orientedOrthogonalClassifyingStabilize d).app n) :=
  injective_groupBarMap (orientedOrthogonal_stabilize d)
    (injective_orientedOrthogonal_stabilize d) n

theorem exists_stable_orthogonal_homology_preimage (k m : ℕ)
    (x : (freeSimplicialComplex (orientedBundleClassifyingSimplicialSet k)).homology m) :
    ∃ d, ∀ e (he : k ≤ e), d ≤ e →
      ∃ y : (freeSimplicialComplex (orientedOrthogonalBundleClassifyingSimplicialSet e)).homology m,
        freeHomologyMap (orientedOrthogonalToTopologicalBundleClassifying e) m y =
          freeHomologyMap (stageMap orientedClassifyingStabilize k e he) m x := by
  obtain ⟨w, hw⟩ := (bijective_freeHomologyMap_stableOrientedOrthogonalToTopological m).surjective
    (freeHomologyMap (colimitStage orientedClassifyingStabilize k) m x)
  obtain ⟨d₀, hd₀⟩ := exists_stage_class orientedOrthogonalClassifyingStabilize
    injective_orientedOrthogonalClassifyingStabilize m w
  let e₀ := max k d₀
  have hke : k ≤ e₀ := le_max_left _ _
  obtain ⟨y₀, hy₀⟩ := hd₀ e₀ (le_max_right _ _)
  have hsq : colimitStage orientedOrthogonalClassifyingStabilize e₀ ≫
        stableOrientedOrthogonalToTopologicalBundleClassifying =
      orientedOrthogonalToTopologicalBundleClassifying e₀ ≫
        colimitStage orientedClassifyingStabilize e₀ := Limits.ι_colimMap _ _
  have h : freeHomologyMap (colimitStage orientedClassifyingStabilize e₀) m
        (freeHomologyMap (orientedOrthogonalToTopologicalBundleClassifying e₀) m y₀) =
      freeHomologyMap (colimitStage orientedClassifyingStabilize e₀) m
        (freeHomologyMap (stageMap orientedClassifyingStabilize k e₀ hke) m x) := by
    rw [← freeHomologyMap_comp_apply, ← hsq, freeHomologyMap_comp_apply, hy₀, hw,
      ← freeHomologyMap_comp_apply, stageMap_ι]
  obtain ⟨d₁, hd₁⟩ := exists_stage_eq_of_colimit_eq orientedClassifyingStabilize
    injective_orientedClassifyingStabilize e₀ m _ _ h
  refine ⟨max e₀ d₁, fun e he hde => ?_⟩
  have h₀ : e₀ ≤ e := (le_max_left _ _).trans hde
  have h₁ := hd₁ e h₀ ((le_max_right _ _).trans hde)
  let y := freeHomologyMap (stageMap orientedOrthogonalClassifyingStabilize e₀ e h₀) m y₀
  have hnat : stageMap orientedOrthogonalClassifyingStabilize e₀ e h₀ ≫
        orientedOrthogonalToTopologicalBundleClassifying e =
      orientedOrthogonalToTopologicalBundleClassifying e₀ ≫
        stageMap orientedClassifyingStabilize e₀ e h₀ := by
    have h := (NatTrans.ofSequence
      (F := Functor.ofSequence orientedOrthogonalClassifyingStabilize)
      (G := Functor.ofSequence orientedClassifyingStabilize)
      orientedOrthogonalToTopologicalBundleClassifying fun d => by
      rw [Functor.ofSequence_map_homOfLE_succ, Functor.ofSequence_map_homOfLE_succ]
      exact orientedOrthogonalToTopological_stabilize d).naturality (homOfLE h₀)
    exact h
  have hcomp : stageMap orientedClassifyingStabilize k e₀ hke ≫
        stageMap orientedClassifyingStabilize e₀ e h₀ =
      stageMap orientedClassifyingStabilize k e he :=
    ((Functor.ofSequence orientedClassifyingStabilize).map_comp (homOfLE hke) (homOfLE h₀)).symm
  refine ⟨y, ?_⟩
  change freeHomologyMap (orientedOrthogonalToTopologicalBundleClassifying e) m
    (freeHomologyMap (stageMap orientedOrthogonalClassifyingStabilize e₀ e h₀) m y₀) = _
  rw [← freeHomologyMap_comp_apply, hnat, freeHomologyMap_comp_apply, h₁,
    ← freeHomologyMap_comp_apply, hcomp]

end Novikov
