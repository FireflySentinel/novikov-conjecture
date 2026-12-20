module

public import Novikov.FundamentalClass
public import Novikov.RealLocalHomology

@[expose] public section

namespace Novikov

noncomputable section

open _root_.CategoryTheory _root_.CategoryTheory.Limits
open OAI.AlgebraicGeometry.CycleClass.Geometric

theorem exists_integralClass_of_supportedOnUniv (X : TopCat.{0}) (d : ℕ)
    (a : LocalHomology.Cycles.relativeSingularHomology X (Set.univ : Set X)ᶜ d) :
    ∃ b : (LocalHomology.Cycles.integralSingularChains X).homology d,
      HomologicalComplex.homologyMap
        (LocalHomology.Cycles.relativeChainProjection X (Set.univ : Set X)ᶜ) d b = a := by
  revert a
  rw [Set.compl_univ]
  intro a
  exact ⟨(Point.Cycles.relativeEmptyHomologyIso X d).hom a,
    ConcreteCategory.congr_hom (Point.Cycles.relativeEmptyHomologyIso X d).hom_inv_id a⟩

theorem exists_orientedIntegralFundamentalClass (d : ℕ) (X : TopCat.{0}) [T2Space X]
    [CompactSpace X] [ChartedSpace (Fin d → ℝ) X] (hpos : PositivelyOriented d X) :
    ∃ z : integralHomology X d, ∀ x : X, ∃ e : localIntegralHomology X x d ≃ₗ[ℤ] ℤ,
      e (localIntegralHomologyMap X x d z) = 1 := by
  obtain ⟨a, ha, -⟩ := existsUnique_orientedFundamentalClass d (M := X) hpos Set.univ isCompact_univ
  obtain ⟨b, hb⟩ := exists_integralClass_of_supportedOnUniv X d a
  refine ⟨HomologicalComplex.homologyMap
    (RealLocalHomology.Cycles.coefficientIso.hom.app X) d b, fun x => ?_⟩
  let q := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) d).mapIso
    (RealLocalHomology.Cycles.localChainsIso X x)
  let c := chartIso d (chartAt (Fin d → ℝ) x) x (mem_chart_source (Fin d → ℝ) x) d ≪≫
    RealLocalHomology.Cycles.topIso d
  refine ⟨(q.symm ≪≫ c).toLinearEquiv, ?_⟩
  have hchain : RealLocalHomology.Cycles.coefficientIso.hom.app X ≫
      cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion X x)) =
      (LocalHomology.Cycles.relativeChainProjection X (Set.univ : Set X)ᶜ ≫
        LocalHomologyPresheaf.Cycles.relativeComplementChainToPoint X Set.univ x (Set.mem_univ x)) ≫
          (RealLocalHomology.Cycles.localChainsIso X x).hom := by
    rw [LocalHomologyPresheaf.Cycles.relativeComplementChainToPoint_projection]
    exact (cokernel.π_desc _ _ _).symm
  have hclass : localIntegralHomologyMap X x d (HomologicalComplex.homologyMap
      (RealLocalHomology.Cycles.coefficientIso.hom.app X) d b) =
      q.hom (orientedLocalClass d x) := by
    have h := congrArg (fun f => HomologicalComplex.homologyMap f d) hchain
    have h₁ := ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp
      (RealLocalHomology.Cycles.coefficientIso.hom.app X)
      (cokernel.π (integralSingularChainFunctor.map (puncturedSpaceInclusion X x))) d) b
    have h₂ := ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp
      (LocalHomology.Cycles.relativeChainProjection X (Set.univ : Set X)ᶜ ≫
        LocalHomologyPresheaf.Cycles.relativeComplementChainToPoint X Set.univ x (Set.mem_univ x))
      (RealLocalHomology.Cycles.localChainsIso X x).hom d) b
    have h₃ := ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp
      (LocalHomology.Cycles.relativeChainProjection X (Set.univ : Set X)ᶜ)
      (LocalHomologyPresheaf.Cycles.relativeComplementChainToPoint X Set.univ x (Set.mem_univ x))
      d) b
    have h₄ : HomologicalComplex.homologyMap
        (LocalHomologyPresheaf.Cycles.relativeComplementChainToPoint X Set.univ x (Set.mem_univ x))
          d (HomologicalComplex.homologyMap
            (LocalHomology.Cycles.relativeChainProjection X (Set.univ : Set X)ᶜ) d b) =
        orientedLocalClass d x := by
      rw [hb]
      exact ha x (Set.mem_univ x)
    exact h₁.symm.trans ((ConcreteCategory.congr_hom h b).trans
      (h₂.trans (congrArg q.hom (h₃.trans h₄))))
  have key {M N P : ModuleCat.{0} ℤ} (f : M ≅ N) (g : N ≅ P) (y : P) :
      (f ≪≫ g).toLinearEquiv (f.inv (g.inv y)) = y :=
    ConcreteCategory.congr_hom (f ≪≫ g).inv_hom_id y
  have h₅ : orientedLocalClass d x = c.inv (1 : ℤ) := by
    unfold orientedLocalClass chartLocalClass
    rfl
  exact (congrArg (q.symm ≪≫ c).toLinearEquiv (hclass.trans (congrArg q.hom h₅))).trans
    (key q.symm c (1 : ℤ))

end

end Novikov
