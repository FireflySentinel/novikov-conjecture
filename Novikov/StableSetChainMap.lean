module

public import Novikov.StableSemiSimplicialChainMap

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Simplicial

namespace Novikov

universe u

namespace RationalStableSemiSimplicialData

variable (P : RationalStableSemiSimplicialData.{u})

def stableQuotient : P.rawChains ⟶ P.stableChains where
  f j := ModuleCat.ofHom (P.relationSubmodule j).mkQ
  comm' _ _ _ := rfl

variable {K : SemiSimplexCategoryᵒᵖ ⥤ Type u} {k : ℤ} (η : K ⟶ P.level k)

variable (k) in
abbrev shiftedSetChains (K : SemiSimplexCategoryᵒᵖ ⥤ Type u) :
    ChainComplex (ModuleCat.{u} ℚ) ℤ :=
  (semiSimplicialModuleChains (K ⋙ stableRationalFree.{u})).extend (stableLevelEmbedding k)

def shiftedSetStableMap : shiftedSetChains k K ⟶ P.stableChains :=
  extendMap (semiSimplicialModuleChainMap (Functor.whiskerRight η stableRationalFree.{u}))
      (stableLevelEmbedding k) ≫
    Sigma.ι P.shiftedLevelChains k ≫ P.stableQuotient

theorem shiftedSetStableMap_generator (n : ℕ) (j : ℤ) (h : (n:ℤ)-k = j) (x : K.obj (op ⦋n⦌ₛ)) :
    (P.shiftedSetStableMap η).f j
        (((semiSimplicialModuleChains (K ⋙ stableRationalFree.{u})).extendXIso
          (stableLevelEmbedding k) h).inv (Finsupp.single x (1:ℚ))) =
      (P.relationSubmodule j).mkQ (P.rawGenerator k n j h (η.app (op ⦋n⦌ₛ) x)) := by
  have h' : (stableLevelEmbedding k).f n = j := h
  have hf : (extendMap (semiSimplicialModuleChainMap (Functor.whiskerRight η stableRationalFree.{u}))
        (stableLevelEmbedding k)).f j
        (((semiSimplicialModuleChains (K ⋙ stableRationalFree.{u})).extendXIso
          (stableLevelEmbedding k) h').inv (Finsupp.single x (1:ℚ))) =
      ((P.levelChains k).extendXIso (stableLevelEmbedding k) h').inv
        (Finsupp.single (η.app (op ⦋n⦌ₛ) x) (1:ℚ)) := by
    have e := ConcreteCategory.congr_hom (show
        ((semiSimplicialModuleChains (K ⋙ stableRationalFree.{u})).extendXIso
            (stableLevelEmbedding k) h').inv ≫
          (extendMap (semiSimplicialModuleChainMap (Functor.whiskerRight η stableRationalFree.{u}))
            (stableLevelEmbedding k)).f j =
        (semiSimplicialModuleChainMap (Functor.whiskerRight η stableRationalFree.{u})).f n ≫
          ((P.levelChains k).extendXIso (stableLevelEmbedding k) h').inv by
      rw [extendMap_f _ _ h']
      exact Iso.inv_hom_id_assoc _ _) (Finsupp.single x (1:ℚ))
    refine e.trans ((ConcreteCategory.comp_apply _ _ _).trans
      (congrArg (ConcreteCategory.hom
        ((P.levelChains k).extendXIso (stableLevelEmbedding k) h').inv) ?_))
    exact Finsupp.mapDomain_single
  exact congrArg (fun t => (P.relationSubmodule j).mkQ ((Sigma.ι P.shiftedLevelChains k).f j t)) hf

def shiftedSetChainMap {K K' : SemiSimplexCategoryᵒᵖ ⥤ Type u} (φ : K ⟶ K') (k : ℤ) :
    shiftedSetChains k K ⟶ shiftedSetChains k K' :=
  extendMap (semiSimplicialModuleChainMap (Functor.whiskerRight φ stableRationalFree.{u}))
    (stableLevelEmbedding k)

theorem shiftedSetStableMap_natural (Q : RationalStableSemiSimplicialData.{u})
    (f : ∀ k, P.level k ⟶ Q.level k) (L : P.stableChains ⟶ Q.stableChains)
    (h₁ : P.stableQuotient ≫ L = P.rawMap Q f ≫ Q.stableQuotient)
    {K' : SemiSimplexCategoryᵒᵖ ⥤ Type u} (φ : K ⟶ K') (η' : K' ⟶ Q.level k)
    (w : φ ≫ η' = η ≫ f k) :
    shiftedSetChainMap φ k ≫ Q.shiftedSetStableMap η' =
      P.shiftedSetStableMap η ≫ L := by
  have h₂ : semiSimplicialModuleChainMap (Functor.whiskerRight φ stableRationalFree.{u}) ≫
        semiSimplicialModuleChainMap (Functor.whiskerRight η' stableRationalFree.{u}) =
      semiSimplicialModuleChainMap (Functor.whiskerRight η stableRationalFree.{u}) ≫
        P.levelChainMap Q f k := by
    refine HomologicalComplex.Hom.ext (funext fun n => ?_)
    have e := congrArg (fun t : K ⟶ Q.level k => stableRationalFree.{u}.map (t.app (op ⦋n⦌ₛ))) w
    simp only [NatTrans.comp_app, Functor.map_comp] at e
    exact e
  have h₃ : shiftedSetChainMap φ k ≫
        extendMap (semiSimplicialModuleChainMap (Functor.whiskerRight η' stableRationalFree.{u}))
          (stableLevelEmbedding k) =
      extendMap (semiSimplicialModuleChainMap (Functor.whiskerRight η stableRationalFree.{u}))
          (stableLevelEmbedding k) ≫ P.shiftedLevelChainMap Q f k :=
    (extendMap_comp _ _ _).symm.trans
      ((congrArg (fun t => extendMap t (stableLevelEmbedding k)) h₂).trans (extendMap_comp _ _ _))
  have h₄ : P.shiftedSetStableMap η ≫ L =
      extendMap (semiSimplicialModuleChainMap (Functor.whiskerRight η stableRationalFree.{u}))
          (stableLevelEmbedding k) ≫ P.shiftedLevelChainMap Q f k ≫
        Sigma.ι Q.shiftedLevelChains k ≫ Q.stableQuotient :=
    (Category.assoc _ _ _).trans (congrArg (CategoryStruct.comp _)
      ((Category.assoc _ _ _).trans
        ((congrArg (CategoryStruct.comp _) h₁).trans (P.rawMap_ι_assoc Q f k _))))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun t => t ≫ Sigma.ι Q.shiftedLevelChains k ≫ Q.stableQuotient) h₃).trans
      ((Category.assoc _ _ _).trans h₄.symm))

end RationalStableSemiSimplicialData

end Novikov
