module

public import Novikov.CapMayerVietorisChain
public import Novikov.CohomologyConnectingClass
public import Novikov.RelativeCohomologyMayerVietoris

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u

variable {X : TopCat.{u}}

abbrev singularFreeChains (X : TopCat.{u}) := freeSimplicialComplex (TopCat.toSSet.obj X)

def freeCochain (X : TopCat.{u}) (n : ℕ) (φ : (rationalCochainComplex X).X n) : Module.Dual ℚ ((singularFreeChains X).X n) :=
  φ.comp (freeToSimpChain (TopCat.toSSet.obj X) n).hom

lemma freeCochain_vanishes (A : Set X) (q : ℕ) (φ : (rationalCochainComplex X).X q) (hφ : IsRelativeCochain A q φ) :
    (singularChainSubmodule A).degree q ≤ LinearMap.ker (freeCochain X q φ) := fun c hc =>
  LinearMap.mem_ker.mpr (relativeCochain_zero_inside A q φ hφ c hc)

def quotientCochain (P : ChainSubmodule (singularFreeChains X)) (q : ℕ) (φ : (rationalCochainComplex X).X q)
    (hφ : P.degree q ≤ LinearMap.ker (freeCochain X q φ)) : (dualRationalChainComplex P.quotientComplex).X q :=
  (P.degree q).liftQ (freeCochain X q φ) hφ

set_option backward.isDefEq.respectTransparency false in
lemma quotientCochain_coboundary (P : ChainSubmodule (singularFreeChains X)) (q : ℕ) (φ : (rationalCochainComplex X).X q)
    (hφ : P.degree q ≤ LinearMap.ker (freeCochain X q φ))
    (hd : P.degree (q+1) ≤ LinearMap.ker (freeCochain X (q+1) ((rationalCochainComplex X).d q (q+1) φ))) :
    (dualRationalChainComplex P.quotientComplex).d q (q+1) (quotientCochain P q φ hφ) =
      quotientCochain P (q+1) ((rationalCochainComplex X).d q (q+1) φ) hd := by
  apply LinearMap.ext
  intro z
  obtain ⟨c,rfl⟩ := Submodule.Quotient.mk_surjective (P.degree (q+1)) z
  change quotientCochain P q φ hφ (P.quotientComplex.d (q+1) q (Submodule.Quotient.mk c)) = _
  rw [P.quotientComplex_d]
  change φ (freeToSimpChain (TopCat.toSSet.obj X) q ((singularFreeChains X).d (q+1) q c)) =
    φ ((rationalSingularChains X).d (q+1) q (freeToSimpChain (TopCat.toSSet.obj X) (q+1) c))
  rw [freeSimplicialComplex_d]
  change φ (freeToSimpChain (TopCat.toSSet.obj X) q (freeSimplicialBoundary (TopCat.toSSet.obj X) q c)) = _
  exact congrArg φ (freeToSimpChain_boundary (TopCat.toSSet.obj X) q c)

lemma freeCochain_d_vanishes (P : ChainSubmodule (singularFreeChains X)) (q : ℕ) (φ : (rationalCochainComplex X).X q)
    (hφ : P.degree q ≤ LinearMap.ker (freeCochain X q φ)) :
    P.degree (q+1) ≤ LinearMap.ker (freeCochain X (q+1) ((rationalCochainComplex X).d q (q+1) φ)) := by
  intro c hc
  apply LinearMap.mem_ker.mpr
  change φ ((rationalSingularChains X).d (q+1) q (freeToSimpChain (TopCat.toSSet.obj X) (q+1) c)) = 0
  have he := LinearMap.mem_ker.mp (hφ (P.boundary_mem q c hc))
  change φ (freeToSimpChain (TopCat.toSSet.obj X) q ((singularFreeChains X).d (q+1) q c)) = 0 at he
  rw [freeSimplicialComplex_d] at he
  exact (congrArg φ (freeToSimpChain_boundary (TopCat.toSSet.obj X) q c)).symm.trans he

set_option backward.isDefEq.respectTransparency false in
lemma quotientCochain_cycle (P : ChainSubmodule (singularFreeChains X)) (q : ℕ) (φ : (rationalCochainComplex X).X q)
    (hφ : P.degree q ≤ LinearMap.ker (freeCochain X q φ)) (hclosed : (rationalCochainComplex X).d q (q+1) φ = 0) :
    (dualRationalChainComplex P.quotientComplex).d q (q+1) (quotientCochain P q φ hφ) = 0 := by
  rw [quotientCochain_coboundary _ _ _ _ (freeCochain_d_vanishes P q φ hφ)]
  apply LinearMap.ext
  intro z
  obtain ⟨c,rfl⟩ := Submodule.Quotient.mk_surjective (P.degree (q+1)) z
  change ((rationalCochainComplex X).d q (q+1) φ) (freeToSimpChain (TopCat.toSSet.obj X) (q+1) c) = 0
  rw [hclosed,LinearMap.zero_apply]

def relativeMayerVietorisCochainPair (A B : Set X) (q : ℕ) (ψ θ : (rationalCochainComplex X).X q)
    (hψ : IsRelativeCochain A q ψ) (hθ : IsRelativeCochain B q θ) : (relativeCohomologyMayerVietorisShortComplex A B).X₂.X q :=
  (quotientCochain (singularChainSubmodule A) q ψ (freeCochain_vanishes A q ψ hψ)).coprod
    (quotientCochain (singularChainSubmodule B) q θ (freeCochain_vanishes B q θ hθ))

set_option backward.isDefEq.respectTransparency false in
lemma relativeMayerVietorisCochainPair_g (A B : Set X) (q : ℕ) (ψ θ φ : (rationalCochainComplex X).X q)
    (hψ : IsRelativeCochain A q ψ) (hθ : IsRelativeCochain B q θ) (h : ψ+θ=φ)
    (hφ : ((singularChainSubmodule A).inf (singularChainSubmodule B)).degree q ≤ LinearMap.ker (freeCochain X q φ)) :
    (relativeCohomologyMayerVietorisShortComplex A B).g.f q (relativeMayerVietorisCochainPair A B q ψ θ hψ hθ) =
      quotientCochain ((singularChainSubmodule A).inf (singularChainSubmodule B)) q φ hφ := by
  apply LinearMap.ext
  intro t
  obtain ⟨w,rfl⟩ := Submodule.Quotient.mk_surjective (((singularChainSubmodule A).inf (singularChainSubmodule B)).degree q) t
  change ψ (freeToSimpChain (TopCat.toSSet.obj X) q w) + θ (freeToSimpChain (TopCat.toSSet.obj X) q w) = φ (freeToSimpChain (TopCat.toSSet.obj X) q w)
  exact congrArg (fun f : (rationalCochainComplex X).X q => f (freeToSimpChain (TopCat.toSSet.obj X) q w)) h

set_option backward.isDefEq.respectTransparency false in
lemma relativeMayerVietorisCochainPair_d (A B : Set X) (q : ℕ) (ψ θ : (rationalCochainComplex X).X q) (η : (rationalCochainComplex X).X (q+1))
    (hψ : IsRelativeCochain A q ψ) (hθ : IsRelativeCochain B q θ) (hdψ : (rationalCochainComplex X).d q (q+1) ψ = η)
    (hdθ : (rationalCochainComplex X).d q (q+1) θ = -η)
    (hη : ((singularChainSubmodule A).sup (singularChainSubmodule B)).degree (q+1) ≤ LinearMap.ker (freeCochain X (q+1) η)) :
    (relativeCohomologyMayerVietorisShortComplex A B).f.f (q+1) (quotientCochain ((singularChainSubmodule A).sup (singularChainSubmodule B)) (q+1) η hη) =
      (relativeCohomologyMayerVietorisShortComplex A B).X₂.d q (q+1) (relativeMayerVietorisCochainPair A B q ψ θ hψ hθ) := by
  let P := singularChainSubmodule A
  let Q := singularChainSubmodule B
  apply LinearMap.ext
  rintro ⟨a₁,a₂⟩
  obtain ⟨w₁,rfl⟩ := Submodule.Quotient.mk_surjective (P.degree (q+1)) a₁
  obtain ⟨w₂,rfl⟩ := Submodule.Quotient.mk_surjective (Q.degree (q+1)) a₂
  change quotientCochain (P.sup Q) (q+1) η hη (Submodule.Quotient.mk w₁ + -Submodule.Quotient.mk w₂) =
    (show Module.Dual ℚ ((chainProduct P.quotientComplex Q.quotientComplex).X q) from relativeMayerVietorisCochainPair A B q ψ θ hψ hθ)
      ((chainProduct P.quotientComplex Q.quotientComplex).d (q+1) q (Submodule.Quotient.mk w₁,Submodule.Quotient.mk w₂))
  rw [chainProduct_d,P.quotientComplex_d,Q.quotientComplex_d]
  change quotientCochain (P.sup Q) (q+1) η hη (Submodule.Quotient.mk w₁ + -Submodule.Quotient.mk w₂) =
    ψ (freeToSimpChain (TopCat.toSSet.obj X) q ((singularFreeChains X).d (q+1) q w₁)) +
      θ (freeToSimpChain (TopCat.toSSet.obj X) q ((singularFreeChains X).d (q+1) q w₂))
  rw [map_add,map_neg,freeSimplicialComplex_d]
  change η (freeToSimpChain (TopCat.toSSet.obj X) (q+1) w₁) + -η (freeToSimpChain (TopCat.toSSet.obj X) (q+1) w₂) =
    ψ (freeToSimpChain (TopCat.toSSet.obj X) q (freeSimplicialBoundary (TopCat.toSSet.obj X) q w₁)) +
      θ (freeToSimpChain (TopCat.toSSet.obj X) q (freeSimplicialBoundary (TopCat.toSSet.obj X) q w₂))
  rw [freeToSimpChain_boundary,freeToSimpChain_boundary]
  change _ = ((rationalCochainComplex X).d q (q+1) ψ) (freeToSimpChain (TopCat.toSSet.obj X) (q+1) w₁) +
    ((rationalCochainComplex X).d q (q+1) θ) (freeToSimpChain (TopCat.toSSet.obj X) (q+1) w₂)
  rw [hdψ,hdθ]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem relativeMayerVietorisConnecting_rep (A B : Set X) (q : ℕ) (φ : rationalCocycle X q) (hφ : IsRelativeCochain (A∩B) q φ.1) :
    let P := singularChainSubmodule A
    let Q := singularChainSubmodule B
    let φK := cochainSupportedPart Aᶜ q φ.1
    let η := (rationalCochainComplex X).d q (q+1) φK
    ∃ (hφ' : (P.inf Q).degree q ≤ LinearMap.ker (freeCochain X q φ.1))
      (hη : (P.sup Q).degree (q+1) ≤ LinearMap.ker (freeCochain X (q+1) η))
      (a : LinearMap.ker (cochainDegreeShortComplex (relativeCohomologyMayerVietorisShortComplex A B).X₃ q).g.hom)
      (c : LinearMap.ker (cochainDegreeShortComplex (relativeCohomologyMayerVietorisShortComplex A B).X₁ (q+1)).g.hom),
      a.1 = quotientCochain (P.inf Q) q φ.1 hφ' ∧ c.1 = quotientCochain (P.sup Q) (q+1) η hη ∧
        (relativeCohomologyMayerVietorisShortExact A B).δ q (q+1) (by simp)
          (cochainClass (relativeCohomologyMayerVietorisShortComplex A B).X₃ q a) =
        cochainClass (relativeCohomologyMayerVietorisShortComplex A B).X₁ (q+1) c := by
  let P := singularChainSubmodule A
  let Q := singularChainSubmodule B
  let S := relativeCohomologyMayerVietorisShortComplex A B
  let χ : (rationalCochainComplex X).X q := φ.1
  let φK := cochainSupportedPart Aᶜ q χ
  let φL := χ - φK
  let η := (rationalCochainComplex X).d q (q+1) φK
  have hsum : φK + φL = χ := by dsimp only [φL]; rw [add_comm φK,sub_add_cancel]
  have hχ : (rationalCochainComplex X).d q (q+1) χ = 0 := LinearMap.mem_ker.mp φ.2
  have hK : IsRelativeCochain A q φK := by
    have he := cochainSupportedPart_relative Aᶜ q χ
    rwa [compl_compl] at he
  have hL : IsRelativeCochain B q φL := by
    have he : IsRelativeCochain (Aᶜ∪Bᶜ)ᶜ q χ := by rw [Set.compl_union,compl_compl,compl_compl]; exact hφ
    have ht := cochainSupportedPart_sub_relative Aᶜ Bᶜ q χ he
    rwa [compl_compl] at ht
  have hηL : (rationalCochainComplex X).d q (q+1) φL = -η := by
    change (rationalCochainComplex X).d q (q+1) (χ - φK) = _
    rw [map_sub,hχ,zero_sub]
  have hηK := relativeCochain_coboundary A q φK hK
  have hηL' : IsRelativeCochain B (q+1) η := by
    have he := relativeCochain_coboundary B q φL hL
    rw [hηL] at he
    have hn := relativeCochain_smul B (q+1) (-1) (-η) he
    rwa [neg_one_smul,neg_neg] at hn
  have hφ' : (P.inf Q).degree q ≤ LinearMap.ker (freeCochain X q χ) := by
    change ((singularChainSubmodule A).inf (singularChainSubmodule B)).degree q ≤ _
    rw [singularChainSubmodule_inf]
    exact freeCochain_vanishes _ _ _ hφ
  have hη : (P.sup Q).degree (q+1) ≤ LinearMap.ker (freeCochain X (q+1) η) :=
    sup_le (freeCochain_vanishes _ _ _ hηK) (freeCochain_vanishes _ _ _ hηL')
  let a : LinearMap.ker (cochainDegreeShortComplex S.X₃ q).g.hom :=
    ⟨quotientCochain (P.inf Q) q χ hφ',by
      apply LinearMap.mem_ker.mpr
      change (dualRationalChainComplex (P.inf Q).quotientComplex).d q (q+1) (quotientCochain (P.inf Q) q χ hφ') = 0
      exact quotientCochain_cycle (P.inf Q) q χ hφ' hχ⟩
  have hdη : (rationalCochainComplex X).d (q+1) (q+1+1) η = 0 := by
    change ((rationalCochainComplex X).d q (q+1) ≫ (rationalCochainComplex X).d (q+1) (q+1+1)) φK = 0
    rw [HomologicalComplex.d_comp_d]
    rfl
  let c : LinearMap.ker (cochainDegreeShortComplex S.X₁ (q+1)).g.hom :=
    ⟨quotientCochain (P.sup Q) (q+1) η hη,by
      apply LinearMap.mem_ker.mpr
      change (dualRationalChainComplex (P.sup Q).quotientComplex).d (q+1) (q+1+1) (quotientCochain (P.sup Q) (q+1) η hη) = 0
      exact quotientCochain_cycle (P.sup Q) (q+1) η hη hdη⟩
  let b : S.X₂.X q := relativeMayerVietorisCochainPair A B q φK φL hK hL
  refine ⟨hφ',hη,a,c,rfl,rfl,?_⟩
  exact cohomologyConnecting_on_classes S (relativeCohomologyMayerVietorisShortExact A B) q a b c
    (relativeMayerVietorisCochainPair_g A B q φK φL χ hK hL hsum hφ')
    (relativeMayerVietorisCochainPair_d A B q φK φL η hK hL rfl hηL hη)

end Novikov
