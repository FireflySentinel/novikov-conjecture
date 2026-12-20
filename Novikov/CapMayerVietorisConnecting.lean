module

public import Novikov.CapMayerVietorisChain
public import Novikov.HomologyConnectingClass
public import Novikov.MayerVietorisHomology

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u

variable {X : TopCat.{u}}

set_option backward.isDefEq.respectTransparency false in
theorem capMayerVietorisConnecting_on_chain (U V K L : Set X) (p q : ℕ)
    (φ : rationalCocycle X q) (hφ : IsRelativeCochain (K∪L)ᶜ q φ.1)
    (z : smallSingularSubmodule (excisiveSupportCover U V K L) (p+q+1))
    (hz : freeSimplicialBoundary (TopCat.toSSet.obj X) (p+q) z.1 ∈ insideChainDegree (Kᶜ∩Lᶜ) (p+q)) :
    let S := mayerVietorisShortComplex U V
    ∃ (a : LinearMap.ker (chainDegreeShortComplex S.X₃ (p+1)).g.hom) (c : LinearMap.ker (chainDegreeShortComplex S.X₁ p).g.hom),
      a.1.1 = freeSingularCapAt X (p+1) q (p+q+1) (by omega) φ.1 z.1 ∧
        c.1.1 = -((-1 : ℚ)^p • freeSingularCapAt X p (q+1) (p+q+1) (by omega)
          ((rationalCochainComplex X).d q (q+1) (cochainSupportedPart K q φ.1)) z.1) ∧
        mayerVietorisConnectingSmall U V p (chainClass S.X₃ (p+1) a) = chainClass S.X₁ p c := by
  let S := mayerVietorisShortComplex U V
  let φK := cochainSupportedPart K q φ.1
  let φL := (show (rationalCochainComplex X).X q from φ.1) - φK
  let zK := freeSingularCapAt X (p+1) q (p+q+1) (by omega) φK z.1
  let zL := freeSingularCapAt X (p+1) q (p+q+1) (by omega) φL z.1
  let η := freeSingularCapAt X p (q+1) (p+q+1) (by omega) ((rationalCochainComplex X).d q (q+1) φK) z.1
  have hsplit := capMayerVietorisChain_split_relative U V K L p q φ hφ z hz
  change zK ∈ insideChainDegree U (p+1) ∧ zL ∈ insideChainDegree V (p+1) ∧ η ∈ insideChainDegree (U∩V) p ∧
    zK + zL = freeSingularCapAt X (p+1) q (p+q+1) (by omega) φ.1 z.1 ∧
      freeSimplicialBoundary (TopCat.toSSet.obj X) p zK = -((-1 : ℚ)^p • η) at hsplit
  obtain ⟨hK,hL,hη,hadd,hboundary⟩ := hsplit
  let b : S.X₂.X (p+1) := (⟨zK,hK⟩,⟨zL,hL⟩)
  have hzero : freeSimplicialBoundary (TopCat.toSSet.obj X) p (zK+zL) = 0 := by
    rw [hadd,freeSingularCapAt_boundary X p q (p+q) rfl φ]
    apply freeSingularCap_zero_on_inside (K∪L)ᶜ p q φ.1 hφ
    rwa [Set.compl_union]
  let a : LinearMap.ker (chainDegreeShortComplex S.X₃ (p+1)).g.hom := ⟨S.g.f (p+1) b,LinearMap.mem_ker.mpr (by
    apply Subtype.ext
    change ((smallSingularComplex (twoOpenCover U V)).d (p+1) p ((insideUnionChainMap U V).f (p+1) b)).1 = 0
    rw [smallSingularComplex_d]
    exact hzero)⟩
  let e : S.X₁.X p := ⟨-((-1 : ℚ)^p • η),Submodule.neg_mem _ (Submodule.smul_mem _ _ hη)⟩
  have hcycle : S.X₁.d p (p-1) e = 0 := by
    cases p with
    | zero =>
      change S.X₁.d 0 0 e = 0
      rw [S.X₁.shape _ _ (by simp)]
      rfl
    | succ p =>
      apply Subtype.ext
      change ((insideChainComplex (U∩V)).d (p+1) p e).1 = 0
      rw [insideChainComplex_d]
      change freeSimplicialBoundary (TopCat.toSSet.obj X) p (-((-1 : ℚ)^(p+1) • η)) = 0
      rw [←hboundary]
      exact freeSimplicialBoundary_sq_zero (TopCat.toSSet.obj X) p zK
  let c : LinearMap.ker (chainDegreeShortComplex S.X₁ p).g.hom := ⟨e,LinearMap.mem_ker.mpr hcycle⟩
  refine ⟨a,c,hadd,rfl,?_⟩
  apply homologyConnecting_on_classes S (mayerVietorisShortExact U V) p a b c rfl
  change (insideInterChainMap U V).f p e = (pairInsideChainComplex U V).d (p+1) p b
  rw [pairInsideChainComplex_d]
  apply Prod.ext <;> apply Subtype.ext
  · exact hboundary.symm
  · change -(-((-1 : ℚ)^p • η)) = freeSimplicialBoundary (TopCat.toSSet.obj X) p zL
    rw [map_add,hboundary] at hzero
    exact (eq_neg_of_add_eq_zero_right hzero).symm

end Novikov
