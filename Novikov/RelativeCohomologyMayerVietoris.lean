module

public import Novikov.SingularRelativeMayerVietoris
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u

set_option backward.isDefEq.respectTransparency false in
lemma dualRationalChainMap_comp_zero {C D E : ChainComplex (ModuleCat.{u} ℚ) ℕ} (f : C ⟶ D) (g : D ⟶ E) (h : f ≫ g = 0) :
    dualRationalChainMap g ≫ dualRationalChainMap f = 0 := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  change Module.Dual ℚ (E.X n) at φ
  apply LinearMap.ext
  intro c
  change φ (g.f n (f.f n c)) = 0
  have he : g.f n (f.f n c) = 0 := ConcreteCategory.congr_hom (congrArg (fun α : C ⟶ E => α.f n) h) c
  rw [he,map_zero]

def dualRationalShortComplex (S : ShortComplex (ChainComplex (ModuleCat.{u} ℚ) ℕ)) : ShortComplex (CochainComplex (ModuleCat.{u} ℚ) ℕ) :=
  ShortComplex.mk (dualRationalChainMap S.g) (dualRationalChainMap S.f) (dualRationalChainMap_comp_zero _ _ S.zero)

set_option backward.isDefEq.respectTransparency false in
theorem dualRationalShortExact (S : ShortComplex (ChainComplex (ModuleCat.{u} ℚ) ℕ)) (h : S.ShortExact) : (dualRationalShortComplex S).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  have hdeg := (HomologicalComplex.shortExact_iff_degreewise_shortExact S).mp h n
  let T := S.map (eval (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) n)
  have he : LinearMap.range T.f.hom = LinearMap.ker T.g.hom := hdeg.exact.moduleCat_range_eq_ker
  have hf : Function.Injective T.f.hom := (ModuleCat.mono_iff_injective _).mp hdeg.mono_f
  have hg : Function.Surjective T.g.hom := (ModuleCat.epi_iff_surjective _).mp hdeg.epi_g
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
    change LinearMap.range T.g.hom.dualMap = LinearMap.ker T.f.hom.dualMap
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker,LinearMap.ker_dualMap_eq_dualAnnihilator_range,he]
  · exact (ModuleCat.mono_iff_injective _).mpr (LinearMap.dualMap_injective_of_surjective hg)
  · exact (ModuleCat.epi_iff_surjective _).mpr (LinearMap.dualMap_surjective_of_injective hf)

variable {X : TopCat.{u}}

def relativeCohomologyMayerVietorisShortComplex (A B : Set X) : ShortComplex (CochainComplex (ModuleCat.{u} ℚ) ℕ) :=
  dualRationalShortComplex ((singularChainSubmodule A).quotientMayerVietoris (singularChainSubmodule B))

theorem relativeCohomologyMayerVietorisShortExact (A B : Set X) : (relativeCohomologyMayerVietorisShortComplex A B).ShortExact :=
  dualRationalShortExact _ (ChainSubmodule.quotientMayerVietoris_shortExact _ _)

def relativeOpenUnionCochainMap (A B : Set X) : relativeCochainComplex (A∪B) ⟶ (relativeCohomologyMayerVietorisShortComplex A B).X₁ :=
  dualRationalChainMap (ChainSubmodule.quotientMap _ _ (singularChainSubmodule_sup_le A B) ≫ (singularChainSubmoduleRelativeIso (A∪B)).hom)

theorem relativeOpenUnionCochainMap_quasiIso (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) : QuasiIso (relativeOpenUnionCochainMap A B) := by
  apply dualRationalChainMap_quasiIso
  exact (_root_.quasiIso_iff_comp_right _ (singularChainSubmoduleRelativeIso (A∪B)).hom).mpr (twoOpenSubspaceRelativeComparison_quasiIso A B hA hB)

def relativeOpenUnionCohomologyIso (A B : Set X) (hA : IsOpen A) (hB : IsOpen B) (n : ℕ) :
    relativeCohomology (A∪B) n ≅ (relativeCohomologyMayerVietorisShortComplex A B).X₁.homology n := by
  have := relativeOpenUnionCochainMap_quasiIso A B hA hB
  exact asIso (HomologicalComplex.homologyMap (relativeOpenUnionCochainMap A B) n)

end Novikov
