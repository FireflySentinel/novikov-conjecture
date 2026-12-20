module

public import Novikov.CompactlySupportedCohomology
public import Novikov.RelativeExcision

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

universe u

variable {X : TopCat.{u}}

abbrev dualRationalChainComplex (C : ChainComplex (ModuleCat.{u} ℚ) ℕ) : CochainComplex (ModuleCat.{u} ℚ) ℕ where
  X n := ModuleCat.of ℚ (Module.Dual ℚ (C.X n))
  d i j := ModuleCat.ofHom (C.d j i).hom.dualMap
  shape i j := by
    intro h
    ext φ a
    rw [C.shape j i (by simpa using h)]
    simp
  d_comp_d' i j k _ _ := by
    rw [← ModuleCat.ofHom_comp,LinearMap.dualMap_comp_dualMap,←ModuleCat.hom_comp]
    simp only [HomologicalComplex.d_comp_d,ModuleCat.hom_zero]
    ext φ a
    simp

set_option backward.isDefEq.respectTransparency false in
def dualRationalChainMap {C D : ChainComplex (ModuleCat.{u} ℚ) ℕ} (f : C ⟶ D) :
    dualRationalChainComplex D ⟶ dualRationalChainComplex C where
  f n := ModuleCat.ofHom (f.f n).hom.dualMap
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro φ
    change Module.Dual ℚ (D.X i) at φ
    apply LinearMap.ext
    intro x
    change φ (f.f i (C.d j i x)) = φ (D.d j i (f.f j x))
    exact congrArg φ (ConcreteCategory.congr_hom (f.comm j i) x).symm

set_option backward.isDefEq.respectTransparency false in
theorem dualRationalChainMap_quasiIso {C D : ChainComplex (ModuleCat.{u} ℚ) ℕ} (f : C ⟶ D) (hf : QuasiIso f) :
    QuasiIso (dualRationalChainMap f) := by
  rw [_root_.quasiIso_iff] at hf ⊢
  intro n
  have hp : (ComplexShape.up ℕ).prev n = (ComplexShape.down ℕ).next n := by cases n <;> simp
  have hn : (ComplexShape.up ℕ).next n = (ComplexShape.down ℕ).prev n := by simp
  rw [quasiIsoAt_iff' _ _ n _ hp hn]
  let g := (shortComplexFunctor (ModuleCat.{u} ℚ) (ComplexShape.down ℕ) n).map f
  have hi : IsIso (ShortComplex.homologyMap g) := (quasiIsoAt_iff_isIso_homologyMap f n).mp (hf n)
  have he : ShortComplex.QuasiIso (dualShortComplexMap g) := by
    rw [ShortComplex.quasiIso_iff,ConcreteCategory.isIso_iff_bijective]
    let e := (asIso (ShortComplex.homologyMap g)).toLinearEquiv.dualMap
    let e' := (dualHomologyEquiv (D.sc n)).trans (e.trans (dualHomologyEquiv (C.sc n)).symm)
    have h (a : (dualShortComplex (D.sc n)).homology) : ShortComplex.homologyMap (dualShortComplexMap g) a = e' a := by
      apply (dualHomologyEquiv (C.sc n)).injective
      rw [dualHomologyEquiv_natural]
      exact ((dualHomologyEquiv (C.sc n)).apply_symm_apply _).symm
    simpa only [show (⇑(ShortComplex.homologyMap (dualShortComplexMap g))) = e' from funext h] using e'.bijective
  exact he

def compactSupportRelativeRestriction (X : TopCat.{u}) (U K : Set X) :
    relativeCochainComplex (X := X) Kᶜ ⟶ relativeCochainComplex (X := TopCat.of U) ((Subtype.val : U → X) ⁻¹' Kᶜ) :=
  dualRationalChainMap (relativeSubspaceComplexMap Kᶜ U)

theorem compactSupportRelativeRestriction_quasiIso (X : TopCat.{u}) [T2Space X] (U K : Set X)
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) :
    QuasiIso (compactSupportRelativeRestriction X U K) := by
  apply dualRationalChainMap_quasiIso
  have h : closure Uᶜ ⊆ interior Kᶜ := by
    rw [hU.isClosed_compl.closure_eq,hK.isClosed.isOpen_compl.interior_eq]
    exact Set.compl_subset_compl.mpr hKU
  have he := relativeSingularExcision Kᶜ Uᶜ h
  rwa [compl_compl] at he

def compactSupportRelativeExcision (X : TopCat.{u}) [T2Space X] (U K : Set X) (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (n : ℕ) :
    relativeCohomology (X := X) Kᶜ n ≅ relativeCohomology (X := TopCat.of U) ((Subtype.val : U → X) ⁻¹' Kᶜ) n := by
  have : QuasiIso (compactSupportRelativeRestriction X U K) := compactSupportRelativeRestriction_quasiIso X U K hU hK hKU
  exact asIso (HomologicalComplex.homologyMap (compactSupportRelativeRestriction X U K) n)

end Novikov
