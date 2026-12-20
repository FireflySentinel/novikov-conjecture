module

public import Novikov.PuncturedHomology
public import Novikov.PuncturedReal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Classical Simplicial BigOperators Topology

namespace Novikov

lemma exactFour_finrank_relation {V₀ V₁ V₂ V₃ : ModuleCat ℚ} (f : V₀ ⟶ V₁) (g : V₁ ⟶ V₂) (h : V₂ ⟶ V₃)
    (hf : Mono f) (hh : Epi h) (hfg : f ≫ g = 0) (hgh : g ≫ h = 0)
    (hex₁ : (ShortComplex.mk f g hfg).Exact) (hex₂ : (ShortComplex.mk g h hgh).Exact)
    [Module.Finite ℚ V₁] [Module.Finite ℚ V₂] :
    Module.finrank ℚ V₀ + Module.finrank ℚ V₂ = Module.finrank ℚ V₁ + Module.finrank ℚ V₃ := by
  have hker : LinearMap.range f.hom = LinearMap.ker g.hom := hex₁.moduleCat_range_eq_ker
  have hker' : LinearMap.range g.hom = LinearMap.ker h.hom := hex₂.moduleCat_range_eq_ker
  have hrange : LinearMap.range h.hom = ⊤ := LinearMap.range_eq_top.mpr ((ModuleCat.epi_iff_surjective h).mp hh)
  have hh' := LinearMap.finrank_range_add_finrank_ker h.hom
  rw [hrange,finrank_top] at hh'
  have hg' := LinearMap.finrank_range_add_finrank_ker g.hom
  rw [hker'] at hg'
  have hf' := LinearMap.finrank_range_of_inj ((ModuleCat.mono_iff_injective f).mp hf)
  rw [hker] at hf'
  omega

def puncturedPlaneIntersectionHomologyZeroEquiv :
    rationalHomology (TopCat.of (puncturedProductCover ℝ 1 ∩ puncturedProductCover ℝ (-1) : Set (puncturedSpace (ℝ × ℝ)))) 0 ≃ₗ[ℚ] (Bool → ℚ) :=
  (rationalHomologyEquivOfHomotopy (puncturedProductIntersectionHomotopyEquiv ℝ) 0).trans puncturedRealHomologyZeroEquiv

def puncturedPlaneCoverSumHomologyZeroEquiv :
    (rationalHomology (TopCat.of (puncturedProductCover ℝ 1)) 0 ⊞ rationalHomology (TopCat.of (puncturedProductCover ℝ (-1))) 0 : ModuleCat ℚ) ≃ₗ[ℚ] ℚ×ℚ := by
  have hA : ContractibleSpace (puncturedProductCover ℝ 1) := puncturedProductCover_contractible ℝ 1 one_ne_zero
  have hB : ContractibleSpace (puncturedProductCover ℝ (-1)) := puncturedProductCover_contractible ℝ (-1) (by norm_num)
  exact (ModuleCat.biprodIsoProd _ _).toLinearEquiv.trans ((contractibleHomologyZeroEquiv (TopCat.of (puncturedProductCover ℝ 1))).prodCongr
    (contractibleHomologyZeroEquiv (TopCat.of (puncturedProductCover ℝ (-1)))))

def puncturedPlaneHomologyOneEquiv : rationalHomology (TopCat.of (puncturedSpace (ℝ × ℝ))) 1 ≃ₗ[ℚ] ℚ := by
  let X := TopCat.of (puncturedSpace (ℝ × ℝ))
  let A := puncturedProductCover ℝ 1
  let B := puncturedProductCover ℝ (-1)
  have hA := puncturedProductCover_open ℝ 1
  have hB := puncturedProductCover_open ℝ (-1)
  have hc := puncturedProductCover_union ℝ
  let f : rationalHomology X 1 ⟶ rationalHomology (TopCat.of (A∩B : Set X)) 0 := mayerVietorisConnecting (X := X) A B hA hB hc 0
  let g : rationalHomology (TopCat.of (A∩B : Set X)) 0 ⟶ rationalHomology (TopCat.of A) 0 ⊞ rationalHomology (TopCat.of B) 0 := mayerVietorisFirst (X := X) A B 0
  let h : rationalHomology (TopCat.of A) 0 ⊞ rationalHomology (TopCat.of B) 0 ⟶ rationalHomology X 0 := mayerVietorisSecond (X := X) A B hA hB hc 0
  have e₁ := puncturedPlaneIntersectionHomologyZeroEquiv
  have e₂ := puncturedPlaneCoverSumHomologyZeroEquiv
  have e₃ := puncturedProductHomologyZeroEquiv ℝ ⟨1,one_ne_zero⟩
  have : Module.Finite ℚ (rationalHomology (TopCat.of (A∩B : Set X)) 0) := Module.Finite.of_injective e₁.toLinearMap e₁.injective
  have : Module.Finite ℚ (rationalHomology (TopCat.of A) 0 ⊞ rationalHomology (TopCat.of B) 0 : ModuleCat ℚ) :=
    Module.Finite.of_injective e₂.toLinearMap e₂.injective
  have hf : Mono f := (mayerVietorisHomologyExactThird (X := X) A B hA hB hc 0).mono_g ((puncturedCoverHomologySumZero ℝ 0).eq_of_src _ _)
  have hh : Epi h := mayerVietorisSecond_zero_epi (X := X) A B hA hB hc
  have hfg : f ≫ g = 0 := mayerVietorisConnecting_first_zero (X := X) A B hA hB hc 0
  have hgh : g ≫ h = 0 := mayerVietorisFirst_second_zero (X := X) A B hA hB hc 0
  have h₁ : Module.finrank ℚ (rationalHomology (TopCat.of (A∩B : Set X)) 0) = 2 := by
    rw [e₁.finrank_eq,Module.finrank_pi]
    rfl
  have h₂ : Module.finrank ℚ (rationalHomology (TopCat.of A) 0 ⊞ rationalHomology (TopCat.of B) 0 : ModuleCat ℚ) = 2 := by
    rw [e₂.finrank_eq,Module.finrank_prod]
    simp
  have h₃ : Module.finrank ℚ (rationalHomology X 0) = 1 := by
    rw [e₃.finrank_eq]
    exact Module.finrank_self ℚ
  have hrank := exactFour_finrank_relation f g h hf hh hfg hgh (mayerVietorisHomologyExactFirst (X := X) A B hA hB hc 0)
    (mayerVietorisHomologyExactSecond (X := X) A B hA hB hc 0)
  change Module.finrank ℚ (rationalHomology X 1) + _ = _ + _ at hrank
  rw [h₁,h₂,h₃] at hrank
  have hfin : Module.finrank ℚ (rationalHomology X 1) = 1 := by omega
  have : Module.Finite ℚ (rationalHomology X 1) := Module.Finite.of_injective f.hom ((ModuleCat.mono_iff_injective f).mp hf)
  exact LinearEquiv.ofFinrankEq _ _ (hfin.trans (Module.finrank_self ℚ).symm)

theorem puncturedProductHomologyOneIsZero (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] [PathConnectedSpace (puncturedSpace E)] :
    IsZero (rationalHomology (TopCat.of (puncturedSpace (ℝ × E))) 1) := by
  let X := TopCat.of (puncturedSpace (ℝ × E))
  let A := puncturedProductCover E 1
  let B := puncturedProductCover E (-1)
  have hA := puncturedProductCover_open E 1
  have hB := puncturedProductCover_open E (-1)
  have hc := puncturedProductCover_union E
  let f : rationalHomology X 1 ⟶ rationalHomology (TopCat.of (A∩B : Set X)) 0 := mayerVietorisConnecting (X := X) A B hA hB hc 0
  let g : rationalHomology (TopCat.of (A∩B : Set X)) 0 ⟶ rationalHomology (TopCat.of A) 0 ⊞ rationalHomology (TopCat.of B) 0 := mayerVietorisFirst (X := X) A B 0
  let h : rationalHomology (TopCat.of A) 0 ⊞ rationalHomology (TopCat.of B) 0 ⟶ rationalHomology X 0 := mayerVietorisSecond (X := X) A B hA hB hc 0
  have e₁ : rationalHomology (TopCat.of (A∩B : Set X)) 0 ≃ₗ[ℚ] ℚ :=
    (rationalHomologyEquivOfHomotopy (X := TopCat.of (A∩B : Set X)) (Y := TopCat.of (puncturedSpace E))
      (puncturedProductIntersectionHomotopyEquiv E) 0).trans
      ((asIso ((TopCat.toSSet.obj (TopCat.of (puncturedSpace E))).homology₀ε rationalCoefficient)).toLinearEquiv.trans ULift.moduleEquiv)
  have : ContractibleSpace A := puncturedProductCover_contractible E 1 one_ne_zero
  have : ContractibleSpace B := puncturedProductCover_contractible E (-1) (by norm_num)
  have e₂ : (rationalHomology (TopCat.of A) 0 ⊞ rationalHomology (TopCat.of B) 0 : ModuleCat ℚ) ≃ₗ[ℚ] ℚ×ℚ :=
    (ModuleCat.biprodIsoProd _ _).toLinearEquiv.trans ((contractibleHomologyZeroEquiv (TopCat.of A)).prodCongr (contractibleHomologyZeroEquiv (TopCat.of B)))
  let x : puncturedSpace E := Classical.arbitrary _
  have e₃ : rationalHomology X 0 ≃ₗ[ℚ] ℚ := puncturedProductHomologyZeroEquiv E ⟨x.1,x.2⟩
  have : Module.Finite ℚ (rationalHomology (TopCat.of (A∩B : Set X)) 0) := Module.Finite.of_injective e₁.toLinearMap e₁.injective
  have : Module.Finite ℚ (rationalHomology (TopCat.of A) 0 ⊞ rationalHomology (TopCat.of B) 0 : ModuleCat ℚ) := Module.Finite.of_injective e₂.toLinearMap e₂.injective
  have hf : Mono f := (mayerVietorisHomologyExactThird (X := X) A B hA hB hc 0).mono_g ((puncturedCoverHomologySumZero E 0).eq_of_src _ _)
  have hh : Epi h := mayerVietorisSecond_zero_epi (X := X) A B hA hB hc
  have hfg : f ≫ g = 0 := mayerVietorisConnecting_first_zero (X := X) A B hA hB hc 0
  have hgh : g ≫ h = 0 := mayerVietorisFirst_second_zero (X := X) A B hA hB hc 0
  have h₁ : Module.finrank ℚ (rationalHomology (TopCat.of (A∩B : Set X)) 0) = 1 := e₁.finrank_eq.trans (Module.finrank_self ℚ)
  have h₂ : Module.finrank ℚ (rationalHomology (TopCat.of A) 0 ⊞ rationalHomology (TopCat.of B) 0 : ModuleCat ℚ) = 2 := by
    rw [e₂.finrank_eq,Module.finrank_prod]
    simp
  have h₃ : Module.finrank ℚ (rationalHomology X 0) = 1 := e₃.finrank_eq.trans (Module.finrank_self ℚ)
  have hrank := exactFour_finrank_relation f g h hf hh hfg hgh (mayerVietorisHomologyExactFirst (X := X) A B hA hB hc 0)
    (mayerVietorisHomologyExactSecond (X := X) A B hA hB hc 0)
  change Module.finrank ℚ (rationalHomology X 1) + _ = _ + _ at hrank
  rw [h₁,h₂,h₃] at hrank
  have hfin : Module.finrank ℚ (rationalHomology X 1) = 0 := by omega
  have : Module.Finite ℚ (rationalHomology X 1) := Module.Finite.of_injective f.hom ((ModuleCat.mono_iff_injective f).mp hf)
  exact ModuleCat.isZero_iff_subsingleton.mpr (Module.finrank_zero_iff.mp hfin)

end Novikov
