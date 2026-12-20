module

public import Novikov.TensorComplexHomotopy

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Classical TensorProduct

namespace Novikov

universe u

variable (C D : ChainComplex (ModuleCat.{u} ℚ) ℕ)

def tensorKunnethHomotopyEquiv : HomotopyEquiv (tensorComplex C D) (tensorComplex (chainHomologyAsComplex C) (chainHomologyAsComplex D)) where
  hom := tensorComplexMap (chainProjectionToHomology C) (chainProjectionToHomology D)
  inv := tensorComplexMap (chainInclusionFromHomology C) (chainInclusionFromHomology D)
  homotopyHomInvId := by
    rw [←tensorComplexMap_comp]
    have h := (tensorLeftProjectionHomotopy C D).comp (tensorRightProjectionHomotopy C D)
    rw [Category.id_comp,←tensorComplexMap_comp,Category.comp_id,Category.id_comp] at h
    exact h.symm
  homotopyInvHomId := Homotopy.ofEq (by rw [←tensorComplexMap_comp,chainInclusion_projection,chainInclusion_projection,tensorComplexMap_id])

lemma tensorHomologyComplex_boundary (n : ℕ) : tensorComplexTotalBoundary (chainHomologyAsComplex C) (chainHomologyAsComplex D) n = 0 := by
  apply LinearMap.ext
  intro z
  funext p q h
  change tensorComplexLeftBoundary (chainHomologyAsComplex C) (chainHomologyAsComplex D) p q (z (p+1) q ⟨by have := h.down; omega⟩) +
      (-1 : ℚ)^p • tensorComplexRightBoundary (chainHomologyAsComplex C) (chainHomologyAsComplex D) p q (z p (q+1) ⟨by have := h.down; omega⟩) = 0
  have hl (w : tensorComplexDegree (chainHomologyAsComplex C) (chainHomologyAsComplex D) (p+1) q) :
      tensorComplexLeftBoundary (chainHomologyAsComplex C) (chainHomologyAsComplex D) p q w = 0 := by
    induction w using TensorProduct.inductionOn with
    | add a b ha hb => simp [ha,hb]
    | tmul x y =>
      change ((chainHomologyAsComplex C).d (p+1) p x) ⊗ₜ[ℚ] y = 0
      rw [chainHomologyAsComplex_d]
      simp
  have hr (w : tensorComplexDegree (chainHomologyAsComplex C) (chainHomologyAsComplex D) p (q+1)) :
      tensorComplexRightBoundary (chainHomologyAsComplex C) (chainHomologyAsComplex D) p q w = 0 := by
    induction w using TensorProduct.inductionOn with
    | add a b ha hb => simp [ha,hb]
    | tmul x y =>
      change x ⊗ₜ[ℚ] ((chainHomologyAsComplex D).d (q+1) q y) = 0
      rw [chainHomologyAsComplex_d]
      simp
  rw [hl,hr,smul_zero,add_zero]

lemma tensorHomologyComplex_d_zero (i j : ℕ) : (tensorComplex (chainHomologyAsComplex C) (chainHomologyAsComplex D)).d i j = 0 := by
  by_cases hij : (ComplexShape.down ℕ).Rel i j
  · have hi : i=j+1 := hij.symm
    subst i
    rw [tensorComplex_d,tensorHomologyComplex_boundary]
    rfl
  · exact (tensorComplex (chainHomologyAsComplex C) (chainHomologyAsComplex D)).shape _ _ hij

variable {C} (hC : ∀ i j, C.d i j = 0)

def zeroDifferentialCycle (n : ℕ) : C.X n →ₗ[ℚ] chainCycleSubmodule C n := LinearMap.id.codRestrict _ (fun x => by
  apply LinearMap.mem_ker.mpr
  change C.d n (n-1) x = 0
  rw [hC]
  rfl)

def zeroDifferentialChainClass (n : ℕ) : C.X n →ₗ[ℚ] C.homology n := (chainClass C n).comp (zeroDifferentialCycle hC n)

theorem zeroDifferentialChainClass_bijective (n : ℕ) : Function.Bijective (zeroDifferentialChainClass hC n) := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    change chainClass C n (zeroDifferentialCycle hC n x) = 0 at hx
    obtain ⟨y,hy⟩ := (chainClass_zero_iff_boundary C n _).mp hx
    change C.d (n+1) n y = x at hy
    rw [hC] at hy
    exact hy.symm
  · intro x
    obtain ⟨z,rfl⟩ := chainClass_surjective C n x
    refine ⟨z.1,?_⟩
    change chainClass C n (zeroDifferentialCycle hC n z.1) = chainClass C n z
    congr 1

def zeroDifferentialChainClassEquiv (n : ℕ) : C.X n ≃ₗ[ℚ] C.homology n := LinearEquiv.ofBijective (zeroDifferentialChainClass hC n) (zeroDifferentialChainClass_bijective hC n)

variable (C)

def tensorKunnethEquiv (n : ℕ) : (tensorComplex C D).homology n ≃ₗ[ℚ] tensorComplexTotal (chainHomologyAsComplex C) (chainHomologyAsComplex D) n :=
  ((tensorKunnethHomotopyEquiv C D).toHomologyIso n).toLinearEquiv.trans (zeroDifferentialChainClassEquiv (tensorHomologyComplex_d_zero C D) n).symm

set_option backward.isDefEq.respectTransparency false in
theorem tensorKunnethEquiv_on_class (n : ℕ) (z : LinearMap.ker (chainDegreeShortComplex (tensorComplex C D) n).g.hom) :
    tensorKunnethEquiv C D n (chainClass (tensorComplex C D) n z) = tensorComplexTotalMap (chainProjectionToHomology C) (chainProjectionToHomology D) n z.1 := by
  let K := tensorComplex (chainHomologyAsComplex C) (chainHomologyAsComplex D)
  let f : tensorComplex C D ⟶ K := (tensorKunnethHomotopyEquiv C D).hom
  let e := zeroDifferentialChainClassEquiv (tensorHomologyComplex_d_zero C D) n
  change e.symm (HomologicalComplex.homologyMap f n (chainClass (tensorComplex C D) n z)) = f.f n z.1
  rw [chainClass_natural]
  apply e.injective
  rw [LinearEquiv.apply_symm_apply]
  change chainClass K n (shortComplexCycleMap ((shortComplexFunctor' _ _ (n+1) n (n-1)).map f) z) =
    chainClass K n (zeroDifferentialCycle (tensorHomologyComplex_d_zero C D) n (f.f n z.1))
  congr 1

end Novikov
