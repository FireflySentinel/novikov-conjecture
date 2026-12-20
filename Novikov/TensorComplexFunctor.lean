module

public import Novikov.TensorComplexTotal
public import Novikov.ChainHomotopySuccessors

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex TensorProduct
open scoped Classical TensorProduct

namespace Novikov

universe u

variable {C D C' D' C'' D'' : ChainComplex (ModuleCat.{u} ℚ) ℕ}

def tensorComplexDegreeMap (f : C ⟶ C') (g : D ⟶ D') (p q : ℕ) : tensorComplexDegree C D p q →ₗ[ℚ] tensorComplexDegree C' D' p q :=
  TensorProduct.map (f.f p).hom (g.f q).hom

def tensorComplexTotalMap (f : C ⟶ C') (g : D ⟶ D') (n : ℕ) : tensorComplexTotal C D n →ₗ[ℚ] tensorComplexTotal C' D' n where
  toFun z p q h := tensorComplexDegreeMap f g p q (z p q h)
  map_add' _ _ := by funext p q h; exact map_add _ _ _
  map_smul' r z := by funext p q h; exact map_smul (tensorComplexDegreeMap f g p q) r (z p q h)

lemma tensorComplexDegreeMap_leftBoundary (f : C ⟶ C') (g : D ⟶ D') (p q : ℕ) (z : tensorComplexDegree C D (p+1) q) :
    tensorComplexDegreeMap f g p q (tensorComplexLeftBoundary C D p q z) = tensorComplexLeftBoundary C' D' p q (tensorComplexDegreeMap f g (p+1) q z) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp [ha,hb]
  | tmul x y =>
    change f.f p (C.d (p+1) p x) ⊗ₜ[ℚ] g.f q y = C'.d (p+1) p (f.f (p+1) x) ⊗ₜ[ℚ] g.f q y
    rw [←CategoryTheory.comp_apply,←f.comm,CategoryTheory.comp_apply]

lemma tensorComplexDegreeMap_rightBoundary (f : C ⟶ C') (g : D ⟶ D') (p q : ℕ) (z : tensorComplexDegree C D p (q+1)) :
    tensorComplexDegreeMap f g p q (tensorComplexRightBoundary C D p q z) = tensorComplexRightBoundary C' D' p q (tensorComplexDegreeMap f g p (q+1) z) := by
  induction z using TensorProduct.inductionOn with
  | add a b ha hb => simp [ha,hb]
  | tmul x y =>
    change f.f p x ⊗ₜ[ℚ] g.f q (D.d (q+1) q y) = f.f p x ⊗ₜ[ℚ] D'.d (q+1) q (g.f (q+1) y)
    rw [←CategoryTheory.comp_apply,←g.comm,CategoryTheory.comp_apply]

lemma tensorComplexTotalMap_boundary (f : C ⟶ C') (g : D ⟶ D') (n : ℕ) (z : tensorComplexTotal C D (n+1)) :
    tensorComplexTotalMap f g n (tensorComplexTotalBoundary C D n z) = tensorComplexTotalBoundary C' D' n (tensorComplexTotalMap f g (n+1) z) := by
  funext p q h
  change tensorComplexDegreeMap f g p q (tensorComplexLeftBoundary C D p q (z (p+1) q ⟨by have := h.down; omega⟩) +
    (-1 : ℚ)^p • tensorComplexRightBoundary C D p q (z p (q+1) ⟨by have := h.down; omega⟩)) = _
  rw [map_add,map_smul,tensorComplexDegreeMap_leftBoundary,tensorComplexDegreeMap_rightBoundary]
  rfl

def tensorComplexMap (f : C ⟶ C') (g : D ⟶ D') : tensorComplex C D ⟶ tensorComplex C' D' :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (tensorComplexTotalMap f g n)) (by
    intro n
    rw [tensorComplex_d,tensorComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    exact fun z => (tensorComplexTotalMap_boundary f g n z).symm)

lemma tensorComplexTotalMap_comp (f : C ⟶ C') (g : D ⟶ D') (f' : C' ⟶ C'') (g' : D' ⟶ D'') (n : ℕ) (z : tensorComplexTotal C D n) :
    tensorComplexTotalMap (f ≫ f') (g ≫ g') n z = tensorComplexTotalMap f' g' n (tensorComplexTotalMap f g n z) := by
  funext p q h
  change tensorComplexDegreeMap (f ≫ f') (g ≫ g') p q (z p q h) = tensorComplexDegreeMap f' g' p q (tensorComplexDegreeMap f g p q (z p q h))
  induction z p q h using TensorProduct.inductionOn with
  | add a b ha hb => simp [ha,hb]
  | tmul x y => rfl

lemma tensorComplexTotalMap_id (C D : ChainComplex (ModuleCat.{u} ℚ) ℕ) (n : ℕ) (z : tensorComplexTotal C D n) :
    tensorComplexTotalMap (𝟙 C) (𝟙 D) n z = z := by
  funext p q h
  change tensorComplexDegreeMap (𝟙 C) (𝟙 D) p q (z p q h) = _
  induction z p q h using TensorProduct.inductionOn with
  | add a b ha hb => simp [ha,hb]
  | tmul x y => rfl

lemma tensorComplexMap_comp (f : C ⟶ C') (g : D ⟶ D') (f' : C' ⟶ C'') (g' : D' ⟶ D'') :
    tensorComplexMap (f ≫ f') (g ≫ g') = tensorComplexMap f g ≫ tensorComplexMap f' g' := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact tensorComplexTotalMap_comp f g f' g' n

lemma tensorComplexMap_id (C D : ChainComplex (ModuleCat.{u} ℚ) ℕ) : tensorComplexMap (𝟙 C) (𝟙 D) = 𝟙 (tensorComplex C D) := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  exact tensorComplexTotalMap_id C D n

variable (C D)

abbrev chainHomologyAsComplex : ChainComplex (ModuleCat.{u} ℚ) ℕ := ChainComplex.of (fun n => C.homology n) (fun _ => 0) (by simp)

@[simp] lemma chainHomologyAsComplex_d (n : ℕ) : (chainHomologyAsComplex C).d (n+1) n = 0 := by simp [chainHomologyAsComplex]

def chainProjectionToHomology : C ⟶ chainHomologyAsComplex C :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (chainSplitProjection C n)) (by
    intro n
    rw [chainHomologyAsComplex_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change 0 = chainSplitProjection C n (C.d (n+1) n x)
    exact (chainSplitProjection_boundary C n x).symm)

set_option backward.isDefEq.respectTransparency false in
def chainInclusionFromHomology : chainHomologyAsComplex C ⟶ C :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (chainSplitInclusion C n)) (by
    intro n
    rw [chainHomologyAsComplex_d,zero_comp]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change C.d (n+1) n (chainSplitInclusion C (n+1) x) = 0
    exact chainSplitInclusion_boundary C n x)

lemma chainInclusion_projection : chainInclusionFromHomology C ≫ chainProjectionToHomology C = 𝟙 (chainHomologyAsComplex C) := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  change chainSplitProjection C n (chainSplitInclusion C n x) = x
  exact chainSplitProjection_inclusion C n x

abbrev chainProjectionEnd : C ⟶ C := chainProjectionToHomology C ≫ chainInclusionFromHomology C

lemma chainProjectionEnd_apply (n : ℕ) (x : C.X n) : (chainProjectionEnd C).f n x = chainSplitInclusion C n (chainSplitProjection C n x) := rfl

lemma chainProjectionEnd_boundary (n : ℕ) (x : C.X (n+1)) : (chainProjectionEnd C).f n (C.d (n+1) n x) = 0 := by
  rw [chainProjectionEnd_apply,chainSplitProjection_boundary,map_zero]

lemma boundary_chainProjectionEnd (n : ℕ) (x : C.X (n+1)) : C.d (n+1) n ((chainProjectionEnd C).f (n+1) x) = 0 := by
  rw [chainProjectionEnd_apply,chainSplitInclusion_boundary]

def chainProjectionEnd_homotopy : Homotopy (𝟙 C) (chainProjectionEnd C) :=
  chainHomotopyFromSuccessors _ _ (fun n => ModuleCat.ofHom (chainSplitHomotopy C n))
    (chainSplitHomotopy_contract_zero C) (chainSplitHomotopy_contract_succ C)

end Novikov
