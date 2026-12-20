module

public import Novikov.RelativeCohomologyMayerVietoris

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical Simplicial Topology

namespace Novikov

universe u

variable {C : ChainComplex (ModuleCat.{u} ℚ) ℕ}

def chainProductMap {A B D E : ChainComplex (ModuleCat.{u} ℚ) ℕ} (f : A ⟶ D) (g : B ⟶ E) : chainProduct A B ⟶ chainProduct D E :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom ((f.f n).hom.prodMap (g.f n).hom)) (by
    intro n
    rw [chainProduct_d,chainProduct_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    exact Prod.ext (ConcreteCategory.congr_hom (f.comm (n+1) n) c.1) (ConcreteCategory.congr_hom (g.comm (n+1) n) c.2))

set_option backward.isDefEq.respectTransparency false in
def ChainSubmodule.quotientMayerVietorisMap (P Q P' Q' : ChainSubmodule C) (hP : ∀ n, P.degree n ≤ P'.degree n)
    (hQ : ∀ n, Q.degree n ≤ Q'.degree n) : P.quotientMayerVietoris Q ⟶ P'.quotientMayerVietoris Q' where
  τ₁ := (P.inf Q).quotientMap (P'.inf Q') (fun n => inf_le_inf (hP n) (hQ n))
  τ₂ := chainProductMap (P.quotientMap P' hP) (Q.quotientMap Q' hQ)
  τ₃ := (P.sup Q).quotientMap (P'.sup Q') (fun n => sup_le_sup (hP n) (hQ n))
  comm₁₂ := by
    ext n : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨c,rfl⟩ := Submodule.Quotient.mk_surjective ((P.inf Q).degree n) z
    rfl
  comm₂₃ := by
    ext n : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change (C.X n ⧸ P.degree n) × (C.X n ⧸ Q.degree n) at z
    obtain ⟨a,ha⟩ := Submodule.Quotient.mk_surjective (P.degree n) z.1
    obtain ⟨b,hb⟩ := Submodule.Quotient.mk_surjective (Q.degree n) z.2
    rw [show z = (Submodule.Quotient.mk a,Submodule.Quotient.mk b) from Prod.ext ha.symm hb.symm]
    change (Submodule.Quotient.mk a + -Submodule.Quotient.mk b : C.X n ⧸ (P'.sup Q').degree n) =
      ((P.sup Q).quotientMap (P'.sup Q') (fun k => sup_le_sup (hP k) (hQ k))).f n
        (Submodule.Quotient.mk a + -Submodule.Quotient.mk b)
    rw [map_add,map_neg]
    rfl

set_option backward.isDefEq.respectTransparency false in
lemma dualRationalChainMap_comp {D E : ChainComplex (ModuleCat.{u} ℚ) ℕ} (f : C ⟶ D) (g : D ⟶ E) :
    dualRationalChainMap (f ≫ g) = dualRationalChainMap g ≫ dualRationalChainMap f := by
  ext n : 1
  rfl

set_option backward.isDefEq.respectTransparency false in
def dualRationalShortComplexMap {S T : ShortComplex (ChainComplex (ModuleCat.{u} ℚ) ℕ)} (f : S ⟶ T) :
    dualRationalShortComplex T ⟶ dualRationalShortComplex S where
  τ₁ := dualRationalChainMap f.τ₃
  τ₂ := dualRationalChainMap f.τ₂
  τ₃ := dualRationalChainMap f.τ₁
  comm₁₂ := by
    change dualRationalChainMap f.τ₃ ≫ dualRationalChainMap S.g = dualRationalChainMap T.g ≫ dualRationalChainMap f.τ₂
    rw [←dualRationalChainMap_comp,←dualRationalChainMap_comp,f.comm₂₃]
  comm₂₃ := by
    change dualRationalChainMap f.τ₂ ≫ dualRationalChainMap S.f = dualRationalChainMap T.f ≫ dualRationalChainMap f.τ₁
    rw [←dualRationalChainMap_comp,←dualRationalChainMap_comp,f.comm₁₂]

variable {X : TopCat.{u}}

lemma singularChainSubmodule_mono {A B : Set X} (h : A ⊆ B) (n : ℕ) : (singularChainSubmodule A).degree n ≤ (singularChainSubmodule B).degree n := by
  intro c hc
  exact (Finsupp.mem_supported ℚ c).mpr (fun s hs => ((Finsupp.mem_supported ℚ c).mp hc hs).trans h)

def relativeMayerVietorisTransition {A B A' B' : Set X} (hA : A ⊆ A') (hB : B ⊆ B') :
    relativeCohomologyMayerVietorisShortComplex A' B' ⟶ relativeCohomologyMayerVietorisShortComplex A B :=
  dualRationalShortComplexMap (ChainSubmodule.quotientMayerVietorisMap (singularChainSubmodule A) (singularChainSubmodule B)
    (singularChainSubmodule A') (singularChainSubmodule B') (singularChainSubmodule_mono hA) (singularChainSubmodule_mono hB))

set_option backward.isDefEq.respectTransparency false in
theorem relativeMayerVietorisConnecting_natural {A B A' B' : Set X} (hA : A ⊆ A') (hB : B ⊆ B') (n : ℕ) :
    (relativeCohomologyMayerVietorisShortExact A' B').δ n (n+1) (by simp) ≫
        HomologicalComplex.homologyMap (relativeMayerVietorisTransition hA hB).τ₁ (n+1) =
      HomologicalComplex.homologyMap (relativeMayerVietorisTransition hA hB).τ₃ n ≫
        (relativeCohomologyMayerVietorisShortExact A B).δ n (n+1) (by simp) :=
  HomologicalComplex.HomologySequence.δ_naturality (relativeMayerVietorisTransition hA hB)
    (relativeCohomologyMayerVietorisShortExact A' B') (relativeCohomologyMayerVietorisShortExact A B) n (n+1) (by simp)

set_option backward.isDefEq.respectTransparency false in
lemma ChainSubmodule.quotientMap_identity (P : ChainSubmodule C) : P.quotientMap P (fun _ => le_rfl) = 𝟙 _ := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective (P.degree n) z
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma ChainSubmodule.quotientMap_trans (P Q R : ChainSubmodule C)
    (h₁ : ∀ n, P.degree n ≤ Q.degree n) (h₂ : ∀ n, Q.degree n ≤ R.degree n) :
    P.quotientMap Q h₁ ≫ Q.quotientMap R h₂ = P.quotientMap R (fun n => (h₁ n).trans (h₂ n)) := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  obtain ⟨a,rfl⟩ := Submodule.Quotient.mk_surjective (P.degree n) z
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma chainProductMap_id (A B : ChainComplex (ModuleCat.{u} ℚ) ℕ) : chainProductMap (𝟙 A) (𝟙 B) = 𝟙 _ := by
  ext n : 1
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma chainProductMap_comp {A B C D E F : ChainComplex (ModuleCat.{u} ℚ) ℕ} (f : A ⟶ C) (g : B ⟶ D) (a : C ⟶ E) (b : D ⟶ F) :
    chainProductMap f g ≫ chainProductMap a b = chainProductMap (f ≫ a) (g ≫ b) := by
  ext n : 1
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma dualRationalChainMap_id (C : ChainComplex (ModuleCat.{u} ℚ) ℕ) : dualRationalChainMap (𝟙 C) = 𝟙 _ := by
  ext n : 1
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma ChainSubmodule.quotientMayerVietorisMap_id (P Q : ChainSubmodule C) :
    P.quotientMayerVietorisMap Q P Q (fun _ => le_rfl) (fun _ => le_rfl) = 𝟙 _ := by
  ext : 1
  · apply quotientMap_identity
  · change chainProductMap (P.quotientMap P _) (Q.quotientMap Q _) = 𝟙 _
    rw [quotientMap_identity,quotientMap_identity,chainProductMap_id]
  · apply quotientMap_identity

set_option backward.isDefEq.respectTransparency false in
lemma ChainSubmodule.quotientMayerVietorisMap_comp (P Q P' Q' P'' Q'' : ChainSubmodule C)
    (h₁ : ∀ n, P.degree n ≤ P'.degree n) (k₁ : ∀ n, Q.degree n ≤ Q'.degree n)
    (h₂ : ∀ n, P'.degree n ≤ P''.degree n) (k₂ : ∀ n, Q'.degree n ≤ Q''.degree n) :
    P.quotientMayerVietorisMap Q P' Q' h₁ k₁ ≫ P'.quotientMayerVietorisMap Q' P'' Q'' h₂ k₂ =
      P.quotientMayerVietorisMap Q P'' Q'' (fun n => (h₁ n).trans (h₂ n)) (fun n => (k₁ n).trans (k₂ n)) := by
  ext : 1
  · apply quotientMap_trans
  · change chainProductMap (P.quotientMap P' h₁) (Q.quotientMap Q' k₁) ≫ chainProductMap (P'.quotientMap P'' h₂) (Q'.quotientMap Q'' k₂) = _
    rw [chainProductMap_comp,quotientMap_trans,quotientMap_trans]
    rfl
  · apply quotientMap_trans

set_option backward.isDefEq.respectTransparency false in
lemma dualRationalShortComplexMap_id (S : ShortComplex (ChainComplex (ModuleCat.{u} ℚ) ℕ)) : dualRationalShortComplexMap (𝟙 S) = 𝟙 _ := by
  ext : 1 <;> apply dualRationalChainMap_id

set_option backward.isDefEq.respectTransparency false in
lemma dualRationalShortComplexMap_comp {S T U : ShortComplex (ChainComplex (ModuleCat.{u} ℚ) ℕ)} (f : S ⟶ T) (g : T ⟶ U) :
    dualRationalShortComplexMap g ≫ dualRationalShortComplexMap f = dualRationalShortComplexMap (f ≫ g) := by
  ext : 1 <;> exact (dualRationalChainMap_comp _ _).symm

set_option backward.isDefEq.respectTransparency false in
lemma relativeMayerVietorisTransition_id (A B : Set X) : relativeMayerVietorisTransition (A := A) (B := B) Set.Subset.rfl Set.Subset.rfl = 𝟙 _ := by
  unfold relativeMayerVietorisTransition
  rw [ChainSubmodule.quotientMayerVietorisMap_id,dualRationalShortComplexMap_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma relativeMayerVietorisTransition_comp {A B A' B' A'' B'' : Set X} (h₁ : A ⊆ A') (k₁ : B ⊆ B') (h₂ : A' ⊆ A'') (k₂ : B' ⊆ B'') :
    relativeMayerVietorisTransition h₂ k₂ ≫ relativeMayerVietorisTransition h₁ k₁ = relativeMayerVietorisTransition (h₁.trans h₂) (k₁.trans k₂) := by
  unfold relativeMayerVietorisTransition
  rw [dualRationalShortComplexMap_comp,ChainSubmodule.quotientMayerVietorisMap_comp]

end Novikov
