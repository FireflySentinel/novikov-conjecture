module

public import Novikov.MayerVietorisTransition

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex ShortComplex
open scoped Classical

namespace Novikov

universe u

variable {A B C D : ChainComplex (ModuleCat.{u} ℚ) ℕ}

def chainProductFst (A B : ChainComplex (ModuleCat.{u} ℚ) ℕ) : chainProduct A B ⟶ A :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (LinearMap.fst ℚ (A.X n) (B.X n))) (by
    intro n
    rw [chainProduct_d]
    rfl)

def chainProductSnd (A B : ChainComplex (ModuleCat.{u} ℚ) ℕ) : chainProduct A B ⟶ B :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (LinearMap.snd ℚ (A.X n) (B.X n))) (by
    intro n
    rw [chainProduct_d]
    rfl)

def chainProductInl (A B : ChainComplex (ModuleCat.{u} ℚ) ℕ) : A ⟶ chainProduct A B :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (LinearMap.inl ℚ (A.X n) (B.X n))) (by
    intro n
    rw [chainProduct_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change (A.d (n+1) n a, B.d (n+1) n 0) = (A.d (n+1) n a, 0)
    rw [map_zero])

def chainProductInr (A B : ChainComplex (ModuleCat.{u} ℚ) ℕ) : B ⟶ chainProduct A B :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (LinearMap.inr ℚ (A.X n) (B.X n))) (by
    intro n
    rw [chainProduct_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro b
    change (A.d (n+1) n 0, B.d (n+1) n b) = (0, B.d (n+1) n b)
    rw [map_zero])

lemma chainProductInl_fst (A B : ChainComplex (ModuleCat.{u} ℚ) ℕ) : chainProductInl A B ≫ chainProductFst A B = 𝟙 _ := by
  ext n : 1
  rfl

lemma chainProductInl_snd (A B : ChainComplex (ModuleCat.{u} ℚ) ℕ) : chainProductInl A B ≫ chainProductSnd A B = 0 := by
  ext n : 1
  rfl

lemma chainProductInr_fst (A B : ChainComplex (ModuleCat.{u} ℚ) ℕ) : chainProductInr A B ≫ chainProductFst A B = 0 := by
  ext n : 1
  rfl

lemma chainProductInr_snd (A B : ChainComplex (ModuleCat.{u} ℚ) ℕ) : chainProductInr A B ≫ chainProductSnd A B = 𝟙 _ := by
  ext n : 1
  rfl

lemma chainProduct_total (A B : ChainComplex (ModuleCat.{u} ℚ) ℕ) :
    chainProductFst A B ≫ chainProductInl A B + chainProductSnd A B ≫ chainProductInr A B = 𝟙 _ := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro c
  change (c.1,0)+(0,c.2) = c
  exact Prod.ext (add_zero _) (zero_add _)

lemma chainProductFst_natural (f : A ⟶ C) (g : B ⟶ D) : chainProductMap f g ≫ chainProductFst C D = chainProductFst A B ≫ f := by
  ext n : 1
  rfl

lemma chainProductSnd_natural (f : A ⟶ C) (g : B ⟶ D) : chainProductMap f g ≫ chainProductSnd C D = chainProductSnd A B ≫ g := by
  ext n : 1
  rfl

lemma chainProductInl_natural (f : A ⟶ C) (g : B ⟶ D) : chainProductInl A B ≫ chainProductMap f g = f ≫ chainProductInl C D := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change (f.f n a,g.f n 0) = (f.f n a,0)
  rw [map_zero]

lemma chainProductInr_natural (f : A ⟶ C) (g : B ⟶ D) : chainProductInr A B ≫ chainProductMap f g = g ≫ chainProductInr C D := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro b
  change (f.f n 0,g.f n b) = (0,g.f n b)
  rw [map_zero]

lemma dualRationalChainMap_zero (A B : ChainComplex (ModuleCat.{u} ℚ) ℕ) : dualRationalChainMap (0 : A ⟶ B) = 0 := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro a
  change φ 0 = 0
  exact map_zero _

lemma dualRationalChainMap_add (f g : A ⟶ B) : dualRationalChainMap (f + g) = dualRationalChainMap f + dualRationalChainMap g := by
  ext n : 1
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro a
  change φ (f.f n a + g.f n a) = φ (f.f n a) + φ (g.f n a)
  exact map_add _ _ _

set_option backward.isDefEq.respectTransparency false in
def dualChainProductHomologyEquiv (A B : ChainComplex (ModuleCat.{u} ℚ) ℕ) (n : ℕ) :
    (dualRationalChainComplex (chainProduct A B)).homology n ≃ₗ[ℚ] (dualRationalChainComplex A).homology n × (dualRationalChainComplex B).homology n :=
  LinearEquiv.ofLinearMap ((HomologicalComplex.homologyMap (dualRationalChainMap (chainProductInl A B)) n).hom.prod
      (HomologicalComplex.homologyMap (dualRationalChainMap (chainProductInr A B)) n).hom)
    ((HomologicalComplex.homologyMap (dualRationalChainMap (chainProductFst A B)) n).hom.coprod
      (HomologicalComplex.homologyMap (dualRationalChainMap (chainProductSnd A B)) n).hom)
    (by
      apply LinearMap.ext
      rintro ⟨a,b⟩
      apply Prod.ext
      · change HomologicalComplex.homologyMap (dualRationalChainMap (chainProductInl A B)) n
          (HomologicalComplex.homologyMap (dualRationalChainMap (chainProductFst A B)) n a +
            HomologicalComplex.homologyMap (dualRationalChainMap (chainProductSnd A B)) n b) = a
        rw [map_add,←CategoryTheory.comp_apply,←CategoryTheory.comp_apply,←HomologicalComplex.homologyMap_comp,←HomologicalComplex.homologyMap_comp,
          ←dualRationalChainMap_comp,←dualRationalChainMap_comp,chainProductInl_fst,chainProductInl_snd,dualRationalChainMap_id,dualRationalChainMap_zero,
          HomologicalComplex.homologyMap_id,HomologicalComplex.homologyMap_zero,ModuleCat.id_apply]
        exact add_zero _
      · change HomologicalComplex.homologyMap (dualRationalChainMap (chainProductInr A B)) n
          (HomologicalComplex.homologyMap (dualRationalChainMap (chainProductFst A B)) n a +
            HomologicalComplex.homologyMap (dualRationalChainMap (chainProductSnd A B)) n b) = b
        rw [map_add,←CategoryTheory.comp_apply,←CategoryTheory.comp_apply,←HomologicalComplex.homologyMap_comp,←HomologicalComplex.homologyMap_comp,
          ←dualRationalChainMap_comp,←dualRationalChainMap_comp,chainProductInr_fst,chainProductInr_snd,dualRationalChainMap_id,dualRationalChainMap_zero,
          HomologicalComplex.homologyMap_id,HomologicalComplex.homologyMap_zero,ModuleCat.id_apply]
        exact zero_add _)
    (by
      apply LinearMap.ext
      intro c
      change HomologicalComplex.homologyMap (dualRationalChainMap (chainProductFst A B)) n (HomologicalComplex.homologyMap (dualRationalChainMap (chainProductInl A B)) n c) +
        HomologicalComplex.homologyMap (dualRationalChainMap (chainProductSnd A B)) n (HomologicalComplex.homologyMap (dualRationalChainMap (chainProductInr A B)) n c) = c
      rw [←CategoryTheory.comp_apply,←CategoryTheory.comp_apply,←HomologicalComplex.homologyMap_comp,←HomologicalComplex.homologyMap_comp,
        ←dualRationalChainMap_comp,←dualRationalChainMap_comp,←LinearMap.add_apply,←ModuleCat.hom_add,←HomologicalComplex.homologyMap_add,
        ←dualRationalChainMap_add,chainProduct_total,dualRationalChainMap_id,HomologicalComplex.homologyMap_id,ModuleCat.id_apply])

set_option backward.isDefEq.respectTransparency false in
theorem dualChainProductHomologyEquiv_natural (f : A ⟶ C) (g : B ⟶ D) (n : ℕ) (a : (dualRationalChainComplex (chainProduct C D)).homology n) :
    dualChainProductHomologyEquiv A B n (HomologicalComplex.homologyMap (dualRationalChainMap (chainProductMap f g)) n a) =
      (HomologicalComplex.homologyMap (dualRationalChainMap f) n ((dualChainProductHomologyEquiv C D n a).1),
        HomologicalComplex.homologyMap (dualRationalChainMap g) n ((dualChainProductHomologyEquiv C D n a).2)) := by
  apply Prod.ext
  · change HomologicalComplex.homologyMap (dualRationalChainMap (chainProductInl A B)) n
      (HomologicalComplex.homologyMap (dualRationalChainMap (chainProductMap f g)) n a) =
        HomologicalComplex.homologyMap (dualRationalChainMap f) n (HomologicalComplex.homologyMap (dualRationalChainMap (chainProductInl C D)) n a)
    rw [←CategoryTheory.comp_apply,←CategoryTheory.comp_apply,←HomologicalComplex.homologyMap_comp,←HomologicalComplex.homologyMap_comp,
      ←dualRationalChainMap_comp,←dualRationalChainMap_comp,chainProductInl_natural]
  · change HomologicalComplex.homologyMap (dualRationalChainMap (chainProductInr A B)) n
      (HomologicalComplex.homologyMap (dualRationalChainMap (chainProductMap f g)) n a) =
        HomologicalComplex.homologyMap (dualRationalChainMap g) n (HomologicalComplex.homologyMap (dualRationalChainMap (chainProductInr C D)) n a)
    rw [←CategoryTheory.comp_apply,←CategoryTheory.comp_apply,←HomologicalComplex.homologyMap_comp,←HomologicalComplex.homologyMap_comp,
      ←dualRationalChainMap_comp,←dualRationalChainMap_comp,chainProductInr_natural]

end Novikov
