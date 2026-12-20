module

public import Novikov.DirectedModuleFunctor

@[expose] public section

noncomputable section

open CategoryTheory
open scoped Classical

namespace Novikov

universe u v

variable {ι : Type u} [Preorder ι]

def moduleFunctorProduct (F G : ι ⥤ ModuleCat.{v} ℚ) : ι ⥤ ModuleCat.{v} ℚ where
  obj i := ModuleCat.of ℚ (F.obj i × G.obj i)
  map f := ModuleCat.ofHom ((F.map f).hom.prodMap (G.map f).hom)
  map_id i := by rw [F.map_id,G.map_id]; rfl
  map_comp f g := by rw [F.map_comp,G.map_comp]; rfl

def moduleFunctorFst (F G : ι ⥤ ModuleCat.{v} ℚ) : moduleFunctorProduct F G ⟶ F where
  app i := ModuleCat.ofHom (LinearMap.fst ℚ (F.obj i) (G.obj i))
  naturality := by intros; rfl

def moduleFunctorSnd (F G : ι ⥤ ModuleCat.{v} ℚ) : moduleFunctorProduct F G ⟶ G where
  app i := ModuleCat.ofHom (LinearMap.snd ℚ (F.obj i) (G.obj i))
  naturality := by intros; rfl

def moduleFunctorInl (F G : ι ⥤ ModuleCat.{v} ℚ) : F ⟶ moduleFunctorProduct F G where
  app i := ModuleCat.ofHom (LinearMap.inl ℚ (F.obj i) (G.obj i))
  naturality := by
    intro i j f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change ((F.map f) a,0) = ((F.map f) a,(G.map f) 0)
    rw [map_zero]

def moduleFunctorInr (F G : ι ⥤ ModuleCat.{v} ℚ) : G ⟶ moduleFunctorProduct F G where
  app i := ModuleCat.ofHom (LinearMap.inr ℚ (F.obj i) (G.obj i))
  naturality := by
    intro i j f
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    change (0,(G.map f) a) = ((F.map f) 0,(G.map f) a)
    rw [map_zero]

set_option backward.isDefEq.respectTransparency false in
def moduleFunctorDirectLimitProductEquiv (F G : ι ⥤ ModuleCat.{v} ℚ) :
    moduleFunctorDirectLimit (moduleFunctorProduct F G) ≃ₗ[ℚ] moduleFunctorDirectLimit F × moduleFunctorDirectLimit G :=
  LinearEquiv.ofLinearMap ((moduleFunctorDirectLimitMap (moduleFunctorFst F G)).prod (moduleFunctorDirectLimitMap (moduleFunctorSnd F G)))
    ((moduleFunctorDirectLimitMap (moduleFunctorInl F G)).coprod (moduleFunctorDirectLimitMap (moduleFunctorInr F G)))
    (by
      apply LinearMap.ext
      rintro ⟨a,b⟩
      apply Prod.ext
      · have hl : (moduleFunctorDirectLimitMap (moduleFunctorFst F G)).comp (moduleFunctorDirectLimitMap (moduleFunctorInl F G)) = LinearMap.id := by
          apply Module.DirectLimit.hom_ext
          intro i
          apply LinearMap.ext
          intro a
          simp only [LinearMap.comp_apply,moduleFunctorDirectLimitMap_of,LinearMap.id_apply]
          rfl
        have hr : (moduleFunctorDirectLimitMap (moduleFunctorFst F G)).comp (moduleFunctorDirectLimitMap (moduleFunctorInr F G)) = 0 := by
          apply Module.DirectLimit.hom_ext
          intro i
          apply LinearMap.ext
          intro a
          simp only [LinearMap.comp_apply,moduleFunctorDirectLimitMap_of,LinearMap.zero_apply]
          exact map_zero _
        change (moduleFunctorDirectLimitMap (moduleFunctorFst F G)) ((moduleFunctorDirectLimitMap (moduleFunctorInl F G)) a +
          (moduleFunctorDirectLimitMap (moduleFunctorInr F G)) b) = a
        rw [map_add,←LinearMap.comp_apply,←LinearMap.comp_apply,hl,hr,LinearMap.id_apply,LinearMap.zero_apply,add_zero]
      · have hl : (moduleFunctorDirectLimitMap (moduleFunctorSnd F G)).comp (moduleFunctorDirectLimitMap (moduleFunctorInl F G)) = 0 := by
          apply Module.DirectLimit.hom_ext
          intro i
          apply LinearMap.ext
          intro a
          simp only [LinearMap.comp_apply,moduleFunctorDirectLimitMap_of,LinearMap.zero_apply]
          exact map_zero _
        have hr : (moduleFunctorDirectLimitMap (moduleFunctorSnd F G)).comp (moduleFunctorDirectLimitMap (moduleFunctorInr F G)) = LinearMap.id := by
          apply Module.DirectLimit.hom_ext
          intro i
          apply LinearMap.ext
          intro a
          simp only [LinearMap.comp_apply,moduleFunctorDirectLimitMap_of,LinearMap.id_apply]
          rfl
        change (moduleFunctorDirectLimitMap (moduleFunctorSnd F G)) ((moduleFunctorDirectLimitMap (moduleFunctorInl F G)) a +
          (moduleFunctorDirectLimitMap (moduleFunctorInr F G)) b) = b
        rw [map_add,←LinearMap.comp_apply,←LinearMap.comp_apply,hl,hr,LinearMap.id_apply,LinearMap.zero_apply,zero_add])
    (by
      apply Module.DirectLimit.hom_ext
      intro i
      apply LinearMap.ext
      rintro ⟨a,b⟩
      simp only [LinearMap.comp_apply,LinearMap.coprod_apply,LinearMap.prod_apply,Function.prod,moduleFunctorDirectLimitMap_of,LinearMap.id_apply]
      rw [←map_add]
      congr 1
      exact Prod.ext (add_zero _) (zero_add _))

set_option backward.isDefEq.respectTransparency false in
lemma moduleFunctorDirectLimitProductEquiv_of (F G : ι ⥤ ModuleCat.{v} ℚ) (i : ι) (x : F.obj i) (y : G.obj i) :
    moduleFunctorDirectLimitProductEquiv F G (moduleFunctorDirectLimitOf (moduleFunctorProduct F G) i (x,y)) =
      (moduleFunctorDirectLimitOf F i x,moduleFunctorDirectLimitOf G i y) := by
  apply Prod.ext
  · exact moduleFunctorDirectLimitMap_of' (moduleFunctorFst F G) i (x,y)
  · exact moduleFunctorDirectLimitMap_of' (moduleFunctorSnd F G) i (x,y)

end Novikov
