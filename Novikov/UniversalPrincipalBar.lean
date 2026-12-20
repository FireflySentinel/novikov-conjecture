module

public import Novikov.TopologicalPontryagin
public import Mathlib.Algebra.Category.Grp.Basic

@[expose] public section

noncomputable section

namespace Novikov

open CategoryTheory Opposite
open scoped Simplicial MonoidalCategory

abbrev PrincipalBarSimplex (G : Type) (n : ℕ) := Fin (n+1) → G

namespace PrincipalBarSimplex

variable {G : Type} [Group G] {n : ℕ}

def arrows (p : PrincipalBarSimplex G n) : ComposableArrows (SingleObj G) n where
  obj _ := ()
  map {i j} _ := p j*(p i)⁻¹
  map_id i := mul_inv_cancel (p i)
  map_comp {i j k} _ _ := by
    change p k*(p i)⁻¹=(p k*(p j)⁻¹)*(p j*(p i)⁻¹)
    group

def ofArrows (q : ComposableArrows (SingleObj G) n) : PrincipalBarSimplex G n :=
  fun i => q.map (homOfLE (Fin.zero_le i))

theorem ofArrows_zero (q : ComposableArrows (SingleObj G) n) : ofArrows q 0=1 := by
  unfold ofArrows
  rw [show homOfLE (Fin.zero_le (0:Fin (n+1)))=𝟙 _ from Subsingleton.elim _ _,q.map_id]
  rfl

theorem arrows_ofArrows (q : ComposableArrows (SingleObj G) n) : (ofArrows q).arrows=q := by
  apply ComposableArrows.ext (fun _ => Subsingleton.elim _ _)
  intro i hi
  have h := q.map_comp (homOfLE (Fin.zero_le (⟨i,by omega⟩ : Fin (n+1))))
    (homOfLE (show (⟨i,by omega⟩ : Fin (n+1))≤⟨i+1,by omega⟩ from Fin.mk_le_mk.mpr (by omega)))
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
  change ofArrows q ⟨i+1,by omega⟩ * (ofArrows q ⟨i,by omega⟩)⁻¹ = _
  have he : ofArrows q ⟨i+1,by omega⟩ =
      (show G from q.map (homOfLE
        (show (⟨i,by omega⟩ : Fin (n+1))≤⟨i+1,by omega⟩ from Fin.mk_le_mk.mpr (by omega)))) *
        ofArrows q ⟨i,by omega⟩ := h
  rw [he,mul_inv_cancel_right]

def rightTranslate (p : PrincipalBarSimplex G n) (a : G) : PrincipalBarSimplex G n :=
  fun i => p i*a

theorem arrows_rightTranslate (p : PrincipalBarSimplex G n) (a : G) :
    (rightTranslate p a).arrows=p.arrows := by
  apply ComposableArrows.ext (F:=(rightTranslate p a).arrows) (G:=p.arrows) (fun _ => rfl)
  intro i hi
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
  change (p ⟨i+1,by omega⟩*a)*(p ⟨i,by omega⟩*a)⁻¹=p ⟨i+1,by omega⟩*(p ⟨i,by omega⟩)⁻¹
  group

theorem arrows_eq_iff (p q : PrincipalBarSimplex G n) : p.arrows=q.arrows ↔
    ∃! a : G, rightTranslate p a=q := by
  constructor
  · intro h
    refine ⟨(p 0)⁻¹*q 0,?_,?_⟩
    · funext i
      have he := congrArg (fun r : ComposableArrows (SingleObj G) n => r.map (homOfLE (Fin.zero_le i))) h
      change p i*(p 0)⁻¹=q i*(q 0)⁻¹ at he
      change p i*((p 0)⁻¹*q 0)=q i
      rw [←mul_assoc,he,inv_mul_cancel_right]
    · intro a ha
      have he := congrFun ha 0
      change p 0*a=q 0 at he
      rw [←he,inv_mul_cancel_left]
  · rintro ⟨a,rfl,_⟩
    exact (arrows_rightTranslate p a).symm

end PrincipalBarSimplex

abbrev SimplicialGroup := SimplexCategoryᵒᵖ ⥤ GrpCat.{0}

variable (M : SimplicialGroup)

def principalBarTotalSimplicialSet : SSet.{0} where
  obj n := PrincipalBarSimplex (M.obj n) n.unop.len
  map f := TypeCat.ofHom fun p i => M.map f (p (f.unop i))
  map_id n := by
    apply ConcreteCategory.hom_ext
    intro p
    funext i
    change M.map (𝟙 n) (p i)=p i
    rw [M.map_id]
    rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro p
    funext i
    change M.map (f≫g) (p (f.unop (g.unop i)))=M.map g (M.map f (p (f.unop (g.unop i))))
    rw [M.map_comp]
    rfl

def principalBarProjection : principalBarTotalSimplicialSet M ⟶ simplicialMonoidClassifyingSpace (M ⋙ forget₂ GrpCat MonCat) where
  app _ := TypeCat.ofHom PrincipalBarSimplex.arrows
  naturality n m f := by
    apply ConcreteCategory.hom_ext
    intro p
    change PrincipalBarSimplex (M.obj n) n.unop.len at p
    let F : PrincipalBarSimplex (M.obj m) m.unop.len := fun i => M.map f (p (f.unop i))
    let k : SingleObj (M.obj n) ⥤ SingleObj (M.obj m) := SingleObj.mapHom _ _ (M.map f).hom
    let G := ((k.mapComposableArrows n.unop.len).obj p.arrows).whiskerLeft (SimplexCategory.toCat.map f.unop).toFunctor
    change F.arrows=G
    refine ComposableArrows.ext (F:=F.arrows) (G:=G) (fun _ => rfl) ?_
    intro i hi
    change i<m.unop.len at hi
    simp only [eqToHom_refl,Category.id_comp,Category.comp_id]
    change M.map f (p (f.unop ⟨i+1,by omega⟩))*(M.map f (p (f.unop ⟨i,by omega⟩)))⁻¹=
      M.map f (p (f.unop ⟨i+1,by omega⟩)*(p (f.unop ⟨i,by omega⟩))⁻¹)
    change (M.map f).hom (p (f.unop ⟨i+1,by omega⟩)) * ((M.map f).hom (p (f.unop ⟨i,by omega⟩)))⁻¹ =
      (M.map f).hom (p (f.unop ⟨i+1,by omega⟩)*(p (f.unop ⟨i,by omega⟩))⁻¹)
    rw [map_mul,map_inv]

theorem principalBarProjection_surjective (n : SimplexCategoryᵒᵖ) : Function.Surjective ((principalBarProjection M).app n) := by
  intro q
  change ComposableArrows (SingleObj (M.obj n)) n.unop.len at q
  exact ⟨PrincipalBarSimplex.ofArrows q,PrincipalBarSimplex.arrows_ofArrows q⟩

theorem principalBarProjection_eq_iff (n : SimplexCategoryᵒᵖ) (p q : PrincipalBarSimplex (M.obj n) n.unop.len) :
    (principalBarProjection M).app n p=(principalBarProjection M).app n q ↔
      ∃! a : M.obj n, PrincipalBarSimplex.rightTranslate p a=q := PrincipalBarSimplex.arrows_eq_iff p q

def principalBarConstant : principalBarTotalSimplicialSet M ⟶ principalBarTotalSimplicialSet M where
  app _ := TypeCat.ofHom (fun _ _ => 1)
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro p
    funext i
    change (1:M.obj _) = M.map f 1
    exact (map_one (M.map f).hom).symm

def principalBarMix : principalBarTotalSimplicialSet M ⊗ Δ[1] ⟶ principalBarTotalSimplicialSet M where
  app n := TypeCat.ofHom fun z i => if SSet.stdSimplex.asOrderHom z.2 i=0 then z.1 i else 1
  naturality n m a := by
    apply ConcreteCategory.hom_ext
    intro z
    funext i
    change (if SSet.stdSimplex.asOrderHom z.2 (a.unop i)=0 then M.map a (z.1 (a.unop i)) else 1)=
      M.map a (if SSet.stdSimplex.asOrderHom z.2 (a.unop i)=0 then z.1 (a.unop i) else 1)
    split_ifs
    · rfl
    · exact (map_one (M.map a).hom).symm

def principalBarContraction : SSet.Homotopy (𝟙 (principalBarTotalSimplicialSet M)) (principalBarConstant M) where
  h := principalBarMix M
  h₀ := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    change (if (0:Fin 2)=0 then x i else 1)=x i
    rw [ite_eq_left rfl]
  h₁ := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    funext i
    change (if (1:Fin 2)=0 then x i else 1)=1
    rw [ite_eq_right (by decide)]
  rel := by
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact x.1.property.elim

def singularFiberGermGroup (E : Type) [TopologicalSpace E] [Zero E] : SimplicialGroup where
  obj n := GrpCat.of (FiberGerm (SimplexWeight n.unop) E)
  map f := GrpCat.ofHom (FiberGerm.changeBase (simplexWeightsMap f.unop))
  map_id n := by
    apply GrpCat.hom_ext
    change FiberGerm.changeBase (H:=E) (simplexWeightsMap (𝟙 n.unop))=
      MonoidHom.id (FiberGerm (SimplexWeight n.unop) E)
    rw [simplexWeightsMap_id,FiberGerm.changeBase_id]
  map_comp f g := by
    apply GrpCat.hom_ext
    change FiberGerm.changeBase (H:=E) (simplexWeightsMap (g.unop≫f.unop))=
      (FiberGerm.changeBase (H:=E) (simplexWeightsMap g.unop)).comp (FiberGerm.changeBase (H:=E) (simplexWeightsMap f.unop))
    rw [simplexWeightsMap_comp,FiberGerm.changeBase_comp]

def fiberGermPrincipalBarProjection (E : Type) [TopologicalSpace E] [Zero E] :
    principalBarTotalSimplicialSet (singularFiberGermGroup E) ⟶ germClassifyingSimplicialSet E :=
  principalBarProjection _

def singularTopologicalGroup (A : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] : SimplicialGroup where
  obj n := GrpCat.of C(SimplexWeight n.unop,A)
  map f := GrpCat.ofHom ((simplexWeightsMap f.unop).compMonoidHom')
  map_id n := by
    apply GrpCat.ext
    intro p
    apply ContinuousMap.ext
    intro x
    change p (simplexWeightsMap (𝟙 n.unop) x)=p x
    rw [simplexWeightsMap_id]
    rfl
  map_comp f g := by
    apply GrpCat.ext
    intro p
    apply ContinuousMap.ext
    intro x
    change p (simplexWeightsMap (g.unop≫f.unop) x)=p (simplexWeightsMap f.unop (simplexWeightsMap g.unop x))
    rw [simplexWeightsMap_comp]
    rfl

def topologicalGroupPrincipalBarProjection (A : Type) [Group A] [TopologicalSpace A] [IsTopologicalGroup A] :
    principalBarTotalSimplicialSet (singularTopologicalGroup A) ⟶ simplicialMonoidClassifyingSpace (singularTopologicalMonoid A) :=
  principalBarProjection _

end Novikov
