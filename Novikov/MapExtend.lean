module

public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.Functor

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped Classical

namespace Novikov

universe u v u' v'

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
    {D : Type u'} [Category.{v'} D] [HasZeroMorphisms D] [HasZeroObject D]
    (F : C ⥤ D) [F.PreservesZeroMorphisms]
    {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (e : c.Embedding c') (K : HomologicalComplex C c)

def mapExtendComponent (i' : ι') :
    ((F.mapHomologicalComplex c').obj (K.extend e)).X i' ≅
      (((F.mapHomologicalComplex c).obj K).extend e).X i' :=
  if h : ∃ i, e.f i=i' then
    F.mapIso (K.extendXIso e h.choose_spec) ≪≫
      (((F.mapHomologicalComplex c).obj K).extendXIso e h.choose_spec).symm
  else (F.map_isZero (K.isZero_extend_X e i' (fun i hi=>h ⟨i,hi⟩))).iso
    (((F.mapHomologicalComplex c).obj K).isZero_extend_X e i' (fun i hi=>h ⟨i,hi⟩))

theorem mapExtendIsoInImage_unique {i j : ι} {i' : ι'} (hi : e.f i=i') (hj : e.f j=i') :
    (F.mapIso (K.extendXIso e hi) ≪≫
      (((F.mapHomologicalComplex c).obj K).extendXIso e hi).symm) =
    (F.mapIso (K.extendXIso e hj) ≪≫
      (((F.mapHomologicalComplex c).obj K).extendXIso e hj).symm) := by
  have he : i=j := e.injective_f (hi.trans hj.symm)
  subst j
  rfl

theorem mapExtendComponent_mem {i : ι} {i' : ι'} (h : e.f i=i') :
    mapExtendComponent F e K i' =
      F.mapIso (K.extendXIso e h) ≪≫
        (((F.mapHomologicalComplex c).obj K).extendXIso e h).symm := by
  unfold mapExtendComponent
  let hk : ∃ j, e.f j=i' := ⟨i,h⟩
  rw [dite_eq_left hk]
  exact mapExtendIsoInImage_unique F e K hk.choose_spec h

def mapExtendIso :
    (F.mapHomologicalComplex c').obj (K.extend e) ≅
      ((F.mapHomologicalComplex c).obj K).extend e :=
  HomologicalComplex.Hom.isoOfComponents (mapExtendComponent F e K) (by
    intro i' j' _
    by_cases hi : ∃ i, e.f i=i'
    · by_cases hj : ∃ j, e.f j=j'
      · obtain ⟨i,hi⟩ := hi
        obtain ⟨j,hj⟩ := hj
        rw [mapExtendComponent_mem F e K hi,mapExtendComponent_mem F e K hj]
        change (F.mapIso (K.extendXIso e hi) ≪≫
          (((F.mapHomologicalComplex c).obj K).extendXIso e hi).symm).hom ≫
            (((F.mapHomologicalComplex c).obj K).extend e).d i' j' =
          F.map ((K.extend e).d i' j') ≫
            (F.mapIso (K.extendXIso e hj) ≪≫
              (((F.mapHomologicalComplex c).obj K).extendXIso e hj).symm).hom
        rw [HomologicalComplex.extend_d_eq _ _ hi hj,HomologicalComplex.extend_d_eq _ _ hi hj]
        simp [Functor.map_comp]
      · apply (((F.mapHomologicalComplex c).obj K).isZero_extend_X e j' (fun j h=>hj ⟨j,h⟩)).eq_of_tgt
    · apply (F.map_isZero (K.isZero_extend_X e i' (fun i h=>hi ⟨i,h⟩))).eq_of_src)

theorem mapExtendIso_hom_f {i : ι} {i' : ι'} (h : e.f i=i') :
    (mapExtendIso F e K).hom.f i' =
      F.map (K.extendXIso e h).hom ≫
      (((F.mapHomologicalComplex c).obj K).extendXIso e h).inv := by
  change (mapExtendComponent F e K i').hom=_
  rw [mapExtendComponent_mem F e K h]
  rfl

end Novikov
