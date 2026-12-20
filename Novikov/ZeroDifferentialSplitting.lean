module

public import Novikov.SurgerySplitConeMaps

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped ZeroObject

namespace Novikov

universe u v

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasZeroObject V]

def zeroDifferentialPart (X : ChainComplex V ℤ) (p : ℤ → Prop) [DecidablePred p] : ChainComplex V ℤ where
  X i := if p i then X.X i else 0
  d _ _ := 0

def zeroDifferentialPartIso (X : ChainComplex V ℤ) (p : ℤ → Prop) [DecidablePred p] {i : ℤ} (h : p i) :
    (zeroDifferentialPart X p).X i ≅ X.X i :=
  eqToIso (show (if p i then X.X i else 0) = X.X i from ite_eq_left h)

theorem zeroDifferentialPart_isZero (X : ChainComplex V ℤ) (p : ℤ → Prop) [DecidablePred p] {i : ℤ}
    (h : ¬p i) : IsZero ((zeroDifferentialPart X p).X i) := by
  change IsZero (if p i then X.X i else 0)
  rw [ite_eq_right h]
  exact isZero_zero _

def zeroDifferentialPartIncl (X : ChainComplex V ℤ) (p : ℤ → Prop) [DecidablePred p]
    (hX : ∀ i j, X.d i j=0) : zeroDifferentialPart X p ⟶ X where
  f i := if h : p i then (zeroDifferentialPartIso X p h).hom else 0
  comm' i j _ := by
    change _ ≫ X.d i j = (0 : (zeroDifferentialPart X p).X i ⟶ (zeroDifferentialPart X p).X j) ≫ _
    rw [hX,comp_zero,zero_comp]

def zeroDifferentialPartProj (X : ChainComplex V ℤ) (p : ℤ → Prop) [DecidablePred p]
    (hX : ∀ i j, X.d i j=0) : X ⟶ zeroDifferentialPart X p where
  f i := if h : p i then (zeroDifferentialPartIso X p h).inv else 0
  comm' i j _ := by
    change _ ≫ (0 : (zeroDifferentialPart X p).X i ⟶ (zeroDifferentialPart X p).X j) = X.d i j ≫ _
    rw [hX,comp_zero,zero_comp]

def zeroDifferentialDecomposition (X : ChainComplex V ℤ) (p : ℤ → Prop) [DecidablePred p]
    (hX : ∀ i j, X.d i j=0) :
    DegreewiseSplit (zeroDifferentialPartIncl X p hX) (zeroDifferentialPartProj X (fun i => ¬p i) hX) where
  retract i := (zeroDifferentialPartProj X p hX).f i
  sectionHom i := (zeroDifferentialPartIncl X (fun i => ¬p i) hX).f i
  inclusion_retract i := by
    by_cases h : p i
    · exact (show (zeroDifferentialPartIncl X p hX).f i ≫ (zeroDifferentialPartProj X p hX).f i = _ by
        simp only [zeroDifferentialPartIncl,zeroDifferentialPartProj,dite_eq_left h,Iso.hom_inv_id])
    · exact (zeroDifferentialPart_isZero X p h).eq_of_tgt _ _
  section_projection i := by
    by_cases h : ¬p i
    · exact (show (zeroDifferentialPartIncl X (fun i => ¬p i) hX).f i ≫
        (zeroDifferentialPartProj X (fun i => ¬p i) hX).f i = _ by
        simp only [zeroDifferentialPartIncl,zeroDifferentialPartProj,dite_eq_left h,Iso.hom_inv_id])
    · exact (zeroDifferentialPart_isZero X (fun i => ¬p i) h).eq_of_tgt _ _
  inclusion_projection i := by
    by_cases h : p i
    · exact (zeroDifferentialPart_isZero X (fun i => ¬p i) (not_not_intro h)).eq_of_tgt _ _
    · exact (zeroDifferentialPart_isZero X p h).eq_of_src _ _
  section_retract i := by
    by_cases h : p i
    · exact (zeroDifferentialPart_isZero X (fun i => ¬p i) (not_not_intro h)).eq_of_src _ _
    · exact (zeroDifferentialPart_isZero X p h).eq_of_tgt _ _
  split_identity i := by
    by_cases hp : p i
    · simp only [zeroDifferentialPartProj,zeroDifferentialPartIncl,dite_eq_left hp,
        dite_eq_right (not_not_intro hp),Iso.inv_hom_id,zero_comp,add_zero]
    · simp only [zeroDifferentialPartProj,zeroDifferentialPartIncl,dite_eq_right hp,dite_eq_left hp,
        Iso.inv_hom_id,zero_comp,zero_add]

end Novikov
