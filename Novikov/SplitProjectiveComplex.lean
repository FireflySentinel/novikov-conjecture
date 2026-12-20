module

public import Novikov.ProjectiveLSpectrum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov

universe u v

variable {V : Type u} [Category.{v} V] [Preadditive V]

structure DifferentialSplittings (X : ChainComplex V ℤ) where
  inverse : ∀ i j, X.X j ⟶ X.X i
  inner (i j : ℤ) : X.d i j ≫ inverse i j ≫ X.d i j = X.d i j

namespace DifferentialSplittings

variable {X : ChainComplex V ℤ} (s : DifferentialSplittings X)

def lowerProjection (i : ℤ) : X.X i ⟶ X.X i := X.d i (i-1) ≫ s.inverse i (i-1)

def upperProjection (i : ℤ) : X.X i ⟶ X.X i := s.inverse (i+1) i ≫ X.d (i+1) i

def homologyProjection (i : ℤ) : X.X i ⟶ X.X i :=
  𝟙 _ - (s.lowerProjection i + s.upperProjection i - s.lowerProjection i ≫ s.upperProjection i)

theorem lowerProjection_idem (i : ℤ) : s.lowerProjection i ≫ s.lowerProjection i = s.lowerProjection i := by
  unfold lowerProjection
  rw [← Category.assoc,Category.assoc (X.d i (i-1)),s.inner]

theorem upperProjection_idem (i : ℤ) : s.upperProjection i ≫ s.upperProjection i = s.upperProjection i := by
  unfold upperProjection
  simp only [Category.assoc,s.inner]

theorem upperProjection_lowerProjection (i : ℤ) : s.upperProjection i ≫ s.lowerProjection i = 0 := by
  unfold upperProjection lowerProjection
  simp only [Category.assoc,HomologicalComplex.d_comp_d_assoc,zero_comp,comp_zero]

theorem homologyProjection_idem (i : ℤ) :
    s.homologyProjection i ≫ s.homologyProjection i = s.homologyProjection i := by
  let a := s.lowerProjection i
  let b := s.upperProjection i
  have ha : a≫a=a := s.lowerProjection_idem i
  have hb : b≫b=b := s.upperProjection_idem i
  have hz : b≫a=0 := s.upperProjection_lowerProjection i
  change (𝟙 _ - (a+b-a≫b)) ≫ (𝟙 _ - (a+b-a≫b)) = 𝟙 _ - (a+b-a≫b)
  simp only [sub_comp,comp_sub,add_comp,comp_add,Category.id_comp,Category.comp_id,Category.assoc]
  simp only [show a≫a≫b=a≫b from by rw [← Category.assoc,ha],
    show b≫a≫b=0 from by rw [← Category.assoc,hz,zero_comp],ha,hb,hz,comp_zero]
  abel

theorem homologyProjection_d (i j : ℤ) : s.homologyProjection i ≫ X.d i j = 0 := by
  by_cases h : (ComplexShape.down ℤ).Rel i j
  · have hj : j=i-1 := by have h' : j+1=i := h; omega
    subst j
    unfold homologyProjection lowerProjection upperProjection
    simp only [sub_comp,add_comp,Category.id_comp,Category.assoc,s.inner,
      HomologicalComplex.d_comp_d,comp_zero,add_zero,sub_zero,sub_self]
  · rw [X.shape i j h,comp_zero]

theorem d_homologyProjection (i j : ℤ) : X.d i j ≫ s.homologyProjection j = 0 := by
  by_cases h : (ComplexShape.down ℤ).Rel i j
  · have hh : j+1=i := h
    have hi : i=j+1 := hh.symm
    subst i
    unfold homologyProjection lowerProjection upperProjection
    simp only [comp_sub,comp_add,Category.comp_id,s.inner,← Category.assoc,HomologicalComplex.d_comp_d,
      zero_comp,sub_zero,zero_add,sub_self]
  · rw [X.shape i j h,zero_comp]

def homologyProjector : X ⟶ X where
  f := s.homologyProjection
  comm' i j _ := (s.homologyProjection_d i j).trans (s.d_homologyProjection i j).symm

def homologyHomotopyComponent (i j : ℤ) : X.X i ⟶ X.X j :=
  if (ComplexShape.down ℤ).Rel j i then (𝟙 _ - s.lowerProjection i) ≫ s.inverse j i else 0

set_option backward.isDefEq.respectTransparency false in
def homologyProjector_homotopy : Homotopy (𝟙 X) s.homologyProjector where
  hom := s.homologyHomotopyComponent
  zero i j h := ite_eq_right h
  comm i := by
    let j := i-1
    let k := i+1
    have hij : (ComplexShape.down ℤ).Rel i j := by change i-1+1=i; omega
    have hki : (ComplexShape.down ℤ).Rel k i := rfl
    rw [dNext_eq _ hij,prevD_eq _ hki]
    change 𝟙 _ = X.d i j ≫ homologyHomotopyComponent s j i +
      homologyHomotopyComponent s i k ≫ X.d k i + s.homologyProjection i
    rw [homologyHomotopyComponent,ite_eq_left hij,homologyHomotopyComponent,ite_eq_left hki]
    have hd : X.d i j ≫ (𝟙 _ - s.lowerProjection j) ≫ s.inverse i j = s.lowerProjection i := by
      rw [← Category.assoc,comp_sub,Category.comp_id]
      have hz : X.d i j ≫ s.lowerProjection j=0 := by
        rw [lowerProjection,HomologicalComplex.d_comp_d_assoc,zero_comp]
      rw [hz,sub_zero]
      rfl
    rw [hd,Category.assoc]
    change 𝟙 _ = s.lowerProjection i + (𝟙 _ - s.lowerProjection i) ≫ s.upperProjection i +
      s.homologyProjection i
    rw [sub_comp,Category.id_comp,homologyProjection]
    abel

variable [IsIdempotentComplete V]

noncomputable def homologyProjectorSplit (i : ℤ) :
    {P : V // ∃ (incl : P ⟶ X.X i) (proj : X.X i ⟶ P),
      incl≫proj=𝟙 P ∧ proj≫incl=s.homologyProjection i} :=
  ⟨Classical.choose (IsIdempotentComplete.idempotents_split _ _ (s.homologyProjection_idem i)),
    Classical.choose_spec (IsIdempotentComplete.idempotents_split _ _ (s.homologyProjection_idem i))⟩

def homologyChain : ChainComplex V ℤ where
  X i := (s.homologyProjectorSplit i).val
  d _ _ := 0

def homologyInclusion (i : ℤ) : s.homologyChain.X i ⟶ X.X i :=
  Classical.choose (s.homologyProjectorSplit i).property

def homologyProjectionTo (i : ℤ) : X.X i ⟶ s.homologyChain.X i :=
  Classical.choose (Classical.choose_spec (s.homologyProjectorSplit i).property)

theorem homologyInclusion_split (i : ℤ) : s.homologyInclusion i ≫ s.homologyProjectionTo i = 𝟙 _ :=
  (Classical.choose_spec (Classical.choose_spec (s.homologyProjectorSplit i).property)).1

theorem homologyProjectionTo_split (i : ℤ) : s.homologyProjectionTo i ≫ s.homologyInclusion i = s.homologyProjection i :=
  (Classical.choose_spec (Classical.choose_spec (s.homologyProjectorSplit i).property)).2

def homologyChainInclusion : s.homologyChain ⟶ X where
  f := s.homologyInclusion
  comm' i j _ := by
    change s.homologyInclusion i ≫ X.d i j = (0 : s.homologyChain.X i ⟶ s.homologyChain.X j) ≫ _
    have hi : s.homologyInclusion i ≫ s.homologyProjection i = s.homologyInclusion i := by
      rw [← s.homologyProjectionTo_split,← Category.assoc,s.homologyInclusion_split,Category.id_comp]
    rw [zero_comp,← hi,Category.assoc,s.homologyProjection_d,comp_zero]

def homologyChainProjection : X ⟶ s.homologyChain where
  f := s.homologyProjectionTo
  comm' i j _ := by
    change s.homologyProjectionTo i ≫ (0 : s.homologyChain.X i ⟶ s.homologyChain.X j) = X.d i j ≫ s.homologyProjectionTo j
    have hj : s.homologyProjection j ≫ s.homologyProjectionTo j = s.homologyProjectionTo j := by
      rw [← s.homologyProjectionTo_split,Category.assoc,s.homologyInclusion_split,Category.comp_id]
    rw [comp_zero,← hj,← Category.assoc,s.d_homologyProjection,zero_comp]

def homologyChainEquiv : HomotopyEquiv X s.homologyChain where
  hom := s.homologyChainProjection
  inv := s.homologyChainInclusion
  homotopyHomInvId := by
    have h : s.homologyChainProjection ≫ s.homologyChainInclusion = s.homologyProjector := by
      apply HomologicalComplex.Hom.ext
      funext i
      exact s.homologyProjectionTo_split i
    rw [h]
    exact s.homologyProjector_homotopy.symm
  homotopyInvHomId := Homotopy.ofEq (by
    apply HomologicalComplex.Hom.ext
    funext i
    exact s.homologyInclusion_split i)

theorem homologyChain_component_isZero (i : ℤ) (h : IsZero (X.X i)) : IsZero (s.homologyChain.X i) := by
  rw [IsZero.iff_id_eq_zero,← s.homologyInclusion_split]
  rw [h.eq_of_tgt (s.homologyInclusion i) 0,zero_comp]

end DifferentialSplittings

end Novikov
