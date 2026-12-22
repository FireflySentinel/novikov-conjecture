module

public import Novikov.LFormationMorphisms

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive
open HomologicalComplex

namespace Novikov.AdditiveAdjoint

universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C]

def twoTermContractionComponent (X : ProjectiveChain (C := C)) (s : X.X 0 ⟶ X.X 1)
    (i j : ℤ) : X.X i ⟶ X.X j :=
  if h : i=0 ∧ j=1 then eqToHom (congrArg X.X h.1)≫s≫eqToHom (congrArg X.X h.2.symm)
  else 0

@[simp]
theorem twoTermContractionComponent_at (X : ProjectiveChain (C := C)) (s : X.X 0 ⟶ X.X 1) :
    twoTermContractionComponent X s 0 1=s := by
  rw [twoTermContractionComponent,dite_eq_left (show (0 : ℤ)=0 ∧ (1 : ℤ)=1 from ⟨rfl,rfl⟩)]
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
def twoTermSplitHomotopy {X : ProjectiveChain (C := C)} (hX : ∀ i, i≠0 → i≠1 → IsZero (X.X i))
    (s : X.X 0 ⟶ X.X 1) (φ : X ⟶ X)
    (h₀ : 𝟙 (X.X 0)=s≫X.d 1 0+φ.f 0)
    (h₁ : 𝟙 (X.X 1)=X.d 1 0≫s+φ.f 1) :
    Homotopy (𝟙 X) φ where
  hom := twoTermContractionComponent X s
  zero i j h := by
    apply dite_eq_right
    rintro ⟨rfl,rfl⟩
    exact h (by decide)
  comm i := by
    by_cases hi : i=0
    · subst i
      rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel 0 (-1) by decide),
        prevD_eq _ (show (ComplexShape.down ℤ).Rel 1 0 by decide)]
      change 𝟙 (X.X 0)=X.d 0 (-1)≫twoTermContractionComponent X s (-1) 0+
        twoTermContractionComponent X s 0 1≫X.d 1 0+φ.f 0
      rw [(hX (-1) (by decide) (by decide)).eq_of_tgt (X.d 0 (-1)) 0,zero_comp,zero_add,
        twoTermContractionComponent_at,h₀]
    by_cases hi₁ : i=1
    · subst i
      rw [dNext_eq _ (show (ComplexShape.down ℤ).Rel 1 0 by decide),
        prevD_eq _ (show (ComplexShape.down ℤ).Rel 2 1 by decide)]
      change 𝟙 (X.X 1)=X.d 1 0≫twoTermContractionComponent X s 0 1+
        twoTermContractionComponent X s 1 2≫X.d 2 1+φ.f 1
      rw [(hX 2 (by decide) (by decide)).eq_of_src (X.d 2 1) 0,comp_zero,add_zero,
        twoTermContractionComponent_at,h₁]
    exact (hX i hi hi₁).eq_of_src _ _

variable [HasZeroObject (Karoubi C)]

theorem concentratedOne_support (P : Karoubi C) (i : ℤ) (h₁ : i≠1) :
    IsZero ((chainConcentrated P 1).X i) :=
  chainConcentrated_isZero P h₁

set_option backward.isDefEq.respectTransparency false in
def twoTermSplitProjection {X : ProjectiveChain (C := C)} (P : Karoubi C)
    (hX : ∀ i, i≠0 → i≠1 → IsZero (X.X i))
    (k : X.X 1 ⟶ P) :
    X ⟶ chainConcentrated P 1 :=
  twoTermChainMap hX (fun i _ => concentratedOne_support P i) 0
    (show X.X 1 ⟶ (chainConcentrated P 1).X 1 from k)
    (by change k≫(0 : P ⟶ (chainConcentrated P 1).X 0)=X.d 1 0≫0;
        rw [comp_zero,comp_zero])

set_option backward.isDefEq.respectTransparency false in
def twoTermSplitInclusion {X : ProjectiveChain (C := C)} (P : Karoubi C)
    (hX : ∀ i, i≠0 → i≠1 → IsZero (X.X i))
    (i : P ⟶ X.X 1) (hi : i≫X.d 1 0=0) :
    chainConcentrated P 1 ⟶ X :=
  twoTermChainMap (fun i _ => concentratedOne_support P i) hX 0
    (show (chainConcentrated P 1).X 1 ⟶ X.X 1 from i)
    (by change i≫X.d 1 0=(0 : P ⟶ (chainConcentrated P 1).X 0)≫0;
        rw [hi,zero_comp])

theorem twoTermSplitProjection_zero {X : ProjectiveChain (C := C)} (P : Karoubi C)
    (hX : ∀ i, i≠0 → i≠1 → IsZero (X.X i)) (k : X.X 1 ⟶ P) :
    (twoTermSplitProjection P hX k).f 0=0 := twoTermComponentMap_zero (X := X) (Y := chainConcentrated P 1) 0 k

theorem twoTermSplitProjection_one {X : ProjectiveChain (C := C)} (P : Karoubi C)
    (hX : ∀ i, i≠0 → i≠1 → IsZero (X.X i)) (k : X.X 1 ⟶ P) :
    (twoTermSplitProjection P hX k).f 1=k :=
  twoTermComponentMap_one (X := X) (Y := chainConcentrated P 1) 0 k

theorem twoTermSplitInclusion_one {X : ProjectiveChain (C := C)} (P : Karoubi C)
    (hX : ∀ i, i≠0 → i≠1 → IsZero (X.X i)) (i : P ⟶ X.X 1) (hi : i≫X.d 1 0=0) :
    (twoTermSplitInclusion P hX i hi).f 1=i :=
  twoTermComponentMap_one (X := chainConcentrated P 1) (Y := X) 0 i

set_option backward.isDefEq.respectTransparency false in
def twoTermSplitHomotopyEquiv {X : ProjectiveChain (C := C)} (P : Karoubi C)
    (hX : ∀ i, i≠0 → i≠1 → IsZero (X.X i))
    (s : X.X 0 ⟶ X.X 1) (k : X.X 1 ⟶ P) (i : P ⟶ X.X 1)
    (hs : s≫X.d 1 0=𝟙 _) (hki : i≫k=𝟙 _) (hi : i≫X.d 1 0=0)
    (hsk : X.d 1 0≫s+k≫i=𝟙 _) :
    HomotopyEquiv X (chainConcentrated P 1) where
  hom := twoTermSplitProjection P hX k
  inv := twoTermSplitInclusion P hX i hi
  homotopyHomInvId := (twoTermSplitHomotopy hX s _ (by
    change _=s≫X.d 1 0+(twoTermSplitProjection P hX k).f 0≫(twoTermSplitInclusion P hX i hi).f 0
    rw [twoTermSplitProjection_zero,zero_comp,add_zero,hs]) (by
    change _=X.d 1 0≫s+(twoTermSplitProjection P hX k).f 1≫(twoTermSplitInclusion P hX i hi).f 1
    rw [twoTermSplitProjection_one,twoTermSplitInclusion_one]
    change _=X.d 1 0≫s+k≫i
    exact hsk.symm)).symm
  homotopyInvHomId := Homotopy.ofEq (by
    apply twoTermChainMap_ext (fun i _ => concentratedOne_support P i)
    · exact (chainConcentrated_isZero P (show (0 : ℤ)≠1 by decide)).eq_of_src _ _
    · change (twoTermSplitInclusion P hX i hi).f 1≫(twoTermSplitProjection P hX k).f 1=𝟙 _
      rw [twoTermSplitProjection_one,twoTermSplitInclusion_one]
      exact hki)

end Novikov.AdditiveAdjoint
