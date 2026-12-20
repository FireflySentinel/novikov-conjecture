module

public import Novikov.LFormationComparison

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C]
  (d : AdditiveAdjoint C)

def twoTermComponentMap {X Y : ProjectiveChain (C := C)}
    (g₀ : X.X 0 ⟶ Y.X 0) (g₁ : X.X 1 ⟶ Y.X 1) (i : ℤ) : X.X i ⟶ Y.X i :=
  if h₀ : i=0 then eqToHom (congrArg X.X h₀) ≫ g₀ ≫ eqToHom (congrArg Y.X h₀.symm)
  else if h₁ : i=1 then eqToHom (congrArg X.X h₁) ≫ g₁ ≫ eqToHom (congrArg Y.X h₁.symm)
  else 0

@[simp]
theorem twoTermComponentMap_zero {X Y : ProjectiveChain (C := C)} (g₀ : X.X 0 ⟶ Y.X 0)
    (g₁ : X.X 1 ⟶ Y.X 1) : twoTermComponentMap g₀ g₁ 0=g₀ := by
  rw [twoTermComponentMap,dite_eq_left (show (0 : ℤ)=0 from rfl)]
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]

@[simp]
theorem twoTermComponentMap_one {X Y : ProjectiveChain (C := C)} (g₀ : X.X 0 ⟶ Y.X 0)
    (g₁ : X.X 1 ⟶ Y.X 1) : twoTermComponentMap g₀ g₁ 1=g₁ := by
  rw [twoTermComponentMap,dite_eq_right (show (1 : ℤ)≠0 by decide),dite_eq_left (show (1 : ℤ)=1 from rfl)]
  simp only [eqToHom_refl,Category.id_comp,Category.comp_id]

def twoTermChainMap {X Y : ProjectiveChain (C := C)}
    (hX : ∀ i, i≠0 → i≠1 → IsZero (X.X i))
    (hY : ∀ i, i≠0 → i≠1 → IsZero (Y.X i))
    (g₀ : X.X 0 ⟶ Y.X 0) (g₁ : X.X 1 ⟶ Y.X 1)
    (hg : g₁≫Y.d 1 0=X.d 1 0≫g₀) : X ⟶ Y where
  f := twoTermComponentMap g₀ g₁
  comm' i j hij := by
    have h : j+1=i := hij
    by_cases hi₁ : i=1
    · subst i
      have hj : j=0 := by omega
      subst j
      change twoTermComponentMap g₀ g₁ 1≫Y.d 1 0=X.d 1 0≫twoTermComponentMap g₀ g₁ 0
      rw [twoTermComponentMap_one,twoTermComponentMap_zero,hg]
    by_cases hi₀ : i=0
    · subst i
      have hj : j=(-1) := by omega
      subst j
      exact (hY (-1) (by decide) (by decide)).eq_of_tgt _ _
    exact (hX i hi₀ hi₁).eq_of_src _ _

theorem twoTermChainMap_ext {X Y : ProjectiveChain (C := C)}
    (hX : ∀ i, i≠0 → i≠1 → IsZero (X.X i)) (f g : X ⟶ Y)
    (h₀ : f.f 0=g.f 0) (h₁ : f.f 1=g.f 1) : f=g := by
  apply HomologicalComplex.Hom.ext
  funext i
  by_cases hi₀ : i=0
  · subst i
    exact h₀
  by_cases hi₁ : i=1
  · subst i
    exact h₁
  exact (hX i hi₀ hi₁).eq_of_src _ _

theorem twoTermPairing_ext {X : ProjectiveChain (C := C)}
    (hX : ∀ i, i≠0 → i≠1 → IsZero (X.X i)) (p q : GradedPairing d X 1)
    (h₀ : p ⟨(0,1),rfl⟩=q ⟨(0,1),rfl⟩) (h₁ : p ⟨(1,0),rfl⟩=q ⟨(1,0),rfl⟩) : p=q := by
  funext t
  obtain ⟨⟨i,j⟩,hij⟩ := t
  change i+j=1 at hij
  by_cases hi₀ : i=0
  · subst i
    have hj : j=1 := by omega
    subst j
    exact h₀
  by_cases hi₁ : i=1
  · subst i
    have hj : j=0 := by omega
    subst j
    exact h₁
  exact (projectiveDualObj_isZero d (hX i hi₀ hi₁)).eq_of_src _ _

theorem twoTermPairing_two_ext {X : ProjectiveChain (C := C)}
    (hX : ∀ i, i≠0 → i≠1 → IsZero (X.X i)) (p q : GradedPairing d X 2)
    (h₁ : p ⟨(1,1),rfl⟩=q ⟨(1,1),rfl⟩) : p=q := by
  funext t
  obtain ⟨⟨i,j⟩,hij⟩ := t
  change i+j=2 at hij
  by_cases hi₀ : i=0
  · subst i
    have hj : j=2 := by omega
    subst j
    exact (hX 2 (by decide) (by decide)).eq_of_tgt _ _
  by_cases hi₁ : i=1
  · subst i
    have hj : j=1 := by omega
    subst j
    exact h₁
  exact (projectiveDualObj_isZero d (hX i hi₀ hi₁)).eq_of_src _ _

end Novikov.AdditiveAdjoint
