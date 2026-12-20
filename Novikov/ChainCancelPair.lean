module

public import Novikov.ChainIdempotentSplit

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
open scoped Classical

namespace Novikov

universe u v

variable {A : Type u} [Category.{v} A] [Preadditive A] (C : ChainComplex A ℕ) (q : ℕ)
    {Q : A} (p : C.X q ⟶ Q) (s : Q ⟶ C.X (q+1))

def cancelPairHomotopy (a b : ℕ) : C.X a ⟶ C.X b :=
  if h : a=q ∧ b=q+1 then
    eqToHom (congrArg C.X h.1) ≫ p ≫ s ≫ eqToHom (congrArg C.X h.2.symm)
  else 0

theorem cancelPairHomotopy_same :
    cancelPairHomotopy C q p s q (q+1)=p ≫ s := by
  unfold cancelPairHomotopy
  rw [dite_eq_left (show q=q ∧ q+1=q+1 from ⟨rfl,rfl⟩)]
  simp

theorem cancelPairHomotopy_other (a b : ℕ) (h : ¬(a=q ∧ b=q+1)) :
    cancelPairHomotopy C q p s a b=0 := by
  unfold cancelPairHomotopy
  rw [dite_eq_right h]

def cancelPairProjection : C ⟶ C :=
  Homotopy.nullHomotopicMap (cancelPairHomotopy C q p s)

theorem cancelPairProjection_at :
    (cancelPairProjection C q p s).f q=p ≫ s ≫ C.d (q+1) q := by
  cases q with
  | zero =>
    rw [cancelPairProjection,ChainComplex.nullHomotopicMap_f_zero,cancelPairHomotopy_same,Category.assoc]
  | succ q =>
    rw [cancelPairProjection,ChainComplex.nullHomotopicMap_f_succ,cancelPairHomotopy_same,
      cancelPairHomotopy_other _ _ _ _ _ _ (by omega),comp_zero,zero_add,Category.assoc]

theorem cancelPairProjection_succ :
    (cancelPairProjection C q p s).f (q+1)=C.d (q+1) q ≫ p ≫ s := by
  rw [cancelPairProjection,ChainComplex.nullHomotopicMap_f_succ,cancelPairHomotopy_same,
    cancelPairHomotopy_other _ _ _ _ _ _ (by omega),zero_comp,add_zero]

theorem cancelPairProjection_other (a : ℕ) (ha : a≠q) (hb : a≠q+1) :
    (cancelPairProjection C q p s).f a=0 := by
  cases a with
  | zero =>
    rw [cancelPairProjection,ChainComplex.nullHomotopicMap_f_zero,cancelPairHomotopy_other _ _ _ _ _ _ (by omega),zero_comp]
  | succ a =>
    rw [cancelPairProjection,ChainComplex.nullHomotopicMap_f_succ,
      cancelPairHomotopy_other _ _ _ _ _ _ (by omega),cancelPairHomotopy_other _ _ _ _ _ _ (by omega),
      comp_zero,zero_comp,add_zero]

variable (hs : s ≫ C.d (q+1) q ≫ p=𝟙 Q)

include hs in
theorem cancelPairProjection_idempotent :
    cancelPairProjection C q p s ≫ cancelPairProjection C q p s=cancelPairProjection C q p s := by
  apply HomologicalComplex.Hom.ext
  funext a
  change (cancelPairProjection C q p s).f a ≫ (cancelPairProjection C q p s).f a=_
  have hr {Z : A} (t : Q ⟶ Z) : s ≫ C.d (q+1) q ≫ p ≫ t=t := by
    calc
      _ = (s ≫ C.d (q+1) q ≫ p) ≫ t := by simp only [Category.assoc]
      _ = _ := by rw [hs,Category.id_comp]
  by_cases ha : a=q
  · subst a
    rw [cancelPairProjection_at]
    simp only [Category.assoc,hr]
  by_cases hb : a=q+1
  · subst a
    rw [cancelPairProjection_succ]
    simp only [Category.assoc,hr]
  · rw [cancelPairProjection_other C q p s a ha hb,zero_comp]

def cancelPairProjection_null : Homotopy (cancelPairProjection C q p s) 0 :=
  Homotopy.nullHomotopy _ (by
    intro a b h
    apply cancelPairHomotopy_other
    intro hab
    exact h (by rw [hab.1,hab.2]; rfl))

variable [HasKernels A]

def cancelPairComplex : ChainComplex A ℕ := chainIdempotentKernel C (cancelPairProjection C q p s)

def cancelPairEquiv : HomotopyEquiv (cancelPairComplex C q p s) C :=
  chainIdempotentKernelHomotopyEquiv C _ (cancelPairProjection_idempotent C q p s hs)
    (cancelPairProjection_null C q p s)

def cancelPairOtherIso (a : ℕ) (ha : a≠q) (hb : a≠q+1) :
    (cancelPairComplex C q p s).X a ≅ C.X a :=
  chainIdempotentKernelZeroIso C _ (cancelPairProjection_idempotent C q p s hs) a
    (cancelPairProjection_other C q p s a ha hb)

include hs in
theorem cancelPairProjective (hC : ∀ a, Projective (C.X a)) (a : ℕ) :
    Projective ((cancelPairComplex C q p s).X a) := by
  have := hC a
  exact (chainIdempotentKernelDegreeRetract C _ (cancelPairProjection_idempotent C q p s hs) a).projective

include hs in
theorem cancelPairAt_projection_zero :
    kernel.ι ((cancelPairProjection C q p s).f q) ≫ p=0 := by
  have he : (cancelPairProjection C q p s).f q ≫ p=p := by
    rw [cancelPairProjection_at]
    simp only [Category.assoc,hs,Category.comp_id]
  calc
    _ = kernel.ι ((cancelPairProjection C q p s).f q) ≫ ((cancelPairProjection C q p s).f q ≫ p) := congrArg _ he.symm
    _ = _ := by rw [←Category.assoc,kernel.condition,zero_comp]

def cancelPairAtRetract {P : A} (u : P ⟶ C.X q) (v : C.X q ⟶ P)
    (w : Q ⟶ C.X q) (hcomp : u ≫ p=0) (hid : v ≫ u + p ≫ w = 𝟙 _) :
    Retract ((cancelPairComplex C q p s).X q) P where
  i := kernel.ι _ ≫ v
  r := kernel.lift _ u (by rw [cancelPairProjection_at,←Category.assoc,hcomp,zero_comp])
  retract := by
    apply (cancel_mono (kernel.ι ((cancelPairProjection C q p s).f q))).mp
    change ((kernel.ι _ ≫ v) ≫ kernel.lift _ u _) ≫ kernel.ι _=𝟙 _ ≫ kernel.ι _
    simp only [Category.assoc,kernel.lift_ι,Category.id_comp]
    have hzero := cancelPairAt_projection_zero C q p s hs
    have hh := congrArg (fun t=>kernel.ι ((cancelPairProjection C q p s).f q) ≫ t) hid
    rw [comp_add,←Category.assoc (kernel.ι _) p,hzero,zero_comp,add_zero,Category.comp_id] at hh
    exact hh

end Novikov
