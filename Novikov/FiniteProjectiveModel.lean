module

public import Novikov.FiniteProjectiveReduction

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive

namespace Novikov

universe u

variable {R : Type u} [Ring R] {C F : ChainComplex (ModuleCat.{u} R) ℕ} (H : ChainDomination C F)

include H in
theorem dominatedTopFinite (n : ℕ) (hF : Module.Finite R (F.X n))
    (hC : IsZero (C.X (n+1))) (hprev : ∀ a, a<n → Module.Finite R (C.X a)) :
    Module.Finite R (C.X n) := by
  let _ := hF
  have he : H.homotopy.hom n (n+1) ≫ C.d (n+1) n=0 := by
    rw [show H.homotopy.hom n (n+1)=0 from hC.eq_of_tgt _ _,zero_comp]
  have hh := H.homotopy.comm n
  have hp : prevD n H.homotopy.hom=H.homotopy.hom n (n+1) ≫ C.d (n+1) n :=
    prevD_eq _ (by simp)
  rw [hp,he,add_zero,dNext_nat C C n] at hh
  cases n with
  | zero =>
    rw [Nat.zero_sub,C.shape 0 0 (by decide),zero_comp,zero_add] at hh
    have hret : H.toFinite.f 0 ≫ H.fromFinite.f 0=𝟙 _ := hh.symm
    exact Module.Finite.of_surjective (H.fromFinite.f 0).hom
      (fun x=>⟨H.toFinite.f 0 x,ConcreteCategory.congr_hom hret x⟩)
  | succ n =>
    let _ := hprev n (by omega)
    let a := (H.homotopy.hom n (n+1)).hom.coprod (H.fromFinite.f (n+1)).hom
    refine Module.Finite.of_surjective a ?_
    intro x
    refine ⟨⟨C.d (n+1) n x,H.toFinite.f (n+1) x⟩,?_⟩
    have hret := ConcreteCategory.congr_hom hh x
    change x = H.homotopy.hom n (n+1) (C.d (n+1) n x) +
      H.fromFinite.f (n+1) (H.toFinite.f (n+1) x) at hret
    exact hret.symm

include H in
theorem finiteProjectiveModel_of_bounded_domination (n : ℕ)
    (hF : ∀ q, Module.Finite R (F.X q)) (hC : ∀ q, Projective (C.X q))
    (hbounded : ∀ q, n<q → IsZero (C.X q)) :
    ∃ D : ChainComplex (ModuleCat.{u} R) ℕ,
      Nonempty (HomotopyEquiv D C) ∧ (∀ q, Projective (D.X q)) ∧
      (∀ q, n<q → IsZero (D.X q)) ∧ (∀ q, Module.Finite R (D.X q)) := by
  have hstep (k : ℕ) (hk : k≤n) :
      ∃ D : ChainComplex (ModuleCat.{u} R) ℕ,
        Nonempty (HomotopyEquiv D C) ∧ (∀ q, Projective (D.X q)) ∧
        (∀ q, n<q → IsZero (D.X q)) ∧ (∀ q, q<k → Module.Finite R (D.X q)) := by
    induction k with
    | zero => exact ⟨C,⟨HomotopyEquiv.refl C⟩,hC,hbounded,fun q h=>by omega⟩
    | succ k ih =>
      obtain ⟨D,⟨e⟩,hp,hb,hfin⟩ := ih (by omega)
      obtain ⟨E,⟨e'⟩,hp',hb',hfin'⟩ := moduleFiniteSupportReduction (H.transport e) n k
        (by omega) hF hp hb hfin
      exact ⟨E,⟨e'.trans e⟩,hp',hb',hfin'⟩
  obtain ⟨D,⟨e⟩,hp,hb,hf⟩ := hstep n (by omega)
  refine ⟨D,⟨e⟩,hp,hb,fun q=>?_⟩
  rcases lt_trichotomy q n with hq|rfl|hq
  · exact hf q hq
  · exact dominatedTopFinite (H.transport e) q (hF q) (hb (q+1) (by omega)) hf
  · exact moduleFinite_of_isZero (hb q hq)

end Novikov
