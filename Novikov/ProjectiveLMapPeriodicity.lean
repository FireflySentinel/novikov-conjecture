module

public import Novikov.RationalWittLComparison
public import Novikov.ComplexRingLPeriodicity

@[expose] public section

noncomputable section

namespace Novikov

section Naturality

variable {A B C D : Type*} (f : A → B) (g : C → D) (a : A ≃ C) (b : B ≃ D)

theorem bijective_of_equiv_square (h : ∀ x, g (a x)=b (f x)) : Function.Bijective f ↔ Function.Bijective g := by
  constructor
  · intro hf
    have e : g=b ∘ f ∘ a.symm := by funext y; rw [Function.comp_apply,Function.comp_apply,← h,a.apply_symm_apply]
    rw [e]
    exact b.bijective.comp (hf.comp a.symm.bijective)
  · intro hg
    have e : f=b.symm ∘ g ∘ a := by funext x; rw [Function.comp_apply,Function.comp_apply,h,b.symm_apply_apply]
    rw [e]
    exact b.symm.bijective.comp (hg.comp a.bijective)

end Naturality

section Reduced

variable {X Y : Type} [NonUnitalRing X] [StarRing X] [Module ℂ X]
    [IsScalarTower ℂ X X] [SMulCommClass ℂ X X] [StarModule ℂ X]
    [NonUnitalRing Y] [StarRing Y] [Module ℂ Y] [IsScalarTower ℂ Y Y] [SMulCommClass ℂ Y Y] [StarModule ℂ Y]

variable (f : X →⋆ₙₐ[ℂ] Y)

theorem reducedWittSymmetricLEquiv_natural (x : ReducedRationalWitt X) :
    reducedProjectiveRationalLMap f 0 (reducedWittSymmetricLEquiv X x) =
      reducedWittSymmetricLEquiv Y (reducedRationalWittMap f x) := by
  apply Subtype.ext
  exact DFunLike.congr_fun (rationalWittToSymmetricL_natural (Unitization.starMap f).toRingHom
    (map_star (Unitization.starMap f))) x.val

theorem reducedProjectiveMap_bijective_zero : Function.Bijective (reducedRationalWittMap f) ↔
    Function.Bijective (reducedProjectiveRationalLMap f 0) :=
  bijective_of_equiv_square _ _ (reducedWittSymmetricLEquiv X).toEquiv (reducedWittSymmetricLEquiv Y).toEquiv
    (reducedWittSymmetricLEquiv_natural f)

theorem reducedProjectiveMap_bijective_two (n : ℤ) :
    Function.Bijective (reducedProjectiveRationalLMap f n) ↔
      Function.Bijective (reducedProjectiveRationalLMap f (n+2)) :=
  bijective_of_equiv_square _ _ (reducedComplexProjectiveLPeriodicity X n).toEquiv
    (reducedComplexProjectiveLPeriodicity Y n).toEquiv
    (fun x => DFunLike.congr_fun (reducedComplexProjectiveLPeriodicity_natural X f n) x)

theorem reducedProjectiveMap_bijective_even (k : ℤ) :
    Function.Bijective (reducedProjectiveRationalLMap f 0) ↔
      Function.Bijective (reducedProjectiveRationalLMap f (2*k)) := by
  induction k using Int.induction_on with
  | zero => rw [mul_zero]
  | succ n ih =>
    have e : 2*((n:ℤ)+1)=2*n+2 := by ring
    rw [e]
    exact ih.trans (reducedProjectiveMap_bijective_two f (2*n))
  | pred n ih =>
    have e : 2*(-(n:ℤ)-1)+2=2*(-(n:ℤ)) := by ring
    have h := (reducedProjectiveMap_bijective_two f (2*(-(n:ℤ)-1))).symm
    rw [e] at h
    exact ih.trans h

end Reduced

end Novikov
