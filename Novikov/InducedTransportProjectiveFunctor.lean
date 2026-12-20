module

public import Novikov.ReducedProjectiveLFunctoriality
public import Novikov.BanachMoritaAll
public import Novikov.ReducedProductEquiv

@[expose] public section

noncomputable section

open scoped Classical

namespace Novikov.InducedTransportProjective

open ProjectiveLFunctor

variable {A B C D : Type}
  [NonUnitalRing A] [StarRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarModule ℂ A]
  [NonUnitalRing B] [StarRing B] [Module ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] [StarModule ℂ B]
  [NonUnitalRing C] [StarRing C] [Module ℂ C] [IsScalarTower ℂ C C] [SMulCommClass ℂ C C] [StarModule ℂ C]
  [NonUnitalRing D] [StarRing D] [Module ℂ D] [IsScalarTower ℂ D D] [SMulCommClass ℂ D D] [StarModule ℂ D]

theorem map_comp_apply_eq (f : A →⋆ₙₐ[ℂ] B) (g : B →⋆ₙₐ[ℂ] C)
    (e : A →⋆ₙₐ[ℂ] C) (h : g.comp f=e) (n : ℤ) (a : ReducedProjectiveRationalL A n) :
    reducedProjectiveRationalLMap g n (reducedProjectiveRationalLMap f n a)=
      reducedProjectiveRationalLMap e n a := by
  rw [← LinearMap.comp_apply,← reducedProjectiveRationalLMap_comp,h]

theorem map_square_apply (f : A →⋆ₙₐ[ℂ] B) (g : B →⋆ₙₐ[ℂ] D)
    (f' : A →⋆ₙₐ[ℂ] C) (g' : C →⋆ₙₐ[ℂ] D) (h : g.comp f=g'.comp f') (n : ℤ)
    (a : ReducedProjectiveRationalL A n) :
    reducedProjectiveRationalLMap g n (reducedProjectiveRationalLMap f n a)=
      reducedProjectiveRationalLMap g' n (reducedProjectiveRationalLMap f' n a) := by
  rw [← LinearMap.comp_apply,← reducedProjectiveRationalLMap_comp,h,
    reducedProjectiveRationalLMap_comp,LinearMap.comp_apply]

theorem map_zero_hom (n : ℤ) : reducedProjectiveRationalLMap (0 : A →⋆ₙₐ[ℂ] B) n=0 := by
  apply LinearMap.ext
  intro a
  apply Subtype.ext
  rw [Banach.reducedProjectiveRationalLMap_val]
  have h : unitizationStarMap (0 : A →⋆ₙₐ[ℂ] B)=(scalarSection B).comp (augmentation A) := by
    apply NonUnitalStarRingHom.ext
    intro t
    apply Unitization.ext <;>
      simp [unitizationStarMap,scalarSection,augmentation,Unitization.algebraMap_eq_inl] <;> rfl
  rw [h,rationalRingLMap_comp]
  change rationalRingLMap (scalarSection B) n (rationalRingLMap (augmentation A) n a.val)=0
  rw [Banach.reducedProjectiveRationalL_augmentation,map_zero]

def mapEquiv (e : A ≃⋆ₐ[ℂ] B) (n : ℤ) :
    ReducedProjectiveRationalL A n ≃ₗ[ℤ] ReducedProjectiveRationalL B n :=
  LinearEquiv.ofLinearMap (reducedProjectiveRationalLMap e.toNonUnitalStarAlgHom n)
    (reducedProjectiveRationalLMap e.symm.toNonUnitalStarAlgHom n)
    (by
      rw [← reducedProjectiveRationalLMap_comp]
      have h : e.toNonUnitalStarAlgHom.comp e.symm.toNonUnitalStarAlgHom=NonUnitalStarAlgHom.id ℂ B := by
        ext a
        exact e.apply_symm_apply a
      rw [h,reducedProjectiveRationalLMap_id])
    (by
      rw [← reducedProjectiveRationalLMap_comp]
      have h : e.symm.toNonUnitalStarAlgHom.comp e.toNonUnitalStarAlgHom=NonUnitalStarAlgHom.id ℂ A := by
        ext a
        exact e.symm_apply_apply a
      rw [h,reducedProjectiveRationalLMap_id])

theorem mapEquiv_comp_apply_eq (e : A ≃⋆ₐ[ℂ] B) (g : B →⋆ₙₐ[ℂ] C) (f : A →⋆ₙₐ[ℂ] C)
    (h : g.comp e.toNonUnitalStarAlgHom=f) (n : ℤ) (a : ReducedProjectiveRationalL A n) :
    reducedProjectiveRationalLMap g n (mapEquiv e n a)=reducedProjectiveRationalLMap f n a :=
  map_comp_apply_eq e.toNonUnitalStarAlgHom g f h n a

theorem map_zero_via_equiv_square (e : A ≃⋆ₐ[ℂ] C) (e' : B ≃⋆ₐ[ℂ] D)
    (f : A →⋆ₙₐ[ℂ] B) (g : C →⋆ₙₐ[ℂ] D)
    (h : e'.toNonUnitalStarAlgHom.comp f=g.comp e.toNonUnitalStarAlgHom) (n : ℤ)
    (a : ReducedProjectiveRationalL A n) (ha : reducedProjectiveRationalLMap g n (mapEquiv e n a)=0) :
    reducedProjectiveRationalLMap f n a=0 := by
  apply (mapEquiv e' n).map_eq_zero_iff.mp
  exact (map_square_apply f e'.toNonUnitalStarAlgHom e.toNonUnitalStarAlgHom g h n a).trans ha

theorem lift_via_equiv (e : A ≃⋆ₐ[ℂ] B) (g : B →⋆ₙₐ[ℂ] C) (f : A →⋆ₙₐ[ℂ] C)
    (h : g.comp e.toNonUnitalStarAlgHom=f) (n : ℤ)
    (b : ReducedProjectiveRationalL B n) (c : ReducedProjectiveRationalL C n)
    (hb : reducedProjectiveRationalLMap g n b=c) :
    ∃ a : ReducedProjectiveRationalL A n, reducedProjectiveRationalLMap f n a=c := by
  let E := mapEquiv e n
  let a := E.symm b
  refine ⟨a,?_⟩
  calc
    _ = reducedProjectiveRationalLMap g n (E a) :=
      (map_comp_apply_eq e.toNonUnitalStarAlgHom g f h n a).symm
    _ = reducedProjectiveRationalLMap g n b :=
      congrArg (reducedProjectiveRationalLMap g n) (E.apply_symm_apply b)
    _ = _ := hb

theorem eq_zero_of_eq_map (f : A →⋆ₙₐ[ℂ] B) (n : ℤ) {a : ReducedProjectiveRationalL A n}
    {b : ReducedProjectiveRationalL B n} (h : reducedProjectiveRationalLMap f n a=b) (ha : a=0) :
    b=0 :=
  h.symm.trans ((congrArg (reducedProjectiveRationalLMap f n) ha).trans
    (reducedProjectiveRationalLMap f n).map_zero)

end Novikov.InducedTransportProjective
