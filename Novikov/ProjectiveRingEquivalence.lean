module

public import Novikov.Assembly

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Novikov

universe v

variable {R S : Type v} [Ring R] [StarRing R] [Ring S] [StarRing S]

theorem projectiveRingLMap_congr {f g : R →+* S} (e : f=g)
    (hf : ∀ x, f (star x)=star (f x)) (hg : ∀ x, g (star x)=star (g x)) (n : ℤ) :
    projectiveRingLMap f hf n=projectiveRingLMap g hg n := by
  subst g
  rfl

theorem projectiveRingLMap_inverse (e : R ≃⋆+* S) (n : ℤ) :
    (projectiveRingLMap e.symm.toRingHom (map_star e.symm) n).comp
      (projectiveRingLMap e.toRingHom (map_star e) n) = AddMonoidHom.id (RingProjectiveL R n) := by
  let f : R →+* S := e.toRingHom
  let g : S →+* R := e.symm.toRingHom
  have hf : ∀ x, f (star x)=star (f x) := map_star e
  have hg : ∀ x, g (star x)=star (g x) := map_star e.symm
  change (projectiveRingLMap g hg n).comp (projectiveRingLMap f hf n)=_
  let hg' : ∀ x, g.comp f (star x)=star (g.comp f x) := fun x => by change g (f (star x))=star (g (f x)); rw [hf,hg]
  have h : g.comp f=RingHom.id R := RingHom.ext e.symm_apply_apply
  have he := projectiveRingLMap_congr h hg' (fun _ => rfl) n
  exact (projectiveRingLMap_comp f g hf hg n).symm.trans (he.trans (projectiveSymmetricLMap_id (singleObjAdjointData R) n))

def projectiveRingLStarEquiv (e : R ≃⋆+* S) (n : ℤ) : RingProjectiveL R n ≃+ RingProjectiveL S n where
  toFun := projectiveRingLMap e.toRingHom (map_star e) n
  invFun := projectiveRingLMap e.symm.toRingHom (map_star e.symm) n
  left_inv x := DFunLike.congr_fun (projectiveRingLMap_inverse e n) x
  right_inv x := DFunLike.congr_fun (projectiveRingLMap_inverse e.symm n) x
  map_add' := map_add _

def rationalProjectiveRingLStarEquiv (e : R ≃⋆+* S) (n : ℤ) :
    rationalProjectiveRingL R n ≃ₗ[ℤ] rationalProjectiveRingL S n :=
  TensorProduct.congr (LinearEquiv.refl ℤ ℚ) (projectiveRingLStarEquiv e n).toIntLinearEquiv

end Novikov
