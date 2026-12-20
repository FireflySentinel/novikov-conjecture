module

public import Novikov.Assembly

@[expose] public section

noncomputable section

open scoped TensorProduct

namespace Novikov

section Functoriality

universe u

theorem rationalProjectiveRingLMap_id (R : Type u) [Ring R] [StarRing R] (n : ℤ) :
    rationalProjectiveRingLMap (RingHom.id R) (fun _ => rfl) n = LinearMap.id := by
  apply TensorProduct.ext'
  intro q x
  change q ⊗ₜ[ℤ] projectiveRingLMap (RingHom.id R) (fun _ => rfl) n x = q ⊗ₜ[ℤ] x
  have h : projectiveRingLMap (RingHom.id R) (fun _ => rfl) n = AddMonoidHom.id (RingProjectiveL R n) :=
    projectiveSymmetricLMap_id (singleObjAdjointData R) n
  rw [h, AddMonoidHom.id_apply]

variable {X Y Z : Type}
  [NonUnitalRing X] [StarRing X] [Module ℂ X] [IsScalarTower ℂ X X] [SMulCommClass ℂ X X] [StarModule ℂ X]
  [NonUnitalRing Y] [StarRing Y] [Module ℂ Y] [IsScalarTower ℂ Y Y] [SMulCommClass ℂ Y Y] [StarModule ℂ Y]
  [NonUnitalRing Z] [StarRing Z] [Module ℂ Z] [IsScalarTower ℂ Z Z] [SMulCommClass ℂ Z Z] [StarModule ℂ Z]

theorem reducedProjectiveRationalLMap_id (n : ℤ) :
    reducedProjectiveRationalLMap (NonUnitalStarAlgHom.id ℂ X) n = LinearMap.id := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  have h : (Unitization.starMap (NonUnitalStarAlgHom.id ℂ X)).toRingHom = RingHom.id _ := by
    apply RingHom.ext
    intro a
    exact DFunLike.congr_fun (Unitization.starMap_id (R := ℂ) (B := X)) a
  exact DFunLike.congr_fun ((rationalProjectiveRingLMap_congr h
    (map_star (Unitization.starMap (NonUnitalStarAlgHom.id ℂ X))) (fun _ => rfl) n).trans
      (rationalProjectiveRingLMap_id (Unitization ℂ X) n)) x.val

theorem reducedProjectiveRationalLMap_comp (f : X →⋆ₙₐ[ℂ] Y) (g : Y →⋆ₙₐ[ℂ] Z) (n : ℤ) :
    reducedProjectiveRationalLMap (g.comp f) n =
      (reducedProjectiveRationalLMap g n).comp (reducedProjectiveRationalLMap f n) := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  let f' := Unitization.starMap f
  let g' := Unitization.starMap g
  have h : (Unitization.starMap (g.comp f)).toRingHom = g'.toRingHom.comp f'.toRingHom := by
    apply RingHom.ext
    intro a
    exact DFunLike.congr_fun (Unitization.starMap_comp (φ := f) (ψ := g)) a
  have hc := rationalProjectiveRingLMap_comp f'.toRingHom g'.toRingHom (map_star f') (map_star g') n
  exact DFunLike.congr_fun ((rationalProjectiveRingLMap_congr h (map_star (Unitization.starMap (g.comp f)))
    (fun a => by change g' (f' (star a)) = star (g' (f' a)); rw [map_star, map_star]) n).trans hc) x.val

end Functoriality

end Novikov
