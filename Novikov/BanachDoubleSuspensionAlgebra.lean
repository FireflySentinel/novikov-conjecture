module

public import Novikov.BanachPathSuspensionNorm
public import Novikov.BanachPathQuotient

@[expose] public section

noncomputable section

open scoped Classical ZeroAtInfty

namespace Novikov.Banach

open Novikov.BottIndex Novikov.Cut Novikov.KK

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarRing A] [ContinuousStar A] [StarModule ℂ A]

variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [StarRing B] [ContinuousStar B] [StarModule ℂ B]

theorem pathSuspensionC0Equiv_compute (a : PathSuspension A) (x : ℝ) :
    pathSuspensionC0Equiv a x=pathSuspensionLiftCircle a (realLoopCompactification (x:OnePoint ℝ)) := by
  simp only [pathSuspensionC0Equiv, StarAlgEquiv.trans_apply]
  rfl

local instance c0ContinuousStar (E : Type*) [NonUnitalNormedRing E] [NormedSpace ℂ E] [StarRing E]
    [ContinuousStar E] [StarModule ℂ E] : ContinuousStar C₀(ℝ,E) := suspensionContinuousStar

def pathSuspensionCoefficientEquiv (e : A ≃⋆ₐ[ℂ] B) (he : Continuous e) (he' : Continuous e.symm) :
    PathSuspension A ≃⋆ₐ[ℂ] PathSuspension B where
  toFun := pathBoundaryMap {0,1} (NonUnitalStarAlgHom.ofClass e) he
  invFun := pathBoundaryMap {0,1} (NonUnitalStarAlgHom.ofClass e.symm) he'
  left_inv a := Subtype.ext (ContinuousMap.ext fun t => e.symm_apply_apply (a.val t))
  right_inv a := Subtype.ext (ContinuousMap.ext fun t => e.apply_symm_apply (a.val t))
  map_add' a b := map_add (pathBoundaryMap {0,1} (NonUnitalStarAlgHom.ofClass e) he) a b
  map_mul' a b := map_mul (pathBoundaryMap {0,1} (NonUnitalStarAlgHom.ofClass e) he) a b
  map_smul' r a := map_smul (pathBoundaryMap {0,1} (NonUnitalStarAlgHom.ofClass e) he) r a
  map_star' a := map_star (pathBoundaryMap {0,1} (NonUnitalStarAlgHom.ofClass e) he) a

def pathDoubleSuspensionC0Equiv : PathSuspension (PathSuspension A) ≃⋆ₐ[ℂ] C₀(ℝ×ℝ,A) :=
  (pathSuspensionCoefficientEquiv (A:=PathSuspension A) (B:=C₀(ℝ,A))
    (pathSuspensionC0Equiv (A:=A)) (pathSuspensionC0Equiv_isometry (A:=A)).continuous
    (pathSuspensionC0Equiv_symm_isometry (A:=A)).continuous).trans
      ((pathSuspensionC0Equiv (A:=C₀(ℝ,A))).trans (c0ProductEquiv (X:=ℝ) (Y:=ℝ) (E:=A)).symm)

theorem pathDoubleSuspensionC0Equiv_compute (v : PathSuspension (PathSuspension A))
    (x y : ℝ) (t : unitInterval) (ht : intervalToCircle t=realLoopCompactification (x:OnePoint ℝ)) :
    pathDoubleSuspensionC0Equiv (A:=A) v (x,y)=pathSuspensionC0Equiv (v.val t) y := by
  rw [← c0ProductEquiv_apply]
  simp only [pathDoubleSuspensionC0Equiv,StarAlgEquiv.trans_apply,StarAlgEquiv.apply_symm_apply]
  rw [pathSuspensionC0Equiv_compute,← ht,pathSuspensionLiftCircle_apply]
  rfl

def doubleSuspensionMap (f : A →⋆ₙₐ[ℂ] B) (hf : Continuous f) :
    PathSuspension (PathSuspension A) →⋆ₙₐ[ℂ] PathSuspension (PathSuspension B) :=
  suspensionMap (A:=PathSuspension A) (B:=PathSuspension B) (suspensionMap f hf) (suspensionMap_continuous f hf)

theorem pathDoubleSuspensionC0Equiv_natural (f : A →⋆ₙₐ[ℂ] B) (hf : Continuous f) (v : PathSuspension (PathSuspension A)) :
    pathDoubleSuspensionC0Equiv (A:=B) (doubleSuspensionMap f hf v)=
      postcomposeC0 f hf (pathDoubleSuspensionC0Equiv (A:=A) v) := by
  apply ZeroAtInftyContinuousMap.ext
  intro z
  let x : ℝ := z.1
  let y : ℝ := z.2
  have h : ∃ t : unitInterval, intervalToCircle t=realLoopCompactification (x:OnePoint ℝ) :=
    intervalToCircle_surjective (realLoopCompactification (x:OnePoint ℝ))
  let t := Classical.choose h
  have ht := Classical.choose_spec h
  have h₁ := pathDoubleSuspensionC0Equiv_compute (A:=B) (doubleSuspensionMap f hf v) x y t ht
  have h₂ := pathDoubleSuspensionC0Equiv_compute (A:=A) v x y t ht
  have h₃ := congrArg (fun w : C₀(ℝ,B) => w y) (pathSuspensionC0Equiv_natural f hf (v.val t))
  exact h₁.trans (h₃.trans (congrArg f h₂.symm))

end Novikov.Banach
