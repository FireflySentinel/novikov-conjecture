module

public import Novikov.BanachDoubleSuspensionAlgebra
public import Novikov.BottReducedSuspensionNaturality

@[expose] public section

noncomputable section

open scoped Classical ZeroAtInfty

namespace Novikov.Banach

open Novikov.BottIndex Novikov.Cut Novikov.KK Novikov.BottPeriodicity

section Naturality

variable {U V X Y : Type*}
  [NonUnitalRing U] [Module ℂ U] [IsScalarTower ℂ U U] [SMulCommClass ℂ U U] [StarRing U] [StarModule ℂ U]
  [NonUnitalRing V] [Module ℂ V] [IsScalarTower ℂ V V] [SMulCommClass ℂ V V] [StarRing V] [StarModule ℂ V]
  [NonUnitalRing X] [Module ℂ X] [IsScalarTower ℂ X X] [SMulCommClass ℂ X X] [StarRing X] [StarModule ℂ X]
  [NonUnitalRing Y] [Module ℂ Y] [IsScalarTower ℂ Y Y] [SMulCommClass ℂ Y Y] [StarRing Y] [StarModule ℂ Y]

theorem reducedWittEquiv_natural_of_commute (f : U →⋆ₙₐ[ℂ] V) (g : X →⋆ₙₐ[ℂ] Y)
    (e : U ≃⋆ₐ[ℂ] X) (e' : V ≃⋆ₐ[ℂ] Y)
    (h : (NonUnitalStarAlgHom.ofClass e').comp f=g.comp (NonUnitalStarAlgHom.ofClass e))
    (v : ReducedRationalWitt U) : reducedRationalWittEquiv e' (reducedRationalWittMap f v)=
      reducedRationalWittMap g (reducedRationalWittEquiv e v) := by
  rw [reducedRationalWittEquiv_apply,reducedRationalWittEquiv_apply,← AddMonoidHom.comp_apply,
    ← AddMonoidHom.comp_apply,← reducedRationalWittMap_comp,← reducedRationalWittMap_comp,h]

end Naturality

theorem conjugatedAddEquiv_natural {U V X Y W Z : Type*}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup X] [AddCommGroup Y] [AddCommGroup W] [AddCommGroup Z]
    (f : U →+ V) (g : X →+ Y) (p : U ≃+ X) (q : V ≃+ Y) (e : W ≃+ X) (e' : Z ≃+ Y) (m : W →+ Z)
    (h₁ : ∀ w, e' (m w)=g (e w)) (h₂ : ∀ u, g (p u)=q (f u)) (a : U) :
    m ((p.trans e.symm) a)=(q.trans e'.symm) (f a) := by
  apply e'.injective
  simp only [AddEquiv.trans_apply,h₁,AddEquiv.apply_symm_apply,h₂]

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [StarRing A] [ContinuousStar A] [StarModule ℂ A]

variable {B : Type*} [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  [StarRing B] [ContinuousStar B] [StarModule ℂ B]

def doubleSuspensionWittEquiv : ReducedRationalWitt (PathSuspension (PathSuspension A)) ≃+ ReducedRationalWitt C₀(ℝ×ℝ,A) :=
  reducedRationalWittEquiv (A:=PathSuspension (PathSuspension A)) (B:=C₀(ℝ×ℝ,A)) (pathDoubleSuspensionC0Equiv (A:=A))

def doubleSuspensionWittMap (f : A →⋆ₙₐ[ℂ] B) (hf : Continuous f) :
    ReducedRationalWitt (PathSuspension (PathSuspension A)) →+ ReducedRationalWitt (PathSuspension (PathSuspension B)) :=
  reducedRationalWittMap (A:=PathSuspension (PathSuspension A)) (B:=PathSuspension (PathSuspension B)) (doubleSuspensionMap f hf)

theorem pathDoubleSuspensionWitt_natural (f : A →⋆ₙₐ[ℂ] B) (hf : Continuous f)
    (v : ReducedRationalWitt (PathSuspension (PathSuspension A))) :
    doubleSuspensionWittEquiv (A:=B) (doubleSuspensionWittMap f hf v)=
      reducedRationalWittMap (postcomposeC0 f hf) (doubleSuspensionWittEquiv (A:=A) v) :=
  reducedWittEquiv_natural_of_commute (U:=PathSuspension (PathSuspension A)) (V:=PathSuspension (PathSuspension B))
    (X:=C₀(ℝ×ℝ,A)) (Y:=C₀(ℝ×ℝ,B)) (doubleSuspensionMap f hf) (postcomposeC0 f hf)
    (pathDoubleSuspensionC0Equiv (A:=A)) (pathDoubleSuspensionC0Equiv (A:=B))
    (NonUnitalStarAlgHom.ext (pathDoubleSuspensionC0Equiv_natural f hf)) v

variable [CompleteSpace A] [CompleteSpace B]

def pathBottEquiv {δ : ℝ} (hδ : 0<δ) : ReducedRationalWitt A ≃+ ReducedRationalWitt (PathSuspension (PathSuspension A)) :=
  (reducedBottSuspensionEquiv hδ).trans (doubleSuspensionWittEquiv (A:=A)).symm

theorem pathBottEquiv_natural (f : A →⋆ₙₐ[ℂ] B) (hf : Continuous f) {δ : ℝ} (hδ : 0<δ) (a : ReducedRationalWitt A) :
    doubleSuspensionWittMap f hf (pathBottEquiv (A:=A) hδ a)=
      pathBottEquiv (A:=B) hδ (reducedRationalWittMap f a) :=
  conjugatedAddEquiv_natural (U:=ReducedRationalWitt A) (V:=ReducedRationalWitt B)
    (X:=ReducedRationalWitt C₀(ℝ×ℝ,A)) (Y:=ReducedRationalWitt C₀(ℝ×ℝ,B))
    (W:=ReducedRationalWitt (PathSuspension (PathSuspension A))) (Z:=ReducedRationalWitt (PathSuspension (PathSuspension B)))
    (reducedRationalWittMap f) (reducedRationalWittMap (postcomposeC0 f hf))
    (reducedBottSuspensionEquiv (A:=A) hδ) (reducedBottSuspensionEquiv (A:=B) hδ)
    (doubleSuspensionWittEquiv (A:=A)) (doubleSuspensionWittEquiv (A:=B)) (doubleSuspensionWittMap f hf)
    (pathDoubleSuspensionWitt_natural f hf) (reducedBottSuspensionEquiv_natural f hf hδ) a

end Novikov.Banach
