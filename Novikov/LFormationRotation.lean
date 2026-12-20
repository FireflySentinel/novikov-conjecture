module

public import Novikov.LFormationRealScale
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive Filter
open scoped Classical Topology

namespace Novikov

open Banach ProjectiveLFunctor AdditiveAdjoint

variable {R : Type} [Ring R] [Algebra ℂ R] [StarRing R] [StarModule ℂ R]
  (E : Karoubi (RingFree R))

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

abbrev formationRotationHom (c s : ℝ) : E⊞E⟶E⊞E :=
  biprod.desc (formationRealScale c biprod.inl+formationRealScale s biprod.inr)
    (formationRealScale (-s) biprod.inl+formationRealScale c biprod.inr)

omit [StarModule ℂ R] [StarRing R] in
theorem formationRotationHom_inl (c s : ℝ) :
    biprod.inl≫formationRotationHom E c s=
      formationRealScale c biprod.inl+formationRealScale s biprod.inr := biprod.inl_desc _ _

omit [StarModule ℂ R] [StarRing R] in
theorem formationRotationHom_inr (c s : ℝ) :
    biprod.inr≫formationRotationHom E c s=
      formationRealScale (-s) biprod.inl+formationRealScale c biprod.inr := biprod.inr_desc _ _

omit [StarModule ℂ R] [StarRing R] in
theorem formationRotationHom_fst (c s : ℝ) :
    formationRotationHom E c s≫biprod.fst=
      formationRealScale c biprod.fst+formationRealScale (-s) biprod.snd := by
  apply biprod.hom_ext'
  · rw [← Category.assoc,formationRotationHom_inl,add_comp,formationRealScale_comp,formationRealScale_comp,
      biprod.inl_fst,biprod.inr_fst,formationRealScale_zeroHom,add_zero,comp_add,comp_formationRealScale,
      comp_formationRealScale,biprod.inl_fst,biprod.inl_snd,formationRealScale_zeroHom,add_zero]
  · rw [← Category.assoc,formationRotationHom_inr,add_comp,formationRealScale_comp,formationRealScale_comp,
      biprod.inl_fst,biprod.inr_fst,formationRealScale_zeroHom,add_zero,comp_add,comp_formationRealScale,
      comp_formationRealScale,biprod.inr_fst,biprod.inr_snd,formationRealScale_zeroHom,zero_add]

omit [StarModule ℂ R] [StarRing R] in
theorem formationRotationHom_snd (c s : ℝ) :
    formationRotationHom E c s≫biprod.snd=
      formationRealScale s biprod.fst+formationRealScale c biprod.snd := by
  apply biprod.hom_ext'
  · rw [← Category.assoc,formationRotationHom_inl,add_comp,formationRealScale_comp,formationRealScale_comp,
      biprod.inl_snd,biprod.inr_snd,formationRealScale_zeroHom,zero_add,comp_add,comp_formationRealScale,
      comp_formationRealScale,biprod.inl_fst,biprod.inl_snd,formationRealScale_zeroHom,add_zero]
  · rw [← Category.assoc,formationRotationHom_inr,add_comp,formationRealScale_comp,formationRealScale_comp,
      biprod.inl_snd,biprod.inr_snd,formationRealScale_zeroHom,zero_add,comp_add,comp_formationRealScale,
      comp_formationRealScale,biprod.inr_fst,biprod.inr_snd,formationRealScale_zeroHom,zero_add]

omit [StarModule ℂ R] [StarRing R] in
theorem formationRotationHom_comp (c s x y : ℝ) :
    formationRotationHom E c s≫formationRotationHom E x y=
      formationRotationHom E (c*x-s*y) (c*y+s*x) := by
  apply biprod.hom_ext'
  · rw [← Category.assoc,formationRotationHom_inl,formationRotationHom_inl]
    simp only [add_comp,formationRealScale_comp,formationRotationHom_inl,formationRotationHom_inr,
      formationRealScale_add_hom,formationRealScale_mul]
    calc
      _ = (formationRealScale (c*x) (biprod.inl : E⟶E⊞E)+formationRealScale (s*(-y)) biprod.inl)+
        (formationRealScale (c*y) biprod.inr+formationRealScale (s*x) biprod.inr) := by abel
      _ = _ := by
        rw [formationRealScale_add,formationRealScale_add]
        congr 2
        ring
  · rw [← Category.assoc,formationRotationHom_inr,formationRotationHom_inr]
    simp only [add_comp,formationRealScale_comp,formationRotationHom_inl,formationRotationHom_inr,
      formationRealScale_add_hom,formationRealScale_mul]
    calc
      _ = (formationRealScale ((-s)*x) (biprod.inl : E⟶E⊞E)+formationRealScale (c*(-y)) biprod.inl)+
        (formationRealScale ((-s)*y) biprod.inr+formationRealScale (c*x) biprod.inr) := by abel
      _ = _ := by
        rw [formationRealScale_add,formationRealScale_add]
        congr 2 <;> ring

omit [StarModule ℂ R] [StarRing R] in
theorem formationRotationHom_id : formationRotationHom E 1 0=𝟙 _ := by
  apply biprod.hom_ext'
  · rw [formationRotationHom_inl,formationRealScale_one,formationRealScale_zero,add_zero,Category.comp_id]
  · rw [formationRotationHom_inr,neg_zero,formationRealScale_one,formationRealScale_zero,zero_add,Category.comp_id]

def formationRotationIso (t : ℝ) : E⊞E≅E⊞E where
  hom := formationRotationHom E (Real.cos t) (Real.sin t)
  inv := formationRotationHom E (Real.cos t) (-Real.sin t)
  hom_inv_id := by
    rw [formationRotationHom_comp]
    have h₁ : Real.cos t*Real.cos t-Real.sin t*(-Real.sin t)=1 := by
      nlinarith [Real.sin_sq_add_cos_sq t]
    have h₂ : Real.cos t*(-Real.sin t)+Real.sin t*Real.cos t=0 := by ring
    rw [h₁,h₂,formationRotationHom_id]
  inv_hom_id := by
    rw [formationRotationHom_comp]
    have h₁ : Real.cos t*Real.cos t-(-Real.sin t)*Real.sin t=1 := by
      nlinarith [Real.sin_sq_add_cos_sq t]
    have h₂ : Real.cos t*Real.sin t+(-Real.sin t)*Real.cos t=0 := by ring
    rw [h₁,h₂,formationRotationHom_id]

omit [StarModule ℂ R] [StarRing R] in
theorem formationRotationIso_zero : formationRotationIso E 0=Iso.refl _ := by
  apply Iso.ext
  change formationRotationHom E (Real.cos 0) (Real.sin 0)=𝟙 _
  rw [Real.cos_zero,Real.sin_zero,formationRotationHom_id]

omit [StarModule ℂ R] [StarRing R] in
theorem formationRotationIso_halfPi_inl :
    biprod.inl≫(formationRotationIso E (Real.pi/2)).hom=(biprod.inr : E⟶E⊞E) := by
  change biprod.inl≫formationRotationHom E (Real.cos (Real.pi/2)) (Real.sin (Real.pi/2))=_
  rw [Real.cos_pi_div_two,Real.sin_pi_div_two,formationRotationHom_inl,
    formationRealScale_zero,formationRealScale_one,zero_add]

omit [StarModule ℂ R] [StarRing R] in
theorem formationRotationIso_halfPi_inr :
    biprod.inr≫(formationRotationIso E (Real.pi/2)).hom=-(biprod.inl : E⟶E⊞E) := by
  change biprod.inr≫formationRotationHom E (Real.cos (Real.pi/2)) (Real.sin (Real.pi/2))=_
  rw [Real.cos_pi_div_two,Real.sin_pi_div_two,formationRotationHom_inr,
    formationRealScale_neg,formationRealScale_zero,formationRealScale_one,add_zero]

abbrev formationBlockPairing (J : projectiveDualObj (ringAdjoint R) E⟶E) :
    projectiveDualObj (ringAdjoint R) (E⊞E)⟶E⊞E :=
  projectiveAdjoint (ringAdjoint R) (biprod.inl : E⟶E⊞E)≫J≫biprod.inl+
    projectiveAdjoint (ringAdjoint R) (biprod.inr : E⟶E⊞E)≫J≫biprod.inr

theorem formationScaledPairing (J : projectiveDualObj (ringAdjoint R) E⟶E)
    (a b : ℝ) (l r : E⟶E⊞E) :
    projectiveAdjoint (ringAdjoint R) (formationRealScale a l)≫J≫formationRealScale b r =
      formationRealScale (a*b) (projectiveAdjoint (ringAdjoint R) l≫J≫r) := by
  rw [projectiveAdjoint_realScale,comp_formationRealScale,formationRealScale_comp,comp_formationRealScale,formationRealScale_mul]

theorem formationRotationHom_pairing (J : projectiveDualObj (ringAdjoint R) E⟶E) (c s : ℝ)
    (h : c*c+s*s=1) :
    projectiveAdjoint (ringAdjoint R) (formationRotationHom E c s)≫formationBlockPairing E J≫formationRotationHom E c s =
      formationBlockPairing E J := by
  let d := ringAdjoint R
  let l : E⟶E⊞E := biprod.inl
  let r : E⟶E⊞E := biprod.inr
  let A := projectiveAdjoint d l≫J≫l
  let B := projectiveAdjoint d r≫J≫r
  let X := projectiveAdjoint d l≫J≫r
  let Y := projectiveAdjoint d r≫J≫l
  let u := formationRotationHom E c s
  have hL : projectiveAdjoint d u≫(projectiveAdjoint d l≫J≫l)≫u=
      projectiveAdjoint d (l≫u)≫J≫(l≫u) := by rw [projectiveAdjoint_comp]; simp only [Category.assoc]
  have hR : projectiveAdjoint d u≫(projectiveAdjoint d r≫J≫r)≫u=
      projectiveAdjoint d (r≫u)≫J≫(r≫u) := by rw [projectiveAdjoint_comp]; simp only [Category.assoc]
  have h₁ : projectiveAdjoint d (l≫u)≫J≫(l≫u)=
        formationRealScale (c*c) A+formationRealScale (c*s) X+
        (formationRealScale (s*c) Y+formationRealScale (s*s) B) := by
    change projectiveAdjoint d (biprod.inl≫formationRotationHom E c s)≫J≫
      (biprod.inl≫formationRotationHom E c s)=_
    rw [formationRotationHom_inl]
    simp only [projectiveAdjoint_add,add_comp,comp_add,formationScaledPairing,d,A,B,X,Y,l,r]
    abel
  have h₂ : projectiveAdjoint d (r≫u)≫J≫(r≫u)=
        formationRealScale ((-s)*(-s)) A+formationRealScale ((-s)*c) X+
        (formationRealScale (c*(-s)) Y+formationRealScale (c*c) B) := by
    change projectiveAdjoint d (biprod.inr≫formationRotationHom E c s)≫J≫
      (biprod.inr≫formationRotationHom E c s)=_
    rw [formationRotationHom_inr]
    simp only [projectiveAdjoint_add,add_comp,comp_add,formationScaledPairing,d,A,B,X,Y,l,r]
    abel
  change projectiveAdjoint d u≫(A+B)≫u=A+B
  rw [add_comp,comp_add,hL,hR,h₁,h₂]
  calc
    _ = (formationRealScale (c*c) A+formationRealScale ((-s)*(-s)) A)+
      (formationRealScale (s*s) B+formationRealScale (c*c) B)+
      ((formationRealScale (c*s) X+formationRealScale ((-s)*c) X)+
        (formationRealScale (s*c) Y+formationRealScale (c*(-s)) Y)) := by abel
    _ = _ := by
      simp only [formationRealScale_add]
      have ha : c*c+(-s)*(-s)=1 := by linarith only [h,show (-s)*(-s)=s*s by ring]
      have hb : s*s+c*c=1 := by linarith
      have hx : c*s+(-s)*c=0 := by ring
      have hy : s*c+c*(-s)=0 := by ring
      rw [ha,hb,hx,hy,formationRealScale_one,formationRealScale_one,formationRealScale_zero,
        formationRealScale_zero,zero_add,add_zero]

theorem formationRotationIso_pairing (J : projectiveDualObj (ringAdjoint R) E⟶E) (t : ℝ) :
    projectiveAdjoint (ringAdjoint R) (formationRotationIso E t).hom≫formationBlockPairing E J≫(formationRotationIso E t).hom =
      formationBlockPairing E J :=
  formationRotationHom_pairing E J (Real.cos t) (Real.sin t) (by nlinarith [Real.sin_sq_add_cos_sq t])

section Continuous

variable {T : Type} [NormedRing T] [NormedAlgebra ℂ T] [StarRing T]
  (P₀ : Karoubi (RingFree T))

omit [StarRing T] in
theorem formationRotationIso_tendsto (t : ℝ) :
    MatrixHomTendsto (fun s => (formationRotationIso P₀ s).hom) (𝓝 t) (formationRotationIso P₀ t).hom :=
  MatrixHomTendsto_desc
    (MatrixHomTendsto_add (MatrixHomTendsto_realScale Real.continuous_cos.continuousAt.tendsto biprod.inl)
      (MatrixHomTendsto_realScale Real.continuous_sin.continuousAt.tendsto biprod.inr))
    (MatrixHomTendsto_add (MatrixHomTendsto_realScale Real.continuous_sin.neg.continuousAt.tendsto biprod.inl)
      (MatrixHomTendsto_realScale Real.continuous_cos.continuousAt.tendsto biprod.inr))

omit [StarRing T] in
theorem formationRotationIso_inv_tendsto (t : ℝ) :
    MatrixHomTendsto (fun s => (formationRotationIso P₀ s).inv) (𝓝 t) (formationRotationIso P₀ t).inv :=
  MatrixHomTendsto_desc
    (MatrixHomTendsto_add (MatrixHomTendsto_realScale Real.continuous_cos.continuousAt.tendsto biprod.inl)
      (MatrixHomTendsto_realScale Real.continuous_sin.neg.continuousAt.tendsto biprod.inr))
    (MatrixHomTendsto_add (MatrixHomTendsto_realScale Real.continuous_sin.neg.neg.continuousAt.tendsto biprod.inl)
      (MatrixHomTendsto_realScale Real.continuous_cos.continuousAt.tendsto biprod.inr))

end Continuous

end Novikov
