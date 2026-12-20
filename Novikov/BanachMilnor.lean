module

public import Novikov.DoubledLift
public import Mathlib.Algebra.Star.Subalgebra
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

noncomputable section

open Matrix Set
open scoped Classical Matrix

namespace Novikov.Banach

variable {A B D : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D]

def milnorPullback (f : A →⋆ₐ[ℂ] D) (g : B →⋆ₐ[ℂ] D) : StarSubalgebra ℂ (A×B) where
  carrier := {v | f v.1=g v.2}
  zero_mem' := by change f 0=g 0; rw [map_zero,map_zero]
  add_mem' {a b} ha hb := by
    change f a.1=g a.2 at ha
    change f b.1=g b.2 at hb
    change f (a.1+b.1)=g (a.2+b.2)
    rw [map_add,map_add,ha,hb]
  one_mem' := by change f 1=g 1; rw [map_one,map_one]
  mul_mem' {a b} ha hb := by
    change f a.1=g a.2 at ha
    change f b.1=g b.2 at hb
    change f (a.1*b.1)=g (a.2*b.2)
    rw [map_mul,map_mul,ha,hb]
  algebraMap_mem' r := by
    change f (algebraMap ℂ A r)=g (algebraMap ℂ B r)
    exact (f.commutes r).trans (g.commutes r).symm
  star_mem' {a} ha := by
    change f a.1=g a.2 at ha
    change f (star a.1)=g (star a.2)
    rw [map_star,map_star,ha]

def milnorLeft (f : A →⋆ₐ[ℂ] D) (g : B →⋆ₐ[ℂ] D) : milnorPullback f g →⋆ₐ[ℂ] A :=
  (StarAlgHom.fst ℂ A B).comp (milnorPullback f g).subtype

def milnorRight (f : A →⋆ₐ[ℂ] D) (g : B →⋆ₐ[ℂ] D) : milnorPullback f g →⋆ₐ[ℂ] B :=
  (StarAlgHom.snd ℂ A B).comp (milnorPullback f g).subtype

section Matrices

variable {ι κ : Type*} (f : A →⋆ₐ[ℂ] D) (g : B →⋆ₐ[ℂ] D)

def milnorMatrix (p : Matrix ι κ A) (q : Matrix ι κ B) (h : p.map f=q.map g) :
    Matrix ι κ (milnorPullback f g) :=
  fun i j => ⟨(p i j,q i j),congrFun (congrFun h i) j⟩

omit [StarModule ℂ D] in
theorem milnorMatrix_joint_injective : Function.Injective
    (fun r : Matrix ι κ (milnorPullback f g) => (r.map (milnorLeft f g),r.map (milnorRight f g))) := by
  intro r s h
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  apply Prod.ext
  · exact congrFun (congrFun (congrArg Prod.fst h) i) j
  · exact congrFun (congrFun (congrArg Prod.snd h) i) j

omit [StarModule ℂ D] in
theorem existsUnique_milnor_projectiveMorphism [Fintype ι] [Fintype κ]
    (p : Matrix ι ι (milnorPullback f g)) (q : Matrix κ κ (milnorPullback f g))
    (a : Matrix κ ι A) (b : Matrix κ ι B) (h : a.map f=b.map g)
    (ha : q.map (milnorLeft f g)*a*p.map (milnorLeft f g)=a)
    (hb : q.map (milnorRight f g)*b*p.map (milnorRight f g)=b) :
    ∃! r : Matrix κ ι (milnorPullback f g),
      r.map (milnorLeft f g)=a ∧ r.map (milnorRight f g)=b ∧ q*r*p=r := by
  let r := milnorMatrix f g a b h
  have hr : q*r*p=r := by
    apply milnorMatrix_joint_injective f g
    apply Prod.ext
    · change (q*r*p).map (milnorLeft f g)=r.map (milnorLeft f g)
      rw [Matrix.map_mul,Matrix.map_mul]
      exact ha
    · change (q*r*p).map (milnorRight f g)=r.map (milnorRight f g)
      rw [Matrix.map_mul,Matrix.map_mul]
      exact hb
  refine ⟨r,⟨rfl,rfl,hr⟩,?_⟩
  intro s hs
  apply milnorMatrix_joint_injective f g
  exact Prod.ext hs.1 hs.2.1

end Matrices

section Exchange

variable {R ι κ : Type*} [Ring R] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def firstPad (p : Matrix ι ι R) : Matrix (ι⊕κ) (ι⊕κ) R := fromBlocks p 0 0 0

def secondPad (q : Matrix κ κ R) : Matrix (ι⊕κ) (ι⊕κ) R := fromBlocks 0 0 0 q

omit [DecidableEq ι] in
theorem firstPad_sq (p : Matrix ι ι R) (hp : p*p=p) :
    firstPad (κ:=κ) p*firstPad (κ:=κ) p=firstPad (κ:=κ) p := by
  simp [firstPad,fromBlocks_multiply,hp]

omit [DecidableEq κ] in
theorem secondPad_sq (q : Matrix κ κ R) (hq : q*q=q) :
    secondPad (ι:=ι) q*secondPad (ι:=ι) q=secondPad (ι:=ι) q := by
  simp [secondPad,fromBlocks_multiply,hq]

structure IdempotentIsomorphism (p : Matrix ι ι R) (q : Matrix κ κ R) where
  forward : Matrix κ ι R
  backward : Matrix ι κ R
  forward_left : q*forward=forward
  forward_right : forward*p=forward
  backward_left : p*backward=backward
  backward_right : backward*q=backward
  backward_forward : backward*forward=p
  forward_backward : forward*backward=q

def projectiveExchange {p : Matrix ι ι R} {q : Matrix κ κ R} (e : IdempotentIsomorphism p q) :
    Matrix (ι⊕κ) (ι⊕κ) R := fromBlocks (1-p) e.backward e.forward (1-q)

theorem projectiveExchange_sq {p : Matrix ι ι R} {q : Matrix κ κ R} (hp : p*p=p) (hq : q*q=q)
    (e : IdempotentIsomorphism p q) : projectiveExchange e*projectiveExchange e=1 := by
  have hp' : (1-p)*(1-p)=1-p := by simp [Matrix.sub_mul,Matrix.mul_sub,hp]
  have hq' : (1-q)*(1-q)=1-q := by simp [Matrix.sub_mul,Matrix.mul_sub,hq]
  simp [projectiveExchange,fromBlocks_multiply,hp',hq',e.backward_forward,e.forward_backward,
    Matrix.sub_mul,Matrix.mul_sub,e.forward_left,e.forward_right,e.backward_left,e.backward_right,fromBlocks_one]

theorem projectiveExchange_transports {p : Matrix ι ι R} {q : Matrix κ κ R}
    (hp : p*p=p) (e : IdempotentIsomorphism p q) :
    projectiveExchange e * firstPad p * projectiveExchange e=secondPad q := by
  simp [projectiveExchange,firstPad,secondPad,fromBlocks_multiply,Matrix.sub_mul,Matrix.mul_sub,
    hp,e.forward_right,e.forward_backward]

end Exchange

section Patch

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [StarModule ℂ D] in
theorem exists_milnor_idempotent_with_lifts (f : A →⋆ₐ[ℂ] D) (g : B →⋆ₐ[ℂ] D)
    (hf : Function.Surjective f) (p : Matrix ι ι A) (q : Matrix κ κ B)
    (hp : p*p=p) (hq : q*q=q)
    (e : IdempotentIsomorphism (p.map f) (q.map g)) :
    ∃ (r : Matrix ((ι⊕κ)⊕(ι⊕κ)) ((ι⊕κ)⊕(ι⊕κ)) (milnorPullback f g))
      (U V : Matrix ((ι⊕κ)⊕(ι⊕κ)) ((ι⊕κ)⊕(ι⊕κ)) A),
      r*r=r ∧ U*V=1 ∧ V*U=1 ∧
      r.map (milnorLeft f g)=U*firstPad (firstPad p)*V ∧
      r.map (milnorRight f g)=firstPad (secondPad q) ∧
      U.map f=fromBlocks (projectiveExchange e) 0 0 (projectiveExchange e) ∧
      V.map f=fromBlocks (projectiveExchange e) 0 0 (projectiveExchange e) := by
  let a : A →⋆ₙ+* D := NonUnitalStarRingHom.ofClass f
  let b : B →⋆ₙ+* D := NonUnitalStarRingHom.ofClass g
  have ha : a 1=1 := map_one f
  let X : Matrix (ι⊕κ) (ι⊕κ) A := fun i j => Classical.choose (hf (projectiveExchange e i j))
  have hX : X.map a=projectiveExchange e := by
    ext i j
    exact Classical.choose_spec (hf (projectiveExchange e i j))
  have hpD : p.map a*p.map a=p.map a := by rw [← Matrix.map_mul,hp]
  have hqD : q.map b*q.map b=q.map b := by rw [← Matrix.map_mul,hq]
  have he : X.map a * X.map a=1 := by rw [hX]; exact projectiveExchange_sq hpD hqD e
  let U := LTheory.doubledLiftMatrix X
  let V := LTheory.doubledLiftInverse X
  have hUV : U*V=1 := LTheory.doubledLift_mul X
  have hVU : V*U=1 := LTheory.doubledLift_inverse_mul X
  let P : Matrix ((ι⊕κ)⊕(ι⊕κ)) ((ι⊕κ)⊕(ι⊕κ)) A := firstPad (firstPad p)
  let Q : Matrix ((ι⊕κ)⊕(ι⊕κ)) ((ι⊕κ)⊕(ι⊕κ)) B := firstPad (secondPad q)
  let Z := U*P*V
  have hP : P*P=P := firstPad_sq _ (firstPad_sq p hp)
  have hQ : Q*Q=Q := firstPad_sq _ (secondPad_sq q hq)
  have hZ : Z*Z=Z := by
    change (U*P*V)*(U*P*V)=U*P*V
    calc
      _ = U*P*(V*U)*P*V := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hVU,Matrix.mul_one,Matrix.mul_assoc U,hP]
  have hUZ : U.map a=fromBlocks (projectiveExchange e) 0 0 (projectiveExchange e) := by
    change (LTheory.doubledLiftMatrix X).map a=_
    rw [LTheory.map_doubledLiftMatrix a ha X he,hX]
  have hVZ : V.map a=fromBlocks (projectiveExchange e) 0 0 (projectiveExchange e) := by
    change (LTheory.doubledLiftInverse X).map a=_
    rw [LTheory.map_doubledLiftInverse a ha X he,hX]
  have hcompat : Z.map a=Q.map b := by
    change (U*P*V).map a=_
    rw [Matrix.map_mul,Matrix.map_mul,hUZ,hVZ]
    simp [P,Q,firstPad,secondPad,Matrix.fromBlocks_map,fromBlocks_multiply,map_zero]
    exact projectiveExchange_transports hpD e
  let r : Matrix ((ι⊕κ)⊕(ι⊕κ)) ((ι⊕κ)⊕(ι⊕κ)) (milnorPullback f g) :=
    milnorMatrix f g Z Q hcompat
  refine ⟨r,U,V,?_,hUV,hVU,rfl,rfl,hUZ,hVZ⟩
  apply Matrix.ext
  intro i j
  apply Subtype.ext
  apply Prod.ext
  · have hleft : (r*r).map (milnorLeft f g)=r.map (milnorLeft f g) := by
      rw [Matrix.map_mul]
      exact hZ
    exact congrFun (congrFun hleft i) j
  · have hright : (r*r).map (milnorRight f g)=r.map (milnorRight f g) := by
      rw [Matrix.map_mul]
      exact hQ
    exact congrFun (congrFun hright i) j

omit [StarModule ℂ D] in
theorem exists_milnor_idempotent (f : A →⋆ₐ[ℂ] D) (g : B →⋆ₐ[ℂ] D)
    (hf : Function.Surjective f) (p : Matrix ι ι A) (q : Matrix κ κ B)
    (hp : p*p=p) (hq : q*q=q) (e : IdempotentIsomorphism (p.map f) (q.map g)) :
    ∃ (r : Matrix ((ι⊕κ)⊕(ι⊕κ)) ((ι⊕κ)⊕(ι⊕κ)) (milnorPullback f g))
      (U V : Matrix ((ι⊕κ)⊕(ι⊕κ)) ((ι⊕κ)⊕(ι⊕κ)) A),
      r*r=r ∧ U*V=1 ∧ V*U=1 ∧
      r.map (milnorLeft f g)=U*firstPad (firstPad p)*V ∧
      r.map (milnorRight f g)=firstPad (secondPad q) := by
  obtain ⟨r,U,V,hr,hu,hv,hl,hh,_,_⟩ := exists_milnor_idempotent_with_lifts f g hf p q hp hq e
  exact ⟨r,U,V,hr,hu,hv,hl,hh⟩

end Patch

end Novikov.Banach
