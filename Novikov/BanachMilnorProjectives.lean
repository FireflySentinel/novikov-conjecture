module

public import Novikov.BanachMilnor
public import Mathlib.Data.Matrix.ColumnRowPartitioned

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix

namespace Novikov.Banach

section Embeddings

variable {R : Type*} [Ring R] {ι κ : Type*} [Fintype ι] [Fintype κ]

def firstEmbed (p : Matrix ι ι R) : Matrix ((ι⊕κ)⊕(ι⊕κ)) ι R := fromRows (fromRows p 0) 0
def firstRetract (p : Matrix ι ι R) : Matrix ι ((ι⊕κ)⊕(ι⊕κ)) R := fromCols (fromCols p 0) 0
def secondEmbed (q : Matrix κ κ R) : Matrix ((ι⊕κ)⊕(ι⊕κ)) κ R := fromRows (fromRows 0 q) 0
def secondRetract (q : Matrix κ κ R) : Matrix κ ((ι⊕κ)⊕(ι⊕κ)) R := fromCols (fromCols 0 q) 0

omit [Fintype κ] in
theorem firstEmbed_mul (p : Matrix ι ι R) (hp : p*p=p) : firstEmbed (κ:=κ) p*p=firstEmbed p := by
  simp [firstEmbed,fromRows_mul,hp]

omit [Fintype ι] in
theorem secondEmbed_mul (q : Matrix κ κ R) (hq : q*q=q) : secondEmbed (ι:=ι) q*q=secondEmbed q := by
  simp [secondEmbed,fromRows_mul,hq]

omit [Fintype κ] in
theorem firstRetract_mul (p : Matrix ι ι R) (hp : p*p=p) : p*firstRetract (κ:=κ) p=firstRetract p := by
  simp [firstRetract,mul_fromCols,hp]

omit [Fintype ι] in
theorem secondRetract_mul (q : Matrix κ κ R) (hq : q*q=q) : q*secondRetract (ι:=ι) q=secondRetract q := by
  simp [secondRetract,mul_fromCols,hq]

theorem firstRetract_embed (p : Matrix ι ι R) (hp : p*p=p) : firstRetract (κ:=κ) p*firstEmbed p=p := by
  unfold firstEmbed firstRetract
  rw [fromCols_mul_fromRows,fromCols_mul_fromRows]
  simp only [Matrix.zero_mul,add_zero,hp]

theorem secondRetract_embed (q : Matrix κ κ R) (hq : q*q=q) : secondRetract (ι:=ι) q*secondEmbed q=q := by
  unfold secondEmbed secondRetract
  rw [fromCols_mul_fromRows,fromCols_mul_fromRows]
  simp only [Matrix.zero_mul,zero_add,add_zero,hq]

omit [Fintype κ] in
theorem firstEmbed_retract (p : Matrix ι ι R) (hp : p*p=p) : firstEmbed (κ:=κ) p*firstRetract p=firstPad (firstPad p) := by
  unfold firstEmbed firstRetract
  rw [fromRows_mul_fromCols,fromRows_mul_fromCols]
  simp only [Matrix.zero_mul,Matrix.mul_zero,hp,firstPad]

omit [Fintype ι] in
theorem secondEmbed_retract (q : Matrix κ κ R) (hq : q*q=q) : secondEmbed (ι:=ι) q*secondRetract q=firstPad (secondPad q) := by
  unfold secondEmbed secondRetract
  rw [fromRows_mul_fromCols,fromRows_mul_fromCols]
  simp only [Matrix.zero_mul,Matrix.mul_zero,hq,firstPad,secondPad]

variable [DecidableEq ι] [DecidableEq κ]

theorem exchange_firstEmbed {p : Matrix ι ι R} {q : Matrix κ κ R} (hp : p*p=p) (e : IdempotentIsomorphism p q) :
    fromBlocks (projectiveExchange e) 0 0 (projectiveExchange e)*firstEmbed p=secondEmbed q*e.forward := by
  unfold firstEmbed secondEmbed projectiveExchange
  rw [fromBlocks_mul_fromRows,fromBlocks_mul_fromRows]
  simp [Matrix.sub_mul,hp,e.forward_right,e.forward_left]

def idempotentIsoOfProducts {p : Matrix ι ι R} {q : Matrix κ κ R} (u : Matrix κ ι R) (v : Matrix ι κ R)
    (hu : u*p=u) (hv : p*v=v) (huv : u*v=q) (hvu : v*u=p) : IdempotentIsomorphism p q where
  forward := u
  backward := v
  forward_left := by rw [← huv,Matrix.mul_assoc,hvu,hu]
  forward_right := hu
  backward_left := hv
  backward_right := by rw [← huv,← Matrix.mul_assoc,hvu,hv]
  backward_forward := hvu
  forward_backward := huv

omit [DecidableEq ι] [DecidableEq κ] in
def IdempotentIsomorphism.map {S : Type*} [Ring S] {p : Matrix ι ι R} {q : Matrix κ κ R}
    (e : IdempotentIsomorphism p q) (f : R →+* S) : IdempotentIsomorphism (p.map f) (q.map f) where
  forward := e.forward.map f
  backward := e.backward.map f
  forward_left := by rw [← Matrix.map_mul,e.forward_left]
  forward_right := by rw [← Matrix.map_mul,e.forward_right]
  backward_left := by rw [← Matrix.map_mul,e.backward_left]
  backward_right := by rw [← Matrix.map_mul,e.backward_right]
  backward_forward := by rw [← Matrix.map_mul,e.backward_forward]
  forward_backward := by rw [← Matrix.map_mul,e.forward_backward]

section Compatibility

variable {ι' κ' c c' : Type*} [Fintype ι'] [Fintype κ'] [Fintype c] [Fintype c']
  {p : Matrix ι ι R} {q : Matrix κ κ R} {r : Matrix c c R}
  {p' : Matrix ι' ι' R} {q' : Matrix κ' κ' R} {r' : Matrix c' c' R}

omit [DecidableEq ι] [DecidableEq κ] in
theorem compatible_inverse (a : IdempotentIsomorphism p r) (b : IdempotentIsomorphism q r)
    (e : IdempotentIsomorphism p q) (h : a.forward=b.forward*e.forward) :
    a.backward=e.backward*b.backward := by
  calc
    a.backward=e.backward*(e.forward*a.backward) := by
      rw [← Matrix.mul_assoc,e.backward_forward,a.backward_left]
    _=e.backward*(b.backward*(a.forward*a.backward)) := by
      have he : b.backward*a.forward=e.forward := by
        rw [h,← Matrix.mul_assoc,b.backward_forward,e.forward_left]
      rw [← Matrix.mul_assoc b.backward,he]
    _=e.backward*b.backward := by rw [a.forward_backward,b.backward_right]

omit [DecidableEq ι] [DecidableEq κ] in
theorem compatible_morphism_transport (a : IdempotentIsomorphism p r) (b : IdempotentIsomorphism q r)
    (e : IdempotentIsomorphism p q) (h : a.forward=b.forward*e.forward)
    (a' : IdempotentIsomorphism p' r') (b' : IdempotentIsomorphism q' r') (e' : IdempotentIsomorphism p' q')
    (h' : a'.forward=b'.forward*e'.forward) (x : Matrix ι' ι R) (y : Matrix κ' κ R)
    (hy : y*q=y) (hd : e'.forward*x=y*e.forward) :
    a'.forward*x*a.backward=b'.forward*y*b.backward := by
  rw [h',compatible_inverse a b e h]
  calc
    (b'.forward*e'.forward)*x*(e.backward*b.backward)=
        b'.forward*((e'.forward*x)*e.backward)*b.backward := by simp only [Matrix.mul_assoc]
    _=_ := by rw [hd,Matrix.mul_assoc y,e.forward_backward,hy]

omit [DecidableEq ι] [DecidableEq κ] in
theorem compatible_morphism_transport_of_equal {s : Matrix c c R} {s' : Matrix c' c' R}
    (a : IdempotentIsomorphism p r) (b : IdempotentIsomorphism q s)
    (e : IdempotentIsomorphism p q) (hs : r=s) (h : a.forward=b.forward*e.forward)
    (a' : IdempotentIsomorphism p' r') (b' : IdempotentIsomorphism q' s') (e' : IdempotentIsomorphism p' q')
    (hs' : r'=s') (h' : a'.forward=b'.forward*e'.forward) (x : Matrix ι' ι R) (y : Matrix κ' κ R)
    (hy : y*q=y) (hd : e'.forward*x=y*e.forward) :
    a'.forward*x*a.backward=b'.forward*y*b.backward := by
  subst s
  subst s'
  exact compatible_morphism_transport a b e h a' b' e' h' x y hy hd

end Compatibility

end Embeddings

section Patch

variable {A B D : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
  [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  [Ring D] [StarRing D] [Algebra ℂ D] [StarModule ℂ D]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [StarModule ℂ D] in
theorem exists_gluedProjective (f : A →⋆ₐ[ℂ] D) (g : B →⋆ₐ[ℂ] D)
    (hf : Function.Surjective f) (p : Matrix ι ι A) (q : Matrix κ κ B)
    (hp : p*p=p) (hq : q*q=q) (e : IdempotentIsomorphism (p.map f) (q.map g)) :
    ∃ (r : Matrix ((ι⊕κ)⊕(ι⊕κ)) ((ι⊕κ)⊕(ι⊕κ)) (milnorPullback f g)), r*r=r ∧
      ∃ (a : IdempotentIsomorphism p (r.map (milnorLeft f g)))
        (b : IdempotentIsomorphism q (r.map (milnorRight f g))),
        a.forward.map f=b.forward.map g*e.forward := by
  obtain ⟨r,U,V,hr,huv,hvu,hl,hh,hU,_hV⟩ := exists_milnor_idempotent_with_lifts f g hf p q hp hq e
  let u : Matrix ((ι⊕κ)⊕(ι⊕κ)) ι A := U*firstEmbed (κ:=κ) p
  let v : Matrix ι ((ι⊕κ)⊕(ι⊕κ)) A := firstRetract p*V
  have h1 : u*p=u := by dsimp only [u]; rw [Matrix.mul_assoc,firstEmbed_mul p hp]
  have h2 : p*v=v := by dsimp only [v]; rw [← Matrix.mul_assoc,firstRetract_mul p hp]
  have h3 : u*v=r.map (milnorLeft f g) := by
    dsimp only [u,v]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc (firstEmbed p),firstEmbed_retract p hp,← Matrix.mul_assoc,hl]
  have h4 : v*u=p := by
    dsimp only [u,v]
    rw [Matrix.mul_assoc,← Matrix.mul_assoc V,hvu,Matrix.one_mul,firstRetract_embed p hp]
  let a := idempotentIsoOfProducts u v h1 h2 h3 h4
  let b := idempotentIsoOfProducts (secondEmbed (ι:=ι) q) (secondRetract q)
    (secondEmbed_mul q hq) (secondRetract_mul q hq) ((secondEmbed_retract q hq).trans hh.symm) (secondRetract_embed q hq)
  refine ⟨r,hr,a,b,?_⟩
  change (U*firstEmbed p).map f=(secondEmbed q).map g*e.forward
  rw [Matrix.map_mul,hU]
  have h₁ : (firstEmbed (κ:=κ) p).map f=firstEmbed (p.map f) := by
    ext i j
    rcases i with (_|_)|_ <;> simp only [firstEmbed,Matrix.map_apply,fromRows_apply_inl,fromRows_apply_inr,Matrix.zero_apply,map_zero]
  have h₂ : (secondEmbed (ι:=ι) q).map g=secondEmbed (q.map g) := by
    ext i j
    rcases i with (_|_)|_ <;> simp only [secondEmbed,Matrix.map_apply,fromRows_apply_inl,fromRows_apply_inr,Matrix.zero_apply,map_zero]
  rw [h₁,h₂]
  exact exchange_firstEmbed (by rw [← Matrix.map_mul,hp]) e

end Patch

end Novikov.Banach
