module

public import Novikov.ProductFundamentalPairing
public import Mathlib.LinearAlgebra.BilinearForm.TensorProduct

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex TensorProduct
open scoped Classical Simplicial TensorProduct

namespace Novikov

variable {d e : ℕ} (M : ClosedOrientedManifold.{0} d) (N : ClosedOrientedManifold.{0} e)

local instance manifoldHomologyFiniteM (p : ℕ) : FiniteDimensional ℚ (rationalHomology M.space p) :=
  M.rationalHomology_finiteDimensional p

local instance manifoldHomologyFiniteN (q : ℕ) : FiniteDimensional ℚ (rationalHomology N.space q) :=
  N.rationalHomology_finiteDimensional q

abbrev productCohomologyBlock (p q : ℕ) := rationalCohomology M.space p ⊗[ℚ] rationalCohomology N.space q

def productCohomologyKunneth (n : ℕ) :
    gradedBidegreeTotal (productCohomologyBlock M N) n ≃ₗ[ℚ] rationalCohomology (topologicalProduct M.space N.space) n :=
  singularCohomologyKunnethEquiv M.space N.space n

def productCohomologyInsert (n p q : ℕ) (h : p+q=n) :
    productCohomologyBlock M N p q →ₗ[ℚ] rationalCohomology (topologicalProduct M.space N.space) n :=
  (productCohomologyKunneth M N n).toLinearMap.comp (gradedBidegreeInsert (productCohomologyBlock M N) n p q h)

lemma productCohomologyInsert_tmul (n p q : ℕ) (h : p+q=n) (a : rationalCohomology M.space p) (b : rationalCohomology N.space q) :
    productCohomologyInsert M N n p q h (a ⊗ₜ[ℚ] b) = rationalCrossProductAt M.space N.space p q n h a b := by
  subst n
  exact singularCohomologyKunnethEquiv_cross M.space N.space p q a b

def productBlockPairing (p q i j : ℕ) (hd : p+i=d) (he : q+j=e) :
    productCohomologyBlock M N p q ≃ₗ[ℚ] Module.Dual ℚ (productCohomologyBlock M N i j) :=
  (TensorProduct.congr (rationalManifoldPairingEquiv M p i hd) (rationalManifoldPairingEquiv N q j he)).trans
    (TensorProduct.dualDistribEquiv ℚ (rationalCohomology M.space i) (rationalCohomology N.space j))

lemma productBlockPairing_tmul (p q i j : ℕ) (hd : p+i=d) (he : q+j=e)
    (a : rationalCohomology M.space p) (b : rationalCohomology N.space q)
    (c : rationalCohomology M.space i) (f : rationalCohomology N.space j) :
    productBlockPairing M N p q i j hd he (a ⊗ₜ[ℚ] b) (c ⊗ₜ[ℚ] f) =
      rationalManifoldPairing M p i hd a c * rationalManifoldPairing N q j he b f := by
  unfold productBlockPairing
  rw [LinearEquiv.trans_apply,TensorProduct.congr_tmul,TensorProduct.dualDistribEquiv_tmul_tmul,mul_comm]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem productRationalIntersectionForm_blocks (m : ℕ) (h : m+m=d+e) (p q i j : ℕ)
    (hp : p+q=m) (hi : i+j=m) (hd : p+i=d) (he : q+j=e)
    (a : productCohomologyBlock M N p q) (b : productCohomologyBlock M N i j) :
    productRationalIntersectionForm M N m h (productCohomologyInsert M N m p q hp a)
      (productCohomologyInsert M N m i j hi b) =
      (-1:ℚ)^(q*i) * productBlockPairing M N p q i j hd he a b := by
  induction a using TensorProduct.inductionOn with
  | tmul a c =>
    induction b using TensorProduct.inductionOn with
    | tmul b f =>
      rw [productCohomologyInsert_tmul,productCohomologyInsert_tmul,productBlockPairing_tmul]
      exact productRationalIntersectionForm_cross M N h p q i j hp hi hd he a c b f
    | add a b ha hb =>
      rw [map_add,map_add,map_add,mul_add,ha,hb]
  | add a c ha hc =>
    rw [map_add,map_add,LinearMap.add_apply,map_add,LinearMap.add_apply,mul_add,ha,hc]

set_option backward.isDefEq.respectTransparency false in
theorem productRationalIntersectionForm_blocks_off (m : ℕ) (h : m+m=d+e) (p q i j : ℕ)
    (hp : p+q=m) (hi : i+j=m) (hd : p+i≠d)
    (a : productCohomologyBlock M N p q) (b : productCohomologyBlock M N i j) :
    productRationalIntersectionForm M N m h (productCohomologyInsert M N m p q hp a)
      (productCohomologyInsert M N m i j hi b) = 0 := by
  induction a using TensorProduct.inductionOn with
  | tmul a c =>
    induction b using TensorProduct.inductionOn with
    | tmul b f =>
      rw [productCohomologyInsert_tmul,productCohomologyInsert_tmul]
      exact productRationalIntersectionForm_cross_off M N h p q i j hp hi hd a c b f
    | add a b ha hb => rw [map_add,map_add,ha,hb,zero_add]
  | add a c ha hc => rw [map_add,map_add,LinearMap.add_apply,ha,hc,zero_add]

lemma productCohomologyKunneth_sum (m : ℕ) (a : gradedBidegreeTotal (productCohomologyBlock M N) m) :
    productCohomologyKunneth M N m a =
      ∑ i : Fin (m+1), productCohomologyInsert M N m i.val (m-i.val) (by omega) (a i.val (m-i.val) ⟨by omega⟩) := by
  conv_lhs => rw [←gradedBidegreeTotal_sum (productCohomologyBlock M N) m a]
  rw [map_sum]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem productRationalIntersectionForm_block_eval (m : ℕ) (h : m+m=d+e)
    (p q i j : ℕ) (hp : p+q=m) (hi : i+j=m) (hd : p+i=d) (he : q+j=e)
    (a : gradedBidegreeTotal (productCohomologyBlock M N) m) (b : productCohomologyBlock M N i j) :
    productRationalIntersectionForm M N m h (productCohomologyKunneth M N m a)
      (productCohomologyInsert M N m i j hi b) =
      (-1:ℚ)^(q*i) * productBlockPairing M N p q i j hd he (a p q ⟨hp⟩) b := by
  let t : Fin (m+1) := ⟨p,by omega⟩
  rw [productCohomologyKunneth_sum,map_sum,LinearMap.sum_apply]
  rw [Finset.sum_eq_single t]
  · have hq : q=m-p := by omega
    subst q
    exact productRationalIntersectionForm_blocks M N m h p (m-p) i j hp hi hd he _ b
  · intro s hs hst
    have hne : s.val+i≠d := by
      intro heq
      apply hst
      apply Fin.ext
      dsimp [t]
      omega
    exact productRationalIntersectionForm_blocks_off M N m h s.val (m-s.val) i j (by omega) hi hne _ b
  · simp

lemma productCohomologyBlock_zero_left (p q : ℕ) (hp : d<p) (a : productCohomologyBlock M N p q) : a=0 := by
  let := M.compactPoincareDuality.2.1 p hp
  let : Subsingleton (rationalCohomology M.space p) := inferInstanceAs (Subsingleton (Module.Dual ℚ (rationalHomology M.space p)))
  exact Subsingleton.elim a 0

lemma productCohomologyBlock_zero_right (p q : ℕ) (hq : e<q) (a : productCohomologyBlock M N p q) : a=0 := by
  let := N.compactPoincareDuality.2.1 q hq
  let : Subsingleton (rationalCohomology N.space q) := inferInstanceAs (Subsingleton (Module.Dual ℚ (rationalHomology N.space q)))
  exact Subsingleton.elim a 0

set_option backward.isDefEq.respectTransparency false in
theorem productRationalIntersectionForm_nondegenerate (m : ℕ) (hm : m%2=0) (h : m+m=d+e) :
    (productRationalIntersectionForm M N m h).Nondegenerate := by
  have H := productRationalIntersectionForm_symmetric M N m hm h
  have hfirst (x : rationalCohomology (topologicalProduct M.space N.space) m)
      (hx : ∀ y, productRationalIntersectionForm M N m h x y = 0) : x=0 := by
    obtain ⟨a,rfl⟩ := (productCohomologyKunneth M N m).surjective x
    rw [←map_zero (productCohomologyKunneth M N m)]
    apply congrArg (productCohomologyKunneth M N m)
    funext p q hp
    by_cases hd : p≤d
    · by_cases he : q≤e
      · let i := d-p
        let j := e-q
        have hi : i+j=m := by dsimp [i,j]; have := hp.down; omega
        have hd' : p+i=d := by dsimp [i]; omega
        have he' : q+j=e := by dsimp [j]; omega
        rw [show (0 : gradedBidegreeTotal (productCohomologyBlock M N) m) p q hp = 0 from rfl]
        apply (productBlockPairing M N p q i j hd' he').injective
        rw [map_zero]
        apply LinearMap.ext
        intro b
        have hz := hx (productCohomologyInsert M N m i j hi b)
        rw [productRationalIntersectionForm_block_eval M N m h p q i j hp.down hi hd' he'] at hz
        exact (mul_eq_zero.mp hz).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      · exact productCohomologyBlock_zero_right M N p q (by omega) _
    · exact productCohomologyBlock_zero_left M N p q (by omega) _
  constructor
  · exact hfirst
  · intro x hx
    exact hfirst x (fun y => (H.eq x y).trans (hx y))

end Novikov
