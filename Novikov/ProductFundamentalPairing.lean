module

public import Novikov.SingularCrossProductAlgebra
public import Novikov.ManifoldPoincareDuality

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex TensorProduct
open scoped Classical Simplicial TensorProduct

namespace Novikov

universe u

def rationalManifoldPairing {d : ℕ} (M : ClosedOrientedManifold.{u} d) (p q : ℕ) (h : p+q=d) :
    rationalCohomology M.space p →ₗ[ℚ] Module.Dual ℚ (rationalCohomology M.space q) where
  toFun a := (Module.Dual.eval ℚ (rationalHomology M.space d) M.rationalFundamentalClass).comp (rationalCupBilinear M.space p q d h a)
  map_add' a b := by ext c; exact congrArg (fun ψ => ψ M.rationalFundamentalClass) (rationalCupProduct_add_left _ _ _ _ h a b c)
  map_smul' t a := by ext c; exact congrArg (fun ψ => ψ M.rationalFundamentalClass) (rationalCupProduct_smul_left _ _ _ _ h a c t)

lemma rationalManifoldPairing_apply {d : ℕ} (M : ClosedOrientedManifold.{u} d) (p q : ℕ) (h : p+q=d)
    (a : rationalCohomology M.space p) (b : rationalCohomology M.space q) :
    rationalManifoldPairing M p q h a b =
      rationalCupProduct M.space p q d h a b M.rationalFundamentalClass := rfl

lemma rationalManifoldPairing_middle {d m : ℕ} (M : ClosedOrientedManifold.{u} d) (h : m+m=d) :
    rationalManifoldPairing M m m h = rationalIntersectionForm M m h := rfl

set_option backward.isDefEq.respectTransparency false in
def rationalManifoldPairingEquiv {d : ℕ} (M : ClosedOrientedManifold.{0} d) (p q : ℕ) (h : p+q=d) :
    rationalCohomology M.space p ≃ₗ[ℚ] Module.Dual ℚ (rationalCohomology M.space q) := by
  let := M.rationalHomology_finiteDimensional q
  let e := M.rationalPoincareDualityEquiv q p (by omega)
  let E := (Module.evalEquiv ℚ (rationalHomology M.space q))
  let F := e.trans E
  refine LinearEquiv.ofBijective (rationalManifoldPairing M p q h) ?_
  have he (a : rationalCohomology M.space p) : rationalManifoldPairing M p q h a = (-1:ℚ)^(p*q) • F a := by
    apply LinearMap.ext
    intro b
    change rationalCupProduct M.space p q d h a b M.rationalFundamentalClass =
      (-1:ℚ)^(p*q) * b (e a)
    rw [M.rationalPoincareDualityEquiv_apply,rationalCapProduct_pairing]
    exact congrArg (fun φ => φ M.rationalFundamentalClass) (rationalCupProduct_gradedComm M.space p q d h a b)
  have hf : (fun a : rationalCohomology M.space p => rationalManifoldPairing M p q h a) =
      (fun b : Module.Dual ℚ (rationalCohomology M.space q) => (-1:ℚ)^(p*q) • b) ∘ F := by funext a; exact he a
  change Function.Bijective (fun a => rationalManifoldPairing M p q h a)
  rw [hf]
  exact (IsUnit.smul_bijective (β := Module.Dual ℚ (rationalCohomology M.space q)) (isUnit_iff_ne_zero.mpr (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))).comp F.bijective

def productRationalFundamentalClass {d e : ℕ} (M : ClosedOrientedManifold.{u} d) (N : ClosedOrientedManifold.{u} e) :
    rationalHomology (topologicalProduct M.space N.space) (d+e) :=
  rationalHomologyCrossProduct M.space N.space d e M.rationalFundamentalClass N.rationalFundamentalClass

def productRationalIntersectionForm {d e : ℕ} (M : ClosedOrientedManifold.{u} d) (N : ClosedOrientedManifold.{u} e)
    (m : ℕ) (h : m+m=d+e) : LinearMap.BilinForm ℚ (rationalCohomology (topologicalProduct M.space N.space) m) where
  toFun a := (Module.Dual.eval ℚ _ (productRationalFundamentalClass M N)).comp
    (rationalCupBilinear (topologicalProduct M.space N.space) m m (d+e) h a)
  map_add' a b := by
    apply LinearMap.ext
    intro c
    exact congrArg (fun ψ => ψ (productRationalFundamentalClass M N)) (rationalCupProduct_add_left _ _ _ _ h a b c)
  map_smul' t a := by
    apply LinearMap.ext
    intro c
    exact congrArg (fun ψ => ψ (productRationalFundamentalClass M N)) (rationalCupProduct_smul_left _ _ _ _ h a c t)

theorem productRationalIntersectionForm_symmetric {d e : ℕ} (M : ClosedOrientedManifold.{u} d) (N : ClosedOrientedManifold.{u} e)
    (m : ℕ) (hm : m%2=0) (h : m+m=d+e) : (productRationalIntersectionForm M N m h).IsSymm := by
  constructor
  intro a b
  have he := rationalCupProduct_gradedComm (topologicalProduct M.space N.space) m m (d+e) h a b
  have hs : (-1:ℚ)^(m*m)=1 := by
    have hm' : m=2*(m/2) := by omega
    conv_lhs => rw [hm']
    rw [show (2*(m/2))*(2*(m/2))=2*((m/2)*(2*(m/2))) by ring,pow_mul]
    norm_num
  rw [hs,one_smul] at he
  exact congrArg (fun φ => φ (productRationalFundamentalClass M N)) he

theorem rationalCrossProduct_cupAt (X Y : TopCat.{u}) (p q i j s t n : ℕ)
    (hs : p+q=s) (ht : i+j=t) (h : s+t=n)
    (a : rationalCohomology X p) (b : rationalCohomology Y q)
    (c : rationalCohomology X i) (d : rationalCohomology Y j) :
    rationalCupProduct (topologicalProduct X Y) s t n h
      (rationalCrossProductAt X Y p q s hs a b) (rationalCrossProductAt X Y i j t ht c d) =
      (-1 : ℚ)^(q*i) • rationalCrossProductAt X Y (p+i) (q+j) n (by omega)
        (rationalCupProduct X p i (p+i) rfl a c) (rationalCupProduct Y q j (q+j) rfl b d) := by
  subst s t
  exact rationalCrossProduct_cup X Y p q i j n h a b c d

set_option backward.isDefEq.respectTransparency false in
theorem productRationalIntersectionForm_cross {d e m : ℕ} (M : ClosedOrientedManifold.{u} d) (N : ClosedOrientedManifold.{u} e)
    (h : m+m=d+e) (p q i j : ℕ) (hp : p+q=m) (hi : i+j=m) (hd : p+i=d) (he : q+j=e)
    (a : rationalCohomology M.space p) (b : rationalCohomology N.space q)
    (c : rationalCohomology M.space i) (f : rationalCohomology N.space j) :
    productRationalIntersectionForm M N m h (rationalCrossProductAt M.space N.space p q m hp a b)
      (rationalCrossProductAt M.space N.space i j m hi c f) =
      (-1:ℚ)^(q*i) * (rationalManifoldPairing M p i hd a c * rationalManifoldPairing N q j he b f) := by
  change rationalCupProduct (topologicalProduct M.space N.space) m m (d+e) h _ _ (productRationalFundamentalClass M N) = _
  rw [rationalCrossProduct_cupAt]
  change (-1:ℚ)^(q*i) * rationalCrossProductAt M.space N.space (p+i) (q+j) (d+e) _ _ _
    (rationalHomologyCrossProductAt M.space N.space d e (d+e) rfl M.rationalFundamentalClass N.rationalFundamentalClass) = _
  subst d e
  rw [rationalCrossProduct_pairingAt]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem productRationalIntersectionForm_cross_off {d e m : ℕ} (M : ClosedOrientedManifold.{u} d) (N : ClosedOrientedManifold.{u} e)
    (h : m+m=d+e) (p q i j : ℕ) (hp : p+q=m) (hi : i+j=m) (hd : p+i≠d)
    (a : rationalCohomology M.space p) (b : rationalCohomology N.space q)
    (c : rationalCohomology M.space i) (f : rationalCohomology N.space j) :
    productRationalIntersectionForm M N m h (rationalCrossProductAt M.space N.space p q m hp a b)
      (rationalCrossProductAt M.space N.space i j m hi c f) = 0 := by
  change rationalCupProduct (topologicalProduct M.space N.space) m m (d+e) h _ _ (productRationalFundamentalClass M N) = _
  rw [rationalCrossProduct_cupAt]
  change (-1:ℚ)^(q*i) * rationalCrossProductAt M.space N.space (p+i) (q+j) (d+e) _ _ _
    (rationalHomologyCrossProductAt M.space N.space d e (d+e) rfl M.rationalFundamentalClass N.rationalFundamentalClass) = _
  rw [rationalCrossProduct_pairingAt_off _ _ _ _ _ _ _ _ _ (Ne.symm hd),mul_zero]

end Novikov
