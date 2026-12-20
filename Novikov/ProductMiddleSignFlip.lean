module

public import Novikov.ProductMiddleDecomposition

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex TensorProduct LinearMap
open scoped Classical Simplicial TensorProduct

namespace Novikov

variable {k l : ℕ} (M : ClosedOrientedManifold.{0} (4*k)) (N : ClosedOrientedManifold.{0} (4*l))

def productMiddleSign (p : ℕ) : ℚ := if p≤2*k then 1 else -1

lemma productMiddleSign_sq (p : ℕ) : productMiddleSign (k := k) p * productMiddleSign (k := k) p = 1 := by
  unfold productMiddleSign
  split_ifs <;> norm_num

lemma productMiddleSign_complement (p i : ℕ) (h : p+i=4*k) (hi : i≠2*k) :
    productMiddleSign (k := k) p * productMiddleSign (k := k) i = -1 := by
  unfold productMiddleSign
  by_cases hip : i≤2*k
  · have hpn : ¬p≤2*k := by omega
    simp [hip,hpn]
  · have hpn : p≤2*k := by omega
    simp [hip,hpn]

def productMiddleSignFlip : productMiddleCoords M N →ₗ[ℚ] productMiddleCoords M N where
  toFun a p q h := productMiddleSign (k := k) p • a p q h
  map_add' a b := by funext p q h; exact smul_add _ _ _
  map_smul' r a := by funext p q h; exact smul_comm (productMiddleSign (k := k) p) r (a p q h)

lemma productMiddleSignFlip_involutive (a : productMiddleCoords M N) :
    productMiddleSignFlip M N (productMiddleSignFlip M N a) = a := by
  funext p q h
  change productMiddleSign (k := k) p • (productMiddleSign (k := k) p • a p q h) = _
  rw [smul_smul,productMiddleSign_sq,one_smul]

def productMiddleOffFlipLinear : productMiddleOff M N →ₗ[ℚ] productMiddleOff M N :=
  ((productMiddleSignFlip M N).comp (productMiddleOff M N).subtype).codRestrict (productMiddleOff M N) (fun a => by
    apply LinearMap.mem_ker.mpr
    change productMiddleSign (k := k) (2*k) • (productMiddleEvaluation M N a.1)=0
    rw [LinearMap.mem_ker.mp a.2,smul_zero])

def productMiddleOffFlip : productMiddleOff M N ≃ₗ[ℚ] productMiddleOff M N :=
  LinearEquiv.ofLinearMap (productMiddleOffFlipLinear M N) (productMiddleOffFlipLinear M N)
    (LinearMap.ext fun a => Subtype.ext (productMiddleSignFlip_involutive M N a.1))
    (LinearMap.ext fun a => Subtype.ext (productMiddleSignFlip_involutive M N a.1))

set_option backward.isDefEq.respectTransparency false in
lemma productMiddleForm_coords_eval (a b : productMiddleCoords M N) :
    productMiddleForm M N (productCohomologyKunneth M N (2*(k+l)) a)
      (productCohomologyKunneth M N (2*(k+l)) b) =
      ∑ i : Fin (2*(k+l)+1),
        productMiddleForm M N (productCohomologyKunneth M N (2*(k+l)) a)
          (productCohomologyInsert M N (2*(k+l)) i.val (2*(k+l)-i.val) (by omega)
            (b i.val (2*(k+l)-i.val) ⟨by omega⟩)) := by
  rw [productCohomologyKunneth_sum M N (2*(k+l)) b,map_sum]

set_option backward.isDefEq.respectTransparency false in
theorem productMiddleOffFlip_antiIsometry (a b : productMiddleOff M N) :
    productMiddleOffForm M N (productMiddleOffFlip M N a) (productMiddleOffFlip M N b) =
      -productMiddleOffForm M N a b := by
  change productMiddleForm M N (productCohomologyKunneth M N (2*(k+l)) (productMiddleSignFlip M N a.1))
    (productCohomologyKunneth M N (2*(k+l)) (productMiddleSignFlip M N b.1)) =
    -productMiddleForm M N (productCohomologyKunneth M N (2*(k+l)) a.1)
      (productCohomologyKunneth M N (2*(k+l)) b.1)
  rw [productMiddleForm_coords_eval,productMiddleForm_coords_eval,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let j := 2*(k+l)-i.val
  have hi : i.val+j=2*(k+l) := by dsimp [j]; omega
  change productMiddleForm M N (productCohomologyKunneth M N (2*(k+l)) (productMiddleSignFlip M N a.1))
    (productCohomologyInsert M N (2*(k+l)) i.val j hi (productMiddleSign (k := k) i.val • b.1 i.val j ⟨hi⟩)) =
    -productMiddleForm M N (productCohomologyKunneth M N (2*(k+l)) a.1)
      (productCohomologyInsert M N (2*(k+l)) i.val j hi (b.1 i.val j ⟨hi⟩))
  by_cases hi' : i.val≤4*k
  · by_cases hj' : j≤4*l
    · let p := 4*k-i.val
      let q := 4*l-j
      have hp : p+q=2*(k+l) := by dsimp [p,q]; omega
      have hd : p+i.val=4*k := by dsimp [p]; omega
      have he : q+j=4*l := by dsimp [q]; omega
      unfold productMiddleForm
      rw [productRationalIntersectionForm_block_eval M N _ _ p q i.val j hp hi hd he,productRationalIntersectionForm_block_eval M N _ _ p q i.val j hp hi hd he]
      change (-1:ℚ)^(q*i.val) * productBlockPairing M N p q i.val j hd he (productMiddleSign (k := k) p • a.1 p q ⟨hp⟩)
        (productMiddleSign (k := k) i.val • b.1 i.val j ⟨hi⟩) = _
      by_cases hc : i.val=2*k
      · have hc' : j=2*l := by have := hi; omega
        have H (u v : ℕ) (hu : u=2*k) (hv : v=2*l) (h : u+v=2*(k+l)) : b.1 u v ⟨h⟩ = 0 := by
          subst u v
          exact LinearMap.mem_ker.mp b.2
        have hb := H i.val j hc hc' hi
        simp [hb]
      · simp only [map_smul,LinearMap.smul_apply,smul_eq_mul]
        calc
          _ = (productMiddleSign (k := k) p * productMiddleSign (k := k) i.val) *
            ((-1:ℚ)^(q*i.val) * productBlockPairing M N p q i.val j hd he (a.1 p q ⟨hp⟩) (b.1 i.val j ⟨hi⟩)) := by ring
          _ = _ := by rw [productMiddleSign_complement p i.val hd hc,neg_one_mul]
    · simp [productCohomologyBlock_zero_right M N i.val j (by omega) (b.1 i.val j ⟨hi⟩)]
  · simp [productCohomologyBlock_zero_left M N i.val j (by omega) (b.1 i.val j ⟨hi⟩)]

local instance productMiddleOffFinite : FiniteDimensional ℚ (productMiddleOff M N) :=
  FiniteDimensional.finiteDimensional_submodule (productMiddleOff M N)

set_option backward.isDefEq.respectTransparency false in
theorem productMiddleOffSignature_zero :
    @rationalBilinSignature (productMiddleOff M N) _ _ (productMiddleOffFinite M N) (productMiddleOffForm M N) (productMiddleOffForm_nondegenerate M N) (productMiddleOffForm_symmetric M N) = 0 :=
  @rationalBilinSignature_antiIsometry_zero (productMiddleOff M N) _ _ (productMiddleOffFinite M N) (productMiddleOffForm M N)
    (productMiddleOffForm_nondegenerate M N) (productMiddleOffForm_symmetric M N)
    (productMiddleOffFlip M N) (productMiddleOffFlip_antiIsometry M N)

end Novikov
