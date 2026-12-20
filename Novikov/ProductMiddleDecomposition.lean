module

public import Novikov.ProductCohomologyBlocks
public import Novikov.BilinearSignatureSum

@[expose] public section

noncomputable section

open CategoryTheory HomologicalComplex TensorProduct LinearMap
open scoped Classical Simplicial TensorProduct

namespace Novikov

variable {k l : ℕ} (M : ClosedOrientedManifold.{0} (4*k)) (N : ClosedOrientedManifold.{0} (4*l))

abbrev productMiddleCoords := gradedBidegreeTotal (productCohomologyBlock M N) (2*(k+l))

abbrev productMiddleCenter := productCohomologyBlock M N (2*k) (2*l)

abbrev productMiddleCohomology := rationalCohomology (topologicalProduct M.space N.space) (2*(k+l))

local instance cohomFiniteM (p : ℕ) : FiniteDimensional ℚ (rationalCohomology M.space p) :=
  M.rationalCohomology_finiteDimensional p

local instance cohomFiniteN (q : ℕ) : FiniteDimensional ℚ (rationalCohomology N.space q) :=
  N.rationalCohomology_finiteDimensional q

instance productMiddleCoordsFinite : FiniteDimensional ℚ (productMiddleCoords M N) :=
  (gradedBidegreeFiniteEquiv (productCohomologyBlock M N) (2*(k+l))).symm.finiteDimensional

instance productMiddleCohomologyFinite : FiniteDimensional ℚ (productMiddleCohomology M N) :=
  (productCohomologyKunneth M N (2*(k+l))).finiteDimensional

def productMiddleEvaluation : productMiddleCoords M N →ₗ[ℚ] productMiddleCenter M N where
  toFun a := a (2*k) (2*l) ⟨by omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def productMiddleInsertion : productMiddleCenter M N →ₗ[ℚ] productMiddleCoords M N :=
  gradedBidegreeInsert (productCohomologyBlock M N) (2*(k+l)) (2*k) (2*l) (by omega)

lemma productMiddleEvaluation_insertion (a : productMiddleCenter M N) :
    productMiddleEvaluation M N (productMiddleInsertion M N a) = a :=
  gradedBidegreeInsert_same (productCohomologyBlock M N) (2*(k+l)) (2*k) (2*l) (by omega) a

abbrev productMiddleOff := LinearMap.ker (productMiddleEvaluation M N)

def productMiddleSplit : (productMiddleCenter M N × productMiddleOff M N) ≃ₗ[ℚ] productMiddleCoords M N where
  toFun a := productMiddleInsertion M N a.1 + a.2.1
  invFun a := ⟨productMiddleEvaluation M N a,⟨a - productMiddleInsertion M N (productMiddleEvaluation M N a),by
    rw [LinearMap.mem_ker,map_sub,productMiddleEvaluation_insertion,sub_self]⟩⟩
  left_inv a := by
    have ha := LinearMap.mem_ker.mp a.2.2
    have he : productMiddleEvaluation M N (productMiddleInsertion M N a.1 + a.2.1) = a.1 := by
      rw [map_add,productMiddleEvaluation_insertion,ha,add_zero]
    apply Prod.ext
    · exact he
    · apply Subtype.ext
      change productMiddleInsertion M N a.1 + a.2.1 - productMiddleInsertion M N
        (productMiddleEvaluation M N (productMiddleInsertion M N a.1 + a.2.1)) = a.2.1
      rw [he]
      abel
  right_inv a := by
    change productMiddleInsertion M N (productMiddleEvaluation M N a) + (a - productMiddleInsertion M N (productMiddleEvaluation M N a)) = a
    abel
  map_add' a b := by change productMiddleInsertion M N (a.1+b.1) + (a.2.1+b.2.1) = _; rw [map_add]; abel
  map_smul' r a := by change productMiddleInsertion M N (r • a.1) + r • a.2.1 = _; rw [map_smul,smul_add,RingHom.id_apply]

def productMiddleDecomposition : (productMiddleCenter M N × productMiddleOff M N) ≃ₗ[ℚ] productMiddleCohomology M N :=
  (productMiddleSplit M N).trans (productCohomologyKunneth M N (2*(k+l)))

def productMiddleForm : LinearMap.BilinForm ℚ (productMiddleCohomology M N) :=
  productRationalIntersectionForm M N (2*(k+l)) (by omega)

lemma productMiddleForm_symmetric : (productMiddleForm M N).IsSymm :=
  productRationalIntersectionForm_symmetric M N (2*(k+l)) (by omega) (by omega)

lemma productMiddleForm_nondegenerate : (productMiddleForm M N).Nondegenerate :=
  productRationalIntersectionForm_nondegenerate M N (2*(k+l)) (by omega) (by omega)

def productMiddleTensorForm : LinearMap.BilinForm ℚ (productMiddleCenter M N) :=
  (rationalIntersectionForm M (2*k) (by omega)).tmul (rationalIntersectionForm N (2*l) (by omega))

lemma productMiddleTensorForm_symmetric : (productMiddleTensorForm M N).IsSymm :=
  LinearMap.BilinForm.isSymm_iff.mpr (LinearMap.IsSymm.tmul
    (LinearMap.BilinForm.isSymm_iff.mp (rationalIntersectionForm_symmetric M))
    (LinearMap.BilinForm.isSymm_iff.mp (rationalIntersectionForm_symmetric N)))

lemma productMiddleTensorForm_nondegenerate : (productMiddleTensorForm M N).Nondegenerate :=
  tensorBilinForm_nondegenerate _ _ (rationalIntersectionForm_nondegenerate M (2*k) (by omega))
    (rationalIntersectionForm_nondegenerate N (2*l) (by omega)) (rationalIntersectionForm_symmetric M) (rationalIntersectionForm_symmetric N)

def productMiddleOffIncl : productMiddleOff M N →ₗ[ℚ] productMiddleCohomology M N :=
  (productCohomologyKunneth M N (2*(k+l))).toLinearMap.comp (productMiddleOff M N).subtype

def productMiddleOffForm : LinearMap.BilinForm ℚ (productMiddleOff M N) :=
  (productMiddleForm M N).compl₁₂ (productMiddleOffIncl M N) (productMiddleOffIncl M N)

lemma productMiddleOffForm_apply (a b : productMiddleOff M N) :
    productMiddleOffForm M N a b = productMiddleForm M N (productMiddleOffIncl M N a) (productMiddleOffIncl M N b) := rfl

lemma productMiddleOffForm_symmetric : (productMiddleOffForm M N).IsSymm :=
  ⟨fun a b => (productMiddleForm_symmetric M N).eq (productMiddleOffIncl M N a) (productMiddleOffIncl M N b)⟩

lemma productMiddleDecomposition_apply (a : productMiddleCenter M N) (b : productMiddleOff M N) :
    productMiddleDecomposition M N (a,b) =
      productCohomologyInsert M N (2*(k+l)) (2*k) (2*l) (by omega) a + productMiddleOffIncl M N b := by
  unfold productMiddleDecomposition productMiddleSplit
  change productCohomologyKunneth M N (2*(k+l)) (productMiddleInsertion M N a+b.1) = _
  rw [map_add]
  rfl

set_option backward.isDefEq.respectTransparency false in
lemma productMiddleForm_center (a b : productMiddleCenter M N) :
    productMiddleForm M N (productCohomologyInsert M N (2*(k+l)) (2*k) (2*l) (by omega) a)
      (productCohomologyInsert M N (2*(k+l)) (2*k) (2*l) (by omega) b) =
      productMiddleTensorForm M N a b := by
  induction a using TensorProduct.inductionOn with
  | tmul a c =>
    induction b using TensorProduct.inductionOn with
    | tmul b f =>
      unfold productMiddleForm productMiddleTensorForm
      rw [productCohomologyInsert_tmul,productCohomologyInsert_tmul,productRationalIntersectionForm_cross _ _ _ _ _ _ _ _ _ (by omega) (by omega),
        LinearMap.BilinForm.tensorDistrib_tmul,smul_eq_mul,rationalManifoldPairing_middle,rationalManifoldPairing_middle]
      have hs : (-1:ℚ)^((2*l)*(2*k))=1 := by rw [show (2*l)*(2*k)=2*(l*(2*k)) by ring,pow_mul]; norm_num
      rw [hs,one_mul,mul_comm]
    | add b d hb hd => rw [map_add,map_add,map_add,hb,hd]
  | add a c ha hc => rw [map_add,map_add,LinearMap.add_apply,map_add,LinearMap.add_apply,ha,hc]

set_option backward.isDefEq.respectTransparency false in
lemma productMiddleForm_off_center (a : productMiddleOff M N) (b : productMiddleCenter M N) :
    productMiddleForm M N (productMiddleOffIncl M N a)
      (productCohomologyInsert M N (2*(k+l)) (2*k) (2*l) (by omega) b) = 0 := by
  unfold productMiddleForm productMiddleOffIncl
  change productRationalIntersectionForm M N (2*(k+l)) (by omega)
    (productCohomologyKunneth M N (2*(k+l)) a.1) _ = _
  rw [productRationalIntersectionForm_block_eval M N (2*(k+l)) (by omega) (2*k) (2*l) (2*k) (2*l)
    (by omega) (by omega) (by omega) (by omega)]
  have ha : a.1 (2*k) (2*l) ⟨by omega⟩ = 0 := LinearMap.mem_ker.mp a.2
  rw [ha,map_zero,LinearMap.zero_apply,mul_zero]

lemma productMiddleForm_center_off (a : productMiddleCenter M N) (b : productMiddleOff M N) :
    productMiddleForm M N (productCohomologyInsert M N (2*(k+l)) (2*k) (2*l) (by omega) a)
      (productMiddleOffIncl M N b) = 0 :=
  (productMiddleForm_symmetric M N).eq _ _ |>.trans (productMiddleForm_off_center M N b a)

theorem productMiddleOffForm_nondegenerate : (productMiddleOffForm M N).Nondegenerate := by
  have hfirst (a : productMiddleOff M N) (ha : ∀ b, productMiddleOffForm M N a b=0) : a=0 := by
    have hz : productMiddleOffIncl M N a=0 := by
      apply (productMiddleForm_nondegenerate M N).1
      intro b
      obtain ⟨⟨v,w⟩,rfl⟩ := (productMiddleDecomposition M N).surjective b
      rw [productMiddleDecomposition_apply,map_add,productMiddleForm_off_center,zero_add,←productMiddleOffForm_apply]
      exact ha w
    apply Subtype.ext
    apply (productCohomologyKunneth M N (2*(k+l))).injective
    exact hz.trans (map_zero _).symm
  constructor
  · exact hfirst
  · intro a ha
    exact hfirst a (fun b => (productMiddleOffForm_symmetric M N).eq a b |>.trans (ha b))

set_option backward.isDefEq.respectTransparency false in
theorem productMiddleDecomposition_pairing (a b : productMiddleCenter M N × productMiddleOff M N) :
    productMiddleForm M N (productMiddleDecomposition M N a) (productMiddleDecomposition M N b) =
      productMiddleTensorForm M N a.1 b.1 + productMiddleOffForm M N a.2 b.2 := by
  rcases a with ⟨a,x⟩
  rcases b with ⟨b,y⟩
  rw [productMiddleDecomposition_apply,productMiddleDecomposition_apply]
  simp only [map_add,LinearMap.add_apply]
  rw [productMiddleForm_center,productMiddleForm_center_off,productMiddleForm_off_center,←productMiddleOffForm_apply,add_zero,zero_add]

end Novikov
