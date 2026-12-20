module

public import Novikov.KKFiniteCorners
public import Novikov.CrossedProduct.CoefficientMap

@[expose] public section

noncomputable section

open scoped Classical
open Bost Set Topology Filter

namespace Novikov.KK

variable {G A B ι : Type*} [Group G] [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
  (α : IsometricAction ℂ G A) (β : IsometricAction ℂ G B)

def pointwiseLinear (f : A →L[ℂ] B) : CrossedProduct α →ₗ[ℂ] CrossedProduct β where
  toFun a := CrossedProduct.mk (fun g=>f (a g))
    ((a.summable_norm.mul_left ‖f‖).of_nonneg_of_le (fun _=>norm_nonneg _) (fun _g=>f.le_opNorm _))
  map_add' _a _b := CrossedProduct.ext fun _g=>map_add f _ _
  map_smul' _c _a := CrossedProduct.ext fun _g=>map_smul f _ _

@[simp] theorem pointwiseLinear_apply (f : A→L[ℂ] B) (a : CrossedProduct α) (g : G) :
    pointwiseLinear α β f a g=f (a g) := rfl

def pointwiseCLM (f : A→L[ℂ] B) : CrossedProduct α →L[ℂ] CrossedProduct β :=
  (pointwiseLinear α β f).mkContinuous ‖f‖ (fun a=>by
    rw [CrossedProduct.norm_eq_tsum,CrossedProduct.norm_eq_tsum,← tsum_mul_left]
    exact (pointwiseLinear α β f a).summable_norm.tsum_le_tsum
      (fun _g=>f.le_opNorm _) (a.summable_norm.mul_left ‖f‖))

@[simp] theorem pointwiseCLM_apply (f : A→L[ℂ] B) (a : CrossedProduct α) (g : G) :
    pointwiseCLM α β f a g=f (a g) := rfl

theorem pointwise_product (l r t : A→L[ℂ] B)
    (h : ∀ g a b, l a * β g (r b) = t (a * α g b))
    (a b : CrossedProduct α) :
    pointwiseCLM α β l a * pointwiseCLM α β r b = pointwiseCLM α β t (a*b) := by
  apply CrossedProduct.ext
  intro k
  rw [CrossedProduct.mul_apply,pointwiseCLM_apply,CrossedProduct.mul_apply,
    (CrossedProduct.summable_mul_conv a b k).map_tsum t t.continuous]
  exact tsum_congr fun g=>h g _ _

theorem pointwise_single (f : A→L[ℂ] B) (g : G) (a : A) :
    pointwiseCLM α β f (CrossedProduct.single g a)=CrossedProduct.single g (f a) := by
  apply CrossedProduct.ext
  intro k
  by_cases h : k=g
  · subst k; simp
  · simp only [pointwiseCLM_apply,CrossedProduct.single_apply_of_ne h,map_zero]

variable (F : MatrixFamily ℂ A B ι)
  (he : ∀ i j g a, F.includeEntry i j (α g a)=β g (F.includeEntry i j a))

def crossedFamily : MatrixFamily ℂ (CrossedProduct α) (CrossedProduct β) ι where
  includeEntry i j := pointwiseCLM α β (F.includeEntry i j)
  extract i j := pointwiseCLM β α (F.extract i j)
  mul i j k a b := pointwise_product α β _ _ _ (fun g x y=>by rw [← he,F.mul]) a b
  orthogonal i j k l a b h := by
    rw [pointwise_product α β (F.includeEntry i j) (F.includeEntry k l) 0
      (fun g x y=>by rw [← he,F.orthogonal _ _ _ _ _ _ h]; rfl)]
    apply CrossedProduct.ext; intro g; exact zero_apply _
  extract_entry i j a := CrossedProduct.ext fun g=>F.extract_entry i j (a g)
  extract_other i j k l a h := CrossedProduct.ext fun g=>F.extract_other i j k l (a g) h

theorem crossedFamily_spans (hF : F.Spans) : (crossedFamily α β F he).Spans := by
  let W := Submodule.span ℂ (crossedFamily α β F he).coordinates
  let S := W.topologicalClosure
  have hsingle (g : G) (b : B) : CrossedProduct.single (α:=β) g b ∈ S := by
    have hs : Submodule.span ℂ F.coordinates ≤ S.comap (CrossedProduct.singleₗ (α:=β) g).toLinearMap := by
      apply Submodule.span_le.mpr
      rintro b ⟨i,j,a,rfl⟩
      change CrossedProduct.single (α:=β) g (F.includeEntry i j a) ∈ S
      rw [← pointwise_single α β]
      exact W.le_topologicalClosure (Submodule.subset_span ⟨i,j,CrossedProduct.single g a,rfl⟩)
    have hc : IsClosed (S.comap (CrossedProduct.singleₗ (α:=β) g).toLinearMap : Set B) :=
      W.isClosed_topologicalClosure.preimage (CrossedProduct.singleₗ (α:=β) g).continuous
    exact closure_minimal (fun _ hx=>hs hx) hc (hF b)
  intro b
  change b∈S
  apply W.isClosed_topologicalClosure.mem_of_tendsto (CrossedProduct.hasSum_single b)
  exact Eventually.of_forall fun t=>S.sum_mem fun g _=>hsingle g (b g)

variable [α.PreservesStar] [β.PreservesStar]
  (hstar : ∀ i j (a : A), star (F.includeEntry i j a)=F.includeEntry j i (star a))

include hstar in
theorem crossedFamily_star (i j : ι) (a : CrossedProduct α) :
    star ((crossedFamily α β F he).includeEntry i j a) =
      (crossedFamily α β F he).includeEntry j i (star a) := by
  apply CrossedProduct.ext
  intro g
  change β g (star (F.includeEntry i j (a g⁻¹))) = F.includeEntry j i (α g (star (a g⁻¹)))
  rw [hstar,he]

theorem crossedFamily_corner_bijective (p : ι) (hF : F.Spans) :
    Function.Bijective (reducedRationalWittMap
      (StarMatrixFamily.corner (crossedFamily α β F he) (crossedFamily_star α β F he hstar) p)) :=
  StarMatrixFamily.corner_bijective _ _ p (crossedFamily_spans α β F he hF)

end Novikov.KK
