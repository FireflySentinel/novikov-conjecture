module

public import Novikov.ComplexProjectiveIntegralChern
public import Novikov.SingularCrossProductAlgebra

@[expose] public section

noncomputable section

open CategoryTheory Opposite TensorProduct Set
open scoped Classical Simplicial

namespace Novikov

def freeIntegralCoefficientCast (I : Type) : (I →₀ ℤ) →ₗ[ℤ] (I →₀ ℚ) :=
  Finsupp.mapRange.linearMap ((Int.castAddHom ℚ).toIntLinearMap)

abbrev integralCoefficientChains (I : Type) : Submodule ℤ (I →₀ ℚ) :=
  LinearMap.range (freeIntegralCoefficientCast I)

@[simp] theorem freeIntegralCoefficientCast_single {I : Type} (i : I) (a : ℤ) :
    freeIntegralCoefficientCast I (Finsupp.single i a) = Finsupp.single i (a : ℚ) :=
  Finsupp.mapRange_single (hf:=map_zero (Int.castAddHom ℚ).toIntLinearMap)

theorem integralCoefficientChains_single {I : Type} (i : I) (a : ℤ) :
    Finsupp.single i (a : ℚ) ∈ integralCoefficientChains I :=
  ⟨Finsupp.single i a,freeIntegralCoefficientCast_single i a⟩

theorem integralCoefficientChains_pow_smul {I : Type} (n : ℕ) {x : I →₀ ℚ}
    (hx : x ∈ integralCoefficientChains I) : (-1 : ℚ)^n • x ∈ integralCoefficientChains I := by
  have h : (-1 : ℚ)^n = (((-1 : ℤ)^n : ℤ) : ℚ) := by push_cast; rfl
  rw [h,Int.cast_smul_eq_zsmul ℚ]
  exact Submodule.smul_mem _ _ hx

theorem integralCoefficientChains_map {I J : Type} (f : (I →₀ ℚ) →ₗ[ℚ] (J →₀ ℚ))
    (hf : ∀ i, f (Finsupp.single i 1) ∈ integralCoefficientChains J)
    {x : I →₀ ℚ} (hx : x ∈ integralCoefficientChains I) : f x ∈ integralCoefficientChains J := by
  obtain ⟨z,rfl⟩ := hx
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]; exact Submodule.zero_mem _
  | add x y hx hy => rw [map_add,map_add]; exact Submodule.add_mem _ hx hy
  | single i a =>
      rw [freeIntegralCoefficientCast_single,← Finsupp.smul_single_one i (a:ℚ),map_smul,Int.cast_smul_eq_zsmul ℚ]
      exact Submodule.smul_mem _ a (hf i)

theorem integralCoefficientChains_mapDomain {I J : Type} (f : I → J) {x : I →₀ ℚ}
    (hx : x ∈ integralCoefficientChains I) :
    Finsupp.lmapDomain ℚ ℚ f x ∈ integralCoefficientChains J := by
  apply integralCoefficientChains_map _ _ hx
  intro i
  rw [Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]
  exact integralCoefficientChains_single (f i) 1

def integralTensorCoefficients (S T : SSet.{0}) (n : ℕ) (a : tensorTotal S T n) : Prop :=
  ∀ p q h, a p q h ∈ integralCoefficientChains (S _⦋p⦌ × T _⦋q⦌)

theorem integralTensorCoefficients_insert {S T : SSet.{0}} {n p q : ℕ} (h : p+q=n)
    {a : tensorPairChains S T p q} (ha : a ∈ integralCoefficientChains _) :
    integralTensorCoefficients S T n (tensorTotalInsert S T p q n h a) := by
  intro i j hij
  by_cases he : p=i
  · have hq : q=j := by have := hij.down; omega
    subst i j
    rw [tensorTotalInsert_same]
    exact ha
  · rw [tensorTotalInsert_off S T p q n i j h hij.down a he]
    exact Submodule.zero_mem _

theorem integralTensorCoefficients_boundary {S T : SSet.{0}} {n : ℕ} {a : tensorTotal S T (n+1)}
    (ha : integralTensorCoefficients S T (n+1) a) : integralTensorCoefficients S T n (tensorTotalBoundary S T n a) := by
  intro p q h
  have h₁ : p+1+q=n+1 := by have := h.down; omega
  have h₂ : p+(q+1)=n+1 := by have := h.down; omega
  change tensorLeftBoundary S T p q (a (p+1) q ⟨h₁⟩) +
    (-1:ℚ)^p • tensorRightBoundary S T p q (a p (q+1) ⟨h₂⟩) ∈ _
  apply Submodule.add_mem
  · unfold tensorLeftBoundary
    rw [LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i _
    rw [LinearMap.smul_apply]
    exact integralCoefficientChains_pow_smul _ (integralCoefficientChains_mapDomain _ (ha _ _ _))
  · apply integralCoefficientChains_pow_smul
    unfold tensorRightBoundary
    rw [LinearMap.sum_apply]
    apply Submodule.sum_mem
    intro i _
    rw [LinearMap.smul_apply]
    exact integralCoefficientChains_pow_smul _ (integralCoefficientChains_mapDomain _ (ha _ _ _))

theorem integralTensorCoefficients_modelOperator {S T : SSet.{0}} {n k : ℕ}
    (v : ∀ p q : ℕ, p+q=n → freeSimplicialChain (simplicialProduct (Δ[p] : SSet.{0}) Δ[q]) k)
    (hv : ∀ p q h, v p q h ∈ integralCoefficientChains _) {a : tensorTotal S T n}
    (ha : integralTensorCoefficients S T n a) :
    tensorModelOperator S T n k v a ∈ integralCoefficientChains _ := by
  unfold tensorModelOperator tensorTotalLift
  change (∑ i : Fin (n+1), tensorModelBidegree S T i.val (n-i.val) k
    (v i.val (n-i.val) (by omega)) (a i.val (n-i.val) ⟨by omega⟩)) ∈ _
  apply Submodule.sum_mem
  intro i _
  apply integralCoefficientChains_map _ _ (ha _ _ _)
  rintro ⟨x,y⟩
  rw [tensorModelBidegree_single,one_smul,freeSimplicialMap_eq_mapDomain]
  exact integralCoefficientChains_mapDomain _ (hv _ _ _)

theorem tensorCrossModel_integral (n p q : ℕ) (h : p+q=n) :
    tensorCrossModel n p q h ∈
      integralCoefficientChains ((simplicialProduct (Δ[p] : SSet.{0}) Δ[q]) _⦋n⦌) := by
  induction n generalizing p q with
  | zero => exact integralCoefficientChains_single _ 1
  | succ n ih =>
      change standardProductConeMap p q n (tensorModelOperator Δ[p] Δ[q] n n (tensorCrossModel n)
        (tensorTotalBoundary Δ[p] Δ[q] n (tensorModelTop p q (n+1) h))) ∈ _
      apply integralCoefficientChains_mapDomain
      apply integralTensorCoefficients_modelOperator _ ih
      apply integralTensorCoefficients_boundary
      apply integralTensorCoefficients_insert h
      exact integralCoefficientChains_single _ 1

theorem tensorPureChain_integral {S T : SSet.{0}} {p q : ℕ}
    (a : S _⦋p⦌ →₀ ℤ) (b : T _⦋q⦌ →₀ ℤ) :
    tensorPureChain S T p q (integerFreeChainToRational p a) (integerFreeChainToRational q b) ∈
      integralCoefficientChains _ := by
  induction a using Finsupp.induction_linear with
  | zero =>
      simp only [map_zero,tensorPureChain,zero_tmul]
      exact Submodule.zero_mem _
  | add a d ha hd =>
      simp only [tensorPureChain,map_add,add_tmul] at *
      exact Submodule.add_mem _ ha hd
  | single x r =>
      induction b using Finsupp.induction_linear with
      | zero =>
          simp only [map_zero,tensorPureChain,tmul_zero]
          exact Submodule.zero_mem _
      | add b d hb hd =>
          simp only [tensorPureChain,map_add,tmul_add] at *
          exact Submodule.add_mem _ hb hd
      | single y s =>
          rw [integerFreeChainToRational_single,integerFreeChainToRational_single,tensorPureChain_single,← Int.cast_mul]
          exact integralCoefficientChains_single (x,y) (r*s)

theorem simplicialCrossProduct_integral {S T : SSet.{0}} (p q : ℕ)
    (a : S _⦋p⦌ →₀ ℤ) (b : T _⦋q⦌ →₀ ℤ) :
    simplicialCrossProduct S T (p+q) (tensorTotalInsert S T p q (p+q) rfl
      (tensorPureChain S T p q (integerFreeChainToRational p a) (integerFreeChainToRational q b))) ∈
        integralCoefficientChains ((simplicialProduct S T) _⦋p+q⦌) := by
  apply integralTensorCoefficients_modelOperator _ (tensorCrossModel_integral (p+q))
  exact integralTensorCoefficients_insert rfl (tensorPureChain_integral a b)

def integralSimplicialCross {S T : SSet.{0}} (p q : ℕ)
    (a : S _⦋p⦌ →₀ ℤ) (b : T _⦋q⦌ →₀ ℤ) : (simplicialProduct S T) _⦋p+q⦌ →₀ ℤ :=
  (simplicialCrossProduct_integral p q a b).choose

theorem integralSimplicialCross_rationalize {S T : SSet.{0}} (p q : ℕ)
    (a : S _⦋p⦌ →₀ ℤ) (b : T _⦋q⦌ →₀ ℤ) :
    integerFreeChainToRational (p+q) (integralSimplicialCross p q a b) =
      simplicialCrossProduct S T (p+q) (tensorTotalInsert S T p q (p+q) rfl
        (tensorPureChain S T p q (integerFreeChainToRational p a) (integerFreeChainToRational q b))) :=
  (simplicialCrossProduct_integral p q a b).choose_spec

def integralSimplicialCrossAt {S T : SSet.{0}} (n p q : ℕ) (h : p+q=n)
    (a : S _⦋p⦌ →₀ ℤ) (b : T _⦋q⦌ →₀ ℤ) : (simplicialProduct S T) _⦋n⦌ →₀ ℤ :=
  h ▸ integralSimplicialCross p q a b

theorem integralSimplicialCrossAt_rationalize {S T : SSet.{0}} (n p q : ℕ) (h : p+q=n)
    (a : S _⦋p⦌ →₀ ℤ) (b : T _⦋q⦌ →₀ ℤ) :
    integerFreeChainToRational n (integralSimplicialCrossAt n p q h a b) =
      simplicialCrossProduct S T n (tensorTotalInsert S T p q n h
        (tensorPureChain S T p q (integerFreeChainToRational p a) (integerFreeChainToRational q b))) := by
  subst n
  exact integralSimplicialCross_rationalize p q a b

theorem tensorTotalBoundary_pure_positive {S T : SSet.{0}} (n p q : ℕ) (h : (p+1)+(q+1)=n+1)
    (a : freeSimplicialChain S (p+1)) (b : freeSimplicialChain T (q+1)) :
    tensorTotalBoundary S T n (tensorTotalInsert S T (p+1) (q+1) (n+1) h (tensorPureChain S T (p+1) (q+1) a b)) =
      tensorTotalInsert S T p (q+1) n (by omega) (tensorPureChain S T p (q+1) (freeSimplicialBoundary S p a) b) +
      (-1 : ℚ)^(p+1) •
        tensorTotalInsert S T (p+1) q n (by omega) (tensorPureChain S T (p+1) q a (freeSimplicialBoundary T q b)) := by
  let z := tensorTotalInsert S T (p+1) (q+1) (n+1) h (tensorPureChain S T (p+1) (q+1) a b)
  let u := tensorTotalInsert S T p (q+1) n (by omega) (tensorPureChain S T p (q+1) (freeSimplicialBoundary S p a) b)
  let v := tensorTotalInsert S T (p+1) q n (by omega) (tensorPureChain S T (p+1) q a (freeSimplicialBoundary T q b))
  funext i j hij
  have hv := hij.down
  have hL : tensorLeftBoundary S T i j (z (i+1) j ⟨by omega⟩) = u i j hij := by
    by_cases hi : p=i
    · have hj : q+1=j := by omega
      subst i j
      dsimp only [z,u]
      rw [tensorTotalInsert_same,tensorTotalInsert_same,tensorPureChain_leftBoundary]
    · dsimp only [z,u]
      rw [tensorTotalInsert_off S T (p+1) (q+1) (n+1) (i+1) j h (by omega) _ (by omega),map_zero,
        tensorTotalInsert_off S T p (q+1) n i j (by omega) hij.down _ hi]
  have hR : (-1 : ℚ)^i • tensorRightBoundary S T i j (z i (j+1) ⟨by omega⟩) =
      (-1 : ℚ)^(p+1) • v i j hij := by
    by_cases hi : p+1=i
    · have hj : q=j := by omega
      subst i j
      dsimp only [z,v]
      rw [tensorTotalInsert_same,tensorTotalInsert_same,tensorPureChain_rightBoundary]
    · dsimp only [z,v]
      rw [tensorTotalInsert_off S T (p+1) (q+1) (n+1) i (j+1) h (by omega) _ hi,map_zero,smul_zero,
        tensorTotalInsert_off S T (p+1) q n i j (by omega) hij.down _ hi,smul_zero]
  change tensorLeftBoundary S T i j (z (i+1) j ⟨by omega⟩) +
    (-1:ℚ)^i • tensorRightBoundary S T i j (z i (j+1) ⟨by omega⟩) =
      u i j hij + (-1:ℚ)^(p+1) • v i j hij
  rw [hL,hR]

theorem integralSimplicialCrossAt_boundary {S T : SSet.{0}} (n p q : ℕ) (h : (p+1)+(q+1)=n+1)
    (a : S _⦋p+1⦌ →₀ ℤ) (b : T _⦋q+1⦌ →₀ ℤ) :
    integerFreeBoundary (simplicialProduct S T) n (integralSimplicialCrossAt (n+1) (p+1) (q+1) h a b) =
      integralSimplicialCrossAt n p (q+1) (by omega) (integerFreeBoundary S p a) b +
        (-1:ℤ)^(p+1) • integralSimplicialCrossAt n (p+1) q (by omega) a (integerFreeBoundary T q b) := by
  apply integerFreeChainToRational_injective n
  rw [integerFreeChainToRational_boundary,integralSimplicialCrossAt_rationalize,simplicialCrossProduct_boundary,
    tensorTotalBoundary_pure_positive,map_add,map_smul,map_add,map_smul,
    integralSimplicialCrossAt_rationalize,integralSimplicialCrossAt_rationalize,
    integerFreeChainToRational_boundary,integerFreeChainToRational_boundary]
  rw [← Int.cast_smul_eq_zsmul ℚ,Int.cast_pow,Int.cast_neg,Int.cast_one]

theorem integralSimplicialCrossAt_natural {S T S' T' : SSet.{0}} (f : S ⟶ S') (g : T ⟶ T')
    (n p q : ℕ) (h : p+q=n) (a : S _⦋p⦌ →₀ ℤ) (b : T _⦋q⦌ →₀ ℤ) :
    integerFreeChainMap (simplicialProductMap f g) n (integralSimplicialCrossAt n p q h a b) =
      integralSimplicialCrossAt n p q h (integerFreeChainMap f p a) (integerFreeChainMap g q b) := by
  apply integerFreeChainToRational_injective n
  rw [integerFreeChainToRational_map,integralSimplicialCrossAt_rationalize,simplicialCrossProduct_natural,
    tensorTotalInsert_natural,integralSimplicialCrossAt_rationalize,integerFreeChainToRational_map,
    integerFreeChainToRational_map,tensorPureChain_map]

theorem integralSimplicialCrossAt_zero_left {S T : SSet.{0}} (n p q : ℕ) (h : p+q=n)
    (b : T _⦋q⦌ →₀ ℤ) : integralSimplicialCrossAt (S:=S) n p q h 0 b = 0 := by
  apply integerFreeChainToRational_injective n
  rw [integralSimplicialCrossAt_rationalize n p q h]
  simp [tensorPureChain]

theorem integralSimplicialCrossAt_zero_right {S T : SSet.{0}} (n p q : ℕ) (h : p+q=n)
    (a : S _⦋p⦌ →₀ ℤ) : integralSimplicialCrossAt (T:=T) n p q h a 0 = 0 := by
  apply integerFreeChainToRational_injective n
  rw [integralSimplicialCrossAt_rationalize n p q h]
  simp [tensorPureChain]

open OAI.Topology.SingularHomology

theorem integerFreeChainMap_comp {S T U : SSet.{0}} (f : S ⟶ T) (g : T ⟶ U)
    (n : ℕ) (a : S _⦋n⦌ →₀ ℤ) :
    integerFreeChainMap (f ≫ g) n a = integerFreeChainMap g n (integerFreeChainMap f n a) := by
  induction a using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add,ha,hb]
  | single s r => simp only [integerFreeChainMap,Finsupp.lmapDomain_apply,Finsupp.mapDomain_single]; rfl

def topologicalProductMap {X Y U V : TopCat.{0}} (f : X ⟶ U) (g : Y ⟶ V) :
    topologicalProduct X Y ⟶ topologicalProduct U V :=
  TopCat.ofHom ((f.hom.comp ContinuousMap.fst).prodMk (g.hom.comp ContinuousMap.snd))

theorem singularProductIso_inv_natural {X Y U V : TopCat.{0}} (f : X ⟶ U) (g : Y ⟶ V) :
    (singularProductIso X Y).inv ≫ TopCat.toSSet.map (topologicalProductMap f g) =
      simplicialProductMap (TopCat.toSSet.map f) (TopCat.toSSet.map g) ≫ (singularProductIso U V).inv := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro s
  apply ULift.ext
  apply ConcreteCategory.hom_ext
  intro t
  rfl

def integralSingularCrossAt (X Y : TopCat.{0}) (n p q : ℕ) (h : p+q=n)
    (a : Chains ℤ X p) (b : Chains ℤ Y q) : Chains ℤ (topologicalProduct X Y) n :=
  integerFreeChainToOAI (topologicalProduct X Y) n (integerFreeChainMap (singularProductIso X Y).inv n
    (integralSimplicialCrossAt n p q h ((integerFreeChainToOAI X p).symm a) ((integerFreeChainToOAI Y q).symm b)))

theorem integralSingularCrossAt_boundary (X Y : TopCat.{0}) (n p q : ℕ) (h : (p+1)+(q+1)=n+1)
    (a : Chains ℤ X (p+1)) (b : Chains ℤ Y (q+1)) :
    Chains.boundary ℤ n (integralSingularCrossAt X Y (n+1) (p+1) (q+1) h a b) =
      integralSingularCrossAt X Y n p (q+1) (by omega) (Chains.boundary ℤ p a) b +
        (-1:ℤ)^(p+1) • integralSingularCrossAt X Y n (p+1) q (by omega) a (Chains.boundary ℤ q b) := by
  have ha : integerFreeBoundary (TopCat.toSSet.obj X) p ((integerFreeChainToOAI X (p+1)).symm a) =
      (integerFreeChainToOAI X p).symm (Chains.boundary ℤ p a) := by
    apply (integerFreeChainToOAI X p).injective
    rw [integerFreeChainToOAI_boundary,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  have hb : integerFreeBoundary (TopCat.toSSet.obj Y) q ((integerFreeChainToOAI Y (q+1)).symm b) =
      (integerFreeChainToOAI Y q).symm (Chains.boundary ℤ q b) := by
    apply (integerFreeChainToOAI Y q).injective
    rw [integerFreeChainToOAI_boundary,LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  unfold integralSingularCrossAt
  rw [← integerFreeChainToOAI_boundary,integerFreeChainMap_boundary,integralSimplicialCrossAt_boundary,ha,hb,
    map_add,map_smul,map_add,map_smul]

theorem integralSingularCrossAt_natural {X Y U V : TopCat.{0}} (f : X ⟶ U) (g : Y ⟶ V)
    (n p q : ℕ) (h : p+q=n) (a : Chains ℤ X p) (b : Chains ℤ Y q) :
    Chains.push ℤ (topologicalProductMap f g).hom n (integralSingularCrossAt X Y n p q h a b) =
      integralSingularCrossAt U V n p q h (Chains.push ℤ f.hom p a) (Chains.push ℤ g.hom q b) := by
  have ha : (integerFreeChainToOAI U p).symm (Chains.push ℤ f.hom p a) =
      integerFreeChainMap (TopCat.toSSet.map f) p ((integerFreeChainToOAI X p).symm a) := by
    apply (integerFreeChainToOAI U p).injective
    rw [LinearEquiv.apply_symm_apply,integerFreeChainToOAI_map,LinearEquiv.apply_symm_apply]
  have hb : (integerFreeChainToOAI V q).symm (Chains.push ℤ g.hom q b) =
      integerFreeChainMap (TopCat.toSSet.map g) q ((integerFreeChainToOAI Y q).symm b) := by
    apply (integerFreeChainToOAI V q).injective
    rw [LinearEquiv.apply_symm_apply,integerFreeChainToOAI_map,LinearEquiv.apply_symm_apply]
  unfold integralSingularCrossAt
  rw [ha,hb,← integralSimplicialCrossAt_natural,← integerFreeChainToOAI_map,← integerFreeChainMap_comp,
    singularProductIso_inv_natural,integerFreeChainMap_comp]

def relativeProductSupport {X Y : TopCat.{0}} (A : Set X) (B : Set Y) : Set (topologicalProduct X Y) :=
  Prod.fst ⁻¹' A ∪ Prod.snd ⁻¹' B

theorem integralSingularCrossAt_supported_left {X Y : TopCat.{0}} {A : Set X} (B : Set Y)
    (n p q : ℕ) (h : p+q=n) (a : Chains ℤ X p) (b : Chains ℤ Y q)
    (ha : a ∈ Chains.supportedIn ℤ A p) :
    integralSingularCrossAt X Y n p q h a b ∈ Chains.supportedIn ℤ (relativeProductSupport A B) n := by
  rw [← Chains.range_push_inclusion] at ha
  obtain ⟨x,rfl⟩ := ha
  let f : TopCat.of A ⟶ X := TopCat.ofHom (Chains.inclusion A)
  have hl := integralSingularCrossAt_natural f (𝟙 Y) n p q h x b
  change _ = integralSingularCrossAt X Y n p q h (Chains.push ℤ (Chains.inclusion A) p x)
    (Chains.push ℤ (ContinuousMap.id Y) q b) at hl
  rw [push_id] at hl
  rw [← hl]
  have hm : MapsTo (topologicalProductMap f (𝟙 Y)).hom Set.univ (relativeProductSupport A B) :=
    fun z _ => Or.inl z.1.property
  exact Chains.push_supportedIn ℤ _ hm n (Chains.mem_supportedIn_univ _)

theorem integralSingularCrossAt_supported_right {X Y : TopCat.{0}} (A : Set X) {B : Set Y}
    (n p q : ℕ) (h : p+q=n) (a : Chains ℤ X p) (b : Chains ℤ Y q)
    (hb : b ∈ Chains.supportedIn ℤ B q) :
    integralSingularCrossAt X Y n p q h a b ∈ Chains.supportedIn ℤ (relativeProductSupport A B) n := by
  rw [← Chains.range_push_inclusion] at hb
  obtain ⟨y,rfl⟩ := hb
  let g : TopCat.of B ⟶ Y := TopCat.ofHom (Chains.inclusion B)
  have hr := integralSingularCrossAt_natural (𝟙 X) g n p q h a y
  change _ = integralSingularCrossAt X Y n p q h (Chains.push ℤ (ContinuousMap.id X) p a)
    (Chains.push ℤ (Chains.inclusion B) q y) at hr
  rw [push_id] at hr
  rw [← hr]
  have hm : MapsTo (topologicalProductMap (𝟙 X) g).hom Set.univ (relativeProductSupport A B) :=
    fun z _ => Or.inr z.2.property
  exact Chains.push_supportedIn ℤ _ hm n (Chains.mem_supportedIn_univ _)

theorem integralSingularCrossAt_relativeCycle {X Y : TopCat.{0}} (A : Set X) (B : Set Y)
    (n p q : ℕ) (h : (p+1)+(q+1)=n+1) (a : Chains ℤ X (p+1)) (b : Chains ℤ Y (q+1))
    (ha : Chains.boundary ℤ p a ∈ Chains.supportedIn ℤ A p)
    (hb : Chains.boundary ℤ q b ∈ Chains.supportedIn ℤ B q) :
    ((Chains.supportedComplex ℤ (relativeProductSupport A B)).projection.f (n+1)
      (integralSingularCrossAt X Y (n+1) (p+1) (q+1) h a b)) ∈
      (Relative.complex ℤ (relativeProductSupport A B)).cycles (n+1) := by
  apply (Subcomplex.projection_mem_cycles _).mpr
  change Chains.boundary ℤ n (integralSingularCrossAt X Y (n+1) (p+1) (q+1) h a b) ∈
    Chains.supportedIn ℤ (relativeProductSupport A B) n
  rw [integralSingularCrossAt_boundary]
  exact Submodule.add_mem _ (integralSingularCrossAt_supported_left B _ _ _ _ _ _ ha)
    (Submodule.smul_mem _ _ (integralSingularCrossAt_supported_right A _ _ _ _ _ _ hb))

theorem integralSingularCrossAt_closed (X Y : TopCat.{0}) (n p q : ℕ) (h : (p+1)+(q+1)=n+1)
    (a : Chains ℤ X (p+1)) (b : Chains ℤ Y (q+1))
    (ha : Chains.boundary ℤ p a = 0) (hb : Chains.boundary ℤ q b = 0) :
    Chains.boundary ℤ n (integralSingularCrossAt X Y (n+1) (p+1) (q+1) h a b) = 0 := by
  rw [integralSingularCrossAt_boundary,ha,hb]
  unfold integralSingularCrossAt
  rw [map_zero ((integerFreeChainToOAI X p).symm),map_zero ((integerFreeChainToOAI Y q).symm),
    integralSimplicialCrossAt_zero_left,integralSimplicialCrossAt_zero_right]
  simp

def integerAbsoluteCycleClass (X : TopCat.{0}) (n : ℕ) (z : Chains ℤ X (n+1))
    (hz : Chains.boundary ℤ n z = 0) : integralHomology X (n+1) :=
  (integralAbsoluteHomologyEquiv X (n+1)).symm
    ((singularComplex ℤ X).cycleClass z ((singularComplex ℤ X).mem_cycles_succ n z |>.mpr hz))

theorem integerAbsoluteCycleClass_exists (X : TopCat.{0}) (n : ℕ) (z : integralHomology X (n+1)) :
    ∃ (x : Chains ℤ X (n+1)) (hx : Chains.boundary ℤ n x = 0), integerAbsoluteCycleClass X n x hx = z := by
  obtain ⟨x,hx,h⟩ := (singularComplex ℤ X).exists_representative (n+1) (integralAbsoluteHomologyEquiv X (n+1) z)
  exact ⟨x,(singularComplex ℤ X).mem_cycles_succ n x |>.mp hx,
    (congrArg (integralAbsoluteHomologyEquiv X (n+1)).symm h).trans (LinearEquiv.symm_apply_apply _ _)⟩

theorem integerFreeChainMap_id (S : SSet.{0}) (n : ℕ) (a : S _⦋n⦌ →₀ ℤ) :
    integerFreeChainMap (𝟙 S) n a = a := by
  exact Finsupp.mapDomain_id

theorem freeSimplicialComplexMap_identity (S : SSet.{0}) : freeSimplicialComplexMap (𝟙 S) = 𝟙 _ := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  exact Finsupp.mapDomain_id

def integerFreeCycleToRational {S : SSet.{0}} (n : ℕ) (a : S _⦋n+1⦌ →₀ ℤ)
    (ha : integerFreeBoundary S n a = 0) : simplicialCycles S (n+1) :=
  ⟨integerFreeChainToRational (n+1) a,by
    change (freeSimplicialComplex S).d (n+1) n (integerFreeChainToRational (n+1) a) = 0
    rw [freeSimplicialComplex_d]
    change freeSimplicialBoundary S n (integerFreeChainToRational (n+1) a) = 0
    rw [← integerFreeChainToRational_boundary,ha,map_zero]⟩

theorem integerAbsoluteCycleClass_rationalize (X : TopCat.{0}) (n : ℕ)
    (z : Chains ℤ X (n+1)) (hz : Chains.boundary ℤ n z = 0) :
    let a := (integerFreeChainToOAI X (n+1)).symm z
    let ha : integerFreeBoundary (TopCat.toSSet.obj X) n a = 0 := by
      apply (integerFreeChainToOAI X n).injective
      rw [integerFreeChainToOAI_boundary,LinearEquiv.apply_symm_apply,map_zero]
      exact hz
    let aR := integerFreeCycleToRational n a ha
    integralToRationalHomology X (n+1) (integerAbsoluteCycleClass X n z hz) =
      (freeSingularHomologyIso X (n+1)).hom (chainClass _ (n+1) aR) := by
  dsimp only
  let a := (integerFreeChainToOAI X (n+1)).symm z
  let A := singularComplex ℤ X
  have ha : integerFreeBoundary (TopCat.toSSet.obj X) n a = 0 := by
    apply (integerFreeChainToOAI X n).injective
    rw [integerFreeChainToOAI_boundary,LinearEquiv.apply_symm_apply,map_zero]
    exact hz
  let x := integerFreeChainToOAI X (n+1) (integerFreeChainMap (𝟙 (TopCat.toSSet.obj X)) (n+1) a)
  have hx : x = z := by
    change integerFreeChainToOAI X (n+1) (integerFreeChainMap (𝟙 (TopCat.toSSet.obj X)) (n+1) a) = z
    rw [integerFreeChainMap_id,LinearEquiv.apply_symm_apply]
  have h := integerFreeCycle_rationalization X (𝟙 (TopCat.toSSet.obj X)) n a ha
  have hc : (integralAbsoluteHomologyEquiv X (n+1)).symm (A.cycleClass x (by rw [hx]; exact (A.mem_cycles_succ n z).mpr hz)) =
      integerAbsoluteCycleClass X n z hz :=
    congrArg (fun v => (integralAbsoluteHomologyEquiv X (n+1)).symm (A.quotientMap (n+1) v)) (Subtype.ext hx)
  change integralToRationalHomology X (n+1) ((integralAbsoluteHomologyEquiv X (n+1)).symm (A.cycleClass x _)) = _ at h
  rw [hc,freeSimplicialComplexMap_identity,Category.id_comp] at h
  exact h

theorem integralSingularCrossAt_rationalized_cycle (X Y : TopCat.{0}) (n p q : ℕ)
    (h : (p+1)+(q+1)=n+1) (a : Chains ℤ X (p+1)) (b : Chains ℤ Y (q+1))
    (ha : Chains.boundary ℤ p a = 0) (hb : Chains.boundary ℤ q b = 0) :
    integralToRationalHomology (topologicalProduct X Y) (n+1)
      (integerAbsoluteCycleClass (topologicalProduct X Y) n
        (integralSingularCrossAt X Y (n+1) (p+1) (q+1) h a b)
        (integralSingularCrossAt_closed X Y n p q h a b ha hb)) =
      rationalHomologyCrossProductAt X Y (p+1) (q+1) (n+1) h
        (integralToRationalHomology X (p+1) (integerAbsoluteCycleClass X p a ha))
        (integralToRationalHomology Y (q+1) (integerAbsoluteCycleClass Y q b hb)) := by
  let S := TopCat.toSSet.obj X
  let T := TopCat.toSSet.obj Y
  let P := topologicalProduct X Y
  let C := simplicialProduct S T
  let f := (singularProductIso X Y).inv
  let x := (integerFreeChainToOAI X (p+1)).symm a
  let y := (integerFreeChainToOAI Y (q+1)).symm b
  have hx : integerFreeBoundary S p x = 0 := by
    apply (integerFreeChainToOAI X p).injective
    rw [integerFreeChainToOAI_boundary,LinearEquiv.apply_symm_apply,map_zero]
    exact ha
  have hy : integerFreeBoundary T q y = 0 := by
    apply (integerFreeChainToOAI Y q).injective
    rw [integerFreeChainToOAI_boundary,LinearEquiv.apply_symm_apply,map_zero]
    exact hb
  let w := integralSimplicialCrossAt (n+1) (p+1) (q+1) h x y
  have hw : integerFreeBoundary C n w = 0 := by
    dsimp only [w]
    rw [integralSimplicialCrossAt_boundary,hx,hy,integralSimplicialCrossAt_zero_left,
      integralSimplicialCrossAt_zero_right,smul_zero,add_zero]
  let xr := integerFreeCycleToRational p x hx
  let yr := integerFreeCycleToRational q y hy
  let wr := integerFreeCycleToRational n w hw
  let v : simplicialCycles C (n+1) := simplicialCrossCycle S T (n+1)
    ⟨tensorTotalInsert S T (p+1) (q+1) (n+1) h (tensorPureChain S T (p+1) (q+1) xr.val yr.val),
      tensorPureCycle_closed xr.val yr.val xr.property yr.property (n+1) h⟩
  have hwr : wr = v := by
    apply Subtype.ext
    exact integralSimplicialCrossAt_rationalize (n+1) (p+1) (q+1) h x y
  have hP := integerFreeCycle_rationalization P f n w hw
  change integralToRationalHomology P (n+1) (integerAbsoluteCycleClass P n
      (integralSingularCrossAt X Y (n+1) (p+1) (q+1) h a b)
      (integralSingularCrossAt_closed X Y n p q h a b ha hb)) =
    HomologicalComplex.homologyMap (freeSimplicialComplexMap f ≫ (simpChainFreeComplexIso (TopCat.toSSet.obj P)).inv)
      (n+1) (chainClass _ (n+1) wr) at hP
  rw [HomologicalComplex.homologyMap_comp,hwr] at hP
  have hpc : HomologicalComplex.homologyMap (freeSimplicialComplexMap f ≫
      (simpChainFreeComplexIso (TopCat.toSSet.obj P)).inv) (n+1) (chainClass _ (n+1) v) =
      singularPureCrossClass X Y (n+1) (p+1) (q+1) h xr yr := by
    rw [HomologicalComplex.homologyMap_comp]
    rfl
  have haR := integerAbsoluteCycleClass_rationalize X p a ha
  have hbR := integerAbsoluteCycleClass_rationalize Y q b hb
  rw [haR,hbR]
  have hk : singularPureCrossClass X Y (n+1) (p+1) (q+1) h xr yr =
      rationalHomologyCrossProductAt X Y (p+1) (q+1) (n+1) h
        ((freeSingularHomologyIso X (p+1)).hom (chainClass _ (p+1) xr))
        ((freeSingularHomologyIso Y (q+1)).hom (chainClass _ (q+1) yr)) := by
    apply (singularKunnethEquiv X Y (n+1)).injective
    rw [singularKunnethEquiv_pure]
    exact ((singularKunnethEquiv X Y (n+1)).apply_symm_apply _).symm
  exact hP.trans ((ConcreteCategory.congr_hom (HomologicalComplex.homologyMap_comp
    (freeSimplicialComplexMap f) (simpChainFreeComplexIso (TopCat.toSSet.obj P)).inv (n+1))
      (chainClass _ (n+1) v)).symm.trans (hpc.trans hk))

def integralHomologyCrossProductAt (X Y : TopCat.{0}) (n p q : ℕ) (h : (p+1)+(q+1)=n+1)
    (a : integralHomology X (p+1)) (b : integralHomology Y (q+1)) :
    integralHomology (topologicalProduct X Y) (n+1) :=
  let A := integerAbsoluteCycleClass_exists X p a
  let B := integerAbsoluteCycleClass_exists Y q b
  integerAbsoluteCycleClass (topologicalProduct X Y) n
    (integralSingularCrossAt X Y (n+1) (p+1) (q+1) h A.choose B.choose)
    (integralSingularCrossAt_closed X Y n p q h A.choose B.choose A.choose_spec.choose B.choose_spec.choose)

theorem integralHomologyCrossProductAt_rationalize (X Y : TopCat.{0}) (n p q : ℕ)
    (h : (p+1)+(q+1)=n+1) (a : integralHomology X (p+1)) (b : integralHomology Y (q+1)) :
    integralToRationalHomology (topologicalProduct X Y) (n+1) (integralHomologyCrossProductAt X Y n p q h a b) =
      rationalHomologyCrossProductAt X Y (p+1) (q+1) (n+1) h
        (integralToRationalHomology X (p+1) a) (integralToRationalHomology Y (q+1) b) := by
  let A := integerAbsoluteCycleClass_exists X p a
  let B := integerAbsoluteCycleClass_exists Y q b
  have hn := integralSingularCrossAt_rationalized_cycle X Y n p q h A.choose B.choose
    A.choose_spec.choose B.choose_spec.choose
  rw [A.choose_spec.choose_spec,B.choose_spec.choose_spec] at hn
  exact hn

theorem CircleAtlas.OpenCover.integralFreeCycleLift {X I κ : Type} [TopologicalSpace X]
    {A : CircleAtlas X I} (C : A.OpenCover κ) (n : ℕ) (a : integralHomology (TopCat.of X) (n+1)) :
    ∃ (x : (C.small : SSet) _⦋n+1⦌ →₀ ℤ) (hx : integerFreeBoundary (C.small : SSet) n x = 0),
      integralToRationalHomology (TopCat.of X) (n+1) a =
        (C.homologyIso (n+1)).hom (chainClass _ (n+1) (integerFreeCycleToRational n x hx)) := by
  let T := TopCat.of X
  let K := oaiCoverComplex ℤ C.sets
  let e := K.inclusion.homologyEquiv (oaiCoverComplex_quasiIso ℤ C.sets C.open_sets C.cover) (n+1)
  obtain ⟨b,hb⟩ := e.surjective (integralAbsoluteHomologyEquiv T (n+1) a)
  obtain ⟨z,hz,hz'⟩ := K.complex.exists_representative (n+1) b
  rw [← hz'] at hb
  change K.inclusion.homologyMap (n+1) (K.complex.cycleClass z hz) = integralAbsoluteHomologyEquiv T (n+1) a at hb
  rw [ChainMap.homologyMap_cycleClass] at hb
  have hz0 := (K.complex.mem_cycles_succ n z).mp hz
  let x : (C.small : SSet) _⦋n+1⦌ →₀ ℤ := integerCoverChainCoordinates C.sets (n+1) z
  have hx : integerFreeBoundary (C.small : SSet) n x = 0 := by
    apply integerFreeChainToRational_injective n
    rw (transparency:=.default) [integerFreeChainToRational_boundary,map_zero]
    change freeSimplicialBoundary (smallSingularSubcomplex (TopCat.of X) C.sets) n
      (integerCoverChainToRational C.sets (n+1) z) = 0
    rw [← integerCoverChainToRational_boundary C.sets n z,hz0]
    exact (integerCoverChainToRational C.sets n).map_zero
  refine ⟨x,hx,?_⟩
  have he := integerFreeCycle_rationalization T C.small.ι n x hx
  have hxz : integerFreeChainToOAI T (n+1) (integerFreeChainMap C.small.ι (n+1) x) = K.inclusion.f (n+1) z :=
    integerFreeChainToOAI_small C.sets (n+1) z
  have ha : (integralAbsoluteHomologyEquiv T (n+1)).symm ((singularComplex ℤ X).cycleClass
      (integerFreeChainToOAI T (n+1) (integerFreeChainMap C.small.ι (n+1) x))
      (by rw [hxz]; exact K.inclusion.maps_cycles hz)) = a := by
    apply (integralAbsoluteHomologyEquiv T (n+1)).injective
    rw [LinearEquiv.apply_symm_apply]
    exact (congrArg ((singularComplex ℤ X).quotientMap (n+1)) (Subtype.ext hxz)).trans hb
  change integralToRationalHomology T (n+1) ((integralAbsoluteHomologyEquiv T (n+1)).symm _) = _ at he
  rw [ha,HomologicalComplex.homologyMap_comp] at he
  exact he

end Novikov
