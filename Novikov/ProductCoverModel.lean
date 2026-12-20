module

public import Novikov.ChainHomologyBasis
public import Novikov.EquivariantEilenbergZilber
public import Novikov.MatrixCoverChoice
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Novikov.FormTensorClass
public import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
public import Novikov.MatrixCoverModel
public import Novikov.MapExtend
public import Novikov.TensorTotalModels

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive HomologicalComplex
open scoped Simplicial Classical

namespace Novikov

open Novikov.AdditiveAdjoint

section Tensor

variable (S T : SSet.{0})

def tensorContract (p q : ℕ) (φ : freeSimplicialChain T q →ₗ[ℚ] ℚ) :
    tensorPairChains S T p q →ₗ[ℚ] freeSimplicialChain S p :=
  Finsupp.linearCombination ℚ (fun v => φ (Finsupp.single v.2 1) • Finsupp.single v.1 1)

def tensorPure (p q : ℕ) :
    freeSimplicialChain S p →ₗ[ℚ] freeSimplicialChain T q →ₗ[ℚ] tensorPairChains S T p q :=
  Finsupp.linearCombination ℚ (fun x => tensorRightInsert S T p q x)

def tensorApply (p q r : ℕ) (k : freeSimplicialChain T q →ₗ[ℚ] freeSimplicialChain T r) :
    tensorPairChains S T p q →ₗ[ℚ] tensorPairChains S T p r :=
  Finsupp.linearCombination ℚ (fun v => tensorRightInsert S T p r v.1 (k (Finsupp.single v.2 1)))

theorem freeSimplicialChain_single_smul {U : SSet.{0}} {n : ℕ} (x : U _⦋n⦌) (r : ℚ) :
    (Finsupp.single x r : freeSimplicialChain U n) = r • Finsupp.single x 1 := by
  rw [Finsupp.smul_single,smul_eq_mul,mul_one]

theorem tensorContract_single (p q : ℕ) (φ : freeSimplicialChain T q →ₗ[ℚ] ℚ) (x : S _⦋p⦌) (y : T _⦋q⦌) :
    tensorContract S T p q φ (Finsupp.single (x,y) 1) = φ (Finsupp.single y 1) • Finsupp.single x 1 :=
  (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

theorem tensorApply_single (p q r : ℕ) (k : freeSimplicialChain T q →ₗ[ℚ] freeSimplicialChain T r)
    (x : S _⦋p⦌) (y : T _⦋q⦌) :
    tensorApply S T p q r k (Finsupp.single (x,y) 1) = tensorRightInsert S T p r x (k (Finsupp.single y 1)) :=
  (Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)

theorem tensorPure_single (p q : ℕ) (x : S _⦋p⦌) (c : freeSimplicialChain T q) :
    tensorPure S T p q (Finsupp.single x 1) c = tensorRightInsert S T p q x c :=
  LinearMap.congr_fun ((Finsupp.linearCombination_single _ _ _).trans (one_smul _ _)) c

theorem tensorRightInsert_single (p q : ℕ) (x : S _⦋p⦌) (y : T _⦋q⦌) (r : ℚ) :
    tensorRightInsert S T p q x (Finsupp.single y r) = Finsupp.single (x,y) r :=
  Finsupp.mapDomain_single

theorem tensorLeftInsert_single (p q : ℕ) (x : S _⦋p⦌) (y : T _⦋q⦌) (r : ℚ) :
    tensorLeftInsert S T p q y (Finsupp.single x r) = Finsupp.single (x,y) r :=
  Finsupp.mapDomain_single

theorem tensorPairChains_ext {p q : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    {f g : tensorPairChains S T p q →ₗ[ℚ] M}
    (h : ∀ (x : S _⦋p⦌) (y : T _⦋q⦌), f (Finsupp.single (x,y) 1) = g (Finsupp.single (x,y) 1)) : f=g := by
  refine Finsupp.lhom_ext fun v r => ?_
  have e : Finsupp.single v r = r • (Finsupp.single v 1 : tensorPairChains S T p q) := by
    rw [Finsupp.smul_single,smul_eq_mul,mul_one]
  rw [e,map_smul,map_smul]
  exact congrArg (r • ·) (h v.1 v.2)

theorem tensorBilinear_ext {p q : ℕ} {M : Type*} [AddCommGroup M] [Module ℚ M]
    {f g : freeSimplicialChain S p →ₗ[ℚ] freeSimplicialChain T q →ₗ[ℚ] M}
    (h : ∀ (x : S _⦋p⦌) (y : T _⦋q⦌),
      f (Finsupp.single x 1) (Finsupp.single y 1) = g (Finsupp.single x 1) (Finsupp.single y 1)) : f=g := by
  refine Finsupp.lhom_ext fun x r => ?_
  refine Finsupp.lhom_ext fun y s => ?_
  rw [freeSimplicialChain_single_smul x r,freeSimplicialChain_single_smul y s]
  simp only [map_smul,LinearMap.smul_apply,h]

theorem tensorContract_pure (p q : ℕ) (φ : freeSimplicialChain T q →ₗ[ℚ] ℚ) (a : freeSimplicialChain S p)
    (c : freeSimplicialChain T q) : tensorContract S T p q φ (tensorPure S T p q a c) = φ c • a := by
  have h : (tensorPure S T p q).compr₂ (tensorContract S T p q φ) =
      (φ.smulRight (LinearMap.id : freeSimplicialChain S p →ₗ[ℚ] _)).flip := by
    refine tensorBilinear_ext S T fun x y => ?_
    change tensorContract S T p q φ (tensorPure S T p q (Finsupp.single x 1) (Finsupp.single y 1)) =
      φ (Finsupp.single y 1) • Finsupp.single x 1
    rw [tensorPure_single,tensorRightInsert_single,tensorContract_single]
  exact LinearMap.congr_fun (LinearMap.congr_fun h a) c

theorem tensorContract_leftBoundary (p q : ℕ) (φ : freeSimplicialChain T q →ₗ[ℚ] ℚ)
    (z : tensorPairChains S T (p+1) q) :
    tensorContract S T p q φ (tensorLeftBoundary S T p q z) =
      freeSimplicialBoundary S p (tensorContract S T (p+1) q φ z) := by
  have h : (tensorContract S T p q φ).comp (tensorLeftBoundary S T p q) =
      (freeSimplicialBoundary S p).comp (tensorContract S T (p+1) q φ) := by
    refine tensorPairChains_ext S T fun x y => ?_
    have h₁ : (tensorContract S T p q φ).comp (tensorLeftInsert S T p q y) =
        φ (Finsupp.single y 1) • LinearMap.id := by
      refine Finsupp.lhom_ext fun u r => ?_
      change tensorContract S T p q φ (tensorLeftInsert S T p q y (Finsupp.single u r)) =
        φ (Finsupp.single y 1) • Finsupp.single u r
      rw [tensorLeftInsert_single,
        show Finsupp.single (u,y) r = r • (Finsupp.single (u,y) 1 : tensorPairChains S T p q) by
          rw [Finsupp.smul_single,smul_eq_mul,mul_one],
        map_smul,tensorContract_single,smul_comm,←freeSimplicialChain_single_smul]
    change tensorContract S T p q φ (tensorLeftBoundary S T p q (Finsupp.single (x,y) 1)) =
      freeSimplicialBoundary S p (tensorContract S T (p+1) q φ (Finsupp.single (x,y) 1))
    rw [←tensorLeftInsert_single,tensorLeftBoundary_insert,tensorLeftInsert_single,tensorContract_single,
      map_smul]
    exact LinearMap.congr_fun h₁ _
  exact LinearMap.congr_fun h z

theorem tensorContract_rightBoundary (p q : ℕ) (φ : freeSimplicialChain T q →ₗ[ℚ] ℚ)
    (z : tensorPairChains S T p (q+1)) :
    tensorContract S T p q φ (tensorRightBoundary S T p q z) =
      tensorContract S T p (q+1) (φ.comp (freeSimplicialBoundary T q)) z := by
  have h : (tensorContract S T p q φ).comp (tensorRightBoundary S T p q) =
      tensorContract S T p (q+1) (φ.comp (freeSimplicialBoundary T q)) := by
    refine tensorPairChains_ext S T fun x y => ?_
    change tensorContract S T p q φ (tensorRightBoundary S T p q (Finsupp.single (x,y) 1)) =
      tensorContract S T p (q+1) (φ.comp (freeSimplicialBoundary T q)) (Finsupp.single (x,y) 1)
    rw [←tensorRightInsert_single,tensorRightBoundary_insert,←tensorPure_single,tensorContract_pure]
    have e : tensorRightInsert S T p (q+1) x (Finsupp.single y 1) = Finsupp.single (x,y) 1 :=
      tensorRightInsert_single S T p (q+1) x y 1
    refine Eq.trans ?_ (congrArg (tensorContract S T p (q+1) (φ.comp (freeSimplicialBoundary T q))) e).symm
    exact (tensorContract_single S T p (q+1) (φ.comp (freeSimplicialBoundary T q)) x y).symm
  exact LinearMap.congr_fun h z

theorem tensorPure_leftBoundary (p q : ℕ) (a : freeSimplicialChain S (p+1)) (c : freeSimplicialChain T q) :
    tensorLeftBoundary S T p q (tensorPure S T (p+1) q a c) =
      tensorPure S T p q (freeSimplicialBoundary S p a) c := by
  have h : (tensorPure S T (p+1) q).compr₂ (tensorLeftBoundary S T p q) =
      (tensorPure S T p q).comp (freeSimplicialBoundary S p) := by
    refine tensorBilinear_ext S T fun x y => ?_
    have hl (b : freeSimplicialChain S p) : tensorPure S T p q b (Finsupp.single y 1) =
        tensorLeftInsert S T p q y b := by
      have e : (tensorPure S T p q).flip (Finsupp.single y 1) = tensorLeftInsert S T p q y := by
        refine Finsupp.lhom_ext fun u r => ?_
        change tensorPure S T p q (Finsupp.single u r) (Finsupp.single y 1) =
          tensorLeftInsert S T p q y (Finsupp.single u r)
        rw [freeSimplicialChain_single_smul u r,map_smul,LinearMap.smul_apply,tensorPure_single,
          tensorRightInsert_single,map_smul,tensorLeftInsert_single]
      exact LinearMap.congr_fun e b
    change tensorLeftBoundary S T p q (tensorPure S T (p+1) q (Finsupp.single x 1) (Finsupp.single y 1)) =
      tensorPure S T p q (freeSimplicialBoundary S p (Finsupp.single x 1)) (Finsupp.single y 1)
    rw [hl,tensorPure_single,tensorRightInsert_single,←tensorLeftInsert_single,tensorLeftBoundary_insert]
  exact LinearMap.congr_fun (LinearMap.congr_fun h a) c

theorem tensorPure_rightBoundary (p q : ℕ) (a : freeSimplicialChain S p) (c : freeSimplicialChain T (q+1)) :
    tensorRightBoundary S T p q (tensorPure S T p (q+1) a c) =
      tensorPure S T p q a (freeSimplicialBoundary T q c) := by
  have h : (tensorPure S T p (q+1)).compr₂ (tensorRightBoundary S T p q) =
      (tensorPure S T p q).compl₂ (freeSimplicialBoundary T q) := by
    refine tensorBilinear_ext S T fun x y => ?_
    change tensorRightBoundary S T p q (tensorPure S T p (q+1) (Finsupp.single x 1) (Finsupp.single y 1)) =
      tensorPure S T p q (Finsupp.single x 1) (freeSimplicialBoundary T q (Finsupp.single y 1))
    rw [tensorPure_single,tensorPure_single,tensorRightBoundary_insert]
  exact LinearMap.congr_fun (LinearMap.congr_fun h a) c

theorem tensorApply_leftBoundary (p q r : ℕ) (k : freeSimplicialChain T q →ₗ[ℚ] freeSimplicialChain T r)
    (z : tensorPairChains S T (p+1) q) :
    tensorLeftBoundary S T p r (tensorApply S T (p+1) q r k z) =
      tensorApply S T p q r k (tensorLeftBoundary S T p q z) := by
  have h : (tensorLeftBoundary S T p r).comp (tensorApply S T (p+1) q r k) =
      (tensorApply S T p q r k).comp (tensorLeftBoundary S T p q) := by
    refine tensorPairChains_ext S T fun x y => ?_
    have hp (b : freeSimplicialChain S p) :
        tensorApply S T p q r k (tensorPure S T p q b (Finsupp.single y 1)) =
          tensorPure S T p r b (k (Finsupp.single y 1)) := by
      have e : (tensorApply S T p q r k).comp ((tensorPure S T p q).flip (Finsupp.single y 1)) =
          (tensorPure S T p r).flip (k (Finsupp.single y 1)) := by
        refine Finsupp.lhom_ext fun u s => ?_
        change tensorApply S T p q r k (tensorPure S T p q (Finsupp.single u s) (Finsupp.single y 1)) =
          tensorPure S T p r (Finsupp.single u s) (k (Finsupp.single y 1))
        rw [freeSimplicialChain_single_smul u s,map_smul,map_smul,LinearMap.smul_apply,LinearMap.smul_apply,
          map_smul,tensorPure_single,tensorPure_single,tensorRightInsert_single,tensorApply_single]
      exact LinearMap.congr_fun e b
    change tensorLeftBoundary S T p r (tensorApply S T (p+1) q r k (Finsupp.single (x,y) 1)) =
      tensorApply S T p q r k (tensorLeftBoundary S T p q (Finsupp.single (x,y) 1))
    rw [tensorApply_single,←tensorPure_single,tensorPure_leftBoundary,←tensorRightInsert_single,
      ←tensorPure_single,tensorPure_leftBoundary,hp]
  exact LinearMap.congr_fun h z

theorem tensorApply_rightInsert (p q r : ℕ) (k : freeSimplicialChain T q →ₗ[ℚ] freeSimplicialChain T r)
    (x : S _⦋p⦌) (c : freeSimplicialChain T q) :
    tensorApply S T p q r k (tensorRightInsert S T p q x c) = tensorRightInsert S T p r x (k c) := by
  have h : (tensorApply S T p q r k).comp (tensorRightInsert S T p q x) =
      (tensorRightInsert S T p r x).comp k := by
    refine Finsupp.lhom_ext fun y s => ?_
    change tensorApply S T p q r k (tensorRightInsert S T p q x (Finsupp.single y s)) =
      tensorRightInsert S T p r x (k (Finsupp.single y s))
    rw [tensorRightInsert_single,freeSimplicialChain_single_smul y s,
      show Finsupp.single (x,y) s = s • (Finsupp.single (x,y) 1 : tensorPairChains S T p q) by
        rw [Finsupp.smul_single,smul_eq_mul,mul_one],
      map_smul,tensorApply_single,map_smul,map_smul]
  exact LinearMap.congr_fun h c

theorem tensorApply_rightBoundary (p q r : ℕ) (k : freeSimplicialChain T q →ₗ[ℚ] freeSimplicialChain T (r+1))
    (z : tensorPairChains S T p q) :
    tensorRightBoundary S T p r (tensorApply S T p q (r+1) k z) =
      tensorApply S T p q r ((freeSimplicialBoundary T r).comp k) z := by
  have h : (tensorRightBoundary S T p r).comp (tensorApply S T p q (r+1) k) =
      tensorApply S T p q r ((freeSimplicialBoundary T r).comp k) := by
    refine tensorPairChains_ext S T fun x y => ?_
    change tensorRightBoundary S T p r (tensorApply S T p q (r+1) k (Finsupp.single (x,y) 1)) =
      tensorApply S T p q r ((freeSimplicialBoundary T r).comp k) (Finsupp.single (x,y) 1)
    rw [tensorApply_single,tensorApply_single,tensorRightBoundary_insert]
    rfl
  exact LinearMap.congr_fun h z

theorem tensorApply_of_rightBoundary (p q r : ℕ) (k : freeSimplicialChain T q →ₗ[ℚ] freeSimplicialChain T r)
    (z : tensorPairChains S T p (q+1)) :
    tensorApply S T p q r k (tensorRightBoundary S T p q z) =
      tensorApply S T p (q+1) r (k.comp (freeSimplicialBoundary T q)) z := by
  have h : (tensorApply S T p q r k).comp (tensorRightBoundary S T p q) =
      tensorApply S T p (q+1) r (k.comp (freeSimplicialBoundary T q)) := by
    refine tensorPairChains_ext S T fun x y => ?_
    change tensorApply S T p q r k (tensorRightBoundary S T p q (Finsupp.single (x,y) 1)) =
      tensorApply S T p (q+1) r (k.comp (freeSimplicialBoundary T q)) (Finsupp.single (x,y) 1)
    rw [←tensorRightInsert_single,tensorRightBoundary_insert,tensorApply_rightInsert,tensorRightInsert_single,
      tensorApply_single]
    rfl
  exact LinearMap.congr_fun h z

theorem tensorApply_id_sub_sum (p q : ℕ) {κ : Type*} [Fintype κ]
    (φ : κ → (freeSimplicialChain T q →ₗ[ℚ] ℚ)) (c : κ → freeSimplicialChain T q)
    (k : freeSimplicialChain T q →ₗ[ℚ] freeSimplicialChain T q)
    (hk : ∀ x, k x = x-∑ i, φ i x • c i) (z : tensorPairChains S T p q) :
    tensorApply S T p q q k z =
      z-∑ i, tensorPure S T p q (tensorContract S T p q (φ i) z) (c i) := by
  have h : tensorApply S T p q q k =
      LinearMap.id-∑ i, ((tensorPure S T p q).flip (c i)).comp (tensorContract S T p q (φ i)) := by
    refine tensorPairChains_ext S T fun x y => ?_
    rw [tensorApply_single,hk,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.sum_apply,map_sub,map_sum,
      tensorRightInsert_single]
    refine congrArg (Finsupp.single (x,y) 1 - ·) (Finset.sum_congr rfl fun i _ => ?_)
    change tensorRightInsert S T p q x (φ i (Finsupp.single y 1) • c i) =
      tensorPure S T p q (tensorContract S T p q (φ i) (Finsupp.single (x,y) 1)) (c i)
    rw [tensorContract_single,map_smul,map_smul,LinearMap.smul_apply,tensorPure_single]
  rw [h,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.sum_apply]
  rfl

theorem tensorPure_boundary_closed (p q : ℕ) (a : freeSimplicialChain S (p+1)) (b : freeSimplicialChain S p)
    (c : freeSimplicialChain T q) (c' : freeSimplicialChain T (q+1)) (hc : freeSimplicialBoundary T q c'=0) :
    tensorLeftBoundary S T p q (tensorPure S T (p+1) q a c)+
        (-1 : ℚ)^p • tensorRightBoundary S T p q (tensorPure S T p (q+1) b c') =
      tensorPure S T p q (freeSimplicialBoundary S p a) c := by
  rw [tensorPure_leftBoundary,tensorPure_rightBoundary,hc,map_zero,smul_zero,add_zero]

variable {S T}

theorem tensorPure_natural {S' : SSet.{0}} (f : S ⟶ S') (p q : ℕ) (a : freeSimplicialChain S p)
    (c : freeSimplicialChain T q) :
    tensorPairMap f (𝟙 T) p q (tensorPure S T p q a c) =
      tensorPure S' T p q (freeSimplicialMap f p a) c := by
  have h : (tensorPure S T p q).compr₂ (tensorPairMap f (𝟙 T) p q) =
      (tensorPure S' T p q).comp (freeSimplicialMap f p) := by
    refine tensorBilinear_ext S T fun x y => ?_
    change tensorPairMap f (𝟙 T) p q (tensorPure S T p q (Finsupp.single x 1) (Finsupp.single y 1)) =
      tensorPure S' T p q (freeSimplicialMap f p (Finsupp.single x 1)) (Finsupp.single y 1)
    rw [tensorPure_single,tensorRightInsert_single,tensorPairMap_single,freeSimplicialMap_single,
      tensorPure_single,tensorRightInsert_single]
    rfl
  exact LinearMap.congr_fun (LinearMap.congr_fun h a) c

theorem tensorApply_add_map (p q r : ℕ) (k k' : freeSimplicialChain T q →ₗ[ℚ] freeSimplicialChain T r)
    (z : tensorPairChains S T p q) :
    tensorApply S T p q r k z+tensorApply S T p q r k' z=tensorApply S T p q r (k+k') z := by
  have h : tensorApply S T p q r k+tensorApply S T p q r k'=tensorApply S T p q r (k+k') := by
    refine tensorPairChains_ext S T fun x y => ?_
    rw [LinearMap.add_apply,tensorApply_single,tensorApply_single,tensorApply_single,LinearMap.add_apply,
      map_add]
  exact LinearMap.congr_fun h z

theorem tensorContract_natural {S' : SSet.{0}} (f : S ⟶ S') (p q : ℕ) (φ : freeSimplicialChain T q →ₗ[ℚ] ℚ)
    (z : tensorPairChains S T p q) :
    tensorContract S' T p q φ (tensorPairMap f (𝟙 T) p q z) =
      freeSimplicialMap f p (tensorContract S T p q φ z) := by
  have h : (tensorContract S' T p q φ).comp (tensorPairMap f (𝟙 T) p q) =
      (freeSimplicialMap f p).comp (tensorContract S T p q φ) := by
    refine tensorPairChains_ext S T fun x y => ?_
    change tensorContract S' T p q φ (tensorPairMap f (𝟙 T) p q (Finsupp.single (x,y) 1)) =
      freeSimplicialMap f p (tensorContract S T p q φ (Finsupp.single (x,y) 1))
    rw [tensorPairMap_single,tensorContract_single,tensorContract_single,map_smul,freeSimplicialMap_single]
    rfl
  exact LinearMap.congr_fun h z

theorem tensorApply_natural {S' : SSet.{0}} (f : S ⟶ S') (p q r : ℕ)
    (k : freeSimplicialChain T q →ₗ[ℚ] freeSimplicialChain T r) (z : tensorPairChains S T p q) :
    tensorApply S' T p q r k (tensorPairMap f (𝟙 T) p q z) =
      tensorPairMap f (𝟙 T) p r (tensorApply S T p q r k z) := by
  have h : (tensorApply S' T p q r k).comp (tensorPairMap f (𝟙 T) p q) =
      (tensorPairMap f (𝟙 T) p r).comp (tensorApply S T p q r k) := by
    refine tensorPairChains_ext S T fun x y => ?_
    change tensorApply S' T p q r k (tensorPairMap f (𝟙 T) p q (Finsupp.single (x,y) 1)) =
      tensorPairMap f (𝟙 T) p r (tensorApply S T p q r k (Finsupp.single (x,y) 1))
    rw [tensorPairMap_single,tensorApply_single,tensorApply_single,←tensorPure_single,←tensorPure_single,
      tensorPure_natural,freeSimplicialMap_single]
    rfl
  exact LinearMap.congr_fun h z

end Tensor

section Shift

universe u v u' v'

variable {V : Type u} [Category.{v} V] [Preadditive V] [HasZeroObject V]

def shiftNat (K : ChainComplex V ℕ) (k : ℕ) : ChainComplex V ℕ where
  X n := (K.extend naturalChainEmbedding).X ((n:ℤ)-k)
  d i j := (K.extend naturalChainEmbedding).d ((i:ℤ)-k) ((j:ℤ)-k)
  shape i j hij := by
    apply (K.extend naturalChainEmbedding).shape
    change ¬ ((j:ℤ)-k)+1=(i:ℤ)-k
    change ¬ j+1=i at hij
    omega
  d_comp_d' _ _ _ _ _ := HomologicalComplex.d_comp_d _ _ _ _

def shiftNatMap {K L : ChainComplex V ℕ} (f : K ⟶ L) (k : ℕ) : shiftNat K k ⟶ shiftNat L k where
  f n := (extendMap f naturalChainEmbedding).f ((n:ℤ)-k)
  comm' _ _ _ := (extendMap f naturalChainEmbedding).comm _ _

theorem shiftNatMap_comp {K L M : ChainComplex V ℕ} (f : K ⟶ L) (g : L ⟶ M) (k : ℕ) :
    shiftNatMap (f ≫ g) k=shiftNatMap f k ≫ shiftNatMap g k := by
  apply HomologicalComplex.hom_ext
  intro n
  change (extendMap (f ≫ g) naturalChainEmbedding).f _=_
  rw [extendMap_comp]
  rfl

theorem shiftNatMap_id (K : ChainComplex V ℕ) (k : ℕ) : shiftNatMap (𝟙 K) k=𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  change (extendMap (𝟙 K) naturalChainEmbedding).f _=_
  rw [extendMap_id]
  rfl

def shiftNatHomotopy {K L : ChainComplex V ℕ} {f g : K ⟶ L} (h : Homotopy f g) (k : ℕ) :
    Homotopy (shiftNatMap f k) (shiftNatMap g k) where
  hom i j := (h.extend naturalChainEmbedding).hom ((i:ℤ)-k) ((j:ℤ)-k)
  zero i j hij := by
    apply (h.extend naturalChainEmbedding).zero
    change ¬ ((i:ℤ)-k)+1=(j:ℤ)-k
    change ¬ i+1=j at hij
    omega
  comm n := by
    let φ : (i j : ℕ) → ((shiftNat K k).X i ⟶ (shiftNat L k).X j) :=
      fun i j => (h.extend naturalChainEmbedding).hom ((i:ℤ)-k) ((j:ℤ)-k)
    have hr : (ComplexShape.down ℤ).Rel (((n+1 : ℕ):ℤ)-k) ((n:ℤ)-k) := by
      change ((n:ℤ)-k)+1=((n+1 : ℕ):ℤ)-k
      omega
    have hr' : (ComplexShape.down ℕ).Rel (n+1) n := rfl
    have hp : prevD n φ=prevD ((n:ℤ)-k) (C:=K.extend naturalChainEmbedding) (D:=L.extend naturalChainEmbedding)
          (h.extend naturalChainEmbedding).hom :=
      (prevD_eq φ hr').trans (prevD_eq (C:=K.extend naturalChainEmbedding) (D:=L.extend naturalChainEmbedding)
        (h.extend naturalChainEmbedding).hom hr).symm
    have hn : dNext n φ=dNext ((n:ℤ)-k) (C:=K.extend naturalChainEmbedding) (D:=L.extend naturalChainEmbedding)
          (h.extend naturalChainEmbedding).hom := by
      cases n with
      | zero =>
        have hl : (ComplexShape.down ℤ).Rel (((0 : ℕ):ℤ)-k) (((0 : ℕ):ℤ)-k-1) := by
          change ((0 : ℕ):ℤ)-k-1+1=((0 : ℕ):ℤ)-k
          omega
        have h0 : IsZero ((K.extend naturalChainEmbedding).X (((0 : ℕ):ℤ)-k-1)) := by
          apply K.isZero_extend_X
          intro i hi
          change (i:ℤ)=((0 : ℕ):ℤ)-k-1 at hi
          omega
        refine (Homotopy.dNext_zero_chainComplex φ).trans (Eq.symm ?_)
        refine (dNext_eq (C:=K.extend naturalChainEmbedding) (D:=L.extend naturalChainEmbedding)
          (h.extend naturalChainEmbedding).hom hl).trans ?_
        exact (congrArg (· ≫ (h.extend naturalChainEmbedding).hom _ _) (h0.eq_of_tgt _ 0)).trans zero_comp
      | succ m =>
        have hm : (ComplexShape.down ℕ).Rel (m+1) m := rfl
        have hl : (ComplexShape.down ℤ).Rel (((m+1 : ℕ):ℤ)-k) (((m : ℕ):ℤ)-k) := by
          change ((m : ℕ):ℤ)-k+1=((m+1 : ℕ):ℤ)-k
          omega
        exact (dNext_eq φ hm).trans (dNext_eq (C:=K.extend naturalChainEmbedding)
          (D:=L.extend naturalChainEmbedding) (h.extend naturalChainEmbedding).hom hl).symm
    exact ((h.extend naturalChainEmbedding).comm ((n:ℤ)-k)).trans
      (congrArg₂ (fun a b => a+b+(extendMap g naturalChainEmbedding).f ((n:ℤ)-k)) hn.symm hp.symm)

variable {W : Type u'} [Category.{v'} W] [Preadditive W] [HasZeroObject W] (F : V ⥤ W) [F.Additive]

def mapShiftNatIso (K : ChainComplex V ℕ) (k : ℕ) :
    (F.mapHomologicalComplex (.down ℕ)).obj (shiftNat K k) ≅
      shiftNat ((F.mapHomologicalComplex (.down ℕ)).obj K) k :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n => (HomologicalComplex.eval W (.down ℤ) ((n:ℤ)-k)).mapIso (mapExtendIso F naturalChainEmbedding K))
    (fun _ _ _ => (mapExtendIso F naturalChainEmbedding K).hom.comm _ _)

end Shift

section Cover

variable {G : Type} [Group G] {S : SSet.{0}} (A : SimplicialGroupAction G S) (ρ : G → (S ⟶ S))
  (hρ : ∀ (n : ℕ) (g : G) (x : S _⦋n⦌), (ρ g).app _ x = @SMul.smul G _ (A.action n).toSMul g x) (T : SSet.{0})

include hρ in
theorem equivariantChainRep_eq_map (p : ℕ) (g : G) (c : freeSimplicialChain S p) :
    equivariantChainRep A p g c=freeSimplicialMap (ρ g) p c := by
  rw [freeSimplicialMap_eq_mapDomain]
  change Finsupp.mapDomain _ c=Finsupp.mapDomain _ c
  congr 1
  funext x
  exact (hρ p g x).symm

def coverShiftCoord (j : ℤ) (p : ℕ) :
    ((equivariantSimplicialComplex A).extend naturalChainEmbedding).X j ⟶ (equivariantSimplicialComplex A).X p :=
  if h : naturalChainEmbedding.f p=j then ((equivariantSimplicialComplex A).extendXIso naturalChainEmbedding h).hom
  else 0

def coverShiftIncl (p : ℕ) (j : ℤ) :
    (equivariantSimplicialComplex A).X p ⟶ ((equivariantSimplicialComplex A).extend naturalChainEmbedding).X j :=
  if h : naturalChainEmbedding.f p=j then ((equivariantSimplicialComplex A).extendXIso naturalChainEmbedding h).inv
  else 0

theorem coverShiftIncl_coord (p : ℕ) (j : ℤ) (h : (p:ℤ)=j) :
    coverShiftIncl A p j ≫ coverShiftCoord A j p=𝟙 _ := by
  have h' : naturalChainEmbedding.f p=j := h
  rw [coverShiftIncl,coverShiftCoord,dite_eq_left h',dite_eq_left h',Iso.inv_hom_id]

theorem coverShiftCoord_incl (p : ℕ) (j : ℤ) (h : (p:ℤ)=j) :
    coverShiftCoord A j p ≫ coverShiftIncl A p j=𝟙 _ := by
  have h' : naturalChainEmbedding.f p=j := h
  rw [coverShiftIncl,coverShiftCoord,dite_eq_left h',dite_eq_left h',Iso.hom_inv_id]

theorem coverShiftCoord_d (j j' : ℤ) (p : ℕ) (h : ((p+1 : ℕ):ℤ)=j) (h' : (p:ℤ)=j') :
    coverShiftCoord A j (p+1) ≫ (equivariantSimplicialComplex A).d (p+1) p =
      ((equivariantSimplicialComplex A).extend naturalChainEmbedding).d j j' ≫ coverShiftCoord A j' p := by
  have e : naturalChainEmbedding.f (p+1)=j := h
  have e' : naturalChainEmbedding.f p=j' := h'
  rw [coverShiftCoord,coverShiftCoord,dite_eq_left e,dite_eq_left e',
    HomologicalComplex.extend_d_eq _ _ e e']
  simp only [Category.assoc,Iso.inv_hom_id,Category.comp_id]

theorem coverShiftIncl_d (p : ℕ) (j j' : ℤ) (h : ((p+1 : ℕ):ℤ)=j) (h' : (p:ℤ)=j') :
    coverShiftIncl A (p+1) j ≫ ((equivariantSimplicialComplex A).extend naturalChainEmbedding).d j j' =
      (equivariantSimplicialComplex A).d (p+1) p ≫ coverShiftIncl A p j' := by
  have e : naturalChainEmbedding.f (p+1)=j := h
  have e' : naturalChainEmbedding.f p=j' := h'
  rw [coverShiftIncl,coverShiftIncl,dite_eq_left e,dite_eq_left e',
    HomologicalComplex.extend_d_eq _ _ e e',Iso.inv_hom_id_assoc]

theorem equivariantSimplicialComplex_d_apply (p : ℕ) (c : freeSimplicialChain S (p+1)) :
    ((equivariantSimplicialComplex A).d (p+1) p).hom c=freeSimplicialBoundary S p c := by
  have e : (equivariantSimplicialComplex A).d (p+1) p=equivariantChainBoundary A p := by
    simp [equivariantSimplicialComplex]
  exact congrArg (fun f => f.hom c) e

variable {ι : Type} [Fintype ι] (B : ChainHomologyBasis T ι)

def coverShiftCoordLinear (j : ℤ) (p : ℕ) :
    (((equivariantSimplicialComplex A).extend naturalChainEmbedding).X j) →ₗ[ℚ] freeSimplicialChain S p :=
  (coverShiftCoord A j p).hom.toLinearMap

def productSplitInclusionLinear (i : ι) (n : ℕ) :
    (((equivariantSimplicialComplex A).extend naturalChainEmbedding).X ((n:ℤ)-B.degree i)) →ₗ[ℚ]
      tensorTotal S T n :=
  LinearMap.pi fun p => LinearMap.pi fun q => LinearMap.pi fun _ =>
    (tensorPure S T p q).flip (B.cycle i q) ∘ₗ coverShiftCoordLinear A ((n:ℤ)-B.degree i) p

def productSplitInclusion (i : ι) :
    shiftNat (equivariantSimplicialComplex A) (B.degree i) ⟶ equivariantTensorComplex A ρ hρ T where
  f n := Rep.ofHom ⟨productSplitInclusionLinear A T B i n, fun g => by
    apply LinearMap.ext
    intro x
    funext p q h
    change tensorPure S T p q ((coverShiftCoord A _ p).hom
        ((((equivariantSimplicialComplex A).extend naturalChainEmbedding).X _).ρ g x)) (B.cycle i q) =
      tensorPairMap (ρ g) (𝟙 T) p q (tensorPure S T p q ((coverShiftCoord A _ p).hom x) (B.cycle i q))
    refine (congrArg (fun c => tensorPure S T p q c (B.cycle i q)) ?_).trans
      (tensorPure_natural (ρ g) p q _ _).symm
    exact (Rep.hom_comm_apply (coverShiftCoord A _ p) g x).trans (equivariantChainRep_eq_map A ρ hρ p g _)⟩
  comm' n' n hn := by
    change n+1=n' at hn
    subst hn
    rw [equivariantTensorComplex_d]
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    funext p q h
    change tensorLeftBoundary S T p q (tensorPure S T (p+1) q
          ((coverShiftCoord A (((n+1 : ℕ):ℤ)-B.degree i) (p+1)).hom x) (B.cycle i q)) +
        (-1 : ℚ)^p • tensorRightBoundary S T p q (tensorPure S T p (q+1)
          ((coverShiftCoord A (((n+1 : ℕ):ℤ)-B.degree i) p).hom x) (B.cycle i (q+1))) =
      tensorPure S T p q ((coverShiftCoord A ((n:ℤ)-B.degree i) p).hom
        ((((equivariantSimplicialComplex A).extend naturalChainEmbedding).d
          (((n+1 : ℕ):ℤ)-B.degree i) ((n:ℤ)-B.degree i)).hom x)) (B.cycle i q)
    refine (tensorPure_boundary_closed S T p q _ _ _ _ (B.cycle_closed i q)).trans ?_
    by_cases hq : q=B.degree i
    · have hpq := h.down
      have e := congrArg (fun f => f.hom x) (coverShiftCoord_d A (((n+1 : ℕ):ℤ)-B.degree i)
        ((n:ℤ)-B.degree i) p (by omega) (by omega))
      refine congrArg (fun c => tensorPure S T p q c (B.cycle i q)) ?_
      exact (equivariantSimplicialComplex_d_apply A p _).symm.trans e
    · have hz (w w' : freeSimplicialChain S p) : tensorPure S T p q w (B.cycle i q) =
          tensorPure S T p q w' (B.cycle i q) := by
        rw [B.cycle_degree i q hq,map_zero,map_zero]
      exact hz _ _

def productSplitProjectionComponent (i : ι) (p n : ℕ) (h : p+B.degree i=n) :
    tensorTotal S T n →ₗ[ℚ] freeSimplicialChain S p where
  toFun z := tensorContract S T p (B.degree i) (B.coord i (B.degree i)) (z p (B.degree i) ⟨h⟩)
  map_add' _ _ := map_add _ _ _
  map_smul' _ _ := map_smul (tensorContract S T p (B.degree i) (B.coord i (B.degree i))) _ _

def productSplitProjectionTo (i : ι) (p n : ℕ) (h : p+B.degree i=n) :
    (equivariantTensorComplex A ρ hρ T).X n ⟶ (equivariantSimplicialComplex A).X p :=
  Rep.ofHom ⟨productSplitProjectionComponent T B i p n h, fun g => by
    apply LinearMap.ext
    intro z
    change tensorContract S T p (B.degree i) (B.coord i (B.degree i))
        (tensorPairMap (ρ g) (𝟙 T) p (B.degree i) (z p (B.degree i) ⟨h⟩)) =
      equivariantChainRep A p g (tensorContract S T p (B.degree i) (B.coord i (B.degree i))
        (z p (B.degree i) ⟨h⟩))
    rw [tensorContract_natural,equivariantChainRep_eq_map A ρ hρ]⟩

def productSplitProjectionMap (i : ι) (n : ℕ) :
    (equivariantTensorComplex A ρ hρ T).X n ⟶
      (shiftNat (equivariantSimplicialComplex A) (B.degree i)).X n :=
  if h : B.degree i ≤ n then
    productSplitProjectionTo A ρ hρ T B i (n-B.degree i) n (by omega) ≫
      coverShiftIncl A (n-B.degree i) ((n:ℤ)-B.degree i)
  else 0

theorem productSplitProjectionMap_eq (i : ι) (p n : ℕ) (h : p+B.degree i=n) :
    productSplitProjectionMap A ρ hρ T B i n =
      productSplitProjectionTo A ρ hρ T B i p n h ≫ coverShiftIncl A p ((n:ℤ)-B.degree i) := by
  have e : n-B.degree i=p := by omega
  subst e
  exact dite_eq_left (by omega)

def productSplitProjection (i : ι) :
    equivariantTensorComplex A ρ hρ T ⟶ shiftNat (equivariantSimplicialComplex A) (B.degree i) where
  f n := productSplitProjectionMap A ρ hρ T B i n
  comm' n' n hn := by
    change n+1=n' at hn
    subst hn
    by_cases h : B.degree i ≤ n
    · obtain ⟨p,hp⟩ : ∃ p, p+B.degree i=n := ⟨n-B.degree i,by omega⟩
      rw [productSplitProjectionMap_eq A ρ hρ T B i (p+1) (n+1) (by omega),
        productSplitProjectionMap_eq A ρ hρ T B i p n hp,equivariantTensorComplex_d]
      change (_ ≫ coverShiftIncl A (p+1) (((n+1 : ℕ):ℤ)-B.degree i)) ≫
        ((equivariantSimplicialComplex A).extend naturalChainEmbedding).d
          (((n+1 : ℕ):ℤ)-B.degree i) ((n:ℤ)-B.degree i)=_
      rw [Category.assoc,coverShiftIncl_d A p _ _ (by omega) (by omega),←Category.assoc]
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine congrArg (· ≫ coverShiftIncl A p ((n:ℤ)-B.degree i)) ?_
      apply Rep.hom_ext
      apply Representation.IntertwiningMap.ext
      apply LinearMap.ext
      intro z
      refine (equivariantSimplicialComplex_d_apply A p _).trans ?_
      change freeSimplicialBoundary S p (tensorContract S T (p+1) (B.degree i) (B.coord i (B.degree i))
          (z (p+1) (B.degree i) ⟨by omega⟩)) =
        tensorContract S T p (B.degree i) (B.coord i (B.degree i))
          (tensorLeftBoundary S T p (B.degree i) (z (p+1) (B.degree i) ⟨by omega⟩) +
            (-1 : ℚ)^p • tensorRightBoundary S T p (B.degree i) (z p (B.degree i+1) ⟨by omega⟩))
      have h0 : (B.coord i (B.degree i)).comp (freeSimplicialBoundary T (B.degree i))=0 :=
        LinearMap.ext (B.coord_boundary i (B.degree i))
      have h1 : tensorContract S T p (B.degree i+1) 0=0 := by
        refine tensorPairChains_ext S T fun x y => ?_
        rw [tensorContract_single,LinearMap.zero_apply,zero_smul,LinearMap.zero_apply]
      rw [map_add,map_smul,tensorContract_leftBoundary,tensorContract_rightBoundary,h0,h1,
        LinearMap.zero_apply,smul_zero,add_zero]
    · refine IsZero.eq_of_tgt ?_ _ _
      apply (equivariantSimplicialComplex A).isZero_extend_X
      intro j hj
      change (j:ℤ)=(n:ℤ)-B.degree i at hj
      omega

theorem productSplitInclusion_projection (i : ι) :
    productSplitInclusion A ρ hρ T B i ≫ productSplitProjection A ρ hρ T B i=𝟙 _ := by
  apply HomologicalComplex.hom_ext
  intro n
  by_cases h : B.degree i ≤ n
  · obtain ⟨p,hp⟩ : ∃ p, p+B.degree i=n := ⟨n-B.degree i,by omega⟩
    change (productSplitInclusion A ρ hρ T B i).f n ≫ productSplitProjectionMap A ρ hρ T B i n=_
    rw [productSplitProjectionMap_eq A ρ hρ T B i p n hp]
    refine Eq.trans ?_ (coverShiftCoord_incl A p ((n:ℤ)-B.degree i) (by omega))
    refine (Category.assoc _ _ _).symm.trans ?_
    refine congrArg (· ≫ coverShiftIncl A p ((n:ℤ)-B.degree i)) ?_
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change tensorContract S T p (B.degree i) (B.coord i (B.degree i)) (tensorPure S T p (B.degree i)
      ((coverShiftCoord A _ p).hom x) (B.cycle i (B.degree i))) = (coverShiftCoord A _ p).hom x
    exact (tensorContract_pure S T _ _ _ _ _).trans
      ((congrArg (· • _) ((B.coord_cycle i i rfl).trans (ite_eq_left rfl))).trans (one_smul ℚ _))
  · refine IsZero.eq_of_src ?_ _ _
    apply (equivariantSimplicialComplex A).isZero_extend_X
    intro j hj
    change (j:ℤ)=(n:ℤ)-B.degree i at hj
    omega

theorem productSplitInclusion_projection_ne (i j : ι) (hij : i≠j) :
    productSplitInclusion A ρ hρ T B i ≫ productSplitProjection A ρ hρ T B j=0 := by
  apply HomologicalComplex.hom_ext
  intro n
  by_cases h : B.degree j ≤ n
  · obtain ⟨p,hp⟩ : ∃ p, p+B.degree j=n := ⟨n-B.degree j,by omega⟩
    change (productSplitInclusion A ρ hρ T B i).f n ≫ productSplitProjectionMap A ρ hρ T B j n=0
    rw [productSplitProjectionMap_eq A ρ hρ T B j p n hp]
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ coverShiftIncl A p ((n:ℤ)-B.degree j)) ?_).trans
      zero_comp)
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro x
    change tensorContract S T p (B.degree j) (B.coord j (B.degree j)) (tensorPure S T p (B.degree j)
      ((coverShiftCoord A _ p).hom x) (B.cycle i (B.degree j))) = 0
    have hz : B.coord j (B.degree j) (B.cycle i (B.degree j))=0 := by
      by_cases hd : B.degree i=B.degree j
      · exact (B.coord_cycle j i hd).trans (ite_eq_right (Ne.symm hij))
      · rw [B.cycle_degree i _ (Ne.symm hd),map_zero]
    exact (tensorContract_pure S T _ _ _ _ _).trans ((congrArg (· • _) hz).trans (zero_smul ℚ _))
  · refine IsZero.eq_of_tgt ?_ _ _
    apply (equivariantSimplicialComplex A).isZero_extend_X
    intro k hk
    change (k:ℤ)=(n:ℤ)-B.degree j at hk
    omega

theorem productSplit_total_apply (n : ℕ) (z : tensorTotal S T n) (p q : ℕ) (h : p+q=n) :
    (((∑ i, productSplitProjection A ρ hρ T B i ≫ productSplitInclusion A ρ hρ T B i).f n).hom z :
        tensorTotal S T n) p q ⟨h⟩ =
      ∑ i, tensorPure S T p q (tensorContract S T p q (B.coord i q) (z p q ⟨h⟩)) (B.cycle i q) := by
  have hr (z' : (equivariantTensorComplex A ρ hρ T).X n) :
      (((∑ i, productSplitProjection A ρ hρ T B i ≫ productSplitInclusion A ρ hρ T B i).f n).hom z') =
        ∑ i, ((productSplitInclusion A ρ hρ T B i).f n).hom (((productSplitProjection A ρ hρ T B i).f n).hom z') := by
    rw [chain_sum_f,Rep.sum_hom,Representation.IntertwiningMap.sum_apply]
    rfl
  have hs : (((∑ i, productSplitProjection A ρ hρ T B i ≫ productSplitInclusion A ρ hρ T B i).f n).hom z :
        tensorTotal S T n) =
      ∑ i, (show tensorTotal S T n from
        ((productSplitInclusion A ρ hρ T B i).f n).hom (((productSplitProjection A ρ hρ T B i).f n).hom z)) :=
    hr z
  rw [hs,Finset.sum_apply,Finset.sum_apply,Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hq : q=B.degree i
  · subst hq
    change tensorPure S T p _ ((coverShiftCoord A _ p).hom
      ((productSplitProjectionMap A ρ hρ T B i n).hom z)) _=_
    rw [productSplitProjectionMap_eq A ρ hρ T B i p n h]
    refine congrArg (fun c => tensorPure S T p (B.degree i) c (B.cycle i (B.degree i))) ?_
    exact congrArg (fun f => f.hom (((productSplitProjectionTo A ρ hρ T B i p n h).hom z)))
      (coverShiftIncl_coord A p ((n:ℤ)-B.degree i) (by omega))
  · change tensorPure S T p q _ (B.cycle i q)=_
    rw [B.cycle_degree i q hq,map_zero,map_zero]

def productSplitHomotopyLinear (n : ℕ) : tensorTotal S T n →ₗ[ℚ] tensorTotal S T (n+1) where
  toFun z p q h := match q, h with
    | 0, _ => 0
    | q+1, h => (-1 : ℚ)^p • tensorApply S T p q (q+1) (B.homotopy q) (z p q ⟨by have := h.down; omega⟩)
  map_add' x y := by
    funext p q h
    cases q with
    | zero => exact (add_zero 0).symm
    | succ q =>
      change (-1 : ℚ)^p • tensorApply S T p q (q+1) (B.homotopy q)
          (x p q ⟨by have := h.down; omega⟩+y p q ⟨by have := h.down; omega⟩)=_
      rw [map_add,smul_add]
      rfl
  map_smul' r x := by
    funext p q h
    cases q with
    | zero => exact (smul_zero r).symm
    | succ q =>
      change (-1 : ℚ)^p • tensorApply S T p q (q+1) (B.homotopy q) (r • x p q ⟨by have := h.down; omega⟩)=_
      rw [map_smul,smul_comm]
      rfl

def productSplitHomotopyHom (n : ℕ) :
    (equivariantTensorComplex A ρ hρ T).X n ⟶ (equivariantTensorComplex A ρ hρ T).X (n+1) :=
  Rep.ofHom ⟨productSplitHomotopyLinear T B n, fun g => by
    apply LinearMap.ext
    intro z
    funext p q h
    cases q with
    | zero => exact (map_zero (tensorPairMap (ρ g) (𝟙 T) p 0)).symm
    | succ q =>
      change (-1 : ℚ)^p • tensorApply S T p q (q+1) (B.homotopy q)
          (tensorPairMap (ρ g) (𝟙 T) p q (z p q ⟨by have := h.down; omega⟩)) =
        tensorPairMap (ρ g) (𝟙 T) p (q+1) ((-1 : ℚ)^p •
          tensorApply S T p q (q+1) (B.homotopy q) (z p q ⟨by have := h.down; omega⟩))
      rw [tensorApply_natural,map_smul]⟩

theorem productSplitHomotopy_square (p : ℕ) : (-1 : ℚ)^p*(-1 : ℚ)^p=1 := by
  rw [←mul_pow,neg_one_mul,neg_neg,one_pow]

def productSplitHomotopy :
    Homotopy (𝟙 (equivariantTensorComplex A ρ hρ T))
      (∑ i, productSplitProjection A ρ hρ T B i ≫ productSplitInclusion A ρ hρ T B i) :=
  homotopyOfSuccessors _ _ (productSplitHomotopyHom A ρ hρ T B) (by
    rw [equivariantTensorComplex_d]
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro z
    funext p q h
    have hpq := h.down
    obtain rfl : p=0 := by omega
    obtain rfl : q=0 := by omega
    have ht := productSplit_total_apply A ρ hρ T B 0 z 0 0 rfl
    change tensorLeftBoundary S T 0 0 0+(-1 : ℚ)^0 • tensorRightBoundary S T 0 0 ((-1 : ℚ)^0 •
        tensorApply S T 0 0 1 (B.homotopy 0) (z 0 0 h)) =
      z 0 0 h-(((∑ i, productSplitProjection A ρ hρ T B i ≫ productSplitInclusion A ρ hρ T B i).f 0).hom z :
        tensorTotal S T 0) 0 0 h
    rw [ht,map_zero,zero_add,pow_zero,one_smul,one_smul,tensorApply_rightBoundary,
      tensorApply_id_sub_sum S T 0 0 (fun i => B.coord i 0) (fun i => B.cycle i 0) _ B.homotopy_zero]) (by
    intro n
    rw [equivariantTensorComplex_d,equivariantTensorComplex_d]
    apply Rep.hom_ext
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro z
    funext p q h
    have ht := productSplit_total_apply A ρ hρ T B (n+1) z p q h.down
    refine Eq.trans ?_ (congrArg (z p q h - ·) ht.symm)
    cases q with
    | zero =>
      change (tensorLeftBoundary S T p 0 0+(-1 : ℚ)^p • tensorRightBoundary S T p 0 ((-1 : ℚ)^p •
          tensorApply S T p 0 1 (B.homotopy 0) (z p 0 h)))+0 = _
      rw [map_zero,zero_add,add_zero,map_smul,smul_smul,productSplitHomotopy_square,one_smul,
        tensorApply_rightBoundary,tensorApply_id_sub_sum S T p 0 (fun i => B.coord i 0) (fun i => B.cycle i 0)
          _ B.homotopy_zero]
    | succ q =>
      have hpq := h.down
      change (tensorLeftBoundary S T p (q+1) ((-1 : ℚ)^(p+1) • tensorApply S T (p+1) q (q+1) (B.homotopy q)
            (z (p+1) q ⟨by omega⟩))+
          (-1 : ℚ)^p • tensorRightBoundary S T p (q+1) ((-1 : ℚ)^p •
            tensorApply S T p (q+1) (q+2) (B.homotopy (q+1)) (z p (q+1) h)))+
        (-1 : ℚ)^p • tensorApply S T p q (q+1) (B.homotopy q) (tensorLeftBoundary S T p q (z (p+1) q ⟨by omega⟩)+
          (-1 : ℚ)^p • tensorRightBoundary S T p q (z p (q+1) h)) = _
      rw [map_smul,tensorApply_leftBoundary,map_smul (tensorRightBoundary S T p (q+1)),smul_smul
          ((-1 : ℚ)^p),productSplitHomotopy_square,one_smul,tensorApply_rightBoundary,
        map_add (tensorApply S T p q (q+1) (B.homotopy q)),smul_add,map_smul (tensorApply S T p q (q+1) (B.homotopy q)),
        smul_smul ((-1 : ℚ)^p),productSplitHomotopy_square,one_smul,tensorApply_of_rightBoundary]
      have hc (w w' u : tensorPairChains S T p (q+1)) :
          ((-1 : ℚ)^(p+1) • w+u)+((-1 : ℚ)^p • w+w')=u+w' := by
        rw [pow_succ,mul_neg_one,neg_smul]
        abel
      refine (hc _ _ _).trans ?_
      rw [tensorApply_add_map,tensorApply_id_sub_sum S T p (q+1) (fun i => B.coord i (q+1))
        (fun i => B.cycle i (q+1)) _ (fun x => B.homotopy_succ q x)])

variable (K : ChainComplex (Karoubi (CoverMatrixCategory G)) ℕ)
  (E : HomotopyEquiv (matrixCoverRepChain K) (equivariantSimplicialComplex A))

local instance productCoverChainBiproducts :
    HasFiniteBiproducts (ChainComplex (Karoubi (CoverMatrixCategory G)) ℕ) := by
  have : HasFiniteProducts (ChainComplex (Karoubi (CoverMatrixCategory G)) ℕ) := ⟨fun _ => inferInstance⟩
  exact HasFiniteBiproducts.of_hasFiniteProducts

def productCoverComplex : ChainComplex (Karoubi (CoverMatrixCategory G)) ℕ :=
  ⨁ fun i => shiftNat K (B.degree i)

abbrev productCoverShiftIso (i : ι) := mapShiftNatIso (matrixCoverRepFunctor (G:=G)) K (B.degree i)

def productCoverForward :
    matrixCoverRepChain (productCoverComplex T B K) ⟶ equivariantTensorComplex A ρ hρ T :=
  ∑ i, ((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).map
      (biproduct.π (fun i => shiftNat K (B.degree i)) i) ≫
    (productCoverShiftIso T B K i).hom ≫ shiftNatMap E.hom (B.degree i) ≫ productSplitInclusion A ρ hρ T B i

def productCoverBackward :
    equivariantTensorComplex A ρ hρ T ⟶ matrixCoverRepChain (productCoverComplex T B K) :=
  ∑ i, productSplitProjection A ρ hρ T B i ≫ shiftNatMap E.inv (B.degree i) ≫
    (productCoverShiftIso T B K i).inv ≫
    ((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).map
      (biproduct.ι (fun i => shiftNat K (B.degree i)) i)

theorem productCoverBackward_forward :
    productCoverBackward A ρ hρ T B K E ≫ productCoverForward A ρ hρ T B K E =
      ∑ i, productSplitProjection A ρ hρ T B i ≫ shiftNatMap (E.inv ≫ E.hom) (B.degree i) ≫
        productSplitInclusion A ρ hρ T B i := by
  let Φ := (matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)
  rw [productCoverBackward,productCoverForward,Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.comp_sum,Finset.sum_eq_single i]
  · have e : Φ.map (biproduct.ι (fun i => shiftNat K (B.degree i)) i) ≫
        Φ.map (biproduct.π (fun i => shiftNat K (B.degree i)) i)=𝟙 _ := by
      rw [←Functor.map_comp,biproduct.ι_π_self,CategoryTheory.Functor.map_id]
    simp only [Category.assoc]
    erw [reassoc_of% e,Iso.inv_hom_id_assoc]
    rw [shiftNatMap_comp,Category.assoc]
  · intro j _ hj
    have e : Φ.map (biproduct.ι (fun i => shiftNat K (B.degree i)) i) ≫
        Φ.map (biproduct.π (fun i => shiftNat K (B.degree i)) j)=0 := by
      rw [←Functor.map_comp,biproduct.ι_π_ne _ (Ne.symm hj),CategoryTheory.Functor.map_zero]
    simp only [Category.assoc]
    erw [reassoc_of% e]
    simp only [zero_comp,comp_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem productCoverForward_backward :
    productCoverForward A ρ hρ T B K E ≫ productCoverBackward A ρ hρ T B K E =
      ∑ i, ((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).map
          (biproduct.π (fun i => shiftNat K (B.degree i)) i) ≫
        (productCoverShiftIso T B K i).hom ≫ shiftNatMap (E.hom ≫ E.inv) (B.degree i) ≫
        (productCoverShiftIso T B K i).inv ≫
        ((matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)).map
          (biproduct.ι (fun i => shiftNat K (B.degree i)) i) := by
  rw [productCoverBackward,productCoverForward,Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Preadditive.comp_sum,Finset.sum_eq_single i]
  · simp only [Category.assoc]
    rw [reassoc_of% (productSplitInclusion_projection A ρ hρ T B i),shiftNatMap_comp,Category.assoc]
    rfl
  · intro j _ hj
    simp only [Category.assoc]
    rw [reassoc_of% (productSplitInclusion_projection_ne A ρ hρ T B i j (Ne.symm hj))]
    simp only [zero_comp,comp_zero]
  · exact fun h => absurd (Finset.mem_univ _) h

def productCoverEquivalence :
    HomotopyEquiv (matrixCoverRepChain (productCoverComplex T B K)) (equivariantTensorComplex A ρ hρ T) where
  hom := productCoverForward A ρ hρ T B K E
  inv := productCoverBackward A ρ hρ T B K E
  homotopyHomInvId := by
    let Φ := (matrixCoverRepFunctor (G:=G)).mapHomologicalComplex (.down ℕ)
    refine (Homotopy.ofEq (productCoverForward_backward A ρ hρ T B K E)).trans
      ((chain_homotopy_sum Finset.univ _ (fun i => Φ.map (biproduct.π (fun i => shiftNat K (B.degree i)) i ≫
        biproduct.ι (fun i => shiftNat K (B.degree i)) i)) fun i => ⟨?_⟩).some.trans (Homotopy.ofEq ?_))
    · let L := Φ.map (biproduct.π (fun i => shiftNat K (B.degree i)) i) ≫ (productCoverShiftIso T B K i).hom
      let R := (productCoverShiftIso T B K i).inv ≫ Φ.map (biproduct.ι (fun i => shiftNat K (B.degree i)) i)
      refine (Homotopy.ofEq ?_).trans
        ((((shiftNatHomotopy E.homotopyHomInvId (B.degree i)).compRight R).compLeft L).trans (Homotopy.ofEq ?_))
      · exact (Category.assoc _ _ _).symm
      · refine (congrArg (fun z => L ≫ z ≫ R) (shiftNatMap_id _ _)).trans ?_
        refine (congrArg (L ≫ ·) (Category.id_comp R)).trans ?_
        refine (Category.assoc _ _ _).trans ?_
        refine (congrArg (Φ.map (biproduct.π (fun i => shiftNat K (B.degree i)) i) ≫ ·)
          (Iso.hom_inv_id_assoc (productCoverShiftIso T B K i) _)).trans ?_
        exact (Φ.map_comp _ _).symm
    · refine (Functor.map_sum Φ _ _).symm.trans ?_
      exact (congrArg Φ.map (biproduct.total (f:=fun i => shiftNat K (B.degree i)))).trans (Φ.map_id _)
  homotopyInvHomId := by
    refine (Homotopy.ofEq (productCoverBackward_forward A ρ hρ T B K E)).trans
      ((chain_homotopy_sum Finset.univ _ (fun i => productSplitProjection A ρ hρ T B i ≫
        productSplitInclusion A ρ hρ T B i) fun i => ⟨?_⟩).some.trans (productSplitHomotopy A ρ hρ T B).symm)
    refine (((shiftNatHomotopy E.homotopyInvHomId (B.degree i)).compRight
      (productSplitInclusion A ρ hρ T B i)).compLeft (productSplitProjection A ρ hρ T B i)).trans
      (Homotopy.ofEq ?_)
    rw [shiftNatMap_id,Category.id_comp]

end Cover

end Novikov
