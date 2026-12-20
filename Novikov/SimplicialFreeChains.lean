module

public import Novikov.HigherSignature
public import Mathlib.LinearAlgebra.Finsupp.LSum

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial Classical BigOperators

namespace Novikov

universe u

abbrev freeSimplicialChain (S : SSet.{u}) (n : ℕ) := (S _⦋n⦌) →₀ ℚ

def freeSimplicialBoundary (S : SSet.{u}) (n : ℕ) : freeSimplicialChain S (n+1) →ₗ[ℚ] freeSimplicialChain S n :=
  Finsupp.lsum (R := ℚ) ℚ (fun x : S _⦋n+1⦌ => ∑ i : Fin (n+2), (-1 : ℚ)^i.val • Finsupp.lsingle (S.δ i x))

@[simp] lemma freeSimplicialBoundary_single (S : SSet.{u}) (n : ℕ) (x : S _⦋n+1⦌) (a : ℚ) :
    freeSimplicialBoundary S n (Finsupp.single x a) =
      ∑ i : Fin (n+2), (-1 : ℚ)^i.val • Finsupp.single (S.δ i x) a := by
  simp [freeSimplicialBoundary,Finsupp.lsum_single,LinearMap.sum_apply]

def freeSimplicialMap {S T : SSet.{u}} (f : S ⟶ T) (n : ℕ) : freeSimplicialChain S n →ₗ[ℚ] freeSimplicialChain T n :=
  Finsupp.lsum (R := ℚ) ℚ (fun x : S _⦋n⦌ => Finsupp.lsingle (f.app _ x))

@[simp] lemma freeSimplicialMap_single {S T : SSet.{u}} (f : S ⟶ T) (n : ℕ) (x : S _⦋n⦌) (a : ℚ) :
    freeSimplicialMap f n (Finsupp.single x a) = Finsupp.single (f.app _ x) a := by
  simp [freeSimplicialMap,Finsupp.lsum_single]

lemma freeSimplicialMap_boundary {S T : SSet.{u}} (f : S ⟶ T) (n : ℕ) (c : freeSimplicialChain S (n+1)) :
    freeSimplicialBoundary T n (freeSimplicialMap f (n+1) c) = freeSimplicialMap f n (freeSimplicialBoundary S n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single x a =>
    simp only [freeSimplicialMap_single,freeSimplicialBoundary_single,map_sum,map_smul]
    apply Finset.sum_congr rfl
    intro i hi
    rw [SSet.δ_naturality_apply]

lemma freeSimplicialMap_comp {S T U : SSet.{u}} (f : S ⟶ T) (g : T ⟶ U) (n : ℕ) (c : freeSimplicialChain S n) :
    freeSimplicialMap (f ≫ g) n c = freeSimplicialMap g n (freeSimplicialMap f n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single x a => simp [freeSimplicialMap_single]

def simpChainToFree (S : SSet.{u}) (n : ℕ) : (S.chainComplex rationalCoefficient.{u}).X n ⟶ ModuleCat.of ℚ (freeSimplicialChain S n) :=
  Sigma.desc fun x : S _⦋n⦌ => ModuleCat.ofHom ((Finsupp.lsingle x).comp ULift.moduleEquiv.toLinearMap)

def freeToSimpChain (S : SSet.{u}) (n : ℕ) : ModuleCat.of ℚ (freeSimplicialChain S n) ⟶ (S.chainComplex rationalCoefficient.{u}).X n :=
  ModuleCat.ofHom (Finsupp.lsum (R := ℚ) ℚ (fun x : S _⦋n⦌ =>
    (S.ιChainComplex x (R := rationalCoefficient.{u})).hom.comp ULift.moduleEquiv.symm.toLinearMap))

@[reassoc] lemma simpChainToFree_ι (S : SSet.{u}) (n : ℕ) (x : S _⦋n⦌) :
    S.ιChainComplex x (R := rationalCoefficient.{u}) ≫ simpChainToFree S n =
      ModuleCat.ofHom ((Finsupp.lsingle x).comp ULift.moduleEquiv.toLinearMap) := Sigma.ι_comp_desc _ _

lemma simpChainToFree_ι_apply (S : SSet.{u}) (n : ℕ) (x : S _⦋n⦌) (a : ℚ) :
    simpChainToFree S n (S.ιChainComplex x (R := rationalCoefficient.{u}) (ULift.up a)) = Finsupp.single x a :=
  ConcreteCategory.congr_hom (simpChainToFree_ι S n x) (ULift.up a)

@[simp] lemma freeToSimpChain_single (S : SSet.{u}) (n : ℕ) (x : S _⦋n⦌) (a : ℚ) :
    freeToSimpChain S n (Finsupp.single x a) = S.ιChainComplex x (R := rationalCoefficient.{u}) (ULift.up a) :=
  Finsupp.lsum_single (S := ℚ) (fun x : S _⦋n⦌ =>
    (S.ιChainComplex x (R := rationalCoefficient.{u})).hom.comp ULift.moduleEquiv.symm.toLinearMap) x a

def simpChainFreeIso (S : SSet.{u}) (n : ℕ) : (S.chainComplex rationalCoefficient.{u}).X n ≅ ModuleCat.of ℚ (freeSimplicialChain S n) where
  hom := simpChainToFree S n
  inv := freeToSimpChain S n
  hom_inv_id := by
    apply SSet.chainComplex_hom_ext
    intro x
    rw [←Category.assoc,simpChainToFree_ι]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    rcases a with ⟨a⟩
    change freeToSimpChain S n (Finsupp.single x a) = S.ιChainComplex x (R := rationalCoefficient.{u}) (ULift.up a)
    rw [freeToSimpChain_single]
  inv_hom_id := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add x y hx hy =>
      change simpChainToFree S n (freeToSimpChain S n (x+y)) = x+y
      change simpChainToFree S n (freeToSimpChain S n x) = x at hx
      change simpChainToFree S n (freeToSimpChain S n y) = y at hy
      rw [map_add,map_add,hx,hy]
    | single x a =>
      change simpChainToFree S n (freeToSimpChain S n (Finsupp.single x a)) = Finsupp.single x a
      rw [freeToSimpChain_single,simpChainToFree_ι_apply]

set_option backward.isDefEq.respectTransparency false in
lemma freeToSimpChain_boundary (S : SSet.{u}) (n : ℕ) (c : freeSimplicialChain S (n+1)) :
    freeToSimpChain S n (freeSimplicialBoundary S n c) =
      (S.chainComplex rationalCoefficient.{u}).d (n+1) n (freeToSimpChain S (n+1) c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single x a =>
    rw [freeSimplicialBoundary_single,freeToSimpChain_single,map_sum]
    simp only [map_smul]
    have h := ConcreteCategory.congr_hom (SSet.ιChainComplex_d (R := rationalCoefficient.{u}) S x) (ULift.up a)
    change (S.chainComplex rationalCoefficient.{u}).d (n+1) n (S.ιChainComplex x (R := rationalCoefficient.{u}) (ULift.up a)) = _ at h
    rw [h]
    simp only [ModuleCat.hom_sum,LinearMap.sum_apply]
    apply Finset.sum_congr rfl
    intro i hi
    change (-1 : ℚ)^i.val • freeToSimpChain S n (Finsupp.single (S.δ i x) a) = _
    rw [freeToSimpChain_single,ModuleCat.hom_zsmul,LinearMap.smul_apply,←Int.cast_smul_eq_zsmul ℚ]
    simp

theorem freeSimplicialBoundary_sq_zero (S : SSet.{u}) (n : ℕ) (c : freeSimplicialChain S (n+2)) :
    freeSimplicialBoundary S n (freeSimplicialBoundary S (n+1) c) = 0 := by
  have hI : Function.Injective (freeToSimpChain S n) := by
    intro a b hab
    have ha : simpChainToFree S n (freeToSimpChain S n a) = a :=
      ConcreteCategory.congr_hom (simpChainFreeIso S n).inv_hom_id a
    have hb : simpChainToFree S n (freeToSimpChain S n b) = b :=
      ConcreteCategory.congr_hom (simpChainFreeIso S n).inv_hom_id b
    rw [←ha,←hb,hab]
  apply hI
  rw [freeToSimpChain_boundary,freeToSimpChain_boundary,map_zero]
  exact ConcreteCategory.congr_hom ((S.chainComplex rationalCoefficient.{u}).d_comp_d (n+2) (n+1) n) _

def freeSimplicialComplex (S : SSet.{u}) : ChainComplex (ModuleCat.{u} ℚ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℚ (freeSimplicialChain S n))
    (fun n => ModuleCat.ofHom (freeSimplicialBoundary S n)) (by
      intro n
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      exact freeSimplicialBoundary_sq_zero S n c)

@[simp] lemma freeSimplicialComplex_d (S : SSet.{u}) (n : ℕ) :
    (freeSimplicialComplex S).d (n+1) n = ModuleCat.ofHom (freeSimplicialBoundary S n) := by
  simp [freeSimplicialComplex]

def freeSimplicialComplexMap {S T : SSet.{u}} (f : S ⟶ T) : freeSimplicialComplex S ⟶ freeSimplicialComplex T :=
  ChainComplex.ofHom (fun n => ModuleCat.ofHom (freeSimplicialMap f n)) (by
    intro n
    simp only [freeSimplicialComplex,ChainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    change freeSimplicialBoundary T n (freeSimplicialMap f (n+1) c) =
      freeSimplicialMap f n (freeSimplicialBoundary S n c)
    exact freeSimplicialMap_boundary f n c)

set_option backward.isDefEq.respectTransparency false in
def simpChainFreeComplexIso (S : SSet.{u}) : S.chainComplex rationalCoefficient.{u} ≅ freeSimplicialComplex S :=
  HomologicalComplex.Hom.isoOfComponents (simpChainFreeIso S) (by
    intro i j hij
    have hi : i=j+1 := hij.symm
    subst i
    let : Mono (freeToSimpChain S j) := inferInstanceAs (Mono (simpChainFreeIso S j).inv)
    apply (cancel_mono (freeToSimpChain S j)).mp
    simp only [freeSimplicialComplex,ChainComplex.of_d]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro c
    have h₁ (k : ℕ) (x : (S.chainComplex rationalCoefficient.{u}).X k) :
        freeToSimpChain S k (simpChainToFree S k x) = x :=
      ConcreteCategory.congr_hom (simpChainFreeIso S k).hom_inv_id x
    change freeToSimpChain S j (freeSimplicialBoundary S j (simpChainToFree S (j+1) c)) =
      freeToSimpChain S j (simpChainToFree S j ((S.chainComplex rationalCoefficient.{u}).d (j+1) j c))
    rw [freeToSimpChain_boundary,h₁,h₁])

@[reassoc] lemma simpChainFreeComplexIso_natural {S T : SSet.{u}} (f : S ⟶ T) :
    SSet.chainComplexMap f rationalCoefficient.{u} ≫ (simpChainFreeComplexIso T).hom =
      (simpChainFreeComplexIso S).hom ≫ freeSimplicialComplexMap f := by
  apply HomologicalComplex.Hom.ext
  funext n
  apply SSet.chainComplex_hom_ext
  intro x
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  rcases a with ⟨a⟩
  change simpChainToFree T n ((SSet.chainComplexMap f rationalCoefficient.{u}).f n (S.ιChainComplex x (R := rationalCoefficient.{u}) (ULift.up a))) =
    freeSimplicialMap f n (simpChainToFree S n (S.ιChainComplex x (R := rationalCoefficient.{u}) (ULift.up a)))
  rw [simpChainToFree_ι_apply,freeSimplicialMap_single]
  have h := ConcreteCategory.congr_hom (SSet.ι_chainComplexMap_f S T f (R := rationalCoefficient.{u}) x) (ULift.up a)
  rw [show (SSet.chainComplexMap f rationalCoefficient.{u}).f n (S.ιChainComplex x (R := rationalCoefficient.{u}) (ULift.up a)) =
    T.ιChainComplex (f.app _ x) (R := rationalCoefficient.{u}) (ULift.up a) from h]
  exact simpChainToFree_ι_apply T n _ a

end Novikov
