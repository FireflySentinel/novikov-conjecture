module

public import Novikov.GroupRingCap
public import Mathlib.Algebra.Algebra.Bilinear

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Preadditive Opposite Representation
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u

variable {G : Type u} [Group G]

def groupRingRightMul (r : MonoidAlgebra ℚ G) : Rep.leftRegular ℚ G ⟶ Rep.leftRegular ℚ G :=
  Rep.ofHom ⟨LinearMap.mulRight ℚ r, by
    intro g
    apply LinearMap.ext
    intro a
    change Representation.leftRegular ℚ G g a * r = Representation.leftRegular ℚ G g (a*r)
    rw [leftRegular_single_mul,leftRegular_single_mul,mul_assoc]⟩

@[simp] theorem groupRingRightMul_apply (r a : MonoidAlgebra ℚ G) : (groupRingRightMul r).hom a = a*r := rfl

theorem groupRingRightMul_one : groupRingRightMul (1:MonoidAlgebra ℚ G)=𝟙 _ := by
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro a
  change a*(1:MonoidAlgebra ℚ G)=a
  exact mul_one a

theorem groupRingRightMul_comp (r s : MonoidAlgebra ℚ G) :
    groupRingRightMul r ≫ groupRingRightMul s = groupRingRightMul (r*s) := by
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro a
  change (a*r)*s=a*(r*s)
  exact mul_assoc a r s

variable {S : SSet.{u}} (A : SimplicialGroupAction G S)

def groupRingDualAction (p : ℕ) : Representation ℚ G (groupRingCochain A p) where
  toFun g :=
    { toFun := fun φ=>φ ≫ groupRingRightMul (MonoidAlgebra.single g⁻¹ 1)
      map_add' x y := Preadditive.add_comp _ _ _ x y _
      map_smul' r x := CategoryTheory.Linear.smul_comp _ _ _ r x _ }
  map_one' := by
    apply LinearMap.ext
    intro φ
    change φ ≫ groupRingRightMul (MonoidAlgebra.single (1:G)⁻¹ 1) = φ
    rw [inv_one,← MonoidAlgebra.one_def,groupRingRightMul_one,Category.comp_id]
  map_mul' g h := by
    apply LinearMap.ext
    intro φ
    change φ ≫ groupRingRightMul (MonoidAlgebra.single (g*h)⁻¹ 1) =
      (φ ≫ groupRingRightMul (MonoidAlgebra.single h⁻¹ 1)) ≫ groupRingRightMul (MonoidAlgebra.single g⁻¹ 1)
    rw [Category.assoc,groupRingRightMul_comp,MonoidAlgebra.single_mul_single,mul_inv_rev,one_mul]

def groupRingDualCoboundary (p : ℕ) : Rep.of (groupRingDualAction A p) ⟶ Rep.of (groupRingDualAction A (p+1)) :=
  Rep.ofHom ⟨{
    toFun:=groupRingCoboundary A p
    map_add' x y := Preadditive.comp_add _ _ _ _ x y
    map_smul' r x := CategoryTheory.Linear.comp_smul _ _ _ _ r x },by
      intro g
      apply LinearMap.ext
      intro φ
      change equivariantChainBoundary A p ≫ (φ ≫ groupRingRightMul (MonoidAlgebra.single g⁻¹ 1)) =
        (equivariantChainBoundary A p ≫ φ) ≫ groupRingRightMul (MonoidAlgebra.single g⁻¹ 1)
      exact (Category.assoc _ _ _).symm⟩

def groupRingDualComplex : CochainComplex (Rep.{u} ℚ G) ℕ :=
  CochainComplex.of (fun p=>Rep.of (groupRingDualAction A p)) (groupRingDualCoboundary A) (by
    intro p
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro φ
    change groupRingCoboundary A (p+1) (groupRingCoboundary A p φ)=0
    exact groupRingCoboundary_sq A p φ)

theorem groupRingCochainValue_action (p : ℕ) (φ : groupRingCochain A p) (g : G) (z : S _⦋p⦌) :
    groupRingCochainValue A p ((groupRingDualAction A p) g φ) z =
      groupRingCochainValue A p φ z * MonoidAlgebra.single g⁻¹ 1 := rfl

theorem groupRingCapPair_action (p q : ℕ) (φ : groupRingCochain A p) (g : G)
    (z : S _⦋p⦌ × S _⦋q⦌) :
    groupRingCapPair A p q ((groupRingDualAction A p) g φ) z =
      (equivariantChainRep A q) g (groupRingCapPair A p q φ z) := by
  simp only [groupRingCapPair,groupRingCochainValue_action,star_mul,realCoefficientGroupStar_single,
    inv_inv,map_mul,Module.End.mul_apply]
  change ((equivariantChainRep A q).asAlgebraHom (MonoidAlgebra.single g 1))
    (groupRingChainAction A q (star (groupRingCochainValue A p φ z.1)) (Finsupp.single z.2 1)) = _
  rw [Representation.asAlgebraHom_single_one]

theorem groupRingOrbitCap_action (p q : ℕ) (φ : groupRingCochain A p) (g : G)
    (z : diagonalOrbitChains A p q) :
    groupRingOrbitCap A p q ((groupRingDualAction A p) g φ) z =
      (equivariantChainRep A q) g (groupRingOrbitCap A p q φ z) := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single x r =>
    induction x using Quot.inductionOn with
    | _ y => simp [groupRingCapPair_action,map_smul]

theorem groupRingOrbitCap_add (p q : ℕ) (φ ψ : groupRingCochain A p) (z : diagonalOrbitChains A p q) :
    groupRingOrbitCap A p q (φ+ψ) z = groupRingOrbitCap A p q φ z + groupRingOrbitCap A p q ψ z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy,add_add_add_comm]
  | single x r =>
    induction x using Quot.inductionOn with
    | _ y =>
      rw [groupRingOrbitCap_single,groupRingOrbitCap_single,groupRingOrbitCap_single]
      have he : groupRingCochainValue A p (φ+ψ) y.1 =
          groupRingCochainValue A p φ y.1 + groupRingCochainValue A p ψ y.1 := rfl
      simp only [groupRingCapPair,he,star_add,map_add,LinearMap.add_apply,smul_add]


theorem groupRingOrbitCap_smul (p q : ℕ) (φ : groupRingCochain A p) (r : ℚ) (z : diagonalOrbitChains A p q) :
    groupRingOrbitCap A p q (r • φ) z = r • groupRingOrbitCap A p q φ z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy,smul_add]
  | single x s =>
    induction x using Quot.inductionOn with
    | _ y =>
      rw [groupRingOrbitCap_single,groupRingOrbitCap_single]
      have he : groupRingCochainValue A p (r • φ) y.1 =
          r • groupRingCochainValue A p φ y.1 := rfl
      rw [groupRingCapPair,groupRingCapPair,he,rationalGroupRing_star_smul,map_smul,LinearMap.smul_apply,smul_comm]


def groupRingOrbitCapMap (p q : ℕ) (z : diagonalOrbitChains A p q) :
    Rep.of (groupRingDualAction A p) ⟶ equivariantChainDegree A q :=
  Rep.ofHom ⟨{
    toFun:=fun φ=>groupRingOrbitCap A p q φ z
    map_add':=fun φ ψ=>groupRingOrbitCap_add A p q φ ψ z
    map_smul':=fun r φ=>groupRingOrbitCap_smul A p q φ r z }, by
      intro g
      apply LinearMap.ext
      intro φ
      exact groupRingOrbitCap_action A p q φ g z⟩

variable {A} {T : SSet.{u}} {f : S ⟶ T} (P : FreeSimplicialOrbit A f)

def groupRingCapMap (p q n : ℕ) (h : p+q=n) (z : freeSimplicialChain T n) :
    Rep.of (groupRingDualAction A p) ⟶ equivariantChainDegree A q :=
  groupRingOrbitCapMap A p q (orbitAlexanderWhitneyComponent P p q n h z)

theorem groupRingCapMap_apply (p q n : ℕ) (h : p+q=n) (z : freeSimplicialChain T n)
    (φ : groupRingCochain A p) :
    (groupRingCapMap P p q n h z).hom φ = groupRingCap P p q n h φ z := rfl

theorem groupRingDualCoboundary_apply (p : ℕ) (φ : groupRingCochain A p) :
    (groupRingDualCoboundary A p).hom φ = groupRingCoboundary A p φ := rfl

theorem groupRingCapMap_cycle (p q : ℕ) (z : freeSimplicialChain T (p+q+1))
    (hz : freeSimplicialBoundary T (p+q) z=0) :
    groupRingDualCoboundary A p ≫ groupRingCapMap P (p+1) q (p+q+1) (by omega) z +
      (-1:ℚ)^p • (groupRingCapMap P p (q+1) (p+q+1) (by omega) z ≫ equivariantChainBoundary A q) = 0 := by
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro φ
  have h := groupRingCap_boundary P p q φ z
  rw [hz,map_zero] at h
  change (groupRingCapMap P (p+1) q (p+q+1) (by omega) z).hom
      ((groupRingDualCoboundary A p).hom φ) + (-1:ℚ)^p •
      (equivariantChainBoundary A q).hom ((groupRingCapMap P p (q+1) (p+q+1) (by omega) z).hom φ) = 0
  rw [groupRingDualCoboundary_apply,groupRingCapMap_apply,groupRingCapMap_apply]
  exact h.symm

end Novikov
