module

public import Novikov.OrbitAlexanderWhitney
public import Novikov.RationalGroupRing
public import Novikov.ClassifyingPullback

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Preadditive Opposite Representation
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u

variable {G : Type u} [Group G] {S T : SSet.{u}} (A : SimplicialGroupAction G S)

abbrev groupRingCochain (p : ℕ) :=
  equivariantChainDegree A p ⟶ Rep.leftRegular ℚ G

def groupRingCoboundary (p : ℕ) (φ : groupRingCochain A p) : groupRingCochain A (p+1) :=
  equivariantChainBoundary A p ≫ φ

theorem groupRingCoboundary_sq (p : ℕ) (φ : groupRingCochain A p) :
    groupRingCoboundary A (p+1) (groupRingCoboundary A p φ) = 0 := by
  change equivariantChainBoundary A (p+1) ≫ equivariantChainBoundary A p ≫ φ = 0
  rw [← Category.assoc]
  have h := (equivariantSimplicialComplex A).d_comp_d (p+2) (p+1) p
  rw [equivariantSimplicialComplex_d,equivariantSimplicialComplex_d] at h
  have h' : equivariantChainBoundary A (p+1) ≫ equivariantChainBoundary A p =
      (0 : equivariantChainDegree A (p+2) ⟶ equivariantChainDegree A p) := h
  rw [h']
  simp

def groupRingCochainValue (p : ℕ) (φ : groupRingCochain A p) (x : S _⦋p⦌) : MonoidAlgebra ℚ G :=
  φ.hom (Finsupp.single x 1)

theorem leftRegular_single_mul (g : G) (a : MonoidAlgebra ℚ G) :
    Representation.leftRegular ℚ G g a = MonoidAlgebra.single g 1 * a := by
  rw [← Representation.asAlgebraHom_ofMulAction_smul_eq_mul, Representation.asAlgebraHom_single_one]

theorem groupRingCochainValue_equivariant (p : ℕ) (φ : groupRingCochain A p) (g : G) (x : S _⦋p⦌) :
    groupRingCochainValue A p φ (@SMul.smul G _ (A.action p).toSMul g x) =
      MonoidAlgebra.single g 1 * groupRingCochainValue A p φ x := by
  unfold groupRingCochainValue
  rw [← equivariantChainRep_single A p g x 1]
  exact (Rep.hom_comm_apply φ g _).trans (leftRegular_single_mul g _)

theorem groupRingCochainValue_coboundary (p : ℕ) (φ : groupRingCochain A p) (x : S _⦋p+1⦌) :
    groupRingCochainValue A (p+1) (groupRingCoboundary A p φ) x =
      ∑ i : Fin (p+2), (-1:ℚ)^i.val • groupRingCochainValue A p φ (S.δ i x) := by
  change φ.hom (freeSimplicialBoundary S p (Finsupp.single x 1)) = _
  rw [freeSimplicialBoundary_single,map_sum]
  simp only [map_smul,groupRingCochainValue]

def groupRingChainAction (q : ℕ) : MonoidAlgebra ℚ G →ₐ[ℚ] Module.End ℚ (freeSimplicialChain S q) :=
  (equivariantChainRep A q).asAlgebraHom

theorem groupRingChainAction_boundary (q : ℕ) (r : MonoidAlgebra ℚ G) (z : freeSimplicialChain S (q+1)) :
    freeSimplicialBoundary S q (groupRingChainAction A (q+1) r z) =
      groupRingChainAction A q r (freeSimplicialBoundary S q z) := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single g a =>
    simp only [groupRingChainAction,Representation.asAlgebraHom_single,LinearMap.smul_apply,map_smul]
    exact congrArg (a • ·) (Rep.hom_comm_apply (equivariantChainBoundary A q) g z)

theorem rationalGroupRing_star_smul (r : ℚ) (a : MonoidAlgebra ℚ G) : star (r • a) = r • star a := by
  apply MonoidAlgebra.ext
  ext g
  change (r • a).coeff g⁻¹ = (r • realCoefficientGroupInvolution a).coeff g
  simp

def groupRingCapPair (p q : ℕ) (φ : groupRingCochain A p) (z : S _⦋p⦌ × S _⦋q⦌) :
    freeSimplicialChain S q :=
  groupRingChainAction A q (star (groupRingCochainValue A p φ z.1)) (Finsupp.single z.2 1)

theorem groupRingCapPair_translate (p q : ℕ) (φ : groupRingCochain A p) (g : G)
    (z : S _⦋p⦌ × S _⦋q⦌) :
    groupRingCapPair A p q φ (simplicialPairTranslate A p q g z) = groupRingCapPair A p q φ z := by
  change groupRingChainAction A q (star (groupRingCochainValue A p φ
    (@SMul.smul G _ (A.action p).toSMul g z.1))) (Finsupp.single (@SMul.smul G _ (A.action q).toSMul g z.2) 1) = _
  rw [groupRingCochainValue_equivariant,star_mul,realCoefficientGroupStar_single,map_mul,Module.End.mul_apply,
    ← equivariantChainRep_single A q g z.2 1]
  have hg (h : G) : groupRingChainAction A q (MonoidAlgebra.single h 1) = equivariantChainRep A q h :=
    Representation.asAlgebraHom_single_one _ _
  rw [hg]
  change groupRingChainAction A q (star (groupRingCochainValue A p φ z.1))
    (((equivariantChainRep A q) g⁻¹ * (equivariantChainRep A q) g) (Finsupp.single z.2 1)) = _
  rw [← map_mul,inv_mul_cancel,map_one,Module.End.one_apply]
  rfl

def groupRingOrbitCap (p q : ℕ) (φ : groupRingCochain A p) :
    diagonalOrbitChains A p q →ₗ[ℚ] freeSimplicialChain S q :=
  Finsupp.lsum (R:=ℚ) ℚ (fun z => LinearMap.toSpanSingleton ℚ _
    (Quot.lift (groupRingCapPair A p q φ) (by
      rintro a _ ⟨g,rfl⟩
      exact (groupRingCapPair_translate A p q φ g a).symm) z))

@[simp] theorem groupRingOrbitCap_single (p q : ℕ) (φ : groupRingCochain A p)
    (z : S _⦋p⦌ × S _⦋q⦌) (r : ℚ) :
    groupRingOrbitCap A p q φ (Finsupp.single (Quot.mk _ z) r) = r • groupRingCapPair A p q φ z := by
  simp [groupRingOrbitCap]

theorem groupRingOrbitCap_leftBoundary (p q : ℕ) (φ : groupRingCochain A p)
    (c : diagonalOrbitChains A (p+1) q) :
    groupRingOrbitCap A p q φ (diagonalOrbitLeftBoundary A p q c) =
      groupRingOrbitCap A (p+1) q (groupRingCoboundary A p φ) c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single x r =>
    induction x using Quot.inductionOn with
    | _ z =>
      simp only [diagonalOrbitLeftBoundary,LinearMap.sum_apply,map_sum,LinearMap.smul_apply,
        Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,groupRingOrbitCap_single,map_smul,
        groupRingCapPair,diagonalOrbitLeftFace,Quot.map,diagonalLeftFace]
      rw [groupRingCochainValue_coboundary,star_sum,map_sum,LinearMap.sum_apply,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [rationalGroupRing_star_smul,map_smul,LinearMap.smul_apply,smul_comm]

theorem groupRingOrbitCap_rightBoundary (p q : ℕ) (φ : groupRingCochain A p)
    (c : diagonalOrbitChains A p (q+1)) :
    groupRingOrbitCap A p q φ (diagonalOrbitRightBoundary A p q c) =
      freeSimplicialBoundary S q (groupRingOrbitCap A p (q+1) φ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single x r =>
    induction x using Quot.inductionOn with
    | _ z =>
      simp only [diagonalOrbitRightBoundary,LinearMap.sum_apply,map_sum,LinearMap.smul_apply,
        Finsupp.lmapDomain_apply,Finsupp.mapDomain_single,groupRingOrbitCap_single,
        map_smul,groupRingCapPair,diagonalOrbitRightFace,Quot.map,diagonalRightFace]
      rw [groupRingChainAction_boundary,freeSimplicialBoundary_single,map_sum,Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [map_smul,smul_comm]

variable {A} {f : S ⟶ T} (P : FreeSimplicialOrbit A f)

def groupRingCap (p q n : ℕ) (h : p+q=n) (φ : groupRingCochain A p) :
    freeSimplicialChain T n →ₗ[ℚ] freeSimplicialChain S q :=
  (groupRingOrbitCap A p q φ).comp (orbitAlexanderWhitneyComponent P p q n h)

theorem groupRingCap_boundary (p q : ℕ) (φ : groupRingCochain A p)
    (c : freeSimplicialChain T (p+q+1)) :
    groupRingCap P p q (p+q) rfl φ (freeSimplicialBoundary T (p+q) c) =
      groupRingCap P (p+1) q (p+q+1) (by omega) (groupRingCoboundary A p φ) c +
        (-1:ℚ)^p • freeSimplicialBoundary S q (groupRingCap P p (q+1) (p+q+1) (by omega) φ c) := by
  have h := LinearMap.congr_fun (orbitAlexanderWhitney_boundary P p q) c
  simp only [LinearMap.comp_apply,LinearMap.add_apply,LinearMap.smul_apply] at h
  simp only [groupRingCap,LinearMap.comp_apply]
  rw [h,map_add,map_smul,groupRingOrbitCap_leftBoundary,groupRingOrbitCap_rightBoundary]

end Novikov
