module

public import Novikov.ClassifyingHomologyComparison
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite HomologicalComplex
open scoped Simplicial Classical BigOperators

namespace Novikov

universe u

variable {G : Type u} [Group G]

def tupleChainCone {A : Type u} (a : A) (n : ℕ) :
    freeSimplicialChain (tupleSimplicial A) n →ₗ[ℚ] freeSimplicialChain (tupleSimplicial A) (n+1) :=
  Finsupp.lsum (R := ℚ) ℚ (fun x => Finsupp.lsingle (Fin.cons a x))

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma tupleChainCone_single {A : Type u} (a : A) (n : ℕ) (x : (tupleSimplicial A) _⦋n⦌) (r : ℚ) :
    tupleChainCone a n (Finsupp.single x r) = Finsupp.single (Fin.cons a x) r := by
  rw [tupleChainCone,Finsupp.lsum_single]
  rfl

lemma tupleFaceCone_zero {A : Type u} (a : A) (n : ℕ) (x : (tupleSimplicial A) _⦋n⦌) :
    (tupleSimplicial A).δ 0 (Fin.cons a x) = x := rfl

lemma tupleFaceCone_succ {A : Type u} (a : A) (n : ℕ) (x : (tupleSimplicial A) _⦋n+1⦌) (i : Fin (n+2)) :
    (tupleSimplicial A).δ i.succ (Fin.cons a x) = Fin.cons a ((tupleSimplicial A).δ i x) :=
  Fin.cons_comp_succ_succAbove a x i

set_option backward.isDefEq.respectTransparency false in
theorem tupleChainCone_identity {A : Type u} (a : A) (n : ℕ) (c : freeSimplicialChain (tupleSimplicial A) (n+1)) :
    freeSimplicialBoundary (tupleSimplicial A) (n+1) (tupleChainCone a (n+1) c) +
      tupleChainCone a n (freeSimplicialBoundary (tupleSimplicial A) n c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add]
    calc
      _ = (freeSimplicialBoundary (tupleSimplicial A) (n+1) (tupleChainCone a (n+1) x) +
        tupleChainCone a n (freeSimplicialBoundary (tupleSimplicial A) n x)) +
        (freeSimplicialBoundary (tupleSimplicial A) (n+1) (tupleChainCone a (n+1) y) +
        tupleChainCone a n (freeSimplicialBoundary (tupleSimplicial A) n y)) := by abel
      _ = _ := congrArg₂ (·+·) hx hy
  | single x r =>
    rw [tupleChainCone_single]
    rw [freeSimplicialBoundary_single (tupleSimplicial A) (n+1) (Fin.cons a x) r,
      freeSimplicialBoundary_single (tupleSimplicial A) n x r,map_sum,Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ,tupleFaceCone_succ,map_smul,tupleChainCone_single]
    simp only [mul_neg, mul_one,neg_smul,Finset.sum_neg_distrib]
    abel

section Transfer

variable [Fintype G]
variable {S T : SSet.{u}} {A : SimplicialGroupAction G S} {p : S ⟶ T} (P : FreeSimplicialOrbit A p)

def orbitAverage (n : ℕ) (x : S _⦋n⦌) (a : ℚ) : freeSimplicialChain S n :=
  (Fintype.card G : ℚ)⁻¹ • ∑ g : G, Finsupp.single (@SMul.smul G _ (A.action n).toSMul g x) a

lemma orbitAverage_translate (n : ℕ) (x : S _⦋n⦌) (h : G) (a : ℚ) :
    orbitAverage (A := A) n (@SMul.smul G _ (A.action n).toSMul h x) a = orbitAverage (A := A) n x a := by
  unfold orbitAverage
  congr 1
  rw [←Equiv.sum_comp (Equiv.mulRight h) (fun g : G => Finsupp.single (@SMul.smul G _ (A.action n).toSMul g x) a)]
  apply Finset.sum_congr rfl
  intro g hg
  exact congrArg (fun z => Finsupp.single z a) ((A.action n).mul_smul g h x).symm

lemma orbitAverage_eq (P : FreeSimplicialOrbit A p) (n : ℕ) (x y : S _⦋n⦌) (he : p.app _ x = p.app _ y) (a : ℚ) :
    orbitAverage (A := A) n x a = orbitAverage (A := A) n y a := by
  obtain ⟨g,rfl⟩ := P.orbit n x y he
  exact orbitAverage_translate n y g a

def orbitTransfer (n : ℕ) : freeSimplicialChain T n →ₗ[ℚ] freeSimplicialChain S n :=
  Finsupp.lsum (R := ℚ) ℚ (fun y =>
    (Fintype.card G : ℚ)⁻¹ • ∑ g : G, Finsupp.lsingle (@SMul.smul G _ (A.action n).toSMul g (orbitSection P n y)))

@[simp] lemma orbitTransfer_single (n : ℕ) (y : T _⦋n⦌) (a : ℚ) :
    orbitTransfer P n (Finsupp.single y a) = orbitAverage (A := A) n (orbitSection P n y) a := by
  simp [orbitTransfer,orbitAverage,Finsupp.lsum_single,LinearMap.sum_apply]

theorem orbitTransfer_section (n : ℕ) (c : freeSimplicialChain T n) :
    freeSimplicialMap p n (orbitTransfer P n c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single y a =>
    rw [orbitTransfer_single,orbitAverage,map_smul,map_sum]
    simp only [freeSimplicialMap_single,P.equivariant,orbitSection_apply,Finset.sum_const,Finset.card_univ]
    rw [←Nat.cast_smul_eq_nsmul ℚ,smul_smul,inv_mul_cancel₀ (by exact_mod_cast (Fintype.card_ne_zero : Fintype.card G ≠ 0)),one_smul]

lemma orbitTransfer_boundary (n : ℕ) (c : freeSimplicialChain T (n+1)) :
    freeSimplicialBoundary S n (orbitTransfer P (n+1) c) =
      orbitTransfer P n (freeSimplicialBoundary T n c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp [map_add,hx,hy]
  | single y a =>
    rw [orbitTransfer_single,orbitAverage,map_smul,map_sum,freeSimplicialBoundary_single,map_sum]
    simp only [freeSimplicialBoundary_single,map_smul,orbitTransfer_single]
    rw [Finset.sum_comm,Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [←Finset.smul_sum,smul_comm]
    change (-1 : ℚ)^i.val • ((Fintype.card G : ℚ)⁻¹ • ∑ g : G,
      Finsupp.single (S.δ i (@SMul.smul G _ (A.action (n+1)).toSMul g (orbitSection P (n+1) y))) a) =
      (-1 : ℚ)^i.val • orbitAverage (A := A) n (orbitSection P n (T.δ i y)) a
    simp_rw [←A.faceEquivariant]
    congr 1
    apply orbitAverage_eq P
    rw [SSet.δ_naturality_apply,orbitSection_apply,orbitSection_apply]

end Transfer

set_option backward.isDefEq.respectTransparency false in
theorem finiteGroupNerveFree_exactAt (G : Type u) [Group G] [Finite G] (n : ℕ) :
    (freeSimplicialComplex (groupNerve G)).ExactAt (n+1) := by
  let := Fintype.ofFinite G
  let P := tupleGroupFreeOrbit G
  apply ((freeSimplicialComplex (groupNerve G)).exactAt_iff' (i := n+2) (j := n+1) (k := n) (by simp) (by simp)).mpr
  rw [ShortComplex.moduleCat_exact_iff]
  intro x hx
  have hx' : freeSimplicialBoundary (groupNerve G) n x = 0 := by
    simpa [freeSimplicialComplex] using hx
  let c := orbitTransfer P (n+1) x
  have hc : freeSimplicialBoundary (tupleSimplicial G) n c = 0 := by
    rw [orbitTransfer_boundary P,hx',map_zero]
  have h := tupleChainCone_identity (1:G) n c
  rw [hc,map_zero,add_zero] at h
  refine ⟨freeSimplicialMap (tupleToGroupNerve G) (n+2) (tupleChainCone 1 (n+1) c),?_⟩
  simp only [sc',shortComplexFunctor'_obj_f,freeSimplicialComplex_d]
  change freeSimplicialBoundary (groupNerve G) (n+1) (freeSimplicialMap (tupleToGroupNerve G) (n+2) (tupleChainCone 1 (n+1) c)) = x
  rw [freeSimplicialMap_boundary,h]
  exact orbitTransfer_section P (n+1) x

theorem finiteGroupClassifyingSpaceHomology_succ_isZero {G : Type u} [Group G] [Finite G] (n : ℕ) :
    IsZero (rationalHomology (classifyingSpace G) (n+1)) := by
  have h := (finiteGroupNerveFree_exactAt G n).of_iso (simpChainFreeComplexIso (groupNerve G)).symm
  exact h.isZero_homology.of_iso (classifyingSpaceHomologyComparison G (n+1)).symm

theorem finiteGroupClassifyingSpaceCohomology_succ_eq_zero {G : Type u} [Group G] [Finite G] (n : ℕ)
    (x : rationalCohomology (classifyingSpace G) (n+1)) : x = 0 := by
  apply LinearMap.ext
  intro h
  have hh : h = 0 := by
    have hz := finiteGroupClassifyingSpaceHomology_succ_isZero (G := G) n
    exact ConcreteCategory.congr_hom ((IsZero.iff_id_eq_zero _).mp hz) h
  rw [hh,map_zero,LinearMap.zero_apply]

end Novikov
