module

public import Novikov.IntegralReducedH0
public import Novikov.EuclideanPuncturedHomology
public import Novikov.ManifoldLocalHomology

@[expose] public section

noncomputable section

open Set Function
open scoped Classical Topology

namespace Novikov

open OAI.Topology.SingularHomology

variable (R : Type) [CommRing R]

def oaiPuncturedProductShift (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] (n : ℕ) :
    OAIH R (puncturedSpace (ℝ×E)) (n+2) ≃ₗ[R] OAIH R (puncturedSpace E) (n+1) := by
  let U := puncturedProductCover E 1
  let V := puncturedProductCover E (-1)
  letI : ContractibleSpace (↥U) := puncturedProductCover_contractible E 1 one_ne_zero
  letI : ContractibleSpace (↥V) := puncturedProductCover_contractible E (-1) (by norm_num)
  letI : Subsingleton (OAIH R (↥U) (n+1)) := Chains.subsingleton_of_contractible R n
  letI : Subsingleton (OAIH R (↥V) (n+1)) := Chains.subsingleton_of_contractible R n
  letI : Subsingleton (OAIH R (↥U) (n+2)) := Chains.subsingleton_of_contractible R (n+1)
  letI : Subsingleton (OAIH R (↥V) (n+2)) := Chains.subsingleton_of_contractible R (n+1)
  exact (oaiMayerVietorisShift R U V (puncturedProductCover_open E 1) (puncturedProductCover_open E (-1))
    (puncturedProductCover_union E) (n+1)).trans
      (oaiHomologyHomotopyEquiv R (puncturedProductIntersectionHomotopyEquiv E) (n+1))

def oaiPuncturedPlaneHomologyOneEquiv : OAIH R (puncturedSpace (ℝ×ℝ)) 1 ≃ₗ[R] R := by
  let U := puncturedProductCover ℝ 1
  let V := puncturedProductCover ℝ (-1)
  letI : ContractibleSpace (↥U) := puncturedProductCover_contractible ℝ 1 one_ne_zero
  letI : ContractibleSpace (↥V) := puncturedProductCover_contractible ℝ (-1) (by norm_num)
  exact (oaiMayerVietorisOne R U V (puncturedProductCover_open ℝ 1) (puncturedProductCover_open ℝ (-1))
    (puncturedProductCover_union ℝ)).trans
      ((oaiReducedH0HomotopyEquiv R ((puncturedProductIntersectionHomotopyEquiv ℝ).trans puncturedRealSignHomotopyEquiv)).trans
        (oaiBoolReducedH0Equiv R))

def oaiPuncturedEuclideanShift (d n : ℕ) :
    OAIH R (puncturedSpace (Fin (d+1) → ℝ)) (n+2) ≃ₗ[R] OAIH R (puncturedSpace (Fin d → ℝ)) (n+1) :=
  (oaiHomologyHomotopyEquiv R (puncturedEuclideanSuccHomeomorph d).toHomotopyEquiv (n+2)).trans
    (oaiPuncturedProductShift R (Fin d → ℝ) n)

def oaiPuncturedEuclideanTopEquiv (d : ℕ) :
    OAIH R (puncturedSpace (Fin (d+2) → ℝ)) (d+1) ≃ₗ[R] R := by
  induction d with
  | zero =>
    exact (oaiHomologyHomotopyEquiv R
      (puncturedLinearHomeomorph (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)).toHomotopyEquiv 1).trans
      (oaiPuncturedPlaneHomologyOneEquiv R)
  | succ d ih =>
    exact (oaiPuncturedEuclideanShift R (d+2) d).trans ih

lemma oaiPuncturedEuclideanAbove (d n : ℕ) (hn : d≤n) :
    Subsingleton (OAIH R (puncturedSpace (Fin (d+1) → ℝ)) (n+1)) := by
  induction d generalizing n with
  | zero =>
    let := oaiBoolHomologyPositiveSubsingleton R n
    exact (oaiHomologyHomotopyEquiv R
      (puncturedEuclideanOneHomeomorph.toHomotopyEquiv.trans puncturedRealSignHomotopyEquiv) (n+1)).injective.subsingleton
  | succ d ih =>
    cases n with
    | zero => omega
    | succ n =>
      let := ih n (by omega)
      exact (oaiPuncturedEuclideanShift R (d+1) n).injective.subsingleton

def oaiLocalEuclideanTopEquiv (d : ℕ) :
    Relative.Homology R ({0}ᶜ : Set (Fin (d+2) → ℝ)) (d+2) ≃ₗ[R] R := by
  let U : Set (Fin (d+2) → ℝ) := {0}ᶜ
  exact (Relative.connectingEquiv R U d).trans (oaiPuncturedEuclideanTopEquiv R d)

lemma oaiLocalEuclideanAbove (d n : ℕ) (hn : d+2<n) :
    Subsingleton (Relative.Homology R ({0}ᶜ : Set (Fin (d+2) → ℝ)) n) := by
  obtain ⟨q,rfl⟩ : ∃ q : ℕ, n=q+2 := ⟨n-2,by omega⟩
  let U : Set (Fin (d+2) → ℝ) := {0}ᶜ
  let : Subsingleton (OAIH R (↥U) (q+1)) := oaiPuncturedEuclideanAbove R (d+1) q (by omega)
  exact (Relative.connectingEquiv R U q).injective.subsingleton

def oaiLocalNeighborEquiv {X : Type} [TopologicalSpace X] [T1Space X] (U : Set X) (hU : IsOpen U)
    (x : X) (hx : x ∈ U) (n : ℕ) :
    Relative.Homology R ({⟨x,hx⟩}ᶜ : Set U) n ≃ₗ[R] Relative.Homology R ({x}ᶜ : Set X) n := by
  let f := Chains.inclusion U
  have hpre : f ⁻¹' ({x}ᶜ : Set X) = ({⟨x,hx⟩}ᶜ : Set U) := by
    ext y
    exact ⟨fun h he => h (congrArg Subtype.val he),fun h he => h (Subtype.ext he)⟩
  have hcov : range f ∪ ({x}ᶜ : Set X) = univ := by
    rw [show range f=U from Subtype.range_coe_subtype]
    ext y
    simp only [Set.mem_union,Set.mem_compl_iff,Set.mem_singleton_iff,Set.mem_univ,iff_true]
    by_cases h : y=x
    · exact Or.inl (h.symm ▸ hx)
    · exact Or.inr h
  let e := (Relative.inducedMap R (f ⁻¹' ({x}ᶜ : Set X)) ({x}ᶜ : Set X) f (fun _ h => h)).homologyEquiv
    (Relative.excision R f isOpen_compl_singleton hU.isOpenEmbedding_subtypeVal hcov) n
  rw [←hpre]
  exact e

def oaiLocalHomeomorphEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space Y]
    (e : X ≃ₜ Y) (x : X) (n : ℕ) :
    Relative.Homology R ({x}ᶜ : Set X) n ≃ₗ[R] Relative.Homology R ({e x}ᶜ : Set Y) n := by
  have h : e ⁻¹' ({e x}ᶜ : Set Y) = ({x}ᶜ : Set X) := by
    ext y
    simp [e.injective.eq_iff]
  let m := Relative.inducedMap R (e ⁻¹' ({e x}ᶜ : Set Y)) ({e x}ᶜ : Set Y)
    (e : C(X,Y)) (fun _ hy => hy)
  rw [←h]
  exact m.homologyEquiv (Relative.quasiIso_homeomorph R ({e x}ᶜ : Set Y) e isOpen_compl_singleton) n

end Novikov
