module

public import NovikovDefinitions.HigherSignature
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Data.Nat.Factorial.Basic

@[expose] public section

noncomputable section

open scoped BigOperators PowerSeries

namespace Novikov

universe u

section Polynomial

open MvPolynomial

def hirzebruchNumerator : PowerSeries ℚ := PowerSeries.mk (fun n => (1 : ℚ) / (Nat.factorial (2*n) : ℚ))

def hirzebruchDenominator : PowerSeries ℚ := PowerSeries.mk (fun n => (1 : ℚ) / (Nat.factorial (2*n+1) : ℚ))

def hirzebruchQSeries : PowerSeries ℚ := hirzebruchNumerator * hirzebruchDenominator⁻¹

def hirzebruchRootFactor {σ : Type*} (i : σ) : PowerSeries (MvPolynomial σ ℚ) :=
  PowerSeries.mk (fun n => C (PowerSeries.coeff n hirzebruchQSeries) * X i ^ n)

def hirzebruchRootSeries (σ : Type*) [Fintype σ] : PowerSeries (MvPolynomial σ ℚ) :=
  ∏ i : σ, hirzebruchRootFactor i

def hirzebruchRootPolynomial (σ : Type*) [Fintype σ] (k : ℕ) : MvPolynomial σ ℚ :=
  PowerSeries.coeff k (hirzebruchRootSeries σ)

def hirzebruchLPolynomial (n k : ℕ) : MvPolynomial (Fin n) ℚ :=
  (MvPolynomial.esymmAlgEquiv (Fin n) ℚ (Fintype.card_fin n)).symm
    ⟨hirzebruchRootPolynomial (Fin n) k, by
      have hrename (f : Fin n → Fin n) (i : Fin n) :
          PowerSeries.map (MvPolynomial.rename f).toRingHom (hirzebruchRootFactor i) =
            hirzebruchRootFactor (f i) := by
        ext m
        simp [hirzebruchRootFactor,PowerSeries.coeff_map,PowerSeries.coeff_mk]
      intro e
      unfold hirzebruchRootPolynomial
      change (MvPolynomial.rename e).toRingHom (PowerSeries.coeff k (hirzebruchRootSeries (Fin n))) = _
      rw [←PowerSeries.coeff_map]
      unfold hirzebruchRootSeries
      rw [map_prod]
      simp only [hrename]
      congr 1
      exact Fintype.prod_equiv e (fun i => hirzebruchRootFactor (e i)) hirzebruchRootFactor (fun _ => rfl)⟩

end Polynomial

open CategoryTheory

def rationalCohomologyPower (X : TopCat.{u}) (d : ℕ) (a : rationalCohomology X d) :
    ∀ k : ℕ, rationalCohomology X (k*d)
  | 0 => (Nat.zero_mul d).symm ▸ rationalCohomologyUnit X
  | k+1 => rationalCupProduct X (k*d) d ((k+1)*d) (by rw [Nat.succ_mul]) (rationalCohomologyPower X d a k) a

abbrev characteristicMonomialDegree {n : ℕ} (d : Fin n →₀ ℕ) (l : List (Fin n)) : ℕ :=
  (l.map fun i => d i * (4*(i.val+1))).sum

def characteristicCupMonomial (X : TopCat.{u}) {n : ℕ} (p : ∀ i : Fin n, rationalCohomology X (4*(i.val+1)))
    (d : Fin n →₀ ℕ) : ∀ l : List (Fin n), rationalCohomology X (characteristicMonomialDegree d l)
  | [] => rationalCohomologyUnit X
  | i::l => rationalCupProduct X (d i*(4*(i.val+1))) (characteristicMonomialDegree d l) (characteristicMonomialDegree d (i::l)) rfl
      (rationalCohomologyPower X _ (p i) (d i)) (characteristicCupMonomial X p d l)

def characteristicClassOfPolynomial (X : TopCat.{u}) (n k : ℕ)
    (P : MvPolynomial (Fin n) ℚ) (hP : P.IsWeightedHomogeneous (fun i => i.val+1) k)
    (p : ∀ i : Fin n, rationalCohomology X (4*(i.val+1))) : rationalCohomology X (4*k) :=
  ∑ d : P.support,
    P.coeff d.1 • (show rationalCohomology X (4*k) from
      ((show characteristicMonomialDegree d.1 (List.finRange n) = 4 * Finsupp.weight (fun i : Fin n => i.val+1) d.1 by
          classical
          unfold characteristicMonomialDegree
          rw [←List.sum_toFinset _ (List.nodup_finRange _),List.toFinset_finRange,Finsupp.weight_eq_sum,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          simp only [smul_eq_mul]
          ring).trans
        (congrArg (4*·) (hP (MvPolynomial.mem_support_iff.mp d.2)))) ▸
        characteristicCupMonomial X p d.1 (List.finRange n))

open MvPolynomial in
def hirzebruchClassFromPontryagin (X : TopCat.{u}) (n k : ℕ)
    (p : ∀ i : Fin n, rationalCohomology X (4*(i.val+1))) : rationalCohomology X (4*k) :=
  characteristicClassOfPolynomial X n k (hirzebruchLPolynomial n k) (by
    let g := fun i : Fin n => esymm (Fin n) ℚ (i+1)
    let w := fun i : Fin n => i.val+1
    let P := hirzebruchLPolynomial n k
    have hm : MvPolynomial.aeval g P = hirzebruchRootPolynomial (Fin n) k := by
      rw [←MvPolynomial.esymmAlgHom_apply]
      exact congrArg Subtype.val ((MvPolynomial.esymmAlgEquiv (Fin n) ℚ (Fintype.card_fin n)).apply_symm_apply _)
    have hg (i : Fin n) : (g i).IsHomogeneous (w i) := by
      classical
      change (esymm (Fin n) ℚ (i+1)).IsHomogeneous (i+1)
      unfold esymm
      apply IsHomogeneous.sum
      intro s hs
      rw [←(Finset.mem_powersetCard.mp hs).2]
      simpa using IsHomogeneous.prod s (fun j => (MvPolynomial.X j : MvPolynomial (Fin n) ℚ)) (fun _ => 1)
        (fun j _ => isHomogeneous_X ℚ j)
    have hmon (d : Fin n →₀ ℕ) (r : ℚ) :
        (MvPolynomial.aeval g (monomial d r)).IsHomogeneous (Finsupp.weight w d) := by
      rw [aeval_monomial,algebraMap_eq]
      have hp := IsHomogeneous.prod d.support (fun i => g i ^ d i) (fun i => w i * d i)
        (fun i _ => (hg i).pow _)
      have h : ∑ i ∈ d.support, w i * d i = Finsupp.weight w d := by
        simp [Finsupp.weight_apply,Finsupp.sum,smul_eq_mul,mul_comm]
      rw [h] at hp
      exact hp.C_mul _
    let F : MvPolynomial (Fin n) ℚ →ₗ[ℚ] MvPolynomial (Fin n) ℚ :=
      (MvPolynomial.aeval g).toLinearMap.comp (weightedHomogeneousComponent w k)
    let G : MvPolynomial (Fin n) ℚ →ₗ[ℚ] MvPolynomial (Fin n) ℚ :=
      (homogeneousComponent k).comp (MvPolynomial.aeval g).toLinearMap
    have hFG : F = G := by
      apply MvPolynomial.linearMap_ext
      intro d
      apply LinearMap.ext
      intro r
      change MvPolynomial.aeval g (weightedHomogeneousComponent w k (monomial d r)) =
        homogeneousComponent k (MvPolynomial.aeval g (monomial d r))
      have h₁ := isWeightedHomogeneous_monomial w d r rfl
      rw [weightedHomogeneousComponent_of_mem h₁,homogeneousComponent_of_mem (hmon d r)]
      split_ifs <;> simp
    have he : MvPolynomial.aeval g (weightedHomogeneousComponent w k P) =
        homogeneousComponent k (MvPolynomial.aeval g P) := LinearMap.congr_fun hFG P
    have hroot : (hirzebruchRootPolynomial (Fin n) k).IsHomogeneous k := by
      classical
      rw [hirzebruchRootPolynomial,hirzebruchRootSeries,PowerSeries.coeff_prod]
      apply IsHomogeneous.sum
      intro l hl
      rw [←(Finset.mem_finsuppAntidiag.mp hl).1]
      exact IsHomogeneous.prod _ _ _ (fun i _ => by
        rw [hirzebruchRootFactor,PowerSeries.coeff_mk]
        exact isHomogeneous_C_mul_X_pow _ _ _)
    rw [hm,homogeneousComponent_eq_self hroot,←hm] at he
    have hinj : weightedHomogeneousComponent w k P = P := by
      apply MvPolynomial.esymmAlgHom_injective ℚ (by simp : n ≤ Fintype.card (Fin n))
      apply Subtype.ext
      rw [MvPolynomial.esymmAlgHom_apply,MvPolynomial.esymmAlgHom_apply]
      exact he
    change P.IsWeightedHomogeneous w k
    rw [←hinj]
    exact weightedHomogeneousComponent_isWeightedHomogeneous k P) p

end Novikov
