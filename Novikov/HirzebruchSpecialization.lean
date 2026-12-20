module

public import Novikov.HirzebruchRiccati
public import Novikov.RationalEvenPower

@[expose] public section

noncomputable section

open CategoryTheory
open scoped BigOperators Classical

namespace Novikov

def rationalChernSquarePower (X : TopCat.{0}) (a : rationalCohomology X 2) (k : ℕ) : rationalCohomology X (4*k) :=
  (show 2*(2*k)=4*k from by omega) ▸ rationalEvenPower X a (2*k)

theorem rationalChernSquarePower_pullback {X Y : TopCat.{0}} (f : X ⟶ Y) (a : rationalCohomology Y 2) (k : ℕ) :
    rationalCohomologyMap f (4*k) (rationalChernSquarePower Y a k) =
      rationalChernSquarePower X (rationalCohomologyMap f 2 a) k := by
  unfold rationalChernSquarePower
  rw [rationalCohomologyMap_cast,rationalEvenPower_pullback]

private theorem rationalCast_comp (X : TopCat.{0}) {p q r : ℕ} (h : p=q) (g : q=r) (a : rationalCohomology X p) :
    (h.trans g) ▸ a = g ▸ h ▸ a := by
  subst q
  subst r
  rfl

private theorem rationalCast_smul (X : TopCat.{0}) {p q : ℕ} (h : p=q) (a : rationalCohomology X p) (b : ℚ) :
    h ▸ (b • a) = b • (h ▸ a) := by
  subst q
  rfl

private def rationalTransport (X : TopCat.{0}) {p q : ℕ} (h : p=q) (a : rationalCohomology X p) :
    rationalCohomology X q := h ▸ a

private theorem rationalChernSquarePower_index (X : TopCat.{0}) (a : rationalCohomology X 2)
    {i j : ℕ} (h : i=j) :
    (congrArg (4*·) h) ▸ rationalChernSquarePower X a i = rationalChernSquarePower X a j := by
  subst j
  rfl

private theorem rationalEvenPower_index (X : TopCat.{0}) (a : rationalCohomology X 2)
    {i j : ℕ} (h : i=j) :
    (congrArg (2*·) h) ▸ rationalEvenPower X a i = rationalEvenPower X a j := by
  subst j
  rfl

theorem rationalChernSquarePower_cup (X : TopCat.{0}) (a : rationalCohomology X 2) {i j k : ℕ}
    (h : i+j=k) :
    rationalCupProduct X (4*i) (4*j) (4*k) (by omega)
      (rationalChernSquarePower X a i) (rationalChernSquarePower X a j) = rationalChernSquarePower X a k := by
  let h₁ : 2*(2*i)=4*i := by omega
  let h₂ : 2*(2*j)=4*j := by omega
  let h₃ : 2*(2*i+2*j)=4*k := by omega
  have hcup : rationalCupProduct X (2*(2*i)) (2*(2*j)) (2*(2*i+2*j)) (by omega)
      (rationalEvenPower X a (2*i)) (rationalEvenPower X a (2*j)) = rationalEvenPower X a (2*i+2*j) := by
    apply rationalEvenClass_injective X (2*i+2*j)
    rw [rationalEvenClass_mul,rationalEvenClass_power,rationalEvenClass_power,rationalEvenClass_power,pow_add]
  have hc : h₃ ▸ rationalEvenPower X a (2*i+2*j)=rationalChernSquarePower X a k := by
    let h₄ : 2*i+2*j=2*k := by omega
    let h₅ : 2*(2*k)=4*k := by omega
    exact (rationalCast_comp X (congrArg (2*·) h₄) h₅ _).trans
      (congrArg (fun u : rationalCohomology X (2*(2*k)) => h₅ ▸ u) (rationalEvenPower_index X a h₄))
  exact (rationalCupProduct_cast X _ _ h₁ h₂ h₃ _ _).symm.trans
    ((congrArg (fun x => h₃ ▸ x) hcup).trans hc)

theorem rationalChernSquarePower_scaled_power (X : TopCat.{0}) (a : rationalCohomology X 2)
    (j m : ℕ) (b : ℚ) :
    (show m*(4*j)=4*(m*j) from by ring) ▸ rationalCohomologyPower X (4*j)
      (b • rationalChernSquarePower X a j) m = b^m • rationalChernSquarePower X a (m*j) := by
  induction m with
  | zero =>
    let h₀ : 0*j=0 := Nat.zero_mul j
    let h₁ : 0*(4*j)=0 := Nat.zero_mul _
    let h₂ : 0=4*(0*j) := (congrArg (4*·) h₀).symm
    let U := rationalCohomologyUnit X
    let V := rationalCohomologyPower X (4*j) (b • rationalChernSquarePower X a j) 0
    let G : rationalCohomology X 0 → rationalCohomology X (4*(0*j)) :=
      rationalTransport X h₂
    change (h₁.trans h₂) ▸ V =
      b^0 • rationalChernSquarePower X a (0*j)
    rw [pow_zero,one_smul]
    calc
      _ = G (rationalTransport X h₁ V) := rationalCast_comp X h₁ h₂ V
      _ = G U := congrArg G (rationalCohomologyPower_zero X (4*j) (b • rationalChernSquarePower X a j))
      _ = G (rationalTransport X h₂.symm (rationalChernSquarePower X a (0*j))) :=
        congrArg G (rationalChernSquarePower_index X a h₀).symm
      _ = _ := transport_symm_cancel (B:=rationalCohomology X) h₂ (rationalChernSquarePower X a (0*j))
  | succ m ih =>
    have hdeg : (m+1)*(4*j)=4*((m+1)*j) := by ring
    have hnew : 4*(m*j)+4*j=4*((m+1)*j) := by ring
    rw [rationalCohomologyPower,rationalCupProduct_cast X _ hnew
      (show m*(4*j)=4*(m*j) from by ring) rfl hdeg,ih,
      rationalCupProduct_smul_left,rationalCupProduct_smul_right,smul_smul,←pow_succ,
      rationalChernSquarePower_cup X a (Nat.succ_mul m j).symm]

private def pontryaginMonomialWeight {n : ℕ} (d : Fin n →₀ ℕ) (l : List (Fin n)) : ℕ :=
  (l.map fun i => d i*(i.val+1)).sum

private theorem characteristicMonomialDegree_four {n : ℕ} (d : Fin n →₀ ℕ) (l : List (Fin n)) :
    characteristicMonomialDegree d l = 4*pontryaginMonomialWeight d l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    change d i*(4*(i.val+1))+characteristicMonomialDegree d l = 4*(d i*(i.val+1)+pontryaginMonomialWeight d l)
    rw [ih]
    ring

private theorem characteristicCupMonomial_specialize (X : TopCat.{0}) (a : rationalCohomology X 2)
    {n : ℕ} (b : Fin n → ℚ) (d : Fin n →₀ ℕ) (l : List (Fin n)) :
    (characteristicMonomialDegree_four d l) ▸
      characteristicCupMonomial X (fun i => b i • rationalChernSquarePower X a (i.val+1)) d l =
      (l.map fun i => b i ^ d i).prod • rationalChernSquarePower X a (pontryaginMonomialWeight d l) := by
  induction l with
  | nil =>
    rw [List.map_nil,List.prod_nil,one_smul]
    rfl
  | cons i l ih =>
    have hs : 4*(d i*(i.val+1))+4*pontryaginMonomialWeight d l=4*pontryaginMonomialWeight d (i::l) := by
      change 4*(d i*(i.val+1))+4*pontryaginMonomialWeight d l=4*(d i*(i.val+1)+pontryaginMonomialWeight d l)
      ring
    let x := rationalCohomologyPower X (4*(i.val+1)) (b i • rationalChernSquarePower X a (i.val+1)) (d i)
    let y := characteristicCupMonomial X (fun i => b i • rationalChernSquarePower X a (i.val+1)) d l
    let hx : d i*(4*(i.val+1))=4*(d i*(i.val+1)) := by ring
    let hy := characteristicMonomialDegree_four d l
    let h₀ : d i*(4*(i.val+1))+characteristicMonomialDegree d l=characteristicMonomialDegree d (i::l) := rfl
    have hc := rationalCupProduct_cast X h₀ hs hx hy (characteristicMonomialDegree_four d (i::l)) x y
    change (characteristicMonomialDegree_four d (i::l)) ▸
      (rationalCupProduct X _ _ (characteristicMonomialDegree d (i::l)) h₀ x y)=_
    rw [hc]
    unfold x y hx hy
    rw [rationalChernSquarePower_scaled_power,ih,rationalCupProduct_smul_left,rationalCupProduct_smul_right,
      smul_smul,rationalChernSquarePower_cup X a (show d i*(i.val+1)+pontryaginMonomialWeight d l=
        pontryaginMonomialWeight d (i::l) from rfl)]
    rfl

theorem characteristicClassOfPolynomial_specialize (X : TopCat.{0}) (a : rationalCohomology X 2)
    (n k : ℕ) (P : MvPolynomial (Fin n) ℚ) (hP : P.IsWeightedHomogeneous (fun i : Fin n => i.val+1) k)
    (b : Fin n → ℚ) :
    let p : ∀ i : Fin n, rationalCohomology X (4*(i.val+1)) :=
      fun i => b i • rationalChernSquarePower X a (i.val+1)
    characteristicClassOfPolynomial X n k P hP p =
      MvPolynomial.aeval b P • rationalChernSquarePower X a k := by
  have heval : MvPolynomial.aeval b P = ∑ d : P.support, P.coeff d.1 * (∏ i, b i ^ d.val i) := by
    conv_lhs => rw [P.as_sum]
    simp only [map_sum,MvPolynomial.aeval_monomial,Algebra.algebraMap_self,RingHom.id_apply,
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
    exact (Finset.sum_attach _ _).symm
  unfold characteristicClassOfPolynomial
  rw [heval,Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro d _
  let l := List.finRange n
  let m := characteristicCupMonomial X (fun i => b i • rationalChernSquarePower X a (i.val+1)) d.val l
  have hdeg : characteristicMonomialDegree d.val l=4*k :=
    (characteristicMonomialDegree_finRange n d.val).trans (congrArg (4*·) (hP (MvPolynomial.mem_support_iff.mp d.property)))
  have hweight : pontryaginMonomialWeight d.val l=k := by
    have h := characteristicMonomialDegree_four d.val l
    omega
  have hm : hdeg ▸ m = (∏ i, b i ^ d.val i) • rationalChernSquarePower X a k := by
    let t := congrArg (4*·) hweight
    calc
      _ = t ▸ (characteristicMonomialDegree_four d.val l) ▸ m := (rationalCast_comp X _ _ m)
      _ = t ▸ ((l.map fun i => b i ^ d.val i).prod • rationalChernSquarePower X a (pontryaginMonomialWeight d.val l)) :=
        congrArg (fun u => t ▸ u) (characteristicCupMonomial_specialize X a b d.val l)
      _ = _ := by
        rw [rationalCast_smul,rationalChernSquarePower_index X a hweight]
        unfold l
        rw [←List.ofFn_eq_map,Fin.prod_ofFn]
  change P.coeff d.val • (hdeg ▸ m) = _
  rw [hm,smul_smul]

theorem hirzebruchClass_projective_specialization (X : TopCat.{0}) (a : rationalCohomology X 2) (k : ℕ) :
    hirzebruchClassFromPontryagin X k k
      (fun i => (Nat.choose (2*k+1) (i.val+1) : ℚ) • rationalChernSquarePower X a (i.val+1)) =
      rationalChernSquarePower X a k := by
  unfold hirzebruchClassFromPontryagin
  rw [characteristicClassOfPolynomial_specialize,hirzebruchLPolynomial_projective_small_coefficient,one_smul]

end Novikov
