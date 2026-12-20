module

public import Novikov.PathTerminalDerivatives

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff BigOperators

def derivativeFactorPower (x : DerivativeFactor) : ℕ := if x.1=[] then 0 else x.1.length+1

def derivativeFactorPowerSum (q : List DerivativeFactor) : ℕ := (q.map derivativeFactorPower).sum

theorem derivativeFactorPower_le (x : DerivativeFactor) : derivativeFactorPower x  ≤  2*x.1.length := by
  unfold derivativeFactorPower
  split_ifs with h
  · simp
  · have : 0 < x.1.length := List.length_pos_iff.mpr h
    omega

theorem derivativeFactorPowerSum_le (q : List DerivativeFactor) : derivativeFactorPowerSum q  ≤  2*totalDerivativeOrders q := by
  induction q with
  | nil => simp [derivativeFactorPowerSum,totalDerivativeOrders]
  | cons a q ih =>
    have h := derivativeFactorPower_le a
    simp only [derivativeFactorPowerSum,totalDerivativeOrders,List.map_cons,List.sum_cons] at *
    omega

theorem localDerivs_degree {k : ℤ} {f : LocalForm} (hf : ∀ v, FormDegree k (f v)) (l : List ℤ) (v : ℤ→ℝ) :
    FormDegree k (localDerivs l f v) := by
  intro I hI
  rw [localDerivs_coeff,show (fun w=>f w I)=fun _=>0 from funext fun w=>hf w I hI,formCoordinateDerivs_zero]

theorem derivativeTags_order_le (l : List ℤ) (fs : List LocalForm) (q : List DerivativeFactor)
    (hq : q∈derivativeTags l fs) : ∀ x∈q, x.1.length  ≤  l.length := by
  rw [← derivativeTags_totalOrders l fs q hq]
  intro x hx
  unfold totalDerivativeOrders
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨x,hx,rfl⟩)

theorem rescale_derivative_factors (L : List (ℕ×LocalForm)) (q : List DerivativeFactor)
    (hmatch : q.map Prod.snd = L.map Prod.snd) (v : ℤ→ℝ) (D N : ℝ) (hD : 1 ≤ D) (hN : 1 ≤ N)
    (hgrade : ∀ x∈L, x.1 ≤ 2 ∧ ∀ w, FormDegree x.1 (x.2 w))
    (hb : ∀ x∈q, ∀ I, |localDerivs x.1 x.2 v I| ≤ D*N^derivativeFactorPower x) :
    ∃ L' : List (ℕ×Gr ℝ), L'.map Prod.fst = L.map Prod.fst ∧
      (∀ x∈L', x.1 ≤ 2 ∧ FormDegree x.1 x.2 ∧ ∀ I, |x.2 I| ≤ D) ∧
      (q.map fun x=>localDerivs x.1 x.2 v).prod = N^derivativeFactorPowerSum q • (L'.map Prod.snd).prod := by
  induction L generalizing q with
  | nil =>
    have h : q=[] := List.map_eq_nil_iff.mp hmatch
    subst q
    exact ⟨[],rfl,by simp,by simp [derivativeFactorPowerSum]⟩
  | cons a L ih =>
    cases q with
    | nil => simp at hmatch
    | cons x q =>
      simp only [List.map_cons,List.cons.injEq] at hmatch
      obtain ⟨L',hfst,hgrad,hprod⟩ := ih q hmatch.2 (fun a ha=>hgrade a (by simp [ha])) (fun x hx=>hb x (by simp [hx]))
      let c := N^derivativeFactorPower x
      let F := c⁻¹ • localDerivs x.1 x.2 v
      have hc : 0 < c := by unfold c; positivity
      have hcoeff : ∀ I, |F I| ≤ D := by
        intro I
        have H := hb x (by simp) I
        change |localDerivs x.1 x.2 v I| ≤ D*c at H
        rw [show F I=c⁻¹*localDerivs x.1 x.2 v I by simp [F,Gr.smul_apply,smul_eq_mul],abs_mul,abs_inv,abs_of_nonneg hc.le]
        calc
          _  ≤  c⁻¹*(D*c) := mul_le_mul_of_nonneg_left H (by positivity)
          _ = D := by field_simp
      have hdegree : FormDegree a.1 F := by
        apply FormDegree.smul
        rw [hmatch.1]
        exact localDerivs_degree ((hgrade a (by simp)).2) _ _
      refine ⟨(a.1,F)::L',by simp [hfst],?_,?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact ⟨(hgrade a (by simp)).1,hdegree,hcoeff⟩
        · exact hgrad y hy
      · simp only [List.map_cons,List.prod_cons,hprod,derivativeFactorPowerSum,List.sum_cons,pow_add]
        have he : localDerivs x.1 x.2 v = c • F := by
          unfold F
          rw [smul_smul,mul_inv_cancel₀ hc.ne',one_smul]
        rw [he,smul_mul_smul_comm]

theorem derivative_factors_product_bound (L : List (ℕ×LocalForm)) (q : List DerivativeFactor)
    (hmatch : q.map Prod.snd = L.map Prod.snd) (v : ℤ→ℝ) (D N : ℝ) (hD : 1 ≤ D) (hN : 1 ≤ N)
    (hgrade : ∀ x∈L, x.1 ≤ 2 ∧ ∀ w, FormDegree x.1 (x.2 w))
    (hb : ∀ x∈q, ∀ I, |localDerivs x.1 x.2 v I| ≤ D*N^derivativeFactorPower x) (I : Finset ℤ) :
    let k := (L.map Prod.fst).sum
    |(q.map fun x=>localDerivs x.1 x.2 v).prod I|  ≤ 
      N^derivativeFactorPowerSum q * (D^(L.length+k)*(1+(k:ℝ))^((3/4:ℝ)*k)) := by
  obtain ⟨L',hf,h',he⟩ := rescale_derivative_factors L q hmatch v D N hD hN hgrade hb
  intro k
  have hlen : L'.length=L.length := by simpa using congrArg List.length hf
  have hsum : (L'.map Prod.fst).sum=k := congrArg List.sum hf
  rw [he,Gr.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ N^derivativeFactorPowerSum q)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hg0 (Q : List (ℕ×Gr ℝ)) (hQ : ∀ x∈Q, x.1 ≤ 2 ∧ FormDegree x.1 x.2 ∧ ∀ I, |x.2 I| ≤ D) :
      FormDegree ((Q.map Prod.fst).sum:ℕ) (Q.map Prod.snd).prod := by
    induction Q with
    | nil => simpa [Gr.one_eq_scalar] using FormDegree.scalar 1
    | cons x L ih =>
      simp only [List.map_cons,List.sum_cons,List.prod_cons,Nat.cast_add]
      exact ((hQ x (by simp)).2.1).mul (ih (fun y hy=>hQ y (by simp [hy])))
  have hg := hg0 L' h'
  rw [hsum] at hg
  by_cases hI : I.card=k
  · have H := actualCoefficientProduct_bound L' I D hD h'
    rw [hlen,hI] at H
    exact H.trans (by gcongr; linarith)
  · rw [hg I (by exact_mod_cast hI),abs_zero]; positivity

end Novikov.PathCalculus
