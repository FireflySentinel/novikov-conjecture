module

public import Novikov.HirzebruchRiccati
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
public import Mathlib.Algebra.MvPolynomial.CommRing

@[expose] public section

noncomputable section

open scoped PowerSeries BigOperators
open MvPolynomial

namespace Novikov

def powerSeriesEuler {R : Type*} [CommRing R] (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.X * PowerSeries.derivative f

lemma powerSeriesEuler_coeff {R : Type*} [CommRing R] (f : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (powerSeriesEuler f) = n * PowerSeries.coeff n f := by
  cases n with
  | zero => simp [powerSeriesEuler]
  | succ n => rw [powerSeriesEuler,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative,mul_comm,Nat.cast_succ]

lemma powerSeriesEuler_mul {R : Type*} [CommRing R] (f g : PowerSeries R) :
    powerSeriesEuler (f*g) = powerSeriesEuler f * g + f * powerSeriesEuler g := by
  rw [powerSeriesEuler,Derivation.leibniz]
  simp only [smul_eq_mul,powerSeriesEuler]
  ring

lemma powerSeriesEuler_one {R : Type*} [CommRing R] :
    powerSeriesEuler (1 : PowerSeries R) = 0 := by
  simp [powerSeriesEuler]

def hirzebruchRootLogDerivative {σ : Type*} (i : σ) : PowerSeries (MvPolynomial σ ℚ) :=
  PowerSeries.rescale (X i) (PowerSeries.map C hirzebruchLogDerivative)

lemma hirzebruchRootFactor_eq_rescale {σ : Type*} (i : σ) :
    hirzebruchRootFactor i = PowerSeries.rescale (X i) (PowerSeries.map C hirzebruchQSeries) := by
  ext n
  simp [hirzebruchRootFactor,PowerSeries.coeff_rescale,PowerSeries.coeff_map,PowerSeries.coeff_mk,mul_comm]

lemma hirzebruchRootFactor_euler {σ : Type*} (i : σ) :
    powerSeriesEuler (hirzebruchRootFactor i) = hirzebruchRootFactor i * hirzebruchRootLogDerivative i := by
  have h : powerSeriesEuler hirzebruchQSeries = hirzebruchQSeries * hirzebruchLogDerivative := by
    rw [hirzebruchLogDerivative,powerSeriesEuler,show hirzebruchQSeries * (PowerSeries.X *
      PowerSeries.derivative hirzebruchQSeries * hirzebruchQSeries⁻¹) =
      (PowerSeries.X * PowerSeries.derivative hirzebruchQSeries) * (hirzebruchQSeries * hirzebruchQSeries⁻¹) by ring,
      PowerSeries.mul_inv_cancel _ (by simp),mul_one]
  rw [hirzebruchRootFactor_eq_rescale,hirzebruchRootLogDerivative,←map_mul,←map_mul,←h]
  ext n
  simp [powerSeriesEuler_coeff,PowerSeries.coeff_rescale,PowerSeries.coeff_map,mul_left_comm]

lemma powerSeriesEuler_prod_mul_sum {ι R : Type*} [CommRing R] (s : Finset ι)
    (f g : ι → PowerSeries R) (h : ∀ i ∈ s, powerSeriesEuler (f i) = f i * g i) :
    powerSeriesEuler (∏ i ∈ s, f i) = (∏ i ∈ s, f i) * ∑ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [powerSeriesEuler_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,powerSeriesEuler_mul,h i (Finset.mem_insert_self _ _),
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj))]
    ring

lemma hirzebruchRootSeries_euler (σ : Type*) [Fintype σ] :
    powerSeriesEuler (hirzebruchRootSeries σ) =
      hirzebruchRootSeries σ * ∑ i : σ, hirzebruchRootLogDerivative i :=
  powerSeriesEuler_prod_mul_sum _ _ _ (fun i _ => hirzebruchRootFactor_euler i)

lemma hirzebruchRootLogDerivative_sum_coeff (σ : Type*) [Fintype σ] (k : ℕ) :
    PowerSeries.coeff k (∑ i : σ, hirzebruchRootLogDerivative i) =
      C (PowerSeries.coeff k hirzebruchLogDerivative) * psum σ ℚ k := by
  rw [map_sum,psum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp [hirzebruchRootLogDerivative,PowerSeries.coeff_rescale,PowerSeries.coeff_map,mul_comm]

lemma hirzebruchRootPolynomial_recurrence (σ : Type*) [Fintype σ] (k : ℕ) :
    k * hirzebruchRootPolynomial σ k =
      ∑ a ∈ Finset.antidiagonal k, hirzebruchRootPolynomial σ a.1 *
        (C (PowerSeries.coeff a.2 hirzebruchLogDerivative) * psum σ ℚ a.2) := by
  have h := congrArg (PowerSeries.coeff k) (hirzebruchRootSeries_euler σ)
  rw [powerSeriesEuler_coeff,PowerSeries.coeff_mul] at h
  simp_rw [hirzebruchRootLogDerivative_sum_coeff] at h
  exact h

def hirzebruchPowerSumPolynomial (n k : ℕ) : MvPolynomial (Fin n) ℚ :=
  (MvPolynomial.esymmAlgEquiv (Fin n) ℚ (Fintype.card_fin n)).symm
    ⟨psum (Fin n) ℚ k,psum_isSymmetric (Fin n) ℚ k⟩

theorem hirzebruchPowerSumPolynomial_esymm (n k : ℕ) :
    MvPolynomial.aeval (fun i : Fin n => esymm (Fin n) ℚ (i+1)) (hirzebruchPowerSumPolynomial n k) =
      psum (Fin n) ℚ k := by
  rw [←MvPolynomial.esymmAlgHom_apply]
  exact congrArg Subtype.val ((MvPolynomial.esymmAlgEquiv (Fin n) ℚ (Fintype.card_fin n)).apply_symm_apply _)

lemma hirzebruchPowerSumPolynomial_weightedHomogeneous (n k : ℕ) :
    (hirzebruchPowerSumPolynomial n k).IsWeightedHomogeneous (fun i : Fin n => i.val+1) k := by
  let g := fun i : Fin n => esymm (Fin n) ℚ (i+1)
  let w := fun i : Fin n => i.val+1
  let p := hirzebruchPowerSumPolynomial n k
  have hh : (psum (Fin n) ℚ k).IsHomogeneous k := by
    unfold psum
    apply IsHomogeneous.sum
    intro i hi
    simpa using (isHomogeneous_X ℚ i).pow k
  have hm : MvPolynomial.aeval g p = psum (Fin n) ℚ k := hirzebruchPowerSumPolynomial_esymm n k
  have he := aeval_weightedHomogeneousComponent w g (fun i => elementarySymmetric_homogeneous (Fin n) (i.val+1)) k p
  rw [hm,homogeneousComponent_eq_self hh,←hm] at he
  have hinj : weightedHomogeneousComponent w k p = p := by
    apply MvPolynomial.esymmAlgHom_injective ℚ (by simp : n ≤ Fintype.card (Fin n))
    apply Subtype.ext
    rw [MvPolynomial.esymmAlgHom_apply,MvPolynomial.esymmAlgHom_apply]
    exact he
  change p.IsWeightedHomogeneous w k
  rw [←hinj]
  exact weightedHomogeneousComponent_isWeightedHomogeneous k p

theorem hirzebruchLPolynomial_recurrence (n k : ℕ) :
    k * hirzebruchLPolynomial n k =
      ∑ a ∈ Finset.antidiagonal k, hirzebruchLPolynomial n a.1 *
        (C (PowerSeries.coeff a.2 hirzebruchLogDerivative) * hirzebruchPowerSumPolynomial n a.2) := by
  apply MvPolynomial.esymmAlgHom_injective ℚ (by simp : n ≤ Fintype.card (Fin n))
  apply Subtype.ext
  rw [MvPolynomial.esymmAlgHom_apply,MvPolynomial.esymmAlgHom_apply,map_mul,map_natCast,map_sum]
  simp_rw [map_mul,MvPolynomial.aeval_C,hirzebruchLPolynomial_esymm,hirzebruchPowerSumPolynomial_esymm]
  exact hirzebruchRootPolynomial_recurrence _ _

def hirzebruchElementaryPolynomial (n k : ℕ) : MvPolynomial (Fin n) ℚ :=
  (MvPolynomial.esymmAlgEquiv (Fin n) ℚ (Fintype.card_fin n)).symm
    ⟨esymm (Fin n) ℚ k,esymm_isSymmetric (Fin n) ℚ k⟩

theorem hirzebruchElementaryPolynomial_esymm (n k : ℕ) :
    MvPolynomial.aeval (fun i : Fin n => esymm (Fin n) ℚ (i+1)) (hirzebruchElementaryPolynomial n k) =
      esymm (Fin n) ℚ k := by
  rw [←MvPolynomial.esymmAlgHom_apply]
  exact congrArg Subtype.val ((MvPolynomial.esymmAlgEquiv (Fin n) ℚ (Fintype.card_fin n)).apply_symm_apply _)

lemma hirzebruchElementaryPolynomial_X (n : ℕ) (i : Fin n) :
    hirzebruchElementaryPolynomial n (i.val+1) = X i := by
  apply MvPolynomial.esymmAlgHom_injective ℚ (by simp : n ≤ Fintype.card (Fin n))
  apply Subtype.ext
  rw [MvPolynomial.esymmAlgHom_apply,MvPolynomial.esymmAlgHom_apply,hirzebruchElementaryPolynomial_esymm,
    MvPolynomial.aeval_X]

lemma hirzebruchElementaryPolynomial_weightedHomogeneous (n k : ℕ) :
    (hirzebruchElementaryPolynomial n k).IsWeightedHomogeneous (fun i : Fin n => i.val+1) k := by
  let g := fun i : Fin n => esymm (Fin n) ℚ (i+1)
  let w := fun i : Fin n => i.val+1
  let p := hirzebruchElementaryPolynomial n k
  have hm : MvPolynomial.aeval g p = esymm (Fin n) ℚ k := hirzebruchElementaryPolynomial_esymm n k
  have he := aeval_weightedHomogeneousComponent w g (fun i => elementarySymmetric_homogeneous (Fin n) (i.val+1)) k p
  rw [hm,homogeneousComponent_eq_self (elementarySymmetric_homogeneous (Fin n) k),←hm] at he
  have hinj : weightedHomogeneousComponent w k p = p := by
    apply MvPolynomial.esymmAlgHom_injective ℚ (by simp : n ≤ Fintype.card (Fin n))
    apply Subtype.ext
    rw [MvPolynomial.esymmAlgHom_apply,MvPolynomial.esymmAlgHom_apply]
    exact he
  change p.IsWeightedHomogeneous w k
  rw [←hinj]
  exact weightedHomogeneousComponent_isWeightedHomogeneous k p

lemma positiveWeightedHomogeneous_coeff_zero {σ : Type*} (p : MvPolynomial σ ℚ) (w : σ → ℕ)
    (k : ℕ) (h : p.IsWeightedHomogeneous w k) (hk : 0<k) : p.coeff 0=0 := by
  by_contra he
  have h' := h he
  simp at h'
  omega

lemma mvPolynomial_coeff_linear_mul {σ : Type*} (p q : MvPolynomial σ ℚ) (i : σ) :
    (p*q).coeff (Finsupp.single i 1) = p.coeff 0 * q.coeff (Finsupp.single i 1) +
      p.coeff (Finsupp.single i 1) * q.coeff 0 := by
  classical
  rw [MvPolynomial.coeff_mul,Finsupp.antidiagonal_single,Finset.sum_map]
  simp [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range_succ]

lemma mvPolynomial_coeff_linear_mul_eq_zero {σ : Type*} (p q : MvPolynomial σ ℚ) (i : σ)
    (hp : p.coeff 0=0) (hq : q.coeff 0=0) : (p*q).coeff (Finsupp.single i 1) = 0 := by
  rw [mvPolynomial_coeff_linear_mul,hp,hq,zero_mul,mul_zero,add_zero]

lemma hirzebruchPowerSumPolynomial_newton (n k : ℕ) (hk : 0<k) :
    hirzebruchPowerSumPolynomial n k =
      (-1)^(k+1) * k * hirzebruchElementaryPolynomial n k -
      ∑ a ∈ (Finset.antidiagonal k).filter (fun a => a.1 ∈ Set.Ioo 0 k),
        (-1)^a.1 * hirzebruchElementaryPolynomial n a.1 * hirzebruchPowerSumPolynomial n a.2 := by
  apply MvPolynomial.esymmAlgHom_injective ℚ (by simp : n ≤ Fintype.card (Fin n))
  apply Subtype.ext
  rw [MvPolynomial.esymmAlgHom_apply,MvPolynomial.esymmAlgHom_apply,hirzebruchPowerSumPolynomial_esymm,map_sub,map_mul,map_mul,
    map_pow,map_neg,map_one,map_natCast,hirzebruchElementaryPolynomial_esymm,map_sum]
  simp_rw [map_mul,map_pow,map_neg,map_one,hirzebruchElementaryPolynomial_esymm,hirzebruchPowerSumPolynomial_esymm]
  exact psum_eq_mul_esymm_sub_sum (Fin n) ℚ k hk

lemma hirzebruchPowerSumPolynomial_linearCoeff (n : ℕ) (i : Fin n) :
    (hirzebruchPowerSumPolynomial n (i.val+1)).coeff (Finsupp.single i 1) =
      (-1 : ℚ)^(i.val+2) * (i.val+1) := by
  rw [hirzebruchPowerSumPolynomial_newton n (i.val+1) (by omega),MvPolynomial.coeff_sub]
  have hs : (∑ a ∈ (Finset.antidiagonal (i.val+1)).filter (fun a => a.1 ∈ Set.Ioo 0 (i.val+1)),
        (-1)^a.1 * hirzebruchElementaryPolynomial n a.1 * hirzebruchPowerSumPolynomial n a.2).coeff
        (Finsupp.single i 1) = 0 := by
    rw [MvPolynomial.coeff_sum]
    apply Finset.sum_eq_zero
    intro a ha
    have h₁ : 0 < a.1 := ((Finset.mem_filter.mp ha).2).1
    have h₂ : 0 < a.2 := by
      have h := Finset.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
      have h' := ((Finset.mem_filter.mp ha).2).2
      omega
    apply mvPolynomial_coeff_linear_mul_eq_zero
    · have h0 := positiveWeightedHomogeneous_coeff_zero _ _ _ (hirzebruchElementaryPolynomial_weightedHomogeneous n a.1) h₁
      rw [←MvPolynomial.constantCoeff_eq] at h0
      rw [←MvPolynomial.constantCoeff_eq,map_mul,h0,mul_zero]
    · exact positiveWeightedHomogeneous_coeff_zero _ _ _ (hirzebruchPowerSumPolynomial_weightedHomogeneous n a.2) h₂
  rw [hs,sub_zero,hirzebruchElementaryPolynomial_X]
  rw [show (-1 : MvPolynomial (Fin n) ℚ) ^ (i.val+1+1) * (↑(i.val+1) : MvPolynomial (Fin n) ℚ) =
    C ((-1 : ℚ)^(i.val+2) * (i.val+1)) by simp]
  rw [MvPolynomial.coeff_C_mul,MvPolynomial.coeff_X]
  simp

lemma hirzebruchLogDerivative_coeff_zero : PowerSeries.coeff 0 hirzebruchLogDerivative = 0 := by
  simp [hirzebruchLogDerivative,PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem hirzebruchLPolynomial_linearCoeff (n : ℕ) (i : Fin n) :
    (hirzebruchLPolynomial n (i.val+1)).coeff (Finsupp.single i 1) =
      (-1 : ℚ)^(i.val+2) * PowerSeries.coeff (i.val+1) hirzebruchLogDerivative := by
  let k := i.val+1
  have hk : 0 < k := by simp [k]
  have h := congrArg (fun p : MvPolynomial (Fin n) ℚ => p.coeff (Finsupp.single i 1)) (hirzebruchLPolynomial_recurrence n k)
  have hcast : (k : MvPolynomial (Fin n) ℚ) = C (k : ℚ) := by simp
  rw [hcast,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_sum] at h
  rw [Finset.sum_eq_single (0,k)] at h
  · simp only [hirzebruchLPolynomial_zero,one_mul,MvPolynomial.coeff_C_mul] at h
    rw [show (hirzebruchPowerSumPolynomial n k).coeff (Finsupp.single i 1) =
      (-1:ℚ)^(i.val+2) * (i.val+1) from hirzebruchPowerSumPolynomial_linearCoeff n i] at h
    have hne : (k : ℚ) ≠ 0 := by exact_mod_cast hk.ne'
    have hkc : (k:ℚ) = (i.val:ℚ)+1 := by simp [k]
    rw [←hkc] at h
    apply mul_left_cancel₀ hne
    rw [h]
    ring
  · intro a ha hne
    have hsum := Finset.mem_antidiagonal.mp ha
    by_cases hz : a.2=0
    · rw [hz,hirzebruchLogDerivative_coeff_zero,MvPolynomial.C_0,zero_mul,mul_zero]
      simp
    · have hp : 0<a.1 := by
        by_contra hneg
        have hzero : a.1=0 := by omega
        apply hne
        exact Prod.ext hzero (by omega)
      apply mvPolynomial_coeff_linear_mul_eq_zero
      · exact positiveWeightedHomogeneous_coeff_zero _ _ _ (hirzebruchLPolynomial_weightedHomogeneous n a.1) hp
      · rw [MvPolynomial.coeff_C_mul,positiveWeightedHomogeneous_coeff_zero _ _ _ (hirzebruchPowerSumPolynomial_weightedHomogeneous n a.2) (Nat.pos_of_ne_zero hz),mul_zero]
  · intro hn
    exact (hn (Finset.mem_antidiagonal.mpr (zero_add k))).elim

theorem hirzebruchLPolynomial_linearCoeff_ne_zero (n : ℕ) (i : Fin n) :
    (hirzebruchLPolynomial n (i.val+1)).coeff (Finsupp.single i 1) ≠ 0 := by
  rw [hirzebruchLPolynomial_linearCoeff]
  exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (hirzebruchLogDerivative_coeff_ne_zero _ (by omega))

theorem hirzebruchLPolynomial_support_linear_or_lower (n : ℕ) (i : Fin n) (d : Fin n →₀ ℕ)
    (hd : d ∈ (hirzebruchLPolynomial n (i.val+1)).support) :
    d = Finsupp.single i 1 ∨ ∀ j ∈ d.support, j.val < i.val := by
  by_cases h : ∀ j ∈ d.support, j.val < i.val
  · exact Or.inr h
  · left
    push Not at h
    obtain ⟨j,hj,hji⟩ := h
    let w := fun j : Fin n => j.val+1
    have hw : d.weight w = i.val+1 :=
      hirzebruchLPolynomial_weightedHomogeneous n (i.val+1) (MvPolynomial.mem_support_iff.mp hd)
    have hj' : d j ≠ 0 := Finsupp.mem_support_iff.mp hj
    have hsub := Finsupp.weight_sub_single_add (w := w) hj'
    rw [hw] at hsub
    change (d-Finsupp.single j 1).weight w + (j.val+1) = i.val+1 at hsub
    have h₁ : j=i := Fin.ext (by omega)
    have h₂ : (d-Finsupp.single j 1).weight w = 0 := by omega
    have he : d-Finsupp.single j 1 = 0 := by
      ext l
      by_contra hl
      have hh := Finsupp.le_weight_of_ne_zero' w (f := d-Finsupp.single j 1) hl
      rw [h₂] at hh
      change l.val+1 ≤ 0 at hh
      omega
    rw [←Finsupp.sub_add_single_one_cancel hj',he,zero_add,h₁]

end Novikov
