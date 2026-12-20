module

public import NovikovDefinitions.HirzebruchClass

@[expose] public section

noncomputable section

open scoped BigOperators PowerSeries
open MvPolynomial

namespace Novikov

@[simp] theorem hirzebruchNumerator_constantCoeff : PowerSeries.constantCoeff hirzebruchNumerator = 1 := by
  simp [hirzebruchNumerator,PowerSeries.constantCoeff_mk]

@[simp] theorem hirzebruchDenominator_constantCoeff : PowerSeries.constantCoeff hirzebruchDenominator = 1 := by
  simp [hirzebruchDenominator,PowerSeries.constantCoeff_mk]

@[simp] theorem hirzebruchQSeries_constantCoeff : PowerSeries.constantCoeff hirzebruchQSeries = 1 := by
  simp [hirzebruchQSeries,PowerSeries.constantCoeff_inv]

theorem hirzebruchQSeries_mul_denominator : hirzebruchQSeries * hirzebruchDenominator = hirzebruchNumerator := by
  rw [hirzebruchQSeries,mul_assoc,PowerSeries.inv_mul_cancel _ (by simp),mul_one]

theorem hirzebruchQSeries_coeff_one : PowerSeries.coeff 1 hirzebruchQSeries = 1/3 := by
  have h := congrArg (PowerSeries.coeff 1) hirzebruchQSeries_mul_denominator
  rw [PowerSeries.coeff_one_mul,hirzebruchQSeries_constantCoeff,hirzebruchDenominator_constantCoeff] at h
  norm_num [hirzebruchNumerator,hirzebruchDenominator,PowerSeries.coeff_mk,Nat.factorial] at h
  linarith

@[simp] theorem hirzebruchRootFactor_constantCoeff {σ : Type*} (i : σ) :
    PowerSeries.constantCoeff (hirzebruchRootFactor i) = 1 := by
  simp [hirzebruchRootFactor,PowerSeries.constantCoeff_mk,PowerSeries.coeff_zero_eq_constantCoeff_apply]

@[simp] theorem hirzebruchRootFactor_coeff_one {σ : Type*} (i : σ) :
    PowerSeries.coeff 1 (hirzebruchRootFactor i) = C (1 / 3 : ℚ) * X i := by
  simp [hirzebruchRootFactor,PowerSeries.coeff_mk,hirzebruchQSeries_coeff_one]

lemma hirzebruchRootFactor_rename {σ τ : Type*} (f : σ → τ) (i : σ) :
    PowerSeries.map (MvPolynomial.rename f).toRingHom (hirzebruchRootFactor i) = hirzebruchRootFactor (f i) := by
  ext n
  simp [hirzebruchRootFactor,PowerSeries.coeff_map,PowerSeries.coeff_mk]

theorem hirzebruchRootPolynomial_symmetric (σ : Type*) [Fintype σ] (k : ℕ) :
    (hirzebruchRootPolynomial σ k).IsSymmetric := by
  intro e
  unfold hirzebruchRootPolynomial
  change (MvPolynomial.rename e).toRingHom (PowerSeries.coeff k (hirzebruchRootSeries σ)) = _
  rw [←PowerSeries.coeff_map]
  unfold hirzebruchRootSeries
  rw [map_prod]
  simp only [hirzebruchRootFactor_rename]
  congr 1
  exact Fintype.prod_equiv e (fun i => hirzebruchRootFactor (e i)) hirzebruchRootFactor (fun _ => rfl)

theorem hirzebruchLPolynomial_esymm (n k : ℕ) :
    MvPolynomial.aeval (fun i : Fin n => MvPolynomial.esymm (Fin n) ℚ (i+1)) (hirzebruchLPolynomial n k) =
      hirzebruchRootPolynomial (Fin n) k := by
  rw [←MvPolynomial.esymmAlgHom_apply]
  exact congrArg Subtype.val ((MvPolynomial.esymmAlgEquiv (Fin n) ℚ (Fintype.card_fin n)).apply_symm_apply _)

@[simp] theorem hirzebruchRootPolynomial_zero (σ : Type*) [Fintype σ] :
    hirzebruchRootPolynomial σ 0 = 1 := by
  simp [hirzebruchRootPolynomial,hirzebruchRootSeries,PowerSeries.coeff_zero_eq_constantCoeff_apply]

theorem hirzebruchLPolynomial_zero (n : ℕ) : hirzebruchLPolynomial n 0 = 1 := by
  unfold hirzebruchLPolynomial
  rw [←map_one (MvPolynomial.esymmAlgEquiv (Fin n) ℚ (Fintype.card_fin n)).symm]
  congr 1
  apply Subtype.ext
  exact hirzebruchRootPolynomial_zero _

lemma powerSeries_coeff_one_prod_of_constantCoeff_one {ι R : Type*} [CommRing R]
    (s : Finset ι) (f : ι → PowerSeries R) (h : ∀ i ∈ s, PowerSeries.constantCoeff (f i) = 1) :
    PowerSeries.coeff 1 (∏ i ∈ s, f i) = ∑ i ∈ s, PowerSeries.coeff 1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,PowerSeries.coeff_one_mul,h i (Finset.mem_insert_self _ _)]
    have hs : ∀ j ∈ s, PowerSeries.constantCoeff (f j) = 1 := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [map_prod,Finset.prod_eq_one hs,mul_one,mul_one,ih hs]

theorem hirzebruchRootPolynomial_one (σ : Type*) [Fintype σ] :
    hirzebruchRootPolynomial σ 1 = C (1/3 : ℚ) * esymm σ ℚ 1 := by
  rw [hirzebruchRootPolynomial,hirzebruchRootSeries,powerSeries_coeff_one_prod_of_constantCoeff_one _ _ (by simp),esymm_one,Finset.mul_sum]
  simp

theorem hirzebruchLPolynomial_one (n : ℕ) (hn : n ≠ 0) :
    hirzebruchLPolynomial n 1 = C (1/3 : ℚ) * X (⟨0,Nat.pos_of_ne_zero hn⟩ : Fin n) := by
  apply MvPolynomial.esymmAlgHom_injective ℚ (by simp : n ≤ Fintype.card (Fin n))
  apply Subtype.ext
  rw [MvPolynomial.esymmAlgHom_apply,MvPolynomial.esymmAlgHom_apply,hirzebruchLPolynomial_esymm,
    hirzebruchRootPolynomial_one,map_mul,MvPolynomial.aeval_C,MvPolynomial.aeval_X]
  rfl

theorem hirzebruchRootFactor_coeff_homogeneous {σ : Type*} (i : σ) (k : ℕ) :
    (PowerSeries.coeff k (hirzebruchRootFactor i)).IsHomogeneous k := by
  rw [hirzebruchRootFactor,PowerSeries.coeff_mk]
  exact isHomogeneous_C_mul_X_pow _ _ _

theorem hirzebruchRootPolynomial_homogeneous (σ : Type*) [Fintype σ] (k : ℕ) :
    (hirzebruchRootPolynomial σ k).IsHomogeneous k := by
  classical
  rw [hirzebruchRootPolynomial,hirzebruchRootSeries,PowerSeries.coeff_prod]
  apply IsHomogeneous.sum
  intro l hl
  rw [←(Finset.mem_finsuppAntidiag.mp hl).1]
  exact IsHomogeneous.prod _ _ _ (fun i _ => hirzebruchRootFactor_coeff_homogeneous i (l i))

lemma elementarySymmetric_homogeneous (σ : Type*) [Fintype σ] (k : ℕ) :
    (esymm σ ℚ k).IsHomogeneous k := by
  classical
  unfold esymm
  apply IsHomogeneous.sum
  intro s hs
  rw [←(Finset.mem_powersetCard.mp hs).2]
  simpa using IsHomogeneous.prod s (fun i => (X i : MvPolynomial σ ℚ)) (fun _ => 1)
    (fun i _ => isHomogeneous_X ℚ i)

lemma aeval_monomial_homogeneous_weight {σ τ : Type*} (w : σ → ℕ) (g : σ → MvPolynomial τ ℚ)
    (hg : ∀ i, (g i).IsHomogeneous (w i)) (d : σ →₀ ℕ) (r : ℚ) :
    (MvPolynomial.aeval g (monomial d r)).IsHomogeneous (Finsupp.weight w d) := by
  rw [aeval_monomial,algebraMap_eq]
  have hp := IsHomogeneous.prod d.support (fun i => g i ^ d i) (fun i => w i * d i)
    (fun i _ => (hg i).pow _)
  have h : ∑ i ∈ d.support, w i * d i = Finsupp.weight w d := by
    simp [Finsupp.weight_apply,Finsupp.sum,smul_eq_mul,mul_comm]
  rw [h] at hp
  exact hp.C_mul _

lemma aeval_weightedHomogeneousComponent {σ τ : Type*} (w : σ → ℕ) (g : σ → MvPolynomial τ ℚ)
    (hg : ∀ i, (g i).IsHomogeneous (w i)) (k : ℕ) (p : MvPolynomial σ ℚ) :
    MvPolynomial.aeval g (weightedHomogeneousComponent w k p) =
      homogeneousComponent k (MvPolynomial.aeval g p) := by
  let F : MvPolynomial σ ℚ →ₗ[ℚ] MvPolynomial τ ℚ := (MvPolynomial.aeval g).toLinearMap.comp (weightedHomogeneousComponent w k)
  let G : MvPolynomial σ ℚ →ₗ[ℚ] MvPolynomial τ ℚ := (homogeneousComponent k).comp (MvPolynomial.aeval g).toLinearMap
  have he : F = G := by
    apply MvPolynomial.linearMap_ext
    intro d
    apply LinearMap.ext
    intro r
    change MvPolynomial.aeval g (weightedHomogeneousComponent w k (monomial d r)) =
      homogeneousComponent k (MvPolynomial.aeval g (monomial d r))
    have h₁ := isWeightedHomogeneous_monomial w d r rfl
    have h₂ := aeval_monomial_homogeneous_weight w g hg d r
    rw [weightedHomogeneousComponent_of_mem h₁,homogeneousComponent_of_mem h₂]
    split_ifs <;> simp
  exact LinearMap.congr_fun he p

theorem hirzebruchLPolynomial_weightedHomogeneous (n k : ℕ) :
    (hirzebruchLPolynomial n k).IsWeightedHomogeneous (fun i : Fin n => i.val+1) k := by
  let g := fun i : Fin n => esymm (Fin n) ℚ (i+1)
  let w := fun i : Fin n => i.val+1
  let p := hirzebruchLPolynomial n k
  have hm : MvPolynomial.aeval g p = hirzebruchRootPolynomial (Fin n) k := hirzebruchLPolynomial_esymm n k
  have he := aeval_weightedHomogeneousComponent w g (fun i => elementarySymmetric_homogeneous (Fin n) (i.val+1)) k p
  rw [hm,homogeneousComponent_eq_self (hirzebruchRootPolynomial_homogeneous (Fin n) k),←hm] at he
  have hinj : weightedHomogeneousComponent w k p = p := by
    apply MvPolynomial.esymmAlgHom_injective ℚ (by simp : n ≤ Fintype.card (Fin n))
    apply Subtype.ext
    rw [MvPolynomial.esymmAlgHom_apply,MvPolynomial.esymmAlgHom_apply]
    exact he
  change p.IsWeightedHomogeneous w k
  rw [←hinj]
  exact weightedHomogeneousComponent_isWeightedHomogeneous k p

def polynomialDropLast (n : ℕ) : MvPolynomial (Fin (n+1)) ℚ →ₐ[ℚ] MvPolynomial (Fin n) ℚ :=
  MvPolynomial.aeval (Fin.lastCases 0 (fun i => X i))

@[simp] lemma polynomialDropLast_castSucc (n : ℕ) (i : Fin n) : polynomialDropLast n (X i.castSucc) = X i := by
  simp [polynomialDropLast]

@[simp] lemma polynomialDropLast_last (n : ℕ) : polynomialDropLast n (X (Fin.last n)) = 0 := by
  simp [polynomialDropLast]

lemma hirzebruchRootFactor_dropLast_castSucc (n : ℕ) (i : Fin n) :
    PowerSeries.map (polynomialDropLast n).toRingHom (hirzebruchRootFactor i.castSucc) = hirzebruchRootFactor i := by
  ext k
  simp [PowerSeries.coeff_map,hirzebruchRootFactor,PowerSeries.coeff_mk,polynomialDropLast]

lemma hirzebruchRootFactor_dropLast_last (n : ℕ) :
    PowerSeries.map (polynomialDropLast n).toRingHom (hirzebruchRootFactor (Fin.last n)) = 1 := by
  ext k
  rcases k with _|k
  · simp [PowerSeries.coeff_map,hirzebruchRootFactor,PowerSeries.coeff_mk,PowerSeries.coeff_zero_eq_constantCoeff_apply]
  · simp [PowerSeries.coeff_map,hirzebruchRootFactor,PowerSeries.coeff_mk,PowerSeries.coeff_one,polynomialDropLast]

theorem hirzebruchRootPolynomial_dropLast (n k : ℕ) :
    polynomialDropLast n (hirzebruchRootPolynomial (Fin (n+1)) k) = hirzebruchRootPolynomial (Fin n) k := by
  unfold hirzebruchRootPolynomial
  change (polynomialDropLast n).toRingHom (PowerSeries.coeff k (hirzebruchRootSeries (Fin (n+1)))) = _
  rw [←PowerSeries.coeff_map]
  unfold hirzebruchRootSeries
  rw [map_prod,Fin.prod_univ_castSucc]
  congr 1
  rw [show (∏ i : Fin n, PowerSeries.map (polynomialDropLast n).toRingHom (hirzebruchRootFactor i.castSucc)) =
      ∏ i : Fin n, hirzebruchRootFactor i from Finset.prod_congr rfl (fun i _ => hirzebruchRootFactor_dropLast_castSucc n i),
    hirzebruchRootFactor_dropLast_last,mul_one]

lemma multiset_esymm_cons_zero {R : Type*} [CommSemiring R] (s : Multiset R) (k : ℕ) :
    (0 ::ₘ s).esymm k = s.esymm k := by
  rcases k with _|k
  · simp
  · rw [Multiset.esymm,Multiset.esymm,Multiset.powersetCard_cons]
    simp [Multiset.map_map]

lemma polynomialDropLast_esymm (n k : ℕ) : polynomialDropLast n (esymm (Fin (n+1)) ℚ k) = esymm (Fin n) ℚ k := by
  classical
  rw [polynomialDropLast,aeval_esymm_eq_multiset_esymm,esymm_eq_multiset_esymm]
  have huniv : (Finset.univ : Finset (Fin (n+1))) = insert (Fin.last n) (Finset.univ.map Fin.castSuccEmb) := by
    ext i
    rcases Fin.lastCases (motive := fun i => i ∈ (Finset.univ : Finset (Fin (n+1))) ↔ i ∈ insert (Fin.last n) (Finset.univ.map Fin.castSuccEmb))
      (by simp) (fun i => by simp) i with h
    exact h
  have hn : Fin.last n ∉ (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb := by simp [Fin.castSucc_ne_last]
  rw [huniv,Finset.insert_val_of_notMem hn,Multiset.map_cons,Finset.map_val,Multiset.map_map]
  simp only [Fin.lastCases_last,Function.comp_def,Fin.castSuccEmb_apply,Fin.lastCases_castSucc]
  rw [multiset_esymm_cons_zero]

theorem hirzebruchLPolynomial_dropLast (n k : ℕ) :
    polynomialDropLast n (hirzebruchLPolynomial (n+1) k) = hirzebruchLPolynomial n k := by
  let F : MvPolynomial (Fin n) ℚ →ₐ[ℚ] MvPolynomial (Fin n) ℚ := MvPolynomial.aeval (fun i : Fin n => esymm (Fin n) ℚ (i+1))
  let G : MvPolynomial (Fin (n+1)) ℚ →ₐ[ℚ] MvPolynomial (Fin (n+1)) ℚ := MvPolynomial.aeval (fun i : Fin (n+1) => esymm (Fin (n+1)) ℚ (i+1))
  have he : F.comp (polynomialDropLast n) = (polynomialDropLast n).comp G := by
    apply MvPolynomial.algHom_ext
    intro i
    refine Fin.lastCases (motive := fun i => (F.comp (polynomialDropLast n)) (X i) = ((polynomialDropLast n).comp G) (X i)) ?_ ?_ i
    · change F (polynomialDropLast n (X (Fin.last n))) = polynomialDropLast n (G (X (Fin.last n)))
      rw [polynomialDropLast_last,map_zero,show G (X (Fin.last n)) = esymm (Fin (n+1)) ℚ (n+1) from by simp [G],polynomialDropLast_esymm,esymm_eq_multiset_esymm]
      exact (Multiset.esymm_of_card_lt (by simp)).symm
    · intro i
      change F (polynomialDropLast n (X i.castSucc)) = polynomialDropLast n (G (X i.castSucc))
      simp [F,G,polynomialDropLast_esymm]
  apply MvPolynomial.esymmAlgHom_injective ℚ (by simp : n ≤ Fintype.card (Fin n))
  apply Subtype.ext
  rw [MvPolynomial.esymmAlgHom_apply,MvPolynomial.esymmAlgHom_apply,hirzebruchLPolynomial_esymm]
  change (F.comp (polynomialDropLast n)) (hirzebruchLPolynomial (n+1) k) = _
  rw [he]
  change polynomialDropLast n (G (hirzebruchLPolynomial (n+1) k)) = _
  rw [show G (hirzebruchLPolynomial (n+1) k) = hirzebruchRootPolynomial (Fin (n+1)) k from hirzebruchLPolynomial_esymm (n+1) k,
    hirzebruchRootPolynomial_dropLast]

end Novikov
