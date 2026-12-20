module

public import Novikov.PathTests
public import Novikov.Curvature.ExteriorBound

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace BigOperators

namespace Novikov.PathCalculus

open Novikov.Gr

def coordinateVector (I : Finset ℤ) (c : ℤ → ℝ) : EuclideanSpace ℝ (Fin I.card) :=
  WithLp.toLp 2 fun a : Fin I.card => c (I.orderEmbOfFin rfl a)

def coordinateBasis (I : Finset ℤ) (i : ℤ) : EuclideanSpace ℝ (Fin I.card) :=
  if h : i ∈ I then EuclideanSpace.single ((I.orderIsoOfFin rfl).symm ⟨i,h⟩) 1 else 0

private theorem coordinate_inner (I : Finset ℤ) (c : ℤ → ℝ) (i : ℤ) (hi : i ∈ I) :
    ⟪coordinateVector I c, coordinateBasis I i⟫ = c i := by
  unfold coordinateBasis coordinateVector
  rw [dite_eq_left hi, EuclideanSpace.inner_single_right]
  simp
  change c (((I.orderIsoOfFin rfl) ((I.orderIsoOfFin rfl).symm ⟨i,hi⟩)).val) = c i
  rw [(I.orderIsoOfFin rfl).apply_symm_apply]

private theorem coordinateBasis_eq (I : Finset ℤ) (a : Fin I.card) :
    coordinateBasis I (I.orderEmbOfFin rfl a) = EuclideanSpace.single a 1 := by
  unfold coordinateBasis
  rw [dite_eq_left (I.orderEmbOfFin_mem rfl a)]
  congr 1
  exact (I.orderIsoOfFin rfl).symm_apply_apply a

private theorem norm_coordinateBasis (I : Finset ℤ) (i : ℤ) (hi : i ∈ I) :
    ‖coordinateBasis I i‖ = 1 := by
  unfold coordinateBasis
  rw [dite_eq_left hi]
  simp

private theorem norm_coordinateVector (I : Finset ℤ) (c : ℤ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ i ∈ I, |c i| ≤ C) : ‖coordinateVector I c‖ ≤ C * √(I.card : ℝ) := by
  rw [EuclideanSpace.norm_eq]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  calc
    ∑ i, ‖coordinateVector I c i‖ ^ 2 ≤ ∑ _ : Fin I.card, C^2 := by
      apply Finset.sum_le_sum
      intro i _
      have hi := h (I.orderEmbOfFin rfl i) (I.orderEmbOfFin_mem rfl i)
      exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [coordinateVector,Real.norm_eq_abs] using hi) _
    _ = (C * √(I.card : ℝ)) ^ 2 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      ring

private theorem list_prod_le_pow_const {S : Type*} (l : List S) (f : S → ℝ) (D : ℝ) (hD : 0 ≤ D)
    (hf : ∀ s ∈ l, 0 ≤ f s ∧ f s ≤ D) : (l.map f).prod ≤ D ^ l.length := by
  induction l with
  | nil => simp
  | cons s l ih =>
    have h := hf s (List.mem_cons_self ..)
    simp only [List.map_cons,List.prod_cons,List.length_cons,pow_succ']
    exact mul_le_mul h.2 (ih (fun t ht => hf t (List.mem_cons_of_mem _ ht)))
      (List.prod_nonneg fun x hx => by obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx; exact (hf t (List.mem_cons_of_mem _ ht)).1) hD

private theorem list_prod_local_congr {S : Type*} (l : List S) (f g : S → Gr ℝ) (I : Finset ℤ)
    (h : ∀ s ∈ l, ∀ J ⊆ I, f s J = g s J) : (l.map f).prod I = (l.map g).prod I := by
  induction l generalizing I with
  | nil => rfl
  | cons s l ih =>
    simp only [List.map_cons,List.prod_cons]
    exact Gr.mul_congr (fun J hJ => h s (List.mem_cons_self ..) J hJ)
      (fun J hJ => ih J (fun t ht K hK => h t (List.mem_cons_of_mem _ ht) K (hK.trans hJ)))

private theorem coordinate_oneForm_congr (I : Finset ℤ) (c : ℤ → ℝ) (J : Finset ℤ) (hJ : J ⊆ I) :
    Gr.oneForm c J = vf (coordinateBasis I) (coordinateVector I c) J := by
  unfold vf
  by_cases h : J.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h
    simp [coordinate_inner I c i (hJ (Finset.mem_singleton_self _))]
  · rw [Gr.oneForm_of_card_ne _ h, Gr.oneForm_of_card_ne _ h]

def alternatingEntry (M : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ := if i < j then M i j else if j < i then -M j i else 0

private theorem alternatingEntry_abs (M : ℤ → ℤ → ℝ) (I : Finset ℤ) (C : ℝ) (hC : 0 ≤ C)
    (hM : ∀ i ∈ I, ∀ j ∈ I, i<j → |M i j| ≤ C) (i j : ℤ) (hi : i ∈ I) (hj : j ∈ I) :
    |alternatingEntry M i j| ≤ C := by
  unfold alternatingEntry
  split_ifs with h h'
  · exact hM i hi j hj h
  · rw [abs_neg]; exact hM j hj i hi h'
  · simpa using hC

private theorem coordinate_twoForm_decomp (I : Finset ℤ) (M : ℤ → ℤ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hM : ∀ i ∈ I, ∀ j ∈ I, i<j → |M i j| ≤ C) :
    ∃ u e : Fin I.card → EuclideanSpace ℝ (Fin I.card),
      (∀ i ∈ I, ∀ j ∈ I, i < j → M i j = ∑ p,
        (⟪u p, coordinateBasis I i⟫ * ⟪e p, coordinateBasis I j⟫ -
          ⟪u p, coordinateBasis I j⟫ * ⟪e p, coordinateBasis I i⟫)) ∧
      ∑ p, ‖u p‖ * ‖e p‖ ≤ C * √(I.card : ℝ) * I.card := by
  let ord := I.orderEmbOfFin rfl
  let u : Fin I.card → EuclideanSpace ℝ (Fin I.card) := fun p => coordinateVector I (fun i => alternatingEntry M i (ord p) / 2)
  let e : Fin I.card → EuclideanSpace ℝ (Fin I.card) := fun p => EuclideanSpace.single p 1
  refine ⟨u,e,?_,?_⟩
  · intro i hi j hj hij
    have hi' : ∃ a, ord a = i := by
      refine ⟨(I.orderIsoOfFin rfl).symm ⟨i,hi⟩,?_⟩
      change ((I.orderIsoOfFin rfl) ((I.orderIsoOfFin rfl).symm ⟨i,hi⟩)).val = i
      simp
    have hj' : ∃ a, ord a = j := by
      refine ⟨(I.orderIsoOfFin rfl).symm ⟨j,hj⟩,?_⟩
      change ((I.orderIsoOfFin rfl) ((I.orderIsoOfFin rfl).symm ⟨j,hj⟩)).val = j
      simp
    obtain ⟨a,rfl⟩ := hi'
    obtain ⟨b,rfl⟩ := hj'
    simp only [u,e,coordinate_inner I _ _ hi,coordinate_inner I _ _ hj]
    rw [show coordinateBasis I (ord a) = EuclideanSpace.single a 1 from coordinateBasis_eq I a,
      show coordinateBasis I (ord b) = EuclideanSpace.single b 1 from coordinateBasis_eq I b]
    have hab : a < b := ord.lt_iff_lt.mp hij
    simp [EuclideanSpace.inner_single_left, PiLp.single_apply, mul_ite, Finset.sum_sub_distrib,
      alternatingEntry,hab,not_lt_of_gt hab]
    ring

  · calc
      ∑ p, ‖u p‖ * ‖e p‖ ≤ ∑ _ : Fin I.card, C * √(I.card : ℝ) := by
        apply Finset.sum_le_sum
        intro p _
        have he : ‖e p‖ = 1 := by simp [e]
        rw [he,mul_one]
        apply norm_coordinateVector I _ C hC
        intro i hi
        rw [abs_div, abs_of_nonneg (by norm_num : (0:ℝ)≤2), div_le_iff₀ (by norm_num)]
        have h := alternatingEntry_abs M I C hC hM i (ord p) hi (I.orderEmbOfFin_mem rfl p)
        linarith
      _ = _ := by simp [mul_comm]

theorem mixed_form_coefficient_bound {σ τ : Type*} (ones : List σ) (twos : List τ) (I : Finset ℤ)
    (hI : I.card = ones.length + 2*twos.length) (C : ℝ) (hC : 1 ≤ C)
    (c : σ → ℤ → ℝ) (M : τ → ℤ → ℤ → ℝ)
    (hc : ∀ s ∈ ones, ∀ i ∈ I, |c s i| ≤ C)
    (hM : ∀ t ∈ twos, ∀ i ∈ I, ∀ j ∈ I, i<j → |M t i j| ≤ C) :
    |((ones.map fun s => Gr.oneForm (c s)).prod * (twos.map fun s => Gr.twoForm (M s)).prod) I| ≤
      C ^ I.card * (I.card : ℝ) ^ ((3/4 : ℝ) * I.card) := by
  let vectors := ones.map fun s => coordinateVector I (c s)
  have hv : vectors.length = ones.length := by simp [vectors]
  have hX : ∏ i ∈ I, ‖coordinateBasis I i‖ = 1 := Finset.prod_eq_one fun i hi => norm_coordinateBasis I i hi
  have haux := abs_prod_aux (coordinateBasis I) I M (fun _ => C * √(I.card : ℝ) * I.card) (k := I.card) twos
    (fun s hs => coordinate_twoForm_decomp I (M s) C (by linarith) (hM s hs)) vectors (by rw [hv,hI])
  have hrepl : ((ones.map fun s => Gr.oneForm (c s)).prod * (twos.map fun s => Gr.twoForm (M s)).prod) I =
      (((vectors.map (vf (coordinateBasis I))).prod) * (twos.map fun s => Gr.twoForm (M s)).prod) I := by
    apply Gr.mul_congr _ (fun _ _ => rfl)
    intro J hJ
    simp only [vectors, List.map_map, Function.comp_def]
    exact list_prod_local_congr ones _ _ J (fun s hs K hK => coordinate_oneForm_congr I (c s) K (hK.trans hJ))
  rw [hrepl]
  have hvb : (vectors.map norm).prod ≤ (C * √(I.card : ℝ)) ^ ones.length := by
    unfold vectors
    simp only [List.map_map,Function.comp_def]
    exact list_prod_le_pow_const ones _ _ (by positivity) (fun s hs => ⟨norm_nonneg _, norm_coordinateVector I (c s) C (by linarith) (hc s hs)⟩)
  have htb : (twos.map fun _ => C * √(I.card : ℝ) * I.card).prod = (C * √(I.card : ℝ) * I.card) ^ twos.length := by simp
  rw [hX, mul_one, htb] at haux
  calc
    _ ≤ (vectors.map norm).prod * (C * √(I.card : ℝ) * I.card) ^ twos.length := haux
    _ ≤ (C * √(I.card : ℝ)) ^ ones.length * (C * √(I.card : ℝ) * I.card) ^ twos.length := by gcongr
    _ = C ^ (ones.length + twos.length) * (√(I.card : ℝ)) ^ (ones.length + 3*twos.length) := by
      have hbase : C * √(I.card : ℝ) * I.card = C * (√(I.card : ℝ)) ^ 3 := by
        calc
          _ = C * √(I.card : ℝ) * (√(I.card : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
          _ = _ := by ring
      rw [hbase,pow_add,pow_add,mul_pow,mul_pow,pow_mul]
      ring
    _ ≤ _ := by
      have hn : ones.length + twos.length ≤ I.card := by omega
      apply mul_le_mul (pow_le_pow_right₀ hC hn) _ (by positivity) (by positivity)
      by_cases hz : I.card = 0
      · have h₁ : ones.length = 0 := by omega
        have h₂ : twos.length = 0 := by omega
        simp [hz,h₁,h₂]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg I.card)]
      have hk : (1:ℝ) ≤ I.card := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
      apply Real.rpow_le_rpow_of_exponent_le hk
      push_cast
      norm_num
      have hh : (I.card : ℝ) = (ones.length : ℝ) + 2 * (twos.length : ℝ) := by exact_mod_cast hI
      rw [hh]
      linarith [Nat.cast_nonneg (α := ℝ) ones.length]


end Novikov.PathCalculus
