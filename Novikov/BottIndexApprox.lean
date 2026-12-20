module

public import Novikov.BottIndex
public import Novikov.WittHomotopy

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator unitInterval
open Matrix Bost

namespace Novikov.BottIndex


abbrev Laurent (A : Type*) [NormedRing A] := Ell1 (Multiplicative ℤ) A

variable {A : Type*} [NormedRing A]

def coeff (a : Laurent A) (k : ℤ) : A := a (Multiplicative.ofAdd k)

def radius (a : Laurent A) (r : ℕ) : Prop :=
  ∀ k : ℤ, k < -(r : ℤ) ∨ (r : ℤ) < k → coeff a k = 0

def finite (n : ℕ) (a : Laurent A) : Matrix (Fin n) (Fin n) A :=
  fun i j => coeff a ((i.val : ℤ) - (j.val : ℤ))

theorem norm_le_of_row_sum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix ι κ A) {C : ℝ} (hC : 0 ≤ C) (h : ∀ i, ∑ j, ‖M i j‖ ≤ C) : ‖M‖ ≤ C := by
  rw [Matrix.linfty_opNorm_def]
  have hb : (Finset.univ.sup fun i : ι => ∑ j : κ, ‖M i j‖₊) ≤ C.toNNReal := by
    apply Finset.sup_le
    intro i _
    exact NNReal.coe_le_coe.mp (by simpa [Real.coe_toNNReal _ hC, NNReal.coe_sum] using h i)
  exact (NNReal.coe_le_coe.mpr hb).trans_eq (Real.coe_toNNReal _ hC)

theorem row_sum_le {ι κ : Type*} [Fintype ι] [Fintype κ] (M : Matrix ι κ A) (i : ι) :
    ∑ j, ‖M i j‖ ≤ ‖M‖ := by
  rw [Matrix.linfty_opNorm_def]
  have h := NNReal.coe_le_coe.mpr (Finset.le_sup (f := fun i => ∑ j, ‖M i j‖₊)
    (Finset.mem_univ i))
  simpa only [NNReal.coe_sum, coe_nnnorm] using h

theorem norm_finite_le (n : ℕ) (a : Laurent A) : ‖finite n a‖ ≤ ‖a‖ := by
  apply norm_le_of_row_sum _ (norm_nonneg _)
  intro i
  let f (j : Fin n) : Multiplicative ℤ := Multiplicative.ofAdd ((i.val : ℤ) - j.val)
  have hf : Function.Injective f := by
    intro j k e
    apply Fin.ext
    have he : (i.val : ℤ) - j.val = (i.val : ℤ) - k.val := e
    omega
  calc
    ∑ j : Fin n, ‖finite n a i j‖ = ∑ g ∈ Finset.univ.image f, ‖a g‖ := by
      rw [Finset.sum_image (fun _ _ _ _ e => hf e)]
      rfl
    _ ≤ ‖a‖ := a.sum_norm_le _

theorem finite_add (n : ℕ) (a b : Laurent A) : finite n (a+b) = finite n a + finite n b := rfl

theorem finite_sub (n : ℕ) (a b : Laurent A) : finite n (a-b) = finite n a - finite n b := rfl

theorem finite_one (n : ℕ) : finite n (1 : Laurent A) = 1 := by
  ext i j
  change coeff (1 : Laurent A) ((i.val : ℤ)-j.val) = _
  rw [coeff, Ell1.one_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst j; simp
  · have h : Multiplicative.ofAdd ((i.val : ℤ) - j.val) ≠ 1 := by
      intro e; apply hij; apply Fin.ext
      have hh : (i.val : ℤ)-j.val = 0 := e
      omega
    rw [ite_eq_right h, ite_eq_right hij]

def separated {n : ℕ} (r : ℕ) (M : Matrix (Fin n) (Fin n) A) : Prop :=
  ∀ i j, M i j ≠ 0 →
    (i.val < r ∧ j.val < r) ∨ (n ≤ i.val + r ∧ n ≤ j.val + r)

def band {n : ℕ} (r : ℕ) (M : Matrix (Fin n) (Fin n) A) : Prop :=
  ∀ i j, M i j ≠ 0 → i.val ≤ j.val + r ∧ j.val ≤ i.val + r

theorem band_finite {a : Laurent A} {r : ℕ} (ha : radius a r) (n : ℕ) : band r (finite n a) := by
  intro i j hij
  constructor <;> by_contra hc <;> apply hij <;> apply ha <;> omega

theorem separated_mono {n r s : ℕ} {M : Matrix (Fin n) (Fin n) A}
    (h : separated r M) (hrs : r ≤ s) : separated s M := by
  intro i j hij
  rcases h i j hij with h' | h'
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩

theorem separated_band {n r : ℕ} {M : Matrix (Fin n) (Fin n) A}
    (h : separated r M) : band r M := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  rcases h i j hij with h'|h' <;> constructor <;> omega

theorem separated_add {n r : ℕ} {M N : Matrix (Fin n) (Fin n) A}
    (hM : separated r M) (hN : separated r N) : separated r (M + N) := by
  intro i j h
  by_cases hz : M i j = 0
  · exact hN i j (by simpa [hz] using h)
  · exact hM i j hz

theorem separated_neg {n r : ℕ} {M : Matrix (Fin n) (Fin n) A}
    (hM : separated r M) : separated r (-M) := by
  intro i j h
  exact hM i j (by simpa using h)

theorem separated_mul_band {n r s : ℕ} {M N : Matrix (Fin n) (Fin n) A}
    (hM : separated r M) (hN : band s N) : separated (r+s) (M*N) := by
  intro i j hij
  have hs : (∑ k : Fin n, M i k * N k j) ≠ 0 := by simpa [Matrix.mul_apply] using hij
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have hm : M i k ≠ 0 := fun e => hk (by simp [e])
  have hn : N k j ≠ 0 := fun e => hk (by simp [e])
  have hb := hN k j hn
  rcases hM i k hm with hh|hh
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩

theorem band_mul_separated {n r s : ℕ} {M N : Matrix (Fin n) (Fin n) A}
    (hM : band r M) (hN : separated s N) : separated (r+s) (M*N) := by
  intro i j hij
  have hs : (∑ k : Fin n, M i k * N k j) ≠ 0 := by simpa [Matrix.mul_apply] using hij
  obtain ⟨k, _, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hs
  have hm : M i k ≠ 0 := fun e => hk (by simp [e])
  have hn : N k j ≠ 0 := fun e => hk (by simp [e])
  have hb := hM i k hm
  rcases hN k j hn with hh|hh
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr ⟨by omega,by omega⟩

variable [CompleteSpace A]

def boundaryDefect (n : ℕ) (a b : Laurent A) : Matrix (Fin n) (Fin n) A :=
  finite n (a*b) - finite n a * finite n b

omit [CompleteSpace A] in
theorem separated_boundaryDefect {r : ℕ} (n : ℕ) {a b : Laurent A}
    (ha : radius a r) (hb : radius b r) : separated r (boundaryDefect n a b) := by
  intro i j hij
  by_contra hn
  apply hij
  change coeff (a*b) ((i.val : ℤ)-j.val) - (∑ k : Fin n,
    coeff a ((i.val : ℤ)-k.val)*coeff b ((k.val : ℤ)-j.val)) = 0
  apply sub_eq_zero.mpr
  rw [coeff, Ell1.mul_apply]
  let f (k : Fin n) : Multiplicative ℤ := Multiplicative.ofAdd ((i.val : ℤ)-k.val)
  have hf : Function.Injective f := by
    intro k l e
    apply Fin.ext
    have hh : (i.val : ℤ)-k.val = (i.val : ℤ)-l.val := e
    omega
  have hz (g : Multiplicative ℤ) (hg : g ∉ Finset.univ.image f) :
      a g * b (g⁻¹ * Multiplicative.ofAdd ((i.val : ℤ)-j.val)) = 0 := by
    let k : ℤ := i.val - Multiplicative.toAdd g
    have hk : k < 0 ∨ (n : ℤ) ≤ k := by
      by_contra h
      push Not at h
      have hv : k.toNat < n := by omega
      have eq : f ⟨k.toNat,hv⟩ = g := by
        change (i.val : ℤ) - (k.toNat : ℤ) = Multiplicative.toAdd g
        unfold k at *
        omega
      exact hg (Finset.mem_image.mpr ⟨⟨k.toNat,hv⟩,Finset.mem_univ _,eq⟩)
    have hg' : g = Multiplicative.ofAdd ((i.val : ℤ)-k) := by
      change Multiplicative.toAdd g = (i.val : ℤ)-k
      unfold k; omega
    rw [hg']
    change coeff a ((i.val : ℤ)-k) * coeff b (-((i.val : ℤ)-k)+((i.val : ℤ)-j.val)) = 0
    rw [show -((i.val : ℤ)-k)+((i.val : ℤ)-j.val) = k-(j.val : ℤ) by ring]
    by_cases hz : coeff a ((i.val : ℤ)-k) = 0
    · simp [hz]
    by_cases hz' : coeff b (k-(j.val : ℤ)) = 0
    · simp [hz']
    have e₁ := not_or.mp (fun h => hz (ha _ h))
    have e₂ := not_or.mp (fun h => hz' (hb _ h))
    exfalso
    apply hn
    rcases hk with hk|hk
    · left; constructor <;> omega
    · right; constructor <;> omega
  rw [tsum_eq_sum (s := Finset.univ.image f) hz,
    Finset.sum_image (fun _ _ _ _ e => hf e)]
  apply Finset.sum_congr rfl
  intro k _
  change coeff a ((i.val : ℤ)-k.val) * coeff b (-((i.val : ℤ)-k.val) + ((i.val : ℤ)-j.val)) = _
  rw [show -((i.val : ℤ)-k.val) + ((i.val : ℤ)-j.val) = (k.val : ℤ)-j.val by ring]

section MatrixBounds

variable {ι κ ν τ : Type*} [Fintype ι] [Fintype κ] [Fintype ν] [Fintype τ]

omit [CompleteSpace A] in
theorem norm_submatrix_le (M : Matrix ι κ A) (f : ν → ι) (g : τ → κ)
    (hg : Function.Injective g) : ‖M.submatrix f g‖ ≤ ‖M‖ := by
  apply norm_le_of_row_sum _ (norm_nonneg _)
  intro i
  calc
    ∑ j : τ, ‖(M.submatrix f g) i j‖ = ∑ k ∈ Finset.univ.image g, ‖M (f i) k‖ := by
      rw [Finset.sum_image (fun _ _ _ _ h => hg h)]
      rfl
    _ ≤ ∑ k : κ, ‖M (f i) k‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => norm_nonneg _)
    _ ≤ ‖M‖ := row_sum_le M (f i)

end MatrixBounds

section Monomial

variable (n : ℕ)

def monomial (p : A) (k : ℤ) : Laurent A :=
  Ell1.single 1 (1-p) + Ell1.single (Multiplicative.ofAdd k) p

omit [CompleteSpace A] in
private theorem finite_single (k : ℤ) (p : A) : finite n (Ell1.single (Multiplicative.ofAdd k) p) =
    fun i j => if (i.val : ℤ)-j.val = k then p else 0 := by
  ext i j
  change coeff (Ell1.single (Multiplicative.ofAdd k) p) ((i.val : ℤ)-j.val) = _
  rw [coeff,Ell1.single_apply]
  rfl

theorem finite_monomial_pos (p : A) : finite n (monomial p 1) = diag n (1-p) + forward n p := by
  rw [monomial,finite_add,show (1 : Multiplicative ℤ) = Multiplicative.ofAdd 0 from rfl,
    finite_single,finite_single]
  ext i j
  have h₀ : (i.val : ℤ)-j.val = 0 ↔ i = j := by
    constructor
    · intro h; apply Fin.ext; omega
    · rintro rfl; omega
  have h₁ : (i.val : ℤ)-j.val = 1 ↔ i.val = j.val+1 := by omega
  change (if (i.val : ℤ)-j.val = 0 then 1-p else 0) + (if (i.val : ℤ)-j.val = 1 then p else 0) = _
  simp [diag,forward,Matrix.diagonal_apply,h₀,h₁]

theorem finite_monomial_neg (p : A) : finite n (monomial p (-1)) = diag n (1-p) + backward n p := by
  rw [monomial,finite_add,show (1 : Multiplicative ℤ) = Multiplicative.ofAdd 0 from rfl,
    finite_single,finite_single]
  ext i j
  have h₀ : (i.val : ℤ)-j.val = 0 ↔ i = j := by
    constructor
    · intro h; apply Fin.ext; omega
    · rintro rfl; omega
  have h₁ : (i.val : ℤ)-j.val = -1 ↔ j.val = i.val+1 := by omega
  change (if (i.val : ℤ)-j.val = 0 then 1-p else 0) + (if (i.val : ℤ)-j.val = -1 then p else 0) = _
  simp [diag,backward,Matrix.diagonal_apply,h₀,h₁]

end Monomial

section ColumnBounds

variable [NormedAlgebra ℝ A]
variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) A

def rawCol (a d : M) : Matrix (Fin 3) (Fin 1) M :=
  fun i _ => ![d,(1/2:ℝ) • (a*d),a+(1/2:ℝ) • (a*d)] i

def rawRow (b d : M) : Matrix (Fin 1) (Fin 3) M :=
  fun _ j => ![d,-((1/2:ℝ) • (d*b)),b+(1/2:ℝ) • (d*b)] j

omit [CompleteSpace A] in
theorem columnProjection_eq_raw (a b : M) :
    Column.proj a b=rawCol a (1-b*a)*rawRow b (1-b*a) := by
  ext i j : 1
  rw [Matrix.mul_apply,Fin.sum_univ_one]
  rfl

omit [CompleteSpace A] in
theorem norm_rawCol_le (a d : M) :
    ‖rawCol a d‖ ≤ ‖d‖+‖a‖+‖a‖*‖d‖ := by
  apply norm_le_of_row_sum _ (by positivity)
  intro i
  rw [Fin.sum_univ_one]
  fin_cases i
  · change ‖d‖ ≤ _; nlinarith [norm_nonneg a,mul_nonneg (norm_nonneg a) (norm_nonneg d)]
  · change ‖(1/2:ℝ) • (a*d)‖ ≤ _
    have h := norm_mul_le a d
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    nlinarith [norm_nonneg a,norm_nonneg d]
  · change ‖a+(1/2:ℝ) • (a*d)‖ ≤ _
    have h := norm_add_le a ((1/2:ℝ) • (a*d))
    have h' := norm_mul_le a d
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at h
    nlinarith [norm_nonneg a,norm_nonneg d]

omit [CompleteSpace A] in
theorem norm_rawRow_le (b d : M) :
    ‖rawRow b d‖ ≤ ‖d‖+‖b‖+‖b‖*‖d‖ := by
  apply norm_le_of_row_sum _ (by positivity)
  intro i
  rw [Fin.sum_univ_three]
  change ‖d‖+‖-((1/2:ℝ) • (d*b))‖+‖b+(1/2:ℝ) • (d*b)‖ ≤ _
  have h := norm_add_le b ((1/2:ℝ) • (d*b))
  have h' := norm_mul_le d b
  rw [norm_neg,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)] at h
  nlinarith

omit [CompleteSpace A] in
theorem norm_rawCol_sub_le (a d e : M) :
    ‖rawCol a d-rawCol a e‖ ≤ (1+‖a‖)*‖d-e‖ := by
  apply norm_le_of_row_sum _ (by positivity)
  intro i
  rw [Fin.sum_univ_one]
  fin_cases i
  · change ‖d-e‖ ≤ _
    nlinarith [mul_nonneg (norm_nonneg a) (norm_nonneg (d-e))]
  · change ‖(1/2:ℝ) • (a*d)-(1/2:ℝ) • (a*e)‖ ≤ _
    rw [← smul_sub,← mul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    have h := norm_mul_le a (d-e)
    nlinarith [norm_nonneg (d-e),mul_nonneg (norm_nonneg a) (norm_nonneg (d-e))]
  · change ‖(a+(1/2:ℝ) • (a*d))-(a+(1/2:ℝ) • (a*e))‖ ≤ _
    rw [add_sub_add_left_eq_sub,← smul_sub,← mul_sub,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    have h := norm_mul_le a (d-e)
    nlinarith [norm_nonneg (d-e),mul_nonneg (norm_nonneg a) (norm_nonneg (d-e))]

omit [CompleteSpace A] in
theorem norm_rawRow_sub_le (b d e : M) :
    ‖rawRow b d-rawRow b e‖ ≤ (1+‖b‖)*‖d-e‖ := by
  apply norm_le_of_row_sum _ (by positivity)
  intro i
  rw [Fin.sum_univ_three]
  change ‖d-e‖+‖-((1/2:ℝ) • (d*b))-(-((1/2:ℝ) • (e*b)))‖+
    ‖(b+(1/2:ℝ) • (d*b))-(b+(1/2:ℝ) • (e*b))‖ ≤ _
  rw [neg_sub_neg,add_sub_add_left_eq_sub,← smul_sub,← smul_sub,← sub_mul,← sub_mul,norm_smul,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
  have h := norm_mul_le (d-e) b
  have h' := norm_mul_le (e-d) b
  rw [norm_sub_rev e d] at h'
  nlinarith

def approximateColumnProjection (a b d e : M) : Matrix (Fin 3) (Fin 3) M :=
  rawCol a d*rawRow b d+single 2 2 (1-a*b-e)

omit [CompleteSpace A] [NormedAlgebra ℝ A] in
theorem norm_single_le (x : M) : ‖single (2:Fin 3) (2:Fin 3) x‖ ≤ ‖x‖ := by
  apply norm_le_of_row_sum _ (norm_nonneg _)
  intro i
  rw [Fin.sum_univ_three]
  fin_cases i <;> simp [Matrix.single]

omit [CompleteSpace A] in
theorem norm_columnProjection_sub_approx (a b d e : M) :
    ‖Column.proj a b-approximateColumnProjection a b d e‖ ≤
      ((1+‖a‖)*(‖1-b*a‖+‖b‖+‖b‖*‖1-b*a‖)+
        (‖d‖+‖a‖+‖a‖*‖d‖)*(1+‖b‖))*‖1-b*a-d‖+‖1-a*b-e‖ := by
  let c := rawCol a (1-b*a)
  let c₀ := rawCol a d
  let r := rawRow b (1-b*a)
  let r₀ := rawRow b d
  rw [columnProjection_eq_raw,approximateColumnProjection]
  change ‖c*r-(c₀*r₀+single 2 2 (1-a*b-e))‖ ≤ _
  rw [show c*r-(c₀*r₀+single 2 2 (1-a*b-e))=
      (c-c₀)*r+c₀*(r-r₀)-single 2 2 (1-a*b-e) by
    rw [Matrix.sub_mul,Matrix.mul_sub]; abel]
  calc
    _ ≤ ‖(c-c₀)*r+c₀*(r-r₀)‖+‖single (2:Fin 3) (2:Fin 3) (1-a*b-e)‖ := norm_sub_le _ _
    _ ≤ ‖(c-c₀)*r‖+‖c₀*(r-r₀)‖+‖single (2:Fin 3) (2:Fin 3) (1-a*b-e)‖ := by
      gcongr
      exact norm_add_le _ _
    _ ≤ ‖c-c₀‖*‖r‖+‖c₀‖*‖r-r₀‖+‖1-a*b-e‖ := by
      gcongr
      · exact Matrix.linfty_opNorm_mul _ _
      · exact Matrix.linfty_opNorm_mul _ _
      · exact norm_single_le _
    _ ≤ _ := by
      have hc := norm_rawCol_sub_le a (1-b*a) d
      have hr := norm_rawRow_le b (1-b*a)
      have hc₀ := norm_rawCol_le a d
      have hr₀ := norm_rawRow_sub_le b (1-b*a) d
      dsimp [c,c₀,r,r₀]
      calc
        _ ≤ ((1+‖a‖)*‖1-b*a-d‖)*(‖1-b*a‖+‖b‖+‖b‖*‖1-b*a‖)+
          (‖d‖+‖a‖+‖a‖*‖d‖)*((1+‖b‖)*‖1-b*a-d‖)+‖1-a*b-e‖ := by gcongr
        _ = _ := by ring

omit [CompleteSpace A] [NormedAlgebra ℝ A] in
theorem band_mono {r s : ℕ} {a : M} (ha : band r a) (h : r ≤ s) : band s a := by
  intro i j hij
  obtain ⟨h₁,h₂⟩ := ha i j hij
  omega

omit [CompleteSpace A] [NormedAlgebra ℝ A] in
theorem band_add {r : ℕ} {a b : M} (ha : band r a) (hb : band r b) : band r (a+b) := by
  intro i j h
  by_cases hz : a i j=0
  · exact hb i j (by simpa [hz] using h)
  · exact ha i j hz

omit [CompleteSpace A] in
theorem separated_smul {r : ℕ} {a : M} (c : ℝ) (ha : separated r a) : separated r (c • a) := by
  intro i j hij
  exact ha i j (fun h => hij (by simp [h]))

omit [CompleteSpace A] [NormedAlgebra ℝ A] in
theorem band_neg {r : ℕ} {a : M} (ha : band r a) : band r (-a) := by
  intro i j hij
  exact ha i j (by simpa using hij)

omit [CompleteSpace A] in
theorem separated_rawCol {r : ℕ} {a d : M}
    (ha : band r a) (hd : separated r d) (i : Fin 3) (hi : i≠2) :
    separated (2*r) (rawCol a d i 0) := by
  fin_cases i
  · exact separated_mono hd (by omega)
  · exact separated_smul _ (by simpa [two_mul] using band_mul_separated ha hd)
  · exact (hi rfl).elim

omit [CompleteSpace A] in
theorem separated_rawRow {r : ℕ} {b d : M}
    (hb : band r b) (hd : separated r d) (j : Fin 3) (hj : j≠2) :
    separated (2*r) (rawRow b d 0 j) := by
  fin_cases j
  · exact separated_mono hd (by omega)
  · exact separated_neg (separated_smul _ (by simpa [two_mul] using separated_mul_band hd hb))
  · exact (hj rfl).elim

omit [CompleteSpace A] in
theorem band_rawCol {r : ℕ} {a d : M}
    (ha : band r a) (hd : separated r d) (i : Fin 3) :
    band (2*r) (rawCol a d i 0) := by
  by_cases h : i=2
  · subst i
    exact band_add (band_mono ha (by omega))
      (separated_band (separated_smul _ (by simpa [two_mul] using band_mul_separated ha hd)))
  · exact separated_band (separated_rawCol ha hd i h)

omit [CompleteSpace A] in
theorem band_rawRow {r : ℕ} {b d : M}
    (hb : band r b) (hd : separated r d) (j : Fin 3) :
    band (2*r) (rawRow b d 0 j) := by
  by_cases h : j=2
  · subst j
    exact band_add (band_mono hb (by omega))
      (separated_band (separated_smul _ (by simpa [two_mul] using separated_mul_band hd hb)))
  · exact separated_band (separated_rawRow hb hd j h)

omit [CompleteSpace A] in
theorem separated_approximateColumnProjection {r : ℕ} {a b d e : M}
    (ha : band r a) (hb : band r b) (hd : separated r d) (he : separated r e)
    (i j : Fin 3) :
    separated (4*r) ((approximateColumnProjection a b d e-Column.third M) i j) := by
  have hi (i : Fin 3) (hi : i≠2) :
      separated (4*r) (rawCol a d i 0*rawRow b d 0 j) := by
    simpa only [show 2*r+2*r=4*r by omega] using
      separated_mul_band (separated_rawCol ha hd i hi) (band_rawRow hb hd j)
  have hj (j : Fin 3) (hj : j≠2) :
      separated (4*r) (rawCol a d i 0*rawRow b d 0 j) := by
    simpa only [show 2*r+2*r=4*r by omega] using
      band_mul_separated (band_rawCol ha hd i) (separated_rawRow hb hd j hj)
  by_cases hi₂ : i=2
  · by_cases hj₂ : j=2
    · subst i j
      change separated (4*r) ((rawCol a d*rawRow b d) 2 2+
        single (2:Fin 3) 2 (1-a*b-e) 2 2-Column.third M 2 2)
      rw [Matrix.mul_apply,Fin.sum_univ_one]
      simp only [rawCol,rawRow,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,Matrix.single,Matrix.of_apply,
        Column.third]
      change separated (4*r) ((a+(1/2:ℝ) • (a*d))*(b+(1/2:ℝ) • (d*b))+(1-a*b-e)-1)
      rw [show (a+(1/2:ℝ) • (a*d))*(b+(1/2:ℝ) • (d*b))+(1-a*b-e)-1 =
        a*((1/2:ℝ) • (d*b))+((1/2:ℝ) • (a*d))*b+
          ((1/2:ℝ) • (a*d))*((1/2:ℝ) • (d*b))-e by rw [add_mul,mul_add,mul_add]; abel]
      have hAD : separated (2*r) ((1/2:ℝ) • (a*d)) :=
        separated_smul _ (by simpa [two_mul] using band_mul_separated ha hd)
      have hDB : separated (2*r) ((1/2:ℝ) • (d*b)) :=
        separated_smul _ (by simpa [two_mul] using separated_mul_band hd hb)
      rw [sub_eq_add_neg]
      apply separated_add
      · apply separated_add
        · apply separated_add
          · exact separated_mono (band_mul_separated ha hDB) (by omega)
          · exact separated_mono (separated_mul_band hAD hb) (by omega)
        · exact separated_mono (separated_mul_band hAD (separated_band hDB)) (by omega)
      · exact separated_mono (separated_neg he) (by omega)
    · have h₀ : (approximateColumnProjection a b d e-Column.third M) i j=
          rawCol a d i 0*rawRow b d 0 j := by
        simp [approximateColumnProjection,Matrix.mul_apply,Matrix.single,Column.third,
          Ne.symm hj₂]
      rw [h₀]
      exact hj j hj₂
  · have h₀ : (approximateColumnProjection a b d e-Column.third M) i j=
        rawCol a d i 0*rawRow b d 0 j := by
      simp [approximateColumnProjection,Matrix.mul_apply,Matrix.single,Column.third,
        Ne.symm hi₂]
    rw [h₀]
    exact hi i hi₂

end ColumnBounds

section Compress

variable [NormedAlgebra ℝ A]

def crossLR (m : ℕ) (Q : Matrix (Fin 3) (Fin 3) (Matrix (Fin (m+m)) (Fin (m+m)) A)) :
    Matrix (Fin 3) (Fin 3) (Matrix (Fin m) (Fin m) A) :=
  Q.map (fun x => x.submatrix (Fin.castAdd m) (Fin.natAdd m))

def crossRL (m : ℕ) (Q : Matrix (Fin 3) (Fin 3) (Matrix (Fin (m+m)) (Fin (m+m)) A)) :
    Matrix (Fin 3) (Fin 3) (Matrix (Fin m) (Fin m) A) :=
  Q.map (fun x => x.submatrix (Fin.natAdd m) (Fin.castAdd m))

omit [CompleteSpace A] [NormedAlgebra ℝ A] in
theorem leftCompress_mul (m : ℕ) (Q R : Matrix (Fin 3) (Fin 3)
    (Matrix (Fin (m+m)) (Fin (m+m)) A)) :
    leftCompress m (Q*R)=leftCompress m Q*leftCompress m R+crossLR m Q*crossRL m R := by
  ext s t i j
  simp only [leftCompress,crossLR,crossRL,Matrix.map_apply,Matrix.submatrix_apply,
    Matrix.mul_apply,Matrix.add_apply,Matrix.sum_apply,Fin.sum_univ_add]
  rw [Finset.sum_add_distrib]

omit [CompleteSpace A] [NormedAlgebra ℝ A] in
theorem leftCompress_defect (m : ℕ) (Q : Matrix (Fin 3) (Fin 3)
    (Matrix (Fin (m+m)) (Fin (m+m)) A)) (hQ : Q*Q=Q) :
    leftCompress m Q-leftCompress m Q*leftCompress m Q=crossLR m Q*crossRL m Q := by
  have h := leftCompress_mul m Q Q
  rw [hQ] at h
  exact sub_eq_iff_eq_add.mpr (h.trans (add_comm _ _))

omit [CompleteSpace A] [NormedAlgebra ℝ A] in
theorem separated_cross_lr {m : ℕ} {X : Matrix (Fin (m+m)) (Fin (m+m)) A} (hX : separated m X)
    (i j : Fin m) : X (Fin.castAdd m i) (Fin.natAdd m j) = 0 := by
  by_contra h
  rcases hX _ _ h with h' | h' <;> simp at h'
  all_goals omega

omit [CompleteSpace A] [NormedAlgebra ℝ A] in
theorem separated_cross_rl {m : ℕ} {X : Matrix (Fin (m+m)) (Fin (m+m)) A} (hX : separated m X)
    (i j : Fin m) : X (Fin.natAdd m i) (Fin.castAdd m j) = 0 := by
  by_contra h
  rcases hX _ _ h with h' | h' <;> simp at h'
  all_goals omega

omit [CompleteSpace A] [NormedAlgebra ℝ A] in
theorem crossLR_eq_zero (m : ℕ) (Q : Matrix (Fin 3) (Fin 3)
    (Matrix (Fin (m+m)) (Fin (m+m)) A))
    (h : ∀ s t, separated m ((Q-Column.third (Matrix (Fin (m+m)) (Fin (m+m)) A)) s t)) :
    crossLR m Q=0 := by
  ext s t i j
  have hzero := separated_cross_lr (h s t) i j
  have hbase : Column.third (Matrix (Fin (m+m)) (Fin (m+m)) A) s t (Fin.castAdd m i) (Fin.natAdd m j)=0 := by
    have hn : Fin.castAdd m i ≠ Fin.natAdd m j := by intro he; have := congrArg Fin.val he; simp at this; omega
    by_cases hs : (2:Fin 3)=s ∧ (2:Fin 3)=t
    · obtain ⟨rfl,rfl⟩ := hs
      change (1 : Matrix (Fin (m+m)) (Fin (m+m)) A) _ _=0
      exact ite_eq_right hn
    · have h : Column.third (Matrix (Fin (m+m)) (Fin (m+m)) A) s t=0 := by
        simp [Column.third,Matrix.single,hs]
      rw [h]
      rfl
  change Q s t (Fin.castAdd m i) (Fin.natAdd m j)=0
  change Q s t _ _-Column.third (Matrix (Fin (m+m)) (Fin (m+m)) A) s t _ _=0 at hzero
  rw [hbase,sub_zero] at hzero
  exact hzero

omit [CompleteSpace A] [NormedAlgebra ℝ A] in
theorem crossRL_eq_zero (m : ℕ) (Q : Matrix (Fin 3) (Fin 3)
    (Matrix (Fin (m+m)) (Fin (m+m)) A))
    (h : ∀ s t, separated m ((Q-Column.third (Matrix (Fin (m+m)) (Fin (m+m)) A)) s t)) :
    crossRL m Q=0 := by
  ext s t i j
  have hzero := separated_cross_rl (h s t) i j
  have hbase : Column.third (Matrix (Fin (m+m)) (Fin (m+m)) A) s t (Fin.natAdd m i) (Fin.castAdd m j)=0 := by
    have hn : Fin.natAdd m i ≠ Fin.castAdd m j := by intro he; have := congrArg Fin.val he; simp at this; omega
    by_cases hs : (2:Fin 3)=s ∧ (2:Fin 3)=t
    · obtain ⟨rfl,rfl⟩ := hs
      change (1 : Matrix (Fin (m+m)) (Fin (m+m)) A) _ _=0
      exact ite_eq_right hn
    · have h : Column.third (Matrix (Fin (m+m)) (Fin (m+m)) A) s t=0 := by
        simp [Column.third,Matrix.single,hs]
      rw [h]
      rfl
  change Q s t (Fin.natAdd m i) (Fin.castAdd m j)=0
  change Q s t _ _-Column.third (Matrix (Fin (m+m)) (Fin (m+m)) A) s t _ _=0 at hzero
  rw [hbase,sub_zero] at hzero
  exact hzero

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem norm_crossLR_le (m : ℕ) (Q : Matrix (Fin 3) (Fin 3)
    (Matrix (Fin (m+m)) (Fin (m+m)) A)) : ‖crossLR m Q‖ ≤ ‖Q‖ := by
  apply norm_le_of_row_sum _ (norm_nonneg _)
  intro s
  calc
    _ ≤ ∑ t, ‖Q s t‖ := Finset.sum_le_sum fun t _ =>
      norm_submatrix_le _ _ _ (Fin.natAdd_injective m m)
    _ ≤ ‖Q‖ := row_sum_le Q s

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem norm_crossRL_le (m : ℕ) (Q : Matrix (Fin 3) (Fin 3)
    (Matrix (Fin (m+m)) (Fin (m+m)) A)) : ‖crossRL m Q‖ ≤ ‖Q‖ := by
  apply norm_le_of_row_sum _ (norm_nonneg _)
  intro s
  calc
    _ ≤ ∑ t, ‖Q s t‖ := Finset.sum_le_sum fun t _ =>
      norm_submatrix_le _ _ _ (Fin.castAdd_injective (n:=m) (m:=m))
    _ ≤ ‖Q‖ := row_sum_le Q s

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem norm_crossLR_sub_le (m : ℕ) (Q R : Matrix (Fin 3) (Fin 3)
    (Matrix (Fin (m+m)) (Fin (m+m)) A)) (h : crossLR m R=0) :
    ‖crossLR m Q‖ ≤ ‖Q-R‖ := by
  rw [← sub_zero (crossLR m Q),← h]
  exact norm_crossLR_le m (Q-R)

omit [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem norm_crossRL_sub_le (m : ℕ) (Q R : Matrix (Fin 3) (Fin 3)
    (Matrix (Fin (m+m)) (Fin (m+m)) A)) (h : crossRL m R=0) :
    ‖crossRL m Q‖ ≤ ‖Q-R‖ := by
  rw [← sub_zero (crossRL m Q),← h]
  exact norm_crossRL_le m (Q-R)

def indexErrorConstant (M : ℝ) : ℝ := 2*(1+M)*((1+M)*(1+2*M^2)+M)+1

def compressedColumn (m : ℕ) (a b : Laurent A) :
    Matrix (Fin 3) (Fin 3) (Matrix (Fin m) (Fin m) A) :=
  leftCompress m (Column.proj (finite (m+m) a) (finite (m+m) b))

theorem compressedColumn_defect {m r : ℕ} {a b : Laurent A} {M ε : ℝ}
    (hm : 4*r ≤ m) (ha : radius a r) (hb : radius b r)
    (hM : 0 ≤ M) (hOne : ‖(1:A)‖ ≤ M) (_hε : 0 ≤ ε) (hna : ‖a‖ ≤ M) (hnb : ‖b‖ ≤ M)
    (hab : ‖a*b-1‖ ≤ ε) (hba : ‖b*a-1‖ ≤ ε) :
    ‖compressedColumn m a b-compressedColumn m a b*compressedColumn m a b‖ ≤
      (ε*indexErrorConstant M)^2 := by
  let n := m+m
  let a₀ := finite n a
  let b₀ := finite n b
  let d₀ := boundaryDefect n b a
  let e₀ := boundaryDefect n a b
  let Q := Column.proj a₀ b₀
  let Q₀ := approximateColumnProjection a₀ b₀ d₀ e₀
  have hD : ‖1-b₀*a₀-d₀‖ ≤ ε := by
    have h : 1-b₀*a₀-d₀=finite n (1-b*a) := by
      unfold d₀ boundaryDefect b₀ a₀
      rw [finite_sub,finite_one]
      abel
    rw [h]
    exact (norm_finite_le _ _).trans (by rwa [norm_sub_rev])
  have hE : ‖1-a₀*b₀-e₀‖ ≤ ε := by
    have h : 1-a₀*b₀-e₀=finite n (1-a*b) := by
      unfold e₀ boundaryDefect b₀ a₀
      rw [finite_sub,finite_one]
      abel
    rw [h]
    exact (norm_finite_le _ _).trans (by rwa [norm_sub_rev])
  have hA : ‖a₀‖ ≤ M := (norm_finite_le n a).trans hna
  have hB : ‖b₀‖ ≤ M := (norm_finite_le n b).trans hnb
  have hAB : ‖b₀*a₀‖ ≤ M^2 := (norm_mul_le _ _).trans (by rw [pow_two]; exact mul_le_mul hB hA (norm_nonneg _) hM)
  have hbprod : ‖b*a‖ ≤ M^2 := (norm_mul_le _ _).trans (by rw [pow_two]; exact mul_le_mul hnb hna (norm_nonneg _) hM)
  have hnorm : ‖(1 : Matrix (Fin n) (Fin n) A)‖ ≤ M := by
    apply norm_le_of_row_sum _ hM
    intro i
    rw [Finset.sum_eq_single i]
    · simpa [Matrix.one_apply] using hOne
    · intro j _ hj
      simp [Ne.symm hj]
    · simp
  have hDnorm : ‖1-b₀*a₀‖ ≤ 1+2*M^2 :=
    (norm_sub_le _ _).trans (by nlinarith [sq_nonneg (M-1/2)])
  have hd₀norm : ‖d₀‖ ≤ 1+2*M^2 := by
    unfold d₀ boundaryDefect
    exact (norm_sub_le _ _).trans (by linarith [(norm_finite_le n (b*a)).trans hbprod])
  have hclose : ‖Q-Q₀‖ ≤ ε*indexErrorConstant M := by
    have h := norm_columnProjection_sub_approx a₀ b₀ d₀ e₀
    refine h.trans ?_
    have hN : 0 ≤ 1+2*M^2 := by positivity
    have hT : 0 ≤ (1+M)*(1+2*M^2)+M := by positivity
    change _ ≤ ε*indexErrorConstant M
    calc
      _ ≤ ((1+M)*(1+2*M^2+M+M*(1+2*M^2))+
        (1+2*M^2+M+M*(1+2*M^2))*(1+M))*ε+ε := by gcongr
      _ = _ := by unfold indexErrorConstant; ring
  have hsep (s t : Fin 3) : separated m ((Q₀-Column.third (Matrix (Fin n) (Fin n) A)) s t) :=
    separated_mono (separated_approximateColumnProjection (band_finite ha n) (band_finite hb n)
      (separated_boundaryDefect n hb ha) (separated_boundaryDefect n ha hb) s t) hm
  have h₁ : ‖crossLR m Q‖ ≤ ε*indexErrorConstant M :=
    (norm_crossLR_sub_le m Q Q₀ (crossLR_eq_zero m Q₀ hsep)).trans hclose
  have h₂ : ‖crossRL m Q‖ ≤ ε*indexErrorConstant M :=
    (norm_crossRL_sub_le m Q Q₀ (crossRL_eq_zero m Q₀ hsep)).trans hclose
  change ‖leftCompress m Q-leftCompress m Q*leftCompress m Q‖ ≤ _
  rw [leftCompress_defect m Q (Column.proj_mul_self a₀ b₀),pow_two]
  exact (norm_mul_le _ _).trans (mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁))

omit [NormedAlgebra ℝ A] in
theorem continuous_finite {Z : Type*} [TopologicalSpace Z] {a : Z → Laurent A} (ha : Continuous a) (n : ℕ) :
    Continuous fun z => finite n (a z) := by
  apply continuous_matrix
  intro i j
  exact (Ell1.continuous_eval (Multiplicative.ofAdd ((i.val : ℤ)-j.val))).comp ha

theorem continuous_compressedColumn {Z : Type*} [TopologicalSpace Z] {a b : Z → Laurent A}
    (ha : Continuous a) (hb : Continuous b) (m : ℕ) :
    Continuous fun z => compressedColumn m (a z) (b z) := by
  apply continuous_matrix
  intro i j
  apply continuous_matrix
  intro s t
  have hA := continuous_finite ha (m+m)
  have hB := continuous_finite hb (m+m)
  have h : Continuous fun z => Column.proj (finite (m+m) (a z)) (finite (m+m) (b z)) := by
    apply continuous_matrix
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Column.proj,Column.col,Column.row,Matrix.vecMulVec_apply,
        ] <;> fun_prop
  change Continuous fun z => Column.proj (finite (m+m) (a z)) (finite (m+m) (b z)) i j (Fin.castAdd m s) (Fin.castAdd m t)
  exact (continuous_apply (Fin.castAdd m t)).comp ((continuous_apply (Fin.castAdd m s)).comp ((continuous_apply j).comp ((continuous_apply i).comp h)))

end Compress

section HermitianCompress

variable [NormedAlgebra ℝ A] [StarRing A] [StarModule ℝ A] [ContinuousStar A]

omit [CompleteSpace A] [NormedAlgebra ℝ A] [StarModule ℝ A] [ContinuousStar A] in
theorem finite_adjoint {a b : Laurent A} (J : A) (n : ℕ)
    (hab : ∀ k : ℤ, star (coeff a (-k))*J=J*coeff b k) :
    (finite n a)ᴴ*diag n J=diag n J*finite n b := by
  ext i j
  rw [diag,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.conjTranspose_apply]
  change star (coeff a ((j.val:ℤ)-i.val))*J=J*coeff b ((i.val:ℤ)-j.val)
  rw [show (j.val:ℤ)-i.val = -((i.val:ℤ)-j.val) by ring]
  exact hab _

omit [CompleteSpace A] [NormedAlgebra ℝ A] [StarRing A] [StarModule ℝ A] [ContinuousStar A] in
theorem signedPairing_diag (n : ℕ) (J : A) :
    Cut.signedPairing (diag n J)=diagonal (fun s : Fin 3 => diag n (![J,-J,J] s)) := by
  rw [Cut.signedPairing]
  congr 1
  funext s
  fin_cases s
  · rfl
  · ext i j; simp [diag,Matrix.diagonal_apply]
  · rfl

omit [CompleteSpace A] [NormedAlgebra ℝ A] [StarModule ℝ A] [ContinuousStar A] in
theorem leftCompress_orthogonal (m : ℕ) (Q : Matrix (Fin 3) (Fin 3)
    (Matrix (Fin (m+m)) (Fin (m+m)) A)) (J : A)
    (h : Qᴴ*Cut.signedPairing (diag (m+m) J)=Cut.signedPairing (diag (m+m) J)*Q) :
    (leftCompress m Q)ᴴ*Cut.signedPairing (diag m J)=Cut.signedPairing (diag m J)*leftCompress m Q := by
  rw [signedPairing_diag] at h ⊢
  ext s t i j
  have hst := congrArg (fun a : Matrix (Fin 3) (Fin 3) (Matrix (Fin (m+m)) (Fin (m+m)) A) => a s t) h
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.conjTranspose_apply,diag,diag] at hst
  have hst' := congrArg (fun a : Matrix (Fin (m+m)) (Fin (m+m)) A =>
    a (Fin.castAdd m i) (Fin.castAdd m j)) hst
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply] at hst'
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.conjTranspose_apply,diag,diag,Matrix.mul_diagonal,Matrix.diagonal_mul,
    Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply]
  exact hst'

omit [CompleteSpace A] [ContinuousStar A] in
theorem compressedColumn_orthogonal (m : ℕ) (a b : Laurent A) (J : A) (hJ : star J=J)
    (hab : ∀ k : ℤ, star (coeff a (-k))*J=J*coeff b k)
    (hba : ∀ k : ℤ, star (coeff b (-k))*J=J*coeff a k) :
    (compressedColumn m a b)ᴴ*Cut.signedPairing (diag m J)=
      Cut.signedPairing (diag m J)*compressedColumn m a b := by
  apply leftCompress_orthogonal
  exact Cut.columnProj_orthogonal _ _ _ (diag_star _ J hJ)
    (finite_adjoint J _ hab) (finite_adjoint J _ hba)

def correctedColumn (m : ℕ) (a b : Laurent A) :
    Matrix (Fin 3) (Fin 3) (Matrix (Fin m) (Fin m) A) :=
  idemFix (compressedColumn m a b)

omit [StarRing A] [StarModule ℝ A] [ContinuousStar A] in
theorem correctedColumn_idem {m r : ℕ} {a b : Laurent A} {M ε : ℝ}
    (hm : 4*r ≤ m) (ha : radius a r) (hb : radius b r)
    (hM : 0 ≤ M) (hOne : ‖(1:A)‖ ≤ M) (hε : 0 ≤ ε) (hna : ‖a‖ ≤ M) (hnb : ‖b‖ ≤ M)
    (hab : ‖a*b-1‖ ≤ ε) (hba : ‖b*a-1‖ ≤ ε)
    (hsmall : 4*(ε*indexErrorConstant M)^2<1) :
    correctedColumn m a b*correctedColumn m a b=correctedColumn m a b := by
  apply idemFix_mul_self
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (compressedColumn_defect hm ha hb hM hOne hε hna hnb hab hba) (by norm_num)) hsmall

omit [CompleteSpace A] in
theorem correctedColumn_orthogonal (m : ℕ) (a b : Laurent A) (J : A) (hJ : star J=J)
    (hab : ∀ k : ℤ, star (coeff a (-k))*J=J*coeff b k)
    (hba : ∀ k : ℤ, star (coeff b (-k))*J=J*coeff a k) :
    (correctedColumn m a b)ᴴ*Cut.signedPairing (diag m J)=
      Cut.signedPairing (diag m J)*correctedColumn m a b := by
  let : ContinuousStar (Matrix (Fin m) (Fin m) A) := ⟨continuous_id.matrix_conjTranspose⟩
  let hCS : ContinuousStar (Matrix (Fin 3) (Fin 3) (Matrix (Fin m) (Fin m) A)) := ⟨continuous_id.matrix_conjTranspose⟩
  exact @star_idemFix_intertwine _ inferInstance inferInstance _ _ hCS
    (compressedColumn_orthogonal m a b J hJ hab hba)

omit [StarRing A] [StarModule ℝ A] [ContinuousStar A] in
theorem correctedColumn_continuous {Z : Type*} [TopologicalSpace Z] {m r : ℕ}
    (a b : Z → Laurent A) (ha : Continuous a) (hb : Continuous b)
    (hm : 4*r ≤ m) (hra : ∀ z, radius (a z) r) (hrb : ∀ z, radius (b z) r)
    {M ε : ℝ} (hM : 0 ≤ M) (hOne : ‖(1:A)‖ ≤ M) (hε : 0 ≤ ε)
    (hna : ∀ z, ‖a z‖ ≤ M) (hnb : ∀ z, ‖b z‖ ≤ M)
    (hab : ∀ z, ‖a z*b z-1‖ ≤ ε) (hba : ∀ z, ‖b z*a z-1‖ ≤ ε)
    (hsmall : 4*(ε*indexErrorConstant M)^2<1) :
    Continuous fun z => correctedColumn m (a z) (b z) := by
  apply continuous_idemFix_comp (continuous_compressedColumn ha hb m)
  intro z
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (compressedColumn_defect hm (hra z) (hrb z) hM hOne hε (hna z) (hnb z) (hab z) (hba z)) (by norm_num)) hsmall

theorem correctedColumn_class_constant {Z : Type*} [TopologicalSpace Z] [PreconnectedSpace Z]
    {m r : ℕ} (a b : Z → Laurent A) (ha : Continuous a) (hb : Continuous b)
    (hm : 4*r ≤ m) (hra : ∀ z, radius (a z) r) (hrb : ∀ z, radius (b z) r)
    {M ε : ℝ} (hM : 0 ≤ M) (hOne : ‖(1:A)‖ ≤ M) (hε : 0 ≤ ε)
    (hna : ∀ z, ‖a z‖ ≤ M) (hnb : ∀ z, ‖b z‖ ≤ M)
    (hab : ∀ z, ‖a z*b z-1‖ ≤ ε) (hba : ∀ z, ‖b z*a z-1‖ ≤ ε)
    (hsmall : 4*(ε*indexErrorConstant M)^2<1)
    (J : A) (hJ : star J=J) (hJJ : J*J=1)
    (hAdj : ∀ (z : Z) (k : ℤ), star (coeff (a z) (-k))*J=J*coeff (b z) k)
    (hAdj' : ∀ (z : Z) (k : ℤ), star (coeff (b z) (-k))*J=J*coeff (a z) k)
    (x y : Z) :
    Witt.ofData (HermitianFormData.projectionForm (correctedColumn m (a x) (b x))
        (Cut.signedPairing (diag m J))
        (correctedColumn_idem hm (hra x) (hrb x) hM hOne hε (hna x) (hnb x) (hab x) (hba x) hsmall)
        (Cut.signedPairing_star _ (diag_star m J hJ)) (Cut.signedPairing_sq _ (diag_sq m J hJJ))
        (correctedColumn_orthogonal m (a x) (b x) J hJ (hAdj x)
          (hAdj' x))) =
      Witt.ofData (HermitianFormData.projectionForm (correctedColumn m (a y) (b y))
        (Cut.signedPairing (diag m J))
        (correctedColumn_idem hm (hra y) (hrb y) hM hOne hε (hna y) (hnb y) (hab y) (hba y) hsmall)
        (Cut.signedPairing_star _ (diag_star m J hJ)) (Cut.signedPairing_sq _ (diag_sq m J hJJ))
        (correctedColumn_orthogonal m (a y) (b y) J hJ (hAdj y)
          (hAdj' y))) := by
  let hCS : ContinuousStar (Matrix (Fin m) (Fin m) A) := ⟨continuous_id.matrix_conjTranspose⟩
  exact @projectionForm_class_constant (Matrix (Fin m) (Fin m) A)
    inferInstance inferInstance inferInstance inferInstance inferInstance hCS
    (Fin 3) inferInstance inferInstance Z inferInstance inferInstance
    (fun z => correctedColumn m (a z) (b z))
    (correctedColumn_continuous a b ha hb hm hra hrb hM hOne hε hna hnb hab hba hsmall)
    (Cut.signedPairing (diag m J)) (fun z => correctedColumn_idem hm (hra z) (hrb z) hM hOne hε
      (hna z) (hnb z) (hab z) (hba z) hsmall)
    (Cut.signedPairing_star _ (diag_star m J hJ)) (Cut.signedPairing_sq _ (diag_sq m J hJJ))
    (fun z => correctedColumn_orthogonal m (a z) (b z) J hJ (hAdj z)
      (hAdj' z)) x y

omit [StarRing A] [StarModule ℝ A] [ContinuousStar A] in
theorem compressedColumn_monomial_pos {m : ℕ} (hm : 0 < m)
    {p : A} (hp : p*p=p) :
    compressedColumn m (monomial p 1) (monomial p (-1))=diagonal ![0,0,1-first m p] := by
  rw [compressedColumn,finite_monomial_pos,finite_monomial_neg]
  exact leftCompress_positive m hm hp

omit [StarRing A] [StarModule ℝ A] [ContinuousStar A] in
theorem compressedColumn_monomial_neg {m : ℕ} (hm : 0 < m)
    {p : A} (hp : p*p=p) :
    compressedColumn m (monomial p (-1)) (monomial p 1)=diagonal ![first m p,0,1] := by
  rw [compressedColumn,finite_monomial_neg,finite_monomial_pos]
  exact leftCompress_negative m hm hp

omit [ContinuousStar A] [StarModule ℝ A] in
theorem correctedColumn_monomial_pos {m : ℕ} (hm : 0 < m)
    (p J : A) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p) :
    correctedColumn m (monomial p 1) (monomial p (-1))=
      (endpointPositive m p J hp hJ hJJ hpJ).projection := by
  unfold correctedColumn
  rw [compressedColumn_monomial_pos hm hp]
  change idemFix (endpointPositive m p J hp hJ hJJ hpJ).projection=_
  exact idemFix_of_idem (endpointPositive m p J hp hJ hJJ hpJ).projection_sq

omit [ContinuousStar A] [StarModule ℝ A] in
theorem correctedColumn_monomial_neg {m : ℕ} (hm : 0 < m)
    (p J : A) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p) :
    correctedColumn m (monomial p (-1)) (monomial p 1)=
      (endpointNegative m p J hp hJ hJJ hpJ).projection := by
  unfold correctedColumn
  rw [compressedColumn_monomial_neg hm hp]
  change idemFix (endpointNegative m p J hp hJ hJJ hpJ).projection=_
  exact idemFix_of_idem (endpointNegative m p J hp hJ hJJ hpJ).projection_sq

omit [CompleteSpace A] [StarRing A] [StarModule ℝ A] [ContinuousStar A] in
theorem compressedColumn_one (m : ℕ) :
    compressedColumn m (1 : Laurent A) 1=diagonal ![0,0,1] := by
  rw [compressedColumn,finite_one]
  have h : Column.proj (1 : Matrix (Fin (m+m)) (Fin (m+m)) A) 1=Column.third _ := by
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp [Column.proj,Column.col,Column.row,vecMulVec,Column.third,Matrix.single]
  rw [h]
  ext i j : 1
  fin_cases i <;> fin_cases j <;> simp [leftCompress,Column.third,Matrix.single,one_submatrix]

omit [CompleteSpace A] [ContinuousStar A] [StarModule ℝ A] in
theorem correctedColumn_one (m : ℕ) (J : A) (hJ : star J=J) (hJJ : J*J=1) :
    correctedColumn m (1 : Laurent A) 1=(endpointReference m J hJ hJJ).projection := by
  unfold correctedColumn
  rw [compressedColumn_one]
  change idemFix (endpointReference m J hJ hJJ).projection=_
  exact idemFix_of_idem (endpointReference m J hJ hJJ).projection_sq

theorem monomial_witt_null_of_laurent_homotopy {m r : ℕ} (hm₀ : 0 < m)
    (a b : I → Laurent A) (ha : Continuous a) (hb : Continuous b)
    (hm : 4*r ≤ m) (hra : ∀ z, radius (a z) r) (hrb : ∀ z, radius (b z) r)
    {M ε : ℝ} (hM : 0 ≤ M) (hOne : ‖(1:A)‖ ≤ M) (hε : 0 ≤ ε)
    (hna : ∀ z, ‖a z‖ ≤ M) (hnb : ∀ z, ‖b z‖ ≤ M)
    (hab : ∀ z, ‖a z*b z-1‖ ≤ ε) (hba : ∀ z, ‖b z*a z-1‖ ≤ ε)
    (hsmall : 4*(ε*indexErrorConstant M)^2<1)
    (p J : A) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1) (hpJ : star p*J=J*p)
    (hAdj : ∀ (z : I) (k : ℤ), star (coeff (a z) (-k))*J=J*coeff (b z) k)
    (hAdj' : ∀ (z : I) (k : ℤ), star (coeff (b z) (-k))*J=J*coeff (a z) k)
    (ha₀ : a 0=monomial p 1) (hb₀ : b 0=monomial p (-1))
    (ha₁ : a 1=1) (hb₁ : b 1=1) :
    Witt.ofData (oneDimForm p J hp hJ hJJ hpJ)=0 := by
  let P := fun z => HermitianFormData.projectionForm (correctedColumn m (a z) (b z))
    (Cut.signedPairing (diag m J))
    (correctedColumn_idem hm (hra z) (hrb z) hM hOne hε (hna z) (hnb z) (hab z) (hba z) hsmall)
    (Cut.signedPairing_star _ (diag_star m J hJ))
    (Cut.signedPairing_sq _ (diag_sq m J hJJ))
    (correctedColumn_orthogonal m (a z) (b z) J hJ (hAdj z) (hAdj' z))
  have h : Witt.ofData (P 0)=Witt.ofData (P 1) :=
    correctedColumn_class_constant a b ha hb hm hra hrb hM hOne hε hna hnb hab hba hsmall
      J hJ hJJ hAdj hAdj' 0 1
  have h₀ : (P 0).projection=(endpointPositive m p J hp hJ hJJ hpJ).projection := by
    change correctedColumn m (a 0) (b 0)=_
    rw [ha₀,hb₀,correctedColumn_monomial_pos hm₀ p J hp hJ hJJ hpJ]
  have h₁ : (P 1).projection=(endpointReference m J hJ hJJ).projection := by
    change correctedColumn m (a 1) (b 1)=_
    rw [ha₁,hb₁,correctedColumn_one]
  have h₀' : P 0=endpointPositive m p J hp hJ hJJ hpJ := by
    apply HermitianFormData.ext' h₀
    · change Cut.signedPairing (diag m J)*(P 0).projection=
        Cut.signedPairing (diag m J)*(endpointPositive m p J hp hJ hJJ hpJ).projection
      rw [h₀]
    · change (P 0).projection*Cut.signedPairing (diag m J)=
        (endpointPositive m p J hp hJ hJJ hpJ).projection*Cut.signedPairing (diag m J)
      rw [h₀]
  have h₁' : P 1=endpointReference m J hJ hJJ := by
    apply HermitianFormData.ext' h₁
    · change Cut.signedPairing (diag m J)*(P 1).projection=
        Cut.signedPairing (diag m J)*(endpointReference m J hJ hJJ).projection
      rw [h₁]
    · change (P 1).projection*Cut.signedPairing (diag m J)=
        (endpointReference m J hJ hJJ).projection*Cut.signedPairing (diag m J)
      rw [h₁]
  rw [h₀',h₁'] at h
  have hclass := endpointPositive_class m p J hp hJ hJJ hpJ
  rw [h,sub_self,eq_comm,neg_eq_zero] at hclass
  let k : Fin m := ⟨0,hm₀⟩
  rw [endpointPart_corner m k rfl p J hp hJ hJJ hpJ] at hclass
  exact (Witt.matrixCornerEquiv (R := A) k).injective (hclass.trans (map_zero _).symm)

end HermitianCompress

end Novikov.BottIndex
