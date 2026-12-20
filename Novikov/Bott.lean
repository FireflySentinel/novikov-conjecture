module

public import NovikovDefinitions.BottLine
public import Novikov.BottSupport
public import Novikov.Column
public import Novikov.Correction
public import Novikov.WittProjection

@[expose] public section

noncomputable section

open scoped Classical Matrix
open Matrix WithLp Bost

namespace Novikov.Cut

theorem ramp_nonneg (x : ℝ) : 0 ≤ ramp x := le_max_left _ _

theorem ramp_le_one (x : ℝ) : ramp x ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

theorem ramp_eq_zero {x : ℝ} (hx : x ≤ 0) : ramp x = 0 :=
  max_eq_left ((min_le_right _ _).trans hx)

theorem ramp_eq_one {x : ℝ} (hx : 1 ≤ x) : ramp x = 1 := by
  unfold ramp
  rw [min_eq_left hx, max_eq_right zero_le_one]

def eta (δ t : ℝ) : ℝ := ramp ((3 * δ - |t|) / δ)

theorem chi_of_ge {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) : chi δ t = 0 :=
  ramp_eq_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by positivity))

theorem chi_of_le {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ -δ) : chi δ t = 1 :=
  ramp_eq_one (by rw [le_div_iff₀ (by positivity)]; linarith)

theorem eta_of_ge {δ t : ℝ} (hδ : 0 < δ) (ht : 3 * δ ≤ |t|) : eta δ t = 0 :=
  ramp_eq_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) hδ.le)

theorem eta_of_le {δ t : ℝ} (hδ : 0 < δ) (ht : |t| ≤ 2 * δ) : eta δ t = 1 :=
  ramp_eq_one (by rw [le_div_iff₀ hδ]; linarith)

theorem continuous_ramp : Continuous ramp :=
  continuous_const.max (continuous_const.min continuous_id)

theorem continuous_chi {δ : ℝ} : Continuous (chi δ) :=
  continuous_ramp.comp ((continuous_const.sub continuous_id).div_const _)

theorem continuous_eta {δ : ℝ} : Continuous (eta δ) :=
  continuous_ramp.comp ((continuous_const.sub continuous_abs).div_const _)

theorem continuous_loop : Continuous loop := by
  unfold loop
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_const.mul
      (continuous_ramp.comp ((continuous_id.add continuous_const).div_const _)))).mul continuous_const)

theorem loop_norm (x : ℝ) : ‖loop x‖ = 1 := by
  simp [loop,Complex.norm_exp,Complex.mul_re]

theorem loop_of_le {x : ℝ} (hx : x ≤ -1) : loop x = 1 := by
  unfold loop
  rw [ramp_eq_zero (by linarith : (x+1)/2 ≤ 0)]
  simp

theorem loop_of_ge {x : ℝ} (hx : 1 ≤ x) : loop x = 1 := by
  unfold loop
  rw [ramp_eq_one (by linarith : 1 ≤ (x+1)/2)]
  push_cast
  simp only [mul_one]
  rw [show (2:ℂ) * (Real.pi : ℂ) * Complex.I = 2 * (Real.pi : ℂ) * Complex.I by rfl]
  exact Complex.exp_two_pi_mul_I

variable {R : Type*} [Ring R] [Algebra ℂ R] [StarRing R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def realDiagonal (d : ι → ℝ) : Matrix ι ι R :=
  Matrix.diagonal fun i => algebraMap ℂ R (d i : ℂ)

def sharp (J a : Matrix ι ι R) : Matrix ι ι R := J * aᴴ * J

def clutchArgument (v : Matrix ι ι R) (D : ι → ℝ) (ξ : ℝ) : Matrix ι ι R :=
  1 + (loop ξ - 1) • (realDiagonal D * v)

def cutProjection (J v : Matrix ι ι R) (D : ι → ℝ) (ξ : ℝ) :
    Matrix (Fin 3) (Fin 3) (Matrix ι ι R) :=
  Column.proj (clutchArgument v D ξ) (sharp J (clutchArgument v D ξ))

def cutStage (J v : Matrix ι ι R) (D H : ι → ℝ) (ξ : ℝ) :
    Matrix (Fin 3) (Fin 3) (Matrix ι ι R) :=
  Column.third (Matrix ι ι R) +
    Matrix.diagonal (fun _ => realDiagonal H) *
      (cutProjection J v D ξ - Column.third (Matrix ι ι R)) *
    Matrix.diagonal (fun _ => realDiagonal H)

theorem cutStage_apply (J v : Matrix ι ι R) (D H : ι → ℝ) (ξ : ℝ)
    (s q : Fin 3) (i k : ι) :
    cutStage J v D H ξ s q i k =
      Column.third (Matrix ι ι R) s q i k +
      (algebraMap ℂ R (H i : ℂ)) *
        ((cutProjection J v D ξ - Column.third (Matrix ι ι R)) s q i k) *
        algebraMap ℂ R (H k : ℂ) := by
  simp [cutStage, Matrix.diagonal_mul, Matrix.mul_diagonal, realDiagonal]

theorem cutStage_inactive (J v : Matrix ι ι R) (D H : ι → ℝ) (ξ : ℝ)
    (s q : Fin 3) (i k : ι) (h : H i = 0 ∨ H k = 0) :
    cutStage J v D H ξ s q i k = Column.third (Matrix ι ι R) s q i k := by
  rw [cutStage_apply]
  rcases h with h | h <;> simp [h]

theorem cutStage_scalar_loop (J v : Matrix ι ι R) (D H : ι → ℝ) (ξ : ℝ)
    (hJ : J * J = 1) (hloop : loop ξ = 1) :
    cutStage J v D H ξ = Column.third (Matrix ι ι R) := by
  have hd : sharp J (1 : Matrix ι ι R) = 1 := by simp [sharp,hJ]
  have ha : clutchArgument v D ξ = 1 := by simp [clutchArgument,hloop]
  have hF : cutProjection J v D ξ = Column.third (Matrix ι ι R) := by
    rw [cutProjection,ha,hd]
    ext s q
    fin_cases s <;> fin_cases q <;>
      simp [Column.proj, Column.col, Column.row, Column.third, Matrix.single, vecMulVec]
  simp [cutStage,hF]

variable {G : Type*} [Group G]

def cutTower (v J : Matrix ι ι R) (z : ι → EFin G) (m : ℕ)
    (ξ t : ℕ → ℝ) (shift : ℝ) :
    (n : ℕ) → Matrix (IndexCopies ι n) (IndexCopies ι n) R
  | 0 => v
  | n+1 => Matrix.comp _ _ _ _ _ (cutStage (blockPairing J n)
      (cutTower v J z m ξ t shift n)
      (fun i => chi (delta m) (t (n+1) - shift * gap (z (original n i)) (n+1)))
      (fun i => eta (delta m) (t (n+1) - shift * gap (z (original n i)) (n+1)))
      (ξ (n+1)))


section Propagation

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [CompleteSpace A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [CStarRing A] [StarModule ℂ A]
  {α : IsometricAction ℂ G A} [α.PreservesStar]
  {z : ι → EFin G}

local notation "B" => CutAlgebra α

omit [Fintype ι] [DecidableEq ι] [StarRing A] [CStarRing A] [StarModule ℂ A] [α.PreservesStar] in
theorem real_smul_eq_complex_smul (r : ℝ) (b : Matrix ι ι B) :
    r • b = (r : ℂ) • b := by
  rw [← IsScalarTower.algebraMap_smul ℂ r b]
  rfl

omit [Fintype ι] [DecidableEq ι] [StarRing A] [CStarRing A] [StarModule ℂ A] [α.PreservesStar] in
theorem propagates_real_smul {r : ℝ} {M : Matrix ι ι B} (c : ℝ)
    (h : Propagates z r M) : Propagates z r (c • M) := by
  rw [real_smul_eq_complex_smul]
  exact matrixSupported_smul _ h

omit [StarRing A] [CStarRing A] [StarModule ℂ A] [α.PreservesStar] in
theorem propagates_clutchArgument {r : ℝ} (hr : 0 ≤ r) {v : Matrix ι ι B}
    (hv : Propagates z r v) (D : ι → ℝ) (ξ : ℝ) :
    Propagates z r (clutchArgument v D ξ) := by
  have hD : Propagates z 0 (realDiagonal D : Matrix ι ι B) :=
    propagates_diag z fun i => (D i : ℂ)
  have hprod := propagates_mul hD hv
  rw [zero_add] at hprod
  exact propagates_add (propagates_mono hr (propagates_one z))
    (matrixSupported_smul _ hprod)

omit [DecidableEq ι] in
theorem propagates_sharp {r : ℝ} {v J : Matrix ι ι B}
    (hv : Propagates z r v) (hJ : Propagates z 0 J) : Propagates z r (sharp J v) := by
  simpa [sharp] using propagates_mul (propagates_mul hJ (propagates_star hv)) hJ

omit [StarRing A] [CStarRing A] [StarModule ℂ A] [α.PreservesStar] in
theorem propagates_column {a d : Matrix ι ι B} {r : ℝ} (hr : 0 ≤ r)
    (ha : Propagates z r a) (hd : Propagates z r d) (s : Fin 3) :
    Propagates z (3*r) (Column.col a d s) := by
  have h1 := propagates_mono (by linarith : 0 ≤ r+r) (propagates_one (α := α) z)
  have hres := propagates_sub h1 (propagates_mul hd ha)
  have hhalf := propagates_real_smul (1/2) (propagates_mul ha hres)
  have hhalf' : Propagates z (3*r) ((1/2:ℝ) • (a * (1 - d*a))) :=
    propagates_mono (by linarith) hhalf
  fin_cases s
  · exact propagates_mono (by linarith) hres
  · exact hhalf'
  · exact propagates_add (propagates_mono (by linarith) ha) hhalf'

omit [StarRing A] [CStarRing A] [StarModule ℂ A] [α.PreservesStar] in
theorem propagates_row {a d : Matrix ι ι B} {r : ℝ} (hr : 0 ≤ r)
    (ha : Propagates z r a) (hd : Propagates z r d) (s : Fin 3) :
    Propagates z (3*r) (Column.row a d s) := by
  have h1 := propagates_mono (by linarith : 0 ≤ r+r) (propagates_one (α := α) z)
  have hres := propagates_sub h1 (propagates_mul hd ha)
  have hhalf := propagates_real_smul (1/2) (propagates_mul hres hd)
  have hhalf' : Propagates z (3*r) ((1/2:ℝ) • ((1 - d*a)*d)) :=
    propagates_mono (by linarith) hhalf
  fin_cases s
  · exact propagates_mono (by linarith) hres
  · exact propagates_neg hhalf'
  · exact propagates_add (propagates_mono (by linarith) hd) hhalf'

theorem propagates_cutProjection {v J : Matrix ι ι B} {r : ℝ} (hr : 0 ≤ r)
    (hv : Propagates z r v) (hJ : Propagates z 0 J) (D : ι → ℝ) (ξ : ℝ)
    (s q : Fin 3) :
    Propagates z (6*r) (cutProjection J v D ξ s q) := by
  let a := clutchArgument v D ξ
  let d := sharp J a
  have ha : Propagates z r a := propagates_clutchArgument hr hv D ξ
  have hd : Propagates z r d := propagates_sharp ha hJ
  exact propagates_mono (by linarith) (propagates_mul (propagates_column hr ha hd s)
    (propagates_row hr ha hd q))

omit [StarRing A] [CStarRing A] [StarModule ℂ A] [α.PreservesStar] in
theorem propagates_third (s q : Fin 3) :
    Propagates z 0 (Column.third (Matrix ι ι B) s q) := by
  by_cases h : 2 = s ∧ 2 = q
  · rw [Column.third,Matrix.single_apply,ite_eq_left h]
    exact propagates_one z
  · rw [Column.third,Matrix.single_apply,ite_eq_right h]
    exact matrixSupported_zero _

theorem propagates_cutStage {v J : Matrix ι ι B} {r : ℝ} (hr : 0 ≤ r)
    (hv : Propagates z r v) (hJ : Propagates z 0 J) (D H : ι → ℝ) (ξ : ℝ) :
    Propagates (fun p : Fin 3 × ι => z p.2) (6*r)
      (Matrix.comp _ _ _ _ _ (cutStage J v D H ξ)) := by
  rintro ⟨s,i⟩ ⟨q,k⟩
  have hthird := propagates_mono (by linarith : 0 ≤ 6*r) (propagates_third (α := α) (z := z) s q)
  have hF := propagates_cutProjection hr hv hJ D ξ s q
  have hH : Propagates z 0 (realDiagonal H : Matrix ι ι B) := propagates_diag z _
  have hmul := propagates_mul (propagates_mul hH (propagates_sub hF hthird)) hH
  have hmul' : Propagates z (6*r) (realDiagonal H *
      (cutProjection J v D ξ s q - Column.third (Matrix ι ι B) s q) * realDiagonal H) := by
    simpa using hmul
  have hcut := propagates_add hthird hmul'
  have he : (cutStage J v D H ξ) s q =
      Column.third (Matrix ι ι B) s q +
        realDiagonal H * (cutProjection J v D ξ s q - Column.third (Matrix ι ι B) s q) *
          realDiagonal H := by
    simp [cutStage,Matrix.diagonal_mul,Matrix.mul_diagonal]
  exact (he ▸ hcut) i k

end Propagation

section Isolation

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [CompleteSpace A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [CStarRing A] [StarModule ℂ A]
  {α : IsometricAction ℂ G A} [α.PreservesStar] {κ : Type*} {orig : ι → κ} {E : Set κ}

local notation "B" => CutAlgebra α

omit [DecidableEq ι] [StarRing A] [CStarRing A] [StarModule ℂ A] [α.PreservesStar] in
omit [Fintype ι] in
theorem isolated_sub {M N : Matrix ι ι B} (hM : Isolated orig E M)
    (hN : Isolated orig E N) : Isolated orig E (M - N) := by
  rw [sub_eq_add_neg]
  exact isolated_add hM (isolated_neg hN)

omit [Fintype ι] [DecidableEq ι] [StarRing A] [CStarRing A] [StarModule ℂ A] [α.PreservesStar] in
theorem isolated_real_smul {M : Matrix ι ι B} (c : ℝ) (hM : Isolated orig E M) :
    Isolated orig E (c • M) := by
  rw [real_smul_eq_complex_smul]
  exact isolated_smul _ hM

omit [StarRing A] [CStarRing A] [StarModule ℂ A] [α.PreservesStar] in
theorem isolated_clutchArgument {v : Matrix ι ι B} (hv : Isolated orig E v)
    (D : ι → ℝ) (ξ : ℝ) : Isolated orig E (clutchArgument v D ξ) :=
  isolated_add (isolated_one orig E)
    (isolated_smul _ (isolated_mul (isolated_diag orig E _) hv))

omit [DecidableEq ι] in
theorem isolated_sharp {J v : Matrix ι ι B} (hJ : Isolated orig E J) (hv : Isolated orig E v) :
    Isolated orig E (sharp J v) :=
  isolated_mul (isolated_mul hJ (isolated_star hv)) hJ

omit [StarRing A] [CStarRing A] [StarModule ℂ A] [α.PreservesStar] in
theorem isolated_column {a d : Matrix ι ι B} (ha : Isolated orig E a) (hd : Isolated orig E d)
    (s : Fin 3) : Isolated orig E (Column.col a d s) := by
  have hres := isolated_sub (isolated_one orig E) (isolated_mul hd ha)
  have hhalf := isolated_real_smul (1/2) (isolated_mul ha hres)
  fin_cases s
  · exact hres
  · exact hhalf
  · exact isolated_add ha hhalf

omit [StarRing A] [CStarRing A] [StarModule ℂ A] [α.PreservesStar] in
theorem isolated_row {a d : Matrix ι ι B} (ha : Isolated orig E a) (hd : Isolated orig E d)
    (s : Fin 3) : Isolated orig E (Column.row a d s) := by
  have hres := isolated_sub (isolated_one orig E) (isolated_mul hd ha)
  have hhalf := isolated_real_smul (1/2) (isolated_mul hres hd)
  fin_cases s
  · exact hres
  · exact isolated_neg hhalf
  · exact isolated_add hd hhalf

theorem isolated_cutProjection {J v : Matrix ι ι B} (hJ : Isolated orig E J)
    (hv : Isolated orig E v) (D : ι → ℝ) (ξ : ℝ) (s q : Fin 3) :
    Isolated orig E (cutProjection J v D ξ s q) := by
  let a := clutchArgument v D ξ
  let d := sharp J a
  have ha : Isolated orig E a := isolated_clutchArgument hv D ξ
  have hd : Isolated orig E d := isolated_sharp hJ ha
  exact isolated_mul (isolated_column ha hd s) (isolated_row ha hd q)

omit [StarRing A] [CStarRing A] [StarModule ℂ A] [α.PreservesStar] in
theorem isolated_third (s q : Fin 3) :
    Isolated orig E (Column.third (Matrix ι ι B) s q) := by
  by_cases h : 2 = s ∧ 2 = q
  · rw [Column.third,Matrix.single_apply,ite_eq_left h]
    exact isolated_one orig E
  · rw [Column.third,Matrix.single_apply,ite_eq_right h]
    exact isolated_zero orig E

theorem isolated_cutStage {J v : Matrix ι ι B} (hJ : Isolated orig E J)
    (hv : Isolated orig E v) (D H : ι → ℝ) (ξ : ℝ) :
    Isolated (fun p : Fin 3 × ι => orig p.2) E (Matrix.comp _ _ _ _ _ (cutStage J v D H ξ)) := by
  rintro ⟨s,i⟩ ⟨q,k⟩ h
  have hF := isolated_cutProjection hJ hv D ξ s q
  have hthird := isolated_third (α := α) (orig := orig) (E := E) s q
  have hH : Isolated orig E (realDiagonal H : Matrix ι ι B) := isolated_diag orig E _
  have hcut := isolated_add hthird (isolated_mul (isolated_mul hH (isolated_sub hF hthird)) hH)
  have he : (cutStage J v D H ξ) s q =
      Column.third (Matrix ι ι B) s q +
        realDiagonal H * (cutProjection J v D ξ s q - Column.third (Matrix ι ι B) s q) *
          realDiagonal H := by
    simp [cutStage,Matrix.diagonal_mul,Matrix.mul_diagonal]
  rw [Matrix.comp_apply,he]
  exact hcut i k h

theorem cutStage_newIsolation (J v : Matrix ι ι B) (D H : ι → ℝ) (ξ : ℝ)
    (hH : ∀ i, orig i ∈ E → H i = 0) :
    Isolated (fun p : Fin 3 × ι => orig p.2) E (Matrix.comp _ _ _ _ _ (cutStage J v D H ξ)) := by
  rintro ⟨s,i⟩ ⟨q,k⟩ h
  have hinactive : H i = 0 ∨ H k = 0 := h.elim (fun hi => Or.inl (hH i hi)) (fun hk => Or.inr (hH k hk))
  rw [Matrix.comp_apply,cutStage_inactive _ _ _ _ _ _ _ _ _ hinactive]
  exact isolated_third (α := α) (orig := orig) (E := E) s q i k h

end Isolation

section Tower

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [CompleteSpace A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [CStarRing A] [StarModule ℂ A]
  {α : IsometricAction ℂ G A} [α.PreservesStar] {z : ι → EFin G}

local notation "B" => CutAlgebra α

omit [DecidableEq ι] [StarRing A] [CStarRing A] [StarModule ℂ A] [α.PreservesStar] in
omit [Fintype ι] in
theorem blockPairing_propagates {J : Matrix ι ι B} (hJ : Propagates z 0 J) :
    ∀ n, Propagates (fun i => z (original n i)) 0 (blockPairing J n) := by
  intro n
  induction n with
  | zero => exact hJ
  | succ n ih =>
    rintro ⟨s,i⟩ ⟨q,k⟩
    rw [blockPairing,Matrix.comp_apply,Matrix.diagonal_apply]
    split
    · rename_i he
      change s = q at he
      subst q
      fin_cases s
      · exact ih i k
      · exact propagates_neg ih i k
      · exact ih i k
    · exact entry_zero _

omit [Fintype ι] [DecidableEq ι] [StarRing A] [CStarRing A] [StarModule ℂ A] [α.PreservesStar] in
theorem isolated_mono {κ : Type*} {orig : ι → κ} {E F : Set κ}
    (hEF : E ⊆ F) {M : Matrix ι ι B} (hM : Isolated orig F M) : Isolated orig E M :=
  fun i k h => hM i k (h.imp (fun a => hEF a) (fun a => hEF a))

omit [DecidableEq ι] [StarRing A] [CStarRing A] [StarModule ℂ A] [α.PreservesStar] in
omit [Fintype ι] in
theorem blockPairing_isolated {κ : Type*} {orig : ι → κ} {E : Set κ}
    {J : Matrix ι ι B} (hJ : Isolated orig E J) :
    ∀ n, Isolated (fun i => orig (original n i)) E (blockPairing J n) := by
  intro n
  induction n with
  | zero => exact hJ
  | succ n ih =>
    rintro ⟨s,i⟩ ⟨q,k⟩ h
    rw [blockPairing,Matrix.comp_apply,Matrix.diagonal_apply]
    split
    · rename_i he
      change s = q at he
      subst q
      fin_cases s
      · exact ih i k h
      · exact isolated_neg ih i k h
      · exact ih i k h
    · exact ⟨rfl,fun _ => rfl⟩

theorem cutTower_propagates {J v : Matrix ι ι B} {r : ℝ} (hr : 0 ≤ r)
    (hJ : Propagates z 0 J) (hv : Propagates z r v)
    (m : ℕ) (ξ t : ℕ → ℝ) (shift : ℝ) :
    ∀ n, Propagates (fun i => z (original n i)) (6^n*r) (cutTower v J z m ξ t shift n) := by
  intro n
  induction n with
  | zero => rw [pow_zero,one_mul]; exact hv
  | succ n ih =>
    rw [cutTower,pow_succ,mul_comm _ (6:ℝ),mul_assoc]
    exact propagates_cutStage (mul_nonneg (by positivity) hr) ih (blockPairing_propagates hJ n) _ _ _

theorem cutTower_inactive {J v : Matrix ι ι B}
    (hJ : Isolated z Set.univ J) {m : ℕ} (hm : 0 < m) (ξ t : ℕ → ℝ) :
    ∀ n j, j ∈ Finset.Icc 1 n →
      Isolated (fun i => z (original n i))
        {w | 3 * delta m ≤ |t j - gap w j|} (cutTower v J z m ξ t 1 n) := by
  intro n
  induction n with
  | zero =>
    intro j hj
    simp at hj
  | succ n ih =>
    intro j hj
    rw [cutTower]
    have hδ : 0 < delta m := by unfold delta; positivity
    have hJ' := blockPairing_isolated (isolated_mono
      (Set.subset_univ {w : EFin G | 3 * delta m ≤ |t j - gap w j|}) hJ) n
    by_cases he : j = n+1
    · subst j
      apply cutStage_newIsolation (orig := fun i : IndexCopies ι n => z (original n i))
      intro i hi
      apply eta_of_ge hδ
      simpa using hi
    · have hj' : j ∈ Finset.Icc 1 n := by
        have h := Finset.mem_Icc.mp hj
        exact Finset.mem_Icc.mpr ⟨h.1, by omega⟩
      exact isolated_cutStage hJ' (ih j hj') _ _ _

theorem cutTower_match {J v : Matrix ι ι B} {m : ℕ} (hm : 0 < m)
    {r : ℝ} (hr : 0 ≤ r) (hsmall : 6^m*r < delta m / m)
    (hJ : Propagates z 0 J) (hJs : Isolated z Set.univ J)
    (hv : Propagates z r v) (ξ t : ℕ → ℝ) :
    MatrixSupported (MatchSet (fun i => z (original m i)) (m := m) t)
      (cutTower v J z m ξ t 1 m) := by
  apply window_to_match (orig := fun i => z (original m i)) (z := id) (r := 6^m*r)
    (cutTower_propagates hr hJ hv m ξ t 1 m) hsmall
  exact cutTower_inactive hJs hm ξ t m

end Tower

section ClutchClass

variable [StarModule ℂ R]

def splitScalar (p : Matrix ι ι R) (hp : p * p = p) :
    ℂ × ℂ →ₐ[ℂ] Matrix ι ι R where
  toFun x := x.1 • p + x.2 • (1-p)
  map_one' := by simp
  map_zero' := by simp
  map_add' x y := by simp [add_smul]; abel
  map_mul' x y := by
    have h₁ : p * (1-p) = 0 := by rw [mul_sub,mul_one,hp,sub_self]
    have h₂ : (1-p) * p = 0 := by rw [sub_mul,one_mul,hp,sub_self]
    have h₃ : (1-p) * (1-p) = 1-p := by rw [sub_mul,one_mul,h₁,sub_zero]
    simp only [Prod.fst_mul,Prod.snd_mul,add_mul,mul_add,smul_mul_smul_comm,
      hp,h₁,h₂,h₃,smul_zero,zero_add,add_zero]
  commutes' c := by
    change c • p + c • (1-p) = algebraMap ℂ _ c
    rw [← smul_add,add_sub_cancel,Algebra.algebraMap_eq_smul_one]

omit [StarRing R] [StarModule ℂ R] in
theorem clutchArgument_constant (p : Matrix ι ι R) (hp : p * p = p) (d : ℝ) (ξ : ℝ) :
    clutchArgument p (fun _ => d) ξ = splitScalar p hp (1 + (d : ℂ)*(loop ξ-1), 1) := by
  have hdiag : realDiagonal (R := R) (fun _ : ι => d) = (d:ℂ) • (1 : Matrix ι ι R) := by
    ext i k
    by_cases hik : i = k <;> simp [realDiagonal,hik,
      Algebra.algebraMap_eq_smul_one]
  unfold clutchArgument
  rw [hdiag,smul_mul_assoc,one_mul, smul_smul, mul_comm (loop ξ - 1)]
  change 1 + ((d : ℂ)*(loop ξ-1)) • p = (1 + (d : ℂ)*(loop ξ-1)) • p + (1:ℂ) • (1-p)
  simp only [add_smul,one_smul]
  abel

theorem splitScalar_sharp (p J : Matrix ι ι R) (hp : p*p=p) (hJJ : J*J=1)
    (hpJ : pᴴ * J = J * p) (a b : ℂ) :
    sharp J (splitScalar p hp (a,b)) = splitScalar p hp (star a,star b) := by
  have hp' : sharp J p = p := by
    rw [sharp,mul_assoc,hpJ,← mul_assoc,hJJ,one_mul]
  have hp'' : J*pᴴ*J = p := hp'
  have hc' : sharp J (1-p) = 1-p := by
    simp [sharp,Matrix.conjTranspose_sub,Matrix.conjTranspose_one,hJJ,mul_sub,sub_mul,hp'']
  change sharp J (a • p + b • (1-p)) = star a • p + star b • (1-p)
  simp only [sharp,Matrix.conjTranspose_add,Matrix.conjTranspose_smul,mul_add,
    add_mul,mul_smul_comm,smul_mul_assoc]
  rw [show J*pᴴ*J=p from hp',show J*(1-p)ᴴ*J=1-p from hc']

theorem column_natural {S T : Type*} [Ring S] [Ring T] [Algebra ℂ S] [Algebra ℂ T]
    (f : S →ₐ[ℂ] T) (a d : S) (i : Fin 3) :
    f (Column.col a d i) = Column.col (f a) (f d) i := by
  have hf (c : ℝ) (x : S) : f (c • x) = c • f x := by
    rw [← IsScalarTower.algebraMap_smul ℂ c x, map_smul,
      IsScalarTower.algebraMap_smul]
  fin_cases i <;> simp [Column.col,hf]

theorem row_natural {S T : Type*} [Ring S] [Ring T] [Algebra ℂ S] [Algebra ℂ T]
    (f : S →ₐ[ℂ] T) (a d : S) (i : Fin 3) :
    f (Column.row a d i) = Column.row (f a) (f d) i := by
  have hf (c : ℝ) (x : S) : f (c • x) = c • f x := by
    rw [← IsScalarTower.algebraMap_smul ℂ c x, map_smul,
      IsScalarTower.algebraMap_smul]
  fin_cases i <;> simp [Column.row,hf]

theorem proj_natural {S T : Type*} [Ring S] [Ring T] [Algebra ℂ S] [Algebra ℂ T]
    (f : S →ₐ[ℂ] T) (a d : S) :
    (Column.proj a d).map f = Column.proj (f a) (f d) := by
  ext i j
  simp [Column.proj,Matrix.vecMulVec_apply,column_natural,row_natural]

theorem scalarLine_idem (δ ξ t : ℝ) :
    scalarLine δ ξ t * scalarLine δ ξ t = scalarLine δ ξ t :=
  Column.proj_mul_self _ _

theorem scalarLine_split (p J : Matrix ι ι R) (hp : p*p=p) (hJJ : J*J=1)
    (hpJ : pᴴ*J=J*p) (δ ξ t : ℝ) (s q : Fin 3) :
    cutProjection J p (fun _ => chi δ t) ξ s q =
      scalarLine δ ξ t s q • p + Column.third ℂ s q • (1-p) := by
  let a : ℂ := 1 + (chi δ t : ℂ)*(loop ξ-1)
  let f := splitScalar p hp
  have harg : clutchArgument p (fun _ => chi δ t) ξ = f (a,1) :=
    clutchArgument_constant p hp _ _
  have hsharp : sharp J (f (a,1)) = f (star a,1) := by
    simpa using splitScalar_sharp p J hp hJJ hpJ a 1
  have hproj := congrArg (fun M : Matrix (Fin 3) (Fin 3) (Matrix ι ι R) => M s q)
    (proj_natural f (a,1) (star a,1))
  have h₁ : (Column.proj (a,(1:ℂ)) (star a,1) s q).1 = scalarLine δ ξ t s q := by
    have h := proj_natural (AlgHom.fst ℂ ℂ ℂ) (a,1) (star a,1)
    have h' := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M s q) h
    change (Column.proj (a,(1:ℂ)) (star a,1) s q).1 = Column.proj a (star a) s q at h'
    exact h'
  have h₂ : (Column.proj (a,(1:ℂ)) (star a,1) s q).2 = Column.third ℂ s q := by
    have hthird : Column.proj (1:ℂ) 1 = Column.third ℂ := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Column.proj,Column.col,Column.row,Column.third,Matrix.single,Matrix.vecMulVec]
    have h := proj_natural (AlgHom.snd ℂ ℂ ℂ) (a,1) (star a,1)
    have h' := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M s q) h
    change (Column.proj (a,(1:ℂ)) (star a,1) s q).2 = Column.proj 1 1 s q at h'
    rw [hthird] at h'
    exact h'
  change Column.proj (clutchArgument p (fun _ => chi δ t) ξ)
    (sharp J (clutchArgument p (fun _ => chi δ t) ξ)) s q = _
  rw [harg,hsharp,← hproj]
  change (Column.proj (a,(1:ℂ)) (star a,1) s q).1 • p +
      (Column.proj (a,(1:ℂ)) (star a,1) s q).2 • (1-p) = _
  rw [h₁,h₂]

end ClutchClass

section ColumnAdjoint

variable {D : Type*} [Ring D] [Algebra ℝ D] [StarRing D] [StarModule ℝ D]

theorem columnAdjoint_row (a d J : D) (had : star a * J = J*d)
    (hda : star d * J = J*a) (s : Fin 3) :
    star (Column.col a d s) * ![J,-J,J] s = J * Column.row a d s := by
  have hr : star (1-d*a) * J = J*(1-d*a) := by
    rw [star_sub,star_one,star_mul,sub_mul,one_mul,mul_assoc,hda,← mul_assoc,had,mul_assoc,mul_sub,mul_one]
  have h₁ : star (a*(1-d*a)) * J = J*((1-d*a)*d) := by
    rw [star_mul,mul_assoc,had,← mul_assoc,hr,mul_assoc]
  fin_cases s
  · exact hr
  · change star ((1/2:ℝ) • (a*(1-d*a))) * (-J) = J * (-((1/2:ℝ) • ((1-d*a)*d)))
    simp only [star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,mul_neg,h₁]
  · change star (a + (1/2:ℝ) • (a*(1-d*a))) * J =
      J * (d + (1/2:ℝ) • ((1-d*a)*d))
    simp only [star_add,star_smul,star_trivial,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,had,h₁]

theorem columnProj_orthogonal (a d J : D) (hJ : star J = J)
    (had : star a * J = J*d) (hda : star d * J = J*a) :
    star (Column.proj a d) * signedPairing J = signedPairing J * Column.proj a d := by
  let j : Fin 3 → D := ![J,-J,J]
  have hj (s : Fin 3) : star (j s) = j s := by
    fin_cases s <;> simp [j,hJ]
  have hc (s : Fin 3) : star (Column.col a d s) * j s = J * Column.row a d s :=
    columnAdjoint_row a d J had hda s
  have hc' (s : Fin 3) : star (Column.row a d s) * J = j s * Column.col a d s := by
    have he := congrArg star (hc s)
    simpa only [star_mul,star_star,hj,hJ] using he.symm
  ext s q
  change (Matrix.conjTranspose (Column.proj a d) * Matrix.diagonal j) s q =
    (Matrix.diagonal j * Column.proj a d) s q
  rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.conjTranspose_apply,
    Column.proj,Matrix.vecMulVec_apply,Matrix.vecMulVec_apply,star_mul,mul_assoc,hc,
    ← mul_assoc,hc',mul_assoc]

omit [Algebra ℝ D] [StarModule ℝ D] in
theorem signedPairing_star (J : D) (hJ : star J = J) :
    star (signedPairing J) = signedPairing J := by
  ext s q
  fin_cases s <;> fin_cases q <;> simp [signedPairing,Matrix.star_apply,hJ]

omit [Algebra ℝ D] [StarRing D] [StarModule ℝ D] in
theorem signedPairing_sq (J : D) (hJ : J*J=1) :
    signedPairing J * signedPairing J = 1 := by
  rw [signedPairing, Matrix.diagonal_mul_diagonal]
  ext s q
  fin_cases s <;> fin_cases q <;> simp [hJ]

end ColumnAdjoint

section ExactClutch

variable {D : Type*} [Ring D] [Algebra ℝ D]

theorem columnProj_of_inverse (a d : D) (had : a*d=1) (hda : d*a=1) :
    Column.proj a d = Column.third D := by
  ext s q
  fin_cases s <;> fin_cases q <;>
    simp [Column.proj,Column.col,Column.row,Column.third,Matrix.single,Matrix.vecMulVec,had,hda]

theorem loop_unitary (ξ : ℝ) : loop ξ * star (loop ξ) = 1 ∧ star (loop ξ) * loop ξ = 1 := by
  have he : loop ξ * star (loop ξ) = (‖loop ξ‖ : ℂ)^2 := Complex.mul_conj' _
  rw [loop_norm] at he
  have h : loop ξ * star (loop ξ) = 1 := by simpa using he
  exact ⟨h, by rw [mul_comm]; exact h⟩

theorem scalarLine_of_chi (δ ξ t : ℝ) (hc : chi δ t = 0 ∨ chi δ t = 1) :
    scalarLine δ ξ t = Column.third ℂ := by
  rcases hc with hc | hc
  · have ha : (1 + (chi δ t : ℂ)*(loop ξ-1)) = 1 := by simp [hc]
    change Column.proj (1+(chi δ t:ℂ)*(loop ξ-1))
      (star (1+(chi δ t:ℂ)*(loop ξ-1))) = _
    rw [ha,star_one]
    exact columnProj_of_inverse 1 1 (by simp) (by simp)
  · have ha : (1 + (chi δ t : ℂ)*(loop ξ-1)) = loop ξ := by simp [hc]
    change Column.proj (1+(chi δ t:ℂ)*(loop ξ-1))
      (star (1+(chi δ t:ℂ)*(loop ξ-1))) = _
    rw [ha]
    exact columnProj_of_inverse _ _ (loop_unitary ξ).1 (loop_unitary ξ).2

theorem scalarLine_outside_t {δ t : ℝ} (hδ : 0 < δ) (ξ : ℝ) (ht : δ ≤ |t|) :
    scalarLine δ ξ t = Column.third ℂ := by
  apply scalarLine_of_chi
  rcases le_abs.mp ht with ht | ht
  · exact Or.inl (chi_of_ge hδ ht)
  · exact Or.inr (chi_of_le hδ (by linarith))

variable [StarModule ℂ R]

theorem cutStage_constant_exact (p J : Matrix ι ι R) (hp : p*p=p) (hJJ : J*J=1)
    (hpJ : pᴴ*J=J*p) {δ : ℝ} (hδ : 0 < δ) (ξ t : ℝ) :
    cutStage J p (fun _ => chi δ t) (fun _ => eta δ t) ξ =
      cutProjection J p (fun _ => chi δ t) ξ := by
  by_cases h : eta δ t = 1
  · have hdiag : realDiagonal (R := R) (fun _ : ι => eta δ t) = 1 := by
      ext i k
      simp [realDiagonal,h,Matrix.one_apply]
    simp [cutStage,hdiag]
  · have ht : δ ≤ |t| := by
      by_contra! hn
      exact h (eta_of_le hδ (by linarith))
    have hline := scalarLine_outside_t hδ ξ ht
    have hF : cutProjection J p (fun _ => chi δ t) ξ = Column.third (Matrix ι ι R) := by
      apply Matrix.ext
      intro s q
      rw [scalarLine_split p J hp hJJ hpJ,hline,← smul_add,add_sub_cancel]
      by_cases h : 2 = s ∧ 2 = q
      · simp [Column.third,Matrix.single_apply,h]
      · simp [Column.third,h]
    simp [cutStage,hF]

end ExactClutch

section Corrected

open scoped Matrix.Norms.Operator

variable {A : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [CompleteSpace A]
  [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [StarRing A] [CStarRing A] [StarModule ℂ A]
  {α : IsometricAction ℂ G A} [α.PreservesStar] {z : ι → EFin G}

local notation "B" => CutAlgebra α

def correctedCut (v J : Matrix ι ι B) (z : ι → EFin G) (m : ℕ)
    (ξ t : ℕ → ℝ) (shift : ℝ) : Matrix (IndexCopies ι m) (IndexCopies ι m) B :=
  idemFix (cutTower v J z m ξ t shift m)

theorem correctedCut_match {J v : Matrix ι ι B} {m : ℕ} (hm : 0 < m)
    {r : ℝ} (hr : 0 ≤ r) (hsmall : 6^m*r < delta m / m)
    (hJ : Propagates z 0 J) (hJs : Isolated z Set.univ J)
    (hv : Propagates z r v) (ξ t : ℕ → ℝ) :
    MatrixSupported (MatchSet (fun i => z (original m i)) (m := m) t)
      (correctedCut v J z m ξ t 1) := by
  let S := matchingSubring (α := α) (fun i => z (original m i)) (m := m) t
  have hS : IsClosed S.carrier := matchingSubring_closed (α := α) (fun i => z (original m i)) (m := m) t
  have hM : cutTower v J z m ξ t 1 m ∈ S := cutTower_match hm hr hsmall hJ hJs hv ξ t
  exact idemFix_mem hS hM

theorem correctedCut_inactive {J v : Matrix ι ι B} (hJs : Isolated z Set.univ J)
    {m : ℕ} (hm : 0 < m) (ξ t : ℕ → ℝ) (j : ℕ) (hj : j ∈ Finset.Icc 1 m) :
    Isolated (fun i => z (original m i))
      {w | 3 * delta m ≤ |t j - gap w j|} (correctedCut v J z m ξ t 1) := by
  let S := isolatedSubring (α := α) (fun i => z (original m i))
    {w | 3*delta m ≤ |t j - gap w j|}
  have hS : IsClosed S.carrier := isolatedSubring_closed (α := α) (fun i => z (original m i)) _
  have hM : cutTower v J z m ξ t 1 m ∈ S := cutTower_inactive hJs hm ξ t m j hj
  exact idemFix_mem hS hM

theorem correctedCut_scalar_region {J v : Matrix ι ι B} {m : ℕ} (hm : 0 < m)
    (hJs : Isolated z Set.univ J) (hbound : ∀ i, (z i).val.support.ncard ≤ m)
    (ξ t : ℕ → ℝ) (ht : ∀ j ∈ Finset.Icc 1 m, t j ≤ 6 * delta m) :
    ∀ i k, (ofLp (correctedCut v J z m ξ t 1 i k)).snd = 0 := by
  intro i k
  obtain ⟨j,hj,hwin⟩ := some_window_inactive (z (original m i)) hm
    (hbound _) t ht
  exact (correctedCut_inactive hJs hm ξ t j hj i k (Or.inl hwin)).1

end Corrected

section SharpTower

variable [StarModule ℂ R]

theorem cutProjection_orthogonal (J v : Matrix ι ι R) (hJ : Jᴴ = J) (hJJ : J*J=1)
    (D : ι → ℝ) (ξ : ℝ) :
    star (cutProjection J v D ξ) * signedPairing J =
      signedPairing J * cutProjection J v D ξ := by
  let a := clutchArgument v D ξ
  let d := sharp J a
  have had : aᴴ * J = J * d := by
    change aᴴ*J = J*(J*aᴴ*J)
    rw [← mul_assoc J (J*aᴴ) J, ← mul_assoc J J aᴴ,hJJ,one_mul]
  have hda : dᴴ * J = J * a := by
    change (J*aᴴ*J)ᴴ*J = J*a
    simp only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hJ]
    simp only [mul_assoc,hJJ,mul_one]
  exact columnProj_orthogonal a d J hJ had hda

omit [Fintype ι] in
theorem realDiagonal_selfAdjoint (H : ι → ℝ) : (realDiagonal (R := R) H)ᴴ = realDiagonal H := by
  ext i k
  by_cases h : i=k
  · subst k
    simp [realDiagonal,Matrix.conjTranspose_apply,Algebra.algebraMap_eq_smul_one,star_smul]
  · simp [realDiagonal,Matrix.conjTranspose_apply,h,Ne.symm h]

omit [StarRing R] [StarModule ℂ R] in
theorem realDiagonal_commutes {J : Matrix ι ι R} {κ : Type*} (orig : ι → κ)
    (hJ : ∀ i k, orig i ≠ orig k → J i k = 0)
    (H : κ → ℝ) : Commute (realDiagonal (R := R) (H ∘ orig)) J := by
  show _ * _ = _ * _
  ext i k
  rw [realDiagonal,Matrix.diagonal_mul,Matrix.mul_diagonal]
  by_cases h : orig i=orig k
  · simp only [Function.comp_apply,h]
    exact Algebra.commutes _ _
  · rw [hJ i k h,zero_mul,mul_zero]

theorem third_orthogonal {D : Type*} [Ring D] [StarRing D] (J : D) :
    star (Column.third D) * signedPairing J = signedPairing J * Column.third D := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [Column.third,signedPairing,Matrix.single,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.star_apply]

theorem constantDiagonal_orthogonal {D : Type*} [Ring D] [StarRing D] (J C : D)
    (hC : star C = C) (hJC : Commute C J) :
    star (Matrix.diagonal (fun _ : Fin 3 => C)) * signedPairing J =
      signedPairing J * Matrix.diagonal (fun _ : Fin 3 => C) := by
  ext i k
  fin_cases i <;> fin_cases k <;>
    simp [signedPairing,Matrix.mul_diagonal,Matrix.star_apply,hC,hJC.eq]

theorem cutStage_orthogonal (J v : Matrix ι ι R) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (D H : ι → ℝ) (hH : Commute (realDiagonal (R := R) H) J) (ξ : ℝ) :
    star (cutStage J v D H ξ) * signedPairing J =
      signedPairing J * cutStage J v D H ξ := by
  let C : Matrix (Fin 3) (Fin 3) (Matrix ι ι R) := Matrix.diagonal fun _ => realDiagonal H
  let F := cutProjection J v D ξ
  let E := Column.third (Matrix ι ι R)
  let P := signedPairing J
  have hC : star C * P = P*C := constantDiagonal_orthogonal J _ (realDiagonal_selfAdjoint H) hH
  have hF : star F * P = P*F := cutProjection_orthogonal J v hJ hJJ D ξ
  have hE : star E * P = P*E := third_orthogonal J
  change star (E+C*(F-E)*C)*P=P*(E+C*(F-E)*C)
  have hG : star (F-E)*P=P*(F-E) := by rw [star_sub,sub_mul,hF,hE,mul_sub]
  calc
    _ = star E * P + star C * (star (F-E) * (star C*P)) := by
      rw [star_add,star_mul,star_mul,add_mul]
      simp only [mul_assoc]
    _ = P*E + star C * (star (F-E) * (P*C)) := by rw [hE,hC]
    _ = P*E + star C * ((star (F-E)*P) * C) := by simp only [mul_assoc]
    _ = P*E + star C * ((P*(F-E)) * C) := by rw [hG]
    _ = P*E + (star C*P)*(F-E)*C := by noncomm_ring
    _ = P*E + (P*C)*(F-E)*C := by rw [hC]
    _ = _ := by noncomm_ring

omit [Algebra ℂ R] [StarModule ℂ R] in
theorem blockPairing_star {J : Matrix ι ι R} (hJ : Jᴴ=J) :
    ∀ n, (blockPairing J n)ᴴ = blockPairing J n := by
  intro n
  induction n with
  | zero => exact hJ
  | succ n ih =>
    rw [blockPairing,Matrix.conjTranspose_comp']
    exact congrArg (Matrix.comp _ _ _ _ _) (signedPairing_star _ ih)

omit [Algebra ℂ R] [StarRing R] [StarModule ℂ R] in
theorem blockPairing_sq {J : Matrix ι ι R} (hJJ : J*J=1) :
    ∀ n, blockPairing J n * blockPairing J n = 1 := by
  intro n
  induction n with
  | zero => exact hJJ
  | succ n ih =>
    let f := Matrix.compRingEquiv (Fin 3) (IndexCopies ι n) R
    change f (signedPairing _) * f (signedPairing _) = 1
    rw [← map_mul,signedPairing_sq _ ih,map_one]

omit [Algebra ℂ R] [StarRing R] [Fintype ι] [DecidableEq ι] [StarModule ℂ R] in
theorem blockPairing_respects {J : Matrix ι ι R} {κ : Type*} (orig : ι → κ)
    (hJ : ∀ i k, orig i ≠ orig k → J i k = 0) :
    ∀ n i k, orig (original n i) ≠ orig (original n k) → blockPairing J n i k = 0 := by
  intro n
  induction n with
  | zero => exact hJ
  | succ n ih =>
    rintro ⟨s,i⟩ ⟨q,k⟩ hn
    rw [blockPairing,Matrix.comp_apply,Matrix.diagonal_apply]
    split
    · rename_i he
      change s=q at he
      subst q
      have hz := ih i k hn
      fin_cases s
      · exact hz
      · exact neg_eq_zero.mpr hz
      · exact hz
    · rfl

end SharpTower

section ScalarSphere

open Filter Topology

theorem scalarLine_continuous (δ : ℝ) :
    Continuous fun x : ℝ × ℝ => scalarLine δ x.1 x.2 := by
  let a : ℝ × ℝ → ℂ := fun x => 1 + (chi δ x.2 : ℂ)*(loop x.1-1)
  have ha : Continuous a := continuous_const.add
    ((Complex.continuous_ofReal.comp (continuous_chi.comp continuous_snd)).mul
      ((continuous_loop.comp continuous_fst).sub continuous_const))
  have hd : Continuous fun x => star (a x) := continuous_star.comp ha
  have hr : Continuous fun x => 1 - star (a x)*a x := continuous_const.sub (hd.mul ha)
  have hcol (s : Fin 3) : Continuous fun x => Column.col (a x) (star (a x)) s := by
    fin_cases s
    · exact hr
    · exact (ha.mul hr).const_smul (1/2:ℝ)
    · exact ha.add ((ha.mul hr).const_smul (1/2:ℝ))
  have hrow (s : Fin 3) : Continuous fun x => Column.row (a x) (star (a x)) s := by
    fin_cases s
    · exact hr
    · exact ((hr.mul hd).const_smul (1/2:ℝ)).neg
    · exact hd.add ((hr.mul hd).const_smul (1/2:ℝ))
  exact continuous_matrix fun s q => (hcol s).mul (hrow q)

theorem scalarLine_outside_x {δ ξ t : ℝ} (h : 1 ≤ |ξ|) :
    scalarLine δ ξ t = Column.third ℂ := by
  have hloop : loop ξ = 1 := (le_abs.mp h).elim loop_of_ge (fun h => loop_of_le (by linarith))
  have ha : (1+(chi δ t:ℂ)*(loop ξ-1))=1 := by simp [hloop]
  change Column.proj (1+(chi δ t:ℂ)*(loop ξ-1))
    (star (1+(chi δ t:ℂ)*(loop ξ-1))) = _
  rw [ha,star_one]
  exact columnProj_of_inverse 1 1 (by simp) (by simp)

theorem scalarLineAt_continuous {δ : ℝ} (hδ : 0 < δ) :
    Continuous (scalarLineAt δ) := by
  rw [OnePoint.continuous_iff]
  refine ⟨?_,scalarLine_continuous δ⟩
  apply (OnePoint.continuousAt_infty' (f := scalarLineAt δ)).mp
  rw [OnePoint.continuousAt_infty]
  intro s hs
  let K : Set (ℝ×ℝ) := Set.Icc (-1) 1 ×ˢ Set.Icc (-δ) δ
  refine ⟨K,isClosed_Icc.prod isClosed_Icc,isCompact_Icc.prod isCompact_Icc,?_⟩
  intro p hp
  have h : scalarLine δ p.1 p.2 = Column.third ℂ := by
    by_cases hx : |p.1| < 1
    · have hy : δ ≤ |p.2| := by
        by_contra! hy
        exact hp ⟨⟨(abs_lt.mp hx).1.le,(abs_lt.mp hx).2.le⟩,
          ⟨(abs_lt.mp hy).1.le,(abs_lt.mp hy).2.le⟩⟩
      exact scalarLine_outside_t hδ _ hy
    · exact scalarLine_outside_x (not_lt.mp hx)
  change scalarLine δ p.1 p.2 ∈ s
  rw [h]
  exact mem_of_mem_nhds hs

theorem scalarLineFamily_idem {δ : ℝ} (hδ : 0 < δ) :
    scalarLineFamily hδ * scalarLineFamily hδ = scalarLineFamily hδ := by
  ext i k x
  change (∑ j : Fin 3, scalarLineAt δ x i j * scalarLineAt δ x j k) = scalarLineAt δ x i k
  cases x using OnePoint.rec with
  | infty => fin_cases i <;> fin_cases k <;> simp [scalarLineAt,Column.third,Matrix.single]
  | coe x => exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i k) (scalarLine_idem δ x.1 x.2)

end ScalarSphere

section WittClass

variable {S : Type*} [Ring S] [StarRing S]

open HermitianFormData

omit [StarRing S] in
theorem orthogonal_projection_sum {p q : Matrix ι ι S}
    (hp : p*p=p) (hq : q*q=q) (hpq : p*q=0) (hqp : q*p=0) :
    (p+q)*(p+q)=p+q := by simp [add_mul,mul_add,hp,hq,hpq,hqp]

theorem orthogonal_projection_sum_orth {p q J : Matrix ι ι S}
    (hpJ : pᴴ*J=J*p) (hqJ : qᴴ*J=J*q) :
    (p+q)ᴴ*J=J*(p+q) := by rw [Matrix.conjTranspose_add,add_mul,hpJ,hqJ,mul_add]

def orthogonalProjectionSumIsometry (p q J : Matrix ι ι S)
    (hp : p*p=p) (hq : q*q=q) (hpq : p*q=0) (hqp : q*p=0) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hpJ : pᴴ*J=J*p) (hqJ : qᴴ*J=J*q) :
    ((projectionForm p J hp hJ hJJ hpJ).orthogonalSum (projectionForm q J hq hJ hJJ hqJ)).Isometry
      (projectionForm (p+q) J (orthogonal_projection_sum hp hq hpq hqp) hJ hJJ
        (orthogonal_projection_sum_orth hpJ hqJ)) where
  forward := fromCols p q
  backward := fromRows p q
  forward_corner := by
    simp [orthogonalSum,projectionForm,fromCols_mul_fromBlocks,mul_fromCols,add_mul,hp,hq,hpq,hqp]
  backward_corner := by
    simp [orthogonalSum,projectionForm,fromBlocks_mul_fromRows,fromRows_mul,mul_add,hp,hq,hpq,hqp]
  backward_forward := by
    simp [orthogonalSum,projectionForm,hp,hq,hpq,hqp]
  forward_backward := by
    simp [projectionForm,fromCols_mul_fromRows,hp,hq]
  preserves_gram := by
    simp only [projectionForm,orthogonalSum,Matrix.conjTranspose_fromCols_eq_fromRows_conjTranspose]
    have hpG : pᴴ * (J*(p+q)) = J*p := by
      rw [← Matrix.mul_assoc,hpJ,Matrix.mul_assoc,mul_add,hp,hpq,add_zero]
    have hqG : qᴴ * (J*(p+q)) = J*q := by
      rw [← Matrix.mul_assoc,hqJ,Matrix.mul_assoc,mul_add,hq,hqp,zero_add]
    rw [fromRows_mul,fromRows_mul_fromCols,hpG,hqG]
    simp [Matrix.mul_assoc,hp,hq,hpq,hqp]

theorem orthogonalProjectionSum_class (p q J : Matrix ι ι S)
    (hp : p*p=p) (hq : q*q=q) (hpq : p*q=0) (hqp : q*p=0) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hpJ : pᴴ*J=J*p) (hqJ : qᴴ*J=J*q) :
    Witt.ofData (projectionForm (p+q) J (orthogonal_projection_sum hp hq hpq hqp) hJ hJJ
        (orthogonal_projection_sum_orth hpJ hqJ)) =
      Witt.ofData (projectionForm p J hp hJ hJJ hpJ) +
      Witt.ofData (projectionForm q J hq hJ hJJ hqJ) := by
  rw [← Witt.ofData_sum]
  exact (Witt.ofData_isometry _ _ (orthogonalProjectionSumIsometry p q J hp hq hpq hqp hJ hJJ hpJ hqJ)).symm

end WittClass

section BottLineClass

open HermitianFormData

theorem scalarPairingFamily_star : scalarPairingFamilyᴴ = scalarPairingFamily :=
  signedPairing_star _ (by simp)

theorem scalarPairingFamily_sq : scalarPairingFamily*scalarPairingFamily=1 :=
  signedPairing_sq _ (by simp)

theorem scalarLine_orthogonal (δ ξ t : ℝ) :
    (scalarLine δ ξ t)ᴴ * signedPairing (1:ℂ) = signedPairing (1:ℂ) * scalarLine δ ξ t := by
  exact columnProj_orthogonal _ _ 1 (by simp) (by simp) (by simp)

theorem scalarLineAt_orthogonal (δ : ℝ) (x : Sphere) :
    (scalarLineAt δ x)ᴴ * signedPairing (1:ℂ) = signedPairing (1:ℂ) * scalarLineAt δ x := by
  cases x using OnePoint.rec with
  | infty => exact third_orthogonal 1
  | coe x => exact scalarLine_orthogonal δ x.1 x.2

theorem scalarLineFamily_orthogonal {δ : ℝ} (hδ : 0 < δ) :
    (scalarLineFamily hδ)ᴴ * scalarPairingFamily = scalarPairingFamily * scalarLineFamily hδ := by
  ext i k x
  have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i k) (scalarLineAt_orthogonal δ x)
  have hP (i k : Fin 3) : (scalarPairingFamily i k) x = signedPairing (1:ℂ) i k := by
    fin_cases i <;> fin_cases k <;> rfl
  change (∑ j : Fin 3, star (scalarLineAt δ x j i) * scalarPairingFamily j k x) =
    ∑ j : Fin 3, scalarPairingFamily i j x * scalarLineAt δ x j k
  simp only [hP]
  exact h

theorem scalarThird_idem {D : Type*} [Ring D] :
    Column.third D * Column.third D = Column.third D := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Column.third,Matrix.single,Matrix.mul_apply]

def betaWitt {δ : ℝ} (hδ : 0 < δ) : Witt C(Sphere,ℂ) :=
  Witt.ofData (lineForm hδ) - Witt.ofData scalarReferenceForm

end BottLineClass

end Novikov.Cut
