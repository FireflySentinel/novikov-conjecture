module

public import Novikov.BottSeminormBounds
public import Novikov.BottPairNorm

@[expose] public section

noncomputable section

open scoped Classical Matrix
open Matrix Bost WithLp

namespace Novikov.Cut

section Polynomial

variable {D : Type*} [Ring D] [Algebra ℝ D] (q : RingSeminorm D)
  (hreal : ∀ (r : ℝ) (a : D), q (r•a) ≤ ‖r‖*q a)

include hreal

omit hreal [Algebra ℝ D] in theorem semi_residual_bound (a d : D) {M : ℝ} (hM : 1 ≤ M)
    (h1 : q 1 ≤ M) (ha : q a ≤ M) (hd : q d ≤ M) :
    q (1-d*a) ≤ 2*M^2 := by
  have hda : q (-(d*a)) ≤ M*M := by
    rw [map_neg_eq_map]
    exact (map_mul_le_mul q d a).trans (mul_le_mul hd ha (apply_nonneg q a) (by linarith))
  have h := (map_add_le_add q 1 (-(d*a))).trans (add_le_add h1 hda)
  rw [← sub_eq_add_neg] at h
  refine h.trans ?_
  nlinarith

theorem semi_column_bound (a d : D) {M : ℝ} (hM : 1 ≤ M)
    (h1 : q 1 ≤ M) (ha : q a ≤ M) (hd : q d ≤ M) (s : Fin 3) :
    q (Column.col a d s) ≤ 2*M^3 := by
  let r := 1-d*a
  have hr := semi_residual_bound q a d hM h1 ha hd
  have hprod : q ((1/2:ℝ) • (a*r)) ≤ M^3 := by
    refine (hreal _ _).trans ?_
    rw [Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
    have h := (map_mul_le_mul q a r).trans (mul_le_mul ha hr (apply_nonneg q r) (by linarith))
    nlinarith
  have hmono : M^2 ≤ M^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hM) (sq_nonneg M)]
  have hmono' : M ≤ M^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hM) (show 0 ≤ M by linarith)]
  fin_cases s
  · exact hr.trans (by linarith)
  · exact hprod.trans (by nlinarith [show 0 ≤ M^3 by positivity])
  · exact (map_add_le_add q _ _).trans (by linarith [ha,hprod])

theorem semi_row_bound (a d : D) {M : ℝ} (hM : 1 ≤ M)
    (h1 : q 1 ≤ M) (ha : q a ≤ M) (hd : q d ≤ M) (s : Fin 3) :
    q (Column.row a d s) ≤ 2*M^3 := by
  let r := 1-d*a
  have hr := semi_residual_bound q a d hM h1 ha hd
  have hprod : q ((1/2:ℝ) • (r*d)) ≤ M^3 := by
    refine (hreal _ _).trans ?_
    rw [Real.norm_of_nonneg (by norm_num : 0 ≤ (1/2:ℝ))]
    have h := (map_mul_le_mul q r d).trans (mul_le_mul hr hd (apply_nonneg q d) (by positivity))
    nlinarith
  have hmono : M^2 ≤ M^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hM) (sq_nonneg M)]
  have hmono' : M ≤ M^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hM) (show 0 ≤ M by linarith)]
  fin_cases s
  · exact hr.trans (by linarith)
  · change q (-((1/2:ℝ) • (r*d))) ≤ _
    rw [map_neg_eq_map]
    exact hprod.trans (by nlinarith [show 0 ≤ M^3 by positivity])
  · exact (map_add_le_add q _ _).trans (by linarith [hd,hprod])

theorem blockSeminorm_columnProj_le (a d : D) {M : ℝ} (hM : 1 ≤ M)
    (h1 : q 1 ≤ M) (ha : q a ≤ M) (hd : q d ≤ M) :
    (blockSeminorm (ι := Fin 3) q) (Column.proj a d) ≤ 36*M^6 := by
  calc
    _ ≤ ∑ _ : Fin 3, ∑ _ : Fin 3, (2*M^3)*(2*M^3) := by
      rw [blockSeminorm_apply]
      refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ?_
      exact (map_mul_le_mul q _ _).trans (mul_le_mul
        (semi_column_bound q hreal a d hM h1 ha hd s) (semi_row_bound q hreal a d hM h1 ha hd t)
        (apply_nonneg q _) (by positivity))
    _ = _ := by simp [nsmul_eq_mul]; ring

end Polynomial

section Crossed

variable {G A ι : Type*} [Group G] [NonUnitalCStarAlgebra A]
  {α : IsometricAction ℂ G A} [α.PreservesStar] [Fintype ι] [DecidableEq ι]

local notation "B" => CutAlgebra α
local notation "Mtx" => Matrix ι ι B

variable (q : RingSeminorm (Matrix ι ι (CutAlgebra α)))

def argumentBound (L C V : ℝ) : ℝ := (1+L)*(1+C)*(1+2*V)

def stepBound (L M : ℝ) : ℝ := L + (3*L)^2*(36*M^6+L)

def stepErrorFactor (L M : ℝ) : ℝ := 108*(L+L^2)*M^2*(stepBound L M+36*M^6+1)

omit [α.PreservesStar] in
theorem semi_cutoff_argument (hcomplex : ∀ (r : ℂ) (a : Mtx), q (r•a) ≤ ‖r‖*q a) (v : Mtx) (D : ι → ℝ) (ξ : ℝ)
    {L C : ℝ} (hL : 1 ≤ L) (_hC : 0 ≤ C)
    (hdiag : ∀ D : ι → ℝ, (∀ i, |D i| ≤ 1) → q (realDiagonal (R := B) D) ≤ L)
    (hD : ∀ i, |D i| ≤ 1) :
    q (clutchArgument v D ξ) ≤ L*(1+2*q v) := by
  have h1 : q 1 ≤ L := by
    have hD' : realDiagonal (R := B) (fun _ : ι => 1) = 1 := by
      ext i k
      simp [realDiagonal,Matrix.one_apply]
    rw [← hD']
    exact hdiag _ (by simp)
  have hp := (map_mul_le_mul q (realDiagonal (R := B) D) v).trans
    (mul_le_mul (hdiag D hD) le_rfl (apply_nonneg q v) (by linarith))
  have ha := (hcomplex (loop ξ-1) (realDiagonal D*v)).trans
    (mul_le_mul (dom_unitaryLoop_sub_le ξ) hp (apply_nonneg _ _) (by norm_num))
  unfold clutchArgument
  refine (map_add_le_add q _ _).trans ?_
  have hV := apply_nonneg q v
  calc
    _ ≤ L+2*(L*q v) := add_le_add h1 ha
    _ = L*(1+2*q v) := by ring

theorem semi_uniformResidual (hcomplex : ∀ (r : ℂ) (a : Mtx), q (r•a) ≤ ‖r‖*q a) (v J : Mtx) (ξ : ℝ) (hJJ : J*J=1) (hvJ : vᴴ*J=J*v) :
    let a := clutchArgument v (fun _ => 1) ξ
    let d := sharp J a
    q (1-d*a) ≤ 4*q (v*v-v) ∧ q (1-a*d) ≤ 4*q (v*v-v) := by
  let c := loop ξ-1
  have hD : realDiagonal (R := B) (fun _ : ι => 1) = 1 := by
    ext i k
    simp [realDiagonal,Matrix.one_apply]
  have ha : clutchArgument v (fun _ => 1) ξ = 1+c•v := by simp [clutchArgument,hD,c]
  have hd : sharp J (1+c•v) = 1+star c•v := by
    unfold sharp
    simp only [Matrix.conjTranspose_add,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
      mul_add,add_mul,mul_one,mul_smul_comm,smul_mul_assoc,hJJ]
    rw [Matrix.mul_assoc,hvJ,← Matrix.mul_assoc J J v,hJJ,one_mul]
  dsimp only
  rw [ha,hd]
  obtain ⟨h₁,h₂⟩ := uniformClutch_defects (loop ξ) (loop_unitary ξ).2 v
  change 1-(1+star c•v)*(1+c•v) = _ at h₁
  change 1-(1+c•v)*(1+star c•v) = _ at h₂
  rw [h₁,h₂,map_neg_eq_map]
  have hnorm : ‖star c*c‖ ≤ 4 := by
    rw [norm_mul,norm_star]
    exact (mul_le_mul (dom_unitaryLoop_sub_le ξ) (dom_unitaryLoop_sub_le ξ) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num)
  exact ⟨(hcomplex _ _).trans (mul_le_mul_of_nonneg_right hnorm (apply_nonneg _ _)),
    (hcomplex _ _).trans (mul_le_mul_of_nonneg_right hnorm (apply_nonneg _ _))⟩

variable {z : ι → EFin G}

omit [α.PreservesStar] in
theorem semi_diag_one {L : ℝ}
    (hdiag : ∀ D : ι → ℝ, (∀ i, |D i| ≤ 1) → q (realDiagonal (R := B) D) ≤ L) : q 1 ≤ L := by
  have hD' : realDiagonal (R := B) (fun _ : ι => 1) = 1 := by
    ext i k
    simp [realDiagonal,Matrix.one_apply]
  rw [← hD']
  exact hdiag _ (by simp)

omit [α.PreservesStar] in
theorem semi_third_le {L : ℝ} (h1 : q 1 ≤ L) :
    (blockSeminorm (ι := Fin 3) q) (Column.third Mtx) ≤ L := by
  rw [blockSeminorm_apply]
  simpa [Fin.sum_univ_three,Column.third,Matrix.single] using h1

theorem argumentBound_pos {L C V : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C) (hV : 0 ≤ V) :
    1 ≤ argumentBound L C V := by
  unfold argumentBound
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)) (by linarith)

theorem semi_cutProjection_bound (hreal : ∀ (r : ℝ) (a : Mtx), q (r•a) ≤ ‖r‖*q a)
    (hcomplex : ∀ (r : ℂ) (a : Mtx), q (r•a) ≤ ‖r‖*q a) (v J : Mtx) (D : ι → ℝ) (ξ : ℝ)
    {L C : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hdiag : ∀ D : ι → ℝ, (∀ i, |D i| ≤ 1) → q (realDiagonal (R := B) D) ≤ L)
    (hsharp : ∀ a : Mtx, q (sharp J a) ≤ C*q a)
    (hD : ∀ i, |D i| ≤ 1) :
    let M := argumentBound L C (q v)
    (blockSeminorm (ι := Fin 3) q) (cutProjection J v D ξ) ≤ 36*M^6 := by
  let M := argumentBound L C (q v)
  have hV := apply_nonneg q v
  have hM : 1 ≤ M := argumentBound_pos hL hC hV
  have h1 : q 1 ≤ M := (semi_diag_one q hdiag).trans (by
    unfold M argumentBound
    nlinarith [mul_nonneg (show 0 ≤ (1+L)*C by positivity) (show 0 ≤ q v by positivity)])
  have ha := semi_cutoff_argument q hcomplex v D ξ hL hC hdiag hD
  have ha' : q (clutchArgument v D ξ) ≤ M := ha.trans (by
    unfold M argumentBound
    calc
      _ ≤ (1+L)*(1+2*q v) := by gcongr; linarith
      _ ≤ (1+L)*(1+C)*(1+2*q v) := mul_le_mul_of_nonneg_right
        (by nlinarith [mul_nonneg (show 0 ≤ 1+L by linarith) hC]) (by linarith))
  have hd' : q (sharp J (clutchArgument v D ξ)) ≤ M := by
    refine (hsharp _).trans ((mul_le_mul_of_nonneg_left ha hC).trans ?_)
    unfold M argumentBound
    calc
      _ = (L*C)*(1+2*q v) := by ring
      _ ≤ (1+L)*(1+C)*(1+2*q v) := by gcongr <;> linarith
  exact blockSeminorm_columnProj_le q hreal _ _ hM h1 ha' hd'

theorem semi_cutStage_bound (hreal : ∀ (r : ℝ) (a : Mtx), q (r•a) ≤ ‖r‖*q a)
    (hcomplex : ∀ (r : ℂ) (a : Mtx), q (r•a) ≤ ‖r‖*q a) (v J : Mtx) (D H : ι → ℝ) (ξ : ℝ)
    {L C : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hdiag : ∀ D : ι → ℝ, (∀ i, |D i| ≤ 1) → q (realDiagonal (R := B) D) ≤ L)
    (hsharp : ∀ a : Mtx, q (sharp J a) ≤ C*q a)
    (hD : ∀ i, |D i| ≤ 1) (hH : ∀ i, |H i| ≤ 1) :
    (blockSeminorm (ι := Fin 3) q) (cutStage J v D H ξ) ≤ stepBound L (argumentBound L C (q v)) := by
  let Q := blockSeminorm (ι := Fin 3) q
  let M := argumentBound L C (q v)
  let E := Column.third Mtx
  let F := cutProjection J v D ξ
  let Hm := Matrix.diagonal (fun _ : Fin 3 => realDiagonal (R := B) H)
  have hF : Q F ≤ 36*M^6 := semi_cutProjection_bound q hreal hcomplex v J D ξ hL hC hdiag hsharp hD
  have hE : Q E ≤ L := semi_third_le q (semi_diag_one q hdiag)
  have hHm : Q Hm ≤ 3*L := by
    change (blockSeminorm (ι := Fin 3) q) (Matrix.diagonal (fun _ : Fin 3 => realDiagonal (R := B) H)) ≤ _
    simpa only [Fintype.card_fin,Nat.cast_ofNat] using blockSeminorm_diagonal_le q
      (fun _ : Fin 3 => realDiagonal (R := B) H) (fun _ => hdiag H hH)
  have hdiff : Q (F-E) ≤ 36*M^6+L := by
    rw [sub_eq_add_neg]
    exact (map_add_le_add Q _ _).trans (add_le_add hF (by simpa only [map_neg_eq_map] using hE))
  have hprod : Q (Hm*(F-E)) ≤ (3*L)*(36*M^6+L) :=
    (map_mul_le_mul Q _ _).trans (mul_le_mul hHm hdiff (apply_nonneg _ _) (by positivity))
  have hprod' : Q (Hm*(F-E)*Hm) ≤ (3*L)*(36*M^6+L)*(3*L) :=
    (map_mul_le_mul Q _ _).trans (mul_le_mul hprod hHm (apply_nonneg _ _) (by positivity))
  change Q (E+Hm*(F-E)*Hm) ≤ _
  unfold stepBound
  exact (map_add_le_add Q _ _).trans ((add_le_add hE hprod').trans_eq (by ring))

theorem semi_uniformProjection_difference (hreal : ∀ (r : ℝ) (a : Mtx), q (r•a) ≤ ‖r‖*q a)
    (hcomplex : ∀ (r : ℂ) (a : Mtx), q (r•a) ≤ ‖r‖*q a) (v J : Mtx) (ξ : ℝ)
    {L C : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C) (hJJ : J*J=1) (hvJ : vᴴ*J=J*v)
    (hdiag : ∀ D : ι → ℝ, (∀ i, |D i| ≤ 1) → q (realDiagonal (R := B) D) ≤ L)
    (hsharp : ∀ a : Mtx, q (sharp J a) ≤ C*q a)
    (hsmall : 4*q (v*v-v) ≤ 1) (s t : Fin 3) :
    q (cutProjection J v (fun _ => 1) ξ s t-Column.third Mtx s t) ≤ 12*(argumentBound L C (q v))^2*q (v*v-v) := by
  let M := argumentBound L C (q v)
  let a := clutchArgument v (fun _ => 1) ξ
  let d := sharp J a
  have hV := apply_nonneg q v
  have hM : 1 ≤ M := argumentBound_pos hL hC hV
  have ha := semi_cutoff_argument q hcomplex v (fun _ => 1) ξ hL hC hdiag (by simp)
  have ha' : q a ≤ M := ha.trans (by
    unfold M argumentBound
    calc
      _ ≤ (1+L)*(1+2*q v) := by gcongr; linarith
      _ ≤ (1+L)*(1+C)*(1+2*q v) := mul_le_mul_of_nonneg_right
        (by nlinarith [mul_nonneg (show 0 ≤ 1+L by linarith) hC]) (by linarith))
  have hd' : q d ≤ M := by
    refine (hsharp _).trans ((mul_le_mul_of_nonneg_left ha hC).trans ?_)
    unfold M argumentBound
    calc
      _ = (L*C)*(1+2*q v) := by ring
      _ ≤ (1+L)*(1+C)*(1+2*q v) := by gcongr <;> linarith
  obtain ⟨hres,hres'⟩ := semi_uniformResidual q hcomplex v J ξ hJJ hvJ
  have h := semi_columnProj_difference q hreal a d hM
    (show 0 ≤ 4*q (v*v-v) by positivity) hsmall ha' hd' hres hres' s t
  exact h.trans_eq (by ring)

omit [α.PreservesStar] [Fintype ι] in
theorem realDiagonal_complement (H : ι → ℝ) :
    (1-realDiagonal (R := B) H) = realDiagonal (fun i => 1-H i) := by
  ext i k
  by_cases h : i=k
  · subst k
    simp [realDiagonal,map_sub]
  · simp [realDiagonal,h]

theorem cutStage_difference_block (J v : Mtx) (D H : ι → ℝ) (ξ : ℝ) (s t : Fin 3) :
    (cutProjection J v D ξ - cutStage J v D H ξ) s t =
      realDiagonal (fun i => 1-H i) * (cutProjection J v D ξ s t - Column.third Mtx s t) +
      realDiagonal H * (cutProjection J v D ξ s t - Column.third Mtx s t) *
        realDiagonal (fun i => 1-H i) := by
  rw [Matrix.sub_apply,cutStage,Matrix.add_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.sub_apply,
    ← realDiagonal_complement]
  noncomm_ring

omit [Group G] [Fintype ι] [DecidableEq ι] in
theorem cutoffEta_abs_le (z : ι → EFin G) (j : ℕ) (δ shift t : ℝ) (i : ι) :
    |cutoffEta z j δ shift t i| ≤ 1 := by
  unfold cutoffEta eta
  rw [abs_of_nonneg (ramp_nonneg _)]
  exact ramp_le_one _

omit [Group G] [Fintype ι] [DecidableEq ι] in
theorem cutoffChi_abs_le (z : ι → EFin G) (j : ℕ) (δ shift t : ℝ) (i : ι) :
    |cutoffChi z j δ shift t i| ≤ 1 := by
  unfold cutoffChi chi
  rw [abs_of_nonneg (ramp_nonneg _)]
  exact ramp_le_one _

theorem semi_cutStage_difference (hreal : ∀ (r : ℝ) (a : Mtx), q (r•a) ≤ ‖r‖*q a)
    (hcomplex : ∀ (r : ℂ) (a : Mtx), q (r•a) ≤ ‖r‖*q a) (v J : Mtx) {z : ι→ EFin G} {r δ shift t : ℝ}
    (hr : 0 ≤ r) (hJ : Propagates z 0 J) (hJJ : J*J=1) (hv : Propagates z r v)
    (hvJ : vᴴ*J=J*v) (j : ℕ) (hlocal : 7*(2*(j:ℝ)*r) < δ)
    (hshift : 0 ≤ shift) (hshift' : shift ≤ 1) (ξ : ℝ)
    {L C : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hdiag : ∀ D : ι → ℝ, (∀ i, |D i| ≤ 1) → q (realDiagonal (R := B) D) ≤ L)
    (hsharp : ∀ a : Mtx, q (sharp J a) ≤ C*q a) (hsmall : 4*q (v*v-v) ≤ 1) :
    let M := argumentBound L C (q v)
    (blockSeminorm (ι := Fin 3) q)
      (cutProjection J v (cutoffChi z j δ shift t) ξ -
       cutStage J v (cutoffChi z j δ shift t) (cutoffEta z j δ shift t) ξ) ≤ 108*(L+L^2)*M^2*q (v*v-v) := by
  let M := argumentBound L C (q v)
  let D := cutoffChi z j δ shift t
  let H := cutoffEta z j δ shift t
  let mask := negativeBranchMask z j δ shift t
  let F := cutProjection J v D ξ
  let F1 := cutProjection J v (fun _=>1) ξ
  let E := Column.third Mtx
  let V' := cutStage J v D H ξ
  have hMask : q (realDiagonal mask) ≤ L := hdiag _ fun i =>
    (abs_of_nonneg (negativeBranchMask_nonneg _ _ _ _ _ i)).trans_le (negativeBranchMask_le_one _ _ _ _ _ i)
  have hH : q (realDiagonal H) ≤ L := hdiag _ (cutoffEta_abs_le _ _ _ _ _)
  have hqF1 (s k : Fin 3) : q (F1 s k-E s k) ≤ 12*M^2*q (v*v-v) :=
    semi_uniformProjection_difference q hreal hcomplex v J ξ hL hC hJJ hvJ hdiag hsharp hsmall s k
  have hdif (s k : Fin 3) : (F-V') s k =
      realDiagonal mask * (F1 s k-E s k) + realDiagonal H*(F1 s k-E s k)*realDiagonal mask := by
    rw [cutStage_difference_block]
    change realDiagonal (fun i => 1-H i)*(F s k-E s k) +
      realDiagonal H*(F s k-E s k)*realDiagonal (fun i=>1-H i) = _
    rw [cutoffProjection_difference_left hr hJ hJJ hv j hlocal hshift hshift' ξ s k,
      mul_assoc,cutoffProjection_difference_right hr hJ hJJ hv j hlocal hshift hshift' ξ s k,
      ← mul_assoc]
  have hqDiff (s k : Fin 3) :
      q ((F-V') s k) ≤ (L+L^2)*(12*M^2*q (v*v-v)) := by
    rw [hdif]
    have hA := (map_mul_le_mul q _ _).trans (mul_le_mul hMask (hqF1 s k) (apply_nonneg q _) (by linarith))
    have hB := (map_mul_le_mul q _ _).trans (mul_le_mul hH (hqF1 s k) (apply_nonneg q _) (by linarith))
    have hB' := (map_mul_le_mul q _ _).trans (mul_le_mul hB hMask (apply_nonneg q _) (by positivity))
    exact (map_add_le_add q _ _).trans ((add_le_add hA hB').trans_eq (by ring))
  change (blockSeminorm (ι := Fin 3) q) (F-V') ≤ _
  rw [blockSeminorm_apply]
  refine (Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun k _ => hqDiff s k).trans_eq ?_
  simp [nsmul_eq_mul]
  ring

theorem semi_cutStage_error (hreal : ∀ (r : ℝ) (a : Mtx), q (r•a) ≤ ‖r‖*q a)
    (hcomplex : ∀ (r : ℂ) (a : Mtx), q (r•a) ≤ ‖r‖*q a) (v J : Mtx) {z : ι→ EFin G} {r δ shift t : ℝ}
    (hr : 0 ≤ r) (hJ : Propagates z 0 J) (hJJ : J*J=1) (hv : Propagates z r v)
    (hvJ : vᴴ*J=J*v) (j : ℕ) (hlocal : 7*(2*(j:ℝ)*r) < δ)
    (hshift : 0 ≤ shift) (hshift' : shift ≤ 1) (ξ : ℝ)
    {L C : ℝ} (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hdiag : ∀ D : ι → ℝ, (∀ i, |D i| ≤ 1) → q (realDiagonal (R := B) D) ≤ L)
    (hsharp : ∀ a : Mtx, q (sharp J a) ≤ C*q a) (hsmall : 4*q (v*v-v) ≤ 1) :
    let M := argumentBound L C (q v)
    let V' := cutStage J v (cutoffChi z j δ shift t) (cutoffEta z j δ shift t) ξ
    (blockSeminorm (ι := Fin 3) q) (V'*V'-V') ≤ stepErrorFactor L M * q (v*v-v) := by
  let M := argumentBound L C (q v)
  let D := cutoffChi z j δ shift t
  let H := cutoffEta z j δ shift t
  let F := cutProjection J v D ξ
  let V' := cutStage J v D H ξ
  let Q := blockSeminorm (ι := Fin 3) q
  have hFIdem : F*F=F := Column.proj_mul_self _ _
  have hV' : Q V' ≤ stepBound L M := semi_cutStage_bound q hreal hcomplex v J D H ξ hL hC hdiag hsharp
    (cutoffChi_abs_le _ _ _ _ _) (cutoffEta_abs_le _ _ _ _ _)
  have hF : Q F ≤ 36*M^6 := semi_cutProjection_bound q hreal hcomplex v J D ξ hL hC hdiag hsharp
    (cutoffChi_abs_le _ _ _ _ _)
  have hdiff : Q (F-V') ≤ 108*(L+L^2)*M^2*q (v*v-v) :=
    semi_cutStage_difference q hreal hcomplex v J hr hJ hJJ hv hvJ j hlocal hshift hshift' ξ hL hC hdiag hsharp hsmall
  have hdiff' : Q (V'-F) ≤ 108*(L+L^2)*M^2*q (v*v-v) := by
    rw [← neg_sub F V',map_neg_eq_map]
    exact hdiff
  have hpoly : V'*V'-V' = (V'-F)*V' + F*(V'-F) - (V'-F) := by noncomm_ring [hFIdem]
  change Q (V'*V'-V') ≤ _
  rw [hpoly,sub_eq_add_neg]
  let ε := 108*(L+L^2)*M^2*q (v*v-v)
  have hA : Q ((V'-F)*V') ≤ ε*stepBound L M :=
    (map_mul_le_mul Q _ _).trans (mul_le_mul hdiff' hV' (apply_nonneg Q _) (by positivity))
  have hB : Q (F*(V'-F)) ≤ 36*M^6*ε :=
    (map_mul_le_mul Q _ _).trans (mul_le_mul hF hdiff' (apply_nonneg Q _) (by positivity))
  have hh := (map_add_le_add Q ((V'-F)*V'+F*(V'-F)) (-(V'-F))).trans
    (add_le_add ((map_add_le_add Q _ _).trans (add_le_add hA hB))
      (by simpa only [map_neg_eq_map] using hdiff'))
  exact hh.trans_eq (by unfold ε stepErrorFactor; ring)

end Crossed

end Novikov.Cut
