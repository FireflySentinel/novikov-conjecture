module

public import Novikov.WittProjection
public import Novikov.Correction

@[expose] public section

noncomputable section

namespace Novikov.Sampling

open scoped BigOperators

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [StarRing A] [ContinuousStar A] [StarModule ℝ A]

def cornerInverseSqrt (p g : A) : A := p + 2 • hT ((1/4 : ℝ) • (p-g))

omit [StarRing A] [ContinuousStar A] [StarModule ℝ A] [NormOneClass A] in
theorem cornerInverseSqrt_algebraic (p g : A)
    (hp : p*p = p) (hpg : p*g = g) (hgp : g*p = g)
    (hclose : ‖p-g‖ < 1) :
    let r := cornerInverseSqrt p g
    p*r = r ∧ r*p = r ∧ r*g*r = p := by
  let y : A := (1/4 : ℝ) • (p-g)
  let T := hT y
  have hy : (4 : ℕ) • y = p-g := by
    simp [y, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  have hny : 4*‖y‖ < 1 := by
    simp [y, norm_smul]
    linarith
  have hpy : p*y = y := by simp [y, mul_sub, hp, hpg]
  have hyp : y*p = y := by simp [y, sub_mul, hp, hgp]
  have hgY : Commute g y := by
    apply Commute.smul_right
    exact ((show Commute g p from hgp.trans hpg.symm).sub_right (Commute.refl _))
  have hgT : Commute g T := commute_hT hgY
  have hyL (n : ℕ) (hn : n ≠ 0) : p*y^n = y^n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [pow_succ', ← mul_assoc, hpy]
  have hyR (n : ℕ) (hn : n ≠ 0) : y^n*p = y^n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [pow_succ, mul_assoc, hyp]
  have hsum := (summable_norm_tc hny).of_norm
  have hpT : p*T = T := by
    change p * (∑' n, tc n • y^n) = _
    rw [← hsum.tsum_mul_left]
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · rw [mul_smul_comm, hyL n hn]
  have hTp : T*p = T := by
    change (∑' n, tc n • y^n) * p = _
    rw [← hsum.tsum_mul_right]
    apply tsum_congr
    intro n
    by_cases hn : n = 0
    · simp [hn]
    · rw [smul_mul_assoc, hyR n hn]
  let r := cornerInverseSqrt p g
  have hrdef : r = p + 2 • T := rfl
  have hrp : r*p = r := by rw [hrdef, add_mul, hp, smul_mul_assoc, hTp]
  have hpr : p*r = r := by rw [hrdef, mul_add, hp, mul_smul_comm, hpT]
  have hrel := hT_mul_self hny
  change (1 - 4 • y) * (T*T+T) = y at hrel
  rw [hy] at hrel
  have hpTT : p*(T*T+T) = T*T+T := by simp [mul_add, ← mul_assoc, hpT]
  have hgrel : g*(T*T+T) = y := by
    simp only [sub_mul, one_mul, hpTT] at hrel
    have he : T*T+T - ((T*T+T) - g*(T*T+T)) = g*(T*T+T) := by abel
    rw [he] at hrel
    exact hrel
  have hrcomm : Commute g r := by
    rw [hrdef]
    exact (show Commute g p from hgp.trans hpg.symm).add_right (hgT.smul_right (2 : ℕ))
  have hfinal : r*g*r = p := by
    calc
      _ = g*r*r := by rw [hrcomm.eq]
      _ = g + 4 • (g*(T*T+T)) := by
        rw [hrdef]
        simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, hgp,
          mul_assoc, hgT.eq]
        have hTg : T*(T*g) = g*(T*T) := by
          rw [← hgT.eq, ← mul_assoc, ← hgT.eq, mul_assoc]
        rw [hTg]
        abel
      _ = p := by rw [hgrel, hy]; abel
  exact ⟨hpr, hrp, hfinal⟩


omit [NormOneClass A] in
theorem cornerInverseSqrt_properties (p g J : A)
    (hp : p*p = p) (hpg : p*g = g) (hgp : g*p = g)
    (hpJ : star p * J = J * p) (hgJ : star g * J = J * g)
    (hclose : ‖p-g‖ < 1) :
    let r := cornerInverseSqrt p g
    p*r = r ∧ r*p = r ∧ star r * J = J*r ∧ r*g*r = p := by
  let y : A := (1/4 : ℝ) • (p-g)
  have hny : 4*‖y‖ < 1 := by
    simp [y, norm_smul]
    linarith
  have hyJ : star y * J = J*y := by
    simp [y, star_smul, sub_mul, mul_sub, hpJ, hgJ]
  have hsum := (summable_norm_tc hny).of_norm
  have hTJ : star (hT y) * J = J*(hT y) := by
    change star (∑' n, tc n • y^n) * J = J * (∑' n, tc n • y^n)
    rw [tsum_star, ← (hsum.star).tsum_mul_right, ← hsum.tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [star_nsmul, smul_mul_assoc, star_pow_intertwine hyJ n, mul_smul_comm]
  obtain ⟨hpr, hrp, hfinal⟩ := cornerInverseSqrt_algebraic p g hp hpg hgp hclose
  refine ⟨hpr, hrp, ?_, hfinal⟩
  change star (p + 2 • hT y)*J=J*(p+2 • hT y)
  rw [star_add, star_nsmul, add_mul, smul_mul_assoc, hpJ, hTJ, mul_add, mul_smul_comm]

end Novikov.Sampling

end

namespace Novikov.Sampling

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]

omit [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem norm_idempotent_lt_one_eq_zero {q : A} (hq : q*q = q) (hn : ‖q‖ < 1) : q = 0 := by
  have h := norm_mul_le q q
  rw [hq] at h
  have h0 : ‖q‖ = 0 := by nlinarith [norm_nonneg q]
  exact norm_eq_zero.mp h0

omit [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem idemFix_in_corner_of_summable (q a : A) (hqa : q*a = a) (haq : a*q = a)
    (hs : Summable fun n => tc n • (a-a*a)^n) : q*idemFix a = idemFix a ∧ idemFix a*q = idemFix a := by
  let y := a-a*a
  let T := hT y
  have hqy : q*y = y := by simp [y, mul_sub, ← mul_assoc, hqa]
  have hyq : y*q = y := by simp [y, sub_mul, mul_assoc, haq]
  have hL (n : ℕ) (hn : n ≠ 0) : q * y^n = y^n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [pow_succ', ← mul_assoc, hqy]
  have hR (n : ℕ) (hn : n ≠ 0) : y^n*q = y^n := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [pow_succ, mul_assoc, hyq]
  have hqT : q*T = T := by
    change q*(∑' n, tc n • y^n) = _
    rw [← hs.tsum_mul_left]
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · rw [mul_smul_comm, hL n hn]
  have hTq : T*q = T := by
    change (∑' n, tc n • y^n)*q = _
    rw [← hs.tsum_mul_right]
    refine tsum_congr fun n => ?_
    by_cases hn : n = 0
    · simp [hn]
    · rw [smul_mul_assoc, hR n hn]
  constructor
  · change q*(a+(a+a-1)*T) = a+(a+a-1)*T
    rw [mul_add, hqa]
    simp only [← mul_assoc, mul_sub, mul_add, hqa, sub_mul, add_mul, hqT, one_mul]
  · change (a+(a+a-1)*T)*q = a+(a+a-1)*T
    rw [add_mul, haq, mul_assoc, hTq]

omit [NormOneClass A] [NormedAlgebra ℝ A] in
theorem idemFix_in_corner (q a : A) (hqa : q*a = a) (haq : a*q = a)
    (hsmall : 4 * ‖a-a*a‖ < 1) : q*idemFix a = idemFix a ∧ idemFix a*q = idemFix a :=
  idemFix_in_corner_of_summable q a hqa haq (summable_norm_tc hsmall).of_norm

omit [NormOneClass A] [NormedAlgebra ℝ A] in
theorem idemFix_eq_projection_of_close (q a : A)
    (hq : q*q = q) (hqa : q*a = a) (haq : a*q = a)
    (hsmall : 4 * ‖a-a*a‖ < 1) (hclose : ‖idemFix a - a‖ + ‖a-q‖ < 1) :
    idemFix a = q := by
  have he := idemFix_mul_self hsmall
  obtain ⟨hqE,hEq⟩ := idemFix_in_corner q a hqa haq hsmall
  symm
  apply sub_eq_zero.mp
  apply norm_idempotent_lt_one_eq_zero
  · rw [sub_mul, mul_sub, mul_sub, hq, he, hqE, hEq]
    abel
  · rw [norm_sub_rev]
    calc
      ‖idemFix a - q‖ = ‖(idemFix a-a)+(a-q)‖ := by congr 1; abel
      _ ≤ ‖idemFix a-a‖+‖a-q‖ := norm_add_le _ _
      _ < 1 := hclose

omit [NormOneClass A] [CompleteSpace A] in
theorem norm_cornerInverseSqrt_sub_le (p g : A) (hclose : ‖p-g‖ ≤ 1/2) :
    ‖cornerInverseSqrt p g - p‖ ≤ ‖p-g‖ := by
  let y := (1/4 : ℝ) • (p-g)
  have hy : ‖y‖ = ‖p-g‖/4 := by simp [y, norm_smul]; ring
  have hsmall : 4*‖y‖ < 1 := by rw [hy]; linarith
  have h := norm_hT_le hsmall
  change ‖p + 2 • hT y - p‖ ≤ _
  rw [add_sub_cancel_left]
  calc
    _ ≤ (2 : ℝ) * ‖hT y‖ := norm_nsmul_le
    _ ≤ 2*(‖y‖/(1-4*‖y‖)) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ ≤ _ := by
      rw [hy, ← mul_div_assoc, div_le_iff₀ (by linarith)]
      nlinarith [norm_nonneg (p-g)]

omit [NormOneClass A] [CompleteSpace A] in
theorem norm_cornerInverseSqrt_sq_sub_le (p g : A) (hp : p*p=p)
    (hclose : ‖p-g‖ ≤ 1/2) :
    ‖cornerInverseSqrt p g * cornerInverseSqrt p g - p‖ ≤ ‖p-g‖*(2*‖p‖+‖p-g‖) := by
  set r := cornerInverseSqrt p g
  have hr := norm_cornerInverseSqrt_sub_le p g hclose
  have hr' : ‖r‖ ≤ ‖p‖+‖p-g‖ := by
    calc
      _ = ‖(r-p)+p‖ := by rw [sub_add_cancel]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add hr (le_refl _)) |>.trans_eq (add_comm _ _)
  calc
    _ = ‖(r-p)*r+p*(r-p)‖ := by
      rw [show (r-p)*r+p*(r-p)=r*r-p by noncomm_ring [hp]]
    _ ≤ ‖(r-p)*r‖+‖p*(r-p)‖ := norm_add_le _ _
    _ ≤ ‖p-g‖*(‖p‖+‖p-g‖)+‖p‖*‖p-g‖ := by
      gcongr
      · exact (norm_mul_le _ _).trans (mul_le_mul hr hr' (norm_nonneg _) (norm_nonneg _))
      · exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hr (norm_nonneg _))
    _ = _ := by ring

end Novikov.Sampling

namespace Novikov.Sampling

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [StarRing A] [ContinuousStar A] [StarModule ℝ A]

omit [StarRing A] [ContinuousStar A] [StarModule ℝ A] [NormOneClass A] [CompleteSpace A] in
theorem commute_cornerInverseSqrt (p g : A) (hpg : p*g=g) (hgp : g*p=g) :
    Commute g (cornerInverseSqrt p g) := by
  have hp : Commute g p := hgp.trans hpg.symm
  exact hp.add_right ((commute_hT ((hp.sub_right (Commute.refl g)).smul_right (1/4 : ℝ))).smul_right (2 : ℕ))

open Matrix
open scoped Matrix.Norms.Operator

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty ι] [Nonempty κ]

omit [ContinuousStar A] [StarModule ℝ A] [Nonempty ι] [NormOneClass A] [Nonempty κ] in
theorem gramRangeCorrection
    (p Jp : Matrix ι ι A) (Jq : Matrix κ κ A) (i : Matrix κ ι A)
    (hp : p*p=p) (hJp : Jpᴴ=Jp) (hJp₂ : Jp*Jp=1) (hpJ : pᴴ*Jp=Jp*p)
    (hJq : Jqᴴ=Jq) (_hJq₂ : Jq*Jq=1) (hip : i*p=i) :
    let j := HermitianFormData.adjointBetween Jp Jq i
    let g := j*i
    let a := i*j
    let r := cornerInverseSqrt p g
    ‖p-g‖ ≤ 1/2 →
      4*‖a-a*a‖ < 1 →
      ‖idemFix a-a‖ + ‖i‖ * (‖p-g‖*(2*‖p‖ + ‖p-g‖)) * ‖j‖ < 1 →
      idemFix a = HermitianFormData.gramRangeProjection Jp Jq i r := by
  dsimp only
  let j := HermitianFormData.adjointBetween Jp Jq i
  let g := j*i
  let a := i*j
  let r := cornerInverseSqrt p g
  intro hsmallg hsmalla hlarge
  have hpJ' : p*Jp=Jp*pᴴ := by
    calc
      _ = Jp*Jp*p*Jp := by rw [hJp₂, Matrix.one_mul]
      _ = Jp*(Jp*p)*Jp := by simp only [Matrix.mul_assoc]
      _ = Jp*(pᴴ*Jp)*Jp := by rw [hpJ]
      _ = _ := by simp only [Matrix.mul_assoc, hJp₂, Matrix.mul_one]
  have hjp : p*j=j := by
    have hh : pᴴ*iᴴ=iᴴ := by simpa [conjTranspose_mul] using congrArg Matrix.conjTranspose hip
    unfold j HermitianFormData.adjointBetween
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hpJ', Matrix.mul_assoc Jp pᴴ iᴴ, hh]
  have hpg : p*g=g := by
    change p*(j*i)=j*i
    rw [← Matrix.mul_assoc, hjp]
  have hgp : g*p=g := by
    change j*i*p=j*i
    rw [Matrix.mul_assoc, hip]
  have hgJ : gᴴ*Jp=Jp*g := by
    unfold g j HermitianFormData.adjointBetween
    simp only [conjTranspose_mul, hJp, hJq, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc, hJp₂, Matrix.mul_one]
    rw [← Matrix.mul_assoc Jp Jp (iᴴ * (Jq * i)), hJp₂, Matrix.one_mul]
  have hnorm : ‖p-g‖ < 1 := by linarith
  obtain ⟨hpr, hrp, hrgr⟩ := cornerInverseSqrt_algebraic p g hp hpg hgp hnorm
  have hrg : Commute g r := commute_cornerInverseSqrt p g hpg hgp
  have hrrg : r*r*g=p := by rw [Matrix.mul_assoc, ← hrg.eq, ← Matrix.mul_assoc, hrgr]
  have hgrr : g*r*r=p := by rw [hrg.eq, hrgr]
  let q := HermitianFormData.gramRangeProjection Jp Jq i r
  have hrn : (r*j)*(i*r)=p := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc j i r]
    change r*(g*r)=p
    rw [← Matrix.mul_assoc, hrgr]
  have hq : q*q=q := HermitianFormData.gramRangeProjection_sq p Jp Jq i r hrp hrn
  have hqa : q*a=a := by
    calc
      _ = i*(r*r*g)*j := by simp only [q, HermitianFormData.gramRangeProjection, a, g, j, Matrix.mul_assoc]
      _ = _ := by rw [hrrg, hip]
  have haq : a*q=a := by
    calc
      _ = i*(g*r*r)*j := by simp only [q, HermitianFormData.gramRangeProjection, a, g, j, Matrix.mul_assoc]
      _ = _ := by rw [hgrr, hip]
  have hdist : ‖a-q‖ ≤ ‖i‖*(‖p-g‖*(2*‖p‖+‖p-g‖))*‖j‖ := by
    have he : a-q=i*(p-r*r)*j := by
      rw [Matrix.mul_sub, Matrix.sub_mul, hip]
      simp only [q, HermitianFormData.gramRangeProjection, a, j, Matrix.mul_assoc]
    rw [he]
    have hnr : ‖p-r*r‖ ≤ ‖p-g‖*(2*‖p‖+‖p-g‖) := by
      rw [norm_sub_rev]
      exact norm_cornerInverseSqrt_sq_sub_le p g hp hsmallg
    exact (Matrix.linfty_opNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right
        ((Matrix.linfty_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_left hnr (norm_nonneg _)))
        (norm_nonneg _))
  exact idemFix_eq_projection_of_close q a hq hqa haq hsmalla
    ((add_le_add (le_refl _) hdist).trans_lt hlarge)

end Novikov.Sampling

namespace Novikov.Sampling

open Matrix
open scoped Matrix.Norms.Operator

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

omit [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem idemFix_intertwines
    (a : Matrix κ κ A) (g : Matrix ι ι A) (i : Matrix κ ι A)
    (hi : a*i = i*g)
    (ha : Summable fun n => tc n • (a-a*a)^n)
    (hg : Summable fun n => tc n • (g-g*g)^n) :
    idemFix a * i = i * idemFix g := by
  have hy : (a-a*a)*i = i*(g-g*g) := by
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc a a i, hi,
      ← Matrix.mul_assoc a i g, hi, Matrix.mul_assoc]
  have hyk (n : ℕ) : ((a-a*a)^n)*i = i*((g-g*g)^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Matrix.mul_assoc, hy, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, pow_succ]
  let fR : Matrix κ κ A →+ Matrix κ ι A :=
    {toFun := fun z => z*i, map_zero' := Matrix.zero_mul _, map_add' := fun x y => Matrix.add_mul x y i}
  let fL : Matrix ι ι A →+ Matrix κ ι A :=
    {toFun := fun z => i*z, map_zero' := Matrix.mul_zero _, map_add' := fun x y => Matrix.mul_add i x y}
  have hR : HasSum (fun n => (tc n • (a-a*a)^n)*i) (hT (a-a*a)*i) := by
    exact ha.hasSum.map fR (continuous_id.matrix_mul continuous_const)
  have hL : HasSum (fun n => i*(tc n • (g-g*g)^n)) (i*hT (g-g*g)) := by
    exact hg.hasSum.map fL (continuous_const.matrix_mul continuous_id)
  have heq (n : ℕ) : (tc n • (a-a*a)^n)*i = i*(tc n • (g-g*g)^n) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hyk]
  have hTi : hT (a-a*a)*i = i*hT (g-g*g) := by
    have h := hR.congr_fun (fun n => (heq n).symm)
    exact h.unique hL
  unfold idemFix
  have hi₂ : (a+a-1)*i = i*(g+g-1) := by
    simp [Matrix.sub_mul, Matrix.add_mul, hi, Matrix.mul_add, Matrix.mul_sub]
  calc
    _ = a*i+(a+a-1)*(hT (a-a*a)*i) := by rw [Matrix.add_mul, Matrix.mul_assoc]
    _ = i*g+((a+a-1)*i)*hT (g-g*g) := by rw [hi,hTi,Matrix.mul_assoc]
    _ = _ := by rw [hi₂,Matrix.mul_assoc,Matrix.mul_add]

end Novikov.Sampling

namespace Novikov.Sampling

open Matrix
open scoped Matrix.Norms.Operator

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def blockDiagAdd : Matrix ι ι A × Matrix κ κ A →+ Matrix (ι ⊕ κ) (ι ⊕ κ) A where
  toFun := fun z => fromBlocks z.1 0 0 z.2
  map_zero' := fromBlocks_zero
  map_add' := by
    rintro ⟨a,b⟩ ⟨c,d⟩
    ext (i | i) (j | j) <;> simp

omit [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem blockDiag_pow (a : Matrix ι ι A) (b : Matrix κ κ A) (n : ℕ) :
    (fromBlocks a 0 0 b : Matrix (ι ⊕ κ) (ι ⊕ κ) A)^n = fromBlocks (a^n) 0 0 (b^n) := by
  induction n with
  | zero => simp [fromBlocks_one]
  | succ n ih => simp [pow_succ, ih, fromBlocks_multiply]

omit [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A] [DecidableEq ι] [DecidableEq κ] in
theorem blockDiag_defect (a : Matrix ι ι A) (b : Matrix κ κ A) :
    fromBlocks a 0 0 b - (fromBlocks a 0 0 b : Matrix (ι ⊕ κ) (ι ⊕ κ) A) * fromBlocks a 0 0 b =
      fromBlocks (a-a*a) 0 0 (b-b*b) := by
  rw [fromBlocks_multiply]; ext (i | i) (j | j) <;> simp

omit [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem summable_tc_blockDiag (a : Matrix ι ι A) (b : Matrix κ κ A)
    (ha : Summable fun n => tc n • (a-a*a)^n)
    (hb : Summable fun n => tc n • (b-b*b)^n) :
    Summable fun n => tc n • (fromBlocks a 0 0 b -
        (fromBlocks a 0 0 b : Matrix (ι ⊕ κ) (ι ⊕ κ) A) * fromBlocks a 0 0 b)^n := by
  have hc : Continuous (blockDiagAdd (A := A) (ι := ι) (κ := κ)) := by
    apply continuous_matrix
    intro i j
    rcases i with i | i <;> rcases j with j | j
    · change Continuous (fun z : Matrix ι ι A × Matrix κ κ A => z.1 i j)
      fun_prop
    · change Continuous (fun _ : Matrix ι ι A × Matrix κ κ A => (0 : A))
      exact continuous_const
    · change Continuous (fun _ : Matrix ι ι A × Matrix κ κ A => (0 : A))
      exact continuous_const
    · change Continuous (fun z : Matrix ι ι A × Matrix κ κ A => z.2 i j)
      fun_prop
  have h := (ha.hasSum.prodMk hb.hasSum).map (blockDiagAdd (A := A) (ι := ι) (κ := κ)) hc
  refine h.summable.congr fun n => ?_
  simp [blockDiagAdd, blockDiag_defect, blockDiag_pow, fromBlocks_smul]

omit [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A] in
theorem idemFix_blockDiag (a : Matrix ι ι A) (b : Matrix κ κ A)
    (ha : Summable fun n => tc n • (a-a*a)^n)
    (hb : Summable fun n => tc n • (b-b*b)^n) :
    idemFix (fromBlocks a 0 0 b : Matrix (ι ⊕ κ) (ι ⊕ κ) A) =
      fromBlocks (idemFix a) 0 0 (idemFix b) := by
  let z : Matrix (ι ⊕ κ) (ι ⊕ κ) A := fromBlocks a 0 0 b
  let e : Matrix (ι ⊕ κ) ι A := fromRows 1 0
  let f : Matrix (ι ⊕ κ) κ A := fromRows 0 1
  have hz : Summable fun n => tc n • (z-z*z)^n := summable_tc_blockDiag a b ha hb
  have he : z*e=e*a := by simp [z,e,fromBlocks_mul_fromRows,fromRows_mul]
  have hf : z*f=f*b := by simp [z,f,fromBlocks_mul_fromRows,fromRows_mul]
  have hE := idemFix_intertwines z a e he hz ha
  have hF := idemFix_intertwines z b f hf hz hb
  have h1 : fromCols e f = 1 := by
    ext (i | i) (j | j) <;> simp [e,f,Matrix.one_apply]
  have h2 : fromCols (e*idemFix a) (f*idemFix b) = fromBlocks (idemFix a) 0 0 (idemFix b) := by
    ext (i | i) (j | j) <;> simp [e,f,fromRows_mul]
  calc
    idemFix z = idemFix z * fromCols e f := by rw [h1, Matrix.mul_one]
    _ = _ := by rw [mul_fromCols,hE,hF,h2]

end Novikov.Sampling

namespace Novikov.Sampling

open Filter Topology

theorem eventually_idemFix_eq_of_tendsto
    {A N : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (l : Filter N) (g : N → A) (p : A) (hp : p*p=p)
    (hg : Tendsto g l (𝓝 p))
    (hcorner : ∀ n, p*g n=g n ∧ g n*p=g n) :
    ∀ᶠ n in l, idemFix (g n)=p ∧ ‖p-g n‖ < 1 ∧
      Summable (fun k => tc k • (g n-g n*g n)^k) := by
  have hD : Tendsto (fun n => 4 * ‖g n-g n*g n‖) l (𝓝 0) := by
    have hh := ((hg.sub (hg.mul hg)).norm.const_mul 4)
    simpa only [hp, sub_self, norm_zero, mul_zero] using hh
  have hsmall : ∀ᶠ n in l, 4 * ‖g n-g n*g n‖ < 1 := hD.eventually_lt_const zero_lt_one
  have hconst : Tendsto (fun _ : N => p) l (𝓝 p) := tendsto_const_nhds
  have hnear : ∀ᶠ n in l, ‖p-g n‖ < 1 := by
    have hh := (hconst.sub hg).norm
    have hh' : Tendsto (fun n => ‖p-g n‖) l (𝓝 0) := by simpa using hh
    exact hh'.eventually_lt_const zero_lt_one
  have hfix : Tendsto (fun n => idemFix (g n)) l (𝓝 p) := by
    have hc := continuousAt_idemFix (a := p) (by rw [hp, sub_self, norm_zero, mul_zero]; norm_num)
    simpa only [Function.comp_def, idemFix_of_idem hp] using hc.tendsto.comp hg
  have hclose : ∀ᶠ n in l, ‖idemFix (g n)-g n‖+‖g n-p‖ < 1 := by
    have h := (hfix.sub hg).norm.add ((hg.sub hconst).norm)
    have h' : Tendsto (fun n => ‖idemFix (g n)-g n‖+‖g n-p‖) l (𝓝 0) := by simpa using h
    exact h'.eventually_lt_const zero_lt_one
  filter_upwards [hsmall,hnear,hclose] with n hs hn hc
  exact ⟨idemFix_eq_projection_of_close p (g n) hp (hcorner n).1 (hcorner n).2 hs hc,
    hn, (summable_norm_tc hs).of_norm⟩

end Novikov.Sampling

namespace Novikov.Sampling

open Matrix
open scoped Matrix.Norms.Operator

variable {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℝ A] [CompleteSpace A]
  [StarRing A] [StarModule ℝ A]
  {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [Nonempty ι] [Nonempty κ]

omit [StarModule ℝ A] [Nonempty κ] [NormOneClass A] [Nonempty ι] in
theorem gramRangeCorrection_of_summable
    (p Jp : Matrix ι ι A) (Jq : Matrix κ κ A) (i : Matrix κ ι A)
    (hp : p*p=p) (hJp₂ : Jp*Jp=1) (hpJ : pᴴ*Jp=Jp*p) (hip : i*p=i) :
    let j := HermitianFormData.adjointBetween Jp Jq i
    let g := j*i
    let a := i*j
    let r := cornerInverseSqrt p g
    ‖p-g‖ < 1 → idemFix g = p →
      Summable (fun n => tc n • (a-a*a)^n) →
      Summable (fun n => tc n • (g-g*g)^n) →
      idemFix a = HermitianFormData.gramRangeProjection Jp Jq i r := by
  dsimp only
  let j := HermitianFormData.adjointBetween Jp Jq i
  let g := j*i
  let a := i*j
  let r := cornerInverseSqrt p g
  intro hclose hfixg hsa hsg
  have hpJ' : p*Jp=Jp*pᴴ := by
    calc
      _ = Jp*Jp*p*Jp := by rw [hJp₂, Matrix.one_mul]
      _ = Jp*(Jp*p)*Jp := by simp only [Matrix.mul_assoc]
      _ = Jp*(pᴴ*Jp)*Jp := by rw [hpJ]
      _ = _ := by simp only [Matrix.mul_assoc, hJp₂, Matrix.mul_one]
  have hjp : p*j=j := by
    have hh : pᴴ*iᴴ=iᴴ := by simpa [conjTranspose_mul] using congrArg Matrix.conjTranspose hip
    unfold j HermitianFormData.adjointBetween
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hpJ', Matrix.mul_assoc Jp pᴴ iᴴ, hh]
  have hpg : p*g=g := by
    change p*(j*i)=j*i
    rw [← Matrix.mul_assoc, hjp]
  have hgp : g*p=g := by
    change j*i*p=j*i
    rw [Matrix.mul_assoc, hip]
  obtain ⟨hpr, hrp, hrgr⟩ := cornerInverseSqrt_algebraic p g hp hpg hgp hclose
  have hrg : Commute g r := commute_cornerInverseSqrt p g hpg hgp
  have hrrg : r*r*g=p := by rw [Matrix.mul_assoc, ← hrg.eq, ← Matrix.mul_assoc, hrgr]
  have hgrr : g*r*r=p := by rw [hrg.eq, hrgr]
  let q := HermitianFormData.gramRangeProjection Jp Jq i r
  have hqa : q*a=a := by
    calc
      _ = i*(r*r*g)*j := by simp only [q, HermitianFormData.gramRangeProjection, a, g, j, Matrix.mul_assoc]
      _ = _ := by rw [hrrg, hip]
  have haq : a*q=a := by
    calc
      _ = i*(g*r*r)*j := by simp only [q, HermitianFormData.gramRangeProjection, a, g, j, Matrix.mul_assoc]
      _ = _ := by rw [hgrr, hip]
  have hfixi := idemFix_intertwines a g i (by simp [a,g,Matrix.mul_assoc]) hsa hsg
  change idemFix g = p at hfixg
  rw [hfixg, hip] at hfixi
  obtain ⟨_,heq⟩ := idemFix_in_corner_of_summable q a hqa haq hsa
  change idemFix a = q
  rw [← heq]
  change idemFix a * ((i*r)*(r*j)) = (i*r)*(r*j)
  calc
    _ = ((idemFix a * i)*r)*(r*j) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hfixi]

end Novikov.Sampling
