module

public import Novikov.BottStepBounds
public import Novikov.BottContinuity
public import Novikov.BottCorrection

@[expose] public section

noncomputable section

open scoped Classical Matrix unitInterval
open Matrix Bost WithLp

namespace Novikov.Cut

def normGrowth (C V : ℝ) : ℕ → ℝ
  | 0 => V
  | n+1 => stepBound (3^n) (argumentBound (3^n) C (normGrowth C V n))

def errorMultiplier (C V : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => stepErrorFactor (3^n) (argumentBound (3^n) C (normGrowth C V n)) * errorMultiplier C V n

theorem argumentBound_nonneg {L C V : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) (hV : 0 ≤ V) :
    0 ≤ argumentBound L C V := by unfold argumentBound; positivity

theorem stepBound_nonneg {L M : ℝ} (hL : 0 ≤ L) (_hM : 0 ≤ M) :
    0 ≤ stepBound L M := by unfold stepBound; positivity

theorem stepErrorFactor_nonneg {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) :
    0 ≤ stepErrorFactor L M := by
  have h := stepBound_nonneg hL hM
  unfold stepErrorFactor
  positivity

theorem normGrowth_nonneg {C V : ℝ} (hC : 0 ≤ C) (hV : 0 ≤ V) :
    ∀ n, 0 ≤ normGrowth C V n := by
  intro n
  induction n with
  | zero => exact hV
  | succ n ih => exact stepBound_nonneg (by positivity) (argumentBound_nonneg (by positivity) hC ih)

theorem errorMultiplier_nonneg {C V : ℝ} (hC : 0 ≤ C) (hV : 0 ≤ V) :
    ∀ n, 0 ≤ errorMultiplier C V n := by
  intro n
  induction n with
  | zero => simp [errorMultiplier]
  | succ n ih => exact mul_nonneg (stepErrorFactor_nonneg (by positivity)
      (argumentBound_nonneg (by positivity) hC (normGrowth_nonneg hC hV n))) ih

theorem argumentBound_mono {L C V V' : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) (_hV : 0 ≤ V)
    (h : V ≤ V') : argumentBound L C V ≤ argumentBound L C V' := by
  unfold argumentBound
  gcongr

theorem stepBound_mono {L M M' : ℝ} (_hL : 0 ≤ L) (hM : 0 ≤ M) (h : M ≤ M') :
    stepBound L M ≤ stepBound L M' := by
  unfold stepBound
  gcongr

theorem stepErrorFactor_mono {L M M' : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M) (h : M ≤ M') :
    stepErrorFactor L M ≤ stepErrorFactor L M' := by
  have h₁ := stepBound_nonneg hL hM
  have h₂ := stepBound_nonneg hL (hM.trans h)
  unfold stepErrorFactor
  gcongr; exact stepBound_mono hL hM h

variable {G A ι : Type*} [Group G] [NonUnitalCStarAlgebra A]
  {α : IsometricAction ℂ G A} [α.PreservesStar] [Fintype ι] [DecidableEq ι]

local notation "B" => CutAlgebra α
local notation "Mtx" => Matrix ι ι B

theorem sphereTower_norm_error
    (q : RingSeminorm Mtx) (hreal : ∀ (r : ℝ) (a : Mtx), q (r•a) ≤ ‖r‖*q a)
    (hcomplex : ∀ (r : ℂ) (a : Mtx), q (r•a) ≤ ‖r‖*q a)
    (J v : Mtx) (z : ι→ EFin G) {C V E r : ℝ} (hC : 0 ≤ C) (hV : 0 ≤ V) (hE : 0 ≤ E) (hr : 0 ≤ r)
    (hdiag : ∀ D : ι → ℝ, (∀ i, |D i| ≤ 1) → q (realDiagonal (R := B) D) ≤ 1)
    (hsharp : ∀ a : Mtx, q (sharp J a) ≤ C*q a)
    (hv : q v ≤ V) (he : q (v*v-v) ≤ E)
    (hpropJ : Propagates z 0 J) (hpropv : Propagates z r v)
    (hJ : Jᴴ=J) (hJJ : J*J=1) (hvJ : vᴴ*J=J*v) (hJpos : ∀ i k, z i ≠ z k → J i k=0)
    {m : ℕ} (hsmall : ∀ k < m, 4*(errorMultiplier C V k*E) ≤ 1)
    (hlocal : 7*(2*(m:ℝ)*(6^m*r)) < delta m) (shift : I) :
    ∀ n ≤ m, ∀ x : Fin n → Sphere,
      let w := sphereTower J v z m shift n x
      (copySeminorm q n) w ≤ normGrowth C V n ∧
      (copySeminorm q n) (w*w-w) ≤ errorMultiplier C V n*E := by
  intro n
  induction n with
  | zero =>
    intro hn x
    simp [sphereTower,copySeminorm,normGrowth,errorMultiplier,hv,he]
  | succ n ih =>
    intro hn x
    have hn' : n < m := by omega
    let xn := fun k : Fin n => x k.castSucc
    let vn := sphereTower J v z m shift n xn
    let Jn := blockPairing J n
    let zn := fun i => z (original n i)
    let qn := copySeminorm q n
    let qn' := copySeminorm q (n+1)
    let L : ℝ := 3^n
    let Vn := normGrowth C V n
    let En := errorMultiplier C V n*E
    let M := argumentBound L C (qn vn)
    let M' := argumentBound L C Vn
    have hL : 1 ≤ L := one_le_pow₀ (by norm_num)
    have hVn : 0 ≤ Vn := normGrowth_nonneg hC hV n
    have hEn : 0 ≤ En := mul_nonneg (errorMultiplier_nonneg hC hV n) hE
    have ⟨hvn,hen⟩ : qn vn ≤ Vn ∧ qn (vn*vn-vn) ≤ En := ih (by omega) xn
    have hM : M ≤ M' := argumentBound_mono (by linarith) hC (apply_nonneg qn _) hvn
    have hM0 : 0 ≤ M := argumentBound_nonneg (by linarith) hC (apply_nonneg qn _)
    have hqnReal := copySeminorm_smul_le q hreal n
    have hqnComplex := copySeminorm_smul_le q hcomplex n
    have hqnDiag := copySeminorm_diagonal_le q hdiag n
    have hqnSharp := copySeminorm_sharp_le q J hsharp n
    have hpropJn := blockPairing_propagates hpropJ n
    have hpropvn := sphereTower_propagates hr hpropJ hpropv m shift n xn
    have hJJn := blockPairing_sq hJJ n
    have hvJn := sphereTower_orthogonal hJ hJJ hvJ z hJpos m shift n xn
    have hlocal' : 7*(2*((n+1:ℕ):ℝ)*(6^n*r)) < delta m := by
      refine lt_of_le_of_lt ?_ hlocal
      have hnm : (n+1:ℝ) ≤ m := by exact_mod_cast hn
      have hpow : (6:ℝ)^n ≤ 6^m := pow_le_pow_right₀ (by norm_num) (by omega)
      gcongr
    have hsmall' : 4*qn (vn*vn-vn) ≤ 1 := (mul_le_mul_of_nonneg_left hen (by norm_num)).trans (hsmall n hn')
    dsimp only
    rw [sphereTower]
    cases hh : x (Fin.last n) using OnePoint.rec with
    | infty =>
      have hnorm : qn' (Matrix.comp _ _ _ _ _ (Column.third (Matrix (IndexCopies ι n) (IndexCopies ι n) B))) ≤ L := by
        rw [copySeminorm_comp]
        simpa [blockSeminorm_apply] using semi_third_le qn (semi_diag_one qn hqnDiag)
      constructor
      · refine hnorm.trans ?_
        change L ≤ stepBound L M'
        unfold stepBound
        exact le_add_of_nonneg_right (by positivity)
      · have hIdem : Matrix.comp _ _ _ _ _ (Column.third (Matrix (IndexCopies ι n) (IndexCopies ι n) B)) *
            Matrix.comp _ _ _ _ _ (Column.third (Matrix (IndexCopies ι n) (IndexCopies ι n) B)) =
            Matrix.comp _ _ _ _ _ (Column.third (Matrix (IndexCopies ι n) (IndexCopies ι n) B)) := by
          change (Matrix.compRingEquiv _ _ _) _ * (Matrix.compRingEquiv _ _ _) _ =
            (Matrix.compRingEquiv _ _ _) _
          rw [← map_mul,scalarThird_idem]
        change qn' (Matrix.comp _ _ _ _ _ (Column.third _) * Matrix.comp _ _ _ _ _ (Column.third _) -
          Matrix.comp _ _ _ _ _ (Column.third _)) ≤ _
        rw [hIdem,sub_self,map_zero]
        exact mul_nonneg (errorMultiplier_nonneg hC hV _) hE
    | coe p =>
      let D := cutoffChi zn (n+1) (delta m) shift p.2
      let H := cutoffEta zn (n+1) (delta m) shift p.2
      let F := cutStage Jn vn D H p.1
      have hF := semi_cutStage_bound qn hqnReal hqnComplex vn Jn D H p.1 hL hC hqnDiag hqnSharp
        (cutoffChi_abs_le _ _ _ _ _) (cutoffEta_abs_le _ _ _ _ _)
      have hFerror := semi_cutStage_error qn hqnReal hqnComplex vn Jn (t := p.2)
        (mul_nonneg (by positivity) hr) hpropJn hJJn hpropvn hvJn (n+1) hlocal'
        shift.2.1 shift.2.2 p.1 hL hC hqnDiag hqnSharp hsmall'
      constructor
      · change qn' (Matrix.comp _ _ _ _ _ F) ≤ _
        rw [copySeminorm_comp]
        exact hF.trans (stepBound_mono (by linarith) hM0 hM)
      · let f := Matrix.compRingEquiv (Fin 3) (IndexCopies ι n) B
        change qn' (f F*f F-f F) ≤ _
        rw [← map_mul,← map_sub]
        change qn' (Matrix.comp _ _ _ _ _ (F*F-F)) ≤ _
        rw [copySeminorm_comp]
        have hfact := stepErrorFactor_mono (by linarith : 0 ≤ L) hM0 hM
        have hfact0 := stepErrorFactor_nonneg (by linarith : 0 ≤ L) hM0
        refine hFerror.trans ((mul_le_mul hfact hen (apply_nonneg qn _) (hfact0.trans hfact)).trans_eq ?_)
        change stepErrorFactor L M' * En = (stepErrorFactor L M' * errorMultiplier C V n) * E
        unfold En
        ring

end Novikov.Cut
