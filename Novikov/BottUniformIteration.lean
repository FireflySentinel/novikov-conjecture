module

public import Novikov.BottIteration
public import Novikov.Positions

@[expose] public section

noncomputable section

open scoped Classical Matrix unitInterval
open Matrix Bost WithLp

namespace Novikov.Cut

variable {G A ι : Type*} [Group G] [NonUnitalCStarAlgebra A]
  {α : IsometricAction ℂ G A} [α.PreservesStar] [Fintype ι] [DecidableEq ι]

local notation "B" => CutAlgebra α
local notation "Mtx" => Matrix ι ι B

theorem sphereTower_uniform_norm_error
    (q : RingSeminorm Mtx) (hreal : ∀ (r : ℝ) (a : Mtx), q (r•a) ≤ ‖r‖*q a)
    (hcomplex : ∀ (r : ℂ) (a : Mtx), q (r•a) ≤ ‖r‖*q a)
    (J v : Mtx) (z : ι→ EFin G) {C V E : ℝ} (hC : 0 ≤ C) (hV : 0 ≤ V) (hE : 0 ≤ E)
    (hdiag : ∀ D : ι → ℝ, (∀ i, |D i| ≤ 1) → q (realDiagonal (R := B) D) ≤ 1)
    (hsharp : ∀ a : Mtx, q (sharp J a) ≤ C*q a)
    (hv : q v ≤ V) (he : q (v*v-v) ≤ E)
    (hpropJ : Propagates z 0 J)
    (hJ : Jᴴ=J) (hJJ : J*J=1) (hvJ : vᴴ*J=J*v) (hJpos : ∀ i k, z i ≠ z k → J i k=0)
    {m : ℕ} (hsmall : ∀ k < m, 4*(errorMultiplier C V k*E) ≤ 1)
    (hm : 0 < m) :
    ∀ n ≤ m, ∀ x : Fin n → Sphere,
      let w := sphereTower J v z m (0:I) n x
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
    let vn := sphereTower J v z m (0:I) n xn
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
    have hVn : 0 ≤ Vn := normGrowth_nonneg (C := C) hV n
    have hEn : 0 ≤ En := mul_nonneg (errorMultiplier_nonneg (C := C) (V := V) n) hE
    have ⟨hvn,hen⟩ : qn vn ≤ Vn ∧ qn (vn*vn-vn) ≤ En := ih (by omega) xn
    have hM : M ≤ M' := argumentBound_mono (by linarith) hC hvn
    have hM0 : 0 ≤ M := argumentBound_nonneg (by linarith) hC (apply_nonneg qn _)
    have hqnReal := copySeminorm_smul_le q hreal n
    have hqnComplex := copySeminorm_smul_le q hcomplex n
    have hqnDiag := copySeminorm_diagonal_le q hdiag n
    have hqnSharp := copySeminorm_sharp_le q J hsharp n
    have hpropJn := blockPairing_propagates hpropJ n
    have hpropvn : Propagates zn 2 vn := by
      intro i k
      exact ⟨fun _ => dist1_le_two _ _,fun g h => (h (dist1_le_two _ _)).elim⟩
    have hJJn := blockPairing_sq hJJ n
    have hvJn := sphereTower_orthogonal hJ hJJ hvJ z hJpos m 0 n xn
    have hlocal' : 7*(2*(0:ℝ)*2) < delta m := by
      simp only [mul_zero,zero_mul]
      unfold delta
      positivity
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
        exact mul_nonneg (errorMultiplier_nonneg (C := C) (V := V) _) hE
    | coe p =>
      let D := cutoffChi zn 0 (delta m) 0 p.2
      let H := cutoffEta zn 0 (delta m) 0 p.2
      let F := cutStage Jn vn D H p.1
      have hF := semi_cutStage_bound qn hqnReal hqnComplex vn Jn D H p.1 hL hC hqnDiag hqnSharp
        (cutoffChi_abs_le _ _ _ _ _) (cutoffEta_abs_le _ _ _ _ _)
      have hFerror := semi_cutStage_error qn hqnReal hqnComplex vn Jn (r:=2) (δ:=delta m) (t := p.2) (shift:=0)
        (by norm_num) hpropJn hJJn hpropvn hvJn 0 (by simpa using hlocal')
        (by norm_num) (by norm_num) p.1 hL hC hqnDiag hqnSharp hsmall'
      have hDF : (fun i : IndexCopies ι n => chi (delta m) (p.2-(0:I).val*gap (zn i) (n+1))) = D := by
        funext i
        simp [D,cutoffChi,cutCenter]
      have hHF : (fun i : IndexCopies ι n => eta (delta m) (p.2-(0:I).val*gap (zn i) (n+1))) = H := by
        funext i
        simp [H,cutoffEta,cutCenter]
      change qn' (Matrix.comp _ _ _ _ _ (cutStage Jn vn _ _ p.1)) ≤ _ ∧
        qn' (Matrix.comp _ _ _ _ _ (cutStage Jn vn _ _ p.1) *
          Matrix.comp _ _ _ _ _ (cutStage Jn vn _ _ p.1) -
          Matrix.comp _ _ _ _ _ (cutStage Jn vn _ _ p.1)) ≤ _
      rw [hDF,hHF]
      constructor
      · change qn' (Matrix.comp _ _ _ _ _ F) ≤ _
        rw [copySeminorm_comp]
        exact hF.trans (stepBound_mono hM0 hM)
      · let f := Matrix.compRingEquiv (Fin 3) (IndexCopies ι n) B
        change qn' (f F*f F-f F) ≤ _
        rw [← map_mul,← map_sub]
        change qn' (Matrix.comp _ _ _ _ _ (F*F-F)) ≤ _
        rw [copySeminorm_comp]
        have hfact := stepErrorFactor_mono (by linarith : 0 ≤ L) hM0 hM
        have hfact0 := stepErrorFactor_nonneg (M := M) (by linarith : 0 ≤ L)
        refine hFerror.trans ((mul_le_mul hfact hen (apply_nonneg qn _) (hfact0.trans hfact)).trans_eq ?_)
        change stepErrorFactor L M' * En = (stepErrorFactor L M' * errorMultiplier C V n) * E
        unfold En
        ring

end Novikov.Cut
