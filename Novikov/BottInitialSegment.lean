module

public import Novikov.BottUniformIteration
public import Novikov.BottCorrectedFamily
public import Novikov.BottExactTower

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator unitInterval
open Matrix Bost WithLp

namespace Novikov.Cut

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
  [StarRing R] [StarModule ℝ R] [ContinuousStar R]

def correctionSegment (v : R) (s : I) : R := v+(s:ℝ) • (idemFix v-v)

omit [CompleteSpace R] [StarRing R] [StarModule ℝ R] [ContinuousStar R] in
theorem correctionSegment_continuous (v : R) : Continuous (correctionSegment v) :=
  continuous_const.add (continuous_subtype_val.smul continuous_const)

omit [CompleteSpace R] [StarRing R] [StarModule ℝ R] [ContinuousStar R] in
theorem correctionSegment_zero (v : R) : correctionSegment v 0=v := by
  simp [correctionSegment]

omit [CompleteSpace R] [StarRing R] [StarModule ℝ R] [ContinuousStar R] in
theorem correctionSegment_one (v : R) : correctionSegment v 1=idemFix v := by
  simp [correctionSegment]

omit [CompleteSpace R] in
theorem correctionSegment_orthogonal (v J : R) (hvJ : star v*J=J*v) (s : I) :
    star (correctionSegment v s)*J=J*correctionSegment v s := by
  have h := star_idemFix_intertwine hvJ
  unfold correctionSegment
  simp only [star_add,star_smul,star_trivial,star_sub,add_mul,mul_add,smul_mul_assoc,
    mul_smul_comm,sub_mul,mul_sub,h,hvJ]

def segmentNormBound (V : ℝ) := 2*V+1

def segmentErrorFactor (V : ℝ) := 1+2*(2*V+1)*(3*V+2)

omit [StarRing R] [StarModule ℝ R] [ContinuousStar R] in
theorem correctionSegment_bounds (q : RingSeminorm R) (hq : Continuous q)
    {C : ℝ} (hC : ∀ a : R, ‖a‖≤C*q a)
    (hreal : ∀ r : ℝ, ∀ a : R, q (r•a)≤‖r‖*q a)
    (h1 : q 1 ≤ 1) (v : R) {V E : ℝ} (hV : 0 ≤ V) (hE : 0 ≤ E)
    (hv : q v ≤ V) (he : q (v*v-v) ≤ E) (hsmall : 8*E ≤ 1) (s : I) :
    q (correctionSegment v s) ≤ segmentNormBound V ∧
      q (correctionSegment v s*correctionSegment v s-correctionSegment v s) ≤ segmentErrorFactor V*E := by
  have he' : q (v-v*v) ≤ E := by rw [← neg_sub (v*v) v,map_neg_eq_map]; exact he
  have hp : q (idemFix v-v) ≤ 2*(2*V+1)*E := by
    refine (seminorm_idemFix_sub_le' q hC hq ((mul_le_mul_of_nonneg_left he' (by norm_num)).trans hsmall)).trans ?_
    calc
      _ ≤ (2*V+1)*(2*E) := by gcongr
      _ = _ := by ring
  have hΔ : q ((s:ℝ) • (idemFix v-v)) ≤ 2*(2*V+1)*E := by
    refine (hreal _ _).trans ?_
    rw [Real.norm_of_nonneg s.2.1]
    exact ((mul_le_of_le_one_left (apply_nonneg q _) s.2.2).trans hp)
  let w := correctionSegment v s
  have hN : q w ≤ segmentNormBound V := by
    unfold w correctionSegment segmentNormBound
    refine (map_add_le_add q _ _).trans ((add_le_add hv hΔ).trans ?_)
    nlinarith [mul_nonneg (show 0 ≤ 1-8*E by linarith) (show 0 ≤ 2*V+1 by linarith)]
  have hD : q (w-v) ≤ 2*(2*V+1)*E := by
    unfold w correctionSegment
    rw [add_sub_cancel_left]
    exact hΔ
  have hpoly : w*w-w = v*v-v+(w-v)*w+v*(w-v)-(w-v) := by noncomm_ring
  have hA : q ((w-v)*w) ≤ (2*(2*V+1)*E)*(2*V+1) :=
    (map_mul_le_mul q _ _).trans (mul_le_mul hD hN (apply_nonneg _ _) (by positivity))
  have hB : q (v*(w-v)) ≤ V*(2*(2*V+1)*E) :=
    (map_mul_le_mul q _ _).trans (mul_le_mul hv hD (apply_nonneg _ _) hV)
  refine ⟨hN,?_⟩
  rw [hpoly]
  calc
    _ ≤ E + (2*(2*V+1)*E)*(2*V+1) + V*(2*(2*V+1)*E) + 2*(2*V+1)*E :=
      (map_sub_le_add q _ _).trans (add_le_add
        ((map_add_le_add q _ _).trans (add_le_add ((map_add_le_add q _ _).trans (add_le_add he hA)) hB)) hD)
    _ = segmentErrorFactor V*E := by unfold segmentErrorFactor; ring

section Tower

variable {G A ι : Type*} [Group G] [NonUnitalCStarAlgebra A]
  {α : IsometricAction ℂ G A} [α.PreservesStar] [Fintype ι] [DecidableEq ι]

local notation "B" => CutAlgebra α
local notation "Mtx" => Matrix ι ι B

theorem segmentNormBound_controlled {V : ℕ→ℝ} (hV : ExpControlled V) :
    ExpControlled fun n=>segmentNormBound (V n) :=
  expControlled_add (expControlled_mul (expControlled_const 2 (by norm_num)) hV)
    (expControlled_const 1 (by norm_num))

theorem segmentErrorFactor_controlled {V : ℕ→ℝ} (hV : ExpControlled V) :
    ExpControlled fun n=>segmentErrorFactor (V n) :=
  expControlled_add (expControlled_const 1 (by norm_num))
    (expControlled_mul (expControlled_mul (expControlled_const 2 (by norm_num))
      (segmentNormBound_controlled hV))
      (expControlled_add (expControlled_mul (expControlled_const 3 (by norm_num)) hV)
        (expControlled_const 2 (by norm_num))))

theorem segmentTower_small (q : RingSeminorm Mtx) (hq : Continuous q)
    (hentry : ∀ a i j, ‖a i j‖ ≤ q a)
    (hreal : ∀ (r : ℝ) (a : Mtx), q (r•a) ≤ ‖r‖*q a)
    (hcomplex : ∀ (r : ℂ) (a : Mtx), q (r•a) ≤ ‖r‖*q a)
    (J v : Mtx) (z : ι→EFin G) {C V E : ℝ} (hC : 0 ≤ C) (hV : 0 ≤ V) (hE : 0 ≤ E)
    (hdiag : ∀ D : ι → ℝ, (∀ i, |D i| ≤ 1) → q (realDiagonal (R := B) D) ≤ 1)
    (hsharp : ∀ a : Mtx, q (sharp J a) ≤ C*q a)
    (hv : q v ≤ V) (he : q (v*v-v) ≤ E) (hbase : 8*E ≤ 1)
    (hpropJ : Propagates z 0 J) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hvJ : vᴴ*J=J*v) (hJpos : ∀ i k, z i ≠ z k → J i k=0)
    {m : ℕ} (hm : 0 < m)
    (hsmall : ∀ k ≤ m, 4*(errorMultiplier C (segmentNormBound V) k*(segmentErrorFactor V*E)) < 1)
    (s : I) (x : Fin m→Sphere) :
    4*(copySeminorm q m) (sphereTower J (correctionSegment v s) z m 0 m x -
      sphereTower J (correctionSegment v s) z m 0 m x*sphereTower J (correctionSegment v s) z m 0 m x) < 1 := by
  let _ : @ContinuousStar Mtx (@UniformSpace.toTopologicalSpace _
      (@PseudoMetricSpace.toUniformSpace _ (@SeminormedRing.toPseudoMetricSpace _
        (@NormedRing.toSeminormedRing _ Matrix.linftyOpNormedRing)))) inferInstance :=
    inferInstanceAs (@ContinuousStar Mtx (instTopologicalSpaceMatrix) inferInstance)
  have h1 := semi_diag_one q hdiag
  obtain ⟨hn,he'⟩ := correctionSegment_bounds q hq (copySeminorm_op_le q hentry 0)
    hreal h1 v hV hE hv he hbase s
  have hs := correctionSegment_orthogonal v J hvJ s
  obtain ⟨_,h⟩ := sphereTower_uniform_norm_error q hreal hcomplex J (correctionSegment v s) z
    hC (by unfold segmentNormBound; positivity) (by unfold segmentErrorFactor; positivity)
    hdiag hsharp hn he' hpropJ hJ hJJ hs hJpos (fun k hk=>(hsmall k hk.le).le) hm m le_rfl x
  rw [← neg_sub (sphereTower J (correctionSegment v s) z m 0 m x * sphereTower J (correctionSegment v s) z m 0 m x)
    (sphereTower J (correctionSegment v s) z m 0 m x),map_neg_eq_map]
  exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_lt (hsmall m le_rfl)

theorem segmentTower_class (q : RingSeminorm Mtx) (hq : Continuous q)
    (hentry : ∀ a i j, ‖a i j‖ ≤ q a) (J v : Mtx) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hvJ : vᴴ*J=J*v) (z : ι→EFin G) (hJpos : ∀ i k, z i ≠ z k → J i k=0)
    {m : ℕ} (hm : 0 < m)
    (hsmall : ∀ s : I, ∀ x : Sigma m,
      4*(copySeminorm q m) (sphereTower J (correctionSegment v s) z m 0 m x -
        sphereTower J (correctionSegment v s) z m 0 m x*sphereTower J (correctionSegment v s) z m 0 m x) < 1)
    (hbase : 4*q (v-v*v)<1)
    (hfull : ∀ p : I×Sigma m,
      4*(copySeminorm q m) (sphereTower J v z m p.1 m p.2 -
        sphereTower J v z m p.1 m p.2*sphereTower J v z m p.1 m p.2) < 1) :
    let p := idemFix v
    let hp := idemFix_mul_self_seminorm q (copySeminorm_op_le q hentry 0) hbase
    let hpJ := by
      let _ : @ContinuousStar Mtx (@UniformSpace.toTopologicalSpace _
        (@PseudoMetricSpace.toUniformSpace _ (@SeminormedRing.toPseudoMetricSpace _
          (@NormedRing.toSeminormedRing _ Matrix.linftyOpNormedRing)))) inferInstance :=
        inferInstanceAs (@ContinuousStar Mtx (instTopologicalSpaceMatrix) inferInstance)
      exact star_idemFix_intertwine hvJ
    Witt.ofData (correctedSphereFamilyForm q hq hentry J v hJ hJJ hvJ z hJpos hm hfull 0) =
      Witt.ofData (exactTowerForm p J hp hJ hJJ hpJ z hJpos hm m) := by
  dsimp only
  let _ : @ContinuousStar Mtx (@UniformSpace.toTopologicalSpace _
    (@PseudoMetricSpace.toUniformSpace _ (@SeminormedRing.toPseudoMetricSpace _
      (@NormedRing.toSeminormedRing _ Matrix.linftyOpNormedRing)))) inferInstance :=
    inferInstanceAs (@ContinuousStar Mtx (instTopologicalSpaceMatrix) inferInstance)
  let T := Matrix (IndexCopies ι m) (IndexCopies ι m) B
  let _ : @ContinuousStar T (@UniformSpace.toTopologicalSpace _
    (@PseudoMetricSpace.toUniformSpace _ (@SeminormedRing.toPseudoMetricSpace _
      (@NormedRing.toSeminormedRing _ Matrix.linftyOpNormedRing)))) inferInstance :=
    inferInstanceAs (@ContinuousStar T (instTopologicalSpaceMatrix) inferInstance)
  let p := idemFix v
  let hp := idemFix_mul_self_seminorm q (copySeminorm_op_le q hentry 0) hbase
  let hpJ := star_idemFix_intertwine hvJ
  let F (a : I×Sigma m) := sphereTower J (correctionSegment v a.1) z m 0 m a.2
  have hF : Continuous F := (continuous_sphereTower_full J hJJ z hm m).comp
    (((correctionSegment_continuous v).comp continuous_fst).prodMk continuous_const |>.prodMk continuous_snd)
  let H (a : I×Sigma m) := idemFix (F a)
  have hH : Continuous H := continuous_idemFix_seminorm (copySeminorm q m) (Nat.cast_nonneg _)
    (copySeminorm_op_le q hentry m) (copySeminorm_continuous q hq m) hF (fun a=>hsmall a.1 a.2)
  have hHp (a : I×Sigma m) : H a*H a=H a :=
    idemFix_mul_self_seminorm (copySeminorm q m) (copySeminorm_op_le q hentry m) (hsmall a.1 a.2)
  have hHo (a : I×Sigma m) : (H a)ᴴ*blockPairing J m=blockPairing J m*H a :=
    star_idemFix_intertwine (sphereTower_orthogonal hJ hJJ (correctionSegment_orthogonal v J hvJ a.1)
      z hJpos m 0 m a.2)
  let D := familyProjectionForm H hH (blockPairing J m) (blockPairing_star hJ m)
    (blockPairing_sq hJJ m) hHp hHo
  have h0 : D 0=correctedSphereFamilyForm q hq hentry J v hJ hJJ hvJ z hJpos hm hfull 0 := by
    have hP : familyMatrix H hH 0 =
        familyMatrix (fun a : I×Sigma m=>correctedSphereTower J v z m a.1 a.2)
          (correctedSphereTower_continuous q hq hentry J v hJJ z hm hfull) 0 := by
      ext i k x
      simp only [familyMatrix_apply,H,F,correctionSegment_zero,correctedSphereTower]
    apply HermitianFormData.ext'
    · exact hP
    · exact congrArg (fun c=>constantMatrix (blockPairing J m) (Sigma m)*c) hP
    · exact congrArg (fun c=>c*constantMatrix (blockPairing J m) (Sigma m)) hP
  have h1 : D 1=exactTowerForm p J hp hJ hJJ hpJ z hJpos hm m := by
    have hP : familyMatrix H hH 1 = exactTowerProjection p J hJJ z hm m := by
      ext i k x
      simp only [familyMatrix_apply,H,F,correctionSegment_one,exactTowerProjection,ContinuousMap.coe_mk]
      rw [idemFix_of_idem (sphereTower_exact_idem p J hp hJ hJJ hpJ z hJpos hm m x)]
    apply HermitianFormData.ext'
    · exact hP
    · exact congrArg (fun c=>constantMatrix (blockPairing J m) (Sigma m)*c) hP
    · exact congrArg (fun c=>c*constantMatrix (blockPairing J m) (Sigma m)) hP
  rw [← h0,← h1]
  exact familyProjectionClass_constant H hH (blockPairing J m) (blockPairing_star hJ m)
    (blockPairing_sq hJJ m) hHp hHo 0 1

end Tower

end Novikov.Cut
