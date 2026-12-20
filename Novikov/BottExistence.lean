module

public import NovikovDefinitions.Cut
public import Novikov.BottInitialSegment
public import Novikov.Transfer

@[expose] public section

noncomputable section

open Filter Asymptotics Bost WithLp
open scoped Classical Matrix Matrix.Norms.Operator unitInterval Topology TensorProduct

namespace Novikov.Cut

variable {G A X : Type*} {d : Type} [Group G] [NonUnitalCStarAlgebra A]
  {α : IsometricAction ℂ G A} [α.PreservesStar] [Fintype X] [DecidableEq X]
  [Fintype d] [DecidableEq d]

local notation "B" => CutAlgebra α

omit [α.PreservesStar] in
theorem flatPairing_scalar (deg : X→ZMod 2) (Jc : Matrix d d ℂ) (i j : (X×X)×d) :
    (ofLp ((flatPairing (α := α) deg Jc) i j)).snd=0 := by
  change (ofLp (pair deg (scalarLift α Jc) i.1 j.1 i.2 j.2)).snd=0
  by_cases h : i.1.swap=j.1
  · simp only [pair,Matrix.of_apply,h,ite_true]
    unfold signed
    split <;> simp [scalarLift,RingHom.mapMatrix_apply,Matrix.map_apply,unitization_algebraMap,Unitization.algebraMap_eq_inl]
  · simp [pair,h]

omit [α.PreservesStar] in
theorem flatPairing_respects (μ : X→EFin G) (deg : X→ZMod 2) (Jc : Matrix d d ℂ)
    (i j : (X×X)×d) (h : atPairs μ i ≠ atPairs μ j) : flatPairing (α := α) deg Jc i j=0 := by
  have hs : i.1.swap ≠ j.1 := by
    intro he
    apply h
    unfold atPairs
    rw [← he]
    exact average_comm _ _
  change pair deg (scalarLift α Jc) i.1 j.1 i.2 j.2=0
  simp [pair,hs]

omit [α.PreservesStar] in
theorem flatPairing_isolated (μ : X→EFin G) (deg : X→ZMod 2) (Jc : Matrix d d ℂ) :
    Isolated (atPairs μ) Set.univ (flatPairing (α := α) deg Jc) :=
  fun i j _ => ⟨flatPairing_scalar deg Jc i j,flatPairing_respects μ deg Jc i j⟩

omit [α.PreservesStar] in
theorem flatPairing_propagates (μ : X→EFin G) (deg : X→ZMod 2) (Jc : Matrix d d ℂ) :
    Propagates (atPairs μ) 0 (flatPairing (α := α) deg Jc) := by
  intro i k
  refine ⟨?_,?_⟩
  · intro h
    have he : atPairs μ i=atPairs μ k := by
      by_contra hn
      exact h (by rw [flatPairing_respects μ deg Jc i k hn]; rfl)
    simp [PropagationSet,he,translate_one,dist1_self]
  · intro g _
    rw [flatPairing_scalar]
    rfl

theorem flatPairing_star (deg : X→ZMod 2) (Jc : Matrix d d ℂ) (hJ : Jcᴴ=Jc) :
    (flatPairing (α := α) deg Jc)ᴴ = flatPairing (α := α) deg Jc := by
  rw [flatPairing,← Novikov.compRingEquiv_star,transferPairing_star deg hJ]

omit [α.PreservesStar] in
theorem flatPairing_sq (deg : X→ZMod 2) (Jc : Matrix d d ℂ) (hJJ : Jc*Jc=1) :
    flatPairing (α := α) deg Jc * flatPairing (α := α) deg Jc=1 := by
  unfold flatPairing
  rw [← map_mul,transferPairing_sq deg hJJ,map_one]

section Sequences

variable (s : ℕ→TransferStage α d)

def stageDom (n : ℕ) : ℝ := domNorm (s n).w
def stageDomError (n : ℕ) : ℝ := domNorm ((s n).w*(s n).w-(s n).w)

omit [α.PreservesStar] [DecidableEq d] in
theorem stageDom_controlled (h : ∃ a : ℝ, ∀ᶠ n in atTop, (s n).norm ≤ Real.exp (a*n)) :
    ExpControlled (stageDom s) := by
  obtain ⟨a,ha⟩ := h
  have hExp : ExpControlled (fun n : ℕ=>Real.exp ((max a 0)*n)) :=
    ⟨max a 0,le_max_right _ _,Eventually.of_forall fun _=>⟨Real.exp_nonneg _,le_rfl⟩⟩
  have hprod := expControlled_mul (expControlled_const (Fintype.card d) (Nat.cast_nonneg _)) hExp
  obtain ⟨c,hc,hc'⟩ := hprod
  refine ⟨c,hc,?_⟩
  filter_upwards [ha,hc'] with n hn hn'
  refine ⟨domNorm_nonneg _,(domNorm_le_pairNorm _).trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (hn.trans (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)))) (Nat.cast_nonneg _)).trans hn'.2

omit [α.PreservesStar] [DecidableEq d] in
theorem stageDomError_small
    (h : ∀ c : ℝ, 0 < c → (fun n=> (s n).error) =o[atTop] (fun n : ℕ=>Real.exp (-c*n))) :
    ∀ c : ℝ, 0 < c → stageDomError s =o[atTop] fun n=>Real.exp (-c*n) := by
  intro c hc
  have hO : stageDomError s =O[atTop] fun n=>(s n).error := IsBigO.of_bound (Fintype.card d)
    (Eventually.of_forall fun n=>by
      unfold stageDomError TransferStage.error
      rw [Real.norm_of_nonneg (domNorm_nonneg _),Real.norm_of_nonneg (pairNorm_nonneg _)]
      exact domNorm_le_pairNorm _)
  exact hO.trans_isLittleO (h c hc)

end Sequences

theorem cutProjectionData_exists (J v : Matrix ((X×X)×d) ((X×X)×d) B)
    (deg : X→ZMod 2) (Jc : Matrix d d ℂ) (hJ : Jcᴴ=Jc) (hJJ : Jc*Jc=1)
    (hEqJ : J=flatPairing (α := α) deg Jc) (μ : X→EFin G)
    {m : ℕ} (hm : 0 < m) (hcard : ∀ i : ((X×X)×d), (atPairs μ i).val.support.ncard ≤ m)
    (hvJ : vᴴ*J=J*v) {r : ℝ} (hr : 0 ≤ r) (hvprop : Propagates (atPairs μ) r v)
    (hlocal : 7*(2*(m:ℝ)*(6^m*r)) < delta m) (hmatch : 6^m*r < delta m/m)
    {V E : ℝ} (hV : 0 ≤ V) (hE : 0 ≤ E)
    (hv : (baseCutSeminorm (α := α) (X := X) (d := d)) v ≤ V)
    (he : (baseCutSeminorm (α := α) (X := X) (d := d)) (v*v-v) ≤ E)
    (hsmall : ∀ k ≤ m, 4*(errorMultiplier (pairingConstant α Jc) V k*E) < 1)
    (hbase : 8*E≤1)
    (hsegment : ∀ k ≤ m, 4*(errorMultiplier (pairingConstant α Jc) (segmentNormBound V) k*(segmentErrorFactor V*E)) < 1) :
    ∃ data : CutProjectionData α ((X×X)×d) m (atPairs μ) J,
      ∃ (hp : idemFix v*idemFix v=idemFix v) (hpJ : (idemFix v)ᴴ*J=J*idemFix v)
        (hJs : Jᴴ=J) (hJJs : J*J=1),
        fullyReduced m (Witt.ofData data.form) = betaIteration (show 0 < delta m by unfold delta; positivity) m
          (Witt.ofData (HermitianFormData.projectionForm (idemFix v) J hp hJs hJJs hpJ)) := by
  subst J
  let q := baseCutSeminorm (α := α) (X := X) (d := d)
  let J := flatPairing (α := α) deg Jc
  let z := atPairs (d:=d) μ
  have hJs := flatPairing_star (α := α) deg Jc hJ
  have hJJs := flatPairing_sq (α := α) deg Jc hJJ
  have hJpos := flatPairing_respects (α := α) μ deg Jc
  have hJprop := flatPairing_propagates (α := α) μ deg Jc
  have hJiso := flatPairing_isolated (α := α) μ deg Jc
  have hqs : ∀ p : I×(Fin m→Sphere),
      4*(copySeminorm q m) (sphereTower J v z m p.1 m p.2 -
        sphereTower J v z m p.1 m p.2*sphereTower J v z m p.1 m p.2) < 1 := by
    intro p
    obtain ⟨_,h⟩ := sphereTower_norm_error q (baseCutSeminorm_real (α:=α) (X:=X) (d:=d))
      (baseCutSeminorm_complex (α:=α) (X:=X) (d:=d)) J v z
      (pairingConstant_nonneg Jc) hV hE hr
      (baseCutSeminorm_diag (α:=α)) (baseCutSeminorm_sharp deg Jc)
      hv he hJprop hvprop hJs hJJs hvJ hJpos
      (fun k hk=>(hsmall k hk.le).le) hlocal p.1 m le_rfl p.2
    rw [← neg_sub (sphereTower J v z m p.1 m p.2 * sphereTower J v z m p.1 m p.2)
      (sphereTower J v z m p.1 m p.2),map_neg_eq_map]
    exact (mul_le_mul_of_nonneg_left h (by norm_num)).trans_lt (hsmall m le_rfl)
  let F := correctedSphereFamilyForm q baseCutSeminorm_continuous baseCutSeminorm_entry J v
    hJs hJJs hvJ z hJpos hm hqs 1
  let _ : @ContinuousStar (Matrix ((X×X)×d) ((X×X)×d) B) (@UniformSpace.toTopologicalSpace _
    (@PseudoMetricSpace.toUniformSpace _ (@SeminormedRing.toPseudoMetricSpace _
      (@NormedRing.toSeminormedRing _ Matrix.linftyOpNormedRing)))) inferInstance :=
    inferInstanceAs (@ContinuousStar (Matrix ((X×X)×d) ((X×X)×d) B) (instTopologicalSpaceMatrix) inferInstance)
  have hb : 4*q (v-v*v)<1 := by
    rw [← neg_sub (v*v) v,map_neg_eq_map]
    linarith
  let hp := idemFix_mul_self_seminorm q (copySeminorm_op_le q baseCutSeminorm_entry 0) hb
  let hpJ := star_idemFix_intertwine hvJ
  have hs := segmentTower_small q baseCutSeminorm_continuous baseCutSeminorm_entry
    baseCutSeminorm_real baseCutSeminorm_complex J v z (pairingConstant_nonneg Jc) hV hE
    baseCutSeminorm_diag (baseCutSeminorm_sharp deg Jc) hv he hbase hJprop hJs hJJs hvJ hJpos hm hsegment
  refine ⟨⟨F,constantMatrix (blockPairing J m) _,rfl,rfl,?_,?_,?_,?_,?_⟩,hp,hpJ,hJs,hJJs,?_⟩
  · have h := F.gram_selfAdjoint
    change (constantMatrix (blockPairing J m) (Sigma m)*F.projection)ᴴ = _ at h
    rw [Matrix.conjTranspose_mul,constantMatrix_star (blockPairing_star hJs m)] at h
    exact h
  · intro i k hk
    unfold constantMatrix
    rw [Matrix.map_apply,blockPairing_respects z hJpos m i k hk,map_zero]
  · intro ξ t
    change MatrixSupported _ (correctedSphereTower J v z m 1 _)
    rw [correctedSphereTower_finite]
    exact correctedCut_match hm hr hmatch hJprop hJiso hvprop ξ t
  · intro ξ t ht i k
    change (ofLp (correctedSphereTower J v z m 1 _ i k)).snd=0
    rw [correctedSphereTower_finite]
    exact correctedCut_scalar_region hm hJiso hcard ξ t ht i k
  · intro x hx i k
    exact correctedSphereTower_infty_scalar hJiso m 1 x hx i k
  · change fullyReduced m (Witt.ofData F) = _
    unfold F
    rw [correctedSphereFamilyClass_constant,segmentTower_class q baseCutSeminorm_continuous baseCutSeminorm_entry
      J v hJs hJJs hvJ z hJpos hm hs hb hqs]
    exact exactTowerClass (idemFix v) J hp hJs hJJs hpJ z hJpos hm (by unfold delta; positivity) m

theorem transferSequence_cut_projection (s : ℕ→TransferStage α d) (Jc : Matrix d d ℂ)
    (hJ : Jcᴴ=Jc) (hJJ : Jc*Jc=1) {m0 : ℕ} (hm0 : 0 < m0)
    (hmass : ∀ᶠ n in atTop, ∀ i, ((s n).μ i).val.support.ncard ≤ m0)
    (hself : ∀ᶠ n in atTop, star (s n).w * transferPairing α (s n).degree Jc =
      transferPairing α (s n).degree Jc * (s n).w)
    (hp : Tendsto (fun n=>(s n).prop) atTop (𝓝 0))
    (hV : ExpControlled (stageDom s))
    (hE : ∀ c : ℝ, 0 < c → stageDomError s =o[atTop] fun n=>Real.exp (-c*n)) :
    ∀ᶠ n in atTop,
      let v := Matrix.compRingEquiv _ _ _ (s n).w
      let J := flatPairing (α := α) (s n).degree Jc
      ∃ data : CutProjectionData α (((s n).X×(s n).X)×d) (2*m0) (atPairs (s n).μ) J,
        ∃ (hp : idemFix v*idemFix v=idemFix v) (hpJ : (idemFix v)ᴴ*J=J*idemFix v)
          (hJs : Jᴴ=J) (hJJs : J*J=1),
          fullyReduced (2*m0) (Witt.ofData data.form) =
            betaIteration (show 0 < delta (2*m0) by unfold delta; positivity) (2*m0)
              (Witt.ofData (HermitianFormData.projectionForm (idemFix v) J hp hJs hJJs hpJ)) := by
  let m := 2*m0
  have hm : 0 < m := by dsimp [m]; positivity
  have hδ : 0 < delta m := by unfold delta; positivity
  have hsmall := errorMultiplier_eventually_strict (pairingConstant_nonneg (α := α) Jc) hV hE m
  have hsegment := errorMultiplier_eventually_strict (pairingConstant_nonneg (α:=α) Jc)
    (segmentNormBound_controlled hV) (littleO_mul_expControlled (segmentErrorFactor_controlled hV) hE) m
  have hbase : ∀ᶠ n in atTop, 8*stageDomError s n ≤ 1 := by
    have h := (hE 1 zero_lt_one).bound (show (0:ℝ)<1 by norm_num)
    filter_upwards [h,eventually_ge_atTop (8:ℕ)] with n hn hn'
    have hN : (8:ℝ)≤n := by exact_mod_cast hn'
    have he : stageDomError s n ≤ Real.exp (-(n:ℝ)) := by
      refine (le_abs_self _).trans ?_
      simpa [Real.norm_eq_abs,Real.norm_of_nonneg (Real.exp_nonneg _)] using hn
    have hex : 8*Real.exp (-(n:ℝ))≤1 := by
      rw [Real.exp_neg,← div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _),one_mul]
      exact (by linarith : (8:ℝ)≤n+1).trans (Real.add_one_le_exp _)
    exact (mul_le_mul_of_nonneg_left he (by norm_num)).trans hex
  have hloc₀ : Tendsto (fun n => 7*(2*(m:ℝ)*(6^m*(s n).prop))) atTop (𝓝 (7*(2*(m:ℝ)*(6^m*0)))) :=
    tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_const_nhds.mul hp))
  have hloc : ∀ᶠ n in atTop, 7*(2*(m:ℝ)*(6^m*(s n).prop)) < delta m := by
    apply hloc₀.eventually_lt_const
    simpa using hδ
  have hmat₀ : Tendsto (fun n => 6^m*(s n).prop) atTop (𝓝 (6^m*0)) :=
    tendsto_const_nhds.mul hp
  have hmat : ∀ᶠ n in atTop, 6^m*(s n).prop < delta m/m := by
    apply hmat₀.eventually_lt_const
    simpa using div_pos hδ (show (0:ℝ) < m by exact_mod_cast hm)
  filter_upwards [hmass,hself,hsmall,hsegment,hbase,hloc,hmat] with n hmassN hselfN hsmallN hsegmentN hbaseN hlocN hmatN
  let z := atPairs (d:=d) (s n).μ
  let v := Matrix.compRingEquiv _ _ _ (s n).w
  let J := flatPairing (α:=α) (s n).degree Jc
  have hcard (i : ((s n).X×(s n).X)×d) : (z i).val.support.ncard ≤ m := by
    unfold z atPairs
    exact (average_card _ _).trans (by unfold m; have h1 := hmassN i.1.1; have h2 := hmassN i.1.2; omega)
  have hvJ : vᴴ*J=J*v := by
    change (Matrix.compRingEquiv _ _ _ (s n).w)ᴴ * Matrix.compRingEquiv _ _ _ (transferPairing α (s n).degree Jc) =
      Matrix.compRingEquiv _ _ _ (transferPairing α (s n).degree Jc) * Matrix.compRingEquiv _ _ _ (s n).w
    rw [← compRingEquiv_star,← map_mul,← map_mul,hselfN]
  have hvprop : Propagates z (s n).prop v := propagates_propagation z v
  have hr : 0 ≤ (s n).prop := propagation_nonneg z v
  have hvDom : (baseCutSeminorm (α:=α) (X:=(s n).X) (d:=d)) v ≤ stageDom s n := by
    exact (baseCutSeminorm_apply (s n).w).le
  have heDom : (baseCutSeminorm (α:=α) (X:=(s n).X) (d:=d)) (v*v-v) ≤ stageDomError s n := by
    change (baseCutSeminorm (α:=α) (X:=(s n).X) (d:=d)) ((Matrix.compRingEquiv _ _ _ (s n).w) * Matrix.compRingEquiv _ _ _ (s n).w - Matrix.compRingEquiv _ _ _ (s n).w) ≤ stageDomError s n
    rw [← map_mul,← map_sub,baseCutSeminorm_apply]
    exact le_rfl
  exact cutProjectionData_exists J v (s n).degree Jc hJ hJJ rfl (s n).μ hm hcard hvJ hr hvprop
    hlocN hmatN (domNorm_nonneg _) (domNorm_nonneg _) hvDom heDom hsmallN hbaseN hsegmentN

omit [α.PreservesStar] in
theorem flat_idemFix (a : TransferMatrix α X d) (hd : 4*domNorm (a-a*a)<1) :
    Matrix.compRingEquiv _ _ _ (idemFix a) = idemFix (Matrix.compRingEquiv _ _ _ a) := by
  let f := Matrix.compRingEquiv (X×X) d B
  have hs := (summable_norm_of_domNorm (summable_domNorm_tc hd)).of_norm
  have hsum := hs.hasSum.map f.toRingHom.toAddMonoidHom continuous_compRingEquiv
  have ht : f (hT (a-a*a)) = hT (f a-f a*f a) := by
    exact (hsum.congr_fun (fun n=>by simp)).tsum_eq.symm
  change f (idemFix a)=idemFix (f a)
  simp only [idemFix,map_add,map_mul,map_sub,map_one,ht]

theorem lem_cut (s : ℕ→TransferStage α d) (Jc : Matrix d d ℂ)
    (hJ : Jcᴴ=Jc) (hJJ : Jc*Jc=1) {m0 : ℕ} (hm0 : 0 < m0)
    (hmass : ∀ᶠ n in atTop, ∀ i, ((s n).μ i).val.support.ncard ≤ m0)
    (hself : ∀ᶠ n in atTop, star (s n).w * transferPairing α (s n).degree Jc =
      transferPairing α (s n).degree Jc * (s n).w)
    (hp : Tendsto (fun n=>(s n).prop) atTop (𝓝 0))
    (hv : ∃ a : ℝ, ∀ᶠ n in atTop, stageDom s n ≤ Real.exp (a*n))
    (hE : ∀ c : ℝ, 0 < c → stageDomError s =o[atTop] fun n=>Real.exp (-c*n)) :
    ∀ᶠ n in atTop,
      let J := transferPairing α (s n).degree Jc
      ∃ (hd : 4*domNorm ((s n).w-(s n).w*(s n).w)<1) (horth : star (s n).w*J=J*(s n).w)
        (data : CutProjectionData α (((s n).X×(s n).X)×d) (2*m0) (atPairs (s n).μ)
          (flatPairing (α:=α) (s n).degree Jc)),
        (1:ℚ) ⊗ₜ[ℤ] fullyReduced (2*m0) (Witt.ofData data.form) =
          (1:ℚ) ⊗ₜ[ℤ] betaIteration (show 0 < delta (2*m0) by unfold delta; positivity) (2*m0)
            (correctedClass (s n).w J hd (transferPairing_star (s n).degree hJ)
              (transferPairing_sq (s n).degree hJJ) horth) := by
  have hV : ExpControlled (stageDom s) := by
    obtain ⟨a,ha⟩ := hv
    refine ⟨max a 0,le_max_right _ _,?_⟩
    filter_upwards [ha] with n hn
    exact ⟨domNorm_nonneg _,hn.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (Nat.cast_nonneg _)))⟩
  have hbase : ∀ᶠ n in atTop, 4*domNorm ((s n).w-(s n).w*(s n).w)<1 := by
    have h := errorMultiplier_eventually_strict (C:=0) le_rfl hV hE 0
    filter_upwards [h] with n hn
    have hn' := hn 0 le_rfl
    simp only [errorMultiplier,one_mul,stageDomError] at hn'
    rwa [← neg_sub ((s n).w*(s n).w) (s n).w,domNorm_neg]
  filter_upwards [transferSequence_cut_projection s Jc hJ hJJ hm0 hmass hself hp hV hE,hself,hbase]
    with n hn hnorth hd
  obtain ⟨data,hp',hpJ',hJs,hJJs,hclass⟩ := hn
  refine ⟨hd,hnorth,data,?_⟩
  have hC : correctedClass (s n).w (transferPairing α (s n).degree Jc) hd
      (transferPairing_star (s n).degree hJ) (transferPairing_sq (s n).degree hJJ) hnorth =
      Witt.ofData (HermitianFormData.projectionForm (idemFix (Matrix.compRingEquiv _ _ _ (s n).w))
        (flatPairing (α:=α) (s n).degree Jc) hp' hJs hJJs hpJ') := by
    rw [correctedClass_eq_blockClass]
    unfold blockClass
    have hF := flat_idemFix (s n).w hd
    apply congrArg Witt.ofData
    apply HermitianFormData.ext'
    · exact hF
    · exact congrArg (fun a=>flatPairing (α:=α) (s n).degree Jc*a) hF
    · exact congrArg (fun a=>a*flatPairing (α:=α) (s n).degree Jc) hF
  rw [hC,hclass]

end Novikov.Cut
