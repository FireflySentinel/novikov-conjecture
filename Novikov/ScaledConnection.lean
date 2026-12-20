module

public import Novikov.PathContinuity
public import Novikov.PathSampling

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Gr Function
open scoped ContDiff NNReal

variable {G : Type*} [Group G]

def ChartConnection.scaled (C : ChartConnection G) (t : ℝ) : ChartConnection G where
  coeff n b v i := t * C.coeff n b v i
  smooth n b i := (Gr.CD.const t).mul (C.smooth n b i)
  zeroFace n b := by
    funext v
    ext I
    have he := congrArg (fun f : LocalForm => f v I) (C.zeroFace n b)
    unfold evalAtTime horizontal at he ⊢
    simp only [Gr.omitAxis_apply] at he ⊢
    by_cases hI : (n:ℤ) ∈ I
    · simp only [hI,ite_true] at he ⊢
      change 0 = (Gr.oneForm (fun i => t • C.coeff n b v i)) I
      rw [Gr.oneForm_smul,Gr.smul_apply,← he,smul_zero]
    · simp only [hI,ite_false] at he ⊢
      change (Gr.oneForm (fun i => t • C.coeff (n+1) (Fin.snoc b 1) (Function.update v n 0) i)) I =
        (Gr.oneForm (fun i => t • C.coeff n b v i)) I
      rw [Gr.oneForm_smul,Gr.oneForm_smul,Gr.smul_apply,Gr.smul_apply,he]

theorem ChartConnection.scaled_form (C : ChartConnection G) (t : ℝ) (n : ℕ) (b : Fin (n+1) → G) (v : ℤ→ℝ) :
    (C.scaled t).form n b v = t • C.form n b v := by
  change Gr.oneForm (fun i => t * C.coeff n b v i) = t • Gr.oneForm (C.coeff n b v)
  exact Gr.oneForm_smul t _

theorem pulledConnectionCoeff_scale (S : Finset ℤ) (j : ℤ) (c : (ℤ→ℝ)→ℤ→ℝ) (t : ℝ) :
    pulledConnectionCoeff S j (fun v i => t*c v i) = fun v i => t*pulledConnectionCoeff S j c v i := by
  funext v i
  unfold pulledConnectionCoeff
  split_ifs
  · rw [← Finset.mul_sum, mul_neg]
  · rfl

theorem logarithmicTransport_scale (j : ℤ) (c : (ℤ→ℝ)→ℤ→ℝ) (t : ℝ) (v : ℤ→ℝ) :
    logarithmicTransport j (fun w i => t*c w i) v = t * logarithmicTransport j c v := by
  simp [logarithmicTransport,timeIntegral,intervalIntegral.integral_const_mul]

theorem curvatureIntegral_scale (j : ℤ) (c : (ℤ→ℝ)→ℤ→ℝ) (hc : ∀ i, Gr.CD ∞ (fun v => c v i))
    (t : ℝ) (v : ℤ→ℝ) : curvatureIntegral j (fun w i => t*c w i) v = t • curvatureIntegral j c v := by
  unfold curvatureIntegral
  rw [← Gr.oneForm_smul]
  congr 1
  funext i
  by_cases hi : i=j
  · simp [hi]
  · have hp (k l : ℤ) : Gr.pd k (fun z => t*c z l) = fun z => t*Gr.pd k (fun w => c w l) z := by
      funext z
      change Gr.pd k (fun w => t • c w l) z = _
      rw [Gr.pd_smul (Gr.CD.const _) ((hc l).of_le (by simp)),Gr.pd_const,zero_smul,add_zero]
      rfl
    simp only [hi,ite_false,hp,smul_eq_mul]
    unfold timeIntegral
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext x
    ring

theorem jointCD_parameter_id : JointCD (fun (t : ℝ) (_ : ℤ→ℝ) => t) := fun _ _ => contDiff_fst

theorem JointCD.exp {f : ℝ→(ℤ→ℝ)→ℝ} (hf : JointCD f) :
    JointCD (fun t v => Real.exp (f t v)) := fun S v => Real.contDiff_exp.comp (hf S v)

theorem JointGCD.scaledForm (C : ChartConnection G) (n : ℕ) (b : Fin (n+1)→G) :
    JointGCD (fun t : ℝ => (C.scaled t).form n b) := by
  have h := JointGCD.smul jointCD_parameter_id (JointGCD.fixed (Gr.GCD.oneForm (C.smooth n b)))
  have he : (fun t : ℝ => (C.scaled t).form n b) = fun t v => t • C.form n b v :=
    funext fun t => funext fun v => C.scaled_form t n b v
  rw [he]
  exact h

theorem JointChartSmooth.scaledD (C : ChartConnection G) {f : ℝ→ChartFamily G} (hf : JointChartSmooth f) :
    JointChartSmooth (fun t => (C.scaled t).D (f t)) := by
  intro n b
  exact (hf n b).d.add ((JointGCD.scaledForm C n b).mul (hf n b))

theorem JointChartSmooth.scaledO (C : ChartConnection G) {f : ℝ→ChartFamily G} (hf : JointChartSmooth f) :
    JointChartSmooth (fun t => (C.scaled t).O (f t)) := by
  intro n b
  exact ((JointGCD.scaledForm C n b).d).mul (hf n b)

theorem JointGCD.scaledWeightedPullback {f : ℝ→LocalForm} (hf : JointGCD f) (S : Finset ℤ) (j : ℤ)
    (c : (ℤ→ℝ)→ℤ→ℝ) (hc : ∀ i, Gr.CD ∞ (fun v => c v i)) :
    JointGCD (fun t => Novikov.PathCalculus.weightedPullback S j (fun v i => t*c v i) (f t)) := by
  have hlog : Gr.CD ∞ (logarithmicTransport j (pulledConnectionCoeff S j c)) :=
    cd_timeIntegral j (pulledConnectionCoeff_smooth S j c hc j)
  have hρ := ((jointCD_parameter_id.mul (JointCD.fixed hlog)).exp)
  have hh := JointGCD.smul hρ (hf.motionPullback S j)
  have he : (fun t : ℝ => Novikov.PathCalculus.weightedPullback S j (fun v i => t*c v i) (f t)) =
      fun t v => Real.exp (t * logarithmicTransport j (pulledConnectionCoeff S j c) v) • Novikov.PathCalculus.motionPullback S j (f t) v := by
    funext t v
    rw [Novikov.PathCalculus.weightedPullback,pulledConnectionCoeff_scale,transportWeight,logarithmicTransport_scale]
  rw [he]
  exact hh

theorem JointChartSmooth.scaledInterval (C : ChartConnection G) {f : ℝ→ChartFamily G} (hf : JointChartSmooth f)
    (k : IntervalKind) (u : ℝ) : JointChartSmooth (fun t => applyRealInterval (C.scaled t) k u (f t)) := by
  intro n b
  let c := C.coeff (n+1) (Fin.snoc b 1)
  have hp := (hf (n+1) (Fin.snoc b 1)).scaledWeightedPullback (chartAxes n) n c (C.smooth (n+1) _)
  have hc : JointGCD (fun t : ℝ => curvatureIntegral n
      (pulledConnectionCoeff (chartAxes n) n (fun v i => t*c v i))) := by
    have hb := JointGCD.smul jointCD_parameter_id (JointGCD.fixed
      (curvatureIntegral_smooth n (pulledConnectionCoeff (chartAxes n) n c)
        (pulledConnectionCoeff_smooth _ _ _ (C.smooth (n+1) _))))
    have he : (fun t : ℝ => curvatureIntegral n (pulledConnectionCoeff (chartAxes n) n (fun v i => t*c v i))) =
      fun t v => t • curvatureIntegral n (pulledConnectionCoeff (chartAxes n) n c) v := by
      funext t v
      rw [pulledConnectionCoeff_scale,curvatureIntegral_scale _ _ (pulledConnectionCoeff_smooth _ _ _ (C.smooth (n+1) _))]
    rw [he]
    exact hb
  cases k
  · exact (hp.vertical _).evalAtTime _ contDiff_const
  · exact ((hc.mul (hp.vertical _)).neg).evalAtTime _ contDiff_const
  · exact (hp.horizontal _).evalAtTime _ contDiff_const
  · exact (hc.mul (hp.horizontal _)).evalAtTime _ contDiff_const

theorem JointChartSmooth.scaledSingle (C : ChartConnection G) {f : ℝ→ChartFamily G} (hf : JointChartSmooth f)
    (a : SingleLetter G) : JointChartSmooth (fun t => applySingle (C.scaled t) a (f t)) := by
  cases a with
  | translate g => exact hf.translation g
  | curvature => exact hf.scaledO C
  | interval k u =>
    cases k
    · exact hf.scaledInterval C .H u
    · exact hf.scaledInterval C .Y u
    · exact hf.scaledInterval C .K u
    · exact hf.scaledInterval C .L u

theorem JointChartSmooth.scaledSingleWord (C : ChartConnection G) {f : ℝ→ChartFamily G} (hf : JointChartSmooth f)
    (l : List (SingleLetter G)) : JointChartSmooth (fun t => applySingleWord (C.scaled t) l (f t)) := by
  induction l with
  | nil => exact hf
  | cons a l ih => exact ih.scaledSingle C a

theorem JointChartSmooth.scaledIterate_D (C : ChartConnection G) {f : ℝ→ChartFamily G} (hf : JointChartSmooth f)
    (k : ℕ) : JointChartSmooth (fun t => ((C.scaled t).D^[k]) (f t)) := by
  induction k with
  | zero => exact hf
  | succ k hk =>
    simpa only [Function.iterate_succ_apply'] using hk.scaledD C


variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {n : ℕ}

theorem JointCD.cutCoordinates {f : X→(ℤ→ℝ)→ℝ} (hf : JointCD f) :
    ContDiff ℝ ∞ (fun z : X×(Fin n→ℝ) => f z.1 (Novikov.PathCalculus.cutCoordinates z.2)) := by
  let S := chartAxes n
  let g : X×(Fin n→ℝ) → X×(S→ℝ) := fun z => (z.1,fun i => Novikov.PathCalculus.cutCoordinates z.2 i)
  have he : (fun z : X×(Fin n→ℝ) => f z.1 (Novikov.PathCalculus.cutCoordinates z.2)) =
      (fun z : X×(S→ℝ) => f z.1 (Function.updateFinset 0 S z.2)) ∘ g := by
    funext z
    change f z.1 (Novikov.PathCalculus.cutCoordinates z.2) = f z.1 (Function.updateFinset 0 S (fun i => Novikov.PathCalculus.cutCoordinates z.2 i))
    congr 1
    funext i
    by_cases hi : i ∈ S
    · simp [Function.updateFinset,hi]
    · unfold S at hi
      rw [chartAxes,Finset.mem_Ico] at hi
      rw [Novikov.PathCalculus.cutCoordinates,dite_eq_right (show ¬ (0 ≤ i ∧ i.toNat < n) by omega)]
      simp [Function.updateFinset,show i∉S from by simpa [S,chartAxes,Finset.mem_Ico] using hi]
  rw [he]
  apply (hf S 0).comp
  exact contDiff_fst.prodMk (contDiff_pi.mpr fun i => by
    have hi := i.property
    change i.val ∈ chartAxes n at hi
    rw [chartAxes,Finset.mem_Ico] at hi
    have hi' : (0 : ℤ) ≤ i.val ∧ i.val.toNat < n := by omega
    have hcont : ContDiff ℝ ∞ (fun z : X×(Fin n→ℝ) => z.2 ⟨i.val.toNat,hi'.2⟩) :=
      (contDiff_apply ℝ (fun _ : Fin n => ℝ) ⟨i.val.toNat,hi'.2⟩).comp contDiff_snd
    convert hcont using 1
    funext z
    simp [Novikov.PathCalculus.cutCoordinates,hi'])

theorem SmoothedWord.scaledWeightedRowCoefficient_jointExtension (w : SmoothedWord G)
    (C : ChartConnection G) (κ ζ : ℝ) (N : ℕ) (dist : G→G→ℝ) (k : RowLabel G) (J : w.Monomial) :
    ∃ F : ℝ × (Fin k.1→ℝ) → ℝ, Continuous F ∧ ∀ (t : ℝ) (v : OpenCuts k.1),
      F (t,v) = w.weightedRowCoefficient (C.scaled t) (RowIndex.weight κ ζ N (pathVariation dist)) ⟨k,v⟩ J := by
  by_cases h : Nonempty (OpenCuts k.1)
  · let i : RowIndex G := ⟨k,h.some⟩
    have hb : JointChartSmooth (fun (_ : ℝ) => w.basisInput i J) :=
      JointChartSmooth.fixed (fun _ _ => Gr.GCD.const _)
    have hW := hb.scaledSingleWord C w.letters
    have hd := hW.scaledIterate_D C w.outer
    let H : ℝ × (Fin k.1→ℝ) → ℝ := fun z => w.sign i *
      (((C.scaled z.1).D^[w.outer]) (w.outputColumn (C.scaled z.1) i J)) k.1 k.2.1.val (cutCoordinates z.2) i.monomial
    have hH : Continuous H := continuous_const.mul (JointCD.cutCoordinates (hd k.1 k.2.1.val i.monomial)).continuous
    let w₀ := Real.exp (κ*labelsVariation dist k.2.1.val) * (ζ*N)^k.2.2.card
    let w₁ := RowIndex.weight κ ζ N (pathVariation dist) (w.output J)
    refine ⟨fun z => H z*w₁/w₀,(hH.mul continuous_const).div_const _,?_⟩
    intro t v
    have he : H (t,v) = w.rowCoefficient (C.scaled t) ⟨k,v⟩ J := by
      dsimp only [H]
      rw [SmoothedWord.rowCoefficient,SmoothedWord.outputColumn,SmoothedWord.outputColumn,
        w.basisInput_eq (i := ⟨k,v⟩) (j := i) rfl J]
      rfl
    change H (t,v)*w₁/w₀ = _
    rw [he,SmoothedWord.weightedRowCoefficient,pathWeight_label dist κ ζ N ⟨k,v⟩]
  · exact ⟨0,continuous_const,fun _ v => (h ⟨v⟩).elim⟩

end Novikov.PathCalculus
