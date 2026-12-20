module

public import Novikov.FlatSamplingActual
public import Novikov.TransferClass

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Filter Set Sampling Bost Cut Matrix HermitianFormData
open scoped Matrix.Norms.Operator Topology Novikov.Cut

variable {G A d T : Type*} [SeminormedGroup G] [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A} [α.PreservesStar] [Fintype d] [DecidableEq d] [Nonempty d]
    [TopologicalSpace T] [PreconnectedSpace T]

abbrev SampleAt (G : Type*) [SeminormedGroup G] {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (n : ℕ) :=
  RowSample G (n+1) (hδ (n+1))

theorem classEnd_rowSample
    (p Jp : CoefficientAlgebra α d) (hp : p*p=p) (hJp : Jpᴴ=Jp) (hJp₂ : Jp*Jp=1)
    (hpJ : pᴴ*Jp=Jp*p) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hball : ∀ n : ℕ, (Metric.closedBall (1:G) ((n:ℝ)^2)).Finite)
    [∀ n, Fintype (RowSample G n (hδ n))] [∀ n, DecidableEq (RowSample G n (hδ n))]
    (κ ζ : ℝ) (hζ : 0 < ζ)
    (E : ∀ n, T → Matrix (SampleAt G hδ n × SampleAt G hδ n) (SampleAt G hδ n × SampleAt G hδ n)
      (Matrix (FourIndex d) (FourIndex d) (CutAlgebra α))) (tflat : T)
    (hE : ∀ᶠ n : ℕ in atTop,
      Continuous (E n) ∧ (∀ t, 4*domNorm (E n t-E n t*E n t)<1) ∧
      (∀ t, star (E n t) * Cut.pair (fun x : SampleAt G hδ n => (RowSample.point x).degree) (fourPairing Jp) =
        Cut.pair (fun x : SampleAt G hδ n => (RowSample.point x).degree) (fourPairing Jp)*E n t) ∧
      rearrangeFour (E n tflat) = flatApproximation
        (RowSample.actualSampleRxy (hδ (n+1)) (RowIndex.weight κ ζ (n+1) (pathVariation dist)) Jp (projectionCoefficient p))) :
    ∀ᶠ n : ℕ in atTop, ∀ t : T,
      let J := Cut.pair (fun x : SampleAt G hδ n => (RowSample.point x).degree) (fourPairing Jp)
      ∃ (hd : 4*domNorm (E n t-E n t*E n t)<1)
        (horth : star (E n t) * J = J*E n t)
        (hinit : (initialRaw (R := CutAlgebra α) (S := SampleAt G hδ n × SampleAt G hδ n) (d := d))^2=initialRaw)
        (hinitO : star (initialRaw (R := CutAlgebra α) (S := SampleAt G hδ n × SampleAt G hδ n) (d := d)) * J = J * initialRaw),
        correctedClass (E n t) J hd
          (Cut.pair_star _ (fourPairing_selfAdjoint _ hJp))
          (Cut.pair_sq _ (fourPairing_sq _ hJp₂)) horth -
          blockClass initialRaw J (by simpa [pow_two] using hinit)
            (Cut.pair_star _ (fourPairing_selfAdjoint _ hJp))
            (Cut.pair_sq _ (fourPairing_sq _ hJp₂)) hinitO =
          2 • Witt.ofData (HermitianFormData.projectionForm p Jp hp hJp hJp₂ hpJ) := by
  let X := SampleAt G hδ
  let zero (n : ℕ) (x : X n) := (RowSample.point x).monomial=∅
  let deg (n : ℕ) (x : X n) := (RowSample.point x).degree
  let w (n : ℕ) (x : X n) := RowIndex.weight κ ζ (n+1) (pathVariation dist) (RowSample.point x)
  let c (n : ℕ) (x : X n) := RowSample.sampleProjectionCoefficient (hδ (n+1)) p x
  let : ∀ n, Nonempty (X n) := fun n => ⟨RowSample.constantSample (hδ (n+1)) ⟨1,by simp; positivity⟩⟩
  have hw (n : ℕ) (x : X n) : w n x ≠ 0 := (RowIndex.weight_pos hζ (Nat.succ_pos _) κ _ _).ne'
  have hz (n : ℕ) (x : X n) (hx : zero n x) : deg n x=0 := by
    simp [deg,RowIndex.degree,zero] at hx ⊢
    rw [hx]
    rfl
  have hzero (n : ℕ) (x : X n) (hx : ¬ zero n x) : c n x=0 :=
    RowSample.sampleProjectionCoefficient_zero _ p x hx
  have hpc (n : ℕ) (x : X n) : p*c n x=c n x :=
    RowSample.sampleProjectionCoefficient_corner _ p hp x
  have hmoment : Tendsto (fun n => ∑ x, c n x) atTop (𝓝 p) :=
    (RowSample.sampleProjectionCoefficient_tendsto hδ p hp hball).comp (tendsto_add_atTop_nat 1)
  have hE' : ∀ᶠ n : ℕ in atTop,
    Continuous (E n) ∧ (∀ t, 4*domNorm (E n t-E n t*E n t)<1) ∧
      (∀ t, star (E n t) * Cut.pair (deg n) (fourPairing Jp) = Cut.pair (deg n) (fourPairing Jp)*E n t) ∧
    rearrangeFour (E n tflat) = flatApproximation (sampledFlatR (zero n) (w n) Jp (c n)) := by
    filter_upwards [hE] with n hn
    obtain ⟨hc,hd,ho,hf⟩ := hn
    let _ := (hball (n+1)).fintype
    rw [RowSample.actualSampleRxy_eq] at hf
    exact ⟨hc,hd,ho,hf⟩
  exact classEnd_block p Jp hp hJp hJp₂ hpJ X zero w hw deg hz c hzero hpc E tflat hE' hmoment

end Novikov.PathCalculus
