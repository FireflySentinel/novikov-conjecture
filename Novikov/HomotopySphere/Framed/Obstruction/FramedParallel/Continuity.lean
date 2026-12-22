module

public import Novikov.HomotopySphere.Framed.Obstruction.FramedParallel.Projector

@[expose] public section

noncomputable section

open Matrix Function Set Topology Filter Bundle Module Metric
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel)

variable {n m : ℕ} {M : OrientedHomotopySphere.{u} n}
  (DA : GaussDatum (closedModel n) M.space (m+1) (n+(m+1)))

theorem continuousAt_toLin'_comp {p q : ℕ} {x₀ : M.space} {s : Set M.space} (hs : s ∈ 𝓝 x₀)
    (C : M.space → Matrix (Fin p) (Fin q) ℝ) (hC : ContinuousOn C s)
    (e : EuclideanSpace ℝ (Fin q) →L[ℝ] (Fin q → ℝ)) :
    ContinuousAt (fun x => (Matrix.toLin' (C x)).toContinuousLinearMap.comp e) x₀ := by
  refine (continuousOn_clm_apply.2 fun u => ?_ :
    ContinuousOn (fun x => (Matrix.toLin' (C x)).toContinuousLinearMap.comp e) s).continuousAt hs
  change ContinuousOn (fun x => C x *ᵥ e u) s
  rw [continuousOn_iff_continuous_domRestrict] at hC ⊢
  exact hC.matrix_mulVec continuous_const

theorem continuousAt_tubeFrameProj_tubeFrameRest (x₀ : M.space)
    (φ : OpenPartialHomeomorph M.space (Fin n → ℝ))
    (hφ : φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M.space) (hx₀ : x₀ ∈ φ.source) :
    ContinuousAt (tubeFrameProj DA) x₀ ∧ ContinuousAt (tubeFrameRest DA) x₀ := by
  set B : M.space → Matrix (Fin (n+(m+1))) (Fin (n+(m+1))) ℝ := fun x =>
    DA.chartMatrix M φ x with hB
  have hBc : ContinuousOn B φ.source := by
    have h := continuousOn_chartMatrix (T := Unit) (fun _ => DA)
      (DA.continuous_toFun.comp continuous_snd) hφ
    have h4 : ContinuousOn (fun x : M.space => ((), x)) φ.source :=
      continuousOn_const.prodMk continuousOn_id
    have h5 : MapsTo (fun x : M.space => ((), x)) φ.source (univ ×ˢ φ.source) :=
      fun x hx => ⟨mem_univ _, hx⟩
    exact h.comp h4 h5
  have hBd : ∀ x ∈ φ.source, (B x).det ≠ 0 := by
    intro x hx h0
    obtain ⟨v, hv, hz⟩ := exists_mulVec_eq_zero_iff.mpr h0
    exact hv (injective_chartMatrix DA hφ hx (hz.trans (mulVec_zero _).symm))
  have hBic : ContinuousOn (fun x => (B x)⁻¹) φ.source := by
    rw [continuousOn_iff_continuous_domRestrict] at hBc ⊢
    set B' : φ.source → Matrix (Fin (n+(m+1))) (Fin (n+(m+1))) ℝ := fun x => B x.1 with hB'
    change Continuous fun x => (B' x)⁻¹
    have hG : Continuous B' := hBc
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    exact (hG.matrix_det.inv₀ fun x => hBd x.1 x.2).smul hG.matrix_adjugate
  have hn0 := φ.open_source.mem_nhds hx₀
  have hPc : ContinuousOn (fun x => B x * frameKeepMatrix n m * (B x)⁻¹) φ.source := by
    rw [continuousOn_iff_continuous_domRestrict] at hBc hBic ⊢
    exact (hBc.matrix_mul continuous_const).matrix_mul hBic
  constructor
  · refine ((continuousAt_const (y := ((EuclideanSpace.equiv (Fin (n+(m+1))) ℝ).symm :
        (Fin (n+(m+1)) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (n+(m+1)))))).clm_comp
      (continuousAt_toLin'_comp hn0 _ hPc
        (EuclideanSpace.equiv (Fin (n+(m+1))) ℝ :
          EuclideanSpace ℝ (Fin (n+(m+1))) →L[ℝ] (Fin (n+(m+1)) → ℝ)))).congr ?_
    filter_upwards [hn0] with x hx
    exact (tubeFrameProj_eq_chart DA x φ (hBd x hx)).symm
  · refine ((continuousAt_const (y := (frameTail m).comp
        ((ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin (m+1) → ℝ)).comp
          ((appendEquiv n (m+1)).symm : (Fin (n+(m+1)) → ℝ) →L[ℝ] _)))).clm_comp
      (continuousAt_toLin'_comp hn0 _ hBic
        (EuclideanSpace.equiv (Fin (n+(m+1))) ℝ :
          EuclideanSpace ℝ (Fin (n+(m+1))) →L[ℝ] (Fin (n+(m+1)) → ℝ)))).congr ?_
    filter_upwards [hn0] with x hx
    exact (tubeFrameRest_eq_chart DA x φ (hBd x hx)).symm

theorem continuous_tubeFrameProj_tubeFrameRest (hn : 1 ≤ n) :
    Continuous (tubeFrameProj DA) ∧ Continuous (tubeFrameRest DA) := by
  refine ⟨continuous_iff_continuousAt.2 fun x => ?_, continuous_iff_continuousAt.2 fun x => ?_⟩
  · obtain ⟨hφ, hx, -, -⟩ := positiveChart_spec M hn x
    exact (continuousAt_tubeFrameProj_tubeFrameRest DA x _ hφ hx).1
  · obtain ⟨hφ, hx, -, -⟩ := positiveChart_spec M hn x
    exact (continuousAt_tubeFrameProj_tubeFrameRest DA x _ hφ hx).2

end Novikov.HomotopySphere
