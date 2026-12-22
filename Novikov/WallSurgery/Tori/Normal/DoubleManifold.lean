module

public import Novikov.WallSurgery.Tori.Normal.DoubleTangent
public import Novikov.WallSurgery.Tori.Normal.ProjClass

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Matrix
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)
open _root_.Novikov.WallSurgery.Normal (contMDiffAt_interval normalizeTo norm_smul_normalizeTo
  contMDiffAt_normalizeTo liftTo contMDiffAt_liftTo eventually_liftTo)

variable {k n : ℕ}

def collarVec (a : collarDomain k n ⊤) : (Fin k → ℝ) × (Fin n → ℝ) := collarCoord a

theorem contMDiff_collarVec : ContMDiff (collarModel k n)
    𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ)) ∞ (collarVec (k := k) (n := n)) := by
  have s : ContMDiff (collarModel k n) 𝓘(ℝ) ∞
      fun a : HandleSphere k × (Fin n → ℝ) × unitInterval => (a.2.2 : ℝ) :=
    contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp contMDiff_snd)
  have u : ContMDiff (collarModel k n) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞
      fun a : HandleSphere k × (Fin n → ℝ) × unitInterval =>
        (a.1 : EuclideanSpace ℝ (Fin k)) :=
    (contMDiff_coe_handleSphere k).comp contMDiff_fst
  have v : ContMDiff (collarModel k n) 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) ∞
      fun a : HandleSphere k × (Fin n → ℝ) × unitInterval =>
        (1 - (a.2.2 : ℝ) / 2) • (a.1 : EuclideanSpace ℝ (Fin k)) := by
    have c : ContDiff ℝ ∞ fun t : ℝ => 1 - t / 2 := contDiff_const.sub (contDiff_id.div_const 2)
    exact (c.contMDiff.comp s).smul u
  have w : ContMDiff (collarModel k n) 𝓘(ℝ, Fin k → ℝ) ∞
      fun a : HandleSphere k × (Fin n → ℝ) × unitInterval =>
        WithLp.ofLp ((1 - (a.2.2 : ℝ) / 2) • (a.1 : EuclideanSpace ℝ (Fin k))) :=
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin k => ℝ).contDiff.contMDiff.comp v
  have t : ContMDiff (collarModel k n) 𝓘(ℝ, Fin n → ℝ) ∞
      fun a : HandleSphere k × (Fin n → ℝ) × unitInterval => a.2.1 :=
    contMDiff_fst.comp contMDiff_snd
  exact (w.prodMk_space t).comp contMDiff_subtype_val

open Classical in
theorem surjective_mfderiv_collarVec (c : collarDomain k n ⊤) (s0 : 0 < (c.1.2.2 : ℝ)) :
    Surjective (mfderiv (collarModel k n) 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ))
      collarVec c) := by
    set z₀ : (Fin k → ℝ) × (Fin n → ℝ) := collarVec c with hz₀
    set w : (Fin k → ℝ) × (Fin n → ℝ) → EuclideanSpace ℝ (Fin k) := fun z =>
      WithLp.toLp 2 z.1 with hw
    have w₀ : w z₀ = (1 - (c.1.2.2 : ℝ) / 2) • (c.1.1 : EuclideanSpace ℝ (Fin k)) := rfl
    have c1 : (c.1.2.2 : ℝ) < 1 := c.2.2
    have nw₀ : ‖w z₀‖ = 1 - (c.1.2.2 : ℝ) / 2 := by
      rw [w₀, norm_smul, norm_coe_sphere, mul_one, Real.norm_of_nonneg (by linarith)]
    have w0 : w z₀ ≠ 0 := by
      rw [← norm_pos_iff, nw₀]
      linarith
    have ws : ContDiff ℝ ∞ w :=
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin k => ℝ).symm.contDiff.comp contDiff_fst
    set s : (Fin k → ℝ) × (Fin n → ℝ) → ℝ := fun z => 2 * (1 - ‖w z‖) with hs
    have ss : ContMDiffAt 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ)) 𝓘(ℝ) ∞ s z₀ := by
      have n1 : ContDiffAt ℝ ∞ (fun z => ‖w z‖) z₀ :=
        (contDiffAt_norm ℝ w0).comp z₀ ws.contDiffAt
      exact (contDiffAt_const.mul (contDiffAt_const.sub n1)).contMDiffAt
    have sv : s z₀ = c.1.2.2 := by
      change 2 * (1 - ‖w z₀‖) = _
      rw [nw₀]
      ring
    have sn : ∀ᶠ z in 𝓝 z₀, s z ∈ Ioo (0 : ℝ) 1 :=
      ss.continuousAt.preimage_mem_nhds (isOpen_Ioo.mem_nhds (sv ▸ ⟨s0, c1⟩))
    set G : (Fin k → ℝ) × (Fin n → ℝ) → HandleSphere k × (Fin n → ℝ) × unitInterval := fun z =>
      (normalizeTo c.1.1 (w z), z.2, projIcc 0 1 zero_le_one (s z)) with hG
    have Gs : ContMDiffAt 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ)) (collarModel k n) ∞ G z₀ := by
      have un : ContMDiffAt 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ)) (𝓡 (k - 1)) ∞
          (fun z => normalizeTo c.1.1 (w z)) z₀ :=
        (contMDiffAt_normalizeTo c.1.1 w0).comp z₀ ws.contMDiff.contMDiffAt
      have pr : ContMDiffAt 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ)) (𝓡∂ 1) ∞
          (fun z => projIcc (0 : ℝ) 1 zero_le_one (s z)) z₀ := by
        refine contMDiffAt_interval (ss.congr_of_eventuallyEq ?_)
        filter_upwards [sn] with z hz
        rw [projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hz)]
      exact un.prodMk (contDiff_snd.contMDiff.contMDiffAt.prodMk pr)
    have Gv : G z₀ = c.1 := by
      refine Prod.ext ?_ (Prod.ext rfl ?_)
      · have e : normalizeTo c.1.1 (w z₀) = c.1.1 := by
          rw [w₀]
          exact _root_.Novikov.WallSurgery.Normal.normalizeTo_smul c.1.1 c.1.1 (by linarith)
        exact e
      · change projIcc (0 : ℝ) 1 zero_le_one (s z₀) = c.1.2.2
        rw [sv]
        exact projIcc_val zero_le_one _
    have mem : G z₀ ∈ collarDomain k n ⊤ := Gv ▸ c.2
    set C := liftTo (collarDomain k n ⊤) c G with hC
    have Cs : ContMDiffAt 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ)) (collarModel k n) ∞ C z₀ :=
      contMDiffAt_liftTo _ _ Gs mem
    have Cv : C z₀ = c := by
      refine Subtype.ext ?_
      rw [hC, liftTo, dite_eq_left mem]
      exact Gv
    have comp : collarVec ∘ C =ᶠ[𝓝 z₀] id := by
      filter_upwards [eventually_liftTo (collarDomain k n ⊤) c Gs.continuousAt mem, sn,
        ws.continuous.continuousAt.eventually_ne w0] with z h1 h2 h3
      have e : collarVec (C z) = (WithLp.ofLp ((1 - (projIcc (0 : ℝ) 1 zero_le_one (s z) : ℝ) / 2)
          • (normalizeTo c.1.1 (w z) : EuclideanSpace ℝ (Fin k))), z.2) := by
        change (WithLp.ofLp ((1 - ((C z).1.2.2 : ℝ) / 2) •
          ((C z).1.1 : EuclideanSpace ℝ (Fin k))), (C z).1.2.1) = _
        rw [show (C z).1 = G z from h1]
      change collarVec (C z) = z
      rw [e, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self h2)]
      have f : 1 - s z / 2 = ‖w z‖ := by
        rw [hs]
        ring
      change (WithLp.ofLp ((1 - s z / 2) • (normalizeTo c.1.1 (w z) :
        EuclideanSpace ℝ (Fin k))), z.2) = z
      rw [f, norm_smul_normalizeTo]
    have d := mfderiv_comp (I' := collarModel k n) z₀
      (show MDifferentiableAt (collarModel k n) 𝓘(ℝ, (Fin k → ℝ) × (Fin n → ℝ)) collarVec (C z₀)
        from (contMDiff_collarVec _).mdifferentiableAt (by simp))
      (Cs.mdifferentiableAt (by simp))
    rw [comp.mfderiv_eq, mfderiv_id] at d
    intro v
    have h := DFunLike.congr_fun d v
    rw [Cv] at h
    exact ⟨_, h.symm⟩

end Novikov.WallSurgery.Tori
