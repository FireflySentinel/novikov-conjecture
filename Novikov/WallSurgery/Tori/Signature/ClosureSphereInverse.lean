module

public import Novikov.WallSurgery.Tori.Signature.ClosureSphereSmooth

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

variable {k n q : ℕ}

theorem contDiff_headPart (k : ℕ) : ContDiff ℝ ∞ (headPart (k := k)) := by
  refine contDiff_piLp' (p := 2) fun i => ?_
  simp only [headPart, PiLp.toLp_apply]
  exact contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := i.castSucc)

theorem contMDiffAt_dropPoint (v0 : HandleSphere (q + 1)) {u : HandleSphere (q + 2)}
    (hu : headPart (u : EuclideanSpace ℝ (Fin (q + 2))) ≠ 0) :
    ContMDiffAt (𝓡 (q + 1)) (𝓡 q) ∞ (dropPoint v0) u := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (q + 1))) = q + 1) := ⟨finrank_euclideanSpace_fin⟩
  let U : Opens (HandleSphere (q + 2)) :=
    ⟨{u | headPart (u : EuclideanSpace ℝ (Fin (q + 2))) ≠ 0},
      isOpen_ne_fun (continuous_headPart.comp continuous_subtype_val) continuous_const⟩
  set F : U → EuclideanSpace ℝ (Fin (q + 1)) := fun w =>
    ‖headPart (w.1 : EuclideanSpace ℝ (Fin (q + 2)))‖⁻¹ •
      headPart (w.1 : EuclideanSpace ℝ (Fin (q + 2))) with hF
  have Fs : ContMDiff (𝓡 (q + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 1))) ∞ F := fun w => by
    have h : ContMDiffAt (𝓡 (q + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 1))) ∞
        (fun w : U => headPart (w.1 : EuclideanSpace ℝ (Fin (q + 2)))) w :=
      ((contDiff_headPart (q + 1)).contMDiff.comp
        ((contMDiff_sphereCoe (q + 1)).comp contMDiff_subtype_val)).contMDiffAt
    have d : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (q + 1)) => ‖x‖⁻¹ • x)
        (headPart (w.1 : EuclideanSpace ℝ (Fin (q + 2)))) :=
      ((contDiffAt_id.norm ℝ w.2).inv (norm_ne_zero_iff.2 w.2)).smul contDiffAt_id
    exact ContMDiffAt.comp (g := fun x : EuclideanSpace ℝ (Fin (q + 1)) => ‖x‖⁻¹ • x)
      (f := fun w : U => headPart (w.1 : EuclideanSpace ℝ (Fin (q + 2)))) w d.contMDiffAt h
  have mem : ∀ w, F w ∈ sphere (0 : EuclideanSpace ℝ (Fin (q + 1))) 1 := fun w => by
    have h : headPart (w.1 : EuclideanSpace ℝ (Fin (q + 2))) ≠ 0 := w.2
    rw [mem_sphere_zero_iff_norm, hF]
    simp only [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h)]
  have r := Fs.codRestrict_sphere (n := q) mem
  have e : (fun w : U => dropPoint v0 w.1) = Set.codRestrict F _ mem := by
    funext w
    unfold dropPoint
    rw [dite_eq_right w.2]
    rfl
  refine (contMDiffAt_subtype_iff (x := (⟨u, hu⟩ : U))).1 ?_
  rw [e]
  exact r.contMDiffAt

end Novikov.WallSurgery.Tori
