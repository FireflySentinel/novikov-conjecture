module

public import Novikov.WallSurgery.Tori.Signature.ClosureDropInv

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

variable {k n q : ℕ}

theorem contMDiff_sphereCoe (q : ℕ) : ContMDiff (𝓡 q) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 1))) ∞
    (fun v : HandleSphere (q + 1) => (v : EuclideanSpace ℝ (Fin (q + 1)))) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (q + 1))) = q + 1) := ⟨finrank_euclideanSpace_fin⟩
  exact contMDiff_coe_sphere (E := EuclideanSpace ℝ (Fin (q + 1))) (n := q)

theorem contDiff_cornerCoords (k : ℕ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin k) × ℝ => cornerCoords x.1 x.2) := by
  refine contDiff_piLp' (p := 2) fun i => ?_
  induction i using Fin.lastCases with
  | last =>
    simp only [cornerCoords, PiLp.toLp_apply, Fin.snoc_last]
    exact Real.contDiff_sin.comp contDiff_snd
  | cast i =>
    simp only [cornerCoords, PiLp.toLp_apply, Fin.snoc_castSucc]
    exact (Real.contDiff_cos.comp contDiff_snd).mul
      ((contDiff_piLp_apply (𝕜 := ℝ) (p := 2) (i := i)).comp contDiff_fst)

theorem contMDiff_cornerPoint (q : ℕ) : ContMDiff ((𝓡 q).prod 𝓘(ℝ)) (𝓡 (q + 1)) ∞
    (fun p : HandleSphere (q + 1) × ℝ => (cornerPoint p.1 p.2 : HandleSphere (q + 2))) := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (q + 2))) = q + 1 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have s : ContMDiff ((𝓡 q).prod 𝓘(ℝ)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) ∞
      (fun p : HandleSphere (q + 1) × ℝ =>
        cornerCoords (p.1 : EuclideanSpace ℝ (Fin (q + 1))) p.2) :=
    (contDiff_cornerCoords (q + 1)).contMDiff.comp
      (((contMDiff_sphereCoe q).comp contMDiff_fst).prodMk_space contMDiff_snd)
  have mem : ∀ p : HandleSphere (q + 1) × ℝ,
      cornerCoords (p.1 : EuclideanSpace ℝ (Fin (q + 1))) p.2 ∈
        sphere (0 : EuclideanSpace ℝ (Fin (q + 2))) 1 := fun p => by
    rw [← cornerPoint_coe]
    exact (cornerPoint p.1 p.2).2
  have r := ContMDiff.codRestrict_sphere (n := q + 1) s mem
  have e : (fun p : HandleSphere (q + 1) × ℝ => (cornerPoint p.1 p.2 : HandleSphere (q + 2))) =
      Set.codRestrict (fun p : HandleSphere (q + 1) × ℝ =>
        cornerCoords (p.1 : EuclideanSpace ℝ (Fin (q + 1))) p.2) _ mem :=
    funext fun p => Subtype.ext (cornerPoint_coe p.1 p.2)
  rw [e]
  exact r

end Novikov.WallSurgery.Tori
