module

public import Novikov.WallSurgery.Odd.FingerDegree

@[expose] public section

noncomputable section

open Set Function Metric Topology Module Filter
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (sphereClass)
open scoped RealInnerProductSpace Classical

namespace Novikov.WallSurgery.Odd

variable {k : ℕ}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

local notation "V" => FingerSpace k

theorem crossVector_one (m : F₁ ≃L[ℝ] ℝ × F₂) (v : V) :
    crossVector m 1 v = m.symm ((1 - cut ‖v.2.2‖) * (-1) + cut ‖v.2.2‖ *
      (v.2.1 - fingerHeight v.1), cut ‖v.2.2‖ • v.2.2) := by
  rw [crossVector, one_mul, sub_sub_cancel]

theorem cross_far {m : F₁ ≃L[ℝ] ℝ × F₂} {e' : F₂} (hm : m (basePoint k).1 = (-1, 0))
    (v : crossRegion e') (h : 2 ≤ ‖v.1.2.2‖) : crossRetract m e' v = basePoint k := by
  have h1 : crossVector m 1 v.1 = (basePoint k).1 := by
    rw [crossVector_one, cut_zero h, zero_smul, sub_zero, one_mul, zero_mul, add_zero,
      m.symm_apply_eq, hm]
  have h2 : crossVector m 1 v.1 ≠ 0 := crossVector_ne_zero m e' v.2
  change unitVector (crossVector m 1 v.1) h2 = basePoint k
  rw [unitVector_congr h1]
  refine Subtype.ext ?_
  change ‖((basePoint k).1 : F₁)‖⁻¹ • (basePoint k).1 = (basePoint k).1
  rw [mem_sphere_zero_iff_norm.1 (basePoint k).2, inv_one, one_smul]

theorem sphereImage_cross (hk : 1 ≤ k) {m : F₁ ≃L[ℝ] ℝ × F₂} {e' : F₂} {c0 : ℝ} {δ : ℤ}
    (hm : m (basePoint k).1 = (-1, 0)) (R : F₁ ≃ₗᵢ[ℝ] F₁)
    (hR : ∀ y, m.symm (-lastCoord k y, initCoords k y) = R y)
    (hRd : (sphereImage (sphereIso R) : Homology ℤ S k) = δ • sphereClass k)
    (hc0 : 0 < c0) (hc4 : fingerHeight (c0 • e') = 4) (he' : ‖e'‖ = 1) (v1 v2 : F₂ → V)
    (hv1 : ∀ z, v1 z = (c0 • e', 3, z)) (hv2 : ∀ z, v2 z = ((c0 + 20 * bumpTen z) • e', 3, z))
    (m1 : ∀ z, v1 z ∈ crossRegion e') (m2 : ∀ z, v2 z ∈ crossRegion e') (w1 w2 : F₂ → S)
    (h1 : ∀ z, w1 z = crossRetract m e' ⟨v1 z, m1 z⟩)
    (h2 : ∀ z, w2 z = crossRetract m e' ⟨v2 z, m2 z⟩)
    (hw1 : Continuous w1) (hw2 : Continuous w2) (hf1 : ∀ z, 2 ≤ ‖z‖ → w1 z = basePoint k)
    (hf2 : ∀ z, 2 ≤ ‖z‖ → w2 z = basePoint k) (c : F₂) (ρ : ℝ) (hρ : 0 < ρ) :
    (sphereImage (capSphereMap false w1 (basePoint k) hw1 hf1 c ρ hρ) : Homology ℤ S k) -
      sphereImage (capSphereMap false w2 (basePoint k) hw2 hf2 c ρ hρ) =
        (-δ) • sphereClass k := by
  have hbm : m.symm (-1, 0) = (basePoint k).1 := by rw [m.symm_apply_eq, hm]
  rw [sphereImage_capSphereMap hw1 hf1 c ρ hρ, sphereImage_capSphereMap hw2 hf2 c ρ hρ]
  have hvec : ∀ (v : crossRegion e'), crossRetract m e' v =
      unitVector (crossVector m 1 v.1) (crossVector_ne_zero m e' v.2) := fun v => rfl
  have e1 : (sphereImage (capSphereMap false w1 (basePoint k) hw1 hf1 0 1 one_pos) :
      Homology ℤ S k) = 0 := by
    refine sphereImage_eq_zero_of_ne_neg hk _ (basePoint k) fun s h => ?_
    change (capMap false w1 (basePoint k) 0 1 s).1 = -(basePoint k).1 at h
    have hne : ((basePoint k).1 : F₁) ≠ -(basePoint k).1 := fun e => by
      have h3 := congrArg m e
      rw [map_neg, hm] at h3
      have h4 := congrArg Prod.fst h3
      change (-1 : ℝ) = - -1 at h4
      norm_num at h4
    by_cases hs : s ∈ germBall (k := k) false 0 1
    swap
    · rw [capMap, ite_eq_right hs] at h
      exact hne h
    rw [capMap_zero_one_of_mem false w1 _ hs, h1, hvec] at h
    set x := ballStretch (capCoord (d := k) (m := k) false (s, 0)).1 with hx
    have h3 : crossVector m 1 (v1 x) ≠ 0 := crossVector_ne_zero m e' (m1 x)
    change ‖crossVector m 1 (v1 x)‖⁻¹ • crossVector m 1 (v1 x) = -(basePoint k).1 at h
    set μ := ‖crossVector m 1 (v1 x)‖⁻¹ with hμ
    have hμ0 : 0 ≤ μ := inv_nonneg.2 (norm_nonneg _)
    have h4 := congrArg (fun y => (m y).1) h
    change (m (μ • crossVector m 1 (v1 x))).1 = (m (-(basePoint k).1)).1 at h4
    rw [map_smul, map_neg, hm, crossVector_one, m.apply_symm_apply, hv1] at h4
    change μ * ((1 - cut ‖x‖) * (-1) + cut ‖x‖ * (3 - fingerHeight (c0 • e'))) = - -1 at h4
    rw [hc4] at h4
    have h5 : (1 - cut ‖x‖) * (-1) + cut ‖x‖ * (3 - 4) = -1 := by ring
    rw [h5] at h4
    linarith
  have e2 : (sphereImage (capSphereMap false w2 (basePoint k) hw2 hf2 0 1 one_pos) :
      Homology ℤ S k) = δ • sphereClass k := by
    have h4 := sphereImage_eq_of_ne_neg (ContinuousMap.id S)
      (capSphereMap false w2 (basePoint k) hw2 hf2 0 1 one_pos) (sphereIso R) (fun s h => ?_)
    · rw [ContinuousMap.id_comp, ContinuousMap.id_comp] at h4
      rw [h4, hRd]
    change (capMap false w2 (basePoint k) 0 1 s).1 = -R s.1 at h
    rw [← hR] at h
    have hsn : ‖(s : F₁)‖ = 1 := mem_sphere_zero_iff_norm.1 s.2
    by_cases hs : s ∈ germBall (k := k) false 0 1
    swap
    · rw [capMap, ite_eq_right hs, ← hbm] at h
      have h3 := congrArg m h
      rw [map_neg, m.apply_symm_apply, m.apply_symm_apply] at h3
      have h5 := congrArg Prod.fst h3
      have h6 := congrArg Prod.snd h3
      change (-1 : ℝ) = - -lastCoord k s.1 at h5
      change (0 : F₂) = -initCoords k s.1 at h6
      rw [neg_neg] at h5
      have h7 : initCoords k s.1 = 0 := neg_eq_zero.1 h6.symm
      have h8 := (eq_smul_pole_of_initCoords h7 hsn).1
      rw [← h5] at h8
      apply hs
      have h9 : s = capSphere' false 0 := by
        refine Subtype.ext ?_
        change s.1 = stereo k 1 0
        rw [stereo_zero, h8, neg_one_smul]
      rw [h9]
      exact mem_germBall_zero false
    obtain ⟨hW1, hWs⟩ := capCoord_one_zero false hs
    set W := (capCoord (d := k) (m := k) false (s, (0 : F₁))).1 with hW
    rw [capMap_zero_one_of_mem false w2 _ hs, h2, hvec, ← hW] at h
    set x := ballStretch W with hx
    have h3 : crossVector m 1 (v2 x) ≠ 0 := crossVector_ne_zero m e' (m2 x)
    change ‖crossVector m 1 (v2 x)‖⁻¹ • crossVector m 1 (v2 x) =
      -m.symm (-lastCoord k s.1, initCoords k s.1) at h
    set μ := ‖crossVector m 1 (v2 x)‖⁻¹ with hμ
    have hμ0 : 0 < μ := inv_pos.2 (norm_pos_iff.2 h3)
    have h4 := congrArg m h
    rw [map_smul, map_neg, m.apply_symm_apply, crossVector_one, m.apply_symm_apply, hv2] at h4
    have h5 := congrArg Prod.fst h4
    have h6 := congrArg Prod.snd h4
    change μ * ((1 - cut ‖x‖) * (-1) + cut ‖x‖ *
      (3 - fingerHeight ((c0 + 20 * bumpTen x) • e'))) = - -lastCoord k s.1 at h5
    change μ • cut ‖x‖ • x = -initCoords k s.1 at h6
    have hsW : (s : F₁) = stereo k 1 W := by
      conv_lhs => rw [← hWs]
      rfl
    have hin : initCoords k s.1 = (2 / (1 + ‖W‖ ^ 2)) • W := by
      rw [hsW, stereo, map_smul, map_add, map_smul, map_smul _ _ (pole k),
        initCoords_coordinateInclusion, initCoords_pole, smul_zero, add_zero, smul_smul]
      congr 1
      ring
    have hla : lastCoord k s.1 = (‖W‖ ^ 2 - 1) / (1 + ‖W‖ ^ 2) := by
      rw [hsW, lastCoord_stereo]
      simp only [one_pow, one_mul]
    rw [hin] at h6
    rw [neg_neg, hla] at h5
    obtain ⟨d, hd, hxd⟩ := ballStretch_eq_smul W hW1
    have hW2 : (‖W‖ ^ 2 - 1) / (1 + ‖W‖ ^ 2) < 0 :=
      div_neg_of_neg_of_pos (by nlinarith [norm_nonneg W]) (by positivity)
    have hW0 : W = 0 := by
      have h8 : (μ * cut ‖x‖ * d + 2 / (1 + ‖W‖ ^ 2)) • W = 0 := by
        rw [add_smul]
        have h9 : (μ * cut ‖x‖ * d) • W = μ • cut ‖x‖ • x := by
          rw [hx, hxd, smul_smul, smul_smul]
        rw [h9, h6, neg_add_cancel]
      refine (smul_eq_zero.1 h8).resolve_left (ne_of_gt ?_)
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (mul_nonneg hμ0.le (cut_nonneg _)) hd.le) (by positivity)
    have hx0 : x = 0 := by rw [hx, hW0]; exact smul_zero _
    have h20 : fingerHeight ((c0 + 20 * 1) • e') = 0 :=
      fingerHeight_eq_zero (by
        rw [norm_smul, he', mul_one, Real.norm_of_nonneg (by linarith)]
        linarith)
    rw [hx0, norm_zero, cut_one zero_le_one, sub_self, zero_mul, zero_add, one_mul,
      bumpTen_one (by rw [norm_zero]; norm_num), h20, sub_zero] at h5
    have h10 : 0 < μ * 3 := mul_pos hμ0 (by norm_num)
    linarith
  rw [e1, e2, zero_sub, neg_smul]

end Novikov.WallSurgery.Odd
