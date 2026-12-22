module

public import Novikov.WallSurgery.Odd.FingerPushHom

@[expose] public section

noncomputable section

open Set Function Metric Topology Module Filter
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (sphereClass)
open scoped RealInnerProductSpace Classical

namespace Novikov.WallSurgery.Odd

section Cap

variable {k : ℕ}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

local notation "V" => FingerSpace k

local notation "I" => unitInterval

def capMap (b : Bool) (w : EuclideanSpace ℝ (Fin k) → HandleSphere (k + 1))
    (Q : HandleSphere (k + 1)) (c : EuclideanSpace ℝ (Fin k)) (ρ : ℝ) (s : HandleSphere (k + 1)) :
    HandleSphere (k + 1) :=
  if s ∈ germBall (k := k) b c ρ then
    w (ballStretch (ρ⁻¹ • ((capCoord (d := k) (m := k) b (s, 0)).1 - c))) else Q

theorem continuous_capMap {b : Bool} {w : F₂ → S} {Q : S} (hw : Continuous w)
    (hfar : ∀ z, 2 ≤ ‖z‖ → w z = Q) {c : I → F₂} {ρ : I → ℝ} (hc : Continuous c)
    (hρ : Continuous ρ) (h0 : ∀ t, 0 < ρ t) :
    Continuous fun p : I × S => capMap b w Q (c p.1) (ρ p.1) p.2 := by
  set O : Set (I × S) := {p | p.2 ∈ germBall (k := k) b (c p.1) (ρ p.1)} with hO
  set K : Set (I × S) := (fun q : I × F₂ => (q.1, capSphere' (d := k) b (c q.1 + ρ q.1 • q.2))) ''
    (univ ×ˢ closedBall (0 : F₂) (squash 2)) with hK
  have hcoord : ContinuousOn (fun p : I × S => (capCoord (d := k) (m := k) b (p.2, 0)).1)
      {p | (p.2, (0 : F₁)) ∈ capDomain (m := k) b} := by
    have h1 : Continuous fun p : I × S => (p.2, (0 : F₁)) := continuous_snd.prodMk continuous_const
    exact continuous_fst.comp_continuousOn
      ((contMDiffOn_capCoord (d := k) (m := k) b).continuousOn.comp h1.continuousOn fun p hp => hp)
  have hdom : IsOpen {p : I × S | (p.2, (0 : F₁)) ∈ capDomain (m := k) b} :=
    (isOpen_capDomain b).preimage (continuous_snd.prodMk continuous_const)
  have hOo : IsOpen O := by
    have h1 : ContinuousOn (fun p : I × S =>
        ρ p.1 - ‖(capCoord (d := k) (m := k) b (p.2, 0)).1 - c p.1‖)
        {p | (p.2, (0 : F₁)) ∈ capDomain (m := k) b} :=
      (hρ.comp continuous_fst).continuousOn.sub
        (hcoord.sub (hc.comp continuous_fst).continuousOn).norm
    have h2 := h1.isOpen_inter_preimage hdom (isOpen_Ioi (a := (0 : ℝ)))
    have h3 : O = {p : I × S | (p.2, (0 : F₁)) ∈ capDomain (m := k) b} ∩
        (fun p : I × S => ρ p.1 - ‖(capCoord (d := k) (m := k) b (p.2, 0)).1 - c p.1‖) ⁻¹'
          Ioi 0 := by
      ext p
      exact and_congr_right fun _ => (sub_pos (α := ℝ)).symm
    rw [h3]
    exact h2
  have hKc : IsClosed K := by
    refine ((isCompact_univ.prod (isCompact_closedBall _ _)).image
      (continuous_fst.prodMk ?_)).isClosed
    exact (contMDiff_capSphere' (d := k) b).continuous.comp
      ((hc.comp continuous_fst).add ((hρ.comp continuous_fst).smul continuous_snd))
  have hKO : K ⊆ O := by
    rintro _ ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩
    refine ⟨capSphere_mem_capDomain b _ 0, ?_⟩
    rw [capCoord_fst_capSphere, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (h0 t).le]
    rw [mem_closedBall_zero_iff] at hy
    exact mul_lt_of_lt_one_right (h0 t) (hy.trans_lt (squash_lt_one' 2))
  have hF : ContinuousOn (fun p : I × S =>
      w (ballStretch ((ρ p.1)⁻¹ • ((capCoord (d := k) (m := k) b (p.2, 0)).1 - c p.1)))) O := by
    refine hw.comp_continuousOn fun p hp => ?_
    have h1 : ContinuousWithinAt (fun p : I × S =>
        (ρ p.1)⁻¹ • ((capCoord (d := k) (m := k) b (p.2, 0)).1 - c p.1)) O p := by
      refine ContinuousWithinAt.smul
        (((hρ.comp continuous_fst).continuousAt.inv₀ (h0 p.1).ne').continuousWithinAt) ?_
      exact ((hcoord.mono fun q hq => hq.1) p hp).sub
        (hc.comp continuous_fst).continuousAt.continuousWithinAt
    have h2 : ContinuousAt (ballStretch : F₂ → F₂)
        ((ρ p.1)⁻¹ • ((capCoord (d := k) (m := k) b (p.2, 0)).1 - c p.1)) :=
      (contDiffAt_ballStretch (norm_inv_smul_lt_one (h0 p.1) hp.2)).continuousAt
    exact h2.comp_continuousWithinAt (f := fun p : I × S =>
      (ρ p.1)⁻¹ • ((capCoord (d := k) (m := k) b (p.2, 0)).1 - c p.1)) h1
  have h := continuous_piecewise_glue hOo hKc hKO hF (continuous_const (y := Q)) fun p hp hn => by
    refine hfar _ ?_
    have h1 := norm_inv_smul_lt_one (h0 p.1) hp.2
    refine le_norm_ballStretch h1 (not_lt.1 fun h2 => hn ?_)
    refine ⟨(p.1, (ρ p.1)⁻¹ • ((capCoord (d := k) (m := k) b (p.2, 0)).1 - c p.1)),
      ⟨mem_univ _, mem_closedBall_zero_iff.2 h2.le⟩, Prod.ext rfl ?_⟩
    change capSphere' b (c p.1 + ρ p.1 • (ρ p.1)⁻¹ • _) = p.2
    rw [smul_inv_smul₀ (h0 p.1).ne', add_sub_cancel]
    exact capSphere_capCoord hp.1
  exact h

def capSphereMap (b : Bool) (w : EuclideanSpace ℝ (Fin k) → HandleSphere (k + 1))
    (Q : HandleSphere (k + 1)) (hw : Continuous w) (hfar : ∀ z, 2 ≤ ‖z‖ → w z = Q)
    (c : EuclideanSpace ℝ (Fin k)) (ρ : ℝ) (h0 : 0 < ρ) :
    C(HandleSphere (k + 1), HandleSphere (k + 1)) :=
  ⟨capMap b w Q c ρ, by
    have h := continuous_capMap (b := b) hw hfar (c := fun _ => c) (ρ := fun _ => ρ)
      continuous_const continuous_const (fun _ => h0)
    exact h.comp (continuous_const.prodMk continuous_id : Continuous fun s : S => ((0 : I), s))⟩

theorem sphereImage_capSphereMap {b : Bool} {w : F₂ → S} {Q : S} (hw : Continuous w)
    (hfar : ∀ z, 2 ≤ ‖z‖ → w z = Q) (c : F₂) (ρ : ℝ) (h0 : 0 < ρ) :
    (sphereImage (capSphereMap b w Q hw hfar c ρ h0) : Homology ℤ S k) =
      sphereImage (capSphereMap b w Q hw hfar 0 1 one_pos) := by
  set c' : I → F₂ := fun t => (1 - (t : ℝ)) • c with hc'
  set ρ' : I → ℝ := fun t => (1 - (t : ℝ)) * ρ + (t : ℝ) with hρ'
  have hv : Continuous fun t : I => (t : ℝ) := continuous_subtype_val
  have hpos : ∀ t, 0 < ρ' t := by
    intro t
    rcases eq_or_lt_of_le t.2.1 with h | h
    · rw [hρ']
      change 0 < (1 - (t : ℝ)) * ρ + (t : ℝ)
      rw [← h, sub_zero, one_mul, add_zero]
      exact h0
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 t.2.2) h0.le) h
  have hF := continuous_capMap (b := b) hw hfar (c := c') (ρ := ρ')
    ((continuous_const.sub hv).smul continuous_const)
    (((continuous_const.sub hv).mul continuous_const).add hv) hpos
  have h : (capSphereMap b w Q hw hfar c ρ h0).Homotopic (capSphereMap b w Q hw hfar 0 1 one_pos) := by
    refine ⟨{ toFun := fun p => capMap b w Q (c' p.1) (ρ' p.1) p.2
              continuous_toFun := hF
              map_zero_left := fun s => ?_
              map_one_left := fun s => ?_ }⟩
    · change capMap b w Q ((1 - (0 : ℝ)) • c) ((1 - (0 : ℝ)) * ρ + 0) s = capMap b w Q c ρ s
      rw [sub_zero, one_smul, one_mul, add_zero]
    · change capMap b w Q ((1 - (1 : ℝ)) • c) ((1 - (1 : ℝ)) * ρ + 1) s = capMap b w Q 0 1 s
      rw [sub_self, zero_smul, zero_mul, zero_add]
  change Homology.map ℤ (capSphereMap b w Q hw hfar c ρ h0) k (sphereClass k) =
    Homology.map ℤ (capSphereMap b w Q hw hfar 0 1 one_pos) k (sphereClass k)
  rw [Homology.map_eq_of_homotopic ℤ h]

theorem sphereImage_eq_zero_of_ne_neg (hk : 1 ≤ k) (q : C(S, S)) (Q : S)
    (h : ∀ s, (q s).1 ≠ -Q.1) : (sphereImage q : Homology ℤ S k) = 0 := by
  have h1 := sphereImage_eq_of_ne_neg (ContinuousMap.id S) q (ContinuousMap.const S Q) h
  rw [ContinuousMap.id_comp, ContinuousMap.id_comp] at h1
  rw [h1]
  exact sphereImage_const hk Q

theorem capCoord_one_zero (b : Bool) {s : S} (hs : s ∈ germBall (k := k) b 0 1) :
    ‖(capCoord (d := k) (m := k) b (s, 0)).1‖ < 1 ∧
      capSphere' b (capCoord (d := k) (m := k) b (s, 0)).1 = s := by
  have h := hs.2
  rw [sub_zero] at h
  exact ⟨h, capSphere_capCoord hs.1⟩

theorem capMap_zero_one_of_mem (b : Bool) (w : F₂ → S) (Q : S) {s : S}
    (hs : s ∈ germBall (k := k) b 0 1) :
    capMap b w Q 0 1 s = w (ballStretch (capCoord (d := k) (m := k) b (s, 0)).1) := by
  rw [capMap, ite_eq_left hs, inv_one, one_smul, sub_zero]

theorem stereo_zero : stereo k 1 (0 : F₂) = -pole k := by
  rw [stereo, norm_zero, map_zero, smul_zero, zero_add, zero_pow two_ne_zero, mul_zero, add_zero,
    inv_one, one_smul, zero_sub, neg_one_smul]

theorem mem_germBall_zero (b : Bool) : capSphere' (d := k) b 0 ∈ germBall (k := k) b 0 1 := by
  refine ⟨capSphere_mem_capDomain b 0 0, ?_⟩
  rw [capCoord_fst_capSphere, sub_zero, norm_zero]
  exact one_pos

theorem eq_smul_pole_of_initCoords {s : F₁} (h : initCoords k s = 0) (hs : ‖s‖ = 1) :
    s = lastCoord k s • pole k ∧ |lastCoord k s| = 1 := by
  have h1 := coordinateInclusion_initCoords_add s
  rw [h, map_zero, zero_add] at h1
  refine ⟨h1.symm, ?_⟩
  have hp : ‖pole k‖ = 1 := by
    change ‖EuclideanSpace.single (Fin.last k) (1 : ℝ)‖ = 1
    rw [PiLp.norm_single, norm_one]
  rw [← h1, norm_smul, hp, mul_one, Real.norm_eq_abs] at hs
  exact hs

theorem ballStretch_eq_smul (W : F₂) (hW : ‖W‖ < 1) :
    ∃ d : ℝ, 0 < d ∧ ballStretch W = d • W :=
  ⟨_, inv_pos.2 (Real.sqrt_pos.2 (by nlinarith [norm_nonneg W])), rfl⟩

def poleSphere (k : ℕ) : HandleSphere (k + 1) :=
  ⟨pole k, by
    rw [mem_sphere_zero_iff_norm]
    change ‖EuclideanSpace.single (Fin.last k) (1 : ℝ)‖ = 1
    rw [PiLp.norm_single, norm_one]⟩

end Cap

section Flat

variable {k : ℕ} {t0 : ℝ} {y0 : EuclideanSpace ℝ (Fin k)}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

local notation "V" => FingerSpace k

theorem flatUp_mem (ht : -(1 / 4) ≤ t0) (ht' : t0 < 0) (x : F₂) :
    (x, t0 + fingerHeight x, y0) ∈ flatRegion k := by
  refine ⟨?_, fun ⟨h1, h2⟩ => ?_⟩
  · change t0 + fingerHeight x < fingerHeight x
    linarith
  · change x = 0 at h1
    change t0 + fingerHeight x = 3 at h2
    rw [h1, fingerHeight_eq_four (by rw [norm_zero]; norm_num)] at h2
    linarith

theorem flatDown_mem (ht : -(1 / 4) ≤ t0) (ht' : t0 < 0) (x : F₂) :
    (x, t0 - 20 * bumpTen x, y0) ∈ flatRegion k := by
  have h0 := bumpTen_nonneg x
  refine ⟨?_, fun ⟨h1, h2⟩ => ?_⟩
  · change t0 - 20 * bumpTen x < fingerHeight x
    linarith [(isFingerHeight (k := k)).nonneg x]
  · change x = 0 at h1
    change t0 - 20 * bumpTen x = 3 at h2
    linarith

def flatPoint (v : flatRegion k) : S := flatRetract v

theorem flatRetract_eq (v : flatRegion k) (h : flatVector 1 v.1 ≠ 0) :
    flatRetract v = unitVector (flatVector 1 v.1) h := rfl

theorem flatVector_one (v : V) :
    flatVector 1 v = coordinateInclusion k (k + 1) (cut ‖v.1‖ • v.1) +
      ((1 - cut ‖v.1‖) + cut ‖v.1‖ * (v.2.1 - fingerHeight v.1 + 1)) • pole k := by
  rw [flatVector, one_mul, sub_sub_cancel]

theorem flatRetract_far (v : flatRegion k) (h : 2 ≤ ‖v.1.1‖) : flatRetract v = poleSphere k := by
  have h1 : flatVector 1 v.1 = pole k := by
    rw [flatVector_one, cut_zero h, zero_smul, map_zero, zero_add, sub_zero, zero_mul, add_zero,
      one_smul]
  have h2 : flatVector 1 v.1 ≠ 0 :=
    flatVector_ne_zero (right_mem_Icc.2 zero_le_one) v.2
  rw [flatRetract_eq v h2, unitVector_congr h1]
  refine Subtype.ext ?_
  change ‖pole k‖⁻¹ • pole k = pole k
  rw [show ‖pole k‖ = 1 from mem_sphere_zero_iff_norm.1 (poleSphere k).2, inv_one, one_smul]

theorem sphereImage_flat (hk : 1 ≤ k) (ht : -(1 / 4) ≤ t0) (ht' : t0 < 0) (w1 w2 : F₂ → S)
    (h1 : ∀ x, w1 x = flatRetract ⟨_, flatUp_mem (y0 := y0) ht ht' x⟩)
    (h2 : ∀ x, w2 x = flatRetract ⟨_, flatDown_mem (y0 := y0) ht ht' x⟩)
    (hw1 : Continuous w1) (hw2 : Continuous w2) (hf1 : ∀ x, 2 ≤ ‖x‖ → w1 x = poleSphere k)
    (hf2 : ∀ x, 2 ≤ ‖x‖ → w2 x = poleSphere k) (c : F₂) (ρ : ℝ) (hρ : 0 < ρ) :
    (sphereImage (capSphereMap true w1 (poleSphere k) hw1 hf1 c ρ hρ) : Homology ℤ S k) -
      sphereImage (capSphereMap true w2 (poleSphere k) hw2 hf2 c ρ hρ) = sphereClass k := by
  have hp : ‖pole k‖ = 1 := mem_sphere_zero_iff_norm.1 (poleSphere k).2
  have hpin : ∀ (x : F₂) (u : ℝ),
      initCoords k (coordinateInclusion k (k + 1) x + u • pole k) = x ∧
      lastCoord k (coordinateInclusion k (k + 1) x + u • pole k) = u := by
    intro x u
    constructor
    · rw [map_add, map_smul _ _ (pole k), initCoords_coordinateInclusion, initCoords_pole,
        smul_zero, add_zero]
    · rw [map_add, map_smul _ _ (pole k), lastCoord_coordinateInclusion_zero, lastCoord_pole_one,
        zero_add, smul_eq_mul, mul_one]
  rw [sphereImage_capSphereMap hw1 hf1 c ρ hρ, sphereImage_capSphereMap hw2 hf2 c ρ hρ]
  have e1 : (sphereImage (capSphereMap true w1 (poleSphere k) hw1 hf1 0 1 one_pos) :
      Homology ℤ S k) = 0 := by
    refine sphereImage_eq_zero_of_ne_neg hk _ (poleSphere k) fun s h => ?_
    change (capMap true w1 (poleSphere k) 0 1 s).1 = -pole k at h
    have hne : pole k ≠ -pole k := fun e => by
      have h3 := congrArg (lastCoord k) e
      rw [map_neg, lastCoord_pole_one] at h3
      norm_num at h3
    by_cases hs : s ∈ germBall (k := k) true 0 1
    swap
    · rw [capMap, ite_eq_right hs] at h
      exact hne h
    rw [capMap_zero_one_of_mem true w1 _ hs, h1] at h
    set x := ballStretch (capCoord (d := k) (m := k) true (s, 0)).1 with hx
    set v : flatRegion k := ⟨_, flatUp_mem (y0 := y0) ht ht' x⟩ with hv
    have h3 : flatVector 1 v.1 ≠ 0 := flatVector_ne_zero (right_mem_Icc.2 zero_le_one) v.2
    rw [flatRetract_eq v h3] at h
    change ‖flatVector 1 v.1‖⁻¹ • flatVector 1 v.1 = -pole k at h
    set μ := ‖flatVector 1 v.1‖⁻¹ with hμ
    have hμ0 : 0 ≤ μ := inv_nonneg.2 (norm_nonneg _)
    have h4 := congrArg (lastCoord k) h
    rw [map_neg, lastCoord_pole_one, map_smul, smul_eq_mul, flatVector_one,
      (hpin _ _).2] at h4
    change μ * ((1 - cut ‖x‖) + cut ‖x‖ *
      (t0 + fingerHeight x - fingerHeight x + 1)) = -1 at h4
    rw [add_sub_cancel_right] at h4
    have h5 : 0 ≤ (1 - cut ‖x‖) + cut ‖x‖ * (t0 + 1) :=
      add_nonneg (sub_nonneg.2 (cut_le_one _)) (mul_nonneg (cut_nonneg _) (by linarith))
    have h6 := mul_nonneg hμ0 h5
    linarith
  have e2 : (sphereImage (capSphereMap true w2 (poleSphere k) hw2 hf2 0 1 one_pos) :
      Homology ℤ S k) = -sphereClass k := by
    set σ : F₁ ≃ₗᵢ[ℝ] F₁ := (ℝ ∙ pole k)ᗮ.reflection with hσ
    have hp0 : pole k ≠ 0 := norm_ne_zero_iff.1 (by rw [hp]; exact one_ne_zero)
    have hσv : ∀ y : F₁, σ y = lastFlip k y := by
      intro y
      rw [lastFlip_apply, hσ, Submodule.reflection_orthogonal_apply,
        Submodule.reflection_singleton_apply, hp]
      have h3 : ⟪pole k, y⟫ = lastCoord k y := by
        change ⟪EuclideanSpace.single (Fin.last k) (1 : ℝ), y⟫ = _
        rw [EuclideanSpace.inner_single_left, map_one, one_mul]
        rfl
      rw [h3]
      norm_num
      module
    have h3 : (sphereImage (sphereIso σ) : Homology ℤ S k) = -sphereClass k := by
      rw [← sphereImage_id_sphere]
      exact sphereImage_comp_reflection hk (pole k) hp0 (ContinuousMap.id S) (sphereIso σ)
        fun _ => rfl
    have h4 := sphereImage_eq_of_ne_neg (ContinuousMap.id S)
      (capSphereMap true w2 (poleSphere k) hw2 hf2 0 1 one_pos) (sphereIso σ) (fun s h => ?_)
    · rw [ContinuousMap.id_comp, ContinuousMap.id_comp] at h4
      rw [h4, h3]
    change (capMap true w2 (poleSphere k) 0 1 s).1 = -σ s.1 at h
    rw [hσv] at h
    have hsn : ‖(s : F₁)‖ = 1 := mem_sphere_zero_iff_norm.1 s.2
    by_cases hs : s ∈ germBall (k := k) true 0 1
    swap
    · rw [capMap, ite_eq_right hs] at h
      change pole k = -lastFlip k s.1 at h
      have h5 := congrArg (initCoords k) h
      have h6 := congrArg (lastCoord k) h
      rw [initCoords_pole, map_neg, lastFlip_apply, map_sub, map_smul _ _ (pole k),
        initCoords_pole, smul_zero, sub_zero] at h5
      rw [lastCoord_pole_one, map_neg, lastCoord_lastFlip, neg_neg] at h6
      have h7 : initCoords k s.1 = 0 := neg_eq_zero.1 h5.symm
      have h8 := (eq_smul_pole_of_initCoords h7 hsn).1
      rw [← h6, one_smul] at h8
      apply hs
      have h9 : s = capSphere' true 0 := by
        refine Subtype.ext ?_
        change s.1 = capSign k true (stereo k 1 0)
        rw [stereo_zero]
        change s.1 = lastFlip k (-pole k)
        rw [h8, map_neg, lastFlip_apply, lastCoord_pole_one]
        module
      rw [h9]
      exact mem_germBall_zero true
    obtain ⟨hW1, hWs⟩ := capCoord_one_zero true hs
    set W := (capCoord (d := k) (m := k) true (s, (0 : F₁))).1 with hW
    rw [capMap_zero_one_of_mem true w2 _ hs, h2, ← hW] at h
    set x := ballStretch W with hx
    set v : flatRegion k := ⟨_, flatDown_mem (y0 := y0) ht ht' x⟩ with hv
    have h5 : flatVector 1 v.1 ≠ 0 := flatVector_ne_zero (right_mem_Icc.2 zero_le_one) v.2
    rw [flatRetract_eq v h5] at h
    change ‖flatVector 1 v.1‖⁻¹ • flatVector 1 v.1 = -lastFlip k s.1 at h
    set μ := ‖flatVector 1 v.1‖⁻¹ with hμ
    have hμ0 : 0 < μ := inv_pos.2 (norm_pos_iff.2 h5)
    have hsW : (s : F₁) = lastFlip k (stereo k 1 W) := by
      conv_lhs => rw [← hWs]
      rfl
    have hin : initCoords k s.1 = (2 / (1 + ‖W‖ ^ 2)) • W := by
      rw [hsW, lastFlip_apply, map_sub, map_smul _ _ (pole k), initCoords_pole, smul_zero,
        sub_zero, stereo, map_smul, map_add, map_smul, map_smul _ _ (pole k),
        initCoords_coordinateInclusion, initCoords_pole, smul_zero, add_zero, smul_smul]
      congr 1
      ring
    have hla : lastCoord k s.1 = (1 - ‖W‖ ^ 2) / (1 + ‖W‖ ^ 2) := by
      rw [hsW, lastCoord_lastFlip, lastCoord_stereo]
      simp only [one_pow, one_mul]
      ring
    have h6 := congrArg (initCoords k) h
    have h7 := congrArg (lastCoord k) h
    rw [map_smul, map_neg, lastFlip_apply, map_sub, map_smul _ _ (pole k), initCoords_pole,
      smul_zero, sub_zero, flatVector_one, (hpin _ _).1, hin] at h6
    rw [map_smul, map_neg, lastCoord_lastFlip, neg_neg, flatVector_one, (hpin _ _).2, hla,
      smul_eq_mul] at h7
    change μ • (cut ‖x‖ • x) = -((2 / (1 + ‖W‖ ^ 2)) • W) at h6
    change μ * ((1 - cut ‖x‖) + cut ‖x‖ * (t0 - 20 * bumpTen x - fingerHeight x + 1)) =
      (1 - ‖W‖ ^ 2) / (1 + ‖W‖ ^ 2) at h7
    obtain ⟨d, hd, hxd⟩ := ballStretch_eq_smul W hW1
    have hW2 : 0 < (1 - ‖W‖ ^ 2) / (1 + ‖W‖ ^ 2) :=
      div_pos (by nlinarith [norm_nonneg W]) (by positivity)
    have hW0 : W = 0 := by
      have h8 : (μ * cut ‖x‖ * d + 2 / (1 + ‖W‖ ^ 2)) • W = 0 := by
        rw [add_smul]
        have h9 : (μ * cut ‖x‖ * d) • W = μ • (cut ‖x‖ • x) := by
          rw [hx, hxd, smul_smul, smul_smul]
        rw [h9, h6, neg_add_cancel]
      refine (smul_eq_zero.1 h8).resolve_left (ne_of_gt ?_)
      exact add_pos_of_nonneg_of_pos
        (mul_nonneg (mul_nonneg hμ0.le (cut_nonneg _)) hd.le) (by positivity)
    have hx0 : x = 0 := by rw [hx, hW0]; exact smul_zero _
    rw [hx0, norm_zero, cut_one zero_le_one, sub_self, zero_add, one_mul,
      bumpTen_one (by rw [norm_zero]; norm_num),
      fingerHeight_eq_four (by rw [norm_zero]; norm_num)] at h7
    have h10 : μ * (t0 - 20 * 1 - 4 + 1) < 0 := mul_neg_of_pos_of_neg hμ0 (by linarith)
    linarith
  rw [e1, e2, zero_sub, neg_neg]

end Flat

end Novikov.WallSurgery.Odd
