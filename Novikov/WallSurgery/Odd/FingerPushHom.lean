module

public import Novikov.WallSurgery.Odd.FingerPush

@[expose] public section

noncomputable section

open Set Function Metric Topology Module Filter
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover)
open scoped RealInnerProductSpace ContDiff Classical

namespace Novikov.WallSurgery.Odd

universe u v

section Setting

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ}
  {z : OAI.Topology.SingularHomology.Chains ℤ U.space (2 * k + 1)} {ι : Type*}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

local notation "V" => FingerSpace k

variable {P : DegreeOneNormalMap.{u} (1 : π →* ℤˣ) U A ξ k z} {f H : ι → FramedTube U P.map k}
  {i j : ι} {a : π} {ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1))}
  {m : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k)} {r σ κ : ℝ}
  {x1 z1 : EuclideanSpace ℝ (Fin k)} {e' : EuclideanSpace ℝ (Fin k)}

def parallelSheet (H : ι → FramedTube U P.map k) (κ : ℝ) (l : ι) : C(S, Cover U P.map) :=
  (H l).comp ((ContinuousMap.id S).prodMk (ContinuousMap.const S (fiberPoint k κ)))

def nearX (σ κ : ℝ) (x1 : EuclideanSpace ℝ (Fin k)) : Set (HandleSphere (k + 1)) :=
  germBall (k := k) true ((1 + fingerLam κ / 3) • x1) σ

def coreX (σ κ R : ℝ) (x1 : EuclideanSpace ℝ (Fin k)) : Set (HandleSphere (k + 1)) :=
  capSphere' true '' closedBall ((1 + fingerLam κ / 3) • x1) (σ * squash R)

def nearZ (σ : ℝ) (z1 : EuclideanSpace ℝ (Fin k)) : Set (HandleSphere (k + 1)) :=
  germBall (k := k) false z1 σ

def coreZ (σ R : ℝ) (z1 : EuclideanSpace ℝ (Fin k)) : Set (HandleSphere (k + 1)) :=
  capSphere' false '' closedBall z1 (σ * squash R)

theorem isCompact_coreCap (b : Bool) (c : F₂) (ρ : ℝ) :
    IsCompact (capSphere' (d := k) b '' closedBall c ρ) :=
  (isCompact_closedBall c ρ).image (contMDiff_capSphere' (d := k) b).continuous

theorem coreCap_subset {σ R : ℝ} (hσ : 0 < σ) (b : Bool) (c : F₂) :
    capSphere' (d := k) b '' closedBall c (σ * squash R) ⊆ germBall (k := k) b c σ := by
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨capSphere_mem_capDomain b y 0, ?_⟩
  rw [capCoord_fst_capSphere]
  rw [mem_closedBall_iff_norm] at hy
  exact hy.trans_lt (mul_lt_of_lt_one_right hσ (squash_lt_one' R))

theorem le_norm_stretch_of_notMem {σ R : ℝ} (hσ : 0 < σ) {b : Bool} {c : F₂} {s : S}
    (hs : s ∈ germBall (k := k) b c σ)
    (hn : s ∉ capSphere' (d := k) b '' closedBall c (σ * squash R)) :
    R ≤ ‖ballStretch (σ⁻¹ • ((capCoord (d := k) (m := k) b (s, 0)).1 - c))‖ := by
  refine le_norm_ballStretch (norm_inv_smul_lt_one hσ hs.2) ?_
  rw [norm_smul, norm_inv, Real.norm_of_nonneg hσ.le, le_inv_mul_iff₀ hσ]
  refine le_of_lt (not_le.1 fun h => hn ?_)
  exact ⟨_, mem_closedBall_iff_norm.2 h, capSphere_capCoord hs.1⟩

theorem continuousOn_stretch {σ : ℝ} (hσ : 0 < σ) (b : Bool) (c : F₂) :
    ContinuousOn (fun s : S =>
      ballStretch (σ⁻¹ • ((capCoord (d := k) (m := k) b (s, 0)).1 - c)))
      (germBall (k := k) b c σ) := by
  have h0 : Continuous fun s : S => (s, (0 : F₁)) := continuous_id.prodMk continuous_const
  have h1 : ContinuousOn (fun s : S => σ⁻¹ • ((capCoord (d := k) (m := k) b (s, 0)).1 - c))
      (germBall (k := k) b c σ) := by
    have h2 : ContinuousOn (fun s : S => (capCoord (d := k) (m := k) b (s, 0)).1)
        (germBall (k := k) b c σ) :=
      continuous_fst.comp_continuousOn ((contMDiffOn_capCoord (d := k) (m := k) b).continuousOn.comp
        h0.continuousOn fun s hs => hs.1)
    exact (h2.sub continuousOn_const).const_smul σ⁻¹
  intro s hs
  have h3 : ContinuousAt (ballStretch : F₂ → F₂)
      (σ⁻¹ • ((capCoord (d := k) (m := k) b (s, 0)).1 - c)) :=
    (contDiffAt_ballStretch (norm_inv_smul_lt_one hσ hs.2)).continuousAt
  exact h3.comp_continuousWithinAt
    (f := fun s : S => σ⁻¹ • ((capCoord (d := k) (m := k) b (s, 0)).1 - c)) (h1 s hs)

def pushX (f : ι → FramedTube U P.map k) (i : ι) (a : π)
    (ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1))) (σ κ : ℝ)
    (x1 z1 : EuclideanSpace ℝ (Fin k)) (τ : ℝ) (s : HandleSphere (k + 1)) : Cover U P.map :=
  sheetX f i a ℓ σ x1 z1 (fingerX σ (fingerLam κ) x1 s,
    timeZero κ - 20 * τ * bumpTen (fingerX σ (fingerLam κ) x1 s), heightZ σ κ z1)

def pushZ (f : ι → FramedTube U P.map k) (i : ι)
    (ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1))) (σ κ : ℝ)
    (x1 z1 e' : EuclideanSpace ℝ (Fin k)) (τ : ℝ) (s : HandleSphere (k + 1)) : Cover U P.map :=
  sheetZ f i ℓ σ x1 z1 (widthX σ κ e' + (20 * τ * bumpTen (fingerZ σ z1 s)) • e', 3,
    fingerZ σ z1 s)

def pushed (f H : ι → FramedTube U P.map k) (i j : ι) (a : π)
    (ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1))) (σ κ : ℝ)
    (x1 z1 e' : EuclideanSpace ℝ (Fin k)) (l : ι) (τ : ℝ) (s : HandleSphere (k + 1)) :
    Cover U P.map :=
  if l = j ∧ s ∈ nearX σ κ x1 then pushX f i a ℓ σ κ x1 z1 τ s
  else if l = i ∧ s ∈ nearZ σ z1 then pushZ f i ℓ σ κ x1 z1 e' τ s
  else parallelSheet H κ l s

variable (D : IsFingerData f H i j a ℓ m r x1 z1 σ κ e')

include D

theorem pushX_eq_of_far {τ : ℝ} {s : S} (hs : s ∈ nearX σ κ x1)
    (hn : s ∉ coreX σ κ 11 x1) : pushX f i a ℓ σ κ x1 z1 τ s = parallelSheet H κ j s := by
  have hx : 11 ≤ ‖fingerX σ (fingerLam κ) x1 s‖ :=
    le_norm_stretch_of_notMem D.offset.σpos hs hn
  unfold pushX
  rw [bumpTen_zero hx, mul_zero, sub_zero]
  exact (sheetX_germ D hs).symm

theorem pushZ_eq_of_far {τ : ℝ} {s : S} (hs : s ∈ nearZ σ z1)
    (hn : s ∉ coreZ σ 11 z1) : pushZ f i ℓ σ κ x1 z1 e' τ s = parallelSheet H κ i s := by
  have hx : 11 ≤ ‖fingerZ σ z1 s‖ := le_norm_stretch_of_notMem D.offset.σpos hs hn
  unfold pushZ
  rw [bumpTen_zero hx, mul_zero, zero_smul, add_zero]
  exact (sheetZ_germ D hs).symm

theorem continuousOn_pushX :
    ContinuousOn (fun p : ℝ × S => pushX f i a ℓ σ κ x1 z1 p.1 p.2)
      (univ ×ˢ nearX σ κ x1) := by
  have hx : ContinuousOn (fun p : ℝ × S => fingerX σ (fingerLam κ) x1 p.2)
      (univ ×ˢ nearX σ κ x1) :=
    (continuousOn_stretch D.offset.σpos true ((1 + fingerLam κ / 3) • x1)).comp
      continuous_snd.continuousOn fun p hp => hp.2
  have hb : ContinuousOn (fun p : ℝ × S => bumpTen (fingerX σ (fingerLam κ) x1 p.2))
      (univ ×ˢ nearX σ κ x1) := continuous_bumpTen.comp_continuousOn hx
  have ht : ContinuousOn (fun p : ℝ × S =>
      timeZero κ - 20 * p.1 * bumpTen (fingerX σ (fingerLam κ) x1 p.2))
      (univ ×ˢ nearX σ κ x1) :=
    continuousOn_const.sub ((continuousOn_const.mul continuous_fst.continuousOn).mul hb)
  exact (continuous_sheetX (f := f) (i := i) (a := a) (ℓ := ℓ) (σ := σ) (x1 := x1)
    (z1 := z1)).comp_continuousOn (hx.prodMk (ht.prodMk continuousOn_const))

theorem continuousOn_pushZ :
    ContinuousOn (fun p : ℝ × S => pushZ f i ℓ σ κ x1 z1 e' p.1 p.2)
      (univ ×ˢ nearZ σ z1) := by
  have hz : ContinuousOn (fun p : ℝ × S => fingerZ σ z1 p.2) (univ ×ˢ nearZ σ z1) :=
    (continuousOn_stretch D.offset.σpos false z1).comp continuous_snd.continuousOn
      fun p hp => hp.2
  have hb : ContinuousOn (fun p : ℝ × S => bumpTen (fingerZ σ z1 p.2))
      (univ ×ˢ nearZ σ z1) := continuous_bumpTen.comp_continuousOn hz
  have hx : ContinuousOn (fun p : ℝ × S =>
      widthX σ κ e' + (20 * p.1 * bumpTen (fingerZ σ z1 p.2)) • e') (univ ×ˢ nearZ σ z1) :=
    continuousOn_const.add
      (((continuousOn_const.mul continuous_fst.continuousOn).mul hb).smul continuousOn_const)
  exact (continuous_sheetZ (f := f) (i := i) (ℓ := ℓ) (σ := σ) (x1 := x1)
    (z1 := z1)).comp_continuousOn (hx.prodMk (continuousOn_const.prodMk hz))

theorem continuous_glueZ {G : ℝ × S → Cover U P.map} (hG : Continuous G)
    (h : ∀ p : ℝ × S, p.2 ∈ nearZ σ z1 → p.2 ∉ coreZ σ 11 z1 → G p = parallelSheet H κ i p.2) :
    Continuous fun p : ℝ × S =>
      if p.2 ∈ nearZ σ z1 then pushZ f i ℓ σ κ x1 z1 e' p.1 p.2 else G p := by
  have hK : IsClosed ((univ : Set ℝ) ×ˢ coreZ σ 11 z1) :=
    isClosed_univ.prod (isCompact_coreCap false z1 _).isClosed
  have hO : IsOpen ((univ : Set ℝ) ×ˢ nearZ σ z1) :=
    isOpen_univ.prod (isOpen_germBall false z1 σ)
  have h1 := continuous_piecewise_glue hO hK
    (prod_mono le_rfl (coreCap_subset D.offset.σpos false z1)) (continuousOn_pushZ D) hG
    fun p hp hn => by
      rw [pushZ_eq_of_far D hp.2 fun h' => hn ⟨mem_univ _, h'⟩]
      exact (h p hp.2 fun h' => hn ⟨mem_univ _, h'⟩).symm
  refine h1.congr fun p => ?_
  simp only [piecewise, mem_prod, mem_univ, true_and]

theorem continuous_glueX {G : ℝ × S → Cover U P.map} (hG : Continuous G)
    {F : ℝ × S → Cover U P.map}
    (hF : ContinuousOn F (univ ×ˢ nearX σ κ x1))
    (h : ∀ p : ℝ × S, p.2 ∈ nearX σ κ x1 → p.2 ∉ coreX σ κ 11 x1 → F p = G p) :
    Continuous fun p : ℝ × S => if p.2 ∈ nearX σ κ x1 then F p else G p := by
  have hK : IsClosed ((univ : Set ℝ) ×ˢ coreX σ κ 11 x1) :=
    isClosed_univ.prod (isCompact_coreCap true _ _).isClosed
  have hO : IsOpen ((univ : Set ℝ) ×ˢ nearX σ κ x1) :=
    isOpen_univ.prod (isOpen_germBall true _ σ)
  have h1 := continuous_piecewise_glue hO hK
    (prod_mono le_rfl (coreCap_subset D.offset.σpos true _)) hF hG
    fun p hp hn => h p hp.2 fun h' => hn ⟨mem_univ _, h'⟩
  refine h1.congr fun p => ?_
  simp only [piecewise, mem_prod, mem_univ, true_and]

theorem continuous_pushed (l : ι) :
    Continuous fun p : ℝ × S => pushed f H i j a ℓ σ κ x1 z1 e' l p.1 p.2 := by
  have h0 : Continuous fun p : ℝ × S => parallelSheet H κ l p.2 :=
    (parallelSheet H κ l).continuous.comp continuous_snd
  have h1 : Continuous fun p : ℝ × S =>
      if l = i ∧ p.2 ∈ nearZ σ z1 then pushZ f i ℓ σ κ x1 z1 e' p.1 p.2
      else parallelSheet H κ l p.2 := by
    by_cases hl : l = i
    · subst hl
      simp only [true_and]
      exact continuous_glueZ D h0 fun _ _ _ => rfl
    · simp only [hl, false_and, ite_false]
      exact h0
  unfold pushed
  by_cases hl : l = j
  · subst hl
    simp only [true_and]
    refine continuous_glueX D h1 (continuousOn_pushX D) fun p hp hn => ?_
    rw [pushX_eq_of_far D hp hn, ite_eq_right_of_eq_false]
    exact eq_false fun h => germ_disjoint D hp h.2
  · simp only [hl, false_and, ite_false]
    exact h1

theorem pushed_zero (l : ι) (s : S) :
    pushed f H i j a ℓ σ κ x1 z1 e' l 0 s = parallelSheet H κ l s := by
  unfold pushed
  split_ifs with h1 h2
  · obtain ⟨rfl, hs⟩ := h1
    unfold pushX
    rw [mul_zero, zero_mul, sub_zero]
    exact (sheetX_germ D hs).symm
  · obtain ⟨rfl, hs⟩ := h2
    unfold pushZ
    rw [mul_zero, zero_mul, zero_smul, add_zero]
    exact (sheetZ_germ D hs).symm
  · rfl

theorem widthX_add_ne_zero {c : ℝ} (hc : 0 ≤ c) : widthX σ κ e' + c • e' ≠ 0 := by
  obtain ⟨d, hd, h⟩ := (widthX_spec D).2.2
  rw [h, ← add_smul]
  refine smul_ne_zero (add_pos_of_pos_of_nonneg hd hc).ne' (norm_ne_zero_iff.1 ?_)
  rw [D.unit]
  exact one_ne_zero

theorem parallelSheet_notMem (l : ι) (s : S) :
    (parallelSheet H κ l s).1.1 ∈ (coreUnion H)ᶜ :=
  D.straight.notMem_coreUnion l s (fiberPoint_ne_zero D)

theorem chartBase_mem_coreUnion (v : V) :
    chartBase (f i) ℓ σ x1 z1 v ∈ coreUnion H ↔ v ∈ planeX k ∪ planeZ k := by
  rw [← D.param.planes v]
  unfold coreUnion
  rw [mem_iUnion]
  rfl

theorem pushed_notMem (l : ι) {τ : ℝ} (hτ : 0 ≤ τ) (s : S) :
    (pushed f H i j a ℓ σ κ x1 z1 e' l τ s).1.1 ∈ (coreUnion H)ᶜ := by
  unfold pushed
  split_ifs with h1 h2
  · change chartBase (f i) ℓ σ x1 z1 _ ∉ coreUnion H
    rw [chartBase_mem_coreUnion D]
    have ht : timeZero κ - 20 * τ * bumpTen (fingerX σ (fingerLam κ) x1 s) < 0 := by
      have h := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) hτ)
        (bumpTen_nonneg (fingerX σ (fingerLam κ) x1 s))
      linarith [timeZero_neg D]
    rintro (⟨h3, -⟩ | ⟨-, h3⟩)
    · exact ht.ne h3
    · change _ = (3 : ℝ) at h3
      linarith
  · change chartBase (f i) ℓ σ x1 z1 _ ∉ coreUnion H
    rw [chartBase_mem_coreUnion D]
    rintro (⟨h3, -⟩ | ⟨h3, -⟩)
    · change (3 : ℝ) = 0 at h3
      norm_num at h3
    · exact widthX_add_ne_zero D (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 20) hτ)
        (bumpTen_nonneg _)) h3
  · exact parallelSheet_notMem D l s

theorem chartBase_mem_box (v : V) :
    chartBase (f i) ℓ σ x1 z1 v ∈ chartBase (f i) ℓ σ x1 z1 '' fingerBox k ↔ v ∈ fingerBox k :=
  (isOpenEmbedding_chartBase D.source D.offset.σpos).injective.mem_set_image

theorem pushed_notMem_box (l : ι) (s : S) :
    (pushed f H i j a ℓ σ κ x1 z1 e' l 1 s).1.1 ∉ chartBase (f i) ℓ σ x1 z1 '' fingerBox k := by
  unfold pushed
  split_ifs with h1 h2
  · change chartBase (f i) ℓ σ x1 z1 _ ∉ _
    rw [chartBase_mem_box D]
    rintro ⟨h3, h4, -⟩
    change ‖fingerX σ (fingerLam κ) x1 s‖ ≤ 10 at h3
    change |timeZero κ - 20 * 1 * bumpTen (fingerX σ (fingerLam κ) x1 s)| ≤ 10 at h4
    rw [bumpTen_one h3] at h4
    have h5 := (abs_le.1 h4).1
    linarith [timeZero_neg D]
  · change chartBase (f i) ℓ σ x1 z1 _ ∉ _
    rw [chartBase_mem_box D]
    rintro ⟨h3, -, h4⟩
    change ‖fingerZ σ z1 s‖ ≤ 10 at h4
    change ‖widthX σ κ e' + (20 * 1 * bumpTen (fingerZ σ z1 s)) • e'‖ ≤ 10 at h3
    rw [bumpTen_one h4] at h3
    obtain ⟨d, hd, h⟩ := (widthX_spec D).2.2
    rw [h, ← add_smul, norm_smul, D.unit, mul_one, Real.norm_of_nonneg (by linarith)] at h3
    linarith
  · have hn : ‖fiberPoint k κ‖ ≤ κ := (norm_fiberPoint D).le.trans (fingerLam_le D)
    refine D.param.parallel l s (fiberPoint k κ) hn (fun hl hs => h1 ⟨hl, ?_⟩)
      (fun hl hs => h2 ⟨hl, ?_⟩)
    · exact germ_x1_subset D squash_eleven_le hs
    · exact ⟨hs.1, hs.2.trans_le (mul_le_of_le_one_right D.offset.σpos.le
        (squash_lt_one' 11).le)⟩

end Setting

end Novikov.WallSurgery.Odd
