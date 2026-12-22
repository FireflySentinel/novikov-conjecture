module

public import Novikov.WallSurgery.Odd.TrackFingerMoves

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover)
open Novikov.SmoothCobordism (HandleSphere)

universe u v

section Source

variable {k : ℕ}

local notation "S" => HandleSphere (k + 1)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

structure IsSourceMove (Z : ℝ → S × F₁ → S × F₁) (c : ℝ → S → S) : Prop where
  smooth : ContMDiff (𝓘(ℝ).prod (tubeModel (k + 1) k)) (tubeModel (k + 1) k) ∞
    fun q : ℝ × (S × F₁) => Z q.1 q.2
  isLocalDiffeomorph : ∀ τ, IsLocalDiffeomorph (tubeModel (k + 1) k) (tubeModel (k + 1) k) ∞ (Z τ)
  zero : ∀ p, Z 0 p = p
  core : ∀ τ a, Z τ (a, 0) = (c τ a, 0)
  injective : ∀ τ ∈ Icc (0 : ℝ) 1, Injective (c τ)

theorem IsSourceMove.continuous {Z : ℝ → S × F₁ → S × F₁} {c : ℝ → S → S} (h : IsSourceMove Z c) :
    Continuous fun q : ℝ × (S × F₁) => Z q.1 q.2 :=
  h.smooth.continuous

theorem IsSourceMove.comp {Z Z' : ℝ → S × F₁ → S × F₁} {c c' : ℝ → S → S}
    (h : IsSourceMove Z c) (h' : IsSourceMove Z' c') :
    IsSourceMove (fun τ p => Z τ (Z' τ p)) (fun τ a => c τ (c' τ a)) where
  smooth := h.smooth.comp (contMDiff_fst.prodMk h'.smooth)
  isLocalDiffeomorph τ p :=
    IsLocalDiffeomorphAt.comp (hf := h'.isLocalDiffeomorph τ p) (hg := h.isLocalDiffeomorph τ _)
  zero p := by rw [h'.zero, h.zero]
  core τ a := by rw [h'.core, h.core]
  injective τ hτ := (h.injective τ hτ).comp (h'.injective τ hτ)

theorem isSourceMove_id : IsSourceMove (k := k) (fun _ p => p) fun _ a => a where
  smooth := contMDiff_snd
  isLocalDiffeomorph _ :=
    (Diffeomorph.refl (tubeModel (k + 1) k) (S × F₁) ∞).isLocalDiffeomorph
  zero _ := rfl
  core _ _ := rfl
  injective _ _ := injective_id

theorem isSourceMove_sphere (φ : ℝ → S → S)
    (hs : ContMDiff (𝓘(ℝ).prod (𝓡 k)) (𝓡 k) ∞ fun q : ℝ × S => φ q.1 q.2)
    (hd : ∀ τ, IsLocalDiffeomorph (𝓡 k) (𝓡 k) ∞ (φ τ)) (hi : ∀ τ, Injective (φ τ))
    (h0 : ∀ a, φ 0 a = a) : IsSourceMove (fun τ p => (φ τ p.1, p.2)) φ where
  smooth := by
    have h₁ : ContMDiff (𝓘(ℝ).prod (tubeModel (k + 1) k)) (𝓘(ℝ).prod (𝓡 k)) ∞
        fun q : ℝ × (S × F₁) => ((q.1, q.2.1) : ℝ × S) :=
      contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd)
    exact (hs.comp h₁).prodMk (contMDiff_snd.comp contMDiff_snd)
  isLocalDiffeomorph τ := fun ⟨a, v⟩ => isLocalDiffeomorphAt_prodMap (hd τ a)
    ((Diffeomorph.refl (𝓡 (k + 1)) F₁ ∞).isLocalDiffeomorph v)
  zero p := by rw [h0]
  core _ _ := rfl
  injective τ _ := hi τ

def fadeFactor (l τ : ℝ) : ℝ := 1 - Real.smoothTransition τ * (1 - l)

theorem fadeFactor_zero (l : ℝ) : fadeFactor l 0 = 1 := by
  rw [fadeFactor, Real.smoothTransition.zero_of_nonpos le_rfl, zero_mul, sub_zero]

theorem fadeFactor_one (l : ℝ) : fadeFactor l 1 = l := by
  rw [fadeFactor, Real.smoothTransition.one_of_one_le le_rfl, one_mul, sub_sub_cancel]

theorem contDiff_fadeFactor (l : ℝ) : ContDiff ℝ ∞ (fadeFactor l) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.mul contDiff_const)

theorem fadeFactor_mem {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (τ : ℝ) :
    0 < fadeFactor l τ ∧ fadeFactor l τ ≤ 1 := by
  have h₀ := Real.smoothTransition.nonneg τ
  have h₁ := mul_le_of_le_one_left (sub_nonneg.2 hl1) (Real.smoothTransition.le_one τ)
  have h₂ := mul_nonneg h₀ (sub_nonneg.2 hl1)
  unfold fadeFactor
  constructor <;> linarith

theorem isSourceMove_scale (μ : S → ℝ) (hμ : ContMDiff (𝓡 k) 𝓘(ℝ) ∞ μ) (hp : ∀ a, 0 < μ a) :
    IsSourceMove (k := k)
      (fun τ p => (p.1, ((1 - Real.smoothTransition τ) + Real.smoothTransition τ * μ p.1) • p.2))
      fun _ a => a := by
  set f : ℝ → S → ℝ := fun τ a =>
    (1 - Real.smoothTransition τ) + Real.smoothTransition τ * μ a with hf
  have hfp : ∀ τ a, 0 < f τ a := by
    intro τ a
    have h₀ := Real.smoothTransition.nonneg τ
    rcases (Real.smoothTransition.le_one τ).lt_or_eq with h | h
    · exact add_pos_of_pos_of_nonneg (sub_pos.2 h) (mul_nonneg h₀ (hp a).le)
    · change 0 < (1 - Real.smoothTransition τ) + Real.smoothTransition τ * μ a
      rw [h, sub_self, zero_add, one_mul]
      exact hp a
  have hfs : ContMDiff (𝓘(ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ) ∞
      fun q : ℝ × (S × F₁) => f q.1 q.2.1 := by
    have hτ : ContMDiff (𝓘(ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ) ∞
        fun q : ℝ × (S × F₁) => Real.smoothTransition q.1 :=
      Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
    exact (contMDiff_const.sub hτ).add
      (hτ.mul (hμ.comp (contMDiff_fst.comp contMDiff_snd)))
  refine ⟨?_, fun τ => ?_, fun p => ?_, fun τ a => ?_, fun _ _ => injective_id⟩
  · exact (contMDiff_fst.comp contMDiff_snd).prodMk
      (hfs.smul (contMDiff_snd.comp contMDiff_snd))
  · have hsl : ContMDiff (tubeModel (k + 1) k) 𝓘(ℝ) ∞ fun p : S × F₁ => f τ p.1 :=
      hfs.comp (contMDiff_const.prodMk contMDiff_id : ContMDiff (tubeModel (k + 1) k)
        (𝓘(ℝ).prod (tubeModel (k + 1) k)) ∞ fun p : S × F₁ => (τ, p))
    let D : Diffeomorph (tubeModel (k + 1) k) (tubeModel (k + 1) k) (S × F₁) (S × F₁) ∞ :=
      { toFun := fun p => (p.1, f τ p.1 • p.2)
        invFun := fun p => (p.1, (f τ p.1)⁻¹ • p.2)
        left_inv := fun p => Prod.ext rfl (inv_smul_smul₀ (hfp τ p.1).ne' p.2)
        right_inv := fun p => Prod.ext rfl (smul_inv_smul₀ (hfp τ p.1).ne' p.2)
        contMDiff_toFun := contMDiff_fst.prodMk (hsl.smul contMDiff_snd)
        contMDiff_invFun := contMDiff_fst.prodMk
          ((hsl.inv₀ fun p => (hfp τ p.1).ne').smul contMDiff_snd) }
    exact D.isLocalDiffeomorph
  · rw [Real.smoothTransition.zero_of_nonpos le_rfl, sub_zero, zero_mul, add_zero, one_smul]
  · rw [smul_zero]

end Source

section Cores

variable {k : ℕ} {M : Type u} {ι : Type*}

local notation "S" => HandleSphere (k + 1)

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "V" => FingerSpace k

theorem injective_of_cores (Θ : V → M) (hΘ : Injective Θ) (α β : F₂ → S)
    (i j : ι) (c₀ c : ι × S → M) (h₀ : Injective c₀)
    (havoid : ∀ q, c₀ q ∈ Θ '' closedBall 0 20 →
      q.1 = i ∧ q.2 ∈ α '' closedBall 0 20 ∨ q.1 = j ∧ q.2 ∈ β '' closedBall 0 20)
    (hX : ∀ u, ‖u‖ ≤ 20 → c₀ (i, α u) = Θ (u, 0, 0))
    (P : F₂ → ℝ) (hP0 : P 0 ≠ 0) (hP : ∀ v, ‖v‖ ≤ 20 → |P v| ≤ 20)
    (hin : ∀ v, ‖v‖ ≤ 20 → c (j, β v) = Θ (0, P v, v))
    (hout : ∀ q : ι × S, ¬(q.1 = j ∧ q.2 ∈ β '' closedBall 0 20) → c q = c₀ q) :
    Injective c := by
  have key : ∀ v, ‖v‖ ≤ 20 → ∀ q : ι × S, ¬(q.1 = j ∧ q.2 ∈ β '' closedBall 0 20) →
      c₀ q ≠ Θ (0, P v, v) := by
    intro v hv q hq e
    have hmem : c₀ q ∈ Θ '' closedBall 0 20 := by
      refine ⟨_, mem_closedBall_zero_iff.2 ?_, e.symm⟩
      rw [Prod.norm_def, Prod.norm_def, norm_zero, Real.norm_eq_abs]
      exact max_le (by norm_num) (max_le (hP v hv) hv)
    rcases havoid q hmem with ⟨hi, u, hu, hq2⟩ | h
    · have hq' : q = (i, α u) := Prod.ext hi hq2.symm
      rw [hq', hX u (mem_closedBall_zero_iff.1 hu)] at e
      have h₁ := hΘ e
      have h₂ : (0 : ℝ) = P v := congrArg (fun w : V => w.2.1) h₁
      have h₃ : (0 : F₂) = v := congrArg (fun w : V => w.2.2) h₁
      rw [← h₃] at h₂
      exact hP0 h₂.symm
    · exact hq h
  intro q q' e
  by_cases hq : q.1 = j ∧ q.2 ∈ β '' closedBall 0 20
  · obtain ⟨hj, v, hv, hv2⟩ := hq
    have hv' := mem_closedBall_zero_iff.1 hv
    have eq : q = (j, β v) := Prod.ext hj hv2.symm
    by_cases hq' : q'.1 = j ∧ q'.2 ∈ β '' closedBall 0 20
    · obtain ⟨hj', w, hw, hw2⟩ := hq'
      have eq' : q' = (j, β w) := Prod.ext hj' hw2.symm
      rw [eq, eq', hin v hv', hin w (mem_closedBall_zero_iff.1 hw)] at e
      have h : v = w := congrArg (fun x : V => x.2.2) (hΘ e)
      rw [eq, eq', h]
    · rw [eq, hin v hv', hout q' hq'] at e
      exact absurd e.symm (key v hv' q' hq')
  · by_cases hq' : q'.1 = j ∧ q'.2 ∈ β '' closedBall 0 20
    · obtain ⟨hj', w, hw, hw2⟩ := hq'
      have hw' := mem_closedBall_zero_iff.1 hw
      have eq' : q' = (j, β w) := Prod.ext hj' hw2.symm
      rw [eq', hin w hw', hout q hq] at e
      exact absurd e (key w hw' q hq)
    · rw [hout q hq, hout q' hq'] at e
      exact h₀ e

end Cores

section Mask

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {M : Type u} [TopologicalSpace M]
  [T2Space M] {k : ℕ} [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M] {U : UniversalCover π Y}
  {φ : C(M, Y)}

local notation "S" => HandleSphere (k + 1)

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

structure IsPushLift (Θ : FingerSpace k → M) (N : ℕ) (L : C(ℝ × Cover U φ, Cover U φ)) : Prop where
  val : ∀ μ q, (L (μ, q)).1.1 = ambientPush Θ N μ q.1.1
  zero : ∀ q, L (0, q) = q
  fixed : ∀ μ q, q.1.1 ∉ Θ '' shearBox k → L (μ, q) = q

theorem exists_pushLift {Θ : FingerSpace k → M} {N : ℕ} (hΘ : IsPushChart Θ N) :
    ∃ L : C(ℝ × Cover U φ, Cover U φ), IsPushLift Θ N L := by
  obtain ⟨L, h₁, h₂, h₃⟩ := exists_lift_ambient (U := U) (φ := φ)
    (fun q : ℝ × M => ambientPush Θ N q.1 q.2) (contMDiff_ambientPush hΘ).continuous
    (ambientPush_zero hΘ)
  exact ⟨L, h₁, h₂, fun μ q h => h₃ μ q fun μ' => ambientPush_of_notMem hΘ μ' h⟩

theorem exists_maskedPush {Θ : FingerSpace k → M} {N : ℕ} (hΘ : IsPushChart Θ N)
    {L : C(ℝ × Cover U φ, Cover U φ)} (hL : IsPushLift Θ N L) (β : F₂ → S)
    (hβ : IsOpenEmbedding β) (γ : S → S) (hγ : Continuous γ)
    (q : C(ℝ × (S × F₁), Cover U φ))
    (hqs : ContMDiff (𝓘(ℝ).prod (tubeModel (k + 1) k)) (manifoldModel (2 * k + 1)) ∞
      fun x => (q x).1.1)
    (hqd : ∀ θ, IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
      fun p => (q (θ, p)).1.1)
    (μ : ℝ → ℝ) (hμ : ContDiff ℝ ∞ μ) (hμ1 : ∀ θ, |μ θ| ≤ 1)
    (thin : ∀ θ (p : S × F₁) (w : F₂), 10 ≤ ‖w‖ → ‖w‖ ≤ 20 → γ p.1 = β w →
      (q (θ, p)).1.1 ∉ Θ '' shearBox k) :
    ∃ Λ : C(ℝ × (S × F₁), Cover U φ),
      ContMDiff (𝓘(ℝ).prod (tubeModel (k + 1) k)) (manifoldModel (2 * k + 1)) ∞
        (fun x => (Λ x).1.1) ∧
      (∀ θ, IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
        fun p => (Λ (θ, p)).1.1) ∧
      (∀ θ p, γ p.1 ∈ β '' closedBall 0 20 → Λ (θ, p) = L (μ θ, q (θ, p))) ∧
      ∀ θ p, γ p.1 ∉ β '' closedBall 0 20 → Λ (θ, p) = q (θ, p) := by
  classical
  set B : Set (ℝ × (S × F₁)) := {x | γ x.2.1 ∈ β '' closedBall 0 20} with hB
  set f : ℝ × (S × F₁) → Cover U φ := fun x => if x ∈ B then L (μ x.1, q x) else q x with hf
  have hγ' : Continuous fun x : ℝ × (S × F₁) => γ x.2.1 :=
    hγ.comp (continuous_fst.comp continuous_snd)
  set U₁ : Set (ℝ × (S × F₁)) := {x | γ x.2.1 ∈ β '' ball 0 20} with hU₁
  set U₂ : Set (ℝ × (S × F₁)) := {x | γ x.2.1 ∉ β '' closedBall 0 10} with hU₂
  have hU₁o : IsOpen U₁ := (hβ.isOpenMap _ isOpen_ball).preimage hγ'
  have hU₂o : IsOpen U₂ :=
    ((isCompact_closedBall _ _).image hβ.continuous).isClosed.isOpen_compl.preimage hγ'
  have h₁ : ∀ x ∈ U₁, f x = L (μ x.1, q x) := by
    intro x hx
    exact ite_eq_left (image_mono ball_subset_closedBall hx)
  have h₂ : ∀ x ∈ U₂, f x = q x := by
    intro x hx
    by_cases hxB : x ∈ B
    · refine (ite_eq_left hxB).trans ?_
      obtain ⟨w, hw, e⟩ := hxB
      refine hL.fixed _ _ (thin x.1 x.2 w ?_ (mem_closedBall_zero_iff.1 hw) e.symm)
      by_contra h
      exact hx ⟨w, mem_closedBall_zero_iff.2 (not_le.1 h).le, e⟩
    · exact ite_eq_right hxB
  have hcov : ∀ x, x ∈ U₁ ∨ x ∈ U₂ := by
    intro x
    by_cases hx : x ∈ U₂
    · exact Or.inr hx
    obtain ⟨w, hw, e⟩ := not_not.1 hx
    refine Or.inl ⟨w, ?_, e⟩
    exact mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hw).trans_lt (by norm_num))
  have hfc : Continuous f := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    rcases hcov x with hx | hx
    · refine (show Continuous fun x => L (μ x.1, q x) from L.continuous.comp
        ((hμ.continuous.comp continuous_fst).prodMk q.continuous)).continuousAt.congr ?_
      filter_upwards [hU₁o.mem_nhds hx] with y hy
      exact (h₁ y hy).symm
    · refine q.continuous.continuousAt.congr ?_
      filter_upwards [hU₂o.mem_nhds hx] with y hy
      exact (h₂ y hy).symm
  have hps : ContMDiff (𝓘(ℝ).prod (tubeModel (k + 1) k)) (manifoldModel (2 * k + 1)) ∞
      fun x => ambientPush Θ N (μ x.1) (q x).1.1 := by
    have h : ContMDiff (𝓘(ℝ).prod (tubeModel (k + 1) k)) (𝓘(ℝ).prod (manifoldModel (2 * k + 1))) ∞
        fun x : ℝ × (S × F₁) => ((μ x.1, (q x).1.1) : ℝ × M) :=
      (hμ.contMDiff.comp contMDiff_fst).prodMk hqs
    exact (contMDiff_ambientPush hΘ).comp h
  have hv₁ : ∀ x ∈ U₁, (f x).1.1 = ambientPush Θ N (μ x.1) (q x).1.1 := by
    intro x hx
    rw [h₁ x hx, hL.val]
  have hv₂ : ∀ x ∈ U₂, (f x).1.1 = (q x).1.1 := by
    intro x hx
    rw [h₂ x hx]
  refine ⟨⟨f, hfc⟩, ?_, fun θ p => ?_, fun θ p h => ite_eq_left h, fun θ p h => ite_eq_right h⟩
  · intro x
    rcases hcov x with hx | hx
    · refine hps.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hU₁o.mem_nhds hx] with y hy
      exact hv₁ y hy
    · refine hqs.contMDiffAt.congr_of_eventuallyEq ?_
      filter_upwards [hU₂o.mem_nhds hx] with y hy
      exact hv₂ y hy
  · have hsl : Continuous fun p : S × F₁ => (θ, p) := continuous_const.prodMk continuous_id
    rcases hcov (θ, p) with hx | hx
    · have h : IsLocalDiffeomorphAt (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
          (ambientPush Θ N (μ θ) ∘ fun p => (q (θ, p)).1.1) p :=
        IsLocalDiffeomorphAt.comp (hf := hqd θ p)
          (hg := isLocalDiffeomorph_ambientPush hΘ (hμ1 θ) _)
      refine Novikov.HomotopySphere.EvenSurgery.isLocalDiffeomorphAt_congr h ?_
      filter_upwards [hsl.continuousAt.preimage_mem_nhds (hU₁o.mem_nhds hx)] with y hy
      exact (hv₁ (θ, y) hy).symm
    · refine Novikov.HomotopySphere.EvenSurgery.isLocalDiffeomorphAt_congr (hqd θ p) ?_
      filter_upwards [hsl.continuousAt.preimage_mem_nhds (hU₂o.mem_nhds hx)] with y hy
      exact (hv₂ (θ, y) hy).symm

omit [T2Space M] in
theorem exists_thin_radius {X : Type*} [TopologicalSpace X] (C : Set X) (hC : IsCompact C)
    {E : Type*} [NormedAddCommGroup E] (F : X × E → M) (hF : Continuous F) (Q : Set M)
    (hQ : IsClosed Q) (h : ∀ x ∈ C, F (x, 0) ∉ Q) :
    ∃ r > 0, ∀ x ∈ C, ∀ v : E, ‖v‖ < r → F (x, v) ∉ Q := by
  have hn : ∀ᶠ v in 𝓝 (0 : E), ∀ x ∈ C, F (x, v) ∉ Q := by
    refine hC.eventually_forall_of_forall_eventually fun x hx => ?_
    have hc : Continuous fun z : E × X => F (z.2, z.1) := hF.comp continuous_swap
    exact hc.continuousAt.preimage_mem_nhds (x := ((0 : E), x))
      (hQ.isOpen_compl.mem_nhds (h x hx))
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 hn
  exact ⟨r, hr, fun x hx v hv => hr' (by rwa [dist_zero_right]) x hx⟩

end Mask

end Novikov.WallSurgery.Odd
