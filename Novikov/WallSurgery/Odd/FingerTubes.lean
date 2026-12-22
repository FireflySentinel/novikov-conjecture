module

public import Novikov.WallSurgery.Odd.FingerShrink
public import Novikov.WallSurgery.Odd.FingerStraightSetup
public import Novikov.WallSurgery.Immersion.Shrink

@[expose] public section

noncomputable section

open Set Function Metric Topology Module Filter
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover)
open OAI.Topology.SingularHomology
open scoped Manifold ContDiff

local notation "I" => unitInterval

namespace Novikov.WallSurgery.Odd

universe u v

section Shrink

variable {k : ℕ}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

local notation "𝕀" => tubeModel (k + 1) k

theorem norm_capRadial_one_lt {κ : ℝ} (hκ : 0 < κ) (v : F₁) : ‖capRadial κ 1 v‖ < κ := by
  rw [capRadial_one_eq, norm_smul, Real.norm_of_nonneg hκ.le]
  exact mul_lt_of_lt_one_right hκ (norm_ballSquash_lt_one v)

end Shrink

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ}
  {z : Chains ℤ U.space (2 * k + 1)} {ι : Type*}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

local notation "𝕀" => tubeModel (k + 1) k

local notation "V" => FingerSpace k

variable {P : DegreeOneNormalMap.{u} (1 : π →* ℤˣ) U A ξ k z} {f H : ι → FramedTube U P.map k}
  {i j : ι} {a : π} {ℓ : (EuclideanSpace ℝ (Fin k) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1))}
  {m : EuclideanSpace ℝ (Fin (k + 1)) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin k)} {r σ κ : ℝ}
  {x1 z1 : EuclideanSpace ℝ (Fin k)}

theorem exists_fingerTubes (hf : P.IsTubeSystem f) (hH : P.IsTubeSystem H)
    (hs : IsStraightened f H i j a ℓ m r) (hp : IsFingerParameters f H i j ℓ m r x1 z1 σ κ) :
    ∃ G : ι → FramedTube U P.map k, P.IsTubeSystem G ∧ coreClass G = coreClass H ∧
      (∀ l, l ≠ j → ∀ p, G l p = H l (capShrink κ 1 p)) ∧
      (∀ p, p.1 ∈ germBall (k := k) true x1 (σ * squash 2) →
        G j p = a⁻¹ • f i (fingerMap ℓ m σ κ x1 z1 1 p)) ∧
      (∀ p, p.1 ∉ germBall (k := k) true x1 (σ * squash 2) → G j p = H j (capShrink κ 1 p)) := by
  classical
  have hσ := hp.σpos
  have hκ := hp.κpos
  set U1 : Set S := germBall (k := k) true x1 (σ * squash 2) with hU1
  set K : Set S := capSphere' true '' closedBall x1 (σ * squash (3 / 2)) with hK
  have h32 : σ * squash (3 / 2) < σ * squash 2 :=
    mul_lt_mul_of_pos_left (strictMono_squash (by norm_num)) hσ
  have hKc : IsClosed K :=
    ((isCompact_closedBall _ _).image (contMDiff_capSphere' true).continuous).isClosed
  have hKU : K ⊆ U1 := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨capSphere_mem_capDomain _ _ _, ?_⟩
    rw [capCoord_fst_capSphere]
    exact (mem_closedBall_iff_norm.1 hx).trans_lt h32
  have hbf : ∀ q : FramedTube U P.map k,
      IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) q →
      ContMDiff 𝕀 (manifoldModel (2 * k + 1)) ∞ (fun p => (q p).1.1) := fun q hq =>
    hq.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff
  have hbfd : ∀ q : FramedTube U P.map k,
      IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) q →
      ∀ p, Bijective (mfderiv 𝕀 (manifoldModel (2 * k + 1)) (fun p => (q p).1.1) p) :=
    fun q hq p => (hq.isSmoothOpenEmbedding.isLocalDiffeomorph p
      |>.mfderivToContinuousLinearEquiv (by simp)).bijective
  set G0 : ι → FramedTube U P.map k := fun l => (H l).comp
    ⟨capShrink κ 1, (contMDiff_capShrink κ 1).continuous⟩ with hG0
  have stage1 : ∀ l,
      IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) (G0 l) := by
    intro l
    have hfr := hH.framed l
    have hJ := contMDiff_capShrink_time (d := k) (m := k) κ
    refine isFramedTube_of_regularHomotopy P.framing P.degreeOne.orientation (oddCoordinates k)
      (H l) (G0 l) hfr (fun t p => (H l (capShrink κ (t : ℝ) p)).1.1)
      (fun t => (hbf _ hfr).comp (contMDiff_capShrink κ t)) (fun t p => ?_)
      (continuous_tangentMap_slice ((hbf _ hfr).comp hJ))
      ⟨fun q => H l (capShrink κ (q.1 : ℝ) q.2), (H l).continuous.comp hJ.continuous⟩
      (fun _ _ => rfl) (fun p => ?_) (fun p => ?_) ?_ (fun _ _ => hfr.isInteriorPoint _)
    · have h1 := mfderiv_comp p (((hbf _ hfr) _).mdifferentiableAt (by simp) :
          MDifferentiableAt 𝕀 (manifoldModel (2 * k + 1)) (fun p => (H l p).1.1)
            (capShrink κ (t : ℝ) p))
        ((contMDiff_capShrink (d := k) (m := k) κ (t : ℝ) p).mdifferentiableAt (by simp))
      change Bijective (mfderiv 𝕀 (manifoldModel (2 * k + 1))
        ((fun p => (H l p).1.1) ∘ capShrink κ (t : ℝ)) p)
      rw [h1]
      exact (hbfd _ hfr _).comp (bijective_mfderiv_capShrink hκ t.2 p)
    · change H l (p.1, capRadial κ ((0 : I) : ℝ) p.2) = H l p
      rw [Set.Icc.coe_zero, capRadial_zero]
    · change H l (capShrink κ ((1 : I) : ℝ) p) = H l (capShrink κ 1 p)
      rw [Set.Icc.coe_one]
    · exact hfr.isSmoothOpenEmbedding.isOpenEmbedding.comp (isOpenEmbedding_capShrink hκ.ne')
  have hdom : ∀ p : S × F₁, p.1 ∈ U1 → p ∈ fingerDomain m σ κ x1 z1 := fun p h =>
    ⟨h.1, hp.dom p h.1 h.2⟩
  have agree : ∀ (s : ℝ) (p : S × F₁), p.1 ∈ U1 →
      fingerMap ℓ m σ κ x1 z1 s p = chartTube ℓ (germParam m κ p) →
      a⁻¹ • f i (fingerMap ℓ m σ κ x1 z1 s p) = H j (capShrink κ 1 p) := by
    intro s p h e
    have hx : ‖(capCoord (d := k) (m := k) true p).1‖ < r := by
      have h1 := norm_le_norm_sub_add (capCoord (d := k) (m := k) true p).1 x1
      have h2 : σ * squash 2 < σ := mul_lt_of_lt_one_right hσ (squash_lt_one' 2)
      have h3 : ‖(capCoord (d := k) (m := k) true p).1 - x1‖ < σ * squash 2 := h.2
      have h4 := hp.x1r
      linarith
    have h5 := hs.germ _ _ hx ((norm_capRadial_one_lt hκ p.2).trans hp.κr)
    rw [capSphere_capCoord (show p ∈ capDomain (m := k) true from h.1)] at h5
    rw [e]
    exact h5.symm
  have flat : ∀ (s : ℝ) (p : S × F₁), p.1 ∈ U1 →
      1 ≤ ‖(chartShiftInv σ x1 z1 (germParam m κ p)).1‖ →
      a⁻¹ • f i (fingerMap ℓ m σ κ x1 z1 s p) = H j (capShrink κ 1 p) := fun s p h h1 =>
    agree s p h (fingerMap_of_height_eq_zero ℓ m hσ s (hdom p h) (fingerHeight_eq_zero h1))
  set Γf : ℝ → S × F₁ → Cover U P.map := fun s p =>
    if p.1 ∈ U1 then a⁻¹ • f i (fingerMap ℓ m σ κ x1 z1 s p) else H j (capShrink κ 1 p) with hΓf
  have hin : ∀ s (p : S × F₁), p.1 ∈ U1 → Γf s p = a⁻¹ • f i (fingerMap ℓ m σ κ x1 z1 s p) :=
    fun s p h => ite_eq_left h
  have hout : ∀ s (p : S × F₁), p.1 ∉ K → Γf s p = H j (capShrink κ 1 p) := by
    intro s p h
    by_cases h1 : p.1 ∈ U1
    · rw [hin s p h1]
      refine flat s p h1 (hp.far p h1.1 (le_of_not_gt fun hlt => h ?_) h1.2)
      exact ⟨_, mem_closedBall_iff_norm.2 hlt.le, capSphere_capCoord h1.1⟩
    · exact ite_eq_right h1
  have hU1o : IsOpen U1 := isOpen_germBall _ _ _
  have hcases : ∀ p : S × F₁, p.1 ∈ U1 ∨ p.1 ∉ K := fun p => by
    by_cases h : p.1 ∈ U1
    exacts [Or.inl h, Or.inr fun h' => h (hKU h')]
  have hfm : ∀ q : I × (S × F₁), q.2.1 ∈ U1 → ContMDiffAt ((𝓡∂ 1).prod 𝕀) 𝕀 ∞
      (fun q : I × (S × F₁) => fingerMap ℓ m σ κ x1 z1 (q.1 : ℝ) q.2) q := by
    intro q hq
    have hd := hdom q.2 hq
    have h2 : ContMDiffAt ((𝓡∂ 1).prod 𝕀) 𝓘(ℝ, V) ∞
        (fun q : I × (S × F₁) => chartShiftInv σ x1 z1 (germParam m κ q.2)) q :=
      ((contDiffAt_chartShiftInv hσ hd.2).contMDiffAt.comp q.2
        (contMDiffAt_germParam m κ hd.1)).comp q contMDiffAt_snd
    have h1 : ContMDiffAt ((𝓡∂ 1).prod 𝕀) 𝓘(ℝ, ℝ) ∞ (fun q : I × (S × F₁) => (q.1 : ℝ)) q :=
      (contMDiff_subtypeVal_Icc.comp contMDiff_fst).contMDiffAt
    have hsh : ContDiff ℝ ∞ fun w : ℝ × V => fingerShear w.1 w.2 := by
      have hv : ContDiff ℝ ∞ fun w : ℝ × V => w.2 := contDiff_snd
      exact hv.fst.prodMk ((hv.snd.fst.add (contDiff_fst.mul
        (contDiff_fingerHeight.comp hv.fst))).prodMk hv.snd.snd)
    have h3 := hsh.contMDiff.contMDiffAt.comp q (h1.prodMk_space h2)
    have h4 := (contDiff_chartShift σ x1 z1).contMDiff.contMDiffAt.comp q h3
    exact (contMDiff_chartTube ℓ _).comp q h4
  have hB : ContMDiff ((𝓡∂ 1).prod 𝕀) (manifoldModel (2 * k + 1)) ∞
      fun q : I × (S × F₁) => (Γf (q.1 : ℝ) q.2).1.1 := by
    intro q
    have hc : Continuous fun q : I × (S × F₁) => q.2.1 := continuous_fst.comp continuous_snd
    rcases hcases q.2 with h | h
    · refine (((hbf _ (hf.framed i)) _).comp q (hfm q h)).congr_of_eventuallyEq ?_
      filter_upwards [(hU1o.preimage hc).mem_nhds h] with w hw
      exact (congrArg (fun c : Cover U P.map => c.1.1) (hin (w.1 : ℝ) w.2 hw) :)
    · refine (((hbf _ (stage1 j)).comp contMDiff_snd) q).congr_of_eventuallyEq ?_
      filter_upwards [(hKc.isOpen_compl.preimage hc).mem_nhds h] with w hw
      exact (congrArg (fun c : Cover U P.map => c.1.1) (hout (w.1 : ℝ) w.2 hw) :)
  have hΓc : Continuous fun q : I × (S × F₁) => Γf (q.1 : ℝ) q.2 := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    have hc : Continuous fun q : I × (S × F₁) => q.2.1 := continuous_fst.comp continuous_snd
    rcases hcases q.2 with h | h
    · have h1 : ContinuousAt (fun w : I × (S × F₁) =>
          a⁻¹ • f i (fingerMap ℓ m σ κ x1 z1 (w.1 : ℝ) w.2)) q :=
        (continuous_const_smul a⁻¹).continuousAt.comp
          ((f i).continuous.continuousAt.comp (hfm q h).continuousAt)
      refine h1.congr ?_
      filter_upwards [(hU1o.preimage hc).mem_nhds h] with w hw
      exact (hin _ _ hw).symm
    · refine ((G0 j).continuous.comp continuous_snd).continuousAt.congr ?_
      filter_upwards [(hKc.isOpen_compl.preimage hc).mem_nhds h] with w hw
      exact (hout _ _ hw).symm
  have hsl : ∀ s : I, ContMDiff 𝕀 (manifoldModel (2 * k + 1)) ∞ fun p => (Γf (s : ℝ) p).1.1 :=
    fun s => hB.comp (contMDiff_const.prodMk contMDiff_id)
  have hbij : ∀ (s : I) (p : S × F₁),
      Bijective (mfderiv 𝕀 (manifoldModel (2 * k + 1)) (fun p => (Γf (s : ℝ) p).1.1) p) := by
    intro s p
    rcases hcases p with h | h
    · have e : (fun p => (Γf (s : ℝ) p).1.1) =ᶠ[𝓝 p]
          (fun p => (f i p).1.1) ∘ fingerMap ℓ m σ κ x1 z1 (s : ℝ) := by
        filter_upwards [(hU1o.preimage continuous_fst).mem_nhds h] with w hw
        exact (congrArg (fun c : Cover U P.map => c.1.1) (hin (s : ℝ) w hw) :)
      have hd := hdom p h
      have h1 := mfderiv_comp p (((hbf _ (hf.framed i)) _).mdifferentiableAt (by simp) :
          MDifferentiableAt 𝕀 (manifoldModel (2 * k + 1)) (fun p => (f i p).1.1)
            (fingerMap ℓ m σ κ x1 z1 (s : ℝ) p))
        ((contMDiffAt_fingerMap ℓ m hσ (s : ℝ) hd).mdifferentiableAt (by simp))
      rw [e.mfderiv_eq, h1]
      have hi : Injective (mfderiv 𝕀 𝕀 (fingerMap ℓ m σ κ x1 z1 (s : ℝ)) p) :=
        injective_mfderiv_fingerMap ℓ m hσ hκ (s : ℝ) hd
      set D : F₂ × F₁ →ₗ[ℝ] F₂ × F₁ :=
        (mfderiv 𝕀 𝕀 (fingerMap ℓ m σ κ x1 z1 (s : ℝ)) p).toLinearMap with hD
      have hDi : Injective D := hi
      have hb : Bijective (mfderiv 𝕀 𝕀 (fingerMap ℓ m σ κ x1 z1 (s : ℝ)) p) :=
        ⟨hDi, LinearMap.injective_iff_surjective.1 hDi⟩
      exact (hbfd _ (hf.framed i) _).comp hb
    · have e : (fun p => (Γf (s : ℝ) p).1.1) =ᶠ[𝓝 p] fun p => (G0 j p).1.1 := by
        filter_upwards [(hKc.isOpen_compl.preimage continuous_fst).mem_nhds h] with w hw
        exact (congrArg (fun c : Cover U P.map => c.1.1) (hout (s : ℝ) w hw) :)
      rw [e.mfderiv_eq]
      exact hbfd _ (stage1 j) p
  have hint : ∀ (s : ℝ) (p : S × F₁),
      (manifoldModel (2 * k + 1)).IsInteriorPoint (Γf s p).1.1 := by
    intro s p
    by_cases h : p.1 ∈ U1
    · rw [hin s p h]
      exact (hf.framed i).isInteriorPoint _
    · rw [show Γf s p = H j (capShrink κ 1 p) from ite_eq_right h]
      exact (hH.framed j).isInteriorPoint _
  set Gj : FramedTube U P.map k := ⟨fun p => Γf 1 p, by
    have h := hΓc.comp (continuous_const.prodMk continuous_id :
      Continuous fun p : S × F₁ => ((1 : I), p))
    exact h.congr fun p => by simp only [comp_apply, Set.Icc.coe_one]⟩ with hGj
  have split : ∀ p : S × F₁, Gj p = H j (capShrink κ 1 p) ∨
      (p.1 ∈ U1 ∧ (Gj p).1.1 ∈ fingerNear σ x1 z1 (f i) ℓ) := by
    intro p
    by_cases h : p.1 ∈ U1
    · by_cases h1 : 1 ≤ ‖(chartShiftInv σ x1 z1 (germParam m κ p)).1‖
      · exact Or.inl ((hin 1 p h).trans (flat 1 p h h1))
      · obtain ⟨v, hv⟩ : ∃ v : V, v = chartShiftInv σ x1 z1 (germParam m κ p) := ⟨_, rfl⟩
        have hs1 : |v.2.1| ≤ 1 / 4 ∧ ‖v.2.2‖ ≤ 1 / 4 := hv ▸ hp.small p h.1 h.2
        refine Or.inr ⟨h, fingerShear 1 v, ⟨le_of_not_ge (hv ▸ h1), ?_, hs1.2⟩, ?_⟩
        · change |v.2.1 + 1 * fingerHeight v.1 - fingerHeight v.1| ≤ 1 / 4
          rw [one_mul, add_sub_cancel_right]
          exact hs1.1
        · rw [hv]
          exact (congrArg (fun c : Cover U P.map => c.1.1) (hin 1 p h) :).symm
    · exact Or.inl (ite_eq_right h)
  have hGjo : IsOpenEmbedding fun p => (Gj p).1.1 := by
    have e : (fun p => (Gj p).1.1) = fun p => (Γf ((1 : I) : ℝ) p).1.1 := by
      rw [Set.Icc.coe_one]
      rfl
    have hinj : Injective fun p => (Gj p).1.1 := by
      have hfi := (hf.framed i).isSmoothOpenEmbedding.isOpenEmbedding.injective
      have hHj := (stage1 j).isSmoothOpenEmbedding.isOpenEmbedding.injective
      have mixed : ∀ p q : S × F₁, p.1 ∈ U1 → q.1 ∉ U1 → (Gj p).1.1 ≠ (Gj q).1.1 := by
        intro p q hpU hqU hpq
        have hq : Gj q = H j (capShrink κ 1 q) := ite_eq_right hqU
        rcases split p with h | ⟨-, h⟩
        · rw [h, hq] at hpq
          exact hqU (hHj hpq ▸ hpU)
        · rw [hpq, hq] at h
          exact hp.outer q.1 (capRadial κ 1 q.2) (norm_capRadial_one_lt hκ q.2).le
            (fun h' => hqU ⟨h'.1, h'.2.trans h32⟩) h
      intro p q hpq
      by_cases hpU : p.1 ∈ U1
      · by_cases hqU : q.1 ∈ U1
        · have ep : Gj p = a⁻¹ • f i (fingerMap ℓ m σ κ x1 z1 1 p) := hin 1 p hpU
          have eq : Gj q = a⁻¹ • f i (fingerMap ℓ m σ κ x1 z1 1 q) := hin 1 q hqU
          change (Gj p).1.1 = (Gj q).1.1 at hpq
          rw [ep, eq] at hpq
          exact injOn_fingerMap ℓ m hσ hκ.ne' 1 (hdom p hpU) (hdom q hqU) (hfi hpq)
        · exact absurd hpq (mixed p q hpU hqU)
      · by_cases hqU : q.1 ∈ U1
        · exact absurd hpq.symm (mixed q p hqU hpU)
        · have ep : Gj p = H j (capShrink κ 1 p) := ite_eq_right hpU
          have eq : Gj q = H j (capShrink κ 1 q) := ite_eq_right hqU
          change (Gj p).1.1 = (Gj q).1.1 at hpq
          rw [ep, eq] at hpq
          exact hHj hpq
    have hloc : IsLocalDiffeomorph 𝕀 (manifoldModel (2 * k + 1)) ∞ fun p => (Gj p).1.1 := by
      rw [e]
      exact isLocalDiffeomorph_of_bijective_mfderiv (hsl 1) (hbij 1) (hint _)
    exact .of_continuous_injective_isOpenMap hloc.contMDiff.continuous hinj hloc.isOpenMap
  have h0 : ∀ p, Γf ((0 : I) : ℝ) p = G0 j p := by
    intro p
    rw [Set.Icc.coe_zero]
    by_cases h : p.1 ∈ U1
    · rw [hin 0 p h]
      exact agree 0 p h (fingerMap_zero ℓ m hσ (hdom p h))
    · exact ite_eq_right h
  have h1 : ∀ p, Γf ((1 : I) : ℝ) p = Gj p := fun p => by
    rw [Set.Icc.coe_one]
    rfl
  set Γ : C(I × (S × F₁), Cover U P.map) := ⟨fun q => Γf (q.1 : ℝ) q.2, hΓc⟩ with hΓ
  have stage2 : IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) Gj :=
    isFramedTube_of_regularHomotopy P.framing P.degreeOne.orientation (oddCoordinates k)
      (G0 j) Gj (stage1 j) (fun t p => (Γf (t : ℝ) p).1.1) hsl hbij
      (continuous_tangentMap_slice hB) Γ (fun _ _ => rfl) h0 h1 hGjo (fun t p => hint _ _)
  set G : ι → FramedTube U P.map k := Function.update G0 j Gj with hG
  have hGj' : G j = Gj := update_self _ _ _
  have hG' : ∀ l, l ≠ j → G l = G0 l := fun l hl => update_of_ne hl _ _
  have key : ∀ l, l ≠ j → ∀ p q, (Gj p).1.1 ≠ (G0 l q).1.1 := by
    intro l hl p q hpq
    rcases split p with h | ⟨-, h⟩
    · rw [h] at hpq
      exact disjoint_left.1 (hH.disjoint hl.symm) ⟨capShrink κ 1 p, rfl⟩
        ⟨capShrink κ 1 q, hpq.symm⟩
    · rw [hpq] at h
      exact hp.other l hl q.1 (capRadial κ 1 q.2) (norm_capRadial_one_lt hκ q.2).le h
  have hsys : P.IsTubeSystem G := by
    refine ⟨fun l => ?_, fun l l' hne => ?_⟩
    · by_cases hl : l = j
      · rw [hl, hGj']
        exact stage2
      · rw [hG' l hl]
        exact stage1 l
    · change Disjoint (range fun p => (G l p).1.1) (range fun p => (G l' p).1.1)
      refine disjoint_left.2 ?_
      rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
      by_cases hl : l = j
      · have hl' : l' ≠ j := fun h => hne (hl.trans h.symm)
        change (G l' q).1.1 = (G l p).1.1 at hq
        rw [hG' l' hl', hl, hGj'] at hq
        exact key l' hl' p q hq.symm
      · by_cases hl' : l' = j
        · change (G l' q).1.1 = (G l p).1.1 at hq
          rw [hG' l hl, hl', hGj'] at hq
          exact key l hl q p hq
        · change (G l' q).1.1 = (G l p).1.1 at hq
          rw [hG' l hl, hG' l' hl'] at hq
          exact disjoint_left.1 (hH.disjoint hne) ⟨capShrink κ 1 p, rfl⟩ ⟨capShrink κ 1 q, hq⟩
  have hcore : ∀ (l : ι) (b : S), G0 l (coreSphere k b) = H l (coreSphere k b) := by
    intro l b
    change H l (b, capRadial κ 1 0) = H l (b, 0)
    rw [capRadial, smul_zero]
  refine ⟨G, hsys, funext fun l => ?_, fun l hl p => ?_, fun p h => ?_, fun p h => ?_⟩
  · change (sphereImage ((G l).comp (coreSphere k)) : Homology ℤ (Cover U P.map) k) =
      sphereImage ((H l).comp (coreSphere k))
    by_cases hl : l = j
    · rw [hl, hGj']
      have h2 : ((H j).comp (coreSphere k)).Homotopic (Gj.comp (coreSphere k)) :=
        ⟨⟨Γ.comp ((ContinuousMap.fst).prodMk ((coreSphere k).comp ContinuousMap.snd)),
          fun b => (h0 _).trans (hcore j b), fun b => h1 _⟩⟩
      exact (DFunLike.congr_fun (Homology.map_eq_of_homotopic ℤ h2 k) _).symm
    · rw [hG' l hl]
      exact congrArg sphereImage (ContinuousMap.ext fun b => hcore l b)
  · rw [hG' l hl]
    rfl
  · rw [hGj']
    exact hin 1 p h
  · rw [hGj']
    exact ite_eq_right h

end Novikov.WallSurgery.Odd
