module

public import Novikov.WallSurgery.Odd.TrackIsotopy
public import Novikov.WallSurgery.Odd.TrackShrinking
public import Novikov.WallSurgery.Odd.TrackSmoothing

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.Wall
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover IsPoincarePair)
open Novikov.SmoothCobordism (HandleSphere)

universe u v

section Shrink

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

def linShrink (κ R : ℝ) (v : F) : F := (κ * R) • fibreStretch (R⁻¹ • v)

omit [FiniteDimensional ℝ F] in
theorem linShrink_of_norm_le {κ R : ℝ} (hR : 0 < R) {v : F} (hv : ‖v‖ ≤ R) :
    linShrink κ R v = κ • v := by
  have h : ‖R⁻¹ • v‖ ≤ 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hR.le), inv_mul_le_iff₀ hR, mul_one]
    exact hv
  rw [linShrink, fibreStretch_of_norm_le h, smul_smul, mul_assoc, mul_inv_cancel₀ hR.ne', mul_one]

omit [FiniteDimensional ℝ F] in
theorem norm_linShrink_le {κ R : ℝ} (hκ : 0 ≤ κ) (hR : 0 ≤ R) (v : F) :
    ‖linShrink κ R v‖ ≤ 2 * (κ * R) := by
  rw [linShrink, norm_smul, Real.norm_of_nonneg (mul_nonneg hκ hR), mul_comm 2]
  exact mul_le_mul_of_nonneg_left (norm_fibreStretch_le _) (mul_nonneg hκ hR)

def shrinkFactor (κ R : ℝ) (v : F) : ℝ := κ * R * √(fibreScale (‖R⁻¹ • v‖ ^ 2)) * R⁻¹

omit [FiniteDimensional ℝ F] in
theorem linShrink_eq_factor (κ R : ℝ) (v : F) : linShrink κ R v = shrinkFactor κ R v • v := by
  rw [linShrink, fibreStretch, smul_smul, smul_smul, shrinkFactor]

omit [FiniteDimensional ℝ F] in
theorem shrinkFactor_pos {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (v : F) : 0 < shrinkFactor κ R v :=
  mul_pos (mul_pos (mul_pos hκ hR) (Real.sqrt_pos.2 (fibreScale_pos _))) (inv_pos.2 hR)

omit [FiniteDimensional ℝ F] in
theorem continuous_shrinkFactor (κ R : ℝ) : Continuous (shrinkFactor (F := F) κ R) :=
  (continuous_const.mul (contDiff_fibreScale.continuous.comp
    ((continuous_const_smul R⁻¹).norm.pow 2)).sqrt).mul continuous_const

def fadeShrink (κ R s : ℝ) (v : F) : F :=
  (((1 - Real.smoothTransition s) + Real.smoothTransition s * κ) * R) •
    squeeze (Real.smoothTransition s) (R⁻¹ • v)

omit [FiniteDimensional ℝ F] in
theorem fadeShrink_zero {κ R : ℝ} (hR : 0 < R) (v : F) : fadeShrink κ R 0 v = v := by
  rw [fadeShrink, Real.smoothTransition.zero_of_nonpos le_rfl, sub_zero, zero_mul, add_zero,
    one_mul, squeeze_zero, smul_smul, mul_inv_cancel₀ hR.ne', one_smul]

omit [FiniteDimensional ℝ F] in
theorem fadeShrink_one (κ R : ℝ) (v : F) : fadeShrink κ R 1 v = linShrink κ R v := by
  rw [fadeShrink, Real.smoothTransition.one_of_one_le le_rfl, sub_self, zero_add, one_mul,
    squeeze_one, linShrink]

theorem fadeShrink_weight_pos {κ : ℝ} (hκ : 0 < κ) (s : ℝ) :
    0 < (1 - Real.smoothTransition s) + Real.smoothTransition s * κ := by
  have h₀ := Real.smoothTransition.nonneg s
  rcases (Real.smoothTransition.le_one s).lt_or_eq with h | h
  · exact add_pos_of_pos_of_nonneg (sub_pos.2 h) (mul_nonneg h₀ hκ.le)
  · rw [h, sub_self, zero_add, one_mul]
    exact hκ

omit [FiniteDimensional ℝ F] in
theorem contDiff_fadeShrink (κ R : ℝ) :
    ContDiff ℝ ∞ fun q : ℝ × F => fadeShrink κ R q.1 q.2 := by
  have hμ : ContDiff ℝ ∞ fun q : ℝ × F => Real.smoothTransition q.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  have hb : ContDiff ℝ ∞ fun q : ℝ × F => R⁻¹ • q.2 := contDiff_snd.const_smul R⁻¹
  have hrad : ContDiff ℝ ∞ fun q : ℝ × F => (1 - Real.smoothTransition q.1) +
      Real.smoothTransition q.1 * fibreScale (‖R⁻¹ • q.2‖ ^ 2) :=
    (contDiff_const.sub hμ).add (hμ.mul (contDiff_fibreScale.comp (hb.norm_sq ℝ)))
  have h : ContDiff ℝ ∞ fun q : ℝ × F => squeeze (Real.smoothTransition q.1) (R⁻¹ • q.2) := by
    refine (hrad.sqrt fun q => ?_).smul hb
    exact (squeeze_weight_pos (Real.smoothTransition.nonneg _)
      (Real.smoothTransition.le_one _) _).ne'
  exact (((contDiff_const.sub hμ).add (hμ.mul contDiff_const)).mul contDiff_const).smul h

theorem isLocalDiffeomorph_fadeShrink {κ R : ℝ} (hκ : 0 < κ) (hR : 0 < R) (s : ℝ) :
    IsLocalDiffeomorph 𝓘(ℝ, F) 𝓘(ℝ, F) ∞ (fadeShrink (F := F) κ R s) := by
  intro v
  have hs : ContDiff ℝ ∞ (fadeShrink (F := F) κ R s) :=
    (contDiff_fadeShrink κ R).comp (contDiff_const.prodMk contDiff_id)
  refine Novikov.EndCollar.isLocalDiffeomorphAt_of_injective_fderiv rfl isOpen_univ
    hs.contDiffOn (mem_univ v) ?_
  have h₀ := Real.smoothTransition.nonneg s
  have h₁ := Real.smoothTransition.le_one s
  have hsq : HasFDerivAt (squeeze (F := F) (Real.smoothTransition s))
      (fderiv ℝ (squeeze (Real.smoothTransition s)) (R⁻¹ • v)) (R⁻¹ • v) :=
    (((contDiffAt_squeeze h₀ h₁ (R⁻¹ • v)).comp (R⁻¹ • v)
      (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasFDerivAt
  have hd := (hsq.comp v ((hasFDerivAt_id v).const_smul R⁻¹)).const_smul
    (((1 - Real.smoothTransition s) + Real.smoothTransition s * κ) * R)
  change HasFDerivAt (fadeShrink (F := F) κ R s) _ v at hd
  rw [hd.fderiv]
  intro x y hxy
  have hw : ((1 - Real.smoothTransition s) + Real.smoothTransition s * κ) * R ≠ 0 :=
    (mul_pos (fadeShrink_weight_pos hκ s) hR).ne'
  have h := injective_fderiv_squeeze h₀ h₁ (R⁻¹ • v) (smul_right_injective F hw hxy)
  exact smul_right_injective F (inv_ne_zero hR.ne') h

end Shrink

section

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y] [CWComplex (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "S" => HandleSphere (k + 1)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

theorem exists_shrunk_of_track
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) {ι : Type} [Fintype ι]
    (K : ι → TubeTrack U P.map k) (hK : IsTubeTrack K) (h : ι → FramedTube U P.map k)
    (hh : P.IsTubeSystem h) (h0 : ∀ i p, K i (0, p) = h i p)
    (hfree : (1 : ℝ) ∉ crossingTimes K) :
    ∃ κ₀ > 0, ∀ κ R : ℝ, 0 < κ → 0 < R → κ * R ≤ κ₀ →
      ∃ (g : ι → FramedTube U P.map k) (hg : P.IsTubeSystem g),
        (∀ i a v, g i (a, v) = K i (1, (a, linShrink κ R v))) ∧
          ((∀ τ ∈ Icc (0 : ℝ) 1, τ ∉ crossingTimes K) → hg.relations = hh.relations) := by
  obtain ⟨κ₁, hκ₁, hinj⟩ := exists_radius_of_notMem_crossingTimes K hK 1
    (right_mem_Icc.2 zero_le_one) hfree
  refine ⟨κ₁ / 3, by positivity, fun κ R hκ hR hκR => ?_⟩
  have hsm : ∀ v : F₁, ‖linShrink κ R v‖ < κ₁ := fun v =>
    (norm_linShrink_le hκ.le hR.le v).trans_lt (by linarith)
  set ρ : ℝ → S × F₁ → S × F₁ := fun s p => (p.1, fadeShrink κ R s p.2) with hρ
  have hρs : ContMDiff (𝓘(ℝ).prod (tubeModel (k + 1) k)) (tubeModel (k + 1) k) ∞
      fun q : ℝ × (S × F₁) => ρ q.1 q.2 := by
    have h₁ : ContMDiff (𝓘(ℝ).prod (tubeModel (k + 1) k)) 𝓘(ℝ, ℝ × F₁) ∞
        fun q : ℝ × (S × F₁) => ((q.1, q.2.2) : ℝ × F₁) :=
      contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd)
    exact (contMDiff_fst.comp contMDiff_snd).prodMk
      ((contDiff_fadeShrink κ R).contMDiff.comp h₁)
  have hρl : ∀ s, IsLocalDiffeomorph (tubeModel (k + 1) k) (tubeModel (k + 1) k) ∞ (ρ s) :=
    fun s ⟨a, v⟩ => isLocalDiffeomorphAt_prodMap
      ((Diffeomorph.refl (𝓡 k) S ∞).isLocalDiffeomorph a)
      (isLocalDiffeomorph_fadeShrink hκ hR s v)
  have htl : ∀ i τ, IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
      fun p => (K i (τ, p)).1.1 := hK.isLocalDiffeomorph
  set g : ι → FramedTube U P.map k := fun i => (K i).comp
    ⟨fun p => (1, ρ 1 p), continuous_const.prodMk (hρl 1).contMDiff.continuous⟩ with hg
  have hρ1 : ∀ p : S × F₁, ρ 1 p = (p.1, linShrink κ R p.2) := fun p =>
    Prod.ext rfl (fadeShrink_one κ R p.2)
  have hgp : ∀ i (a : S) (v : F₁), g i (a, v) = K i (1, (a, linShrink κ R v)) := fun i a v => by
    change K i (1, ρ 1 (a, v)) = _
    rw [hρ1]
  have hρ1i : Injective (ρ 1) := by
    rintro ⟨a, v⟩ ⟨b, v'⟩ h
    rw [hρ1, hρ1] at h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    change linShrink κ R v = linShrink κ R v' at h₂
    have h₃ : fibreStretch (R⁻¹ • v) = fibreStretch (R⁻¹ • v') :=
      smul_right_injective F₁ (mul_pos hκ hR).ne' h₂
    exact Prod.ext h₁ (smul_right_injective F₁ (inv_ne_zero hR.ne') (injective_fibreStretch h₃))
  have hgl : ∀ i, IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
      fun p => (g i p).1.1 := fun i p =>
    IsLocalDiffeomorphAt.comp (hf := hρl 1 p) (hg := htl i 1 _)
  have hge : ∀ i, IsOpenEmbedding fun p => (g i p).1.1 := by
    intro i
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap (hgl i).contMDiff.continuous
      (fun p q e => hρ1i ?_) (hgl i).isOpenMap
    have e' : (K i (1, ρ 1 p)).1.1 = (K i (1, ρ 1 q)).1.1 := e
    exact (hinj i i _ _ (by rw [hρ1]; exact hsm _) (by rw [hρ1]; exact hsm _) e').2
  have hint : ∀ i τ p, (manifoldModel (2 * k + 1)).IsInteriorPoint (K i (τ, p)).1.1 :=
    fun i τ p => ((htl i τ p).isInteriorPoint_iff (by simp)).1
      BoundarylessManifold.isInteriorPoint
  have hframed : ∀ i, IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) (g i) := by
    intro i
    have hcoe : ContMDiff ((𝓡∂ 1).prod (tubeModel (k + 1) k))
        (𝓘(ℝ).prod (tubeModel (k + 1) k)) ∞
        fun q : I × (S × F₁) => ((q.1 : ℝ), q.2) :=
      (contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk contMDiff_snd
    have hfam : ContMDiff (𝓘(ℝ).prod (tubeModel (k + 1) k)) (manifoldModel (2 * k + 1)) ∞
        fun q : ℝ × (S × F₁) => (K i (q.1, ρ q.1 q.2)).1.1 :=
      (hK.smooth i).comp (contMDiff_fst.prodMk hρs)
    have hJ : ContMDiff ((𝓡∂ 1).prod (tubeModel (k + 1) k)) (manifoldModel (2 * k + 1)) ∞
        fun q : I × (S × F₁) => (K i ((q.1 : ℝ), ρ q.1 q.2)).1.1 := hfam.comp hcoe
    have hfl : ∀ s, IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
        fun p => (K i (s, ρ s p)).1.1 := fun s p =>
      IsLocalDiffeomorphAt.comp (hf := hρl s p) (hg := htl i s _)
    refine isFramedTube_of_regularHomotopy P.framing P.degreeOne.orientation (oddCoordinates k)
      (h i) (g i) (hh.framed i) (fun τ p => (K i ((τ : ℝ), ρ τ p)).1.1)
      (fun τ => (hfl τ).contMDiff)
      (fun τ p => ((hfl τ p).mfderivToContinuousLinearEquiv (by simp)).bijective)
      (continuous_tangentMap_slice hJ)
      ((K i).comp ⟨fun q : I × (S × F₁) => ((q.1 : ℝ), ρ q.1 q.2),
        (continuous_subtype_val.comp continuous_fst).prodMk
          (hρs.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
            continuous_snd))⟩)
      (fun _ _ => rfl) (fun p => ?_) (fun p => ?_) (hge i) fun τ p => hint i _ _
    · change K i (((0 : I) : ℝ), ρ ((0 : I) : ℝ) p) = h i p
      have e : ρ 0 p = p := Prod.ext rfl (fadeShrink_zero hR p.2)
      rw [Set.Icc.coe_zero, e, h0]
    · change K i (((1 : I) : ℝ), ρ ((1 : I) : ℝ) p) = g i p
      rw [Set.Icc.coe_one]
      rfl
  have hsys : P.IsTubeSystem g := by
    refine ⟨hframed, fun i j hij => Set.disjoint_left.2 ?_⟩
    rintro _ ⟨p, rfl⟩ ⟨q, e⟩
    have e' : (K j (1, ρ 1 q)).1.1 = (K i (1, ρ 1 p)).1.1 := e
    exact hij (hinj j i _ _ (by rw [hρ1]; exact hsm _) (by rw [hρ1]; exact hsm _) e').1.symm
  refine ⟨g, hsys, hgp, fun hfree => ?_⟩
  refine (relations_eq_of_isShrinking P K hK 0 1 le_rfl zero_le_one le_rfl hfree h g hh hsys
    (fun i => ?_) (fun i => ?_)).symm
  · refine ⟨fun _ => 1, continuous_const, fun _ => one_pos, fun a b => ?_⟩
    rw [one_smul, h0]
  · refine ⟨shrinkFactor κ R, continuous_shrinkFactor κ R, fun b => shrinkFactor_pos hκ hR b,
      fun a b => ?_⟩
    rw [hgp, linShrink_eq_factor]

end

end Novikov.WallSurgery.Odd
