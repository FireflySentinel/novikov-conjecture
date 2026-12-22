module

public import Novikov.WallSurgery.Tori.CobordismGlueBoundary
public import Novikov.WallSurgery.Tori.CobordismGlueFrameMap
public import Novikov.WallSurgery.Tori.CobordismGlueFraming

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Bundle
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Normal (ProjectionBundle StableFraming appendStab)
open _root_.Novikov.WallSurgery.Odd (lastReflection ofLp_lastReflection)

variable {k n s : ℕ}

theorem exists_localInverse_mfderiv {E H E' H' M N : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N] {f : M → N}
    {w : M} (h : IsLocalDiffeomorphAt I J ∞ f w) :
    ∃ (Ψ : N → M) (U : Set N), IsOpen U ∧ f w ∈ U ∧ Ψ (f w) = w ∧ ContMDiffOn J I ∞ Ψ U ∧
      ∀ y ∈ U, f (Ψ y) = y ∧ (∀ v : E', (mfderiv I J f (Ψ y)
          (show E from mfderiv J I Ψ y v) : E') = v) ∧
        (∀ a : E, (mfderiv J I Ψ y (show E' from mfderiv I J f (Ψ y) a) : E) = a) := by
  have hw : h.localInverse (f w) = w := h.localInverse_left_inv h.localInverse_mem_target
  refine ⟨h.localInverse, h.localInverse.source, h.localInverse_open_source,
    h.localInverse_mem_source, hw, h.contMDiffOn_localInverse, fun y hy => ?_⟩
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hfy : f (h.localInverse y) = y := h.localInverse_right_inv hy
  have h' : IsLocalDiffeomorphAt J I ∞ h.localInverse y :=
    h.localInverse.isLocalDiffeomorphAt _ _ _ hy
  have hΨ : MDifferentiableAt J I h.localInverse y := h'.contMDiffAt.mdifferentiableAt hn
  have e₁ : f ∘ h.localInverse =ᶠ[𝓝 y] id :=
    eventuallyEq_of_mem (h.localInverse_open_source.mem_nhds hy)
      fun z hz => h.localInverse_right_inv hz
  have e₂ : f =ᶠ[𝓝 (h.localInverse y)] h'.localInverse := by
    have hr : h.localInverse ∘ h'.localInverse =ᶠ[𝓝 (h.localInverse y)] id :=
      h'.localInverse_eventuallyEq_right
    have hy' : h'.localInverse (h.localInverse y) = y :=
      h'.localInverse_left_inv h'.localInverse_mem_target
    have hm : ∀ᶠ z in 𝓝 (h.localInverse y), h'.localInverse z ∈ h.localInverse.source :=
      h'.continuousAt_localInverse.eventually_mem
        (h.localInverse_open_source.mem_nhds (hy'.symm ▸ hy))
    filter_upwards [hr, hm] with z hz hz'
    have h₁ := h.localInverse_right_inv hz'
    rwa [show h.localInverse (h'.localInverse z) = z from hz] at h₁
  have hf : MDifferentiableAt I J f (h.localInverse y) :=
    (h'.contMDiffAt_localInverse.congr_of_eventuallyEq e₂).mdifferentiableAt hn
  refine ⟨hfy, fun v => ?_, fun a => ?_⟩
  · have h₁ := mfderiv_comp y hf hΨ
    rw [e₁.mfderiv_eq, mfderiv_id] at h₁
    exact (DFunLike.congr_fun h₁ v).symm
  · have e₃ : h.localInverse ∘ f =ᶠ[𝓝 (h.localInverse y)] id := by
      have hm : h.localInverse y ∈ h.localInverse.target := h.localInverse.map_source hy
      exact eventuallyEq_of_mem (h.localInverse.open_target.mem_nhds hm)
        fun z hz => h.localInverse_left_inv hz
    have hΨ' : MDifferentiableAt J I h.localInverse (f (h.localInverse y)) := hfy.symm ▸ hΨ
    have h₁ := mfderiv_comp (h.localInverse y) hΨ' hf
    rw [e₃.mfderiv_eq, mfderiv_id] at h₁
    have h₂ := (DFunLike.congr_fun h₁ a).symm
    have h₃ : ∀ z : N, z = y → ∀ b : E',
        (mfderiv J I h.localInverse z b : E) = mfderiv J I h.localInverse y b := by
      rintro z rfl b
      rfl
    exact (h₃ _ hfy _).symm.trans h₂

theorem inverse_eq_of_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : E →L[ℝ] F} {B : F →L[ℝ] E}
    (h₁ : ∀ v, A (B v) = v) (h₂ : ∀ a, B (A a) = a) : A.inverse = B :=
  ContinuousLinearMap.inverse_eq (ContinuousLinearMap.ext h₁) (ContinuousLinearMap.ext h₂)

section Transport

variable {m a r : ℕ}

def conjFraming (C T : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)) (B : (Fin a → ℝ) →L[ℝ] (Fin a → ℝ))
    (G : ((Fin m → ℝ) × (Fin a → ℝ) × (Fin s → ℝ)) →L[ℝ]
      (Fin m → ℝ) × (Fin r → ℝ) × (Fin s → ℝ)) :
    ((Fin m → ℝ) × (Fin a → ℝ) × (Fin s → ℝ)) →L[ℝ] (Fin m → ℝ) × (Fin r → ℝ) × (Fin s → ℝ) :=
  (C.prodMap (ContinuousLinearMap.id ℝ _)).comp
    (G.comp (T.prodMap (B.prodMap (ContinuousLinearMap.id ℝ _))))

variable {C T : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} {B P Q : (Fin a → ℝ) →L[ℝ] (Fin a → ℝ)}
  {G : ((Fin m → ℝ) × (Fin a → ℝ) × (Fin s → ℝ)) →L[ℝ]
    (Fin m → ℝ) × (Fin r → ℝ) × (Fin s → ℝ)}

theorem conjFraming_apply (v : Fin m → ℝ) (b : Fin a → ℝ) (u : Fin s → ℝ) :
    conjFraming C T B G (v, b, u) = (C (G (T v, B b, u)).1, (G (T v, B b, u)).2) := rfl

theorem bijOn_conjFraming (hC : Bijective C) (hT : Bijective T)
    (hB : BijOn B {b | P b = b} {b | Q b = b}) (hG : BijOn G {p | Q p.2.1 = p.2.1} univ) :
    BijOn (conjFraming C T B G) {p | P p.2.1 = p.2.1} univ := by
  have h₁ : BijOn (Prod.map T (Prod.map B (id : (Fin s → ℝ) → _)))
      {p | P p.2.1 = p.2.1} {p | Q p.2.1 = p.2.1} := by
    refine ⟨fun p hp => hB.mapsTo hp, fun p hp q hq h => ?_, fun p hp => ?_⟩
    · simp only [Prod.ext_iff, Prod.map_fst, Prod.map_snd, id_eq] at h ⊢
      exact ⟨hT.1 h.1, hB.injOn hp hq h.2.1, h.2.2⟩
    · obtain ⟨v, hv⟩ := hT.2 p.1
      obtain ⟨b, hb, e⟩ := hB.surjOn hp
      exact ⟨(v, b, p.2.2), hb, Prod.ext hv (Prod.ext e rfl)⟩
  exact (hC.prodMap bijective_id).bijOn_univ.comp (hG.comp h₁)

theorem continuousOn_conjFraming {H X N : Type*} [TopologicalSpace H] [TopologicalSpace X]
    {I : ModelWithCorners ℝ (Fin m → ℝ) H} [TopologicalSpace N] [ChartedSpace H N]
    [IsManifold I ∞ N] {ζ : ProjectionBundle N}
    (F : StableFraming I ζ s) {S : Set X} {W : X → TangentBundle I N}
    {C : X → (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)} {B : X → (Fin ζ.amb → ℝ) →L[ℝ] (Fin ζ.amb → ℝ)}
    {b : X → Fin ζ.amb → ℝ} {u : X → Fin s → ℝ} (hW : ContinuousOn W S) (hC : ContinuousOn C S)
    (hB : ContinuousOn B S) (hb : ContinuousOn b S) (hu : ContinuousOn u S) :
    ContinuousOn (fun x => (C x (show (Fin m → ℝ) × (Fin ζ.rank → ℝ) × (Fin s → ℝ) from
        F.toFun (W x).proj ((W x).2, B x (b x), u x)).1,
      (show (Fin m → ℝ) × (Fin ζ.rank → ℝ) × (Fin s → ℝ) from
        F.toFun (W x).proj ((W x).2, B x (b x), u x)).2)) S := by
  have h := F.continuous.comp_continuousOn (hW.prodMk ((hB.clm_apply hb).prodMk hu))
  exact (hC.clm_apply (continuous_fst.comp_continuousOn h)).prodMk
    (continuous_snd.comp_continuousOn h)

end Transport

theorem bijective_liftDisc {A : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ]
    EuclideanSpace ℝ (Fin (k + 1))} (h : A.det ≠ 0) : Bijective (liftDisc n A) := by
  have h' : LinearMap.det (liftDisc n A).toLinearMap ≠ 0 :=
    fun c => h ((det_liftDisc A).symm.trans c)
  exact (LinearMap.equivOfDetNeZero _ h').bijective

def discPart (z : Target (k + 1) n) : EuclideanSpace ℝ (Fin (k + 1)) := z.1

theorem continuous_discPart : Continuous (discPart (k := k) (n := n)) :=
  continuous_subtype_val.comp continuous_fst

theorem norm_discPart_le (z : Target (k + 1) n) : ‖discPart z‖ ≤ 1 :=
  mem_closedBall_zero_iff.1 z.1.2

def frameA (z : Target (k + 1) n) : (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) :=
  liftDisc n (frameE (discPart z))

def frameB (z : Target (k + 1) n) : (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ) :=
  (flipAmbient k n).toContinuousLinearMap.comp
    ((frameA z).comp (flipAmbient k n).toContinuousLinearMap)

theorem bijective_frameA {z : Target (k + 1) n} (h : ¬IsDiscCorner (discPart z)) :
    Bijective (frameA z) :=
  bijective_liftDisc (det_frameE_pos (norm_discPart_le z) h).ne'

theorem bijective_frameB {z : Target (k + 1) n} (h : ¬IsDiscCorner (discPart z)) :
    Bijective (frameB z) :=
  (flipAmbient k n).bijective.comp ((bijective_frameA h).comp (flipAmbient k n).bijective)

theorem continuousOn_frameA {X : Type*} [TopologicalSpace X] {S : Set X}
    {z : X → Target (k + 1) n} (hz : ContinuousOn z S)
    (h : ∀ x ∈ S, ¬IsDiscCorner (discPart (z x))) : ContinuousOn (fun x => frameA (z x)) S :=
  continuous_liftDisc.comp_continuousOn (continuousOn_frameE.comp
    (continuous_discPart.comp_continuousOn hz) fun x hx => ⟨norm_discPart_le _, h x hx⟩)

theorem continuousOn_frameB {X : Type*} [TopologicalSpace X] {S : Set X}
    {z : X → Target (k + 1) n} (hz : ContinuousOn z S)
    (h : ∀ x ∈ S, ¬IsDiscCorner (discPart (z x))) : ContinuousOn (fun x => frameB (z x)) S :=
  continuousOn_const.clm_comp ((continuousOn_frameA hz h).clm_comp continuousOn_const)

theorem radialReflect_radialReflect {z : EuclideanSpace ℝ (Fin (k + 1))} (hz : ‖z‖ = 1)
    (ξ : EuclideanSpace ℝ (Fin (k + 1))) : radialReflect z (radialReflect z ξ) = ξ := by
  have h : inner ℝ z (radialReflect z ξ) = -inner ℝ z ξ := by
    rw [radialReflect, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hz]
    ring
  change radialReflect z ξ - (2 * inner ℝ z (radialReflect z ξ)) • z = ξ
  rw [h, radialReflect]
  module

theorem flipAmbient_appendStab (x : Fin (k + 1) → ℝ) (t : Fin n → ℝ) :
    flipAmbient k n (appendStab (k + 1) n (x, t)) =
      appendStab (k + 1) n
        (WithLp.ofLp (lastReflection k (WithLp.toLp 2 x)), t) := by
  change appendStab (k + 1) n (flipCoord k n ((appendStab (k + 1) n).symm
    (appendStab (k + 1) n (x, t)))) = _
  rw [(appendStab (k + 1) n).symm_apply_apply]
  refine congrArg (appendStab (k + 1) n) (Prod.ext ?_ rfl)
  exact (ofLp_lastReflection k (WithLp.toLp 2 x)).symm

theorem frameA_appendStab (z : Target (k + 1) n) (x : Fin (k + 1) → ℝ) (t : Fin n → ℝ) :
    frameA z (appendStab (k + 1) n (x, t)) =
      appendStab (k + 1) n (WithLp.ofLp (frameE (discPart z) (WithLp.toLp 2 x)), t) :=
  liftDisc_appendStab _ _ _

theorem frameB_faceReflection {z : Target (k + 1) n} {v : EuclideanSpace ℝ (Fin k)}
    (hz : discPart z = hemisphere v) (hn : ‖discPart z‖ = 1) (hl : 0 < discPart z (Fin.last k))
    (X : Fin (k + 1 + n) → ℝ) :
    frameB z (faceReflection n v X) = frameA z X := by
  obtain ⟨⟨x, t⟩, rfl⟩ := (appendStab (k + 1) n).surjective X
  set r : Fin (k + 1) → ℝ := x - (2 * ∑ i, WithLp.ofLp (hemisphere v) i * x i) •
    WithLp.ofLp (hemisphere v) with hr
  have h₁ : flipAmbient k n (faceReflection n v (appendStab (k + 1) n (x, t))) =
      appendStab (k + 1) n (r, t) := by
    change flipAmbient k n (flipAmbient k n (appendStab (k + 1) n
      (Prod.map (fun y => y - (2 : ℝ) • (∑ i, WithLp.ofLp (hemisphere v) i •
        ContinuousLinearMap.proj (R := ℝ) i) y • WithLp.ofLp (hemisphere v)) id
          ((appendStab (k + 1) n).symm (appendStab (k + 1) n (x, t)))))) = _
    rw [(appendStab (k + 1) n).symm_apply_apply]
    change flipAmbient k n (flipAmbient k n (appendStab (k + 1) n (_, t))) = _
    rw [flipAmbient_appendStab, flipAmbient_appendStab, WithLp.toLp_ofLp,
      Novikov.WallSurgery.Odd.lastReflection_lastReflection, WithLp.ofLp_toLp]
    refine congrArg (fun y => appendStab (k + 1) n (y, t)) ?_
    rw [hr, mul_smul]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
  have h₂ : WithLp.toLp 2 r = radialReflect (discPart z) (WithLp.toLp 2 x) := by
    rw [hz, radialReflect, hr, WithLp.toLp_sub, WithLp.toLp_smul, WithLp.toLp_ofLp,
      PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, mul_comm]
  change flipAmbient k n (frameA z (flipAmbient k n _)) = _
  rw [h₁, frameA_appendStab, flipAmbient_appendStab, frameA_appendStab, h₂,
    WithLp.toLp_ofLp, lastReflection_frameE hn hl, radialReflect_radialReflect hn]

theorem not_isDiscCorner_map {a b : StructureRep k n} (c : Cobordism a b)
    {w : c.data.2.manifold}
    (h : ∀ a₀ : BandDomain k n, sig a₀ = 0 → dep a₀ = 0 → c.data.2.collar.toFun a₀ ≠ w) :
    ¬IsDiscCorner (discPart (c.data.2.map w)) := by
  rintro ⟨h₁, h₂⟩
  have hu : (⟨discPart (c.data.2.map w), mem_sphere_zero_iff_norm.2 h₁⟩ :
      SmoothCobordism.HandleSphere (k + 1)) ∈ equatorBand k := by
    change |discPart (c.data.2.map w) (Fin.last k)| < Real.sin (Real.pi / 8)
    rw [h₂, abs_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hm : c.data.2.map w ∈ collarImage (k + 1) n (equatorBand k) :=
    ⟨_, hu, 1, ⟨by norm_num, le_rfl⟩, (one_smul ℝ (discPart (c.data.2.map w))).symm⟩
  have hr : w ∈ range c.data.2.collar.toFun := c.data.2.collar.range_toFun.symm ▸ hm
  obtain ⟨a₀, ha⟩ := hr
  have e : discPart (c.data.2.map w) = merPt (dirn a₀) (sig a₀) (dep a₀) := by
    rw [← ha, c.data.2.collar.map_toFun]
    exact collarPoint_fst a₀
  have hd : dep a₀ = 0 := by
    have h := h₁
    rw [e, norm_merPt (norm_dirn a₀) _ (by linarith [dep_lt a₀])] at h
    linarith
  refine h a₀ ?_ hd ha
  rw [e, merPt_last, hd, zero_div, sub_zero, one_mul] at h₂
  have hp := Real.pi_pos
  have h₃ := abs_lt.1 (abs_sig a₀)
  have h₄ := (Real.sin_eq_zero_iff_of_lt_of_lt (by nlinarith) (by nlinarith)).1 h₂
  nlinarith

end Novikov.WallSurgery.Tori
