module

public import Novikov.HomotopySphere.Collar
public import Novikov.HomotopySphere.Framed.Cobordant.GeneralPosition
public import Novikov.HomotopySphere.Framed.Cobordant.Tube
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.Framed

open SmoothCobordism (closedModel IsSmoothOpenEmbedding)

theorem continuous_halfLine_max :
    Continuous fun τ : ℝ => halfLine (max τ 0) (le_max_right _ _) :=
  ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun _ => continuous_id.max continuous_const)).subtype_mk _

theorem halfLine_max_coordinate (s : EuclideanHalfSpace 1) :
    halfLine (max (s.1 0) 0) (le_max_right _ _) = s := by
  have h : max (s.1 0) 0 = s.1 0 := max_eq_left s.2
  exact (Subtype.ext (congrArg timeCoordinate h)).trans (halfLine_coordinate s)

theorem continuous_height : Continuous fun s : EuclideanHalfSpace 1 => s.1 0 :=
  (PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val

instance : T2Space (EuclideanHalfSpace 1) :=
  inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})

theorem isCompact_height_le (R : ℝ) : IsCompact {s : EuclideanHalfSpace 1 | s.1 0 ≤ R} := by
  have h : {s : EuclideanHalfSpace 1 | s.1 0 ≤ R} =
      (fun τ : ℝ => halfLine (max τ 0) (le_max_right _ _)) '' Icc 0 R := by
    ext s
    constructor
    · exact fun hs => ⟨s.1 0, ⟨s.2, hs⟩, halfLine_max_coordinate s⟩
    · rintro ⟨τ, hτ, rfl⟩
      change max τ 0 ≤ R
      rw [max_eq_left hτ.1]
      exact hτ.2
  rw [h]
  exact isCompact_Icc.image continuous_halfLine_max

theorem exists_height_radius {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {U : Set (X × EuclideanHalfSpace 1)} (hU : IsOpen U) (h : ∀ x, (x, halfLine 0 le_rfl) ∈ U) :
    ∃ r > (0 : ℝ), ∀ x : X, ∀ s : EuclideanHalfSpace 1, s.1 0 ≤ r → (x, s) ∈ U := by
  have h₁ : (univ : Set X) ×ˢ ({halfLine 0 le_rfl} : Set (EuclideanHalfSpace 1)) ⊆ U := by
    rintro ⟨x, s⟩ ⟨-, rfl⟩
    exact h x
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hU h₁
  have h₃ : (fun τ : ℝ => halfLine (max τ 0) (le_max_right _ _)) ⁻¹' v ∈ 𝓝 (0 : ℝ) := by
    refine (hv.preimage continuous_halfLine_max).mem_nhds ?_
    have e : halfLine (max (0 : ℝ) 0) (le_max_right _ _) = halfLine 0 le_rfl :=
      Subtype.ext (congrArg timeCoordinate (max_self 0))
    rw [mem_preimage, e]
    exact h0v rfl
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h₃
  refine ⟨ε / 2, half_pos hε, fun x s hs => huv ⟨hu (mem_univ x), ?_⟩⟩
  have h₄ := hball (show s.1 0 ∈ ball (0 : ℝ) ε by
    rw [mem_ball_zero_iff, Real.norm_of_nonneg s.2]
    linarith)
  rwa [mem_preimage, halfLine_max_coordinate] at h₄

theorem mfderiv_height_injective (s : EuclideanHalfSpace 1)
    (v : TangentSpace (𝓡∂ 1) s)
    (h : mfderiv (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun t : EuclideanHalfSpace 1 => t.1 0) s v = 0) : v = 0 := by
  have hd : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (fun t : EuclideanHalfSpace 1 => t.1 0) s :=
    (contMDiff_halfLineCoordinate s).mdifferentiableAt (by simp)
  have hw : writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ, ℝ) s (fun t : EuclideanHalfSpace 1 => t.1 0) =
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ∘ ((𝓡∂ 1) ∘ (𝓡∂ 1).symm) := by
    funext w
    simp [writtenInExtChartAt, extChartAt, mfld_simps]
  have hmem : extChartAt (𝓡∂ 1) s s ∈ range (𝓡∂ 1) := by
    simp [extChartAt, mfld_simps]
  have heq : fderivWithin ℝ (writtenInExtChartAt (𝓡∂ 1) 𝓘(ℝ, ℝ) s
      (fun t : EuclideanHalfSpace 1 => t.1 0)) (range (𝓡∂ 1)) (extChartAt (𝓡∂ 1) s s) =
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) := by
    rw [hw]
    refine (fderivWithin_congr (f := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
      (fun w hw' => ?_) ?_).trans
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).fderivWithin
        ((𝓡∂ 1).uniqueDiffOn _ hmem))
    · exact congrArg (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ((𝓡∂ 1).right_inv hw')
    · exact congrArg (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) ((𝓡∂ 1).right_inv hmem)
  rw [hd.mfderiv, heq] at h
  have h0 : ∀ w : EuclideanSpace ℝ (Fin 1), w 0 = 0 → w = 0 := fun w hw0 => by
    ext i
    rw [Subsingleton.elim i 0]
    exact hw0
  exact h0 v h

section Extend

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {X W : Type*} [TopologicalSpace X]
  [ChartedSpace H X] [TopologicalSpace W] [ChartedSpace H' W] {c : X → W}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem contMDiffAt_extend (hc : IsSmoothOpenEmbedding I J c) {ψ : X → V}
    (hψ : ContMDiff I 𝓘(ℝ, V) ∞ ψ) (p : X) :
    ContMDiffAt J 𝓘(ℝ, V) ∞ (extend c ψ 0) (c p) := by
  have h := hc.isLocalDiffeomorph p
  have hinv : h.localInverse (c p) = p := h.localInverse_left_inv h.localInverse_mem_target
  have h1 : ContMDiffAt J 𝓘(ℝ, V) ∞ (ψ ∘ h.localInverse) (c p) :=
    (hψ _).comp (c p) h.contMDiffAt_localInverse
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [h.localInverse_open_source.mem_nhds h.localInverse_mem_source] with w hw
  have h2 : c (h.localInverse w) = w := h.localInverse_right_inv hw
  conv_lhs => rw [← h2]
  exact hc.isOpenEmbedding.injective.extend_apply ψ 0 _

theorem eventually_mfderiv_injective (hc : IsSmoothOpenEmbedding I J c) {ψ : X → V}
    (hψ : ContMDiff I 𝓘(ℝ, V) ∞ ψ)
    (hinj : ∀ x (v : TangentSpace I x), mfderiv I 𝓘(ℝ, V) ψ x v = 0 → v = 0) (p : X)
    {f : W → V} (hf : f =ᶠ[𝓝 (c p)] extend c ψ 0) (v : TangentSpace J (c p))
    (hv : mfderiv J 𝓘(ℝ, V) f (c p) v = 0) : v = 0 := by
  have h := hc.isLocalDiffeomorph p
  have hinv : h.localInverse (c p) = p := h.localInverse_left_inv h.localInverse_mem_target
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have heq : f =ᶠ[𝓝 (c p)] ψ ∘ h.localInverse := by
    refine hf.trans ?_
    filter_upwards [h.localInverse_open_source.mem_nhds h.localInverse_mem_source] with w hw
    have h2 : c (h.localInverse w) = w := h.localInverse_right_inv hw
    conv_lhs => rw [← h2]
    exact hc.isOpenEmbedding.injective.extend_apply ψ 0 _
  have hd : MDifferentiableAt J I h.localInverse (c p) :=
    h.contMDiffAt_localInverse.mdifferentiableAt h1
  have hcomp := mfderiv_comp (I' := I) (c p) ((hψ _).mdifferentiableAt h1) hd
  rw [heq.mfderiv_eq, hcomp] at hv
  have h3 : mfderiv J I h.localInverse (c p) v = 0 := hinj _ _ hv
  have hcd : MDifferentiableAt I J c (h.localInverse (c p)) := by
    exact (hc.isLocalDiffeomorph.contMDiff _).mdifferentiableAt h1
  have h4 : c ∘ h.localInverse =ᶠ[𝓝 (c p)] id := h.localInverse_eventuallyEq_right
  have h5 := mfderiv_comp (I' := I) (c p) hcd hd
  rw [h4.mfderiv_eq, mfderiv_id] at h5
  have h6 := DFunLike.congr_fun h5 v
  change v = mfderiv I J c (h.localInverse (c p)) (mfderiv J I h.localInverse (c p) v) at h6
  rw [h3, map_zero] at h6
  exact h6

theorem contMDiff_extend [T2Space W] (hc : IsSmoothOpenEmbedding I J c) {ψ : X → V}
    (hψ : ContMDiff I 𝓘(ℝ, V) ∞ ψ) {K : Set X} (hK : IsCompact K) (h0 : ∀ x ∉ K, ψ x = 0) :
    ContMDiff J 𝓘(ℝ, V) ∞ (extend c ψ 0) := by
  intro w
  by_cases hw : w ∈ range c
  · obtain ⟨p, rfl⟩ := hw
    exact contMDiffAt_extend hc hψ p
  · have hcl : IsClosed (c '' K) := (hK.image hc.isOpenEmbedding.continuous).isClosed
    have h1 : extend c ψ 0 =ᶠ[𝓝 w] fun _ => 0 := by
      filter_upwards [hcl.isOpen_compl.mem_nhds fun h => hw (image_subset_range _ _ h)] with y hy
      by_cases hr : y ∈ range c
      · obtain ⟨x, rfl⟩ := hr
        rw [hc.isOpenEmbedding.injective.extend_apply]
        exact h0 x fun hx => hy (mem_image_of_mem _ hx)
      · exact extend_apply' _ _ _ hr
    exact contMDiffAt_const.congr_of_eventuallyEq h1

end Extend

def collarCutoff (δ s : ℝ) : ℝ := Real.smoothTransition ((3 * δ - s) / δ)

def bumpCutoff (δ s : ℝ) : ℝ := Real.smoothTransition ((2 * δ - s) / δ)

theorem contDiff_collarCutoff (δ : ℝ) : ContDiff ℝ ∞ (collarCutoff δ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ)

theorem contDiff_bumpCutoff (δ : ℝ) : ContDiff ℝ ∞ (bumpCutoff δ) :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const δ)

theorem collarCutoff_of_le {δ s : ℝ} (hδ : 0 < δ) (h : s ≤ 2 * δ) : collarCutoff δ s = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδ]; linarith)

theorem collarCutoff_of_ge {δ s : ℝ} (hδ : 0 < δ) (h : 3 * δ ≤ s) : collarCutoff δ s = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)

theorem bumpCutoff_of_le {δ s : ℝ} (hδ : 0 < δ) (h : s ≤ δ) : bumpCutoff δ s = 1 :=
  Real.smoothTransition.one_of_one_le (by rw [le_div_iff₀ hδ]; linarith)

theorem bumpCutoff_of_ge {δ s : ℝ} (hδ : 0 < δ) (h : 2 * δ ≤ s) : bumpCutoff δ s = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)

def cubeCenter (N : ℕ) : Fin N → ℝ := fun _ => 1 / 2

theorem cubeCenter_mem (N : ℕ) : cubeCenter N ∈ cubeInterior N :=
  fun _ _ => by
    constructor <;> norm_num [cubeCenter]

theorem convex_cubeInterior (N : ℕ) : Convex ℝ (cubeInterior N) :=
  convex_pi fun _ _ => convex_Ioo 0 1

section Closed

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (Fin n → ℝ) M] [IsManifold (closedModel n) ∞ M]

theorem exists_whitney {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (X : Type*)
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace H X] [IsManifold I ∞ X] :
    ∃ (L : ℕ) (h : X → Fin L → ℝ), ContMDiff I 𝓘(ℝ, Fin L → ℝ) ∞ h ∧ Injective h ∧
      ∀ x (v : TangentSpace I x), mfderiv I 𝓘(ℝ, Fin L → ℝ) h x v = 0 → v = 0 := by
  obtain ⟨L, e, he, hce, hd⟩ := exists_embedding_euclidean_of_compact (I := I) (M := X)
  let T : EuclideanSpace ℝ (Fin L) ≃L[ℝ] (Fin L → ℝ) := EuclideanSpace.equiv (Fin L) ℝ
  refine ⟨L, T ∘ e, T.contDiff.contMDiff.comp he, T.injective.comp hce.injective, fun x v hv => ?_⟩
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hT : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) 𝓘(ℝ, Fin L → ℝ) T (e x) :=
    T.differentiableAt.mdifferentiableAt
  rw [mfderiv_comp x hT ((he x).mdifferentiableAt h1), mfderiv_eq_fderiv, T.fderiv] at hv
  refine hd x ?_
  refine (T.injective (hv.trans (map_zero T).symm)).trans (map_zero _).symm

theorem exists_cube_embedding (q : ℕ) (hq : 2 * n + 1 ≤ q) :
    ∃ j : M → Fin q → ℝ, ContMDiff (closedModel n) 𝓘(ℝ, Fin q → ℝ) ∞ j ∧ Injective j ∧
      (∀ x (v : TangentSpace (closedModel n) x),
        mfderiv (closedModel n) 𝓘(ℝ, Fin q → ℝ) j x v = 0 → v = 0) ∧
      ∀ x, j x ∈ cubeInterior q := by
  obtain ⟨L, h, hs, hinj, hd⟩ := exists_whitney (closedModel n) M
  obtain ⟨R, hR0, hR⟩ := (isCompact_range hs.continuous).isBounded.exists_pos_norm_le
  obtain ⟨A, hA, hAinj, hAd⟩ := exists_perturbation (I := closedModel n) (F := Fin q → ℝ)
    (f := fun _ : M => cubeCenter q) (g := h) contMDiff_const hs (fun x y hxy _ => hinj hxy)
    (fun x v _ hv => hd x v hv) (by simpa using hq) (ε := (4 * R)⁻¹) (by positivity)
  refine ⟨fun x => cubeCenter q + A (h x),
    fun x => contMDiffAt_const.add ((A.contMDiff.comp hs) x), hAinj, hAd, fun x i _ => ?_⟩
  have h1 : ‖A (h x)‖ ≤ 1 / 4 := by
    refine (A.le_opNorm _).trans ?_
    refine (mul_le_mul hA.le (hR _ (mem_range_self x)) (norm_nonneg _) (by positivity)).trans_eq ?_
    field_simp
  have h2 := abs_le.1 ((norm_le_pi_norm (A (h x)) i).trans h1)
  change 1 / 2 + A (h x) i ∈ Ioo (0 : ℝ) 1
  constructor <;> linarith [h2.1, h2.2]

end Closed

theorem mfderiv_halfLine_prod_injective {n N : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin n → ℝ) X] [IsManifold (closedModel n) ∞ X] {j : X → Fin N → ℝ}
    (hjs : ContMDiff (closedModel n) 𝓘(ℝ, Fin N → ℝ) ∞ j)
    (hji : ∀ x (v : TangentSpace (closedModel n) x),
      mfderiv (closedModel n) 𝓘(ℝ, Fin N → ℝ) j x v = 0 → v = 0)
    {P : X × EuclideanHalfSpace 1 → (Fin N → ℝ) × ℝ}
    (hPs : ContMDiff ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) ∞ P)
    (hP1 : ∀ p, (P p).1 = j p.1) {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hP2 : ∀ p, φ (P p).2 = p.2.1 0) (p : X × EuclideanHalfSpace 1)
    (v : TangentSpace ((closedModel n).prod (𝓡∂ 1)) p)
    (hv : mfderiv ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) P p v = 0) : v = 0 := by
  have h1inf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨x, s⟩ := p
  have dP : MDifferentiableAt ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) P (x, s) :=
    (hPs _).mdifferentiableAt h1inf
  have hcomp : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      (Λ : (Fin N → ℝ) × ℝ → G), Differentiable ℝ Λ →
      mfderiv ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, G) (Λ ∘ P) (x, s) v = 0 := by
    intro G _ _ Λ hΛ
    have h := mfderiv_comp (I' := 𝓘(ℝ, (Fin N → ℝ) × ℝ)) (x, s)
      (hΛ (P (x, s))).mdifferentiableAt dP
    refine (DFunLike.congr_fun h v).trans ?_
    exact (congrArg (mfderiv 𝓘(ℝ, (Fin N → ℝ) × ℝ) 𝓘(ℝ, G) Λ (P (x, s))) hv).trans (map_zero _)
  have k1 : mfderiv ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, Fin N → ℝ) (j ∘ Prod.fst) (x, s) v = 0 := by
    have h := hcomp Prod.fst differentiable_fst
    rwa [show Prod.fst ∘ P = j ∘ Prod.fst from funext hP1] at h
  have k2 : mfderiv ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ)
      ((fun t : EuclideanHalfSpace 1 => t.1 0) ∘ Prod.snd) (x, s) v = 0 := by
    have h := hcomp (φ ∘ Prod.snd) ((hφ.differentiable h1inf).comp differentiable_snd)
    rwa [show (φ ∘ Prod.snd) ∘ P = (fun t : EuclideanHalfSpace 1 => t.1 0) ∘ Prod.snd from
      funext hP2] at h
  have e1 := mfderiv_comp (I' := closedModel n) (x, s) ((hjs _).mdifferentiableAt h1inf)
    (mdifferentiableAt_fst (I := closedModel n) (I' := 𝓡∂ 1) (x := (x, s)))
  have e2 := mfderiv_comp (I' := 𝓡∂ 1) (x, s)
    ((contMDiff_halfLineCoordinate _).mdifferentiableAt h1inf)
    (mdifferentiableAt_snd (I := closedModel n) (I' := 𝓡∂ 1) (x := (x, s)))
  rw [mfderiv_fst] at e1
  rw [mfderiv_snd] at e2
  have l1 := hji x v.1 ((DFunLike.congr_fun e1 v).symm.trans k1)
  have l2 := mfderiv_height_injective s v.2 ((DFunLike.congr_fun e2 v).symm.trans k2)
  exact Prod.ext l1 l2

structure CollaredEmbedding (n N : ℕ) {M₀ M₁ W : Type*} [TopologicalSpace M₀]
    [ChartedSpace (Fin n → ℝ) M₀] [TopologicalSpace M₁] [ChartedSpace (Fin n → ℝ) M₁]
    [TopologicalSpace W] [ChartedSpace (ManifoldHalfSpace (n + 1)) W] (i₀ : M₀ → W)
    (i₁ : M₁ → W) (j₀ : M₀ → Fin N → ℝ) where
  collar₀ : M₀ × EuclideanHalfSpace 1 → W
  collar₁ : M₁ × EuclideanHalfSpace 1 → W
  isSmooth₀ : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) collar₀
  isSmooth₁ : IsSmoothOpenEmbedding ((closedModel n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) collar₁
  collar₀_zero : ∀ x, collar₀ (x, halfLine 0 le_rfl) = i₀ x
  collar₁_zero : ∀ x, collar₁ (x, halfLine 0 le_rfl) = i₁ x
  embed : W → (Fin N → ℝ) × ℝ
  contMDiff_embed : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) ∞ embed
  injective_embed : Injective embed
  immersion : ∀ w (v : TangentSpace (manifoldModel (n + 1)) w),
    mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) embed w v = 0 → v = 0
  j₁ : M₁ → Fin N → ℝ
  contMDiff_j₁ : ContMDiff (closedModel n) 𝓘(ℝ, Fin N → ℝ) ∞ j₁
  injective_j₁ : Injective j₁
  immersion_j₁ : ∀ x (v : TangentSpace (closedModel n) x),
    mfderiv (closedModel n) 𝓘(ℝ, Fin N → ℝ) j₁ x v = 0 → v = 0
  j₁_mem : ∀ x, j₁ x ∈ cubeInterior N
  δ : ℝ
  δ_pos : 0 < δ
  δ_lt : δ < 1 / 4
  embed_collar₀ : ∀ x (s : EuclideanHalfSpace 1), s.1 0 ≤ δ → embed (collar₀ (x, s)) = (j₀ x, s.1 0)
  embed_collar₁ : ∀ x (s : EuclideanHalfSpace 1), s.1 0 ≤ δ →
    embed (collar₁ (x, s)) = (j₁ x, 1 - s.1 0)
  mem_cube : ∀ w, (embed w).1 ∈ cubeInterior N
  snd_mem : ∀ w, (embed w).2 ∈ Icc (0 : ℝ) 1
  mem_range_of_snd_eq_zero : ∀ w, (embed w).2 = 0 → w ∈ range i₀
  mem_range_of_snd_eq_one : ∀ w, (embed w).2 = 1 → w ∈ range i₁

theorem exists_collaredEmbedding {n N : ℕ} (hN : N = 2 * n + 2) {M₀ M₁ W : Type*}
    [TopologicalSpace M₀] [T2Space M₀] [CompactSpace M₀] [Nonempty M₀]
    [ChartedSpace (Fin n → ℝ) M₀] [IsManifold (closedModel n) ∞ M₀]
    [TopologicalSpace M₁] [T2Space M₁] [CompactSpace M₁] [Nonempty M₁]
    [ChartedSpace (Fin n → ℝ) M₁] [IsManifold (closedModel n) ∞ M₁]
    [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace (ManifoldHalfSpace (n + 1)) W] [IsManifold (manifoldModel (n + 1)) ∞ W]
    {i₀ : M₀ → W} {i₁ : M₁ → W}
    (hi₀ : Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ i₀)
    (hi₁ : Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ i₁)
    (hb₀ : range i₀ ⊆ (manifoldModel (n + 1)).boundary W)
    (hb₁ : range i₁ ⊆ (manifoldModel (n + 1)).boundary W)
    (hd : Disjoint (range i₀) (range i₁)) {j₀ : M₀ → Fin N → ℝ}
    (hj : ContMDiff (closedModel n) 𝓘(ℝ, Fin N → ℝ) ∞ j₀) (hjinj : Injective j₀)
    (hjd : ∀ x (v : TangentSpace (closedModel n) x),
      mfderiv (closedModel n) 𝓘(ℝ, Fin N → ℝ) j₀ x v = 0 → v = 0)
    (hjc : ∀ x, j₀ x ∈ cubeInterior N) : Nonempty (CollaredEmbedding n N i₀ i₁ j₀) := by
  obtain ⟨c₀, hc₀, hc₀0⟩ := exists_collar hi₀ hb₀
  obtain ⟨c₁, hc₁, hc₁0⟩ := exists_collar hi₁ hb₁
  obtain ⟨j₁, hj₁, hj₁inj, hj₁d, hj₁c⟩ :=
    exists_cube_embedding (n := n) (M := M₁) N (by omega)
  have hci₀ := hc₀.isOpenEmbedding.continuous
  have hci₁ := hc₁.isOpenEmbedding.continuous
  obtain ⟨r₀, hr₀, h₀⟩ := exists_height_radius (U := c₀ ⁻¹' (range i₁)ᶜ)
    ((isCompact_range hi₁.isEmbedding.continuous).isClosed.isOpen_compl.preimage hci₀)
    fun x => by
      rw [mem_preimage, hc₀0]
      exact disjoint_left.1 hd (mem_range_self x)
  set C₀ : Set W := c₀ '' (univ ×ˢ {s | s.1 0 ≤ r₀}) with hC₀
  have hC₀c : IsCompact C₀ := (isCompact_univ.prod (isCompact_height_le r₀)).image hci₀
  obtain ⟨r₁, hr₁, h₁⟩ := exists_height_radius (U := c₁ ⁻¹' C₀ᶜ)
    (hC₀c.isClosed.isOpen_compl.preimage hci₁) fun x => by
      rw [mem_preimage, hc₁0]
      rintro ⟨⟨y, s⟩, ⟨-, hs⟩, h⟩
      exact h₀ y s hs (h ▸ mem_range_self x)
  set δ : ℝ := min (min r₀ r₁ / 4) (1 / 8) with hδdef
  have hδ : 0 < δ := lt_min (div_pos (lt_min hr₀ hr₁) (by norm_num)) (by norm_num)
  have hδ8 : δ ≤ 1 / 8 := min_le_right _ _
  have hδr₀ : 3 * δ ≤ r₀ := by
    have h1 : δ ≤ min r₀ r₁ / 4 := min_le_left _ _
    have h2 := min_le_left r₀ r₁
    linarith
  have hδr₁ : 3 * δ ≤ r₁ := by
    have h1 : δ ≤ min r₀ r₁ / 4 := min_le_left _ _
    have h2 := min_le_right r₀ r₁
    linarith
  have hsep : ∀ x y (s t : EuclideanHalfSpace 1), s.1 0 ≤ 3 * δ → t.1 0 ≤ 3 * δ →
      c₀ (x, s) ≠ c₁ (y, t) := fun x y s t hs ht h =>
    h₁ y t (ht.trans hδr₁) ⟨(x, s), ⟨mem_univ _, hs.trans hδr₀⟩, h⟩
  set m : (Fin N → ℝ) × ℝ := (cubeCenter N, 1 / 2) with hm
  set P₀ : M₀ × EuclideanHalfSpace 1 → (Fin N → ℝ) × ℝ := fun p => (j₀ p.1, p.2.1 0) with hP₀
  set P₁ : M₁ × EuclideanHalfSpace 1 → (Fin N → ℝ) × ℝ := fun p => (j₁ p.1, 1 - p.2.1 0) with hP₁
  have hheight₀ : ContMDiff ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : M₀ × EuclideanHalfSpace 1 => p.2.1 0) :=
    contMDiff_halfLineCoordinate.comp contMDiff_snd
  have hheight₁ : ContMDiff ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : M₁ × EuclideanHalfSpace 1 => p.2.1 0) :=
    contMDiff_halfLineCoordinate.comp contMDiff_snd
  have hP₀s : ContMDiff ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) ∞ P₀ :=
    (hj.comp contMDiff_fst).prodMk_space hheight₀
  have hP₁s : ContMDiff ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) ∞ P₁ :=
    (hj₁.comp contMDiff_fst).prodMk_space
      ((contDiff_const.sub contDiff_id : ContDiff ℝ ∞ fun t : ℝ => 1 - t).contMDiff.comp
        hheight₁)
  set ψ₀ : M₀ × EuclideanHalfSpace 1 → (Fin N → ℝ) × ℝ :=
    fun p => collarCutoff δ (p.2.1 0) • (P₀ p - m) with hψ₀
  set ψ₁ : M₁ × EuclideanHalfSpace 1 → (Fin N → ℝ) × ℝ :=
    fun p => collarCutoff δ (p.2.1 0) • (P₁ p - m) with hψ₁
  have hψ₀s : ContMDiff ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) ∞ ψ₀ :=
    ((contDiff_collarCutoff δ).contMDiff.comp hheight₀).smul
      fun p => (hP₀s p).sub contMDiffAt_const
  have hψ₁s : ContMDiff ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) ∞ ψ₁ :=
    ((contDiff_collarCutoff δ).contMDiff.comp hheight₁).smul
      fun p => (hP₁s p).sub contMDiffAt_const
  set f : W → (Fin N → ℝ) × ℝ := fun w => m + extend c₀ ψ₀ 0 w + extend c₁ ψ₁ 0 w with hf
  have hfs : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) ∞ f := by
    have h2 : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) ∞ (extend c₀ ψ₀ 0) := by
      refine contMDiff_extend hc₀ hψ₀s (K := univ ×ˢ {s | s.1 0 ≤ 3 * δ})
        (isCompact_univ.prod (isCompact_height_le _)) fun p hp => ?_
      have : 3 * δ ≤ p.2.1 0 := (not_le.1 fun h => hp ⟨mem_univ _, h⟩).le
      simp only [hψ₀, collarCutoff_of_ge hδ this, zero_smul]
    have h3 : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) ∞ (extend c₁ ψ₁ 0) := by
      refine contMDiff_extend hc₁ hψ₁s (K := univ ×ˢ {s | s.1 0 ≤ 3 * δ})
        (isCompact_univ.prod (isCompact_height_le _)) fun p hp => ?_
      have : 3 * δ ≤ p.2.1 0 := (not_le.1 fun h => hp ⟨mem_univ _, h⟩).le
      simp only [hψ₁, collarCutoff_of_ge hδ this, zero_smul]
    exact fun w => (contMDiffAt_const.add (h2 w)).add (h3 w)
  have hinj₀ : Injective c₀ := hc₀.isOpenEmbedding.injective
  have hinj₁ : Injective c₁ := hc₁.isOpenEmbedding.injective
  have hzero₁ : ∀ x (s : EuclideanHalfSpace 1), s.1 0 ≤ 3 * δ → extend c₁ ψ₁ 0 (c₀ (x, s)) = 0 := by
    intro x s hs
    by_cases h : c₀ (x, s) ∈ range c₁
    · obtain ⟨⟨y, t⟩, h⟩ := h
      rw [← h, hinj₁.extend_apply]
      have : 3 * δ ≤ t.1 0 := (not_le.1 fun ht => hsep x y s t hs ht h.symm).le
      simp only [hψ₁, collarCutoff_of_ge hδ this, zero_smul]
    · exact extend_apply' _ _ _ h
  have hzero₀ : ∀ y (t : EuclideanHalfSpace 1), t.1 0 ≤ 3 * δ → extend c₀ ψ₀ 0 (c₁ (y, t)) = 0 := by
    intro y t ht
    by_cases h : c₁ (y, t) ∈ range c₀
    · obtain ⟨⟨x, s⟩, h⟩ := h
      rw [← h, hinj₀.extend_apply]
      have : 3 * δ ≤ s.1 0 := (not_le.1 fun hs => hsep x y s t hs ht h).le
      simp only [hψ₀, collarCutoff_of_ge hδ this, zero_smul]
    · exact extend_apply' _ _ _ h
  have hf₀ : ∀ x (s : EuclideanHalfSpace 1), s.1 0 ≤ 2 * δ → f (c₀ (x, s)) = P₀ (x, s) := by
    intro x s hs
    simp only [hf]
    rw [hinj₀.extend_apply, hzero₁ x s (by linarith), add_zero]
    simp only [hψ₀, collarCutoff_of_le hδ hs, one_smul]
    abel
  have hf₁ : ∀ x (s : EuclideanHalfSpace 1), s.1 0 ≤ 2 * δ → f (c₁ (x, s)) = P₁ (x, s) := by
    intro x s hs
    simp only [hf]
    rw [hinj₁.extend_apply, hzero₀ x s (by linarith), add_zero]
    simp only [hψ₁, collarCutoff_of_le hδ hs, one_smul]
    abel
  set χ₀ : M₀ × EuclideanHalfSpace 1 → ℝ := fun p => bumpCutoff δ (p.2.1 0) with hχ₀
  set χ₁ : M₁ × EuclideanHalfSpace 1 → ℝ := fun p => bumpCutoff δ (p.2.1 0) with hχ₁
  set χ : W → ℝ := fun w => 1 - extend c₀ χ₀ 0 w - extend c₁ χ₁ 0 w with hχ
  have hχs : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞ χ := by
    have h2 : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞ (extend c₀ χ₀ 0) := by
      refine contMDiff_extend hc₀ ((contDiff_bumpCutoff δ).contMDiff.comp hheight₀)
        (K := univ ×ˢ {s | s.1 0 ≤ 2 * δ})
        (isCompact_univ.prod (isCompact_height_le _)) fun p hp => ?_
      exact bumpCutoff_of_ge hδ (not_le.1 fun h => hp ⟨mem_univ _, h⟩).le
    have h3 : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) ∞ (extend c₁ χ₁ 0) := by
      refine contMDiff_extend hc₁ ((contDiff_bumpCutoff δ).contMDiff.comp hheight₁)
        (K := univ ×ˢ {s | s.1 0 ≤ 2 * δ})
        (isCompact_univ.prod (isCompact_height_le _)) fun p hp => ?_
      exact bumpCutoff_of_ge hδ (not_le.1 fun h => hp ⟨mem_univ _, h⟩).le
    exact fun w => (contMDiffAt_const.sub (h2 w)).sub (h3 w)
  obtain ⟨L, h, hs, hinj, hhd⟩ := exists_whitney (manifoldModel (n + 1)) W
  set g : W → Fin (L + 1) → ℝ := fun w => Fin.cons (α := fun _ => ℝ) (χ w) (χ w • h w) with hg
  have hgs : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, Fin (L + 1) → ℝ) ∞ g := by
    refine contMDiff_pi_module_iff.2 fun i => ?_
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [hg, Fin.cons_zero] using hχs
    · simp only [hg, Fin.cons_succ, Pi.smul_apply]
      exact hχs.smul (contMDiff_pi_module_iff.1 hs j)
  have hχ0 : ∀ w, χ w = 0 →
      (∃ x s, s.1 0 < 2 * δ ∧ c₀ (x, s) = w) ∨ (∃ x s, s.1 0 < 2 * δ ∧ c₁ (x, s) = w) := by
    intro w hw
    by_contra hc
    rw [not_or] at hc
    have h2 : extend c₀ χ₀ 0 w = 0 := by
      by_cases h : w ∈ range c₀
      · obtain ⟨⟨x, s⟩, rfl⟩ := h
        rw [hinj₀.extend_apply]
        exact bumpCutoff_of_ge hδ (not_lt.1 fun hlt => hc.1 ⟨x, s, hlt, rfl⟩)
      · exact extend_apply' _ _ _ h
    have h3 : extend c₁ χ₁ 0 w = 0 := by
      by_cases h : w ∈ range c₁
      · obtain ⟨⟨x, s⟩, rfl⟩ := h
        rw [hinj₁.extend_apply]
        exact bumpCutoff_of_ge hδ (not_lt.1 fun hlt => hc.2 ⟨x, s, hlt, rfl⟩)
      · exact extend_apply' _ _ _ h
    simp only [hχ, h2, h3, sub_zero] at hw
    exact one_ne_zero hw
  have hsepg : ∀ x y, g x = g y → f x = f y → x = y := by
    intro x y hgxy hfxy
    have h0 : χ x = χ y := by simpa only [hg, Fin.cons_zero] using congrFun hgxy 0
    by_cases hx : χ x = 0
    · rcases hχ0 x hx with ⟨a, s, hsl, rfl⟩ | ⟨a, s, hsl, rfl⟩ <;>
        rcases hχ0 y (h0 ▸ hx) with ⟨b, t, htl, rfl⟩ | ⟨b, t, htl, rfl⟩
      · rw [hf₀ a s hsl.le, hf₀ b t htl.le] at hfxy
        obtain ⟨h1, h2⟩ := Prod.mk.inj hfxy
        have ha : a = b := hjinj h1
        have h3 : s.1 0 = t.1 0 := h2
        have hs : s = t := by
          rw [← halfLine_coordinate s, ← halfLine_coordinate t]
          exact Subtype.ext (congrArg timeCoordinate h3)
        rw [ha, hs]
      · rw [hf₀ a s hsl.le, hf₁ b t htl.le] at hfxy
        have h2 : s.1 0 = 1 - t.1 0 := (Prod.mk.inj hfxy).2
        linarith
      · rw [hf₁ a s hsl.le, hf₀ b t htl.le] at hfxy
        have h2 : 1 - s.1 0 = t.1 0 := (Prod.mk.inj hfxy).2
        linarith
      · rw [hf₁ a s hsl.le, hf₁ b t htl.le] at hfxy
        obtain ⟨h1, h2⟩ := Prod.mk.inj hfxy
        have ha : a = b := hj₁inj h1
        have h2' : 1 - s.1 0 = 1 - t.1 0 := h2
        have h3 : s.1 0 = t.1 0 := by linarith
        have hs : s = t := by
          rw [← halfLine_coordinate s, ← halfLine_coordinate t]
          exact Subtype.ext (congrArg timeCoordinate h3)
        rw [ha, hs]
    · refine hinj (funext fun i => ?_)
      have h2 := congrFun hgxy i.succ
      simp only [hg, Fin.cons_succ, Pi.smul_apply, smul_eq_mul, ← h0] at h2
      exact mul_left_cancel₀ hx h2
  have h1inf : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have himmP₀ : ∀ p (v : TangentSpace ((closedModel n).prod (𝓡∂ 1)) p),
      mfderiv ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) P₀ p v = 0 → v = 0 :=
    mfderiv_halfLine_prod_injective hj hjd hP₀s (fun _ => rfl) (φ := id) contDiff_id fun _ => rfl
  have himmP₁ : ∀ p (v : TangentSpace ((closedModel n).prod (𝓡∂ 1)) p),
      mfderiv ((closedModel n).prod (𝓡∂ 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) P₁ p v = 0 → v = 0 :=
    mfderiv_halfLine_prod_injective hj₁ hj₁d hP₁s (fun _ => rfl) (φ := fun t => 1 - t)
      (contDiff_const.sub contDiff_id) fun _ => sub_sub_cancel _ _
  have himm : ∀ w (v : TangentSpace (manifoldModel (n + 1)) w),
      mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) f w v = 0 →
      mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, Fin (L + 1) → ℝ) g w v = 0 → v = 0 := by
    intro w v hfv hgv
    by_cases hw : χ w = 0
    · rcases hχ0 w hw with ⟨a, s, hsl, rfl⟩ | ⟨a, s, hsl, rfl⟩
      · refine eventually_mfderiv_injective hc₀ hP₀s himmP₀ (a, s) ?_ v hfv
        have hopen : c₀ '' {p | p.2.1 0 < 2 * δ} ∈ 𝓝 (c₀ (a, s)) :=
          (hc₀.isOpenEmbedding.isOpenMap _ (isOpen_lt (continuous_height.comp continuous_snd)
            continuous_const)).mem_nhds ⟨(a, s), hsl, rfl⟩
        filter_upwards [hopen] with y hy
        obtain ⟨⟨b, t⟩, ht, rfl⟩ := hy
        rw [hinj₀.extend_apply]
        exact hf₀ b t (le_of_lt ht)
      · refine eventually_mfderiv_injective hc₁ hP₁s himmP₁ (a, s) ?_ v hfv
        have hopen : c₁ '' {p | p.2.1 0 < 2 * δ} ∈ 𝓝 (c₁ (a, s)) :=
          (hc₁.isOpenEmbedding.isOpenMap _ (isOpen_lt (continuous_height.comp continuous_snd)
            continuous_const)).mem_nhds ⟨(a, s), hsl, rfl⟩
        filter_upwards [hopen] with y hy
        obtain ⟨⟨b, t⟩, ht, rfl⟩ := hy
        rw [hinj₁.extend_apply]
        exact hf₁ b t (le_of_lt ht)
    · have hgd : MDifferentiableAt (manifoldModel (n + 1)) 𝓘(ℝ, Fin (L + 1) → ℝ) g w :=
        (hgs w).mdifferentiableAt h1inf
      have hproj : ∀ i : Fin (L + 1), mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, ℝ)
          (fun y => g y i) w v = 0 := by
        intro i
        have hp := mfderiv_comp (I' := 𝓘(ℝ, Fin (L + 1) → ℝ)) w
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (L + 1) => ℝ)
            i).differentiableAt.mdifferentiableAt hgd
        rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hp
        refine (DFunLike.congr_fun hp v).trans ?_
        exact congrArg (fun u => (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (L + 1) => ℝ) i) u) hgv
      have hχv : mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) χ w v = 0 := by
        have e : (fun y => g y 0) = χ := funext fun y => rfl
        rw [← e]
        exact hproj 0
      have hhv : mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, Fin L → ℝ) h w v = 0 := by
        have hhd' : MDifferentiableAt (manifoldModel (n + 1)) 𝓘(ℝ, Fin L → ℝ) h w :=
          (hs w).mdifferentiableAt h1inf
        refine funext fun j => ?_
        have hp := mfderiv_comp (I' := 𝓘(ℝ, Fin L → ℝ)) w
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin L => ℝ)
            j).differentiableAt.mdifferentiableAt hhd'
        rw [mfderiv_eq_fderiv, ContinuousLinearMap.fderiv] at hp
        have h2 := hproj j.succ
        have h3 : (fun y => g y j.succ) = χ * fun y => h y j := by
          funext y
          simp [hg]
        have hjd' : MDifferentiableAt (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) (fun y => h y j) w :=
          (contMDiff_pi_module_iff.1 hs j w).mdifferentiableAt h1inf
        rw [h3, (((hχs w).mdifferentiableAt h1inf).hasMFDerivAt.mul
          hjd'.hasMFDerivAt).mfderiv] at h2
        obtain ⟨d₁, hd₁⟩ : ∃ d : ℝ,
            d = mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) (fun y => h y j) w v := ⟨_, rfl⟩
        obtain ⟨d₂, hd₂⟩ : ∃ d : ℝ, d = mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, ℝ) χ w v := ⟨_, rfl⟩
        have h0 : d₂ = 0 := hd₂.trans hχv
        have h4 : χ w * d₁ + h w j * d₂ = 0 := by
          rw [hd₁, hd₂]
          exact h2
        rw [h0, mul_zero, add_zero] at h4
        have h5 := hd₁.symm.trans ((mul_eq_zero.1 h4).resolve_left hw)
        exact (DFunLike.congr_fun hp v).symm.trans h5
      exact hhd w v hhv
  set K : Set W := (c₀ '' {p | p.2.1 0 < δ} ∪ c₁ '' {p | p.2.1 0 < δ})ᶜ with hK
  have hKc : IsCompact K := by
    refine (IsOpen.union ?_ ?_).isClosed_compl.isCompact
    · exact hc₀.isOpenEmbedding.isOpenMap _
        (isOpen_lt (continuous_height.comp continuous_snd) continuous_const)
    · exact hc₁.isOpenEmbedding.isOpenMap _
        (isOpen_lt (continuous_height.comp continuous_snd) continuous_const)
  set O : Set ((Fin N → ℝ) × ℝ) := cubeInterior N ×ˢ Ioo (0 : ℝ) 1 with hO
  have hOo : IsOpen O := isOpen_cubeInterior.prod isOpen_Ioo
  have hfK : ∀ w ∈ K, f w ∈ O := by
    intro w hw
    have hOc : Convex ℝ O := (convex_cubeInterior N).prod (convex_Ioo 0 1)
    have hmO : m ∈ O := ⟨cubeCenter_mem N, by simp [hm]; norm_num⟩
    have hcomb : ∀ (P : (Fin N → ℝ) × ℝ), P ∈ O → ∀ s : ℝ,
        m + collarCutoff δ s • (P - m) ∈ O := fun P hP s =>
      hOc.add_smul_sub_mem hmO hP ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hcase : ∀ (p : (Fin N → ℝ) × ℝ) (s : ℝ), p.1 ∈ cubeInterior N → δ ≤ s →
        (p.2 = s ∨ p.2 = 1 - s) → m + collarCutoff δ s • (p - m) ∈ O := by
      intro p s hp hs hps
      rcases lt_or_ge s (3 * δ) with h3 | h3
      · refine hcomb p ⟨hp, ?_⟩ s
        rcases hps with h | h <;> rw [h] <;> constructor <;> linarith
      · rw [collarCutoff_of_ge hδ h3, zero_smul, add_zero]
        exact hmO
    have hone : extend c₀ ψ₀ 0 w = 0 ∨ extend c₁ ψ₁ 0 w = 0 := by
      by_cases h0 : w ∈ range c₀
      · obtain ⟨⟨x, s⟩, rfl⟩ := h0
        rcases le_or_gt (s.1 0) (3 * δ) with h3 | h3
        · exact Or.inr (hzero₁ x s h3)
        · refine Or.inl ?_
          rw [hinj₀.extend_apply]
          simp only [hψ₀, collarCutoff_of_ge hδ h3.le, zero_smul]
      · exact Or.inl (extend_apply' _ _ _ h0)
    rcases hone with h1 | h1
    · simp only [hf]
      rw [h1, add_zero]
      by_cases h2 : w ∈ range c₁
      · obtain ⟨⟨x, s⟩, rfl⟩ := h2
        have hs : δ ≤ s.1 0 := not_lt.1 fun hlt => hw (Or.inr ⟨(x, s), hlt, rfl⟩)
        rw [hinj₁.extend_apply]
        exact hcase (P₁ (x, s)) (s.1 0) (hj₁c x) hs (Or.inr rfl)
      · rw [extend_apply' _ _ _ h2, Pi.zero_apply, add_zero]
        exact hmO
    · simp only [hf]
      rw [h1, add_zero]
      by_cases h2 : w ∈ range c₀
      · obtain ⟨⟨x, s⟩, rfl⟩ := h2
        have hs : δ ≤ s.1 0 := not_lt.1 fun hlt => hw (Or.inl ⟨(x, s), hlt, rfl⟩)
        rw [hinj₀.extend_apply]
        exact hcase (P₀ (x, s)) (s.1 0) (hjc x) hs (Or.inl rfl)
      · rw [extend_apply' _ _ _ h2, Pi.zero_apply, add_zero]
        exact hmO
  have hgK : ∀ w ∉ K, g w = 0 := by
    intro w hw
    have h0 : χ w = 0 := by
      rw [hK, mem_compl_iff, not_not] at hw
      rcases hw with ⟨⟨x, s⟩, hs, rfl⟩ | ⟨⟨x, s⟩, hs, rfl⟩
      · have h2 : extend c₁ χ₁ 0 (c₀ (x, s)) = 0 := by
          by_cases h : c₀ (x, s) ∈ range c₁
          · obtain ⟨⟨y, t⟩, h⟩ := h
            rw [← h, hinj₁.extend_apply]
            refine bumpCutoff_of_ge hδ (not_lt.1 fun ht => ?_)
            exact hsep x y s t (le_of_lt (hs.trans_le (by linarith))) (by linarith) h.symm
          · exact extend_apply' _ _ _ h
        simp only [hχ, h2, sub_zero]
        rw [hinj₀.extend_apply]
        simp only [hχ₀, bumpCutoff_of_le hδ (le_of_lt hs), sub_self]
      · have h2 : extend c₀ χ₀ 0 (c₁ (x, s)) = 0 := by
          by_cases h : c₁ (x, s) ∈ range c₀
          · obtain ⟨⟨y, t⟩, h⟩ := h
            rw [← h, hinj₀.extend_apply]
            refine bumpCutoff_of_ge hδ (not_lt.1 fun ht => ?_)
            exact hsep y x t s (by linarith) (le_of_lt (hs.trans_le (by linarith))) h
          · exact extend_apply' _ _ _ h
        simp only [hχ, h2, sub_zero]
        rw [hinj₁.extend_apply]
        simp only [hχ₁, bumpCutoff_of_le hδ (le_of_lt hs), sub_self]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [hg, Fin.cons_zero, Pi.zero_apply] using h0
    · simp [hg, h0]
  obtain ⟨ε, hε, hεK⟩ : ∃ ε > (0 : ℝ), ∀ A : (Fin (L + 1) → ℝ) →L[ℝ] (Fin N → ℝ) × ℝ, ‖A‖ < ε →
      ∀ w ∈ K, f w + A (g w) ∈ O := by
    have hc : Continuous fun p : ((Fin (L + 1) → ℝ) →L[ℝ] (Fin N → ℝ) × ℝ) × W =>
        f p.2 + p.1 (g p.2) :=
      (hfs.continuous.comp continuous_snd).add
        (continuous_fst.clm_apply (hgs.continuous.comp continuous_snd))
    have h0 : ({0} : Set ((Fin (L + 1) → ℝ) →L[ℝ] (Fin N → ℝ) × ℝ)) ×ˢ K ⊆
        (fun p => f p.2 + p.1 (g p.2)) ⁻¹' O := by
      rintro ⟨A, w⟩ ⟨rfl, hw⟩
      simpa using hfK w hw
    obtain ⟨u, v, hu, -, h0u, hKv, huv⟩ :=
      generalized_tube_lemma isCompact_singleton hKc (hOo.preimage hc) h0
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hu 0 (h0u rfl)
    refine ⟨ε, hε, fun A hA w hw => ?_⟩
    have hmem : (A, w) ∈ u ×ˢ v := ⟨hball (by rwa [mem_ball_zero_iff]), hKv hw⟩
    exact huv hmem
  have hdim : 2 * finrank ℝ (Fin (n + 1) → ℝ) + 1 ≤ finrank ℝ ((Fin N → ℝ) × ℝ) := by
    rw [finrank_prod, finrank_fin_fun, finrank_fin_fun, finrank_self]
    omega
  obtain ⟨A, hA, hAinj, hAd⟩ := exists_perturbation (I := manifoldModel (n + 1)) hfs hgs hsepg
    himm hdim hε
  set F : W → (Fin N → ℝ) × ℝ := fun w => f w + A (g w) with hF
  have hFs : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) ∞ F :=
    fun w => (hfs w).add ((A.contMDiff.comp hgs) w)
  have hFf : ∀ w ∉ K, F w = f w := fun w hw => by
    simp only [hF, hgK w hw, map_zero, add_zero]
  have hF₀ : ∀ x (s : EuclideanHalfSpace 1), s.1 0 ≤ δ / 2 → F (c₀ (x, s)) = (j₀ x, s.1 0) := by
    intro x s hs
    rw [hFf _ fun h => h (Or.inl ⟨(x, s), hs.trans_lt (half_lt_self hδ), rfl⟩),
      hf₀ x s (by linarith)]
  have hF₁ : ∀ x (s : EuclideanHalfSpace 1), s.1 0 ≤ δ / 2 →
      F (c₁ (x, s)) = (j₁ x, 1 - s.1 0) := by
    intro x s hs
    rw [hFf _ fun h => h (Or.inr ⟨(x, s), hs.trans_lt (half_lt_self hδ), rfl⟩),
      hf₁ x s (by linarith)]
  have hcases : ∀ w, ((F w).1 ∈ cubeInterior N ∧ (F w).2 ∈ Ioo (0 : ℝ) 1) ∨
      (∃ x s, s.1 0 < δ ∧ c₀ (x, s) = w ∧ F w = (j₀ x, s.1 0)) ∨
      (∃ x s, s.1 0 < δ ∧ c₁ (x, s) = w ∧ F w = (j₁ x, 1 - s.1 0)) := by
    intro w
    by_cases hw : w ∈ K
    · exact Or.inl (hεK A hA w hw)
    · have hw' := hw
      rw [hK, mem_compl_iff, not_not] at hw'
      rcases hw' with ⟨⟨x, s⟩, hs, rfl⟩ | ⟨⟨x, s⟩, hs, rfl⟩
      · have hs' : s.1 0 < δ := hs
        exact Or.inr (Or.inl ⟨x, s, hs', rfl, by
          rw [hFf _ hw, hf₀ x s (by linarith)]⟩)
      · have hs' : s.1 0 < δ := hs
        exact Or.inr (Or.inr ⟨x, s, hs', rfl, by
          rw [hFf _ hw, hf₁ x s (by linarith)]⟩)
  have hδ4 : δ / 2 < 1 / 4 := by linarith
  refine ⟨⟨c₀, c₁, hc₀, hc₁, hc₀0, hc₁0, F, hFs, hAinj, hAd, j₁, hj₁, hj₁inj, hj₁d, hj₁c, δ / 2,
    half_pos hδ, hδ4, hF₀, hF₁, fun w => ?_, fun w => ?_, fun w hw => ?_, fun w hw => ?_⟩⟩
  · rcases hcases w with h | ⟨x, s, -, -, h⟩ | ⟨x, s, -, -, h⟩
    · exact h.1
    · rw [h]
      exact hjc x
    · rw [h]
      exact hj₁c x
  · rcases hcases w with h | ⟨x, s, hs, -, h⟩ | ⟨x, s, hs, -, h⟩
    · exact Ioo_subset_Icc_self h.2
    · rw [h]
      exact ⟨s.2, by linarith⟩
    · rw [h]
      have : 0 ≤ s.1 0 := s.2
      exact ⟨by linarith, by linarith⟩
  · rcases hcases w with h | ⟨x, s, hs, hc, h⟩ | ⟨x, s, hs, -, h⟩
    · exact absurd hw h.2.1.ne'
    · rw [h] at hw
      have h0 : s = halfLine 0 le_rfl := by
        rw [← halfLine_coordinate s]
        exact Subtype.ext (congrArg timeCoordinate hw)
      exact ⟨x, by rw [← hc, h0, hc₀0]⟩
    · rw [h] at hw
      change 1 - s.1 0 = 0 at hw
      linarith
  · rcases hcases w with h | ⟨x, s, hs, -, h⟩ | ⟨x, s, hs, hc, h⟩
    · exact absurd hw h.2.2.ne
    · rw [h] at hw
      change s.1 0 = 1 at hw
      linarith
    · rw [h] at hw
      change 1 - s.1 0 = 1 at hw
      have h0 : s = halfLine 0 le_rfl := by
        rw [← halfLine_coordinate s]
        refine Subtype.ext (congrArg timeCoordinate ?_)
        linarith
      exact ⟨x, by rw [← hc, h0, hc₁0]⟩

end Novikov.HomotopySphere.Framed
