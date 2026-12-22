module

public import Novikov.HomotopySphere.Framed.SumLemma.Euclidean
public import Novikov.HomotopySphere.Framed.SumLemma.Profile
public import Novikov.HomotopySphere.Framed.SumLemma.Motions
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere.Framed.SumLemma

open SmoothCobordism (IsSmoothOpenEmbedding)

section Smooth

variable {E H E' H' E'' H'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {IX : ModelWithCorners ℝ E H} {IY : ModelWithCorners ℝ E' H'} {IZ : ModelWithCorners ℝ E'' H''}
  {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace H X] [TopologicalSpace Y] [ChartedSpace H' Y]
  [TopologicalSpace Z] [ChartedSpace H'' Z]

structure SmoothPair (IX : ModelWithCorners ℝ E H) (IY : ModelWithCorners ℝ E' H')
    (e : OpenPartialHomeomorph X Y) : Prop where
  toFun : ContMDiffOn IX IY ∞ e e.source
  invFun : ContMDiffOn IY IX ∞ e.symm e.target

theorem SmoothPair.symm {e : OpenPartialHomeomorph X Y} (h : SmoothPair IX IY e) :
    SmoothPair IY IX e.symm :=
  ⟨h.invFun, h.toFun⟩

theorem SmoothPair.trans {e : OpenPartialHomeomorph X Y} {f : OpenPartialHomeomorph Y Z}
    (h : SmoothPair IX IY e) (h' : SmoothPair IY IZ f) : SmoothPair IX IZ (e.trans f) :=
  ⟨h'.toFun.comp (h.toFun.mono fun _ hx => hx.1) fun _ hx => hx.2,
    h.invFun.comp (h'.invFun.mono fun _ hx => hx.1) fun _ hx => hx.2⟩

theorem SmoothPair.restr {e : OpenPartialHomeomorph X Y} (h : SmoothPair IX IY e) {s : Set X}
    (hs : IsOpen s) : SmoothPair IX IY (e.restrOpen s hs) :=
  ⟨h.toFun.mono fun _ hx => hx.1, h.invFun.mono fun _ hx => hx.1⟩

theorem SmoothPair.isLocalDiffeomorphAt {e : OpenPartialHomeomorph X Y} (h : SmoothPair IX IY e)
    {f : X → Y} (hf : EqOn f e e.source) {x : X} (hx : x ∈ e.source) :
    IsLocalDiffeomorphAt IX IY ∞ f x := by
  let Φ : PartialDiffeomorph IX IY X Y ∞ :=
    { toFun := f
      invFun := e.symm
      source := e.source
      target := e.target
      map_source' := fun z hz => (hf hz).symm ▸ e.map_source hz
      map_target' := fun _ hz => e.map_target hz
      left_inv' := fun z hz => (congrArg e.symm (hf hz)).trans (e.left_inv hz)
      right_inv' := fun _ hz => (hf (e.map_target hz)).trans (e.right_inv hz)
      open_source := e.open_source
      open_target := e.open_target
      contMDiffOn_toFun := h.toFun.congr hf
      contMDiffOn_invFun := h.invFun }
  exact Φ.isLocalDiffeomorphAt _ _ _ hx

theorem smoothPair_of_isSmoothOpenEmbedding {f : X → Y} (hf : IsSmoothOpenEmbedding IX IY f)
    [Nonempty X] : SmoothPair IX IY (hf.isOpenEmbedding.toOpenPartialHomeomorph f) := by
  refine ⟨hf.isLocalDiffeomorph.contMDiff.contMDiffOn, fun y hy => ?_⟩
  rw [IsOpenEmbedding.toOpenPartialHomeomorph_target] at hy
  obtain ⟨x, rfl⟩ := hy
  have h := hf.isLocalDiffeomorph x
  refine (h.contMDiffAt_localInverse.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [h.localInverse_open_source.mem_nhds h.localInverse_mem_source] with z hz
  have e := h.localInverse_right_inv hz
  conv_lhs => rw [← e]
  exact hf.isOpenEmbedding.toOpenPartialHomeomorph_left_inv f

end Smooth

section Euclid

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

theorem exists_smoothPair_of_fderiv (f : F → F) (U : Set F) (hU : IsOpen U)
    (hf : ContDiffOn ℝ ∞ f U) {x : F} (hx : x ∈ U) (L : F ≃L[ℝ] F)
    (hL : HasFDerivAt f (L : F →L[ℝ] F) x) :
    ∃ e : OpenPartialHomeomorph F F, SmoothPair 𝓘(ℝ, F) 𝓘(ℝ, F) e ∧ x ∈ e.source ∧
      e.source ⊆ U ∧ (e : F → F) = f := by
  have hfx : ContDiffAt ℝ ∞ f x := hf.contDiffAt (hU.mem_nhds hx)
  set e₀ := hfx.toOpenPartialHomeomorph f hL (by simp) with he₀
  set V := U ∩ fderiv ℝ f ⁻¹' range (ContinuousLinearEquiv.toContinuousLinearMap :
    (F ≃L[ℝ] F) → F →L[ℝ] F) with hV
  have hVo : IsOpen V :=
    (hf.continuousOn_fderiv_of_isOpen hU (mod_cast le_top)).isOpen_inter_preimage hU
      ContinuousLinearEquiv.isOpen
  have hxV : x ∈ V := ⟨hx, L, hL.fderiv.symm⟩
  set e := e₀.restrOpen V hVo with he
  have hsource : e.source = e₀.source ∩ V := rfl
  have hcoe : (e : F → F) = f := rfl
  refine ⟨e, ⟨?_, ?_⟩, ⟨hfx.mem_toOpenPartialHomeomorph_source hL (by simp), hxV⟩,
    fun y hy => hy.2.1, hcoe⟩
  · rw [hcoe]
    exact (hf.mono fun y hy => hy.2.1).contMDiffOn
  · refine ContDiffOn.contMDiffOn fun y hy => ?_
    have hz : e.symm y ∈ e.source := e.map_target hy
    obtain ⟨-, hzU, L', hL'⟩ := hz
    have hd : HasFDerivAt f (L' : F →L[ℝ] F) (e.symm y) := by
      rw [hL']
      exact ((hf.contDiffAt (hU.mem_nhds hzU)).differentiableAt (by simp)).hasFDerivAt
    exact (e.contDiffAt_symm hy (hcoe ▸ hd)
      (hcoe ▸ hf.contDiffAt (hU.mem_nhds hzU))).contDiffWithinAt

end Euclid

theorem exists_tube_of_isCompact {X V : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup V] {S : Set (X × V)} (hS : IsOpen S) (h : ∀ x, (x, 0) ∈ S) :
    ∃ r > 0, ∀ x v, ‖v‖ ≤ r → (x, v) ∈ S := by
  obtain ⟨A, B, -, hB, hA, h0, hAB⟩ := generalized_tube_lemma (isCompact_univ (X := X))
    (isCompact_singleton (x := (0 : V))) hS fun p hp => by
      rw [show p = (p.1, 0) from Prod.ext rfl hp.2]
      exact h p.1
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hB 0 (h0 rfl)
  exact ⟨ε / 2, by positivity, fun x v hv => hAB ⟨hA (mem_univ x),
    hb (mem_ball_zero_iff.mpr (hv.trans_lt (by linarith)))⟩⟩

theorem exists_tube_avoid {X V Y : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup V] [TopologicalSpace Y] {f : X × V → Y} (hf : Continuous f) {C : Set X}
    (hC : IsCompact C) {K : Set Y} (hK : IsClosed K) (h : ∀ x ∈ C, f (x, 0) ∉ K) :
    ∃ r > 0, ∀ x ∈ C, ∀ v, ‖v‖ ≤ r → f (x, v) ∉ K := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC
  obtain ⟨r, hr, hb⟩ := exists_tube_of_isCompact (X := C) (V := V)
    (S := (fun p : C × V => f (p.1.1, p.2)) ⁻¹' Kᶜ)
    (hK.isOpen_compl.preimage (hf.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      continuous_snd))) fun x => h x.1 x.2
  exact ⟨r, hr, fun x hx v hv => hb ⟨x, hx⟩ v hv⟩

section Coordinates

variable (n k : ℕ)

def coordsLinear : (EuclideanSpace ℝ (Fin n) × (Fin k → ℝ)) ≃ₗ[ℝ] (Fin (n + k) → ℝ) where
  toFun p := Fin.append (fun i => p.1 i) p.2
  invFun y := (WithLp.toLp 2 fun i => y (Fin.castAdd k i), fun j => y (Fin.natAdd n j))
  map_add' p q := by
    funext i
    induction i using Fin.addCases <;> simp
  map_smul' c p := by
    funext i
    induction i using Fin.addCases <;> simp
  left_inv p := by
    refine Prod.ext ?_ ?_
    · ext i
      simp
    · funext j
      simp
  right_inv y := by
    funext i
    induction i using Fin.addCases <;> simp

def coords : (EuclideanSpace ℝ (Fin n) × (Fin k → ℝ)) ≃L[ℝ] (Fin (n + k) → ℝ) :=
  (coordsLinear n k).toContinuousLinearEquiv

end Coordinates

def inversion {n : ℕ} (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  ((1 - ‖z‖) / ‖z‖) • z

theorem norm_inversion {n : ℕ} {z : EuclideanSpace ℝ (Fin n)} (h0 : z ≠ 0) (h1 : ‖z‖ ≤ 1) :
    ‖inversion z‖ = 1 - ‖z‖ := by
  have hz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  rw [inversion, norm_smul, Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr h1) (norm_nonneg _)),
    div_mul_cancel₀ _ hz]

theorem inversion_ne_zero {n : ℕ} {z : EuclideanSpace ℝ (Fin n)} (h0 : z ≠ 0) (h1 : ‖z‖ < 1) :
    inversion z ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_inversion h0 h1.le]
  exact (sub_pos.mpr h1).ne'

theorem inversion_inversion {n : ℕ} {z : EuclideanSpace ℝ (Fin n)} (h0 : z ≠ 0) (h1 : ‖z‖ < 1) :
    inversion (inversion z) = z := by
  have hz : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  have h1' : 1 - ‖z‖ ≠ 0 := (sub_pos.mpr h1).ne'
  have h := norm_inversion h0 h1.le
  conv_lhs => rw [inversion, h]
  rw [inversion, smul_smul, sub_sub_cancel]
  rw [show ‖z‖ / (1 - ‖z‖) * ((1 - ‖z‖) / ‖z‖) = 1 by field_simp, one_smul]

structure Setting (n k : ℕ) (M₁ M₂ M : Type*) [TopologicalSpace M₁] [TopologicalSpace M₂]
    [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M₁] [ChartedSpace (Fin n → ℝ) M₂]
    [ChartedSpace (Fin n → ℝ) M] [NeZero k] where
  d₁ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M₁
  d₂ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) M₂
  old₁ : OpenPartialHomeomorph M₁ M
  old₂ : OpenPartialHomeomorph M₂ M
  d₁_source : d₁.source = ball 0 1
  d₂_source : d₂.source = ball 0 1
  old₁_source : old₁.source = {d₁ 0}ᶜ
  old₂_source : old₂.source = {d₂ 0}ᶜ
  d₁_smooth : SmoothPair 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, Fin n → ℝ) d₁
  d₂_smooth : SmoothPair 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, Fin n → ℝ) d₂
  old₁_smooth : SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) old₁
  old₂_smooth : SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) old₂
  cover : old₁.target ∪ old₂.target = univ
  glue : ∀ a ∈ old₁.source, ∀ b ∈ old₂.source, (old₁ a = old₂ b ↔
    ∃ z : EuclideanSpace ℝ (Fin n), z ≠ 0 ∧ ‖z‖ < 1 ∧ d₁ z = a ∧ d₂ (inversion z) = b)
  T₁ : M₁ × (Fin k → ℝ) → (Fin (n + k) → ℝ)
  T₂ : M₂ × (Fin k → ℝ) → (Fin (n + k) → ℝ)
  T₁_emb : IsSmoothOpenEmbedding ((𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, Fin k → ℝ))
    𝓘(ℝ, Fin (n + k) → ℝ) T₁
  T₂_emb : IsSmoothOpenEmbedding ((𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, Fin k → ℝ))
    𝓘(ℝ, Fin (n + k) → ℝ) T₂
  l : ℝ
  h : ℝ
  η : ℝ
  l_pos : 0 < l
  l_le : l ≤ 1 / 2
  h_pos : 0 < h
  h_le : h ≤ 1 / 100
  η_pos : 0 < η
  flat₁ : ∀ z u, ‖z‖ < 3 / 4 → ‖u‖ < η → T₁ (d₁ z, u) = coords n k (z, u)
  flat₂ : ∀ z u, ‖z‖ < 3 / 4 → ‖u‖ < η →
    T₂ (d₂ z, u) = coords n k (l • z, update u 0 (-h - u 0))
  sep₁ : ∀ x z (s : ℝ), ‖z‖ ≤ 13 / 20 → s ∈ Icc (-h) 0 →
    T₁ (x, 0) = coords n k (z, Pi.single 0 s) → x ∈ d₁ '' ball 0 (3 / 4)
  sep₂ : ∀ x z (s : ℝ), ‖z‖ ≤ 7 * l / 10 → s ∈ Icc (-h) 0 →
    T₂ (x, 0) = coords n k (z, Pi.single 0 s) → x ∈ d₂ '' ball 0 (3 / 4)
  low₂ : ∀ x, ((coords n k).symm (T₂ (x, 0))).2 0 < -(4 * h / 5)
  disj : ∀ x y, T₁ (x, 0) ≠ T₂ (y, 0)

def neckMap (n k : ℕ) [NeZero k] (l h : ℝ)
    (p : EuclideanSpace ℝ (Fin n) × (Fin k → ℝ)) : Fin (n + k) → ℝ :=
  coords n k (((thicken l h (‖p.1‖, p.2 0)).1 / ‖p.1‖) • p.1,
    update p.2 0 (thicken l h (‖p.1‖, p.2 0)).2)

section Neck

variable {n k : ℕ} [NeZero k] {l h : ℝ}

theorem neckMap_of_ge {z : EuclideanSpace ℝ (Fin n)} (hz : 3 / 5 ≤ ‖z‖) (v : Fin k → ℝ) :
    neckMap n k l h (z, v) = coords n k (z, v) := by
  have h0 : ‖z‖ ≠ 0 := (lt_of_lt_of_le (by norm_num) hz).ne'
  simp only [neckMap, thicken_of_ge hz, div_self h0, one_smul, update_eq_self]

theorem neckMap_of_le (hl : 0 < l) {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ ≤ 2 / 5)
    (v : Fin k → ℝ) :
    neckMap n k l h (z, v) = coords n k (l • inversion z, update v 0 (-h - v 0)) := by
  simp only [neckMap, thicken_of_le hl hz, inversion, smul_smul, mul_div_assoc]

theorem contDiffOn_neckMap (hl : 0 < l) (hh : 0 < h) :
    ContDiffOn ℝ ∞ (neckMap n k l h) {p | p.1 ≠ 0} := by
  intro p hp
  refine ContDiffAt.contDiffWithinAt ?_
  have hn : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × (Fin k → ℝ) => ‖q.1‖) p :=
    (contDiffAt_norm ℝ hp).comp p contDiffAt_fst
  have hv : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × (Fin k → ℝ) => q.2 0) p :=
    contDiffAt_pi.mp contDiffAt_snd 0
  have ht : ContDiffAt ℝ ∞ (fun q : EuclideanSpace ℝ (Fin n) × (Fin k → ℝ) =>
      thicken l h (‖q.1‖, q.2 0)) p :=
    (contDiff_thicken hl hh).contDiffAt.comp p (hn.prodMk hv)
  have h0 : ‖p.1‖ ≠ 0 := norm_ne_zero_iff.mpr hp
  refine (coords n k).contDiff.contDiffAt.comp p (ContDiffAt.prodMk ?_ ?_)
  · exact (ht.fst.div hn h0).smul contDiffAt_fst
  · refine contDiffAt_pi.mpr fun i => ?_
    by_cases hi : i = 0
    · subst hi
      simpa using ht.snd
    · simp only [update_of_ne hi]
      exact contDiffAt_pi.mp contDiffAt_snd i

theorem exists_fderiv_neckMap (hl : 0 < l) (hh : 0 < h) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ≠ 0) (hz1 : ‖z‖ < 1) :
    ∃ L : (Fin (n + k) → ℝ) ≃L[ℝ] (Fin (n + k) → ℝ),
      HasFDerivAt (neckMap n k l h ∘ (coords n k).symm) (L : _ →L[ℝ] _) (coords n k (z, 0)) := by
  set f := neckMap n k l h ∘ (coords n k).symm with hf
  set y := coords n k (z, (0 : Fin k → ℝ)) with hy
  have hsy : (coords n k).symm y = (z, 0) := (coords n k).symm_apply_apply _
  have hfd : DifferentiableAt ℝ f y := by
    have hA : IsOpen {p : EuclideanSpace ℝ (Fin n) × (Fin k → ℝ) | p.1 ≠ 0} :=
      isOpen_ne.preimage continuous_fst
    have h1 := (contDiffOn_neckMap (n := n) (k := k) hl hh).contDiffAt
      (hA.mem_nhds (x := (z, 0)) hz)
    refine DifferentiableAt.comp y ?_ (coords n k).symm.differentiableAt
    rw [hsy]
    exact h1.differentiableAt (by simp)
  set τ := ‖z‖ with hτ
  have hτ0 : 0 < τ := norm_pos_iff.mpr hz
  obtain ⟨e, he, hee, hes⟩ := exists_thicken_localInverse (l := l) (h := h) hl hh τ
  set X := radius l τ with hX
  have hX0 : 0 < X := radius_pos hl hτ0 hz1
  have ht0 : thicken l h (τ, 0) = (X, height h τ) := thicken_zero l h τ
  have hfy : f y = coords n k ((X / τ) • z, update (0 : Fin k → ℝ) 0 (height h τ)) := by
    have : (thicken l h (τ, (0 : Fin k → ℝ) 0)) = (X, height h τ) := ht0
    change neckMap n k l h ((coords n k).symm y) = _
    rw [hsy, neckMap, this]
  set P : (Fin (n + k) → ℝ) → EuclideanSpace ℝ (Fin n) × (Fin k → ℝ) := fun w =>
    let a := ((coords n k).symm w).1
    let b := ((coords n k).symm w).2
    (((e.symm (‖a‖, b 0)).1 / ‖a‖) • a, update b 0 (e.symm (‖a‖, b 0)).2) with hP
  set g : (Fin (n + k) → ℝ) → (Fin (n + k) → ℝ) := fun w => coords n k (P w) with hg
  have ha : ((coords n k).symm (f y)).1 = (X / τ) • z := by
    rw [hfy, (coords n k).symm_apply_apply]
  have hb : ((coords n k).symm (f y)).2 0 = height h τ := by
    rw [hfy, (coords n k).symm_apply_apply]
    exact update_self (0 : Fin k) (height h τ) (0 : Fin k → ℝ)
  have hna : ‖((coords n k).symm (f y)).1‖ = X := by
    rw [ha, norm_smul, Real.norm_of_nonneg (div_nonneg hX0.le hτ0.le), ← hτ,
      div_mul_cancel₀ _ hτ0.ne']
  have hgd : DifferentiableAt ℝ g (f y) := by
    refine (coords n k).differentiableAt.comp (f y) ?_
    have h1 : DifferentiableAt ℝ (fun w => ((coords n k).symm w).1) (f y) :=
      (coords n k).symm.differentiableAt.fst
    have h2 : DifferentiableAt ℝ (fun w => ((coords n k).symm w).2) (f y) :=
      (coords n k).symm.differentiableAt.snd
    have h3 : DifferentiableAt ℝ (fun w => ‖((coords n k).symm w).1‖) (f y) :=
      h1.norm ℝ (norm_ne_zero_iff.mp (hna ▸ hX0.ne'))
    have h4 : DifferentiableAt ℝ (fun w => ((coords n k).symm w).2 0) (f y) :=
      differentiableAt_pi.mp h2 0
    have h5 : DifferentiableAt ℝ
        (fun w => e.symm (‖((coords n k).symm w).1‖, ((coords n k).symm w).2 0)) (f y) := by
      refine DifferentiableAt.comp (g := e.symm) (f y) ?_ (h3.prodMk h4)
      rw [hna, hb, ← ht0]
      exact hes.differentiableAt (by simp)
    refine DifferentiableAt.prodMk ?_ ?_
    · have h6 : DifferentiableAt ℝ (fun w =>
          (e.symm (‖((coords n k).symm w).1‖, ((coords n k).symm w).2 0)).1 /
            ‖((coords n k).symm w).1‖) (f y) := by
        simp only [div_eq_mul_inv]
        exact h5.fst.mul (h3.inv (hna ▸ hX0.ne'))
      exact h6.smul h1
    · refine differentiableAt_pi.mpr fun i => ?_
      by_cases hi : i = 0
      · subst hi
        simpa using h5.snd
      · simp only [update_of_ne hi]
        exact differentiableAt_pi.mp h2 i
  have hleft : g ∘ f =ᶠ[𝓝 y] id := by
    have hc : ContinuousAt (fun w => (‖((coords n k).symm w).1‖, ((coords n k).symm w).2 0)) y :=
      (continuous_norm.comp (continuous_fst.comp (coords n k).symm.continuous)).continuousAt.prodMk
        ((continuous_apply 0).comp (continuous_snd.comp (coords n k).symm.continuous)).continuousAt
    have h1 : ∀ᶠ w in 𝓝 y,
        (‖((coords n k).symm w).1‖, ((coords n k).symm w).2 0) ∈ e.source := by
      refine hc.preimage_mem_nhds (e.open_source.mem_nhds ?_)
      rw [hsy]
      exact he
    have h2 : ∀ᶠ w in 𝓝 y, ((coords n k).symm w).1 ≠ 0 := by
      refine (continuous_fst.comp (coords n k).symm.continuous).continuousAt.preimage_mem_nhds
        (isOpen_ne.mem_nhds ?_)
      change ((coords n k).symm y).1 ≠ 0
      rw [hsy]
      exact hz
    have h3 : ∀ᶠ w in 𝓝 y, 0 < (thicken l h (‖((coords n k).symm w).1‖,
        ((coords n k).symm w).2 0)).1 := by
      refine ((contDiff_thicken hl hh).continuous.fst.continuousAt.comp hc).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds ?_)
      change 0 < (thicken l h (‖((coords n k).symm y).1‖, ((coords n k).symm y).2 0)).1
      rw [hsy]
      change 0 < (thicken l h (τ, 0)).1
      rw [ht0]
      exact hX0
    filter_upwards [h1, h2, h3] with w h1 h2 h3
    set a := ((coords n k).symm w).1 with haw
    set b := ((coords n k).symm w).2 with hbw
    set q := thicken l h (‖a‖, b 0) with hq
    have hna0 : ‖a‖ ≠ 0 := norm_ne_zero_iff.mpr h2
    have hfw : f w = coords n k ((q.1 / ‖a‖) • a, update b 0 q.2) := rfl
    have hinv : e.symm q = (‖a‖, b 0) := by
      rw [hq, ← hee]
      exact e.left_inv h1
    have hn : ‖(q.1 / ‖a‖) • a‖ = q.1 := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg h3.le (norm_nonneg _)),
        div_mul_cancel₀ _ hna0]
    have hPw : P (f w) = (a, b) := by
      simp only [hP, hfw, (coords n k).symm_apply_apply, hn, update_self, Prod.mk.eta, hinv,
        update_idem, update_eq_self, smul_smul]
      refine Prod.ext ?_ rfl
      change (‖a‖ / q.1 * (q.1 / ‖a‖)) • a = a
      rw [show ‖a‖ / q.1 * (q.1 / ‖a‖) = 1 by field_simp [h3.ne'], one_smul]
    change coords n k (P (f w)) = w
    rw [hPw]
    exact (coords n k).apply_symm_apply w
  have hcomp : (fderiv ℝ g (f y)).comp (fderiv ℝ f y) = ContinuousLinearMap.id ℝ _ := by
    rw [← fderiv_comp y hgd hfd, hleft.fderiv_eq, fderiv_id]
  have hinj : Injective (fderiv ℝ f y) := fun a b hab => by
    have h1 := DFunLike.congr_fun hcomp a
    have h2 := DFunLike.congr_fun hcomp b
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, ← h2, hab]
  let L := (LinearEquiv.ofInjectiveEndo (fderiv ℝ f y).toLinearMap hinj).toContinuousLinearEquiv
  refine ⟨L, ?_⟩
  have e' : (L : (Fin (n + k) → ℝ) →L[ℝ] (Fin (n + k) → ℝ)) = fderiv ℝ f y :=
    ContinuousLinearMap.ext fun _ => rfl
  rw [e']
  exact hfd.hasFDerivAt

end Neck

def compress {k : ℕ} (r : ℝ) (u : Fin k → ℝ) : Fin k → ℝ :=
  (r / √(1 + radialWeight u)) • u

def decompress {k : ℕ} (r : ℝ) (v : Fin k → ℝ) : Fin k → ℝ :=
  (√(r ^ 2 - radialWeight v))⁻¹ • v

section Compress

variable {k : ℕ} {r : ℝ}

theorem radialWeight_nonneg' (u : Fin k → ℝ) : 0 ≤ radialWeight u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem radialWeight_smul (c : ℝ) (u : Fin k → ℝ) :
    radialWeight (c • u) = c ^ 2 * radialWeight u := by
  simp only [radialWeight, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

theorem contDiff_radialWeight' : ContDiff ℝ ∞ (radialWeight (k := k)) :=
  ContDiff.sum fun i _ => (contDiff_pi.mp contDiff_id i).pow 2

theorem radialWeight_compress (u : Fin k → ℝ) :
    radialWeight (compress r u) = r ^ 2 * radialWeight u / (1 + radialWeight u) := by
  have h : 0 < 1 + radialWeight u := by linarith [radialWeight_nonneg' u]
  rw [compress, radialWeight_smul, div_pow, Real.sq_sqrt h.le]
  ring

theorem radialWeight_compress_lt (hr : 0 < r) (u : Fin k → ℝ) :
    radialWeight (compress r u) < r ^ 2 := by
  have h : 0 < 1 + radialWeight u := by linarith [radialWeight_nonneg' u]
  rw [radialWeight_compress, div_lt_iff₀ h]
  exact mul_lt_mul_of_pos_left (by linarith) (pow_pos hr 2)

theorem norm_lt_of_radialWeight_lt (hr : 0 < r) {v : Fin k → ℝ} (h : radialWeight v < r ^ 2) :
    ‖v‖ < r := by
  refine (pi_norm_lt_iff hr).mpr fun i => ?_
  have h1 : v i ^ 2 ≤ radialWeight v :=
    Finset.single_le_sum (f := fun j => v j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
  rw [Real.norm_eq_abs]
  exact abs_lt_of_sq_lt_sq (h1.trans_lt h) hr.le

theorem norm_compress_lt (hr : 0 < r) (u : Fin k → ℝ) : ‖compress r u‖ < r :=
  norm_lt_of_radialWeight_lt hr (radialWeight_compress_lt hr u)

theorem decompress_compress (hr : 0 < r) (u : Fin k → ℝ) : decompress r (compress r u) = u := by
  have h : 0 < 1 + radialWeight u := by linarith [radialWeight_nonneg' u]
  have e : r ^ 2 - radialWeight (compress r u) = (r / √(1 + radialWeight u)) ^ 2 := by
    rw [radialWeight_compress, div_pow, Real.sq_sqrt h.le]
    field_simp
    ring
  have hc : 0 < r / √(1 + radialWeight u) := div_pos hr (Real.sqrt_pos.mpr h)
  rw [decompress, e, Real.sqrt_sq hc.le, compress, inv_smul_smul₀ hc.ne']

theorem compress_decompress (hr : 0 < r) {v : Fin k → ℝ} (hv : radialWeight v < r ^ 2) :
    compress r (decompress r v) = v := by
  have h : 0 < r ^ 2 - radialWeight v := sub_pos.mpr hv
  have e : 1 + radialWeight (decompress r v) = (r / √(r ^ 2 - radialWeight v)) ^ 2 := by
    rw [decompress, radialWeight_smul, inv_pow, div_pow, Real.sq_sqrt h.le]
    field_simp
    ring
  have hc : 0 < r / √(r ^ 2 - radialWeight v) := div_pos hr (Real.sqrt_pos.mpr h)
  rw [compress, e, Real.sqrt_sq hc.le, decompress, smul_smul]
  have hs : √(r ^ 2 - radialWeight v) ≠ 0 := (Real.sqrt_pos.mpr h).ne'
  rw [show r / (r / √(r ^ 2 - radialWeight v)) * (√(r ^ 2 - radialWeight v))⁻¹ = 1 by
    field_simp [hr.ne'], one_smul]

theorem contDiff_compress (r : ℝ) : ContDiff ℝ ∞ (compress (k := k) r) := by
  have h : ∀ u : Fin k → ℝ, 1 + radialWeight u ≠ 0 := fun u =>
    (by linarith [radialWeight_nonneg' u] : (0 : ℝ) < 1 + radialWeight u).ne'
  have hs : ContDiff ℝ ∞ fun u : Fin k → ℝ => √(1 + radialWeight u) :=
    (contDiff_const.add contDiff_radialWeight').sqrt h
  exact (contDiff_const.div hs fun u => (Real.sqrt_pos.mpr
    (by linarith [radialWeight_nonneg' u])).ne').smul contDiff_id

def compressChart (k : ℕ) {r : ℝ} (hr : 0 < r) :
    OpenPartialHomeomorph (Fin k → ℝ) (Fin k → ℝ) where
  toFun := compress r
  invFun := decompress r
  source := univ
  target := {v | radialWeight v < r ^ 2}
  map_source' u _ := radialWeight_compress_lt hr u
  map_target' _ _ := mem_univ _
  left_inv' u _ := decompress_compress hr u
  right_inv' _ hv := compress_decompress hr hv
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_radialWeight continuous_const
  continuousOn_toFun := (contDiff_compress r).continuous.continuousOn
  continuousOn_invFun := by
    have h1 : ContinuousOn (fun v : Fin k → ℝ => (√(r ^ 2 - radialWeight v))⁻¹)
        {v | radialWeight v < r ^ 2} :=
      ContinuousOn.inv₀ (Real.continuous_sqrt.comp
        (continuous_const.sub continuous_radialWeight)).continuousOn
        fun v hv => (Real.sqrt_pos.mpr (sub_pos.mpr hv)).ne'
    exact h1.smul continuousOn_id

theorem smoothPair_compressChart (hr : 0 < r) :
    SmoothPair 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin k → ℝ) (compressChart k hr) := by
  refine ⟨(contDiff_compress r).contMDiff.contMDiffOn, ContDiffOn.contMDiffOn ?_⟩
  have hs : ContDiffOn ℝ ∞ (fun v : Fin k → ℝ => √(r ^ 2 - radialWeight v))
      {v | radialWeight v < r ^ 2} :=
    (contDiff_const.sub contDiff_radialWeight').contDiffOn.sqrt fun v hv => (sub_pos.mpr hv).ne'
  exact (hs.inv fun v hv => (Real.sqrt_pos.mpr (sub_pos.mpr hv)).ne').smul contDiffOn_id

end Compress

namespace Setting

variable {n k : ℕ} {M₁ M₂ M : Type*} [TopologicalSpace M₁] [TopologicalSpace M₂]
  [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M₁] [ChartedSpace (Fin n → ℝ) M₂]
  [ChartedSpace (Fin n → ℝ) M] [NeZero k] (S : Setting n k M₁ M₂ M)
  [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₁] [T2Space M₂] [T2Space M]

def disc₁ (r : ℝ) : Set M₁ := S.d₁ '' closedBall 0 r

def disc₂ (r : ℝ) : Set M₂ := S.d₂ '' closedBall 0 r

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₁] [T2Space M₂] [T2Space M] in
theorem isCompact_disc₁ {r : ℝ} (hr : r < 1) : IsCompact (S.disc₁ r) := by
  refine (isCompact_closedBall _ _).image_of_continuousOn (S.d₁.continuousOn.mono ?_)
  rw [S.d₁_source]
  exact closedBall_subset_ball hr

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₁] [T2Space M₂] [T2Space M] in
theorem isCompact_disc₂ {r : ℝ} (hr : r < 1) : IsCompact (S.disc₂ r) := by
  refine (isCompact_closedBall _ _).image_of_continuousOn (S.d₂.continuousOn.mono ?_)
  rw [S.d₂_source]
  exact closedBall_subset_ball hr

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₁] [T2Space M₂] [T2Space M] in
theorem mem_d₁_source {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ < 1) : z ∈ S.d₁.source := by
  rwa [S.d₁_source, mem_ball_zero_iff]

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₁] [T2Space M₂] [T2Space M] in
theorem mem_d₂_source {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ < 1) : z ∈ S.d₂.source := by
  rwa [S.d₂_source, mem_ball_zero_iff]

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₁] [T2Space M₂] [T2Space M] in
theorem mem_disc₁_iff {r : ℝ} (hr : r < 1) {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ < 1) :
    S.d₁ z ∈ S.disc₁ r ↔ ‖z‖ ≤ r := by
  constructor
  · rintro ⟨w, hw, e⟩
    rw [mem_closedBall_zero_iff] at hw
    rw [S.d₁.injOn (S.mem_d₁_source (hw.trans_lt hr)) (S.mem_d₁_source hz) e] at hw
    exact hw
  · exact fun h => ⟨z, mem_closedBall_zero_iff.mpr h, rfl⟩

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₁] [T2Space M₂] [T2Space M] in
theorem mem_disc₂_iff {r : ℝ} (hr : r < 1) {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ < 1) :
    S.d₂ z ∈ S.disc₂ r ↔ ‖z‖ ≤ r := by
  constructor
  · rintro ⟨w, hw, e⟩
    rw [mem_closedBall_zero_iff] at hw
    rw [S.d₂.injOn (S.mem_d₂_source (hw.trans_lt hr)) (S.mem_d₂_source hz) e] at hw
    exact hw
  · exact fun h => ⟨z, mem_closedBall_zero_iff.mpr h, rfl⟩

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₁] [T2Space M₂] [T2Space M] in
theorem mem_old₁_source {x : M₁} {r : ℝ} (hr : 0 ≤ r) (hx : x ∉ S.disc₁ r) :
    x ∈ S.old₁.source := by
  rw [S.old₁_source]
  exact fun h => hx ⟨0, mem_closedBall_self hr, h.symm⟩

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₁] [T2Space M₂] [T2Space M] in
theorem mem_old₂_source {x : M₂} {r : ℝ} (hr : 0 ≤ r) (hx : x ∉ S.disc₂ r) :
    x ∈ S.old₂.source := by
  rw [S.old₂_source]
  exact fun h => hx ⟨0, mem_closedBall_self hr, h.symm⟩

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₁] [T2Space M₂] [T2Space M] in
theorem d₁_mem_old₁_source {z : EuclideanSpace ℝ (Fin n)} (h0 : z ≠ 0) (h1 : ‖z‖ < 1) :
    S.d₁ z ∈ S.old₁.source := by
  rw [S.old₁_source]
  exact fun h => h0 (S.d₁.injOn (S.mem_d₁_source h1) (S.mem_d₁_source (by simp)) h)

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₁] [T2Space M₂] [T2Space M] in
theorem d₂_mem_old₂_source {z : EuclideanSpace ℝ (Fin n)} (h0 : z ≠ 0) (h1 : ‖z‖ < 1) :
    S.d₂ z ∈ S.old₂.source := by
  rw [S.old₂_source]
  exact fun h => h0 (S.d₂.injOn (S.mem_d₂_source h1) (S.mem_d₂_source (by simp)) h)

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₁] [T2Space M₂] [T2Space M] in
theorem old₁_eq_old₂ {z : EuclideanSpace ℝ (Fin n)} (h0 : z ≠ 0) (h1 : ‖z‖ < 1) :
    S.old₁ (S.d₁ z) = S.old₂ (S.d₂ (inversion z)) := by
  have hi := inversion_ne_zero h0 h1
  have hi1 : ‖inversion z‖ < 1 := by
    rw [norm_inversion h0 h1.le]
    linarith [norm_pos_iff.mpr h0]
  exact (S.glue _ (S.d₁_mem_old₁_source h0 h1) _ (S.d₂_mem_old₂_source hi hi1)).mpr
    ⟨z, h0, h1, rfl, rfl⟩

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₁] [T2Space M₂] [T2Space M] in
theorem cases_of_disc {a b : ℝ} (ha1 : a < 1) (hb1 : b < 1) (m : M) :
    (∃ x ∉ S.disc₁ a, S.old₁ x = m) ∨ (∃ x ∉ S.disc₂ b, S.old₂ x = m) ∨
      ∃ z, z ≠ 0 ∧ 1 - b ≤ ‖z‖ ∧ ‖z‖ ≤ a ∧ S.old₁ (S.d₁ z) = m := by
  have hm : m ∈ S.old₁.target ∪ S.old₂.target := S.cover ▸ mem_univ m
  have key : ∀ z : EuclideanSpace ℝ (Fin n), z ≠ 0 → ‖z‖ ≤ a → S.old₁ (S.d₁ z) = m →
      (∃ x ∉ S.disc₂ b, S.old₂ x = m) ∨
        ∃ z, z ≠ 0 ∧ 1 - b ≤ ‖z‖ ∧ ‖z‖ ≤ a ∧ S.old₁ (S.d₁ z) = m := by
    intro z h0 hz e
    have h1 : ‖z‖ < 1 := hz.trans_lt ha1
    by_cases c : 1 - b ≤ ‖z‖
    · exact Or.inr ⟨z, h0, c, hz, e⟩
    refine Or.inl ⟨S.d₂ (inversion z), fun hmem => ?_, (S.old₁_eq_old₂ h0 h1).symm.trans e⟩
    have hi1 : ‖inversion z‖ < 1 := by
      rw [norm_inversion h0 h1.le]
      linarith [norm_pos_iff.mpr h0]
    rw [S.mem_disc₂_iff hb1 hi1, norm_inversion h0 h1.le] at hmem
    exact c (by linarith)
  rcases hm with hm | hm
  · set x := S.old₁.symm m with hx
    have hxm : S.old₁ x = m := S.old₁.right_inv hm
    by_cases c : x ∈ S.disc₁ a
    · obtain ⟨z, hz, e⟩ := c
      rw [mem_closedBall_zero_iff] at hz
      have h0 : z ≠ 0 := by
        rintro rfl
        have h := S.old₁.map_target hm
        rw [S.old₁_source] at h
        exact h e.symm
      exact Or.inr (key z h0 hz (by rw [e, hxm]))
    · exact Or.inl ⟨x, c, hxm⟩
  · set y := S.old₂.symm m with hy
    have hym : S.old₂ y = m := S.old₂.right_inv hm
    by_cases c : y ∈ S.disc₂ b
    · obtain ⟨w, hw, e⟩ := c
      rw [mem_closedBall_zero_iff] at hw
      have h0 : w ≠ 0 := by
        rintro rfl
        have h := S.old₂.map_target hm
        rw [S.old₂_source] at h
        exact h e.symm
      have h1 : ‖w‖ < 1 := hw.trans_lt hb1
      have hi := inversion_ne_zero h0 h1
      have hin := norm_inversion h0 h1.le
      have hi1 : ‖inversion w‖ < 1 := by
        rw [hin]
        linarith [norm_pos_iff.mpr h0]
      have e' : S.old₁ (S.d₁ (inversion w)) = m := by
        rw [S.old₁_eq_old₂ hi hi1, inversion_inversion h0 h1, e, hym]
      by_cases d : ‖inversion w‖ ≤ a
      · exact Or.inr (Or.inr ⟨_, hi, by rw [hin]; linarith, d, e'⟩)
      refine Or.inl ⟨S.d₁ (inversion w), fun hmem => ?_, e'⟩
      exact d ((S.mem_disc₁_iff ha1 hi1).mp hmem)
    · exact Or.inr (Or.inl ⟨y, c, hym⟩)

def side₁ : Set M := S.old₁ '' (S.disc₁ (3 / 5))ᶜ

def side₂ : Set M := S.old₂ '' (S.disc₂ (3 / 5))ᶜ

def middle : Set M := S.old₁ '' (S.d₁ '' {z | 1 / 4 < ‖z‖ ∧ ‖z‖ < 3 / 4})

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₂] [T2Space M] in
theorem isOpen_side₁ : IsOpen S.side₁ :=
  S.old₁.isOpen_image_of_subset_source
    (S.isCompact_disc₁ (by norm_num)).isClosed.isOpen_compl
    fun _ hx => S.mem_old₁_source (by norm_num) hx

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₁] [T2Space M] in
theorem isOpen_side₂ : IsOpen S.side₂ :=
  S.old₂.isOpen_image_of_subset_source
    (S.isCompact_disc₂ (by norm_num)).isClosed.isOpen_compl
    fun _ hx => S.mem_old₂_source (by norm_num) hx

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₁] [T2Space M₂] [T2Space M] in
theorem isOpen_middle : IsOpen S.middle := by
  have hA : IsOpen {z : EuclideanSpace ℝ (Fin n) | 1 / 4 < ‖z‖ ∧ ‖z‖ < 3 / 4} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  refine S.old₁.isOpen_image_of_subset_source
    (S.d₁.isOpen_image_of_subset_source hA fun z hz => S.mem_d₁_source (hz.2.trans (by norm_num)))
    ?_
  rintro _ ⟨z, hz, rfl⟩
  exact S.d₁_mem_old₁_source (norm_pos_iff.mp (lt_trans (by norm_num) hz.1))
    (hz.2.trans (by norm_num))

open Classical in
def base (p : M × (Fin k → ℝ)) : Fin (n + k) → ℝ :=
  if p.1 ∈ S.side₁ then S.T₁ (S.old₁.symm p.1, p.2)
  else if p.1 ∈ S.side₂ then S.T₂ (S.old₂.symm p.1, p.2)
  else neckMap n k S.l S.h (S.d₁.symm (S.old₁.symm p.1), p.2)

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₁] [T2Space M₂] [T2Space M] in
theorem base_old₁ {x : M₁} (hx : x ∉ S.disc₁ (3 / 5)) (v : Fin k → ℝ) :
    S.base (S.old₁ x, v) = S.T₁ (x, v) := by
  have h : S.old₁ x ∈ S.side₁ := ⟨x, hx, rfl⟩
  rw [base, ite_eq_left h, S.old₁.left_inv (S.mem_old₁_source (by norm_num) hx)]

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₁] [T2Space M₂] [T2Space M] in
theorem old₂_notMem_side₁ {y : M₂} (hy : y ∉ S.disc₂ (3 / 5)) : S.old₂ y ∉ S.side₁ := by
  rintro ⟨x, hx, e⟩
  obtain ⟨z, h0, h1, rfl, rfl⟩ := (S.glue x (S.mem_old₁_source (by norm_num) hx) y
    (S.mem_old₂_source (by norm_num) hy)).mp e
  have hin := norm_inversion h0 h1.le
  have hi1 : ‖inversion z‖ < 1 := by
    rw [hin]
    linarith [norm_pos_iff.mpr h0]
  rw [mem_compl_iff, S.mem_disc₁_iff (by norm_num) h1, not_le] at hx
  rw [S.mem_disc₂_iff (by norm_num) hi1, not_le, hin] at hy
  linarith

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₁] [T2Space M₂] [T2Space M] in
theorem base_old₂ {y : M₂} (hy : y ∉ S.disc₂ (3 / 5)) (v : Fin k → ℝ) :
    S.base (S.old₂ y, v) = S.T₂ (y, v) := by
  have h : S.old₂ y ∈ S.side₂ := ⟨y, hy, rfl⟩
  rw [base, ite_eq_right (S.old₂_notMem_side₁ hy), ite_eq_left h,
    S.old₂.left_inv (S.mem_old₂_source (by norm_num) hy)]

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₁] [T2Space M₂] [T2Space M] in
theorem base_middle {z : EuclideanSpace ℝ (Fin n)} (hz : 1 / 4 < ‖z‖) (hz' : ‖z‖ < 3 / 4)
    {v : Fin k → ℝ} (hv : ‖v‖ < S.η) :
    S.base (S.old₁ (S.d₁ z), v) = neckMap n k S.l S.h (z, v) := by
  have h0 : z ≠ 0 := norm_pos_iff.mp (lt_trans (by norm_num) hz)
  have h1 : ‖z‖ < 1 := hz'.trans (by norm_num)
  by_cases c : 3 / 5 < ‖z‖
  · have hx : S.d₁ z ∉ S.disc₁ (3 / 5) := by
      rw [S.mem_disc₁_iff (by norm_num) h1]
      exact not_le.mpr c
    rw [S.base_old₁ hx, S.flat₁ z v hz' hv, neckMap_of_ge c.le]
  have hin := norm_inversion h0 h1.le
  have hi1 : ‖inversion z‖ < 1 := by
    rw [hin]
    linarith [norm_pos_iff.mpr h0]
  by_cases d : ‖z‖ < 2 / 5
  · have hy : S.d₂ (inversion z) ∉ S.disc₂ (3 / 5) := by
      rw [S.mem_disc₂_iff (by norm_num) hi1, not_le, hin]
      linarith
    rw [S.old₁_eq_old₂ h0 h1, S.base_old₂ hy,
      S.flat₂ _ v (by rw [hin]; linarith) hv, neckMap_of_le S.l_pos d.le]
  have hsrc := S.d₁_mem_old₁_source h0 h1
  have n1 : S.old₁ (S.d₁ z) ∉ S.side₁ := by
    rintro ⟨x, hx, e⟩
    rw [S.old₁.injOn (S.mem_old₁_source (by norm_num) hx) hsrc e] at hx
    exact hx ((S.mem_disc₁_iff (by norm_num) h1).mpr (not_lt.mp c))
  have n2 : S.old₁ (S.d₁ z) ∉ S.side₂ := by
    rintro ⟨y, hy, e⟩
    rw [S.old₁_eq_old₂ h0 h1] at e
    rw [S.old₂.injOn (S.mem_old₂_source (by norm_num) hy)
      (S.d₂_mem_old₂_source (inversion_ne_zero h0 h1) hi1) e] at hy
    refine hy ((S.mem_disc₂_iff (by norm_num) hi1).mpr ?_)
    rw [hin]
    linarith [not_lt.mp d]
  rw [base, ite_eq_right n1, ite_eq_right n2, S.old₁.left_inv hsrc,
    S.d₁.left_inv (S.mem_d₁_source h1)]

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₁] [T2Space M₂] [T2Space M] in
theorem cover_sides (m : M) : m ∈ S.side₁ ∨ m ∈ S.side₂ ∨
    ∃ z : EuclideanSpace ℝ (Fin n), 2 / 5 ≤ ‖z‖ ∧ ‖z‖ ≤ 3 / 5 ∧ S.old₁ (S.d₁ z) = m := by
  rcases S.cases_of_disc (a := 3 / 5) (b := 3 / 5) (by norm_num) (by norm_num) m with
    h | h | ⟨z, -, h1, h2, e⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨z, by linarith, h2, e⟩)

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₁] [T2Space M₂] [T2Space M] in
theorem smoothPair_T₁ [Nonempty M₁] :
    SmoothPair ((𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin (n + k) → ℝ)
      (S.T₁_emb.isOpenEmbedding.toOpenPartialHomeomorph S.T₁) :=
  smoothPair_of_isSmoothOpenEmbedding S.T₁_emb

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₁] [T2Space M₂] [T2Space M] in
theorem smoothPair_T₂ [Nonempty M₂] :
    SmoothPair ((𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin (n + k) → ℝ)
      (S.T₂_emb.isOpenEmbedding.toOpenPartialHomeomorph S.T₂) :=
  smoothPair_of_isSmoothOpenEmbedding S.T₂_emb

omit [NeZero k] in
theorem smoothPair_prod_refl {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [ChartedSpace (Fin n → ℝ) X] [ChartedSpace (Fin n → ℝ) Y] {e : OpenPartialHomeomorph X Y}
    (h : SmoothPair 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) e) :
    SmoothPair ((𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, Fin k → ℝ))
      ((𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, Fin k → ℝ))
      (e.prod (OpenPartialHomeomorph.refl (Fin k → ℝ))) :=
  ⟨(h.toFun.prodMap contMDiffOn_id), (h.invFun.prodMap contMDiffOn_id)⟩

def middleChart : OpenPartialHomeomorph (M × (Fin k → ℝ)) (Fin (n + k) → ℝ) :=
  ((S.old₁.symm.trans S.d₁.symm).prod (OpenPartialHomeomorph.refl (Fin k → ℝ))).transHomeomorph
    (coords n k).toHomeomorph

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₁] [T2Space M₂] [T2Space M] in
theorem smoothPair_middleChart :
    SmoothPair ((𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin (n + k) → ℝ)
      (S.middleChart (M₁ := M₁)) := by
  have h := S.old₁_smooth.symm.trans S.d₁_smooth.symm
  have hfst : ContMDiffOn ((𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, Fin k → ℝ))
      𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (fun p => (S.old₁.symm.trans S.d₁.symm) p.1)
      (S.middleChart (M₁ := M₁)).source :=
    h.toFun.comp contMDiffOn_fst fun p hp => hp.1
  have hsnd : ContMDiffOn ((𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin k → ℝ) ∞
      (fun p : M × (Fin k → ℝ) => p.2) (S.middleChart (M₁ := M₁)).source := contMDiffOn_snd
  refine ⟨?_, ?_⟩
  · exact (coords n k).contDiff.contMDiff.comp_contMDiffOn (hfst.prodMk_space hsnd)
  · have hc : ContMDiff 𝓘(ℝ, Fin (n + k) → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × (Fin k → ℝ)) ∞
        (coords n k).symm := (coords n k).symm.contDiff.contMDiff
    have h1 : ContMDiffOn 𝓘(ℝ, Fin (n + k) → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun y => (S.old₁.symm.trans S.d₁.symm).symm ((coords n k).symm y).1)
        (S.middleChart (M₁ := M₁)).target :=
      h.invFun.comp ((contDiff_fst.comp (coords n k).symm.contDiff).contMDiff.contMDiffOn)
        fun y hy => hy.1
    have h2 : ContMDiffOn 𝓘(ℝ, Fin (n + k) → ℝ) 𝓘(ℝ, Fin k → ℝ) ∞
        (fun y => ((coords n k).symm y).2) (S.middleChart (M₁ := M₁)).target :=
      (contDiff_snd.comp (coords n k).symm.contDiff).contMDiff.contMDiffOn
    exact h1.prodMk h2

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M] in
theorem exists_smoothPair_base [Nonempty M₁] [Nonempty M₂] (m : M) :
    ∃ e : OpenPartialHomeomorph (M × (Fin k → ℝ)) (Fin (n + k) → ℝ),
      SmoothPair ((𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin (n + k) → ℝ) e ∧
      (m, 0) ∈ e.source ∧ EqOn S.base e e.source := by
  rcases S.cover_sides m with hm | hm | ⟨z, hz1, hz2, rfl⟩
  · set e := ((smoothPair_prod_refl (k := k) S.old₁_smooth.symm).trans S.smoothPair_T₁) with he
    refine ⟨_, e.restr (S.isOpen_side₁.prod isOpen_univ), ?_, ?_⟩
    · obtain ⟨x, hx, rfl⟩ := hm
      refine ⟨⟨⟨?_, mem_univ _⟩, mem_univ _⟩, ⟨x, hx, rfl⟩, mem_univ _⟩
      exact S.old₁.map_source (S.mem_old₁_source (by norm_num) hx)
    · rintro ⟨m', v⟩ ⟨-, ⟨x, hx, rfl⟩, -⟩
      change S.base (S.old₁ x, v) = S.T₁ (S.old₁.symm (S.old₁ x), v)
      rw [S.base_old₁ hx, S.old₁.left_inv (S.mem_old₁_source (by norm_num) hx)]
  · set e := ((smoothPair_prod_refl (k := k) S.old₂_smooth.symm).trans S.smoothPair_T₂) with he
    refine ⟨_, e.restr (S.isOpen_side₂.prod isOpen_univ), ?_, ?_⟩
    · obtain ⟨y, hy, rfl⟩ := hm
      refine ⟨⟨⟨?_, mem_univ _⟩, mem_univ _⟩, ⟨y, hy, rfl⟩, mem_univ _⟩
      exact S.old₂.map_source (S.mem_old₂_source (by norm_num) hy)
    · rintro ⟨m', v⟩ ⟨-, ⟨y, hy, rfl⟩, -⟩
      change S.base (S.old₂ y, v) = S.T₂ (S.old₂.symm (S.old₂ y), v)
      rw [S.base_old₂ hy, S.old₂.left_inv (S.mem_old₂_source (by norm_num) hy)]
  · have h0 : z ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hz1)
    have h1 : ‖z‖ < 1 := hz2.trans_lt (by norm_num)
    obtain ⟨L, hL⟩ := exists_fderiv_neckMap (n := n) (k := k) S.l_pos S.h_pos h0 h1
    set U : Set (Fin (n + k) → ℝ) := {w | ((coords n k).symm w).1 ≠ 0} with hU
    have hUo : IsOpen U :=
      isOpen_ne.preimage (continuous_fst.comp (coords n k).symm.continuous)
    have hfU : ContDiffOn ℝ ∞ (neckMap n k S.l S.h ∘ (coords n k).symm) U :=
      (contDiffOn_neckMap S.l_pos S.h_pos).comp (coords n k).symm.contDiff.contDiffOn
        fun _ hw => hw
    have hzU : coords n k (z, 0) ∈ U := by
      change ((coords n k).symm (coords n k (z, 0))).1 ≠ 0
      rwa [(coords n k).symm_apply_apply]
    obtain ⟨e₂, he₂, hs, -, hc⟩ := exists_smoothPair_of_fderiv _ U hUo hfU hzU L hL
    set W : Set (M × (Fin k → ℝ)) := S.middle ×ˢ ball 0 S.η with hW
    have hWo : IsOpen W := S.isOpen_middle.prod isOpen_ball
    refine ⟨_, ((S.smoothPair_middleChart (M₁ := M₁)).trans he₂).restr hWo, ?_, ?_⟩
    · have hx := S.d₁_mem_old₁_source h0 h1
      have hsym : (S.old₁.symm.trans S.d₁.symm) (S.old₁ (S.d₁ z)) = z := by
        change S.d₁.symm (S.old₁.symm (S.old₁ (S.d₁ z))) = z
        rw [S.old₁.left_inv hx, S.d₁.left_inv (S.mem_d₁_source h1)]
      refine ⟨⟨⟨⟨S.old₁.map_source hx, ?_⟩, mem_univ _⟩, ?_⟩,
        ⟨_, ⟨z, ⟨lt_of_lt_of_le (by norm_num) hz1, hz2.trans_lt (by norm_num)⟩, rfl⟩, rfl⟩,
          mem_ball_self S.η_pos⟩
      · change S.old₁.symm (S.old₁ (S.d₁ z)) ∈ S.d₁.target
        rw [S.old₁.left_inv hx]
        exact S.d₁.map_source (S.mem_d₁_source h1)
      · change coords n k ((S.old₁.symm.trans S.d₁.symm) (S.old₁ (S.d₁ z)), 0) ∈ e₂.source
        rwa [hsym]
    · rintro ⟨m', v⟩ ⟨-, ⟨_, ⟨w, hw, rfl⟩, rfl⟩, hv⟩
      have hx := S.d₁_mem_old₁_source (norm_pos_iff.mp (lt_trans (by norm_num) hw.1))
        (hw.2.trans (by norm_num))
      have hsym : (S.old₁.symm.trans S.d₁.symm) (S.old₁ (S.d₁ w)) = w := by
        change S.d₁.symm (S.old₁.symm (S.old₁ (S.d₁ w))) = w
        rw [S.old₁.left_inv hx, S.d₁.left_inv (S.mem_d₁_source (hw.2.trans (by norm_num)))]
      change S.base (S.old₁ (S.d₁ w), v) =
        e₂ (coords n k ((S.old₁.symm.trans S.d₁.symm) (S.old₁ (S.d₁ w)), v))
      rw [hsym, hc, S.base_middle hw.1 hw.2 (mem_ball_zero_iff.mp hv), comp_apply,
        (coords n k).symm_apply_apply]

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₁] [T2Space M₂] [T2Space M] in
theorem injective_base_zero : Injective fun m : M => S.base (m, 0) := by
  have hsmall : ‖(0 : Fin k → ℝ)‖ < S.η := by simpa using S.η_pos
  have hmid : ∀ z : EuclideanSpace ℝ (Fin n), 2 / 5 ≤ ‖z‖ → ‖z‖ ≤ 3 / 5 →
      S.base (S.old₁ (S.d₁ z), 0) =
        coords n k ((radius S.l ‖z‖ / ‖z‖) • z, Pi.single 0 (height S.h ‖z‖)) := by
    intro z h1 h2
    rw [S.base_middle (lt_of_lt_of_le (by norm_num) h1) (h2.trans_lt (by norm_num)) hsmall]
    have e : thicken S.l S.h (‖z‖, (0 : Fin k → ℝ) 0) = (radius S.l ‖z‖, height S.h ‖z‖) :=
      thicken_zero _ _ _
    simp only [neckMap, e]
    rfl
  have hnorm : ∀ z : EuclideanSpace ℝ (Fin n), 2 / 5 ≤ ‖z‖ → ‖z‖ ≤ 3 / 5 →
      ‖(radius S.l ‖z‖ / ‖z‖) • z‖ = radius S.l ‖z‖ := by
    intro z h1 h2
    have h0 : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) h1
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg (radius_pos S.l_pos h0
      (h2.trans_lt (by norm_num))).le h0.le), div_mul_cancel₀ _ h0.ne']
  have hm1 : ∀ z : EuclideanSpace ℝ (Fin n), 2 / 5 ≤ ‖z‖ → ‖z‖ ≤ 3 / 5 →
      ∀ x ∉ S.disc₁ (3 / 5), S.base (S.old₁ (S.d₁ z), 0) ≠ S.T₁ (x, 0) := by
    intro z h1 h2 x hx e
    rw [hmid z h1 h2] at e
    have hr := radius_le S.l_le h1 h2
    have hmem := S.sep₁ x _ (height S.h ‖z‖) (by rw [hnorm z h1 h2]; linarith)
      (height_mem S.h_pos.le _) e.symm
    obtain ⟨w, hw, rfl⟩ := hmem
    rw [mem_ball_zero_iff] at hw
    have e2 := S.flat₁ w 0 hw hsmall
    rw [e2] at e
    have h3 := (coords n k).injective e
    obtain ⟨h4, -⟩ := Prod.mk.inj h3
    refine hx ((S.mem_disc₁_iff (by norm_num) (hw.trans (by norm_num))).mpr ?_)
    rw [← h4, hnorm z h1 h2]
    exact hr
  have hm2 : ∀ z : EuclideanSpace ℝ (Fin n), 2 / 5 ≤ ‖z‖ → ‖z‖ ≤ 3 / 5 →
      ∀ y ∉ S.disc₂ (3 / 5), S.base (S.old₁ (S.d₁ z), 0) ≠ S.T₂ (y, 0) := by
    intro z h1 h2 y hy e
    rw [hmid z h1 h2] at e
    have hlow := S.low₂ y
    rw [← e, (coords n k).symm_apply_apply] at hlow
    simp only [Pi.single_eq_same] at hlow
    have hτ : ‖z‖ < 1 / 2 := by
      refine lt_of_not_ge fun c => ?_
      have := height_monotone S.h_pos.le c
      rw [height_half] at this
      linarith [S.h_pos]
    have hr : radius S.l ‖z‖ = S.l * (1 - ‖z‖) := radius_of_le hτ.le
    have hr' : radius S.l ‖z‖ ≤ 3 * S.l / 5 := by
      rw [hr]
      have := mul_le_mul_of_nonneg_left (show 1 - ‖z‖ ≤ 3 / 5 by linarith) S.l_pos.le
      linarith
    have hmem := S.sep₂ y _ (height S.h ‖z‖) (by rw [hnorm z h1 h2]; linarith [S.l_pos])
      (height_mem S.h_pos.le _) e.symm
    obtain ⟨w, hw, rfl⟩ := hmem
    rw [mem_ball_zero_iff] at hw
    have e2 := S.flat₂ w 0 hw hsmall
    rw [e2] at e
    obtain ⟨h4, h5⟩ := Prod.mk.inj ((coords n k).injective e)
    have h6 := congrFun h5 0
    simp only [Pi.single_eq_same, update_self, Pi.zero_apply, sub_zero] at h6
    have h7 : ‖z‖ = 2 / 5 ∨ 2 / 5 < ‖z‖ := h1.eq_or_lt.imp Eq.symm id
    have h8 : ‖z‖ ≤ 2 / 5 := by
      refine le_of_not_gt fun c => ?_
      have := height_strictMonoOn S.h_pos (left_mem_Icc.mpr (by norm_num)) ⟨c.le, h2⟩ c
      rw [h6, height_of_le le_rfl] at this
      exact lt_irrefl _ this
    have h9 : radius S.l ‖z‖ = S.l * ‖w‖ := by
      rw [← hnorm z h1 h2, h4, norm_smul, Real.norm_of_nonneg S.l_pos.le]
    rw [hr] at h9
    have h10 := mul_left_cancel₀ S.l_pos.ne' h9
    refine hy ((S.mem_disc₂_iff (by norm_num) (hw.trans (by norm_num))).mpr ?_)
    linarith
  have h12 : ∀ x ∉ S.disc₁ (3 / 5), ∀ y ∉ S.disc₂ (3 / 5),
      S.base (S.old₁ x, 0) ≠ S.base (S.old₂ y, 0) := fun x hx y hy => by
    rw [S.base_old₁ hx, S.base_old₂ hy]
    exact S.disj x y
  intro a b hab
  change S.base (a, 0) = S.base (b, 0) at hab
  rcases S.cover_sides a with ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨z, hz1, hz2, rfl⟩ <;>
    rcases S.cover_sides b with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ | ⟨w, hw1, hw2, rfl⟩
  · rw [S.base_old₁ hx, S.base_old₁ hy] at hab
    rw [(Prod.mk.inj (S.T₁_emb.isOpenEmbedding.injective hab)).1]
  · exact absurd hab (h12 x hx y hy)
  · rw [S.base_old₁ hx] at hab
    exact absurd hab.symm (hm1 w hw1 hw2 x hx)
  · exact absurd hab.symm (h12 y hy x hx)
  · rw [S.base_old₂ hx, S.base_old₂ hy] at hab
    rw [(Prod.mk.inj (S.T₂_emb.isOpenEmbedding.injective hab)).1]
  · rw [S.base_old₂ hx] at hab
    exact absurd hab.symm (hm2 w hw1 hw2 x hx)
  · rw [S.base_old₁ hy] at hab
    exact absurd hab (hm1 z hz1 hz2 y hy)
  · rw [S.base_old₂ hy] at hab
    exact absurd hab (hm2 z hz1 hz2 y hy)
  · rw [hmid z hz1 hz2, hmid w hw1 hw2] at hab
    obtain ⟨h4, h5⟩ := Prod.mk.inj ((coords n k).injective hab)
    have h6 := congrFun h5 0
    simp only [Pi.single_eq_same] at h6
    have h7 := congrArg norm h4
    rw [hnorm z hz1 hz2, hnorm w hw1 hw2] at h7
    have h8 : ‖z‖ = ‖w‖ := profile_injective S.l_pos S.h_pos (Prod.ext h7 h6)
    have h0 : 0 < ‖w‖ := lt_of_lt_of_le (by norm_num) hw1
    rw [h8] at h4
    have hc : radius S.l ‖w‖ / ‖w‖ ≠ 0 := div_ne_zero
      (radius_pos S.l_pos h0 (hw2.trans_lt (by norm_num))).ne' h0.ne'
    rw [smul_right_injective _ hc h4]

omit [CompactSpace M₁] [CompactSpace M₂] [T2Space M] in
theorem exists_radius_base [Nonempty M₁] [Nonempty M₂] :
    ∃ r > 0, InjOn S.base (univ ×ˢ closedBall 0 r) ∧ ∀ m v, ‖v‖ ≤ r →
      ∃ e : OpenPartialHomeomorph (M × (Fin k → ℝ)) (Fin (n + k) → ℝ),
        SmoothPair ((𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin (n + k) → ℝ) e ∧
        (m, v) ∈ e.source ∧ EqOn S.base e e.source := by
  set L : Set (M × (Fin k → ℝ)) := {p | ∃ e : OpenPartialHomeomorph (M × (Fin k → ℝ))
      (Fin (n + k) → ℝ), SmoothPair ((𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, Fin k → ℝ))
        𝓘(ℝ, Fin (n + k) → ℝ) e ∧ p ∈ e.source ∧ EqOn S.base e e.source} with hL
  have hLo : IsOpen L := isOpen_iff_forall_mem_open.mpr fun p ⟨e, he, hp, heq⟩ =>
    ⟨e.source, fun q hq => ⟨e, he, hq, heq⟩, e.open_source, hp⟩
  have h0L : ∀ m : M, (m, 0) ∈ L := fun m => S.exists_smoothPair_base m
  set Z : Set (M × (Fin k → ℝ)) := univ ×ˢ {0} with hZ
  have hZc : IsCompact Z := isCompact_univ.prod isCompact_singleton
  have hinj : InjOn S.base Z := by
    rintro ⟨a, u⟩ ⟨-, hu⟩ ⟨b, v⟩ ⟨-, hv⟩ e
    rw [mem_singleton_iff] at hu hv
    subst hu hv
    rw [S.injective_base_zero e]
  have hloc : ∀ p ∈ Z, ∃ e : OpenPartialHomeomorph (M × (Fin k → ℝ)) (Fin (n + k) → ℝ),
      p ∈ e.source ∧ EqOn S.base e e.source := by
    rintro ⟨m, v⟩ ⟨-, hv⟩
    rw [mem_singleton_iff] at hv
    subst hv
    obtain ⟨e, -, hp, heq⟩ := h0L m
    exact ⟨e, hp, heq⟩
  obtain ⟨U, hU, hZU, hinjU⟩ := hinj.exists_isOpen_superset hZc
    (fun p hp => by
      obtain ⟨e, hpe, heq⟩ := hloc p hp
      exact (e.continuousAt hpe).congr
        (heq.eventuallyEq_of_mem (e.open_source.mem_nhds hpe)).symm)
    fun p hp => by
      obtain ⟨e, hpe, heq⟩ := hloc p hp
      exact ⟨e.source, e.open_source.mem_nhds hpe, e.injOn.congr heq.symm⟩
  obtain ⟨r, hr, h⟩ := exists_tube_of_isCompact (X := M) (V := Fin k → ℝ) (hU.inter hLo)
    fun m => ⟨hZU ⟨mem_univ _, rfl⟩, h0L m⟩
  refine ⟨r, hr, hinjU.mono ?_, fun m v hv => (h m v hv).2⟩
  rintro ⟨m, v⟩ ⟨-, hv⟩
  exact (h m v (mem_closedBall_zero_iff.mp hv)).1

def region (ε : ℝ) : Set (Fin (n + k) → ℝ) :=
  coords n k '' {p | ‖p.1‖ < 13 / 20 ∧ -S.h - ε < p.2 0 ∧ p.2 0 < ε ∧
    (‖p.1‖ < 7 * S.l / 10 ∨ -(3 * S.h / 4) < p.2 0) ∧ ‖update p.2 0 0‖ < ε}

def hull (ε : ℝ) : Set (Fin (n + k) → ℝ) :=
  coords n k '' {p | ‖p.1‖ ≤ 13 / 20 ∧ -S.h - ε ≤ p.2 0 ∧ p.2 0 ≤ ε ∧
    (‖p.1‖ ≤ 7 * S.l / 10 ∨ -(3 * S.h / 4) ≤ p.2 0) ∧ ‖update p.2 0 0‖ ≤ ε}

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₁] [T2Space M₂] [T2Space M] in
theorem isOpen_region (ε : ℝ) : IsOpen (S.region ε) := by
  refine (coords n k).toHomeomorph.isOpenMap _ ?_
  have c0 : Continuous fun p : EuclideanSpace ℝ (Fin n) × (Fin k → ℝ) => p.2 0 :=
    (continuous_apply 0).comp continuous_snd
  have c1 : Continuous fun p : EuclideanSpace ℝ (Fin n) × (Fin k → ℝ) => ‖p.1‖ :=
    continuous_norm.comp continuous_fst
  have c2 : Continuous fun p : EuclideanSpace ℝ (Fin n) × (Fin k → ℝ) => ‖update p.2 0 0‖ :=
    continuous_norm.comp (continuous_snd.update 0 continuous_const)
  exact (isOpen_lt c1 continuous_const).inter ((isOpen_lt continuous_const c0).inter
    ((isOpen_lt c0 continuous_const).inter (((isOpen_lt c1 continuous_const).union
      (isOpen_lt continuous_const c0)).inter (isOpen_lt c2 continuous_const))))

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₁] [T2Space M₂] [T2Space M] in
theorem region_subset_hull (ε : ℝ) : S.region ε ⊆ S.hull ε :=
  image_mono fun _ ⟨h1, h2, h3, h4, h5⟩ =>
    ⟨h1.le, h2.le, h3.le, h4.imp le_of_lt le_of_lt, h5.le⟩

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₁] [T2Space M₂] [T2Space M] in
theorem hull_mono {a b : ℝ} (hab : a ≤ b) : S.hull a ⊆ S.hull b :=
  image_mono fun _ ⟨h1, h2, h3, h4, h5⟩ =>
    ⟨h1, by linarith, h3.trans hab, h4, h5.trans hab⟩

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₁] [T2Space M₂] [T2Space M] in
theorem isCompact_hull (ε : ℝ) : IsCompact (S.hull ε) := by
  refine IsCompact.image ?_ (coords n k).continuous
  have c0 : Continuous fun p : EuclideanSpace ℝ (Fin n) × (Fin k → ℝ) => p.2 0 :=
    (continuous_apply 0).comp continuous_snd
  have c1 : Continuous fun p : EuclideanSpace ℝ (Fin n) × (Fin k → ℝ) => ‖p.1‖ :=
    continuous_norm.comp continuous_fst
  have c2 : Continuous fun p : EuclideanSpace ℝ (Fin n) × (Fin k → ℝ) => ‖update p.2 0 0‖ :=
    continuous_norm.comp (continuous_snd.update 0 continuous_const)
  refine ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (13 / 20)).prod
    (isCompact_closedBall (0 : Fin k → ℝ) (|S.h| + |ε|))).of_isClosed_subset ?_ ?_
  · exact (isClosed_le c1 continuous_const).inter ((isClosed_le continuous_const c0).inter
      ((isClosed_le c0 continuous_const).inter (((isClosed_le c1 continuous_const).union
        (isClosed_le continuous_const c0)).inter (isClosed_le c2 continuous_const))))
  · rintro ⟨z, u⟩ ⟨h1, h2, h3, -, h5⟩
    refine ⟨mem_closedBall_zero_iff.mpr h1, mem_closedBall_zero_iff.mpr ?_⟩
    refine (pi_norm_le_iff_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))).mpr fun i => ?_
    rw [Real.norm_eq_abs]
    by_cases hi : i = 0
    · subst hi
      rw [abs_le]
      have := le_abs_self S.h
      have := le_abs_self ε
      have := abs_nonneg S.h
      have := abs_nonneg ε
      constructor <;> linarith
    · have := (norm_le_pi_norm (update u 0 0) i).trans h5
      rw [update_of_ne hi, Real.norm_eq_abs] at this
      linarith [le_abs_self ε, abs_nonneg S.h]

omit [CompactSpace M₁] [CompactSpace M₂] [CompactSpace M] [T2Space M₁] [T2Space M₂] [T2Space M] in
theorem exists_hull_disjoint {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {T : X → (Fin (n + k) → ℝ)} (hT : Continuous T) {C : Set X} (hC : IsClosed C)
    (h0 : ∀ x ∈ C, ∀ z u, T x = coords n k (z, u) → ‖z‖ ≤ 13 / 20 → -S.h ≤ u 0 → u 0 ≤ 0 →
      (‖z‖ ≤ 7 * S.l / 10 ∨ -(3 * S.h / 4) ≤ u 0) → update u 0 0 = 0 → False) :
    ∃ ε > 0, ∀ x ∈ C, T x ∉ S.hull ε := by
  set t : ℕ → Set X := fun i => C ∩ T ⁻¹' S.hull (1 / (i + 1)) with ht
  have htc : ∀ i, IsClosed (t i) := fun i =>
    hC.inter ((S.isCompact_hull _).isClosed.preimage hT)
  have hmono : ∀ i, t (i + 1) ⊆ t i := fun i => by
    refine inter_subset_inter_right _ (preimage_mono (S.hull_mono ?_))
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  by_contra hcon
  have hne : ∀ i, (t i).Nonempty := fun i => by
    by_contra he
    exact hcon ⟨1 / (i + 1), by positivity, fun x hx hm => he ⟨x, hx, hm⟩⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t hmono hne
    (htc 0).isCompact htc
  rw [mem_iInter] at hx
  set p := (coords n k).symm (T x) with hp
  have hpx : T x = coords n k (p.1, p.2) := ((coords n k).apply_symm_apply _).symm
  have hb : ∀ i : ℕ, ‖p.1‖ ≤ 13 / 20 ∧ -S.h - 1 / (i + 1) ≤ p.2 0 ∧ p.2 0 ≤ 1 / (i + 1) ∧
      (‖p.1‖ ≤ 7 * S.l / 10 ∨ -(3 * S.h / 4) ≤ p.2 0) ∧ ‖update p.2 0 0‖ ≤ 1 / (i + 1) := by
    intro i
    obtain ⟨q, hq, e⟩ := (hx i).2
    have : q = p := by
      rw [hp, ← e, (coords n k).symm_apply_apply]
    exact this ▸ hq
  have hlim : Tendsto (fun i : ℕ => (1 : ℝ) / (i + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h1 : -S.h ≤ p.2 0 := by
    have h : Tendsto (fun i : ℕ => -S.h - 1 / (i + 1)) atTop (𝓝 (-S.h - 0)) :=
      tendsto_const_nhds.sub hlim
    rw [sub_zero] at h
    exact le_of_tendsto' h fun i => (hb i).2.1
  have h2 : p.2 0 ≤ 0 := ge_of_tendsto' hlim fun i => (hb i).2.2.1
  have h3 : update p.2 0 0 = 0 :=
    norm_le_zero_iff.mp (ge_of_tendsto' hlim fun i => (hb i).2.2.2.2)
  exact h0 x (hx 0).1 p.1 p.2 hpx (hb 0).1 h1 h2 (hb 0).2.2.2.1 h3

omit [T2Space M] in
theorem exists_neck [Nonempty M₁] [Nonempty M₂] [NeZero (n + k)]
    (D₁ D₂ : Data (n + k) k) (hD₁ : D₁ = Data.ofTube S.T₁ S.T₁_emb.isOpenEmbedding)
    (hD₂ : D₂ = Data.ofTube S.T₂ S.T₂_emb.isOpenEmbedding) :
    ∃ F : M × (Fin k → ℝ) → (Fin (n + k) → ℝ), ∃ hF : IsSmoothOpenEmbedding
        ((𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin (n + k) → ℝ) F,
      ∃ r > 0, r ≤ S.η ∧ (∀ y ∉ S.disc₁ (3 / 5), ∀ u, F (S.old₁ y, u) = S.T₁ (y, compress r u)) ∧
        ∃ (U₁ U₂ : Set (Fin (n + k) → ℝ)) (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
          (hZ₁ : D₁.zeros ⊆ U₁) (hZ₂ : D₂.zeros ⊆ U₂)
          (hd : Disjoint (D₁.restrict U₁ hU₁ hZ₁).dom (D₂.restrict U₂ hU₂ hZ₂).dom),
          (Data.ofTube F hF.isOpenEmbedding).cls =
            ((D₁.restrict U₁ hU₁ hZ₁).union (D₂.restrict U₂ hU₂ hZ₂) hd).cls := by
  classical
  have hl := S.l_pos
  have hl2 := S.l_le
  have hh := S.h_pos
  have hh2 := S.h_le
  obtain ⟨rr, hrrc, hrr1, hrr0, hrrγ, hrrz⟩ := exists_neckFunction hl hl2 hh
  obtain ⟨δ, hδ, hsign⟩ := exists_sign hl hl2 hh hrrc hrr1 hrrz
  have hfar₁ : IsClosed (S.d₁ '' ball 0 (3 / 4))ᶜ :=
    (S.d₁.isOpen_image_of_subset_source isOpen_ball
      (by rw [S.d₁_source]; exact ball_subset_ball (by norm_num))).isClosed_compl
  have hfar₂ : IsClosed (S.d₂ '' ball 0 (3 / 4))ᶜ :=
    (S.d₂.isOpen_image_of_subset_source isOpen_ball
      (by rw [S.d₂_source]; exact ball_subset_ball (by norm_num))).isClosed_compl
  have hc₁ : Continuous fun x => S.T₁ (x, 0) :=
    S.T₁_emb.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)
  have hc₂ : Continuous fun x => S.T₂ (x, 0) :=
    S.T₂_emb.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)
  have hsingle : ∀ u : Fin k → ℝ, update u 0 0 = 0 → u = Pi.single 0 (u 0) := by
    intro u hu
    funext i
    by_cases hi : i = 0
    · subst hi
      simp
    · have := congrFun hu i
      rw [update_of_ne hi] at this
      rw [Pi.single_eq_of_ne hi]
      exact this
  obtain ⟨ε₁, hε₁, hav₁⟩ := S.exists_hull_disjoint hc₁ hfar₁ fun x hx z u e hz h0 h1 _ hu => by
    rw [hsingle u hu] at e
    exact hx (S.sep₁ x z (u 0) hz ⟨h0, h1⟩ e)
  obtain ⟨ε₂, hε₂, hav₂⟩ := S.exists_hull_disjoint hc₂ hfar₂ fun x hx z u e _ h0 h1 h2 hu => by
    rcases h2 with h2 | h2
    · rw [hsingle u hu] at e
      exact hx (S.sep₂ x z (u 0) h2 ⟨h0, h1⟩ e)
    · have h := S.low₂ x
      rw [e, (coords n k).symm_apply_apply] at h
      change u 0 < _ at h
      linarith
  set ε := min ε₁ ε₂ with hε
  have hεpos : 0 < ε := lt_min hε₁ hε₂
  obtain ⟨r₁, hr₁, hav₁'⟩ := exists_tube_avoid (V := Fin k → ℝ)
    S.T₁_emb.isOpenEmbedding.continuous hfar₁.isCompact (S.isCompact_hull ε).isClosed
    fun x hx hm => hav₁ x hx (S.hull_mono (min_le_left _ _) hm)
  obtain ⟨r₂, hr₂, hav₂'⟩ := exists_tube_avoid (V := Fin k → ℝ)
    S.T₂_emb.isOpenEmbedding.continuous hfar₂.isCompact (S.isCompact_hull ε).isClosed
    fun x hx hm => hav₂ x hx (S.hull_mono (min_le_right _ _) hm)
  obtain ⟨r₃, hr₃, hdisj⟩ : ∃ r > 0, ∀ x y (u v : Fin k → ℝ), ‖u‖ ≤ r → ‖v‖ ≤ r →
      S.T₁ (x, u) ≠ S.T₂ (y, v) := by
    obtain ⟨r, hr, h⟩ := exists_tube_of_isCompact (X := M₁ × M₂)
      (V := (Fin k → ℝ) × (Fin k → ℝ))
      (S := {p | S.T₁ (p.1.1, p.2.1) ≠ S.T₂ (p.1.2, p.2.2)})
      (isOpen_ne_fun (S.T₁_emb.isOpenEmbedding.continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd)))
        (S.T₂_emb.isOpenEmbedding.continuous.comp
          ((continuous_snd.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))))
      fun p => S.disj p.1 p.2
    exact ⟨r, hr, fun x y u v hu hv => h (x, y) (u, v) (max_le hu hv)⟩
  obtain ⟨r₄, hr₄, hinj, hloc⟩ := S.exists_radius_base
  set r := min (min (min r₁ r₂) (min r₃ r₄))
    (min (min (S.η / 2) δ) (min (S.h / 10) (S.l / 100))) with hr
  have hrpos : 0 < r := by
    have := S.η_pos
    refine lt_min (lt_min (lt_min hr₁ hr₂) (lt_min hr₃ hr₄)) (lt_min (lt_min ?_ hδ)
      (lt_min ?_ ?_)) <;> linarith
  have hrr₁ : r ≤ r₁ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hrr₂ : r ≤ r₂ := (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrr₃ : r ≤ r₃ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrr₄ : r ≤ r₄ := (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrη : r < S.η := by
    refine lt_of_le_of_lt ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))) ?_
    linarith [S.η_pos]
  have hrδ : r ≤ δ := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hrh : r ≤ S.h / 10 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrl : r ≤ S.l / 100 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  set F : M × (Fin k → ℝ) → (Fin (n + k) → ℝ) := fun p => S.base (p.1, compress r p.2) with hFdef
  have hcomp : ∀ u : Fin k → ℝ, ‖compress r u‖ < r := fun u => norm_compress_lt hrpos u
  have hFinj : Injective F := by
    intro p q e
    have h := hinj (x₁ := (p.1, compress r p.2))
      ⟨mem_univ _, mem_closedBall_zero_iff.mpr ((hcomp _).le.trans hrr₄)⟩
      (x₂ := (q.1, compress r q.2))
      ⟨mem_univ _, mem_closedBall_zero_iff.mpr ((hcomp _).le.trans hrr₄)⟩ e
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    refine Prod.ext h1 ?_
    have := congrArg (decompress r) h2
    rwa [decompress_compress hrpos, decompress_compress hrpos] at this
  have hchart : SmoothPair ((𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, Fin k → ℝ))
      ((𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, Fin k → ℝ))
      ((OpenPartialHomeomorph.refl M).prod (compressChart k hrpos)) :=
    ⟨contMDiffOn_id.prodMap (smoothPair_compressChart hrpos).toFun,
      contMDiffOn_id.prodMap (smoothPair_compressChart hrpos).invFun⟩
  have hFloc : ∀ p, ∃ e : OpenPartialHomeomorph (M × (Fin k → ℝ)) (Fin (n + k) → ℝ),
      SmoothPair ((𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin (n + k) → ℝ) e ∧
      p ∈ e.source ∧ EqOn F e e.source := by
    intro p
    obtain ⟨e, he, hm, heq⟩ := hloc p.1 (compress r p.2) ((hcomp _).le.trans hrr₄)
    refine ⟨_, hchart.trans he, ⟨⟨mem_univ _, mem_univ _⟩, hm⟩, fun q hq => ?_⟩
    exact heq hq.2
  have hFemb : IsOpenEmbedding F := by
    have hcont : Continuous F := continuous_iff_continuousAt.mpr fun p => by
      obtain ⟨e, -, hp, heq⟩ := hFloc p
      exact (e.continuousAt hp).congr (heq.eventuallyEq_of_mem (e.open_source.mem_nhds hp)).symm
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hFinj fun V hV => ?_
    refine isOpen_iff_forall_mem_open.mpr ?_
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨e, -, hpe, heq⟩ := hFloc p
    refine ⟨e '' (e.source ∩ V), ?_, e.isOpen_image_of_subset_source
      (e.open_source.inter hV) inter_subset_left, ⟨p, ⟨hpe, hp⟩, (heq hpe).symm⟩⟩
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, hq.2, heq hq.1⟩
  have hF : IsSmoothOpenEmbedding ((𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, Fin k → ℝ))
      𝓘(ℝ, Fin (n + k) → ℝ) F := ⟨hFemb, fun p => by
    obtain ⟨e, he, hp, heq⟩ := hFloc p
    exact he.isLocalDiffeomorphAt heq hp⟩
  have hsmallη : ∀ v : Fin k → ℝ, ‖v‖ < r → ‖v‖ < S.η := fun v hv => hv.trans hrη
  set B : Set (Fin k → ℝ) := ball 0 r with hB
  set U₁ := S.T₁ '' (univ ×ˢ B) with hU₁def
  set U₂ := S.T₂ '' (univ ×ˢ B) with hU₂def
  have hU₁ : IsOpen U₁ :=
    S.T₁_emb.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  have hU₂ : IsOpen U₂ :=
    S.T₂_emb.isOpenEmbedding.isOpenMap _ (isOpen_univ.prod isOpen_ball)
  have hB0 : (0 : Fin k → ℝ) ∈ B := mem_ball_self hrpos
  have hz₁ : D₁.zeros = range fun x => S.T₁ (x, 0) := by rw [hD₁, Data.ofTube_zeros]
  have hz₂ : D₂.zeros = range fun x => S.T₂ (x, 0) := by rw [hD₂, Data.ofTube_zeros]
  have hm₁ : ∀ p, D₁.map (S.T₁ p) = p.2 := fun p => by rw [hD₁, Data.ofTube_map]
  have hm₂ : ∀ p, D₂.map (S.T₂ p) = p.2 := fun p => by rw [hD₂, Data.ofTube_map]
  have hZ₁ : D₁.zeros ⊆ U₁ := by
    rw [hz₁]
    rintro _ ⟨x, rfl⟩
    exact ⟨(x, 0), ⟨mem_univ _, hB0⟩, rfl⟩
  have hZ₂ : D₂.zeros ⊆ U₂ := by
    rw [hz₂]
    rintro _ ⟨x, rfl⟩
    exact ⟨(x, 0), ⟨mem_univ _, hB0⟩, rfl⟩
  have hUd : Disjoint U₁ U₂ := by
    refine disjoint_left.mpr ?_
    rintro _ ⟨p, ⟨-, hp⟩, rfl⟩ ⟨q, ⟨-, hq⟩, e⟩
    exact hdisj p.1 q.1 p.2 q.2 ((mem_ball_zero_iff.mp hp).le.trans hrr₃)
      ((mem_ball_zero_iff.mp hq).le.trans hrr₃) e.symm
  have hd : Disjoint (D₁.restrict U₁ hU₁ hZ₁).dom (D₂.restrict U₂ hU₂ hZ₂).dom :=
    hUd.mono inter_subset_right inter_subset_right
  set far₁ : Set M₁ := (S.disc₁ (31 / 50))ᶜ with hfar₁def
  set far₂ : Set M₂ := (S.disc₂ (13 / 20))ᶜ with hfar₂def
  set V₁ := S.T₁ '' (far₁ ×ˢ B) with hV₁def
  set V₂ := S.T₂ '' (far₂ ×ˢ B) with hV₂def
  have hV₁ : IsOpen V₁ := S.T₁_emb.isOpenEmbedding.isOpenMap _
    ((S.isCompact_disc₁ (by norm_num)).isClosed.isOpen_compl.prod isOpen_ball)
  have hV₂ : IsOpen V₂ := S.T₂_emb.isOpenEmbedding.isOpenMap _
    ((S.isCompact_disc₂ (by norm_num)).isClosed.isOpen_compl.prod isOpen_ball)
  have hV₁U : V₁ ⊆ U₁ := image_mono (prod_mono (subset_univ _) Subset.rfl)
  have hV₂U : V₂ ⊆ U₂ := image_mono (prod_mono (subset_univ _) Subset.rfl)
  set Om := S.region ε with hOm
  have hOmo : IsOpen Om := S.isOpen_region ε
  set W := V₁ ∪ V₂ ∪ Om with hW
  have hWo : IsOpen W := (hV₁.union hV₂).union hOmo
  set g : ℝ → ℝ → ℝ → ℝ := fun t ρ s =>
    max (sigma S.h s) ((1 - clampUnit t) * sigma S.h s + clampUnit t * (rr s - ρ)) with hg
  set Gn : (Fin (n + k) → ℝ) × ℝ → (Fin k → ℝ) := fun q =>
    update ((coords n k).symm q.1).2 0
      (g q.2 ‖((coords n k).symm q.1).1‖ (((coords n k).symm q.1).2 0)) with hGn
  have hGnv : ∀ z u t, Gn (coords n k (z, u), t) = update u 0 (g t ‖z‖ (u 0)) := fun z u t => by
    simp only [hGn, (coords n k).symm_apply_apply]
  have hGnc : Continuous Gn := by
    have c1 : Continuous fun q : (Fin (n + k) → ℝ) × ℝ => ((coords n k).symm q.1).1 :=
      continuous_fst.comp ((coords n k).symm.continuous.comp continuous_fst)
    have c2 : Continuous fun q : (Fin (n + k) → ℝ) × ℝ => ((coords n k).symm q.1).2 :=
      continuous_snd.comp ((coords n k).symm.continuous.comp continuous_fst)
    have c3 : Continuous fun q : (Fin (n + k) → ℝ) × ℝ => ((coords n k).symm q.1).2 0 :=
      (continuous_apply 0).comp c2
    have c4 : Continuous fun q : (Fin (n + k) → ℝ) × ℝ => clampUnit q.2 :=
      continuous_clampUnit.comp continuous_snd
    have c5 := (continuous_sigma S.h).comp c3
    have c6 := (hrrc.comp c3).sub c1.norm
    exact c2.update 0 (c5.max (((continuous_const.sub c4).mul c5).add (c4.mul c6)))
  have hg_eq : ∀ t ρ s v, sigma S.h s = v → rr s - ρ ≤ v → g t ρ s = v := by
    intro t ρ s v h1 h2
    have c := clampUnit_mem t
    have h3 : (1 - clampUnit t) * v + clampUnit t * (rr s - ρ) ≤ v := by
      have := mul_le_mul_of_nonneg_left h2 c.1
      linarith
    simp only [hg, h1]
    exact max_eq_left h3
  have hg0 : ∀ ρ s, g 0 ρ s = sigma S.h s := fun ρ s => by
    simp [hg, clampUnit_zero]
  have hg1 : ∀ ρ s, g 1 ρ s = max (sigma S.h s) (rr s - ρ) := fun ρ s => by
    simp [hg, clampUnit_one]
  have hhull : ∀ y ∈ Om, y ∈ S.hull ε := fun y hy => S.region_subset_hull ε hy
  have hflat₁ : ∀ x v, ‖v‖ < r → S.T₁ (x, v) ∈ Om →
      ∃ z, ‖z‖ < 3 / 4 ∧ S.d₁ z = x ∧ S.T₁ (x, v) = coords n k (z, v) := by
    intro x v hv hm
    have hx : x ∈ S.d₁ '' ball 0 (3 / 4) := by
      by_contra c
      exact hav₁' x c v (hv.le.trans hrr₁) (hhull _ hm)
    obtain ⟨z, hz, rfl⟩ := hx
    rw [mem_ball_zero_iff] at hz
    exact ⟨z, hz, rfl, S.flat₁ z v hz (hsmallη v hv)⟩
  have hflat₂ : ∀ x v, ‖v‖ < r → S.T₂ (x, v) ∈ Om → ∃ z, ‖z‖ < 3 / 4 ∧ S.d₂ z = x ∧
      S.T₂ (x, v) = coords n k (S.l • z, update v 0 (-S.h - v 0)) := by
    intro x v hv hm
    have hx : x ∈ S.d₂ '' ball 0 (3 / 4) := by
      by_contra c
      exact hav₂' x c v (hv.le.trans hrr₂) (hhull _ hm)
    obtain ⟨z, hz, rfl⟩ := hx
    rw [mem_ball_zero_iff] at hz
    exact ⟨z, hz, rfl, S.flat₂ z v hz (hsmallη v hv)⟩
  have hv0 : ∀ v : Fin k → ℝ, ‖v‖ < r → |v 0| < r := fun v hv => by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm v 0).trans_lt hv
  have hsig₂ : ∀ v : Fin k → ℝ, ‖v‖ < r → sigma S.h (-S.h - v 0) = v 0 := fun v hv => by
    have h := abs_lt.mp (hv0 v hv)
    rw [sigma_of_le (by linarith)]
    ring
  have hOm₂ : ∀ v : Fin k → ℝ, update (update v 0 (-S.h - v 0)) 0 (v 0) = v := fun v => by
    rw [update_idem, update_eq_self]
  have hVd : Disjoint V₁ V₂ := hUd.mono hV₁U hV₂U
  set G : (Fin (n + k) → ℝ) × ℝ → (Fin k → ℝ) := fun q =>
    if q.1 ∈ V₁ then D₁.map q.1 else if q.1 ∈ V₂ then D₂.map q.1 else Gn q with hGdef
  have hG₁ : ∀ y t, y ∈ V₁ → G (y, t) = D₁.map y := fun y t hy => ite_eq_left hy
  have hG₂ : ∀ y t, y ∈ V₂ → G (y, t) = D₂.map y := fun y t hy => by
    simp only [hGdef, ite_eq_right (disjoint_right.mp hVd hy), ite_eq_left hy]
  have hfar_norm₁ : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < 1 → S.d₁ z ∈ far₁ → 31 / 50 < ‖z‖ :=
    fun z hz h => by
    rw [hfar₁def, mem_compl_iff, S.mem_disc₁_iff (by norm_num) hz, not_le] at h
    exact h
  have hfar_norm₂ : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < 1 → S.d₂ z ∈ far₂ → 13 / 20 < ‖z‖ :=
    fun z hz h => by
    rw [hfar₂def, mem_compl_iff, S.mem_disc₂_iff (by norm_num) hz, not_le] at h
    exact h
  have hnl : ∀ z : EuclideanSpace ℝ (Fin n), ‖S.l • z‖ = S.l * ‖z‖ := fun z => by
    rw [norm_smul, Real.norm_of_nonneg hl.le]
  have hsig₁ : ∀ v : Fin k → ℝ, ‖v‖ < r → sigma S.h (v 0) = v 0 := fun v hv => by
    have h := abs_lt.mp (hv0 v hv)
    exact sigma_of_ge (by linarith)
  have hGOm : ∀ y t, y ∈ Om → G (y, t) = Gn (y, t) := by
    intro y t hy
    by_cases c₁ : y ∈ V₁
    · rw [hG₁ y t c₁]
      obtain ⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩ := c₁
      rw [mem_ball_zero_iff] at hv
      obtain ⟨z, hz, rfl, e⟩ := hflat₁ x v hv hy
      have hz' := hfar_norm₁ z (hz.trans (by norm_num)) hx
      have hgv : g t ‖z‖ (v 0) = v 0 := by
        refine hg_eq _ _ _ _ (hsig₁ v hv) ?_
        have h := abs_lt.mp (hv0 v hv)
        linarith [hrr1 (v 0)]
      rw [hm₁, e, hGnv, hgv, update_eq_self]
    by_cases c₂ : y ∈ V₂
    · rw [hG₂ y t c₂]
      obtain ⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩ := c₂
      rw [mem_ball_zero_iff] at hv
      obtain ⟨z, hz, rfl, e⟩ := hflat₂ x v hv hy
      have hz' := hfar_norm₂ z (hz.trans (by norm_num)) hx
      have hgv : g t ‖S.l • z‖ (-S.h - v 0) = v 0 := by
        refine hg_eq _ _ _ _ (hsig₂ v hv) ?_
        have h := abs_lt.mp (hv0 v hv)
        have h1 := hrr0 (-S.h - v 0) (by linarith)
        have h2 := mul_le_mul_of_nonneg_left hz'.le hl.le
        rw [hnl]
        linarith
      rw [hm₂, e, hGnv, update_self, hgv, hOm₂]
    simp only [hGdef, ite_eq_right c₁, ite_eq_right c₂]
  have hD₁dom : D₁.dom = range S.T₁ := by
    rw [hD₁]
    rfl
  have hD₂dom : D₂.dom = range S.T₂ := by
    rw [hD₂]
    rfl
  have hGc : ContinuousOn G (W ×ˢ univ) := by
    have h1 : ContinuousOn G (V₁ ×ˢ univ) := by
      refine (D₁.continuousOn_map.comp continuousOn_fst fun p hp => ?_).congr
        fun p hp => hG₁ p.1 p.2 hp.1
      rw [hD₁dom]
      exact image_subset_range _ _ hp.1
    have h2 : ContinuousOn G (V₂ ×ˢ univ) := by
      refine (D₂.continuousOn_map.comp continuousOn_fst fun p hp => ?_).congr
        fun p hp => hG₂ p.1 p.2 hp.1
      rw [hD₂dom]
      exact image_subset_range _ _ hp.1
    have h3 : ContinuousOn G (Om ×ˢ univ) :=
      hGnc.continuousOn.congr fun p hp => hGOm p.1 p.2 hp.1
    have h := (h1.union_of_isOpen h2 (hV₁.prod isOpen_univ) (hV₂.prod isOpen_univ)).union_of_isOpen
      h3 ((hV₁.prod isOpen_univ).union (hV₂.prod isOpen_univ)) (hOmo.prod isOpen_univ)
    rwa [← union_prod, ← union_prod] at h
  have hmemOm : ∀ (z : EuclideanSpace ℝ (Fin n)) (s : ℝ), ‖z‖ < 13 / 20 → s ∈ Icc (-S.h) 0 →
      (‖z‖ < 7 * S.l / 10 ∨ -(3 * S.h / 4) < s) → coords n k (z, Pi.single 0 s) ∈ Om := by
    intro z s hz hs h
    refine ⟨(z, Pi.single 0 s), ⟨hz, ?_, ?_, ?_, ?_⟩, rfl⟩
    · change -S.h - ε < (Pi.single 0 s : Fin k → ℝ) 0
      rw [Pi.single_eq_same]
      linarith [hs.1]
    · change (Pi.single 0 s : Fin k → ℝ) 0 < ε
      rw [Pi.single_eq_same]
      linarith [hs.2]
    · change _ ∨ _ < (Pi.single 0 s : Fin k → ℝ) 0
      rw [Pi.single_eq_same]
      exact h
    · change ‖update (Pi.single 0 s : Fin k → ℝ) 0 0‖ < ε
      rw [Pi.single, update_idem, show update (0 : Fin k → ℝ) 0 0 = 0 from update_eq_self 0 _,
        norm_zero]
      exact hεpos
  have hGnsingle : ∀ (z : EuclideanSpace ℝ (Fin n)) (s t : ℝ),
      Gn (coords n k (z, Pi.single 0 s), t) = Pi.single 0 (g t ‖z‖ s) := by
    intro z s t
    rw [hGnv, Pi.single_eq_same, Pi.single, update_idem]
    rfl
  have hOmcoord : ∀ y ∈ Om, ∀ t, Gn (y, t) = 0 → ∃ z : EuclideanSpace ℝ (Fin n), ∃ s : ℝ,
      y = coords n k (z, Pi.single 0 s) ∧ g t ‖z‖ s = 0 ∧ s ∈ Icc (-S.h) 0 ∧ ‖z‖ < 13 / 20 ∧
      (‖z‖ < 7 * S.l / 10 ∨ -(3 * S.h / 4) < s) := by
    rintro y ⟨⟨z, u⟩, ⟨h1, -, -, h4, -⟩, rfl⟩ t h0
    rw [hGnv] at h0
    have hg' : g t ‖z‖ (u 0) = 0 := by
      have := congrFun h0 0
      rwa [update_self] at this
    have hu : u = Pi.single 0 (u 0) := by
      refine hsingle u (funext fun i => ?_)
      by_cases hi : i = 0
      · subst hi
        simp
      · have := congrFun h0 i
        rw [update_of_ne hi] at this ⊢
        exact this
    have hs : sigma S.h (u 0) ≤ 0 := hg' ▸ le_max_left _ _
    exact ⟨z, u 0, by rw [← hu], hg', sigma_nonpos_iff.mp hs, h1, h4⟩
  have hflatz₁ : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < 3 / 4 →
      S.T₁ (S.d₁ z, 0) = coords n k (z, Pi.single 0 0) := fun z hz => by
    rw [S.flat₁ z 0 hz (by simpa using S.η_pos), Pi.single_zero]
  have hflatz₂ : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < 3 / 4 →
      S.T₂ (S.d₂ z, 0) = coords n k (S.l • z, Pi.single 0 (-S.h)) := fun z hz => by
    rw [S.flat₂ z 0 hz (by simpa using S.η_pos), Pi.zero_apply, sub_zero]
    rfl
  have hflatl : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < 7 * S.l / 10 →
      ‖S.l⁻¹ • z‖ < 7 / 10 ∧ S.T₂ (S.d₂ (S.l⁻¹ • z), 0) = coords n k (z, Pi.single 0 (-S.h)) := by
    intro z hz
    have h : ‖S.l⁻¹ • z‖ < 7 / 10 := by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg hl.le, inv_mul_lt_iff₀ hl]
      linarith
    refine ⟨h, ?_⟩
    rw [hflatz₂ _ (h.trans (by norm_num)), smul_inv_smul₀ hl.ne']
  set K : Set (Fin (n + k) → ℝ) :=
    (fun x => S.T₁ (x, 0)) '' (S.d₁ '' ball 0 (63 / 100))ᶜ ∪
    (fun x => S.T₂ (x, 0)) '' (S.d₂ '' ball 0 (27 / 40))ᶜ ∪
    coords n k '' (closedBall 0 (63 / 100) ×ˢ {Pi.single 0 0}) ∪
    coords n k '' (closedBall 0 (3 / 5) ×ˢ (Pi.single 0 '' Icc (-(S.h / 2)) 0)) ∪
    coords n k '' (closedBall 0 (3 * S.l / 5) ×ˢ (Pi.single 0 '' Icc (-S.h) 0)) ∪
    coords n k '' (closedBall 0 (27 * S.l / 40) ×ˢ {Pi.single 0 (-S.h)}) with hK
  have hKc : IsCompact K := by
    have o₁ : IsOpen (S.d₁ '' ball 0 (63 / 100)) := S.d₁.isOpen_image_of_subset_source isOpen_ball
      (by rw [S.d₁_source]; exact ball_subset_ball (by norm_num))
    have o₂ : IsOpen (S.d₂ '' ball 0 (27 / 40)) := S.d₂.isOpen_image_of_subset_source isOpen_ball
      (by rw [S.d₂_source]; exact ball_subset_ball (by norm_num))
    have hs : Continuous fun t : ℝ => (Pi.single 0 t : Fin k → ℝ) :=
      (continuous_const (y := (0 : Fin k → ℝ))).update 0 continuous_id
    exact ((((((o₁.isClosed_compl.isCompact.image hc₁).union
      (o₂.isClosed_compl.isCompact.image hc₂)).union
      (((isCompact_closedBall _ _).prod isCompact_singleton).image (coords n k).continuous)).union
      (((isCompact_closedBall _ _).prod (isCompact_Icc.image hs)).image
        (coords n k).continuous)).union
      (((isCompact_closedBall _ _).prod (isCompact_Icc.image hs)).image
        (coords n k).continuous)).union
      (((isCompact_closedBall _ _).prod isCompact_singleton).image (coords n k).continuous))
  have hfar'₁ : ∀ x ∉ S.d₁ '' ball 0 (63 / 100), x ∈ far₁ := fun x hx h =>
    hx (image_mono (closedBall_subset_ball (by norm_num)) h)
  have hfar'₂ : ∀ x ∉ S.d₂ '' ball 0 (27 / 40), x ∈ far₂ := fun x hx h =>
    hx (image_mono (closedBall_subset_ball (by norm_num)) h)
  have hV₁mem : ∀ x ∈ far₁, S.T₁ (x, 0) ∈ V₁ := fun x hx => ⟨(x, 0), ⟨hx, hB0⟩, rfl⟩
  have hV₂mem : ∀ x ∈ far₂, S.T₂ (x, 0) ∈ V₂ := fun x hx => ⟨(x, 0), ⟨hx, hB0⟩, rfl⟩
  have hKW : K ⊆ W := by
    rintro y (((((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨⟨z, u⟩, ⟨hz, hu⟩, rfl⟩) |
      ⟨⟨z, u⟩, ⟨hz, s, hs, rfl⟩, rfl⟩) | ⟨⟨z, u⟩, ⟨hz, s, hs, rfl⟩, rfl⟩) |
      ⟨⟨z, u⟩, ⟨hz, hu⟩, rfl⟩)
    · exact Or.inl (Or.inl (hV₁mem x (hfar'₁ x hx)))
    · exact Or.inl (Or.inr (hV₂mem x (hfar'₂ x hx)))
    · rw [mem_closedBall_zero_iff] at hz
      rw [mem_singleton_iff] at hu
      subst hu
      exact Or.inr (hmemOm z 0 (hz.trans_lt (by norm_num)) ⟨by linarith, le_rfl⟩
        (Or.inr (by linarith)))
    · rw [mem_closedBall_zero_iff] at hz
      exact Or.inr (hmemOm z s (hz.trans_lt (by norm_num)) ⟨by linarith [hs.1], hs.2⟩
        (Or.inr (by linarith [hs.1])))
    · rw [mem_closedBall_zero_iff] at hz
      exact Or.inr (hmemOm z s (hz.trans_lt (by linarith)) hs (Or.inl (hz.trans_lt (by linarith))))
    · rw [mem_closedBall_zero_iff] at hz
      rw [mem_singleton_iff] at hu
      subst hu
      exact Or.inr (hmemOm z (-S.h) (hz.trans_lt (by linarith)) ⟨le_rfl, by linarith⟩
        (Or.inl (hz.trans_lt (by linarith))))
  have hZV₁ : ∀ y ∈ V₁, D₁.map y = 0 → ∃ x ∈ far₁, S.T₁ (x, 0) = y := by
    rintro _ ⟨⟨x, v⟩, ⟨hx, -⟩, rfl⟩ h
    rw [hm₁] at h
    change v = 0 at h
    exact ⟨x, hx, by rw [h]⟩
  have hZV₂ : ∀ y ∈ V₂, D₂.map y = 0 → ∃ x ∈ far₂, S.T₂ (x, 0) = y := by
    rintro _ ⟨⟨x, v⟩, ⟨hx, -⟩, rfl⟩ h
    rw [hm₂] at h
    change v = 0 at h
    exact ⟨x, hx, by rw [h]⟩
  have hZK : ∀ y ∈ W, ∀ t ∈ Icc (0 : ℝ) 1, G (y, t) = 0 → y ∈ K := by
    intro y hy t ht h0
    have c := clampUnit_mem t
    have hfar₁K : ∀ x ∉ S.d₁ '' ball 0 (63 / 100), S.T₁ (x, 0) ∈ K := fun x hx =>
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩))))
    have hfar₂K : ∀ x ∉ S.d₂ '' ball 0 (27 / 40), S.T₂ (x, 0) ∈ K := fun x hx =>
      Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩))))
    have hflat0 : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < 13 / 20 →
        coords n k (z, Pi.single 0 0) ∈ K := by
      intro z hz
      by_cases d : ‖z‖ ≤ 63 / 100
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨(z, Pi.single 0 0),
          ⟨mem_closedBall_zero_iff.mpr d, rfl⟩, rfl⟩)))
      have hz1 : ‖z‖ < 1 := hz.trans (by norm_num)
      rw [← hflatz₁ z (hz.trans (by norm_num))]
      refine hfar₁K _ fun ⟨w, hw, e⟩ => ?_
      rw [mem_ball_zero_iff] at hw
      rw [S.d₁.injOn (S.mem_d₁_source (hw.trans (by norm_num))) (S.mem_d₁_source hz1) e] at hw
      exact d hw.le
    have hflat2 : ∀ z : EuclideanSpace ℝ (Fin n), ‖z‖ < 7 * S.l / 10 →
        coords n k (z, Pi.single 0 (-S.h)) ∈ K := by
      intro z hz
      by_cases d : ‖z‖ ≤ 27 * S.l / 40
      · exact Or.inr ⟨(z, Pi.single 0 (-S.h)), ⟨mem_closedBall_zero_iff.mpr d, rfl⟩, rfl⟩
      obtain ⟨h1, h2⟩ := hflatl z hz
      rw [← h2]
      refine hfar₂K _ fun ⟨w, hw, e⟩ => ?_
      rw [mem_ball_zero_iff] at hw
      rw [S.d₂.injOn (S.mem_d₂_source (hw.trans (by norm_num)))
        (S.mem_d₂_source (h1.trans (by norm_num))) e, norm_smul, norm_inv,
        Real.norm_of_nonneg hl.le, inv_mul_lt_iff₀ hl] at hw
      exact d (by linarith)
    by_cases c₁ : y ∈ V₁
    · rw [hG₁ y t c₁] at h0
      obtain ⟨x, hx, rfl⟩ := hZV₁ y c₁ h0
      by_cases d : x ∈ S.d₁ '' ball 0 (63 / 100)
      · obtain ⟨z, hz, rfl⟩ := d
        rw [mem_ball_zero_iff] at hz
        rw [hflatz₁ z (hz.trans (by norm_num))]
        exact hflat0 z (hz.trans (by norm_num))
      · exact hfar₁K x d
    by_cases c₂ : y ∈ V₂
    · rw [hG₂ y t c₂] at h0
      obtain ⟨x, hx, rfl⟩ := hZV₂ y c₂ h0
      by_cases d : x ∈ S.d₂ '' ball 0 (27 / 40)
      · obtain ⟨z, hz, rfl⟩ := d
        rw [mem_ball_zero_iff] at hz
        rw [hflatz₂ z (hz.trans (by norm_num))]
        refine hflat2 _ ?_
        rw [hnl]
        have := mul_lt_mul_of_pos_left hz hl
        linarith
      · exact hfar₂K x d
    have hyO : y ∈ Om := hy.resolve_left fun h => h.elim c₁ c₂
    rw [hGOm y t hyO] at h0
    obtain ⟨z, s, rfl, hg', hs, hz, hor⟩ := hOmcoord y hyO t h0
    have hneg : sigma S.h s < 0 → rr s < ‖z‖ → False := fun h1 h2 => by
      have h3 : (1 - clampUnit t) * sigma S.h s + clampUnit t * (rr s - ‖z‖) < 0 := by
        rcases c.1.eq_or_lt with h | h
        · rw [← h]
          simpa using h1
        · have h4 := mul_neg_of_pos_of_neg h (sub_neg.mpr h2)
          have h5 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr c.2) h1.le
          linarith
      exact (max_lt h1 h3).ne hg'
    by_cases d : -(S.h / 2) ≤ s
    · rcases hs.2.eq_or_lt with e | e
      · rw [e]
        exact hflat0 z hz
      have h1 : sigma S.h s < 0 := by
        rw [sigma_of_ge d]
        exact e
      have h2 : ‖z‖ ≤ 3 / 5 := le_of_not_gt fun h => hneg h1 ((hrr1 s).trans_lt h)
      exact Or.inl (Or.inl (Or.inr ⟨(z, Pi.single 0 s),
        ⟨mem_closedBall_zero_iff.mpr h2, s, ⟨d, hs.2⟩, rfl⟩, rfl⟩))
    have d' : s < -(S.h / 2) := not_le.mp d
    rcases hs.1.eq_or_lt with e | e
    · rw [← e]
      refine hflat2 z (hor.resolve_right fun h => ?_)
      rw [← e] at h
      linarith
    have h1 : sigma S.h s < 0 := by
      rw [sigma_of_le d'.le]
      linarith
    have h2 : ‖z‖ ≤ 3 * S.l / 5 := le_of_not_gt fun h => hneg h1 ((hrr0 s d'.le).trans_lt h)
    exact Or.inl (Or.inr ⟨(z, Pi.single 0 s),
      ⟨mem_closedBall_zero_iff.mpr h2, s, hs, rfl⟩, rfl⟩)
  have hZc : IsCompact {p | p ∈ W ×ˢ (univ : Set ℝ) ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ G p = 0} := by
    have e : {p | p ∈ W ×ˢ (univ : Set ℝ) ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ G p = 0} =
        (K ×ˢ Icc (0 : ℝ) 1) ∩ G ⁻¹' {0} := by
      ext ⟨y, t⟩
      constructor
      · rintro ⟨⟨hy, -⟩, ht, h0⟩
        exact ⟨⟨hZK y hy t ht h0, ht⟩, h0⟩
      · rintro ⟨⟨hy, ht⟩, h0⟩
        exact ⟨⟨hKW hy, mem_univ _⟩, ht, h0⟩
    rw [e]
    have hsub : K ×ˢ Icc (0 : ℝ) 1 ⊆ W ×ˢ univ := prod_mono hKW (subset_univ _)
    exact (hKc.prod isCompact_Icc).of_isClosed_subset
      ((hGc.mono hsub).preimage_isClosed_of_isClosed (hKc.prod isCompact_Icc).isClosed
        isClosed_singleton) inter_subset_left
  have hslice : ∀ t ∈ Icc (0 : ℝ) 1, IsCompact {y | y ∈ W ∧ G (y, t) = 0} := by
    intro t ht
    have e : {y | y ∈ W ∧ G (y, t) = 0} = Prod.fst ''
        ({p | p ∈ W ×ˢ (univ : Set ℝ) ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ G p = 0} ∩ Prod.snd ⁻¹' {t}) := by
      ext y
      constructor
      · rintro ⟨hy, h0⟩
        exact ⟨(y, t), ⟨⟨⟨hy, mem_univ _⟩, ht, h0⟩, rfl⟩, rfl⟩
      · rintro ⟨⟨y', s⟩, ⟨⟨⟨hy, -⟩, -, h0⟩, hs⟩, rfl⟩
        rw [mem_preimage, mem_singleton_iff] at hs
        change s = t at hs
        subst hs
        exact ⟨hy, h0⟩
    rw [e]
    exact (hZc.inter_right (isClosed_singleton.preimage continuous_snd)).image continuous_fst
  have hslicec : ∀ t : ℝ, ContinuousOn (fun y => G (y, t)) W := fun t =>
    hGc.comp (continuous_id.prodMk continuous_const).continuousOn fun y hy => ⟨hy, mem_univ _⟩
  set E₀ : Data (n + k) k := ⟨W, hWo, fun y => G (y, 0), hslicec 0, hslice 0 (by simp)⟩ with hE₀
  set E₁ : Data (n + k) k := ⟨W, hWo, fun y => G (y, 1), hslicec 1, hslice 1 (by simp)⟩ with hE₁
  have h01 : E₀.cls = E₁.cls := by
    refine Data.cls_eq_of_family E₀ E₁ (W ×ˢ univ) (hWo.prod isOpen_univ) G hGc hZc
      (fun y => ?_) (fun y => ?_) (fun _ _ _ => rfl) fun _ _ _ => rfl
    · exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, mem_univ _⟩, h.2⟩⟩
    · exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, mem_univ _⟩, h.2⟩⟩
  have e₀ : E₀.cls = ((D₁.restrict U₁ hU₁ hZ₁).union (D₂.restrict U₂ hU₂ hZ₂) hd).cls := by
    refine Data.cls_congr ?_ ?_
    · rw [Data.union_zeros, Data.restrict_zeros, Data.restrict_zeros, hz₁, hz₂]
      ext y
      constructor
      · rintro ⟨hy, h0⟩
        change G (y, 0) = 0 at h0
        by_cases c₁ : y ∈ V₁
        · rw [hG₁ y 0 c₁] at h0
          obtain ⟨x, -, rfl⟩ := hZV₁ y c₁ h0
          exact Or.inl ⟨x, rfl⟩
        by_cases c₂ : y ∈ V₂
        · rw [hG₂ y 0 c₂] at h0
          obtain ⟨x, -, rfl⟩ := hZV₂ y c₂ h0
          exact Or.inr ⟨x, rfl⟩
        have hyO : y ∈ Om := hy.resolve_left fun h => h.elim c₁ c₂
        rw [hGOm y 0 hyO] at h0
        obtain ⟨z, s, rfl, hg', -, hz, hor⟩ := hOmcoord y hyO 0 h0
        rw [hg0] at hg'
        rcases sigma_eq_zero hg' with e | e
        · rw [e]
          exact Or.inl ⟨_, hflatz₁ z (hz.trans (by norm_num))⟩
        · rw [e]
          have hz7 : ‖z‖ < 7 * S.l / 10 := hor.resolve_right fun h => by
            rw [e] at h
            linarith
          exact Or.inr ⟨_, (hflatl z hz7).2⟩
      · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
        · by_cases c₁ : x ∈ far₁
          · refine ⟨Or.inl (Or.inl (hV₁mem x c₁)), ?_⟩
            change G (_, 0) = 0
            rw [hG₁ _ 0 (hV₁mem x c₁), hm₁]
          obtain ⟨z, hz, rfl⟩ := not_not.mp c₁
          rw [mem_closedBall_zero_iff] at hz
          have hmem : coords n k (z, Pi.single 0 0) ∈ Om :=
            hmemOm z 0 (hz.trans_lt (by norm_num)) ⟨by linarith, le_rfl⟩ (Or.inr (by linarith))
          change S.T₁ (S.d₁ z, 0) ∈ E₀.zeros
          rw [hflatz₁ z (hz.trans_lt (by norm_num))]
          refine ⟨Or.inr hmem, ?_⟩
          change G (_, 0) = 0
          rw [hGOm _ 0 hmem, hGnsingle, hg0, sigma_of_ge (by linarith), Pi.single_zero]
        · by_cases c₂ : x ∈ far₂
          · refine ⟨Or.inl (Or.inr (hV₂mem x c₂)), ?_⟩
            change G (_, 0) = 0
            rw [hG₂ _ 0 (hV₂mem x c₂), hm₂]
          obtain ⟨z, hz, rfl⟩ := not_not.mp c₂
          rw [mem_closedBall_zero_iff] at hz
          have hlz : ‖S.l • z‖ < 7 * S.l / 10 := by
            rw [hnl]
            have := mul_le_mul_of_nonneg_left hz hl.le
            linarith
          have hmem : coords n k (S.l • z, Pi.single 0 (-S.h)) ∈ Om :=
            hmemOm _ (-S.h) (hlz.trans (by linarith)) ⟨le_rfl, by linarith⟩ (Or.inl hlz)
          change S.T₂ (S.d₂ z, 0) ∈ E₀.zeros
          rw [hflatz₂ z (hz.trans_lt (by norm_num))]
          refine ⟨Or.inr hmem, ?_⟩
          change G (_, 0) = 0
          have hsn : sigma S.h (-S.h) = 0 := by
            rw [sigma_of_le (by linarith), neg_add_cancel, neg_zero]
          rw [hGOm _ 0 hmem, hGnsingle, hg0, hsn, Pi.single_zero]
    · rintro y ⟨hy, hy'⟩
      change G (y, 0) = _
      rcases hy' with hy' | hy'
      · rw [Data.union_map_left hd hy']
        change G (y, 0) = D₁.map y
        by_cases c₁ : y ∈ V₁
        · exact hG₁ y 0 c₁
        obtain ⟨-, ⟨x, v⟩, ⟨-, hv⟩, rfl⟩ := hy'
        rw [mem_ball_zero_iff] at hv
        have c₂ : S.T₁ (x, v) ∉ V₂ := fun h =>
          disjoint_left.mp hUd ⟨(x, v), ⟨mem_univ _, mem_ball_zero_iff.mpr hv⟩, rfl⟩ (hV₂U h)
        have hyO : S.T₁ (x, v) ∈ Om := hy.resolve_left fun h => h.elim c₁ c₂
        obtain ⟨z, -, -, e⟩ := hflat₁ x v hv hyO
        rw [hGOm _ 0 hyO, hm₁, e, hGnv, hg0, hsig₁ v hv, update_eq_self]
      · rw [Data.union_map_right hd hy']
        change G (y, 0) = D₂.map y
        by_cases c₂ : y ∈ V₂
        · exact hG₂ y 0 c₂
        obtain ⟨-, ⟨x, v⟩, ⟨-, hv⟩, rfl⟩ := hy'
        rw [mem_ball_zero_iff] at hv
        have c₁ : S.T₂ (x, v) ∉ V₁ := fun h =>
          disjoint_left.mp hUd (hV₁U h) ⟨(x, v), ⟨mem_univ _, mem_ball_zero_iff.mpr hv⟩, rfl⟩
        have hyO : S.T₂ (x, v) ∈ Om := hy.resolve_left fun h => h.elim c₁ c₂
        obtain ⟨z, -, -, e⟩ := hflat₂ x v hv hyO
        rw [hGOm _ 0 hyO, hm₂, e, hGnv, hg0, update_self, hsig₂ v hv, hOm₂]
  have hbinj : ∀ m m' (v v' : Fin k → ℝ), ‖v‖ < r → ‖v'‖ < r → S.base (m, v) = S.base (m', v') →
      m = m' ∧ v = v' := fun m m' v v' hv hv' e => by
    have h := hinj (x₁ := (m, v)) ⟨mem_univ _, mem_closedBall_zero_iff.mpr (hv.le.trans hrr₄)⟩
      (x₂ := (m', v')) ⟨mem_univ _, mem_closedBall_zero_iff.mpr (hv'.le.trans hrr₄)⟩ e
    exact Prod.mk.inj h
  have h35₁ : ∀ x ∈ far₁, x ∉ S.disc₁ (3 / 5) := fun x hx h =>
    hx (image_mono (closedBall_subset_closedBall (by norm_num)) h)
  have h35₂ : ∀ x ∈ far₂, x ∉ S.disc₂ (3 / 5) := fun x hx h =>
    hx (image_mono (closedBall_subset_closedBall (by norm_num)) h)
  have hrad : ∀ τ : ℝ, 7 / 20 ≤ τ → τ ≤ 31 / 50 →
      radius S.l τ ≤ 31 / 50 ∧ S.l / 3 ≤ radius S.l τ := by
    intro τ h1 h2
    have s0 : 0 ≤ stepRadius τ := Real.smoothTransition.nonneg _
    have s1 : stepRadius τ ≤ 1 := Real.smoothTransition.le_one _
    have a1 : S.l * (1 - τ) ≤ 31 / 50 := by
      have := mul_le_mul hl2 (show 1 - τ ≤ 1 by linarith) (by linarith) (by norm_num)
      linarith
    have a2 : S.l / 3 ≤ S.l * (1 - τ) := by
      have := mul_le_mul_of_nonneg_left (show 1 / 3 ≤ 1 - τ by linarith) hl.le
      linarith
    have a3 : S.l / 3 ≤ τ := by linarith
    unfold radius
    constructor
    · have b1 := mul_le_mul_of_nonneg_left a1 (sub_nonneg.mpr s1)
      have b2 := mul_le_mul_of_nonneg_left h2 s0
      linarith
    · have b1 := mul_le_mul_of_nonneg_left a2 (sub_nonneg.mpr s1)
      have b2 := mul_le_mul_of_nonneg_left a3 s0
      linarith
  have hneck0 : ∀ w : EuclideanSpace ℝ (Fin n), 1 / 4 < ‖w‖ → ‖w‖ < 3 / 4 →
      ∀ y, neckMap n k S.l S.h (w, 0) = y → y ∈ range fun m => S.base (m, 0) := by
    intro w h1 h2 y e
    refine ⟨S.old₁ (S.d₁ w), ?_⟩
    change S.base (S.old₁ (S.d₁ w), 0) = y
    rw [S.base_middle h1 h2 (by simpa using S.η_pos), e]
  have hneck : ∀ (w : EuclideanSpace ℝ (Fin n)) (v : Fin k → ℝ), neckMap n k S.l S.h (w, v) =
      coords n k (((thicken S.l S.h (‖w‖, v 0)).1 / ‖w‖) • w,
        update v 0 (thicken S.l S.h (‖w‖, v 0)).2) := fun _ _ => rfl
  have hZF : E₁.zeros = range fun m => S.base (m, 0) := by
    ext y
    constructor
    · rintro ⟨hy, h0⟩
      change G (y, 1) = 0 at h0
      by_cases c₁ : y ∈ V₁
      · rw [hG₁ y 1 c₁] at h0
        obtain ⟨x, hx, rfl⟩ := hZV₁ y c₁ h0
        exact ⟨S.old₁ x, S.base_old₁ (h35₁ x hx) 0⟩
      by_cases c₂ : y ∈ V₂
      · rw [hG₂ y 1 c₂] at h0
        obtain ⟨x, hx, rfl⟩ := hZV₂ y c₂ h0
        exact ⟨S.old₂ x, S.base_old₂ (h35₂ x hx) 0⟩
      have hyO : y ∈ Om := hy.resolve_left fun h => h.elim c₁ c₂
      rw [hGOm y 1 hyO] at h0
      obtain ⟨z, s, rfl, hg', -, hz, hor⟩ := hOmcoord y hyO 1 h0
      rw [hg1] at hg'
      rcases hrrz ‖z‖ s hg' with ⟨e, h35⟩ | ⟨e, h35⟩ | ⟨τ, hτ, e⟩
      · refine hneck0 z (lt_of_lt_of_le (by norm_num) h35) (hz.trans (by norm_num)) _ ?_
        rw [neckMap_of_ge h35, e, Pi.single_zero]
      · have hz7 : ‖z‖ < 7 * S.l / 10 := hor.resolve_right fun h => by
          rw [e] at h
          linarith
        set w := S.l⁻¹ • z with hw
        have hwn : ‖w‖ = ‖z‖ / S.l := by
          rw [hw, norm_smul, norm_inv, Real.norm_of_nonneg hl.le, inv_mul_eq_div]
        have hw1 : 3 / 5 ≤ ‖w‖ := by
          rw [hwn, le_div_iff₀ hl]
          linarith
        have hw2 : ‖w‖ < 7 / 10 := (hflatl z hz7).1
        have hw0 : w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) hw1)
        have hw3 : ‖w‖ < 1 := hw2.trans (by norm_num)
        have hi := norm_inversion hw0 hw3.le
        refine hneck0 (inversion w) (by rw [hi]; linarith) (by rw [hi]; linarith) _ ?_
        rw [neckMap_of_le hl (by rw [hi]; linarith), inversion_inversion hw0 hw3, hw,
          smul_inv_smul₀ hl.ne', Pi.zero_apply, sub_zero, e]
        rfl
      · obtain ⟨e1, e2⟩ := Prod.mk.inj e
        have hτ0 : 0 < τ := lt_of_lt_of_le (by norm_num) hτ.1
        have hτ1 : τ < 1 := hτ.2.trans_lt (by norm_num)
        have hz0 : 0 < ‖z‖ := e1 ▸ radius_pos hl hτ0 hτ1
        set w := (τ / ‖z‖) • z with hw
        have hwn : ‖w‖ = τ := by
          rw [hw, norm_smul, Real.norm_of_nonneg (div_nonneg hτ0.le hz0.le),
            div_mul_cancel₀ _ hz0.ne']
        refine hneck0 w (by rw [hwn]; exact lt_of_lt_of_le (by norm_num) hτ.1)
          (by rw [hwn]; exact hτ.2.trans_lt (by norm_num)) _ ?_
        have ht : thicken S.l S.h (τ, (0 : Fin k → ℝ) 0) = (‖z‖, s) := by
          change thicken S.l S.h (τ, 0) = _
          rw [thicken_zero]
          exact e
        rw [hneck, hwn, ht]
        have hsc : (‖z‖ / τ) • w = z := by
          rw [hw, smul_smul, show ‖z‖ / τ * (τ / ‖z‖) = 1 by field_simp [hz0.ne'], one_smul]
        rw [hsc]
        rfl
    · rintro ⟨m, rfl⟩
      rcases S.cases_of_disc (a := 31 / 50) (b := 13 / 20) (by norm_num) (by norm_num) m with
        ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨z, hz0, hz1, hz2, rfl⟩
      · change S.base (S.old₁ x, 0) ∈ E₁.zeros
        rw [S.base_old₁ (h35₁ x hx)]
        refine ⟨Or.inl (Or.inl (hV₁mem x hx)), ?_⟩
        change G (_, 1) = 0
        rw [hG₁ _ 1 (hV₁mem x hx), hm₁]
      · change S.base (S.old₂ x, 0) ∈ E₁.zeros
        rw [S.base_old₂ (h35₂ x hx)]
        refine ⟨Or.inl (Or.inr (hV₂mem x hx)), ?_⟩
        change G (_, 1) = 0
        rw [hG₂ _ 1 (hV₂mem x hx), hm₂]
      · have h1 : 7 / 20 ≤ ‖z‖ := le_trans (by norm_num) hz1
        set τ := ‖z‖ with hτ
        have hτ0 : 0 < τ := lt_of_lt_of_le (by norm_num) h1
        have hτ1 : τ < 1 := hz2.trans_lt (by norm_num)
        have hX0 := radius_pos hl hτ0 hτ1
        have ht : thicken S.l S.h (τ, (0 : Fin k → ℝ) 0) = (radius S.l τ, height S.h τ) :=
          thicken_zero _ _ _
        have eb : S.base (S.old₁ (S.d₁ z), 0) =
            coords n k ((radius S.l τ / τ) • z, Pi.single 0 (height S.h τ)) := by
          rw [S.base_middle (lt_of_lt_of_le (by norm_num) h1) (hz2.trans_lt (by norm_num))
            (by simpa using S.η_pos), hneck, ← hτ, ht]
          rfl
        have hn : ‖(radius S.l τ / τ) • z‖ = radius S.l τ := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hX0.le hτ0.le), ← hτ,
            div_mul_cancel₀ _ hτ0.ne']
        have hmem : coords n k ((radius S.l τ / τ) • z, Pi.single 0 (height S.h τ)) ∈ Om := by
          refine hmemOm _ _ (by rw [hn]; exact (hrad τ h1 hz2).1.trans_lt (by norm_num))
            (height_mem hh.le _) ?_
          rcases le_or_gt (height S.h τ) (-(3 * S.h / 4)) with c | c
          swap
          · exact Or.inr c
          have h2 : τ < 1 / 2 := lt_of_not_ge fun d => by
            have := height_monotone hh.le d
            rw [height_half] at this
            linarith
          refine Or.inl ?_
          rw [hn, radius_of_le h2.le]
          have := mul_le_mul_of_nonneg_left (show 1 - τ ≤ 13 / 20 by linarith) hl.le
          linarith
        change S.base (S.old₁ (S.d₁ z), 0) ∈ E₁.zeros
        rw [eb]
        refine ⟨Or.inr hmem, ?_⟩
        change G (_, 1) = 0
        have h0 : g 1 (radius S.l τ) (height S.h τ) = 0 := by
          rw [hg1]
          exact hrrγ τ
        rw [hGOm _ 1 hmem, hGnsingle, hn, h0, Pi.single_zero]
  have hFz : (Data.ofTube F hF.isOpenEmbedding).zeros = range fun m => S.base (m, 0) := by
    rw [Data.ofTube_zeros]
    have e : (fun m => F (m, 0)) = fun m => S.base (m, 0) := funext fun m => by
      change S.base (m, compress r 0) = _
      rw [compress, smul_zero]
    rw [e]
  have e₁ : E₁.cls = (Data.ofTube F hF.isOpenEmbedding).cls := by
    refine Data.cls_segment (hZF.trans hFz.symm) ?_
    rintro y hy ⟨⟨m, u⟩, rfl⟩ t ht h0
    rw [Data.ofTube_map] at h0
    change (1 - t) • G (F (m, u), 1) + t • u = 0 at h0
    change G (F (m, u), 1) = 0
    set v := compress r u with hv
    have hvr : ‖v‖ < r := hcomp u
    set a := r / √(1 + radialWeight u) with ha
    have ha0 : 0 < a := div_pos hrpos (Real.sqrt_pos.mpr (by
      linarith [radialWeight_nonneg' u]))
    have hva : ∀ i, v i = a * u i := fun i => rfl
    have hcoef : 0 < (1 - t) * a + t := by
      rcases ht.1.eq_or_lt with h | h
      · rw [← h]
        simpa using ha0
      · have := mul_nonneg (sub_nonneg.mpr ht.2) ha0.le
        linarith
    have hFv : F (m, u) = S.base (m, v) := rfl
    have key : ∀ i, G (F (m, u), 1) i = v i → u i = 0 := fun i e => by
      have h := congrFun h0 i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, e, hva] at h
      have h' : ((1 - t) * a + t) * u i = 0 := by linear_combination h
      exact (mul_eq_zero.mp h').resolve_left hcoef.ne'
    have done : G (F (m, u), 1) = v → G (F (m, u), 1) = 0 := fun e => by
      rw [e]
      funext i
      rw [hva, key i (congrFun e i), mul_zero, Pi.zero_apply]
    rcases S.cases_of_disc (a := 31 / 50) (b := 13 / 20) (by norm_num) (by norm_num) m with
      ⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩ | ⟨z, hz0, hz1, hz2, rfl⟩
    · have e : F (S.old₁ x, u) = S.T₁ (x, v) := by
        rw [hFv, S.base_old₁ (h35₁ x hx)]
      have hm : F (S.old₁ x, u) ∈ V₁ := e ▸ ⟨(x, v), ⟨hx, mem_ball_zero_iff.mpr hvr⟩, rfl⟩
      exact done (by rw [hG₁ _ 1 hm, e, hm₁])
    · have e : F (S.old₂ x, u) = S.T₂ (x, v) := by
        rw [hFv, S.base_old₂ (h35₂ x hx)]
      have hm : F (S.old₂ x, u) ∈ V₂ := e ▸ ⟨(x, v), ⟨hx, mem_ball_zero_iff.mpr hvr⟩, rfl⟩
      exact done (by rw [hG₂ _ 1 hm, e, hm₂])
    have h1 : 7 / 20 ≤ ‖z‖ := le_trans (by norm_num) hz1
    have h2 : ‖z‖ < 1 := hz2.trans_lt (by norm_num)
    have hxs := S.d₁_mem_old₁_source hz0 h2
    have n1 : F (S.old₁ (S.d₁ z), u) ∉ V₁ := by
      rintro ⟨⟨x, v'⟩, ⟨hx, hv'⟩, e⟩
      rw [mem_ball_zero_iff] at hv'
      rw [hFv, ← S.base_old₁ (h35₁ x hx)] at e
      have h := (hbinj _ _ _ _ hv' hvr e).1
      rw [S.old₁.injOn (S.mem_old₁_source (by norm_num) (h35₁ x hx)) hxs h] at hx
      exact hx ((S.mem_disc₁_iff (by norm_num) h2).mpr hz2)
    have n2 : F (S.old₁ (S.d₁ z), u) ∉ V₂ := by
      rintro ⟨⟨x, v'⟩, ⟨hx, hv'⟩, e⟩
      rw [mem_ball_zero_iff] at hv'
      rw [hFv, ← S.base_old₂ (h35₂ x hx)] at e
      have h := (hbinj _ _ _ _ hv' hvr e).1
      have hin := norm_inversion hz0 h2.le
      have hi1 : ‖inversion z‖ < 1 := by
        rw [hin]
        linarith
      rw [S.old₁_eq_old₂ hz0 h2] at h
      rw [S.old₂.injOn (S.mem_old₂_source (by norm_num) (h35₂ x hx))
        (S.d₂_mem_old₂_source (inversion_ne_zero hz0 h2) hi1) h] at hx
      refine hx ((S.mem_disc₂_iff (by norm_num) hi1).mpr ?_)
      rw [hin]
      linarith
    have hyO : F (S.old₁ (S.d₁ z), u) ∈ Om := hy.resolve_left fun h => h.elim n1 n2
    set τ := ‖z‖ with hτ
    have hτ0 : 0 < τ := lt_of_lt_of_le (by norm_num) h1
    set q := thicken S.l S.h (τ, v 0) with hq
    have hv0r := abs_lt.mp (hv0 v hvr)
    have hq1 : 0 < q.1 := by
      have h := dist_thicken_profile_le hl hh τ (v 0)
      rw [Prod.dist_eq, max_le_iff, Real.dist_eq] at h
      have h' := abs_le.mp h.1
      change -|v 0| ≤ q.1 - radius S.l τ ∧ _ at h'
      have := (hv0 v hvr).le
      linarith [(hrad τ h1 hz2).2, h'.1]
    have eF : F (S.old₁ (S.d₁ z), u) = coords n k ((q.1 / τ) • z, update v 0 q.2) := by
      rw [hFv, S.base_middle (lt_of_lt_of_le (by norm_num) h1) (hz2.trans_lt (by norm_num))
        (hsmallη v hvr), hneck, ← hτ]
    have hn : ‖(q.1 / τ) • z‖ = q.1 := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hq1.le hτ0.le), ← hτ,
        div_mul_cancel₀ _ hτ0.ne']
    set γ := max (sigma S.h q.2) (rr q.2 - q.1) with hγ
    have eG : G (F (S.old₁ (S.d₁ z), u), 1) = update v 0 γ := by
      rw [hGOm _ 1 hyO, eF, hGnv, update_self, update_idem, hn, hg1]
    have hsg := hsign τ ⟨le_trans (by norm_num) h1, le_trans hz2 (by norm_num)⟩ (v 0)
      ((hv0 v hvr).trans_le hrδ)
    have hi : ∀ i, i ≠ 0 → u i = 0 := fun i hi => key i (by rw [eG, update_of_ne hi])
    have h00 : (1 - t) * γ + t * u 0 = 0 := by
      have h := congrFun h0 0
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, eG, update_self] using h
    have hu0 : u 0 = 0 := by
      rcases lt_trichotomy (u 0) 0 with c | c | c
      · have hv' : v 0 < 0 := by
          rw [hva]
          exact mul_neg_of_pos_of_neg ha0 c
        have hγ' : γ < 0 := hsg.2 hv'
        rcases ht.1.eq_or_lt with h | h
        · rw [← h, sub_zero, one_mul, zero_mul, add_zero] at h00
          exact absurd h00 hγ'.ne
        · have h3 := mul_neg_of_pos_of_neg h c
          have h4 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) hγ'.le
          linarith
      · exact c
      · have hv' : 0 < v 0 := by
          rw [hva]
          exact mul_pos ha0 c
        have hγ' : 0 < γ := hsg.1 hv'
        rcases ht.1.eq_or_lt with h | h
        · rw [← h, sub_zero, one_mul, zero_mul, add_zero] at h00
          exact absurd h00 hγ'.ne'
        · have h3 := mul_pos h c
          have h4 := mul_nonneg (sub_nonneg.mpr ht.2) hγ'.le
          linarith
    have hv00 : v 0 = 0 := by rw [hva, hu0, mul_zero]
    have hγ0 : γ = 0 := by
      have e : q = (radius S.l τ, height S.h τ) := by
        rw [hq, hv00]
        exact thicken_zero _ _ _
      rw [hγ, e]
      exact hrrγ τ
    rw [eG, hγ0]
    funext i
    by_cases hi0 : i = 0
    · subst hi0
      rw [update_self, Pi.zero_apply]
    · rw [update_of_ne hi0, hva, hi i hi0, mul_zero, Pi.zero_apply]
  exact ⟨F, hF, r, hrpos, hrη.le, fun y hy u => S.base_old₁ hy (compress r u), U₁, U₂, hU₁, hU₂,
    hZ₁, hZ₂, hd, e₁.symm.trans (h01.symm.trans e₀)⟩

end Setting

end Novikov.HomotopySphere.Framed.SumLemma
