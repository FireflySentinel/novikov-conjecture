module

public import Novikov.SmoothStructure.Smooth
public import Novikov.SmoothStructure.Handle.Radial
public import Novikov.SmoothStructure.Handle.Immersion
public import Novikov.SmoothStructure.Product.Structure

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Module
open scoped Manifold ContDiff

namespace Novikov

open DiffStructure

theorem isImbeddingNear_of_eqOn {E H M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [TopologicalSpace N]
    {σ : DiffStructure I M} {τ : DiffStructure I N} {f g : M → N} {A : Set M}
    (h : σ.IsImbeddingNear τ f A) (V : Opens M) (hAV : A ⊆ V) (hfg : EqOn g f V)
    (hg : IsOpenEmbedding g) : σ.IsImbeddingNear τ g A := by
  obtain ⟨U, hAU, hf, heq⟩ := h
  have hle : U ⊓ V ≤ U := inf_le_left
  let ι : (U ⊓ V : Opens M) → U := Opens.inclusion hle
  have hι : IsOpenEmbedding ι := Opens.isOpenEmbedding_of_le hle
  have hgU : IsOpenEmbedding (g ∘ (Subtype.val : (U ⊓ V : Opens M) → M)) :=
    hg.comp (U ⊓ V).isOpen.isOpenEmbedding_subtypeVal
  have e : g ∘ (Subtype.val : (U ⊓ V : Opens M) → M) = (f ∘ Subtype.val) ∘ ι :=
    funext fun x => hfg x.2.2
  have comapEq : ∀ {a b : (U ⊓ V : Opens M) → N} (_ : a = b) (ha : IsOpenEmbedding a)
      (hb : IsOpenEmbedding b), τ.comap a ha = τ.comap b hb := by
    rintro a b rfl ha hb
    rfl
  refine ⟨U ⊓ V, fun x hx => ⟨hAU hx, hAV hx⟩, hgU, ?_⟩
  rw [comapEq e hgU (hf.comp hι), ← comap_comp τ hι hf, heq]
  exact comap_comp σ hι U.isOpen.isOpenEmbedding_subtypeVal

theorem dim_eq_of_smooth_id {k n m : ℕ}
    (τ : DiffStructure (manifoldModel m) (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)))
    (hτ : (DiffStructure.ofChartedSpace
      𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))).SmoothOn τ id univ)
    (hτ' : τ.SmoothOn (DiffStructure.ofChartedSpace
      𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))) id univ) : m = k + n := by
  have h0 : (OpenPartialHomeomorph.refl (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))) ∈
      (DiffStructure.ofChartedSpace
        𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))).atlas :=
    IsManifold.chart_mem_maximalAtlas
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))) (n := ∞)
      (0 : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
  obtain ⟨e, he, hx⟩ := τ.cover 0
  set f := fun z => manifoldModel m (e z) with hf
  set g := fun w => e.symm ((manifoldModel m).symm w) with hg
  set s := (manifoldModel m).symm ⁻¹' e.target ∩ range (manifoldModel m) with hs
  have cf : ContDiffOn ℝ ∞ f e.source := by
    have h := ((smoothOn_iff _ τ id univ isOpen_univ).1 hτ).2 _ h0 e he
    refine h.mono fun z hz => ?_
    exact ⟨⟨mem_univ _, mem_univ _, hz⟩, mem_range_self _⟩
  have cg : ContDiffOn ℝ ∞ g s := by
    have h := ((smoothOn_iff τ _ id univ isOpen_univ).1 hτ').2 e he _ h0
    refine h.mono fun w hw => ?_
    exact ⟨⟨hw.1, mem_univ _, mem_univ _⟩, hw.2⟩
  have fs : ∀ z ∈ e.source, f z ∈ s := fun z hz => by
    refine ⟨?_, mem_range_self _⟩
    change (manifoldModel m).symm (manifoldModel m (e z)) ∈ e.target
    rw [(manifoldModel m).left_inv]
    exact e.map_source hz
  have gf : ∀ z ∈ e.source, g (f z) = z := fun z hz => by
    change e.symm ((manifoldModel m).symm (manifoldModel m (e z))) = z
    rw [(manifoldModel m).left_inv, e.left_inv hz]
  have fg : ∀ w ∈ s, f (g w) = w := fun w hw => by
    change manifoldModel m (e (e.symm ((manifoldModel m).symm w))) = w
    rw [e.right_inv hw.1, (manifoldModel m).right_inv hw.2]
  have uq : UniqueDiffWithinAt ℝ s (f 0) :=
    (manifoldModel m).uniqueDiffOn_preimage e.open_target _ (fs 0 hx)
  have df : HasFDerivAt f (fderiv ℝ f 0) 0 :=
    ((cf.contDiffAt (e.open_source.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have dg : HasFDerivWithinAt g (fderivWithin ℝ g s (f 0)) s (f 0) :=
    ((cg _ (fs 0 hx)).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have one : (fderivWithin ℝ g s (f 0)).comp (fderiv ℝ f 0) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) := by
    have h₁ : HasFDerivWithinAt (g ∘ f) ((fderivWithin ℝ g s (f 0)).comp (fderiv ℝ f 0))
        e.source 0 := dg.comp 0 df.hasFDerivWithinAt fs
    have h₂ := (h₁.hasFDerivAt (e.open_source.mem_nhds hx)).congr_of_eventuallyEq
      (f₁ := id) (by
        filter_upwards [e.open_source.mem_nhds hx] with z hz
        exact (gf z hz).symm)
    exact h₂.unique (hasFDerivAt_id _)
  have two : (fderiv ℝ f 0).comp (fderivWithin ℝ g s (f 0)) =
      ContinuousLinearMap.id ℝ (Fin m → ℝ) := by
    have df' : HasFDerivAt f (fderiv ℝ f 0) (g (f 0)) := by rwa [gf 0 hx]
    have h₁ := df'.comp_hasFDerivWithinAt (f 0) dg
    have h₂ : HasFDerivWithinAt id ((fderiv ℝ f 0).comp (fderivWithin ℝ g s (f 0))) s (f 0) :=
      h₁.congr (fun w hw => (fg w hw).symm) (fg _ (fs 0 hx)).symm
    exact uq.eq h₂ (hasFDerivWithinAt_id _ _)
  let L : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) ≃ₗ[ℝ] (Fin m → ℝ) :=
    LinearEquiv.ofLinearMap (fderiv ℝ f 0).toLinearMap (fderivWithin ℝ g s (f 0)).toLinearMap
      (congrArg ContinuousLinearMap.toLinearMap two)
      (congrArg ContinuousLinearMap.toLinearMap one)
  have h := L.finrank_eq
  rw [finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin, finrank_fin_fun] at h
  exact h.symm

theorem exists_torus_data (n : ℕ) :
    ∃ α : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ α ∧
      (∀ (y : EuclideanSpace ℝ (Fin n)) (v : Fin n → ℤ),
        α (y + WithLp.toLp 2 (fun i => 8 * (v i : ℝ))) = α y) ∧
      (∀ y : EuclideanSpace ℝ (Fin n), (n = 0 ∨ ∃ i, |y i - 8 * (round (y i / 8) : ℝ)| < 3) →
        Function.Injective (fderiv ℝ α y)) ∧
      (∀ y : EuclideanSpace ℝ (Fin n), ‖y‖ ≤ 2 → α y = y) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨id, contDiff_id, fun y v => Subsingleton.elim _ _, fun y _ => ?_, fun y _ => rfl⟩
    exact fun a b _ => Subsingleton.elim _ _
  · obtain ⟨α, h₁, h₂, h₃, h₄⟩ := exists_handle_immersion n hn
    refine ⟨α, h₁, h₂, fun y hy => ?_, h₄⟩
    rcases hy with hy | ⟨i, hi⟩
    · exact absurd hy hn.ne'
    · exact h₃ y ⟨i, hi.le⟩

theorem apply_fst_le_one {Y : Type*} (g : {p : ℝ × Y | 0 ≤ p.1} → {p : ℝ × Y | 0 ≤ p.1})
    (hg : Injective g) (hfix : ∀ p, 1 ≤ p.1.1 → g p = p) (p : {p : ℝ × Y | 0 ≤ p.1})
    (hp : p.1.1 ≤ 1) : (g p).1.1 ≤ 1 := by
  by_contra h
  have e : g p = p := hg (hfix (g p) (le_of_not_ge h))
  rw [e] at h
  exact h hp

theorem exists_isotopy_of_solution {k n m : ℕ}
    (τ : DiffStructure (manifoldModel m) (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)))
    {σ : DiffStructure (manifoldModel m) (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))}
    (Γ : τ.Concordance σ)
    (G : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval ≃ₜ
      (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval)
    {δ : ℝ} (δ0 : 0 < δ)
    (hrel : ∀ w : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval,
      1 - δ ≤ ‖w.1.1‖ ∨ (w.2 : ℝ) ≤ δ → G w = w)
    (htop : ∀ w, (G w).2 = 1 ↔ w.2 = 1)
    (hC : ∃ C, ∀ w : (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval,
      ‖(G w).1 - w.1‖ ≤ C)
    (hnorm : ∀ w ∈ (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 ×ˢ
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ×ˢ (univ : Set unitInterval), ‖(G w).1‖ < 2)
    (hemb : (τ.prod DiffStructure.interval).IsImbeddingNear Γ.total G
      ((closedBall 0 1 ×ˢ closedBall 0 1) ×ˢ univ)) :
    ∃ h : Isotopy ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval)
        ((EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) × unitInterval),
      h.slice 0 = Homeomorph.refl _ ∧
      (τ.prod DiffStructure.interval).IsImbeddingNear Γ.total (h.slice 1)
        ((closedBall 0 1 ×ˢ closedBall 0 1) ×ˢ univ) ∧
      h.IsRel {x | 1 ≤ ‖x.1.1‖ ∨ x.2 = 0} ∧
      h.Respects (univ ×ˢ {1}) ∧
      ∃ r : ℝ, ∀ t x, r ≤ ‖x.1.2‖ → h.slice t x = x := by
  obtain ⟨C, hC⟩ := hC
  set X := EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) with hX
  set D : Set (ℝ × X) := {p | 0 ≤ p.1} with hD
  have hsm : ∀ x ∈ D, ∀ s : ℝ, 0 ≤ s → s • x ∈ D := fun x hx s hs => mul_nonneg hs hx
  let T : ℝ → unitInterval := fun a => projIcc 0 1 zero_le_one (1 - a)
  have hT : Continuous T := continuous_projIcc.comp (continuous_const.sub continuous_id)
  have hT0 : ∀ a, 1 ≤ a → T a = 0 := fun a ha => by
    exact projIcc_of_le_left _ (by linarith)
  have hTm : ∀ a, 0 ≤ a → a ≤ 1 → (T a : ℝ) = 1 - a := fun a h0 h1 => by
    have h : (1 - a) ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    exact congrArg Subtype.val (projIcc_of_mem zero_le_one h)
  let M : (X × unitInterval ≃ₜ X × unitInterval) → ℝ × X → ℝ × X := fun H p =>
    (p.1 + (T p.1 : ℝ) - ((H (p.2, T p.1)).2 : ℝ), (H (p.2, T p.1)).1)
  have symm_rel : ∀ w : X × unitInterval, 1 - δ ≤ ‖w.1.1‖ ∨ (w.2 : ℝ) ≤ δ → G.symm w = w :=
    fun w hw => by
      conv_lhs => rw [← hrel w hw]
      exact G.symm_apply_apply w
  have symm_top : ∀ w, (G.symm w).2 = 1 ↔ w.2 = 1 := fun w => by
    have h := htop (G.symm w)
    rw [G.apply_symm_apply] at h
    exact h.symm
  have core : ∀ (H H' : X × unitInterval ≃ₜ X × unitInterval),
      (∀ w, H' (H w) = w) → (∀ w : X × unitInterval, (w.2 : ℝ) ≤ δ → H w = w) →
      (∀ w : X × unitInterval, (w.2 : ℝ) ≤ δ → H' w = w) →
      ∀ p ∈ D, M H p ∈ D ∧ M H' (M H p) = p := by
    intro H H' inv fix fix' p hp
    rcases le_or_gt p.1 1 with h1 | h1
    · have hp0 : (0 : ℝ) ≤ p.1 := hp
      set w := H (p.2, T p.1) with hw
      have e1 : (M H p).1 = 1 - (w.2 : ℝ) := by
        change p.1 + (T p.1 : ℝ) - (w.2 : ℝ) = _
        rw [hTm _ hp0 h1]
        ring
      have hw1 := w.2.2.2
      have hw0 := w.2.2.1
      refine ⟨show (0 : ℝ) ≤ (M H p).1 by rw [e1]; linarith, ?_⟩
      have eT : T (M H p).1 = w.2 := by
        refine Subtype.ext ?_
        rw [hTm _ (by rw [e1]; linarith) (by rw [e1]; linarith), e1]
        ring
      have eH : H' ((M H p).2, T (M H p).1) = (p.2, T p.1) := by
        rw [eT]
        exact inv (p.2, T p.1)
      refine Prod.ext ?_ ?_
      · change (M H p).1 + (T (M H p).1 : ℝ) - ((H' ((M H p).2, T (M H p).1)).2 : ℝ) = p.1
        rw [eH, eT, e1]
        change 1 - (w.2 : ℝ) + (w.2 : ℝ) - (T p.1 : ℝ) = p.1
        rw [hTm _ hp0 h1]
        ring
      · change (H' ((M H p).2, T (M H p).1)).1 = p.2
        rw [eH]
    · have eT : T p.1 = 0 := hT0 _ h1.le
      have low : ((0 : unitInterval) : ℝ) ≤ δ := by
        change (0 : ℝ) ≤ δ
        exact δ0.le
      have e : ∀ K : X × unitInterval ≃ₜ X × unitInterval,
          (∀ w : X × unitInterval, (w.2 : ℝ) ≤ δ → K w = w) → M K p = p := by
        intro K hK
        have h := hK (p.2, 0) low
        refine Prod.ext ?_ ?_
        · change p.1 + (T p.1 : ℝ) - ((K (p.2, T p.1)).2 : ℝ) = p.1
          rw [eT, h]
          ring
        · change (K (p.2, T p.1)).1 = p.2
          rw [eT, h]
      rw [e H fix, e H' fix']
      exact ⟨hp, rfl⟩
  have fixG : ∀ w : X × unitInterval, (w.2 : ℝ) ≤ δ → G w = w := fun w h => hrel w (Or.inr h)
  have fixG' : ∀ w : X × unitInterval, (w.2 : ℝ) ≤ δ → G.symm w = w := fun w h =>
    symm_rel w (Or.inr h)
  have fwd := core G G.symm G.symm_apply_apply fixG fixG'
  have bwd := core G.symm G G.apply_symm_apply fixG' fixG
  have Mc : ∀ H : X × unitInterval ≃ₜ X × unitInterval, Continuous (M H) := fun H => by
    have h : Continuous fun p : ℝ × X => H (p.2, T p.1) :=
      H.continuous.comp (continuous_snd.prodMk (hT.comp continuous_fst))
    exact ((continuous_fst.add (continuous_subtype_val.comp (hT.comp continuous_fst))).sub
      (continuous_subtype_val.comp (continuous_snd.comp h))).prodMk (continuous_fst.comp h)
  let f : D ≃ₜ D :=
    { toFun := fun p => ⟨M G p.1, (fwd p.1 p.2).1⟩
      invFun := fun p => ⟨M G.symm p.1, (bwd p.1 p.2).1⟩
      left_inv := fun p => Subtype.ext (fwd p.1 p.2).2
      right_inv := fun p => Subtype.ext (bwd p.1 p.2).2
      continuous_toFun := ((Mc G).comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((Mc G.symm).comp continuous_subtype_val).subtype_mk _ }
  have hfC : ∀ x : D, dist (f x : ℝ × X) x ≤ max 1 C := by
    intro x
    rw [Prod.dist_eq]
    refine max_le_max ?_ ?_
    · change dist (x.1.1 + (T x.1.1 : ℝ) - ((G (x.1.2, T x.1.1)).2 : ℝ)) x.1.1 ≤ 1
      rw [Real.dist_eq]
      have a := (T x.1.1).2
      have b := (G (x.1.2, T x.1.1)).2.2
      rw [abs_le]
      constructor <;> linarith [a.1, a.2, b.1, b.2]
    · change dist (G (x.1.2, T x.1.1)).1 x.1.2 ≤ C
      rw [dist_eq_norm]
      exact hC (x.1.2, T x.1.1)
  have d4 : (0 : ℝ) < 4 := by norm_num
  let H : D ≃ₜ D := compressed hsm d4 f hfC
  have hHC : ∀ x : D, dist (H x : ℝ × X) x ≤ 8 := by
    intro x
    rcases lt_or_ge ‖(x : ℝ × X)‖ 4 with h | h
    · have h1 : ‖(H x : ℝ × X)‖ < 4 := by
        change ‖(compressedMap hsm d4 f x : ℝ × X)‖ < 4
        unfold compressedMap
        rw [dite_eq_left h]
        exact norm_compress_lt d4 _
      rw [dist_eq_norm]
      exact (norm_sub_le _ _).trans (by linarith)
    · rw [show H x = x from norm_compressed_sub_le hsm d4 f hfC x h, dist_self]
      norm_num
  let A := alexander hsm H hHC
  have fixf : ∀ p : D, 1 - δ ≤ ‖p.1.2.1‖ ∨ 1 - δ ≤ p.1.1 → f p = p := by
    intro p hp
    have h : G (p.1.2, T p.1.1) = (p.1.2, T p.1.1) := by
      refine hrel _ (hp.imp id fun h => ?_)
      change (T p.1.1 : ℝ) ≤ δ
      change max 0 (min 1 (1 - p.1.1)) ≤ δ
      exact max_le δ0.le ((min_le_right _ _).trans (by linarith))
    refine Subtype.ext (Prod.ext ?_ ?_)
    · change p.1.1 + (T p.1.1 : ℝ) - ((G (p.1.2, T p.1.1)).2 : ℝ) = p.1.1
      rw [h]
      ring
    · change (G (p.1.2, T p.1.1)).1 = p.1.2
      rw [h]
  have grow : ∀ (p y : D) (c : ℝ), 0 < c → c ≤ 1 → c • (y : ℝ × X) = p →
      (1 - δ ≤ ‖p.1.2.1‖ ∨ 1 - δ ≤ p.1.1) → 1 - δ ≤ ‖y.1.2.1‖ ∨ 1 - δ ≤ y.1.1 := by
    intro p y c c0 c1 e hp
    have e1 : c * y.1.1 = p.1.1 := congrArg Prod.fst e
    have e2 : c • y.1.2.1 = p.1.2.1 := congrArg (fun z : ℝ × X => z.2.1) e
    refine hp.imp (fun h => h.trans ?_) fun h => h.trans ?_
    · rw [← e2, norm_smul, Real.norm_of_nonneg c0.le]
      exact mul_le_of_le_one_left (norm_nonneg _) c1
    · rw [← e1]
      exact mul_le_of_le_one_left y.2 c1
  have fixH : ∀ p : D, 1 - δ ≤ ‖p.1.2.1‖ ∨ 1 - δ ≤ p.1.1 → H p = p := fun p hp =>
    compressed_apply_of_fix hsm d4 f hfC p fun y c c0 c1 e =>
      fixf y (grow p y c c0 c1 e hp)
  have fixA : ∀ (s : unitInterval) (p : D), 1 - δ ≤ ‖p.1.2.1‖ ∨ 1 - δ ≤ p.1.1 →
      A.slice s p = p := by
    intro s p hp
    by_cases hs : (s : ℝ) = 0
    · have : s = 0 := Subtype.ext hs
      rw [this, alexander_slice_zero]
      rfl
    refine alexander_slice_fix hsm H hHC s p fun y e => fixH y ?_
    exact grow p y s (lt_of_le_of_ne s.2.1 (Ne.symm hs)) s.2.2 e hp
  have one_le : ∀ p : D, 1 ≤ p.1.1 → 1 - δ ≤ ‖p.1.2.1‖ ∨ 1 - δ ≤ p.1.1 :=
    fun p hp => Or.inr (by linarith)
  have keep : ∀ (s : unitInterval) (p : D), p.1.1 ≤ 1 → (A.slice s p).1.1 ≤ 1 := fun s p hp =>
    apply_fst_le_one (A.slice s) (A.slice s).injective (fun p hp => fixA s p (one_le p hp)) p hp
  have keep' : ∀ (s : unitInterval) (p : D), p.1.1 ≤ 1 → ((A.slice s).symm p).1.1 ≤ 1 :=
    fun s p hp => apply_fst_le_one (A.slice s).symm (A.slice s).symm.injective
      (fun p hp => by
        conv_lhs => rw [← fixA s p (one_le p hp)]
        exact (A.slice s).symm_apply_apply p) p hp
  let em : X × unitInterval → D := fun w =>
    ⟨(1 - (w.2 : ℝ), w.1), show (0 : ℝ) ≤ 1 - (w.2 : ℝ) from sub_nonneg.2 w.2.2.2⟩
  have emc : Continuous em :=
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).prodMk
      continuous_fst).subtype_mk _
  have em1 : ∀ w, (em w).1.1 ≤ 1 := fun w => by
    change 1 - (w.2 : ℝ) ≤ 1
    linarith [w.2.2.1]
  let back : D → X × unitInterval := fun p => (p.1.2, projIcc 0 1 zero_le_one (1 - p.1.1))
  have backc : Continuous back :=
    (continuous_snd.comp continuous_subtype_val).prodMk
      (continuous_projIcc.comp (continuous_const.sub
        (continuous_fst.comp continuous_subtype_val)))
  have back_em : ∀ w, back (em w) = w := fun w => by
    refine Prod.ext rfl ?_
    change projIcc 0 1 zero_le_one (1 - (1 - (w.2 : ℝ))) = w.2
    rw [sub_sub_cancel, projIcc_val]
  have em_back : ∀ p : D, p.1.1 ≤ 1 → em (back p) = p := fun p hp => by
    have hp0 : (0 : ℝ) ≤ p.1.1 := p.2
    refine Subtype.ext (Prod.ext ?_ rfl)
    change 1 - (projIcc 0 1 zero_le_one (1 - p.1.1) : ℝ) = p.1.1
    rw [projIcc_of_mem zero_le_one ⟨by linarith, by linarith⟩]
    exact sub_sub_cancel _ _
  let h : Isotopy (X × unitInterval) (X × unitInterval) :=
    { toFun := fun z => (z.1, back (A.slice z.1 (em z.2)))
      invFun := fun z => (z.1, back ((A.slice z.1).symm (em z.2)))
      left_inv := fun z => Prod.ext rfl (by
        change back ((A.slice z.1).symm (em (back (A.slice z.1 (em z.2))))) = z.2
        rw [em_back _ (keep _ _ (em1 _)), Homeomorph.symm_apply_apply, back_em])
      right_inv := fun z => Prod.ext rfl (by
        change back (A.slice z.1 (em (back ((A.slice z.1).symm (em z.2))))) = z.2
        rw [em_back _ (keep' _ _ (em1 _)), Homeomorph.apply_symm_apply, back_em])
      continuous_toFun := by
        refine continuous_fst.prodMk (backc.comp ?_)
        exact continuous_snd.comp (A.toHomeomorph.continuous.comp
          (continuous_fst.prodMk (emc.comp continuous_snd)))
      continuous_invFun := by
        refine continuous_fst.prodMk (backc.comp ?_)
        exact continuous_snd.comp (A.toHomeomorph.symm.continuous.comp
          (continuous_fst.prodMk (emc.comp continuous_snd)))
      fst_apply := fun _ => rfl }
  have hs : ∀ s w, h.slice s w = back (A.slice s (em w)) := fun _ _ => rfl
  have fixh : ∀ (s : unitInterval) (w : X × unitInterval),
      1 - δ ≤ ‖w.1.1‖ ∨ (w.2 : ℝ) ≤ δ → h.slice s w = w := by
    intro s w hw
    have e : A.slice s (em w) = em w := by
      refine fixA s (em w) (hw.imp id fun hw => ?_)
      change 1 - δ ≤ 1 - (w.2 : ℝ)
      linarith
    rw [hs, e, back_em]
  have h0 : h.slice 0 = Homeomorph.refl _ := by
    refine Homeomorph.ext fun w => ?_
    rw [hs, alexander_slice_zero]
    exact back_em w
  refine ⟨h, h0, ?_, ?_, ?_, 4, ?_⟩
  · have small : IsOpen {w : X × unitInterval | ‖w.1‖ < 2 ∧ ‖(G w).1‖ < 2} :=
      (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_norm.comp (continuous_fst.comp G.continuous)) continuous_const)
    refine isImbeddingNear_of_eqOn hemb ⟨_, small⟩ (fun w hw => ?_) (fun w hw => ?_)
      (h.slice 1).isOpenEmbedding
    · refine ⟨?_, hnorm w hw⟩
      have a := mem_closedBall_zero_iff.1 hw.1.1
      have b := mem_closedBall_zero_iff.1 hw.1.2
      exact (max_le a b).trans_lt one_lt_two
    · have hw0 := w.2.2.1
      have hw1 := w.2.2.2
      have np : ‖(em w : ℝ × X)‖ ≤ 4 / 2 := by
        refine max_le ?_ (by linarith [hw.1])
        change ‖1 - (w.2 : ℝ)‖ ≤ 4 / 2
        rw [Real.norm_of_nonneg (by linarith)]
        linarith
      have eT : T (em w).1.1 = w.2 := by
        refine Subtype.ext ?_
        rw [hTm _ (em w).2 (em1 w)]
        exact sub_sub_cancel _ _
      have ef : (f (em w) : ℝ × X) = (1 - ((G w).2 : ℝ), (G w).1) := by
        have eG : G ((em w).1.2, T (em w).1.1) = G w := by
          rw [eT]
        refine Prod.ext ?_ (congrArg Prod.fst eG)
        change (em w).1.1 + (T (em w).1.1 : ℝ) - ((G ((em w).1.2, T (em w).1.1)).2 : ℝ) =
          1 - ((G w).2 : ℝ)
        rw [eG, eT]
        change 1 - (w.2 : ℝ) + (w.2 : ℝ) - _ = _
        ring
      have ef' : f (em w) = em (G w) := Subtype.ext ef
      have nf : ‖(f (em w) : ℝ × X)‖ ≤ 4 / 2 := by
        rw [ef]
        refine max_le ?_ (by linarith [hw.2])
        change ‖1 - ((G w).2 : ℝ)‖ ≤ 4 / 2
        have a := (G w).2.2.1
        have b := (G w).2.2.2
        rw [Real.norm_of_nonneg (by linarith)]
        linarith
      have eH : H (em w) = em (G w) :=
        (compressed_apply_of_le hsm d4 f hfC (em w) np nf).trans ef'
      rw [hs, alexander_slice_one, eH, back_em]
  · refine ⟨{w | 1 - δ < ‖w.1.1‖ ∨ (w.2 : ℝ) < δ}, ?_, ?_, fun s w hw => ?_⟩
    · exact (isOpen_lt continuous_const
        (continuous_norm.comp (continuous_fst.comp continuous_fst))).union
        (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
    · rintro w (hw | hw)
      · exact Or.inl (lt_of_lt_of_le (by linarith) hw)
      · refine Or.inr ?_
        rw [hw]
        exact δ0
    · rw [fixh s w (hw.imp le_of_lt le_of_lt), h0]
      rfl
  · rintro s w ⟨-, hw⟩
    refine ⟨mem_univ _, ?_⟩
    rw [mem_singleton_iff] at hw ⊢
    have p0 : (em w).1.1 = 0 := by
      change 1 - (w.2 : ℝ) = 0
      rw [hw]
      exact sub_self _
    have q0 : (A.slice s (em w)).1.1 = 0 := by
      have lv : ∀ p : D, p.1.1 = 0 → (H p).1.1 = 0 := by
        intro p hp
        change (compressedMap hsm d4 f p).1.1 = 0
        unfold compressedMap
        split_ifs with hlt
        · have e0 : (expand 4 (p : ℝ × X)).1 = 0 := by
            change expandRatio 4 ‖(p : ℝ × X)‖ * p.1.1 = 0
            rw [hp, mul_zero]
          have T1 : T 0 = 1 := by
            refine Subtype.ext ?_
            rw [hTm 0 le_rfl zero_le_one, sub_zero]
            rfl
          have fz : ∀ q : D, q.1.1 = 0 → (f q).1.1 = 0 := by
            intro q hq
            change q.1.1 + (T q.1.1 : ℝ) - ((G (q.1.2, T q.1.1)).2 : ℝ) = 0
            have e1 : (G (q.1.2, T q.1.1)).2 = 1 := (htop _).2 (by rw [hq, T1])
            rw [e1, hq, T1]
            norm_num
          exact mul_eq_zero_of_right _ (fz _ e0)
        · exact hp
      change (alexanderMap hsm H s (em w)).1.1 = 0
      unfold alexanderMap
      split_ifs with hz
      · exact p0
      · refine mul_eq_zero_of_right _ (lv _ ?_)
        change (s : ℝ)⁻¹ * (em w).1.1 = 0
        rw [p0, mul_zero]
    rw [hs]
    change projIcc 0 1 zero_le_one (1 - (A.slice s (em w)).1.1) = 1
    rw [q0, sub_zero]
    exact projIcc_right _
  · intro s w hw
    have big : 4 ≤ ‖(em w : ℝ × X)‖ :=
      hw.trans ((le_max_right _ _).trans (le_max_right _ _))
    have e : A.slice s (em w) = em w := by
      by_cases hz : (s : ℝ) = 0
      · have : s = 0 := Subtype.ext hz
        rw [this, alexander_slice_zero]
        rfl
      refine alexander_slice_fix hsm H hHC s (em w) fun y e => ?_
      refine norm_compressed_sub_le hsm d4 f hfC y (big.trans ?_)
      rw [← e, norm_smul, Real.norm_of_nonneg s.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) s.2.2
    rw [hs, e, back_em]

end Novikov
