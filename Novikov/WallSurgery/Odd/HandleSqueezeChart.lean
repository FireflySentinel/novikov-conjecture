module

public import Novikov.WallSurgery.Odd.HandleSqueezeTools
public import Novikov.WallSurgery.Odd.HandleFraming
public import Novikov.WallSurgery.Odd.FingerStraight
public import Novikov.WallSurgery.Normal.Complete

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module
open Novikov.SmoothCobordism (HandleSphere IsSmoothOpenEmbedding)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover)
open scoped Manifold ContDiff RealInnerProductSpace ENNReal

namespace Novikov.WallSurgery.Odd

open Novikov.Wall

universe u v

variable {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ}
  {z : OAI.Topology.SingularHomology.Chains ℤ U.space (2 * k + 1)} {ι : Type} [Fintype ι]

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

local notation "S" => HandleSphere (k + 1)

local notation "e₀" => (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin (k + 1)))

theorem exists_handleChart_of_drag (hk : 2 ≤ k) (P : DegreeOneNormalMap.{u} w U A ξ k z)
    (f : ι → FramedTube U P.map k) (hf : P.IsTubeSystem f) (i j : ι) (hij : i ≠ j)
    (H : P.manifold → P.manifold) (Γ : C(Cover U P.map, Cover U P.map))
    (hHs : ContMDiff (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) ∞ H)
    (hHb : ∀ x, Bijective (mfderiv (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) H x))
    (hHi : Injective H)
    (hHint : ∀ x, (manifoldModel (2 * k + 1)).IsInteriorPoint x →
      (manifoldModel (2 * k + 1)).IsInteriorPoint (H x))
    (hΓ : ∀ y, (Γ y).1.1 = H y.1.1) {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hfix : ∀ l a (v : F₁), ‖v‖ ≤ r → Γ (f l (a, v)) = f l (a, v))
    (hgerm : ∀ u : F₁ × F₂, ‖u‖ < δ →
      Γ (f j (fibreTwist k (polarMap k (u + handleShift k)))) =
        f i (fibreTwist k (polarMap k u))) :
    ∃ (g : ι → FramedTube U P.map k) (hg : P.IsTubeSystem g), coreClass g = coreClass f ∧
      hg.relations = hf.relations ∧ Nonempty (HandleChart P g i j) := by
  classical
  have hk0 : 0 < k := lt_of_lt_of_le two_pos hk
  have hTs : ∀ l, ContMDiff (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
      fun p => (f l p).1.1 := fun l =>
    (hf.framed l).isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff
  have hTl : ∀ l, IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
      fun p => (f l p).1.1 := fun l => (hf.framed l).isSmoothOpenEmbedding.isLocalDiffeomorph
  have hTi : ∀ l, Injective fun p => (f l p).1.1 := fun l =>
    (hf.framed l).isSmoothOpenEmbedding.isOpenEmbedding.injective
  have hTd : ∀ {l m : ι}, l ≠ m → ∀ p q, (f l p).1.1 ≠ (f m q).1.1 := fun h p q e =>
    Set.disjoint_left.1 (hf.disjoint h) (mem_range_self p) ⟨q, e.symm⟩
  have hfixm : ∀ l a (v : F₁), ‖v‖ ≤ r → H (f l (a, v)).1.1 = (f l (a, v)).1.1 := by
    intro l a v hv
    rw [← hΓ, hfix l a v hv]
  set ψ : S × F₁ → P.manifold := fun s => H (f j (fibreTwist k s)).1.1 with hψ
  have htw : ContMDiff (tubeModel (k + 1) k) (tubeModel (k + 1) k) ∞ (fibreTwist k) :=
    (isLocalDiffeomorph_fibreTwist k).contMDiff
  have hψs : ContMDiff (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞ ψ :=
    hHs.comp ((hTs j).comp htw)
  have hψi : Injective ψ := fun a b h => injective_fibreTwist k (hTi j (hHi h))
  have hψl : IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞ ψ := by
    refine isLocalDiffeomorph_of_bijective_mfderiv hψs (fun x => ?_) fun x =>
      hHint _ ((hf.framed j).isInteriorPoint _)
    have h₁ : ContMDiff (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
        fun s => (f j (fibreTwist k s)).1.1 := (hTs j).comp htw
    have h₂ := mfderiv_comp x ((hHs.mdifferentiableAt (by simp)) :
      MDifferentiableAt (manifoldModel (2 * k + 1)) (manifoldModel (2 * k + 1)) H
        (f j (fibreTwist k x)).1.1) (h₁.mdifferentiableAt (by simp))
    have h₃ := mfderiv_comp x (((hTs j).mdifferentiableAt (by simp)) :
      MDifferentiableAt (tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
        (fun p => (f j p).1.1) (fibreTwist k x))
      ((htw.mdifferentiableAt (by simp)) :
        MDifferentiableAt (tubeModel (k + 1) k) (tubeModel (k + 1) k) (fibreTwist k) x)
    change Bijective (mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
      (H ∘ fun s => (f j (fibreTwist k s)).1.1) x)
    rw [h₂]
    refine (hHb _).comp ?_
    change Bijective (mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
      ((fun p => (f j p).1.1) ∘ fibreTwist k) x)
    rw [h₃]
    exact ((hTl j _).mfderivToContinuousLinearEquiv (by simp)).bijective.comp
      ((isLocalDiffeomorph_fibreTwist k x).mfderivToContinuousLinearEquiv (by simp)).bijective
  set Φ : F₁ × F₂ → P.manifold := fun u => (f i (fibreTwist k (polarMap k u))).1.1 with hΦ
  set s₀ : Set (F₁ × F₂) := {u | u.1 ≠ handleCenter k} with hs₀
  have hs₀o : IsOpen s₀ := isOpen_ne_fun continuous_fst continuous_const
  have hΦl : ∀ u ∈ s₀, IsLocalDiffeomorphAt 𝓘(ℝ, F₁ × F₂) (manifoldModel (2 * k + 1)) ∞ Φ u := by
    intro u hu
    exact IsLocalDiffeomorphAt.comp
      (hf := IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorphAt_polarMap k hu)
        (hg := isLocalDiffeomorph_fibreTwist k _))
      (hg := hTl i _)
  have hΦi : InjOn Φ s₀ := by
    intro a ha b hb h
    have e := injective_fibreTwist k (hTi i h)
    have e' := congrArg (polarInv k) e
    rwa [polarInv_polarMap k ha, polarInv_polarMap k hb] at e'
  have hc0 : handleCenter k ≠ 0 := fun h => by
    have h' := congrArg (fun y : F₁ => y 0) h
    change handleCenter k 0 = 0 at h'
    rw [handleCenter_zero] at h'
    norm_num at h'
  set cl : S := -basePoint k with hcl
  set cr : S := basePoint k with hcr
  set Kr : Set P.manifold := ψ '' handleCap cr with hKr
  have hKrc : IsCompact Kr := (isCompact_handleCap cr).image hψs.continuous
  have hcoreK : ∀ a : S, (f i (a, 0)).1.1 ∉ Kr := by
    rintro a ⟨s, -, hs⟩
    have h0 := hfixm i a 0 (by rw [norm_zero]; exact hr.le)
    exact hTd hij.symm _ _ (hHi (hs.trans h0.symm))
  have h2e : polarMap k (((2 : ℝ) • e₀ : F₁), (0 : F₂)) = (cl, 0) := by
    rw [polarMap_axis (by norm_num : (2 : ℝ) < 3), sub_self, zero_smul]
  have h2mem : (((2 : ℝ) • e₀ : F₁), (0 : F₂)) ∈ s₀ := by
    intro h
    have h' := congrArg (fun y : F₁ => y 0) h
    change ((2 : ℝ) • e₀ : F₁) 0 = handleCenter k 0 at h'
    rw [handleCenter_zero, PiLp.smul_apply, PiLp.single_apply, ite_eq_left rfl,
      smul_eq_mul] at h'
    norm_num at h'
  obtain ⟨r₁, hr₁, hr₁K⟩ : ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ u : F₁ × F₂,
      ‖u - (((2 : ℝ) • e₀ : F₁), (0 : F₂))‖ < r₁ → Φ u ∉ Kr := by
    have hmem : Φ (((2 : ℝ) • e₀ : F₁), (0 : F₂)) ∉ Kr := by
      change (f i (fibreTwist k (polarMap k (((2 : ℝ) • e₀ : F₁), (0 : F₂))))).1.1 ∉ Kr
      rw [h2e, fibreTwist_zero]
      exact hcoreK _
    have hev : ∀ᶠ u in 𝓝 (((2 : ℝ) • e₀ : F₁), (0 : F₂)), Φ u ∉ Kr :=
      (hΦl _ h2mem).contMDiffAt.continuousAt.preimage_mem_nhds
        (hKrc.isClosed.isOpen_compl.mem_nhds hmem)
    obtain ⟨r₁, hr₁, h⟩ := Metric.eventually_nhds_iff.1 hev
    exact ⟨r₁, hr₁, fun u hu => h (by rwa [dist_eq_norm])⟩
  set δ₀ : ℝ := min (δ / 4) (1 / 2) with hδ₀
  set δ₁ : ℝ := min (r₁ / 2) (1 / 2) with hδ₁
  have hδ₀0 : 0 < δ₀ := lt_min (by linarith) (by norm_num)
  have hδ₁0 : 0 < δ₁ := lt_min (by linarith) (by norm_num)
  have hδ₀1 : δ₀ ≤ 1 / 2 := min_le_right _ _
  have hδ₀δ : δ₀ ≤ δ / 4 := min_le_left _ _
  have hδ₁r : δ₁ ≤ r₁ / 2 := min_le_left _ _
  have hδ₁1 : δ₁ ≤ 1 / 2 := min_le_right _ _
  obtain ⟨ε, hε, hbend⟩ := exists_bend_bound k hδ₀0 hδ₁0
  set L : F₁ × F₂ →L[ℝ] F₂ × F₂ :=
    ((ContinuousLinearMap.snd ℝ ℝ F₂).comp (splitHead k : F₁ →L[ℝ] ℝ × F₂)).prodMap
      (ContinuousLinearMap.id ℝ F₂) with hL
  set Z : Set (F₂ × F₂) := L '' {u | u ∈ s₀ ∧ Φ u ∈ Kr} with hZ
  have hZd : dimH Z ≤ k := by
    set ψc : Bool → F₂ → P.manifold := fun b x => ψ (capSphere' b x, 0) with hψc
    set ψa : ℝ → P.manifold := fun t => ψ (cr, t • e₀) with hψa
    have hψcs : ∀ b, ContMDiff 𝓘(ℝ, F₂) (manifoldModel (2 * k + 1)) ∞ (ψc b) := fun b =>
      hψs.comp ((contMDiff_capSphere' (d := k) b).prodMk (contMDiff_const (c := (0 : F₁))))
    have hψas : ContMDiff 𝓘(ℝ, ℝ) (manifoldModel (2 * k + 1)) ∞ ψa :=
      hψs.comp ((contMDiff_const (c := cr)).prodMk
        (contDiff_id.smul contDiff_const).contMDiff)
    have hsub : Z ⊆ (L '' {u | u ∈ s₀ ∧ ∃ x, Φ u = ψc false x} ∪
        L '' {u | u ∈ s₀ ∧ ∃ x, Φ u = ψc true x}) ∪ L '' {u | u ∈ s₀ ∧ ∃ x, Φ u = ψa x} := by
      rintro _ ⟨u, ⟨hu, s, hs, e⟩, rfl⟩
      rcases hs with ⟨a, rfl⟩ | ⟨t, -, rfl⟩
      · obtain ⟨b, x, hx⟩ := exists_capSphere_eq a
        have e' : Φ u = ψc b x := by
          change Φ u = ψ (capSphere' b x, 0)
          rw [hx]
          exact e.symm
        cases b
        · exact Or.inl (Or.inl ⟨u, ⟨hu, x, e'⟩, rfl⟩)
        · exact Or.inl (Or.inr ⟨u, ⟨hu, x, e'⟩, rfl⟩)
      · exact Or.inr ⟨u, ⟨hu, t, e.symm⟩, rfl⟩
    have hc : ∀ b, dimH (L '' {u | u ∈ s₀ ∧ ∃ x, Φ u = ψc b x}) ≤ k := fun b => by
      have h := dimH_preimage_le (manifoldModel (2 * k + 1)) hs₀o hΦl hΦi (hψcs b) L
      rwa [finrank_euclideanSpace_fin] at h
    have ha : dimH (L '' {u | u ∈ s₀ ∧ ∃ x, Φ u = ψa x}) ≤ k := by
      have h := dimH_preimage_le (manifoldModel (2 * k + 1)) hs₀o hΦl hΦi hψas L
      rw [finrank_self] at h
      exact h.trans (by exact_mod_cast hk0)
    refine (dimH_mono hsub).trans ?_
    rw [dimH_union, dimH_union]
    exact max_le (max_le (hc false) (hc true)) ha
  have hZc : Dense Zᶜ := by
    refine dense_compl_of_dimH_lt_finrank (hZd.trans_lt ?_)
    rw [finrank_prod, finrank_euclideanSpace_fin]
    exact_mod_cast (show k < k + k by omega)
  obtain ⟨vp, ⟨hvpn, hvp2⟩, hvpZ⟩ : ∃ vp : F₂ × F₂,
      (‖vp‖ < min ε (min δ₀ δ₁) ∧ vp.2 ≠ 0) ∧ vp ∈ Zᶜ := by
    have hW : IsOpen {vp : F₂ × F₂ | ‖vp‖ < min ε (min δ₀ δ₁) ∧ vp.2 ≠ 0} :=
      (isOpen_lt continuous_norm continuous_const).inter
        (isOpen_ne_fun continuous_snd continuous_const)
    have hm : 0 < min ε (min δ₀ δ₁) := lt_min hε (lt_min hδ₀0 hδ₁0)
    have hne : {vp : F₂ × F₂ | ‖vp‖ < min ε (min δ₀ δ₁) ∧ vp.2 ≠ 0}.Nonempty := by
      set q : F₂ := (min ε (min δ₀ δ₁) / 2) • EuclideanSpace.single (⟨0, hk0⟩ : Fin k) 1 with hq
      have hqn : ‖q‖ = min ε (min δ₀ δ₁) / 2 := by
        rw [hq, norm_smul, PiLp.norm_single, norm_one, mul_one,
          Real.norm_of_nonneg (by positivity)]
      refine ⟨(0, q), ?_, fun h => ?_⟩
      · rw [Prod.norm_def, norm_zero, hqn, max_eq_right (by positivity)]
        exact half_lt_self hm
      · have h' : ‖q‖ = 0 := by
          change q = 0 at h
          rw [h, norm_zero]
        rw [hqn] at h'
        linarith
    exact hZc.inter_open_nonempty _ hW hne
  set vb : F₁ × F₂ := ((splitHead k).symm (0, vp.1), vp.2) with hvb
  have hvn : ‖vb‖ = ‖vp‖ := by
    have h : ‖(splitHead k).symm (0, vp.1)‖ = ‖vp.1‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [norm_sq_splitHead_symm]
      ring
    rw [hvb, Prod.norm_def, Prod.norm_def]
    change max ‖(splitHead k).symm (0, vp.1)‖ ‖vp.2‖ = _
    rw [h]
  have hvε : ‖vb‖ < ε := hvn ▸ hvpn.trans_le (min_le_left _ _)
  have hvδ₀ : ‖vb‖ < δ₀ := hvn ▸ hvpn.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hvδ₁ : ‖vb‖ < δ₁ := hvn ▸ hvpn.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hbi, hbd⟩ := hbend vb hvε
  have hLv : L vb = vp := by
    refine Prod.ext ?_ rfl
    change (splitHead k ((splitHead k).symm (0, vp.1))).2 = vp.1
    rw [ContinuousLinearEquiv.apply_symm_apply]
  have hR : ∀ s ∈ handleCap cl, ∀ s' ∈ handleCap cr,
      (f i (fibreTwist k (pinch k δ₀ δ₁ vb s))).1.1 = ψ s' →
        s = polarMap k 0 ∧ s' = polarMap k (handleShift k) := by
    intro s hs s' hs' e
    have hK : (f i (fibreTwist k (pinch k δ₀ δ₁ vb s))).1.1 ∈ Kr := ⟨s', hs', e.symm⟩
    rcases hs with ⟨a, rfl⟩ | ⟨t, ht, rfl⟩
    · exfalso
      rw [pinch_of_le k hδ₁0 (show ((a, (0 : F₁)) : S × F₁).2 0 ≤ δ₁ / 2 by
        change (0 : ℝ) ≤ δ₁ / 2
        positivity), fibreTwist_zero] at hK
      exact hcoreK a hK
    dsimp only at e hK ⊢
    set τ : ℝ := 2 - t with hτ
    have hτ0 : 0 ≤ τ := by linarith [ht.2]
    have hτ2 : τ ≤ 2 := by linarith [ht.1]
    have hsp : ((cl, t • e₀) : S × F₁) = polarMap k (τ • e₀, 0) := by
      rw [polarMap_axis (by linarith : τ < 3)]
      congr 2
      rw [hτ]
      ring_nf
    have hp₀ : ((τ • e₀ : F₁), (0 : F₂)).1 ≠ handleCenter k := by
      intro h
      have h' := congrArg (fun y : F₁ => y 0) h
      change (τ • e₀ : F₁) 0 = handleCenter k 0 at h'
      rw [handleCenter_zero, PiLp.smul_apply, PiLp.single_apply, ite_eq_left rfl,
        smul_eq_mul, mul_one] at h'
      linarith
    set u : F₁ × F₂ := bend k δ₀ δ₁ vb (τ • e₀, 0) with hu
    have hus : u ∈ s₀ := bend_fst_ne k hδ₁0 hbi hp₀
    have hub : u = (τ • e₀, 0) + bendBump δ₀ δ₁ τ • vb := by
      rw [hu, bend, bendCut_axis]
    have hΦu : Φ u = ψ s' := by
      change (f i (fibreTwist k (polarMap k u))).1.1 = ψ s'
      rw [← e, hsp, pinch_polarMap k hp₀]
    have hΦK : Φ u ∈ Kr := hΦu ▸ ⟨s', hs', rfl⟩
    have hbn : ‖bendBump δ₀ δ₁ τ • vb‖ ≤ ‖vb‖ := by
      have h₀ : 0 ≤ bendBump δ₀ δ₁ τ :=
        mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
      have h₁ : bendBump δ₀ δ₁ τ ≤ 1 :=
        (mul_le_of_le_one_left (Real.smoothTransition.nonneg _)
          (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)
      rw [norm_smul, Real.norm_of_nonneg h₀]
      exact mul_le_of_le_one_left (norm_nonneg _) h₁
    have haxis : ∀ x : ℝ, ‖((x • e₀ : F₁), (0 : F₂))‖ = |x| := fun x => by
      rw [Prod.norm_def, norm_zero, norm_smul, PiLp.norm_single, norm_one, mul_one,
        Real.norm_eq_abs, max_eq_left (abs_nonneg _)]
    by_cases hbig : 2 - δ₁ < τ
    · refine absurd hΦK (hr₁K u ?_)
      have e' : u - (((2 : ℝ) • e₀ : F₁), (0 : F₂)) =
          (((τ - 2) • e₀ : F₁), (0 : F₂)) + bendBump δ₀ δ₁ τ • vb := by
        rw [hub]
        refine Prod.ext ?_ ?_
        · change τ • e₀ + (bendBump δ₀ δ₁ τ • vb).1 - (2 : ℝ) • e₀ =
            (τ - 2) • e₀ + (bendBump δ₀ δ₁ τ • vb).1
          module
        · change 0 + (bendBump δ₀ δ₁ τ • vb).2 - 0 = 0 + (bendBump δ₀ δ₁ τ • vb).2
          rw [sub_zero]
      rw [e']
      refine (norm_add_le _ _).trans_lt ?_
      rw [haxis, abs_of_nonpos (by linarith)]
      linarith
    by_cases hmid : δ₀ ≤ τ
    · refine absurd ?_ hvpZ
      refine ⟨u, ⟨hus, hΦK⟩, ?_⟩
      have h₁ := bendBump_of_mem hδ₀0 hδ₁0 hmid (not_lt.1 hbig)
      rw [hub, h₁, one_smul, map_add, hLv]
      have h0 : L ((τ • e₀ : F₁), (0 : F₂)) = 0 := by
        refine Prod.ext ?_ rfl
        change (splitHead k (τ • e₀)).2 = 0
        rw [← splitHead_symm_single, splitHead_symm_tail]
      rw [h0, zero_add]
    have hun : ‖u‖ < δ := by
      rw [hub]
      refine (norm_add_le _ _).trans_lt ?_
      rw [haxis, abs_of_nonneg hτ0]
      linarith [not_le.1 hmid]
    have hu1 : ‖u‖ < 1 := by
      rw [hub]
      refine (norm_add_le _ _).trans_lt ?_
      rw [haxis, abs_of_nonneg hτ0]
      linarith [not_le.1 hmid]
    have hg : Φ u = ψ (polarMap k (u + handleShift k)) := by
      change (f i (fibreTwist k (polarMap k u))).1.1 = _
      rw [← hgerm u hun, hΓ]
    have hs'e : polarMap k (u + handleShift k) = s' := hψi (hg.symm.trans hΦu)
    have hsh : (u + handleShift k).1 ≠ handleCenter k := by
      intro h
      change u.1 + (handleCenter k + handleCenter k) = handleCenter k at h
      have h' : u.1 = -handleCenter k := by
        rw [eq_neg_iff_add_eq_zero]
        have := congrArg (fun y => y - handleCenter k) h
        simpa [← add_assoc] using this
      have h₁ := (norm_fst_le u).trans_lt hu1
      rw [h', norm_neg, norm_handleCenter] at h₁
      norm_num at h₁
    rcases hs' with ⟨a, ha⟩ | ⟨σ, hσ, ha⟩
    · exfalso
      have h := congrArg (fun q : S × F₁ => q.2 0) (hs'e.trans ha.symm)
      dsimp only at h
      rw [polarMap_snd_zero] at h
      have h0 : ((0 : F₁) 0) = 0 := rfl
      rw [h0] at h
      change ‖u.1 + (handleCenter k + handleCenter k) - handleCenter k‖ - 1 = 0 at h
      rw [← add_assoc, add_sub_cancel_right] at h
      have h₁ := norm_sub_le (u.1 + handleCenter k) u.1
      rw [add_sub_cancel_left, norm_handleCenter] at h₁
      linarith [(norm_fst_le u).trans_lt hu1]
    have hσ3 : -3 < σ - 2 := by linarith [hσ.1]
    have hse : polarMap k (u + handleShift k) =
        polarMap k (((σ - 2) • e₀, (0 : F₂)) + handleShift k) := by
      rw [polarMap_axis_shift hσ3, hs'e, ← ha]
      congr 2
      ring_nf
    have hsh' : ((((σ - 2) • e₀ : F₁), (0 : F₂)) + handleShift k).1 ≠ handleCenter k := by
      intro h
      change (σ - 2) • e₀ + (handleCenter k + handleCenter k) = handleCenter k at h
      have h' := congrArg (fun y : F₁ => y 0) h
      change (σ - 2) • e₀ 0 + (handleCenter k 0 + handleCenter k 0) = handleCenter k 0 at h'
      rw [handleCenter_zero, PiLp.single_apply, ite_eq_left rfl, smul_eq_mul, mul_one] at h'
      linarith [hσ.1]
    have hue : u = ((σ - 2) • e₀, 0) := by
      have h := congrArg (polarInv k) hse
      rw [polarInv_polarMap k hsh, polarInv_polarMap k hsh'] at h
      exact add_right_cancel h
    have hb0 : bendBump δ₀ δ₁ τ = 0 := by
      have h := congrArg Prod.snd (hub.symm.trans hue)
      change 0 + bendBump δ₀ δ₁ τ • vp.2 = 0 at h
      rw [zero_add] at h
      exact (smul_eq_zero.1 h).resolve_right hvp2
    have hτσ : τ = σ - 2 := by
      have h := congrArg (fun q : F₁ × F₂ => q.1 0) (hub.symm.trans hue)
      dsimp only at h
      rw [hb0, zero_smul, add_zero] at h
      change (τ • e₀ : F₁) 0 = ((σ - 2) • e₀ : F₁) 0 at h
      rwa [PiLp.smul_apply, PiLp.smul_apply, PiLp.single_apply, ite_eq_left rfl, smul_eq_mul,
        smul_eq_mul, mul_one, mul_one] at h
    have hτ00 : τ = 0 := by linarith [hσ.2]
    constructor
    · rw [hsp, hτ00, zero_smul]
      rfl
    · have h0 : σ - 2 = 0 := by rw [← hτσ, hτ00]
      rw [← hs'e, hse, h0, zero_smul]
      congr 1
      exact Prod.ext (zero_add _) (zero_add _)
  have hsq : ∀ l : ℝ, 0 < l → l ≤ 1 → ∀ p ∈ handleDomain k,
      (handleSqueeze k l p).1 ≠ handleCenter k ∧ (handleSqueeze k l p + handleShift k).1 ≠ handleCenter k := by
    intro l hl hl1 p hp
    have key : (handleSqueeze k l p).1 ≠ handleCenter k ∧ (handleSqueeze k l p).1 ≠ -handleCenter k := by
      by_cases h3 : 3 ≤ p.1 0 ^ 2
      · rw [squeeze_of_three_le k l h3]
        obtain ⟨-, h₁, h₂⟩ := hp
        constructor
        · intro h
          rw [h, sub_self, norm_zero] at h₁
          norm_num at h₁
        · intro h
          rw [h, neg_add_cancel, norm_zero] at h₂
          norm_num at h₂
      have habs : |(handleSqueeze k l p).1 0| < 3 := by
        rw [squeeze_fst_zero, abs_mul, abs_of_pos (squeezeScale_pos hl hl1 _)]
        have h₁ : squeezeScale l (p.1 0) ≤ 1 := by
          have h := mul_le_of_le_one_right (sub_nonneg.2 hl1) (squeezeGate_le_one (p.1 0))
          unfold squeezeScale
          linarith
        refine (mul_le_of_le_one_left (abs_nonneg _) h₁).trans_lt ?_
        exact abs_lt_of_sq_lt_sq (by nlinarith [not_le.1 h3]) (by norm_num)
      constructor
      · intro h
        rw [h, handleCenter_zero] at habs
        norm_num at habs
      · intro h
        rw [h, PiLp.neg_apply, handleCenter_zero] at habs
        norm_num at habs
    refine ⟨key.1, fun h => key.2 ?_⟩
    change (handleSqueeze k l p).1 + (handleCenter k + handleCenter k) = handleCenter k at h
    rw [eq_neg_iff_add_eq_zero]
    have := congrArg (fun y => y - handleCenter k) h
    simpa [← add_assoc] using this
  have hgood : ∃ η : ℝ, 0 < η ∧ η ≤ min δ₀ (min 1 δ) ∧
      ∀ p ∈ handleDomain k, ∀ p' ∈ handleDomain k, 1 ≤ p.1 0 → p'.1 0 ≤ -1 →
        (f i (fibreTwist k (pinch k δ₀ δ₁ vb
          (coneSqueeze k cl η (polarMap k (handleSqueeze k (η / 100) p)))))).1.1 ≠
        ψ (coneSqueeze k cr η (polarMap k (handleSqueeze k (η / 100) p' + handleShift k))) := by
    by_contra hcon
    set η₀ : ℝ := min δ₀ (min 1 δ) with hη₀
    have hη₀0 : 0 < η₀ := lt_min hδ₀0 (lt_min one_pos hδ)
    have hη₀1 : η₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    set η : ℕ → ℝ := fun n => η₀ * (1 / (n + 1)) with hη
    have hη0 : ∀ n, 0 < η n := fun n => mul_pos hη₀0 Nat.one_div_pos_of_nat
    have hηle : ∀ n, η n ≤ η₀ := fun n => by
      refine mul_le_of_le_one_right hη₀0.le ?_
      rw [div_le_one (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hηt : Tendsto η atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul η₀
      rwa [mul_zero] at h
    have hbad : ∀ n, ∃ p p' : F₁ × F₂, p ∈ handleDomain k ∧ p' ∈ handleDomain k ∧
        1 ≤ p.1 0 ∧ p'.1 0 ≤ -1 ∧
        (f i (fibreTwist k (pinch k δ₀ δ₁ vb
          (coneSqueeze k cl (η n) (polarMap k (handleSqueeze k (η n / 100) p)))))).1.1 =
        ψ (coneSqueeze k cr (η n)
          (polarMap k (handleSqueeze k (η n / 100) p' + handleShift k))) := by
      intro n
      by_contra h
      exact hcon ⟨η n, hη0 n, hηle n, fun p hp p' hp' h₁ h₂ e =>
        h ⟨p, p', hp, hp', h₁, h₂, e⟩⟩
    choose p p' hp hp' hp1 hp1' heq using hbad
    set a : ℕ → S × F₁ := fun n =>
      coneSqueeze k cl (η n) (polarMap k (handleSqueeze k (η n / 100) (p n))) with ha
    set b : ℕ → S × F₁ := fun n =>
      coneSqueeze k cr (η n) (polarMap k (handleSqueeze k (η n / 100) (p' n) + handleShift k)) with hb
    set K₃ : Set (S × F₁) := univ ×ˢ closedBall 0 3 with hK₃
    have : CompactSpace S := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
    have hK₃c : IsCompact (K₃ ×ˢ K₃) :=
      (isCompact_univ.prod (isCompact_closedBall _ _)).prod
        (isCompact_univ.prod (isCompact_closedBall _ _))
    have hmem : ∀ n, (a n, b n) ∈ K₃ ×ˢ K₃ := by
      intro n
      have h₁ := hηle n
      refine ⟨⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩,
        ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩⟩
      · exact (norm_coneSqueeze_lt k (hη0 n) _).le.trans (by linarith)
      · exact (norm_coneSqueeze_lt k (hη0 n) _).le.trans (by linarith)
    obtain ⟨⟨s, s'⟩, -, φ, hφ, hlim⟩ := hK₃c.tendsto_subseq hmem
    have hs : Tendsto (fun n => a (φ n)) atTop (𝓝 s) := (continuous_fst.tendsto _).comp hlim
    have hs' : Tendsto (fun n => b (φ n)) atTop (𝓝 s') := (continuous_snd.tendsto _).comp hlim
    have hηφ : Tendsto (fun n => η (φ n)) atTop (𝓝 0) := hηt.comp hφ.tendsto_atTop
    have hcap : ∀ (c : S) (s : S × F₁), (s.2 = 0 ∨ s.1 = c ∧ ∃ t ∈ Icc (0 : ℝ) 2, s.2 = t • e₀) →
        s ∈ handleCap c := by
      rintro c ⟨s₁, s₂⟩ (h | ⟨h₁, t, ht, h₂⟩)
      · exact Or.inl ⟨s₁, Prod.ext rfl h.symm⟩
      · exact Or.inr ⟨t, ht, Prod.ext h₁.symm h₂.symm⟩
    have hsc : s ∈ handleCap cl :=
      hcap _ _ (coneSqueeze_limit k (fun n => hη0 (φ n)) hηφ hs)
    have hsc' : s' ∈ handleCap cr :=
      hcap _ _ (coneSqueeze_limit k (fun n => hη0 (φ n)) hηφ hs')
    have hcont : Continuous fun s : S × F₁ =>
        (f i (fibreTwist k (pinch k δ₀ δ₁ vb s))).1.1 :=
      (hTs i).continuous.comp (htw.continuous.comp
        (isLocalDiffeomorph_pinch k hδ₁0 hbi hbd).contMDiff.continuous)
    have hlimeq : (f i (fibreTwist k (pinch k δ₀ δ₁ vb s))).1.1 = ψ s' :=
      tendsto_nhds_unique_of_eventuallyEq ((hcont.tendsto s).comp hs)
        ((hψs.continuous.tendsto s').comp hs') (Eventually.of_forall fun n => heq (φ n))
    obtain ⟨es, es'⟩ := hR s hsc s' hsc' hlimeq
    have h0s : (0 : F₁ × F₂) ∈ s₀ := fun h => hc0 h.symm
    have hshs : (handleShift k).1 ≠ handleCenter k := by
      intro h
      change handleCenter k + handleCenter k = handleCenter k at h
      exact hc0 (by simpa using h)
    have hpc := (contMDiff_polarInv k).continuous
    set x : ℕ → F₁ × F₂ := fun n => polarInv k (a (φ n)) with hx
    set y : ℕ → F₁ × F₂ := fun n => polarInv k (b (φ n)) - handleShift k with hy
    have hxt : Tendsto x atTop (𝓝 0) := by
      have h := (hpc.tendsto s).comp hs
      rwa [es, polarInv_polarMap k h0s] at h
    have hyt : Tendsto y atTop (𝓝 0) := by
      have h := ((hpc.tendsto s').comp hs').sub_const (handleShift k)
      rwa [es', polarInv_polarMap k hshs, sub_self] at h
    have h20 : ∀ q : F₁ × F₂, q.1 ≠ handleCenter k → (polarMap k q).2 0 =
        ‖q.1 - handleCenter k‖ - 1 := fun q _ => polarMap_snd_zero k q
    have hz : Continuous fun s : S × F₁ => s.2 0 :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_snd
    have hs2 : -1 < s.2 0 := by
      rw [es, h20 0 h0s]
      change -1 < ‖(0 : F₁) - handleCenter k‖ - 1
      rw [zero_sub, norm_neg, norm_handleCenter]
      norm_num
    have hs2' : -1 < s'.2 0 := by
      rw [es', h20 _ hshs]
      change -1 < ‖handleCenter k + handleCenter k - handleCenter k‖ - 1
      rw [add_sub_cancel_right, norm_handleCenter]
      norm_num
    have hev : ∀ᶠ n in atTop, ‖x n‖ < min (δ₀ / 2) (min δ 1) ∧ ‖y n‖ < min δ 1 ∧
        -1 < (a (φ n)).2 0 ∧ -1 < (b (φ n)).2 0 := by
      have h₁ : ∀ᶠ n in atTop, ‖x n‖ < min (δ₀ / 2) (min δ 1) := by
        have h := hxt.norm
        rw [norm_zero] at h
        exact h.eventually_lt_const (lt_min (by positivity) (lt_min hδ one_pos))
      have h₂ : ∀ᶠ n in atTop, ‖y n‖ < min δ 1 := by
        have h := hyt.norm
        rw [norm_zero] at h
        exact h.eventually_lt_const (lt_min hδ one_pos)
      exact h₁.and (h₂.and ((((hz.tendsto s).comp hs).eventually_const_lt hs2).and
        (((hz.tendsto s').comp hs').eventually_const_lt hs2')))
    obtain ⟨n, hxn, hyn, han, hbn⟩ := hev.exists
    have hxδ₀ : ‖x n‖ < δ₀ / 2 := hxn.trans_le (min_le_left _ _)
    have hxδ : ‖x n‖ < δ := hxn.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hx1 : ‖x n‖ < 1 := hxn.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hax : polarMap k (x n) = a (φ n) := polarMap_polarInv k han
    have hby : polarMap k (y n + handleShift k) = b (φ n) := by
      rw [hy]
      dsimp only
      rw [sub_add_cancel]
      exact polarMap_polarInv k hbn
    have hxs : x n ∈ s₀ := polarInv_fst_ne k han
    have hyδ : ‖y n‖ < δ := hyn.trans_le (min_le_left _ _)
    have hys : y n ∈ s₀ := by
      intro h
      have h₁ := (norm_fst_le (y n)).trans_lt (hyn.trans_le (min_le_right _ _))
      rw [h, norm_handleCenter] at h₁
      norm_num at h₁
    have hx0 : (x n).1 0 ≤ δ₀ / 2 := by
      have h := (PiLp.norm_apply_le (x n).1 0).trans (norm_fst_le (x n))
      rw [Real.norm_eq_abs] at h
      exact (le_abs_self _).trans (h.trans hxδ₀.le)
    have hpa : pinch k δ₀ δ₁ vb (a (φ n)) = a (φ n) := by
      rw [← hax, pinch_polarMap k hxs, bend_of_le k hδ₀0 hx0]
    have hxy : x n = y n := by
      refine hΦi hxs hys ?_
      have h := heq (φ n)
      change (f i (fibreTwist k (pinch k δ₀ δ₁ vb (a (φ n))))).1.1 = ψ (b (φ n)) at h
      rw [hpa, ← hax, ← hby] at h
      refine h.trans ?_
      change H (f j (fibreTwist k (polarMap k (y n + handleShift k)))).1.1 = _
      rw [← hΓ, hgerm (y n) hyδ]
    have hl : 0 < η (φ n) / 100 := by
      have := hη0 (φ n)
      positivity
    have hl1 : η (φ n) / 100 ≤ 1 := by
      have h₁ := hηle (φ n)
      linarith
    obtain ⟨hq, -⟩ := hsq _ hl hl1 _ (hp (φ n))
    obtain ⟨-, hq'⟩ := hsq _ hl hl1 _ (hp' (φ n))
    have hxc : ‖(x n).1‖ < 1 := (norm_fst_le _).trans_lt hx1
    have hx01 : |(x n).1 0| < 1 := by
      have h := PiLp.norm_apply_le (x n).1 0
      rw [Real.norm_eq_abs] at h
      exact h.trans_lt hxc
    obtain ⟨hx0a, hx0b⟩ := abs_lt.1 hx01
    have hleft := (le_of_coneSqueeze_polarMap (c := cl) (hη0 (φ n)) hq hxs hax.symm (by
      have h := norm_sub_norm_le (handleCenter k) (x n).1
      rw [norm_handleCenter, norm_sub_rev] at h
      linarith)).1 (by linarith)
    have hxsh : (x n + handleShift k).1 = (x n).1 + (handleCenter k + handleCenter k) := rfl
    have hxsc : (x n + handleShift k).1 - handleCenter k = (x n).1 + handleCenter k := by
      rw [hxsh, ← add_assoc, add_sub_cancel_right]
    have hxsn : 1 < ‖(x n + handleShift k).1 - handleCenter k‖ := by
      have h := norm_sub_norm_le (handleCenter k) (-(x n).1)
      rw [norm_handleCenter, norm_neg, sub_neg_eq_add, add_comm (handleCenter k)] at h
      rw [hxsc]
      linarith
    have hxss : (x n + handleShift k).1 ≠ handleCenter k := by
      intro h
      rw [h, sub_self, norm_zero] at hxsn
      linarith
    have hx3 : 3 < (x n + handleShift k).1 0 := by
      change 3 < (x n).1 0 + (handleCenter k 0 + handleCenter k 0)
      rw [handleCenter_zero]
      linarith
    have hbx : coneSqueeze k cr (η (φ n))
        (polarMap k (handleSqueeze k (η (φ n) / 100) (p' (φ n)) + handleShift k)) =
        polarMap k (x n + handleShift k) := by
      rw [hxy]
      exact hby.symm
    have hright := (le_of_coneSqueeze_polarMap (c := cr) (hη0 (φ n)) hq' hxss hbx hxsn).2 hx3
    have h₁ : (x n).1 0 ≤ (handleSqueeze k (η (φ n) / 100) (p' (φ n))).1 0 := by
      change (x n).1 0 + (handleCenter k 0 + handleCenter k 0) ≤
        (handleSqueeze k (η (φ n) / 100) (p' (φ n))).1 0 +
          (handleCenter k 0 + handleCenter k 0) at hright
      linarith
    have hone : ∀ t : ℝ, |t| = 1 → squeezeScale (η (φ n) / 100) t = η (φ n) / 100 := by
      intro t ht
      rw [squeezeScale, squeezeGate_of_abs_le ht.le, mul_zero, add_zero]
    have hm := (strictMono_squeeze hl hl1).monotone
    have h₂ : η (φ n) / 100 ≤ (handleSqueeze k (η (φ n) / 100) (p (φ n))).1 0 := by
      have h := hm (hp1 (φ n))
      dsimp only at h
      rwa [hone 1 (abs_one), mul_one, ← squeeze_fst_zero] at h
    have h₃ : (handleSqueeze k (η (φ n) / 100) (p' (φ n))).1 0 ≤ -(η (φ n) / 100) := by
      have h := hm (hp1' (φ n))
      dsimp only at h
      rwa [hone (-1) (by rw [abs_neg, abs_one]), mul_neg_one, ← squeeze_fst_zero] at h
    linarith
  obtain ⟨η, hη0, hηle, hsep⟩ := hgood
  have hηδ₀ : η ≤ δ₀ := hηle.trans (min_le_left _ _)
  have hη1 : η ≤ 1 := hηle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hηδ : η ≤ δ := hηle.trans ((min_le_right _ _).trans (min_le_right _ _))
  set l : ℝ := η / 100 with hl
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ 1 := by
    rw [hl]
    linarith
  set Ml : F₁ × F₂ → S × F₁ := fun p =>
    pinch k δ₀ δ₁ vb (coneSqueeze k cl η (polarMap k (handleSqueeze k l p))) with hMl
  set Mr : F₁ × F₂ → S × F₁ := fun p =>
    coneSqueeze k cr η (polarMap k (handleSqueeze k l p + handleShift k)) with hMr
  set E : F₁ × F₂ → Cover U P.map := fun p =>
    if 0 ≤ p.1 0 then f i (fibreTwist k (Ml p)) else Γ (f j (fibreTwist k (Mr p))) with hE
  have hagree : ∀ p ∈ handleDomain k, |p.1 0| < 1 →
      f i (fibreTwist k (Ml p)) = Γ (f j (fibreTwist k (Mr p))) := by
    intro p hp h0
    have hpx : ‖p.1‖ ≤ 7 := hp.1.le
    have hqn : ‖handleSqueeze k l p‖ ≤ l * 7 := norm_squeeze_le k hl0.le h0.le (by norm_num) hpx
    set q : F₁ × F₂ := handleSqueeze k l p with hq
    have hqη : ‖q‖ ≤ η / 10 := hqn.trans (by rw [hl]; linarith)
    have hqδ : ‖q‖ < δ := hqn.trans_lt (by rw [hl]; linarith)
    have hq1 := (norm_fst_le q).trans hqη
    have hq2 := (norm_snd_le q).trans hqη
    have hlk : coneSqueeze k cl η (polarMap k q) = polarMap k q := by
      refine coneSqueeze_polarMap_near cl hη0 hη1 (x := q.1) ?_ hq1 hq2
      rw [hcl, coe_neg_sphere, coe_basePoint, handleCenter_eq_smul]
      module
    have hrk : coneSqueeze k cr η (polarMap k (q + handleShift k)) =
        polarMap k (q + handleShift k) := by
      refine coneSqueeze_polarMap_near cr hη0 hη1 (x := q.1) ?_ hq1 ?_
      · change q.1 + (handleCenter k + handleCenter k) - handleCenter k =
          (3 : ℝ) • (cr : F₁) + q.1
        rw [hcr, coe_basePoint, handleCenter_eq_smul]
        module
      · change ‖q.2 + 0‖ ≤ η / 10
        rwa [add_zero]
    have hqs : q ∈ s₀ := (hsq l hl0 hl1 p hp).1
    have hq0 : q.1 0 ≤ δ₀ / 2 := by
      have h := (PiLp.norm_apply_le q.1 0).trans (norm_fst_le q)
      rw [Real.norm_eq_abs] at h
      exact (le_abs_self _).trans (h.trans (hqn.trans (by rw [hl]; linarith)))
    have h₁ : Ml p = polarMap k q := by
      change pinch k δ₀ δ₁ vb (coneSqueeze k cl η (polarMap k q)) = _
      rw [hlk, pinch_polarMap k hqs, bend_of_le k hδ₀0 hq0]
    have h₂ : Mr p = polarMap k (q + handleShift k) := hrk
    rw [h₁, h₂, hgerm q hqδ]
  have hEl : ∀ p ∈ handleDomain k, -1 < p.1 0 → E p = f i (fibreTwist k (Ml p)) := by
    intro p hp h
    change (if 0 ≤ p.1 0 then _ else _) = _
    split_ifs with h0
    · rfl
    · exact (hagree p hp (abs_lt.2 ⟨h, by linarith [not_le.1 h0]⟩)).symm
  have hEr : ∀ p ∈ handleDomain k, p.1 0 < 1 → E p = Γ (f j (fibreTwist k (Mr p))) := by
    intro p hp h
    change (if 0 ≤ p.1 0 then _ else _) = _
    split_ifs with h0
    · exact hagree p hp (abs_lt.2 ⟨by linarith, h⟩)
    · rfl
  have hMll : ∀ p ∈ handleDomain k,
      IsLocalDiffeomorphAt 𝓘(ℝ, F₁ × F₂) (tubeModel (k + 1) k) ∞ Ml p := by
    intro p hp
    have h₁ := isLocalDiffeomorph_squeeze k hl0 hl1 p
    have h₂ := isLocalDiffeomorphAt_polarMap k (hsq l hl0 hl1 p hp).1
    have h₃ := isLocalDiffeomorph_coneSqueeze k (c := cl) hη0 (polarMap k (handleSqueeze k l p))
    have h₄ := isLocalDiffeomorph_pinch k hδ₁0 hbi hbd
      (coneSqueeze k cl η (polarMap k (handleSqueeze k l p)))
    exact IsLocalDiffeomorphAt.comp
      (hf := IsLocalDiffeomorphAt.comp (hf := IsLocalDiffeomorphAt.comp (hf := h₁) (hg := h₂))
        (hg := h₃)) (hg := h₄)
  have hMrl : ∀ p ∈ handleDomain k,
      IsLocalDiffeomorphAt 𝓘(ℝ, F₁ × F₂) (tubeModel (k + 1) k) ∞ Mr p := by
    intro p hp
    have h₁ := isLocalDiffeomorph_squeeze k hl0 hl1 p
    have hsh : IsLocalDiffeomorph 𝓘(ℝ, F₁ × F₂) 𝓘(ℝ, F₁ × F₂) ∞
        fun q : F₁ × F₂ => q + handleShift k := fun q => by
      refine Novikov.EndCollar.isLocalDiffeomorphAt_of_injective_fderiv rfl isOpen_univ
        (contDiff_id.add contDiff_const).contDiffOn (mem_univ q) ?_
      rw [((hasFDerivAt_id q).add_const (handleShift k)).fderiv]
      exact injective_id
    have h₂ := hsh (handleSqueeze k l p)
    have h₃ := isLocalDiffeomorphAt_polarMap k (hsq l hl0 hl1 p hp).2
    have h₄ := isLocalDiffeomorph_coneSqueeze k (c := cr) hη0
      (polarMap k (handleSqueeze k l p + handleShift k))
    exact IsLocalDiffeomorphAt.comp
      (hf := IsLocalDiffeomorphAt.comp (hf := IsLocalDiffeomorphAt.comp (hf := h₁) (hg := h₂))
        (hg := h₃)) (hg := h₄)
  have hΓm : ∀ s, (Γ (f j (fibreTwist k s))).1.1 = ψ s := fun s => hΓ _
  have hcover : ∀ p ∈ handleDomain k,
      (-1 < p.1 0 ∧ E =ᶠ[𝓝 p] fun q => f i (fibreTwist k (Ml q))) ∨
      (p.1 0 < 1 ∧ E =ᶠ[𝓝 p] fun q => Γ (f j (fibreTwist k (Mr q)))) := by
    intro p hp
    have hc : Continuous fun q : F₁ × F₂ => q.1 0 :=
      (PiLp.continuous_apply 2 _ 0).comp continuous_fst
    have hd : ∀ᶠ q in 𝓝 p, q ∈ handleDomain k := (handleDomain k).isOpen.mem_nhds hp
    by_cases h : 0 ≤ p.1 0
    · refine Or.inl ⟨by linarith, ?_⟩
      filter_upwards [hd, hc.continuousAt.eventually_const_lt
        (show -1 < p.1 0 by linarith)] with q hq h'
      exact hEl q hq h'
    · refine Or.inr ⟨by linarith [not_le.1 h], ?_⟩
      filter_upwards [hd, hc.continuousAt.eventually_lt_const
        (show p.1 0 < 1 by linarith [not_le.1 h])] with q hq h'
      exact hEr q hq h'
  have hEm : ∀ p ∈ handleDomain k, IsLocalDiffeomorphAt 𝓘(ℝ, F₁ × F₂)
      (manifoldModel (2 * k + 1)) ∞ (fun q => (E q).1.1) p := by
    intro p hp
    rcases hcover p hp with ⟨-, h⟩ | ⟨-, h⟩
    · have h₁ : IsLocalDiffeomorphAt 𝓘(ℝ, F₁ × F₂) (manifoldModel (2 * k + 1)) ∞
          (fun q => (f i (fibreTwist k (Ml q))).1.1) p :=
        IsLocalDiffeomorphAt.comp (hf := IsLocalDiffeomorphAt.comp (hf := hMll p hp)
          (hg := isLocalDiffeomorph_fibreTwist k _)) (hg := hTl i _)
      refine Novikov.HomotopySphere.EvenSurgery.isLocalDiffeomorphAt_congr h₁ ?_
      filter_upwards [h] with q hq
      rw [hq]
    · have h₁ : IsLocalDiffeomorphAt 𝓘(ℝ, F₁ × F₂) (manifoldModel (2 * k + 1)) ∞
          (fun q => ψ (Mr q)) p :=
        IsLocalDiffeomorphAt.comp (hf := hMrl p hp) (hg := hψl _)
      refine Novikov.HomotopySphere.EvenSurgery.isLocalDiffeomorphAt_congr h₁ ?_
      filter_upwards [h] with q hq
      rw [hq, hΓm]
  have hEc : Continuous fun p : handleDomain k => E p.1 := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    have hv : ContinuousAt (Subtype.val : handleDomain k → F₁ × F₂) p :=
      continuous_subtype_val.continuousAt
    rcases hcover p.1 p.2 with ⟨-, h⟩ | ⟨-, h⟩
    · have h₁ : ContinuousAt (fun q => f i (fibreTwist k (Ml q))) p.1 :=
        (f i).continuous.continuousAt.comp (htw.continuous.continuousAt.comp
          (hMll p.1 p.2).contMDiffAt.continuousAt)
      exact (h₁.congr h.symm).comp hv
    · have h₁ : ContinuousAt (fun q => Γ (f j (fibreTwist k (Mr q)))) p.1 :=
        Γ.continuous.continuousAt.comp ((f j).continuous.continuousAt.comp
          (htw.continuous.continuousAt.comp (hMrl p.1 p.2).contMDiffAt.continuousAt))
      exact (h₁.congr h.symm).comp hv
  have hsqi : Injective (handleSqueeze k l) := injective_squeeze k hl0 hl1
  have hMli : InjOn Ml (handleDomain k) := by
    intro p hp q hq h
    have e := injective_coneSqueeze k hη0 (injective_pinch k hδ₁0 hbi h)
    have e' := congrArg (polarInv k) e
    rw [polarInv_polarMap k (hsq l hl0 hl1 p hp).1,
      polarInv_polarMap k (hsq l hl0 hl1 q hq).1] at e'
    exact hsqi e'
  have hMri : InjOn Mr (handleDomain k) := by
    intro p hp q hq h
    have e := injective_coneSqueeze k hη0 h
    have e' := congrArg (polarInv k) e
    rw [polarInv_polarMap k (hsq l hl0 hl1 p hp).2,
      polarInv_polarMap k (hsq l hl0 hl1 q hq).2] at e'
    exact hsqi (add_right_cancel e')
  have hEi : InjOn (fun p => (E p).1.1) (handleDomain k) := by
    have mixed : ∀ p ∈ handleDomain k, ∀ q ∈ handleDomain k, 0 ≤ p.1 0 → q.1 0 < 0 →
        (E p).1.1 ≠ (E q).1.1 := by
      intro p hp q hq h₁ h₂ h
      have ep : E p = f i (fibreTwist k (Ml p)) := hEl p hp (by linarith)
      have eq : E q = Γ (f j (fibreTwist k (Mr q))) := hEr q hq (by linarith)
      by_cases h3 : p.1 0 < 1
      · have ep' := hEr p hp h3
        have e : ψ (Mr p) = ψ (Mr q) := by
          rw [← hΓm, ← hΓm, ← ep', ← eq]
          exact h
        have := hMri hp hq (hψi e)
        rw [this] at h₁
        linarith
      by_cases h4 : -1 < q.1 0
      · have eq' := hEl q hq h4
        have e : (f i (fibreTwist k (Ml p))).1.1 = (f i (fibreTwist k (Ml q))).1.1 := by
          rw [← ep, ← eq']
          exact h
        have := hMli hp hq (injective_fibreTwist k (hTi i e))
        rw [this] at h₁
        linarith
      refine hsep p hp q hq (not_lt.1 h3) (not_lt.1 h4) ?_
      change (f i (fibreTwist k (Ml p))).1.1 = ψ (Mr q)
      rw [← ep, ← hΓm, ← eq]
      exact h
    intro p hp q hq h
    by_cases h₁ : 0 ≤ p.1 0 <;> by_cases h₂ : 0 ≤ q.1 0
    · have ep : E p = f i (fibreTwist k (Ml p)) := hEl p hp (by linarith)
      have eq : E q = f i (fibreTwist k (Ml q)) := hEl q hq (by linarith)
      dsimp only at h
      rw [ep, eq] at h
      exact hMli hp hq (injective_fibreTwist k (hTi i h))
    · exact absurd h (mixed p hp q hq h₁ (not_le.1 h₂))
    · exact absurd h.symm (mixed q hq p hp h₂ (not_le.1 h₁))
    · have ep : E p = Γ (f j (fibreTwist k (Mr p))) := hEr p hp (by linarith [not_le.1 h₁])
      have eq : E q = Γ (f j (fibreTwist k (Mr q))) := hEr q hq (by linarith [not_le.1 h₂])
      dsimp only at h
      rw [ep, eq, hΓm, hΓm] at h
      exact hMri hp hq (hψi h)
  have hEint : ∀ p ∈ handleDomain k, (manifoldModel (2 * k + 1)).IsInteriorPoint (E p).1.1 := by
    intro p hp
    rcases hcover p hp with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h.self_of_nhds]
      exact (hf.framed i).isInteriorPoint _
    · rw [h.self_of_nhds, hΓm]
      exact hHint _ ((hf.framed j).isInteriorPoint _)
  set chart : C(handleDomain k, Cover U P.map) := ⟨fun p => E p.1, hEc⟩ with hchart
  have havoid : ∀ p ∈ handleDomain k, ∀ m, m ≠ i → m ≠ j → ∀ q : S × F₁,
      (E p).1.1 ≠ (f m (tubeShrink k r q)).1.1 := by
    intro p hp m hmi hmj q h
    rcases hcover p hp with ⟨-, he⟩ | ⟨-, he⟩
    · rw [he.self_of_nhds] at h
      exact hTd hmi.symm _ _ h
    · rw [he.self_of_nhds, hΓm] at h
      have h' := hfixm m (tubeShrink k r q).1 (tubeShrink k r q).2 (norm_tubeShrink_le hr q)
      exact hTd hmj.symm _ _ (hHi (h.trans h'.symm))
  have htube : ∀ (c₀ : F₁) (τ : C(S × F₁, handleDomain k)),
      (∀ q, (τ q).1 = handleTube k c₀ 1 q) →
        IsSmoothOpenEmbedding (tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
          (fun p => (chart (τ p)).1.1) := by
    intro c₀ τ hτ
    have hmem : ∀ q, handleTube k c₀ 1 q ∈ handleDomain k := fun q => hτ q ▸ (τ q).2
    have e : (fun p => (chart (τ p)).1.1) = (fun q => (E q).1.1) ∘ handleTube k c₀ 1 :=
      funext fun q => by
        change (E (τ q).1).1.1 = _
        rw [hτ]
        rfl
    have hd : IsLocalDiffeomorph (tubeModel (k + 1) k) (manifoldModel (2 * k + 1)) ∞
        fun p => (chart (τ p)).1.1 := by
      intro q
      rw [e]
      exact IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorph_handleTube k c₀ le_rfl q)
        (hg := hEm _ (hmem q))
    refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hd.contMDiff.continuous ?_
      hd.isOpenMap, hd⟩
    intro a b h
    rw [e] at h
    exact injective_handleTube c₀ le_rfl (hEi (hmem a) (hmem b) h)
  set g : ι → FramedTube U P.map k := fun m =>
    if m = i then chart.comp (leftTube k) else
      if m = j then chart.comp (rightTube k) else
        (f m).comp ⟨tubeShrink k r, continuous_tubeShrink r⟩ with hg
  have hgi : g i = chart.comp (leftTube k) := ite_eq_left rfl
  have hgj : g j = chart.comp (rightTube k) := by
    rw [hg]
    dsimp only
    rw [ite_eq_right hij.symm, ite_eq_left rfl]
  have hgm : ∀ m, m ≠ i → m ≠ j →
      g m = (f m).comp ⟨tubeShrink k r, continuous_tubeShrink r⟩ := fun m h₁ h₂ => by
    rw [hg]
    dsimp only
    rw [ite_eq_right h₁, ite_eq_right h₂]
  set ρ : ℝ := min η (min (δ₁ / 2) (min (1 / 4) (r / 2))) with hρ
  have hρ0 : 0 < ρ := lt_min hη0 (lt_min (by positivity) (lt_min (by norm_num) (by positivity)))
  have hρη : ρ ≤ η := min_le_left _ _
  have hρδ : ρ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hρ4 : ρ ≤ 1 / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρr : ρ ≤ r / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have htube0 : ∀ (c₀ : F₁) (a : S) (v : F₁), ‖v‖ ≤ ρ →
      (handleTube k c₀ 1 (a, v)).1 - c₀ = (1 + handleFibre k v 0) • (a : F₁) ∧
      (handleTube k c₀ 1 (a, v)).2 = (splitHead k (handleFibre k v)).2 ∧
      |handleFibre k v 0| ≤ 1 / 4 ∧ ‖handleFibre k v‖ ≤ ρ / 2 := by
    intro c₀ a v hv
    have hn : ‖handleFibre k v‖ ≤ ρ / 2 := by
      have h1 : ‖swapHead k v‖ = ‖v‖ := (swapHead k).norm_map v
      have h2 : 1 ≤ √(1 + ‖swapHead k v‖ ^ 2) :=
        Real.one_le_sqrt.2 (le_add_of_nonneg_right (sq_nonneg _))
      change ‖(2 * √(1 + ‖swapHead k v‖ ^ 2))⁻¹ • swapHead k v‖ ≤ ρ / 2
      rw [norm_smul, Real.norm_of_nonneg (by positivity), h1]
      rw [h1] at h2
      have h3 : (2 * √(1 + ‖v‖ ^ 2))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ two_pos (by linarith)
      have h4 := mul_le_mul_of_nonneg_right h3 (norm_nonneg v)
      linarith
    refine ⟨add_sub_cancel_left _ _, rfl, ?_, hn⟩
    have h := PiLp.norm_apply_le (handleFibre k v) 0
    rw [Real.norm_eq_abs] at h
    exact h.trans (hn.trans (by linarith))
  have hpolar : ∀ (p : F₁ × F₂) (a : S) (v : F₁), ‖v‖ ≤ ρ →
      p.1 - handleCenter k = (1 + handleFibre k v 0) • (a : F₁) →
      p.2 = (splitHead k (handleFibre k v)).2 → polarMap k p = (a, handleFibre k v) := by
    intro p a v hv h₁ h₂
    have h0 := (abs_le.1 (htube0 (handleCenter k) a v hv).2.2.1).1
    have hpos : 0 < 1 + handleFibre k v 0 := by linarith
    unfold polarMap
    rw [h₁, h₂, unitPoint_smul k hpos, norm_smul, Real.norm_of_nonneg hpos.le,
      mem_sphere_zero_iff_norm.1 a.2, mul_one, add_sub_cancel_left]
    exact Prod.ext rfl ((splitHead k).symm_apply_apply _)
  have hfib : ∀ (a : S) (v : F₁), ‖v‖ ≤ ρ → ‖((a, handleFibre k v) : S × F₁).2‖ ≤ 5 * η / 8 := by
    intro a v hv
    have h := (htube0 0 a v hv).2.2.2
    change ‖handleFibre k v‖ ≤ 5 * η / 8
    linarith
  have hleftg : ∀ (a : S) (v : F₁), ‖v‖ ≤ ρ → g i (a, v) = f i (a, v) := by
    intro a v hv
    rw [hgi]
    set p : F₁ × F₂ := handleTube k (handleCenter k) 1 (a, v) with hp
    change E p = f i (a, v)
    obtain ⟨h₁, h₂, h₃, h₄⟩ := htube0 (handleCenter k) a v hv
    have hx0 : 7 / 4 ≤ p.1 0 := by
      have h := congrArg (fun y : F₁ => y 0) h₁
      change p.1 0 - handleCenter k 0 = (1 + handleFibre k v 0) * (a : F₁) 0 at h
      rw [handleCenter_zero] at h
      have ha : |(a : F₁) 0| ≤ 1 := by
        have h := PiLp.norm_apply_le (a : F₁) 0
        rwa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.1 a.2] at h
      obtain ⟨hb₁, hb₂⟩ := abs_le.1 h₃
      have h' := mul_le_mul_of_nonneg_left (abs_le.1 ha).1
        (by linarith : 0 ≤ 1 + handleFibre k v 0)
      linarith
    have h3 : 3 ≤ p.1 0 ^ 2 := by
      have h' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 4) hx0 2
      norm_num at h'
      linarith
    have hpd : p ∈ handleDomain k := handleTube_left_mem k (a, v)
    rw [hEl p hpd (by linarith)]
    have hpm : polarMap k p = (a, handleFibre k v) := hpolar p a v hv h₁ h₂
    have hcone : coneSqueeze k cl η (a, handleFibre k v) = (a, handleFibre k v) :=
      coneSqueeze_of_norm_le k hη0 (hfib a v hv)
    have hpin : pinch k δ₀ δ₁ vb (a, handleFibre k v) = (a, handleFibre k v) := by
      refine pinch_of_le k hδ₁0 ?_
      change handleFibre k v 0 ≤ δ₁ / 2
      exact (le_abs_self _).trans (((PiLp.norm_apply_le (handleFibre k v) 0).trans h₄).trans
        (by linarith))
    have hM : Ml p = (a, handleFibre k v) := by
      change pinch k δ₀ δ₁ _ (coneSqueeze k cl η (polarMap k (handleSqueeze k l p))) = _
      rw [squeeze_of_three_le k l h3, hpm, hcone]
      exact hpin
    rw [hM, fibreTwist_handleFibre k a (hv.trans hρ4)]
  have hrightg : ∀ (a : S) (v : F₁), ‖v‖ ≤ ρ → g j (a, v) = f j (a, v) := by
    intro a v hv
    rw [hgj]
    set p : F₁ × F₂ := handleTube k (-handleCenter k) 1 (a, v) with hp
    change E p = f j (a, v)
    obtain ⟨h₁, h₂, h₃, h₄⟩ := htube0 (-handleCenter k) a v hv
    have hx0 : p.1 0 ≤ -(7 / 4) := by
      have h := congrArg (fun y : F₁ => y 0) h₁
      change p.1 0 - -(handleCenter k 0) = (1 + handleFibre k v 0) * (a : F₁) 0 at h
      rw [handleCenter_zero] at h
      have ha : |(a : F₁) 0| ≤ 1 := by
        have h := PiLp.norm_apply_le (a : F₁) 0
        rwa [Real.norm_eq_abs, mem_sphere_zero_iff_norm.1 a.2] at h
      obtain ⟨hb₁, hb₂⟩ := abs_le.1 h₃
      have h' := mul_le_mul_of_nonneg_left (abs_le.1 ha).2
        (by linarith : 0 ≤ 1 + handleFibre k v 0)
      linarith
    have h3 : 3 ≤ p.1 0 ^ 2 := by
      have h' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 7 / 4)
        (show 7 / 4 ≤ -(p.1 0) by linarith) 2
      rw [neg_sq] at h'
      norm_num at h'
      linarith
    have hpd : p ∈ handleDomain k := handleTube_right_mem k (a, v)
    rw [hEr p hpd (by linarith)]
    have hpm : polarMap k (p + handleShift k) = (a, handleFibre k v) := by
      refine hpolar _ a v hv ?_ ?_
      · rw [← h₁]
        change p.1 + (handleCenter k + handleCenter k) - handleCenter k = p.1 - -handleCenter k
        abel
      · rw [← h₂]
        change p.2 + 0 = p.2
        rw [add_zero]
    have hM : Mr p = (a, handleFibre k v) := by
      change coneSqueeze k cr η (polarMap k (handleSqueeze k l p + handleShift k)) = _
      rw [squeeze_of_three_le k l h3, hpm]
      exact coneSqueeze_of_norm_le k hη0 (hfib a v hv)
    rw [hM, fibreTwist_handleFibre k a (hv.trans hρ4),
      hfix j a v (hv.trans (hρr.trans (half_le_self hr.le)))]
  have hgerm' : ∀ m a (v : F₁), ‖v‖ ≤ ρ → g m (a, v) = f m (a, v) := by
    intro m a v hv
    by_cases h₁ : m = i
    · subst h₁
      exact hleftg a v hv
    by_cases h₂ : m = j
    · subst h₂
      exact hrightg a v hv
    rw [hgm m h₁ h₂]
    change f m (tubeShrink k r (a, v)) = _
    rw [tubeShrink_of_norm_le hr (hv.trans hρr)]
  have hsmall : ∀ m, m ≠ i → m ≠ j →
      IsSmoothOpenEmbedding (tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
        (fun p => (g m p).1.1) := by
    intro m h₁ h₂
    rw [hgm m h₁ h₂]
    refine ⟨(hf.framed m).isSmoothOpenEmbedding.isOpenEmbedding.comp
      (isOpenEmbedding_tubeShrink hr), fun q => ?_⟩
    exact IsLocalDiffeomorphAt.comp (hf := isLocalDiffeomorph_tubeShrink hr q) (hg := hTl m _)
  have hemb : ∀ m, IsSmoothOpenEmbedding (tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
      fun p => (g m p).1.1 := by
    intro m
    by_cases h₁ : m = i
    · rw [h₁, hgi]
      exact htube (handleCenter k) (leftTube k) fun _ => rfl
    by_cases h₂ : m = j
    · rw [h₂, hgj]
      exact htube (-handleCenter k) (rightTube k) fun _ => rfl
    exact hsmall m h₁ h₂
  have hint : ∀ m q, (manifoldModel (2 * k + 1)).IsInteriorPoint (g m q).1.1 := by
    intro m q
    by_cases h₁ : m = i
    · rw [h₁, hgi]
      exact hEint _ (leftTube k q).2
    by_cases h₂ : m = j
    · rw [h₂, hgj]
      exact hEint _ (rightTube k q).2
    rw [hgm m h₁ h₂]
    exact (hf.framed m).isInteriorPoint _
  have hchartim : ∀ m, m = i ∨ m = j → ∀ q, ∃ p : handleDomain k, g m q = chart p := by
    rintro m (rfl | rfl) q
    · exact ⟨leftTube k q, by rw [hgi]; rfl⟩
    · exact ⟨rightTube k q, by rw [hgj]; rfl⟩
  have hsides : ∀ a b : S × F₁, (g i a).1.1 ≠ (g j b).1.1 := by
    intro a b h
    rw [hgi, hgj] at h
    have e := hEi (leftTube k a).2 (rightTube k b).2 h
    have h₁ := norm_handleTube_sub k (handleCenter k) le_rfl a
    have h₂ := norm_handleTube_sub k (-handleCenter k) le_rfl b
    change handleTube k (handleCenter k) 1 a = handleTube k (-handleCenter k) 1 b at e
    rw [← e] at h₂
    have h₃ := abs_lt.1 (abs_handleHeight_lt k a.2)
    have h₄ := abs_lt.1 (abs_handleHeight_lt k b.2)
    have h₅ := norm_sub_le_norm_sub_add_norm_sub (handleCenter k)
      (handleTube k (handleCenter k) 1 a).1 (-handleCenter k)
    have h₆ : ‖handleCenter k - -handleCenter k‖ = 6 := by
      rw [sub_neg_eq_add, ← two_smul ℝ, norm_smul, norm_handleCenter]
      norm_num
    rw [h₆, norm_sub_rev (handleCenter k), h₁, h₂] at h₅
    linarith [h₃.2, h₄.2]
  have hdis : Pairwise fun m n =>
      Disjoint (range fun p => (g m p).1.1) (range fun p => (g n p).1.1) := by
    have key : ∀ m n, m ≠ n → (m = i ∨ m = j) → ∀ a b, (g m a).1.1 ≠ (g n b).1.1 := by
      intro m n hmn hm a b h
      by_cases hn : n = i ∨ n = j
      · rcases hm with rfl | rfl <;> rcases hn with rfl | rfl
        · exact hmn rfl
        · exact hsides a b h
        · exact hsides b a h.symm
        · exact hmn rfl
      obtain ⟨p, hp⟩ := hchartim m hm a
      rw [hp, hgm n (fun e => hn (Or.inl e)) fun e => hn (Or.inr e)] at h
      exact havoid p.1 p.2 n (fun e => hn (Or.inl e)) (fun e => hn (Or.inr e)) b h
    intro m n hmn
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨a, rfl⟩ ⟨b, h⟩
    by_cases hm : m = i ∨ m = j
    · exact key m n hmn hm a b h.symm
    by_cases hn : n = i ∨ n = j
    · exact key n m hmn.symm hn b a h
    rw [hgm n (fun e => hn (Or.inl e)) fun e => hn (Or.inr e),
      hgm m (fun e => hm (Or.inl e)) fun e => hm (Or.inr e)] at h
    exact hTd hmn _ _ h.symm
  obtain ⟨hgs, hgc, hgr⟩ := exists_tubeSystem_of_germ hf hρ0 hgerm' hemb hint hdis
  refine ⟨g, hgs, hgc, hgr, ⟨⟨chart, ?_, fun p => hEint p.1 p.2, hgi, hgj, ?_⟩⟩⟩
  · have hd : IsLocalDiffeomorph 𝓘(ℝ, F₁ × F₂) (manifoldModel (2 * k + 1)) ∞
        fun p : handleDomain k => (chart p).1.1 := fun p =>
      IsLocalDiffeomorphAt.comp
        (hf := Novikov.WallSurgery.Normal.isLocalDiffeomorphAt_val (handleDomain k) p)
        (hg := hEm p.1 p.2)
    refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hd.contMDiff.continuous ?_
      hd.isOpenMap, hd⟩
    intro a b h
    exact Subtype.ext (hEi a.2 b.2 h)
  · intro m h₁ h₂ p q h
    rw [hgm m h₁ h₂] at h
    exact havoid p.1 p.2 m h₁ h₂ q h

end Novikov.WallSurgery.Odd
