module

public import Novikov.WallSurgery.Immersion.Connectivity
public import Mathlib.Analysis.Convex.GaugeRescale

@[expose] public section

noncomputable section

open Set Function Metric Module Topology Novikov.WallSurgery.Smale
open scoped unitInterval

namespace Novikov.WallSurgery

theorem exists_forall_dist_lt_mem {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {U : Set (X × I × I)} (hU : IsOpen U) (h : ∀ x s, (x, s, s) ∈ U) :
    ∃ δ > (0 : ℝ), ∀ x s t, dist s t < δ → (x, s, t) ∈ U := by
  have hc : Continuous fun w : X × I × I => dist w.2.1 w.2.2 :=
    (continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_snd)
  rcases (Uᶜ).eq_empty_or_nonempty with he | hne
  · exact ⟨1, one_pos, fun x s t _ => by rw [compl_empty_iff.1 he]; trivial⟩
  obtain ⟨w, hw, hm⟩ := hU.isClosed_compl.isCompact.exists_isMinOn hne hc.continuousOn
  refine ⟨dist w.2.1 w.2.2, dist_pos.2 fun hd => hw ?_, fun x s t hd => by_contra fun hn => ?_⟩
  · have := h w.1 w.2.1
    nth_rw 2 [hd] at this
    exact this
  · exact absurd hd (not_lt.2 (hm (show (x, s, t) ∈ Uᶜ from hn)))

theorem exists_stepTransport {Y X V W : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    (π : Y → X) (hπ : Continuous π) (R : X × I × I → V →L[ℝ] V) (hR : Continuous R)
    (Good : Y → I → (W →L[ℝ] V) → Prop)
    (h : ∃ δ > (0 : ℝ), ∀ y s t F, dist s t < δ → Good y s F → Good y t (R (π y, s, t) ∘L F))
    (hself : ∀ y s F, Good y s F → R (π y, s, s) ∘L F = F)
    (F₀ : Y → W →L[ℝ] V) (hF₀ : Continuous F₀) (h₀ : ∀ y, Good y 0 (F₀ y)) :
    ∃ F : Y × I → W →L[ℝ] V, Continuous F ∧ (∀ y t, Good y t (F (y, t))) ∧
      (∀ y, F (y, 0) = F₀ y) ∧
      ∀ y, (∀ s t, R (π y, s, t) ∘L F₀ y = F₀ y) → ∀ t, F (y, t) = F₀ y := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  set a : ℕ → I := fun i => projIcc 0 1 zero_le_one ((i : ℝ) / (n + 1)) with ha
  set τ : ℕ → I → I := fun i t => min t (a i) with hτ
  have hτc : ∀ i, Continuous (τ i) := fun i => continuous_id.min continuous_const
  have ha0 : a 0 = 0 := by
    simp only [ha, Nat.cast_zero, zero_div]
    exact projIcc_left _
  have haN : a (n + 1) = 1 := by
    have : ((n + 1 : ℕ) : ℝ) / (n + 1) = 1 := by
      rw [Nat.cast_add_one, div_self (by positivity)]
    simp only [ha, this]
    exact projIcc_right _
  have hstep : ∀ i t, dist (τ i t) (τ (i + 1) t) < δ := by
    intro i t
    have h1 : dist (a i) (a (i + 1)) ≤ 1 / (n + 1) := by
      refine (LipschitzWith.projIcc zero_le_one).dist_le_mul _ _ |>.trans ?_
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Nat.cast_add_one, ← sub_div, abs_div,
        abs_of_pos (by positivity : (0 : ℝ) < n + 1), sub_add_cancel_left, abs_neg, abs_one]
    have h2 : dist (τ i t) (τ (i + 1) t) ≤ dist (a i) (a (i + 1)) :=
      abs_min_sub_min_le_max (t : ℝ) (a i) t (a (i + 1)) |>.trans_eq (by
        rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
        rfl)
    exact (h2.trans h1).trans_lt hn
  set G : ℕ → Y × I → W →L[ℝ] V := fun i => Nat.rec (fun w => F₀ w.1)
    (fun i F w => R (π w.1, τ i w.2, τ (i + 1) w.2) ∘L F w) i with hG
  have hG0 : ∀ w, G 0 w = F₀ w.1 := fun _ => rfl
  have hGs : ∀ i w, G (i + 1) w = R (π w.1, τ i w.2, τ (i + 1) w.2) ∘L G i w := fun _ _ => rfl
  have hGc : ∀ i, Continuous (G i) := by
    intro i
    induction i with
    | zero => exact hF₀.comp continuous_fst
    | succ i ih =>
      exact (hR.comp ((hπ.comp continuous_fst).prodMk (((hτc i).comp continuous_snd).prodMk
        ((hτc (i + 1)).comp continuous_snd)))).clm_comp ih
  have hgood : ∀ i y t, Good y (τ i t) (G i (y, t)) := by
    intro i y t
    induction i with
    | zero =>
      have : τ 0 t = 0 := by
        simp only [hτ, ha0]
        exact min_eq_right t.2.1
      rw [this]
      exact h₀ y
    | succ i ih =>
      rw [hGs]
      exact h y _ _ _ (hstep i t) ih
  have hzero : ∀ i y, G i (y, 0) = F₀ y := by
    intro i y
    induction i with
    | zero => rfl
    | succ i ih =>
      have h0 : ∀ j, τ j 0 = 0 := fun j => min_eq_left (a j).2.1
      rw [hGs, ih]
      change R (π y, τ i 0, τ (i + 1) 0) ∘L F₀ y = F₀ y
      rw [h0, h0]
      exact hself y 0 _ (h₀ y)
  refine ⟨G (n + 1), hGc (n + 1), fun y t => ?_, hzero (n + 1), fun y hy t => ?_⟩
  · have : τ (n + 1) t = t := by
      simp only [hτ, haN]
      exact min_eq_left t.2.2
    have h1 := hgood (n + 1) y t
    rwa [this] at h1
  · have : ∀ i, G i (y, t) = F₀ y := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih =>
        rw [hGs, ih]
        exact hy _ _
    exact this (n + 1)

variable {X : Type*} [TopologicalSpace X] {k r N : ℕ}

structure IsProjField (P : X → 𝔼 N →L[ℝ] 𝔼 N) (r : ℕ) : Prop where
  continuous : Continuous P
  idem : ∀ x v, P x (P x v) = P x v
  rank : ∀ x, finrank ℝ (LinearMap.range (P x : 𝔼 N →ₗ[ℝ] 𝔼 N)) = r

structure IsSubframe (P : X → 𝔼 N →L[ℝ] 𝔼 N) (A : X → 𝔼 k →L[ℝ] 𝔼 N) : Prop where
  continuous : Continuous A
  injective : ∀ x, Injective (A x)
  mem : ∀ x v, P x (A x v) = A x v

structure Deforms (P : X → 𝔼 N →L[ℝ] 𝔼 N) (C : Set X) (A S : X → 𝔼 k →L[ℝ] 𝔼 N) : Prop where
  exists_family : ∃ H : X × I → 𝔼 k →L[ℝ] 𝔼 N, Continuous H ∧ (∀ x t, Injective (H (x, t))) ∧
    (∀ x t v, P x (H (x, t) v) = H (x, t) v) ∧ (∀ x, H (x, 0) = A x) ∧ (∀ x, H (x, 1) = S x) ∧
    ∀ x ∈ C, ∀ t, H (x, t) = A x

def Deformable (X : Type*) [TopologicalSpace X] (C : Set X) (k r : ℕ) : Prop :=
  ∀ (N : ℕ) (P : X → 𝔼 N →L[ℝ] 𝔼 N) (A S : X → 𝔼 k →L[ℝ] 𝔼 N), IsProjField P r →
    IsSubframe P A → IsSubframe P S → EqOn A S C → Deforms P C A S

theorem Deforms.trans {P : X → 𝔼 N →L[ℝ] 𝔼 N} {C : Set X} {A B S : X → 𝔼 k →L[ℝ] 𝔼 N}
    (h₁ : Deforms P C A B) (h₂ : Deforms P C B S) : Deforms P C A S := by
  obtain ⟨H, hHc, hHi, hHm, hH0, hH1, hHr⟩ := h₁.exists_family
  obtain ⟨K, hKc, hKi, hKm, hK0, hK1, hKr⟩ := h₂.exists_family
  set a : I → I := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ)) with ha
  set b : I → I := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1) with hb
  have hac : Continuous a := continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)
  have hbc : Continuous b := continuous_projIcc.comp
    ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  refine ⟨fun w => if (w.2 : ℝ) ≤ 1 / 2 then H (w.1, a w.2) else K (w.1, b w.2), ?_,
    fun x t => ?_, fun x t v => ?_, fun x => ?_, fun x => ?_, fun x hx t => ?_⟩
  · refine continuous_if_le (continuous_subtype_val.comp continuous_snd) continuous_const
      (hHc.comp (continuous_fst.prodMk (hac.comp continuous_snd))).continuousOn
      (hKc.comp (continuous_fst.prodMk (hbc.comp continuous_snd))).continuousOn fun w hw => ?_
    have h1 : a w.2 = 1 := by
      simp only [ha, hw]
      norm_num
    have h2 : b w.2 = 0 := by
      simp only [hb, hw]
      norm_num
    rw [h1, h2, hH1, hK0]
  · dsimp only
    split_ifs
    exacts [hHi _ _, hKi _ _]
  · dsimp only
    split_ifs
    exacts [hHm _ _ _, hKm _ _ _]
  · have h0 : a 0 = 0 := by simp [ha]
    dsimp only
    rw [ite_eq_left (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2), h0, hH0]
  · have h1 : b 1 = 1 := by
      simp only [hb, Set.Icc.coe_one]
      norm_num
    dsimp only
    rw [ite_eq_right (by norm_num : ¬((1 : I) : ℝ) ≤ 1 / 2), h1, hK1]
  · have hB : B x = A x := (hH1 x).symm.trans (hHr x hx 1)
    dsimp only
    split_ifs
    exacts [hHr x hx _, (hKr x hx _).trans hB]

theorem continuous_pseudoInverse {Z : Type*} [TopologicalSpace Z] {A : Z → 𝔼 k →L[ℝ] 𝔼 N}
    (hA : Continuous A) (hi : ∀ z, Injective (A z)) : Continuous fun z => pseudoInverse (A z) := by
  have hadj : Continuous fun z => ContinuousLinearMap.adjoint (A z) :=
    (ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := 𝔼 k) (F := 𝔼 N)).continuous.comp hA
  have hc : Continuous fun z => ContinuousLinearMap.adjoint (A z) ∘L A z := hadj.clm_comp hA
  have hinv : Continuous fun z => Ring.inverse (ContinuousLinearMap.adjoint (A z) ∘L A z) := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    obtain ⟨u, hu⟩ := Smale.isUnit_adjoint_comp (hi z)
    have h := NormedRing.inverse_continuousAt u
    rw [hu] at h
    exact h.comp_of_eq hc.continuousAt rfl
  exact hinv.clm_comp hadj

theorem apply_pseudoInverse_of_mem {P : 𝔼 N →L[ℝ] 𝔼 N} {T : 𝔼 r →L[ℝ] 𝔼 N} (hT : Injective T)
    (hPT : ∀ v, P (T v) = T v)
    (hr : finrank ℝ (LinearMap.range (P : 𝔼 N →ₗ[ℝ] 𝔼 N)) = r) {v : 𝔼 N} (hv : P v = v) :
    T (pseudoInverse T v) = v := by
  have hle : LinearMap.range (T : 𝔼 r →ₗ[ℝ] 𝔼 N) ≤ LinearMap.range (P : 𝔼 N →ₗ[ℝ] 𝔼 N) := by
    rintro _ ⟨w, rfl⟩
    exact ⟨T w, hPT w⟩
  have he : LinearMap.range (T : 𝔼 r →ₗ[ℝ] 𝔼 N) = LinearMap.range (P : 𝔼 N →ₗ[ℝ] 𝔼 N) :=
    Submodule.eq_of_le_of_finrank_eq hle (by
      rw [LinearMap.finrank_range_of_inj (f := (T : 𝔼 r →ₗ[ℝ] 𝔼 N)) hT,
        finrank_euclideanSpace_fin, hr])
  have hm : v ∈ LinearMap.range (T : 𝔼 r →ₗ[ℝ] 𝔼 N) := he ▸ ⟨v, hv⟩
  obtain ⟨w, rfl⟩ := hm
  exact congrArg T (DFunLike.congr_fun (pseudoInverse_comp hT) w)

theorem exists_subframe_of_contraction [CompactSpace X] (c : C(I × X, X)) (z₀ : X)
    (h₀ : ∀ x, c (0, x) = z₀) (h₁ : ∀ x, c (1, x) = x) {P : X → 𝔼 N →L[ℝ] 𝔼 N}
    (hP : IsProjField P r) : ∃ T : X → 𝔼 r →L[ℝ] 𝔼 N, IsSubframe P T := by
  set R : Submodule ℝ (𝔼 N) := LinearMap.range (P z₀ : 𝔼 N →ₗ[ℝ] 𝔼 N)
  let e : 𝔼 r ≃ₗᵢ[ℝ] R :=
    ((stdOrthonormalBasis ℝ R).reindex (finCongr (hP.rank z₀))).repr.symm
  set T₀ : 𝔼 r →L[ℝ] 𝔼 N := R.subtypeL ∘L (e.toContinuousLinearEquiv : 𝔼 r →L[ℝ] R)
  have hT₀i : Injective T₀ := Subtype.val_injective.comp e.injective
  have hT₀m : ∀ v, P z₀ (T₀ v) = T₀ v := fun v => by
    obtain ⟨u, hu⟩ := (e v).2
    change P z₀ (e v : 𝔼 N) = e v
    rw [← hu]
    exact hP.idem _ _
  have hPc : Continuous fun w : I × X => P (c w) := hP.continuous.comp c.continuous
  obtain ⟨F, hFc, hF, -, -⟩ := exists_stepTransport (W := 𝔼 r) (id : X → X) continuous_id
    (fun w : X × I × I => P (c (w.2.2, w.1)))
    (hPc.comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst))
    (fun x s F => Injective F ∧ ∀ v, P (c (s, x)) (F v) = F v) (by
      have hU : IsOpen {w : X × I × I | ‖P (c (w.2.1, w.1)) - P (c (w.2.2, w.1))‖ < 1} :=
        isOpen_lt ((hPc.comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst)).sub
          (hPc.comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst))).norm
          continuous_const
      obtain ⟨δ, hδ, h⟩ := exists_forall_dist_lt_mem hU fun x s => by
        rw [mem_ofPred_eq, sub_self, norm_zero]
        exact one_pos
      refine ⟨δ, hδ, fun x s t F hst hF => ⟨?_, fun v => hP.idem _ _⟩⟩
      refine (injective_iff_map_eq_zero _).2 fun v hv => (map_eq_zero_iff F hF.1).1 ?_
      by_contra hne
      have h1 : ‖F v‖ = ‖(P (c (s, x)) - P (c (t, x))) (F v)‖ := by
        rw [sub_apply, hF.2 v,
          show P (c (t, x)) (F v) = 0 from hv, sub_zero]
      have h2 := (P (c (s, x)) - P (c (t, x))).le_opNorm (F v)
      rw [← h1] at h2
      exact absurd h2 (not_le.2 (mul_lt_of_lt_one_left (norm_pos_iff.2 hne) (h x s t hst))))
    (fun x s F hF => ContinuousLinearMap.ext hF.2)
    (fun _ => T₀) continuous_const
    fun x => ⟨hT₀i, by
      change ∀ v, P (c (0, x)) (T₀ v) = T₀ v
      rw [h₀]
      exact hT₀m⟩
  refine ⟨fun x => F (x, 1), hFc.comp (continuous_id.prodMk continuous_const),
    fun x => (hF x 1).1, fun x v => ?_⟩
  have := (hF x 1).2 v
  rwa [h₁] at this

theorem isClosed_prism (d : ℕ) :
    IsClosed {x : 𝔼 (d + 1) | ‖initCoords d x‖ ≤ 1 ∧ lastCoord d x ∈ Icc (0 : ℝ) 1} :=
  (isClosed_le (initCoords d).continuous.norm continuous_const).inter
    (isClosed_Icc.preimage (lastCoord d).continuous)

theorem exists_diskPrism (d : ℕ) : ∃ e : Disk (d + 1) ≃ₜ Disk d × I,
    ∀ w : Disk (d + 1), ‖(w : 𝔼 (d + 1))‖ = 1 ↔ ‖((e w).1 : 𝔼 d)‖ = 1 ∨ (e w).2 = 0 ∨ (e w).2 = 1 := by
  set K : Set (𝔼 (d + 1)) := {x | ‖initCoords d x‖ ≤ 1 ∧ lastCoord d x ∈ Icc (0 : ℝ) 1} with hK
  set s : 𝔼 (d + 1) := EuclideanSpace.single (Fin.last d) 1 with hs
  have hKc : IsClosed K := isClosed_prism d
  have hconv : Convex ℝ K := by
    have h := ((convex_closedBall (0 : 𝔼 d) 1).linear_preimage (initCoords d).toLinearMap).inter
      ((convex_Icc (0 : ℝ) 1).linear_preimage (lastCoord d).toLinearMap)
    have he : K = (initCoords d).toLinearMap ⁻¹' closedBall 0 1 ∩
        (lastCoord d).toLinearMap ⁻¹' Icc 0 1 := by
      ext x
      simp [hK]
    rwa [he]
  have hbdd : Bornology.IsBounded K := by
    refine isBounded_iff_forall_norm_le.2
      ⟨‖coordinateInclusion d (d + 1)‖ + ‖s‖, fun x hx => ?_⟩
    conv_lhs => rw [← coordinateInclusion_initCoords x]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact ((coordinateInclusion d (d + 1)).le_opNorm _).trans
        (mul_le_of_le_one_right (norm_nonneg _) hx.1)
    · rw [norm_smul, Real.norm_of_nonneg hx.2.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hx.2.2
  have hopen : IsOpen {x : 𝔼 (d + 1) | ‖initCoords d x‖ < 1 ∧ lastCoord d x ∈ Ioo (0 : ℝ) 1} :=
    (isOpen_lt (initCoords d).continuous.norm continuous_const).inter
      (isOpen_Ioo.preimage (lastCoord d).continuous)
  have hsub : {x : 𝔼 (d + 1) | ‖initCoords d x‖ < 1 ∧ lastCoord d x ∈ Ioo (0 : ℝ) 1} ⊆
      interior K :=
    interior_maximal (fun x hx => ⟨hx.1.le, Ioo_subset_Icc_self hx.2⟩) hopen
  have hne : (interior K).Nonempty := by
    refine ⟨(1 / 2 : ℝ) • s, hsub ?_⟩
    have h1 : initCoords d ((1 / 2 : ℝ) • s) = 0 := by
      rw [map_smul, initCoords_single, smul_zero]
    have h2 : lastCoord d ((1 / 2 : ℝ) • s) = 1 / 2 := by
      rw [map_smul, lastCoord_single, smul_eq_mul, mul_one]
    refine ⟨?_, ?_⟩
    · rw [h1, norm_zero]
      exact one_pos
    · rw [h2]
      norm_num
  have hfr : ∀ x ∈ K, x ∈ frontier K ↔
      ‖initCoords d x‖ = 1 ∨ lastCoord d x = 0 ∨ lastCoord d x = 1 := by
    intro x hx
    rw [hKc.frontier_eq, mem_sdiff, and_iff_right hx]
    constructor
    · intro hni
      by_contra hcon
      rw [not_or, not_or] at hcon
      exact hni (hsub ⟨lt_of_le_of_ne hx.1 hcon.1,
        lt_of_le_of_ne hx.2.1 (Ne.symm hcon.2.1), lt_of_le_of_ne hx.2.2 hcon.2.2⟩)
    · intro hb hint
      have hev : ∀ v : 𝔼 (d + 1), ∀ᶠ ε in 𝓝[>] (0 : ℝ), x + ε • v ∈ K := by
        intro v
        have hc : Continuous fun ε : ℝ => x + ε • v :=
          continuous_const.add (continuous_id.smul continuous_const)
        have : Filter.Tendsto (fun ε : ℝ => x + ε • v) (𝓝[>] 0) (𝓝 x) := by
          have h := hc.tendsto 0
          rw [zero_smul, add_zero] at h
          exact h.mono_left nhdsWithin_le_nhds
        exact this.eventually (mem_interior_iff_mem_nhds.1 hint)
      have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
      rcases hb with hb | hb | hb
      · obtain ⟨ε, hε, hε0⟩ := ((hev (coordinateInclusion d (d + 1) (initCoords d x))).and
          hpos).exists
        have h1 := hε.1
        rw [map_add, map_smul, initCoords_coordinateInclusion, ← one_smul ℝ (initCoords d x),
          smul_smul, ← add_smul, mul_one, norm_smul, hb, mul_one,
          Real.norm_of_nonneg (by positivity)] at h1
        linarith
      · obtain ⟨ε, hε, hε0⟩ := ((hev (-s)).and hpos).exists
        have h1 := hε.2.1
        rw [map_add, map_smul, map_neg, lastCoord_single, hb, smul_eq_mul] at h1
        linarith
      · obtain ⟨ε, hε, hε0⟩ := ((hev s).and hpos).exists
        have h1 := hε.2.2
        rw [map_add, map_smul, lastCoord_single, hb, smul_eq_mul] at h1
        linarith
  obtain ⟨h, -, hcl, hfront⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hne hbdd
  rw [hKc.closure_eq] at hcl
  let e₁ : Disk (d + 1) ≃ₜ K := (Homeomorph.setCongr hcl).symm.trans (h.image K).symm
  have hback : ∀ (z : 𝔼 d) (t : ℝ),
      initCoords d (coordinateInclusion d (d + 1) z + t • s) = z ∧
      lastCoord d (coordinateInclusion d (d + 1) z + t • s) = t := by
    intro z t
    constructor
    · rw [map_add, map_smul, initCoords_coordinateInclusion, initCoords_single, smul_zero,
        add_zero]
    · rw [map_add, map_smul, lastCoord_coordinateInclusion, lastCoord_single, zero_add,
        smul_eq_mul, mul_one]
  let e₂ : K ≃ₜ Disk d × I :=
    { toFun := fun x => (⟨initCoords d x, mem_closedBall_zero_iff.2 x.2.1⟩,
        ⟨lastCoord d x, x.2.2⟩)
      invFun := fun w => ⟨coordinateInclusion d (d + 1) w.1 + (w.2 : ℝ) • s, by
        refine ⟨?_, ?_⟩
        · rw [(hback _ _).1]
          exact mem_closedBall_zero_iff.1 w.1.2
        · rw [(hback _ _).2]
          exact w.2.2⟩
      left_inv := fun x => Subtype.ext (coordinateInclusion_initCoords x.1)
      right_inv := fun w => Prod.ext (Subtype.ext (hback _ _).1) (Subtype.ext (hback _ _).2)
      continuous_toFun :=
        (((initCoords d).continuous.comp continuous_subtype_val).subtype_mk _).prodMk
          (((lastCoord d).continuous.comp continuous_subtype_val).subtype_mk _)
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have h1 : Continuous fun w : Disk d × I => (w.1 : 𝔼 d) :=
          continuous_subtype_val.comp continuous_fst
        have h2 : Continuous fun w : Disk d × I => (w.2 : ℝ) :=
          continuous_subtype_val.comp continuous_snd
        exact ((coordinateInclusion d (d + 1)).continuous.comp h1).add (h2.smul continuous_const) }
  refine ⟨e₁.trans e₂, fun w => ?_⟩
  have h1 : ‖(w : 𝔼 (d + 1))‖ = 1 ↔ (e₁ w : 𝔼 (d + 1)) ∈ frontier K := by
    have h2 : (e₁ w : 𝔼 (d + 1)) = h.symm w := rfl
    rw [h2, ← mem_sphere_zero_iff_norm, ← hfront, h.image_eq_preimage_symm, mem_preimage]
  rw [h1, hfr _ (e₁ w).2]
  refine or_congr Iff.rfl (or_congr ?_ ?_) <;> exact ⟨fun h => Subtype.ext h,
    fun h => congrArg Subtype.val h⟩

theorem Deformable.of_homeomorph {Y : Type*} [TopologicalSpace Y] (e : X ≃ₜ Y) {C : Set Y}
    {D : Set X} (hD : ∀ x, x ∈ D ↔ e x ∈ C) (h : Deformable X D k r) : Deformable Y C k r := by
  intro N P A S hP hA hS hAS
  obtain ⟨H, hHc, hHi, hHm, hH0, hH1, hHr⟩ := (h N (P ∘ e) (A ∘ e) (S ∘ e)
    ⟨hP.continuous.comp e.continuous, fun x => hP.idem _, fun x => hP.rank _⟩
    ⟨hA.continuous.comp e.continuous, fun x => hA.injective _, fun x => hA.mem _⟩
    ⟨hS.continuous.comp e.continuous, fun x => hS.injective _, fun x => hS.mem _⟩
    (fun x hx => hAS ((hD x).1 hx))).exists_family
  refine ⟨fun w => H (e.symm w.1, w.2),
    hHc.comp ((e.symm.continuous.comp continuous_fst).prodMk continuous_snd),
    fun y t => hHi _ _, fun y t v => ?_, fun y => ?_, fun y => ?_, fun y hy t => ?_⟩
  · have := hHm (e.symm y) t v
    rwa [comp_apply, e.apply_symm_apply] at this
  · change H (e.symm y, 0) = A y
    rw [hH0, comp_apply, e.apply_symm_apply]
  · change H (e.symm y, 1) = S y
    rw [hH1, comp_apply, e.apply_symm_apply]
  · change H (e.symm y, t) = A y
    rw [hHr _ ((hD _).2 (by rwa [e.apply_symm_apply])), comp_apply, e.apply_symm_apply]

theorem deformable_of_isEmpty [IsEmpty X] (C : Set X) : Deformable X C k r :=
  fun _ _ _ _ _ _ _ _ => ⟨fun w => isEmptyElim w.1,
    continuous_iff_continuousAt.2 fun w => isEmptyElim w.1, fun x => isEmptyElim x,
    fun x => isEmptyElim x, fun x => isEmptyElim x, fun x => isEmptyElim x,
    fun x => isEmptyElim x⟩

theorem deformable_disk {d : ℕ} (h : d + k < r) :
    Deformable (Disk d) {z | ‖(z : 𝔼 d)‖ = 1} k r := by
  intro N P A S hP hA hS hAS
  have : CompactSpace (Disk d) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hmem : ∀ (t : I) (z : Disk d), (t : ℝ) • (z : 𝔼 d) ∈ closedBall (0 : 𝔼 d) 1 := by
    intro t z
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg t.2.1]
    exact (mul_le_mul t.2.2 (mem_closedBall_zero_iff.1 z.2) (norm_nonneg _) zero_le_one).trans_eq
      (one_mul 1)
  let c : C(I × Disk d, Disk d) := ⟨fun w => ⟨(w.1 : ℝ) • (w.2 : 𝔼 d), hmem _ _⟩,
    ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  obtain ⟨T, hT⟩ := exists_subframe_of_contraction c ⟨0, mem_closedBall_self zero_le_one⟩
    (fun z => Subtype.ext (zero_smul ℝ _)) (fun z => Subtype.ext (one_smul ℝ _)) hP
  have hTp : Continuous fun z => pseudoInverse (T z) :=
    continuous_pseudoInverse hT.continuous hT.injective
  have hback : ∀ (B : Disk d → 𝔼 k →L[ℝ] 𝔼 N), IsSubframe P B → ∀ z v,
      T z (pseudoInverse (T z) (B z v)) = B z v := fun B hB z v =>
    apply_pseudoInverse_of_mem (hT.injective z) (hT.mem z) (hP.rank z) (hB.mem z v)
  have hinj : ∀ (B : Disk d → 𝔼 k →L[ℝ] 𝔼 N), IsSubframe P B → ∀ z,
      Injective (pseudoInverse (T z) ∘L B z) := fun B hB z u v huv => by
    refine hB.injective z ?_
    rw [← hback B hB z u, ← hback B hB z v]
    exact congrArg (T z) huv
  let A' : Disk d → Mono k r := fun z => ⟨_, hinj A hA z⟩
  let S' : Disk d → Mono k r := fun z => ⟨_, hinj S hS z⟩
  have hA'c : Continuous A' := (hTp.clm_comp hA.continuous).subtype_mk _
  have hS'c : Continuous S' := (hTp.clm_comp hS.continuous).subtype_mk _
  have hAS' : ∀ z : Disk d, ‖(z : 𝔼 d)‖ = 1 → A' z = S' z := fun z hz =>
    Subtype.ext (by
      change pseudoInverse (T z) ∘L A z = pseudoInverse (T z) ∘L S z
      rw [hAS (show z ∈ {z : Disk d | ‖(z : 𝔼 d)‖ = 1} from hz)])
  obtain ⟨e, he⟩ := exists_diskPrism d
  set f : Sphere (d + 1) → Disk d × I := fun y => e (sphereToDisk y) with hf
  have hfc : Continuous f := e.continuous.comp sphereToDisk.continuous
  have hfb : ∀ y, ‖((f y).1 : 𝔼 d)‖ = 1 ∨ (f y).2 = 0 ∨ (f y).2 = 1 := fun y =>
    (he _).1 (mem_sphere_zero_iff_norm.1 y.2)
  set α : Sphere (d + 1) → Mono k r := fun y => if (f y).2 = 1 then S' (f y).1 else A' (f y).1
    with hα
  have hαA : ∀ y, ‖((f y).1 : 𝔼 d)‖ = 1 ∨ (f y).2 = 0 → α y = A' (f y).1 := by
    intro y hy
    by_cases h1 : (f y).2 = 1
    · rcases hy with hy | hy
      · simp only [hα, ite_eq_left h1, hAS' _ hy]
      · exact absurd (hy.symm.trans h1) zero_ne_one
    · simp only [hα, ite_eq_right h1]
  have hαc : Continuous α := by
    have h0 : IsClosed {y | ‖((f y).1 : 𝔼 d)‖ = 1 ∨ (f y).2 = 0} :=
      (isClosed_eq (continuous_subtype_val.comp (continuous_fst.comp hfc)).norm
        continuous_const).union (isClosed_eq (continuous_snd.comp hfc) continuous_const)
    have h1 : IsClosed {y | (f y).2 = 1} :=
      isClosed_eq (continuous_snd.comp hfc) continuous_const
    have hu : {y | ‖((f y).1 : 𝔼 d)‖ = 1 ∨ (f y).2 = 0} ∪ {y | (f y).2 = 1} = univ :=
      eq_univ_of_forall fun y => by
        rcases hfb y with h | h | h
        exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]
    rw [← continuousOn_univ, ← hu]
    refine ContinuousOn.union_of_isClosed ?_ ?_ h0 h1
    · exact (hA'c.comp (continuous_fst.comp hfc)).continuousOn.congr fun y hy => hαA y hy
    · exact (hS'c.comp (continuous_fst.comp hfc)).continuousOn.congr fun y (hy : (f y).2 = 1) =>
        ite_eq_left hy
  obtain ⟨β, hβ⟩ := sphereExtends_mono h ⟨α, hαc⟩
  have hβd : ∀ w : Disk d × I, ‖(w.1 : 𝔼 d)‖ = 1 ∨ w.2 = 0 ∨ w.2 = 1 →
      β (e.symm w) = if w.2 = 1 then S' w.1 else A' w.1 := by
    intro w hw
    have h1 : ‖(e.symm w : 𝔼 (d + 1))‖ = 1 := (he _).2 (by rwa [e.apply_symm_apply])
    set y : Sphere (d + 1) := ⟨e.symm w, mem_sphere_zero_iff_norm.2 h1⟩ with hy
    have h2 : sphereToDisk y = e.symm w := Subtype.ext rfl
    have h3 : f y = w := by rw [hf]; dsimp only; rw [h2, e.apply_symm_apply]
    have h4 := hβ y
    rw [h2] at h4
    change β (e.symm w) = α y at h4
    rw [h4, hα]
    dsimp only
    rw [h3]
  have hcomp : ∀ (B : Disk d → 𝔼 k →L[ℝ] 𝔼 N), IsSubframe P B → ∀ z,
      T z ∘L (pseudoInverse (T z) ∘L B z) = B z := fun B hB z =>
    ContinuousLinearMap.ext fun v => hback B hB z v
  refine ⟨fun w => T w.1 ∘L (β (e.symm w)).1, ?_, fun z t => ?_, fun z t v => ?_, fun z => ?_,
    fun z => ?_, fun z hz t => ?_⟩
  · exact (hT.continuous.comp continuous_fst).clm_comp
      (continuous_subtype_val.comp (β.continuous.comp e.symm.continuous))
  · exact (hT.injective z).comp (β (e.symm (z, t))).2
  · exact hT.mem z _
  · change T z ∘L (β (e.symm (z, 0))).1 = A z
    rw [hβd (z, 0) (Or.inr (Or.inl rfl)), ite_eq_right zero_ne_one]
    exact hcomp A hA z
  · change T z ∘L (β (e.symm (z, 1))).1 = S z
    rw [hβd (z, 1) (Or.inr (Or.inr rfl)), ite_eq_left rfl]
    exact hcomp S hS z
  · change T z ∘L (β (e.symm (z, t))).1 = A z
    have hz' : ‖(z : 𝔼 d)‖ = 1 := hz
    rw [hβd (z, t) (Or.inl hz')]
    change T z ∘L (if t = 1 then S' z else A' z).1 = A z
    rw [hAS' z hz', ite_self, ← hAS' z hz']
    exact hcomp A hA z

theorem deformable_diskProd {d : ℕ} (h : d + 1 + k < r) :
    Deformable (Disk d × I) {w | ‖(w.1 : 𝔼 d)‖ = 1 ∨ w.2 = 0 ∨ w.2 = 1} k r := by
  obtain ⟨e, he⟩ := exists_diskPrism d
  exact Deformable.of_homeomorph e (fun w => he w) (deformable_disk h)

theorem exists_extend_deformation [CompactSpace X] [T2Space X] {Z : Type*} [TopologicalSpace Z]
    [CompactSpace Z] {U : Set X} (hU : IsOpen U) (ρ : C(U, Z)) (ι : C(Z, X))
    (hι : ∀ z, ι z ∈ U) (hρ : ∀ z, ρ ⟨ι z, hι z⟩ = z) {P : X → 𝔼 N →L[ℝ] 𝔼 N}
    {A : X → 𝔼 k →L[ℝ] 𝔼 N} (hP : IsProjField P r) (hA : IsSubframe P A)
    {γ : Z × I → 𝔼 k →L[ℝ] 𝔼 N} (hγc : Continuous γ) (hγi : ∀ z t, Injective (γ (z, t)))
    (hγm : ∀ z t v, P (ι z) (γ (z, t) v) = γ (z, t) v) (hγ0 : ∀ z, γ (z, 0) = A (ι z)) :
    ∃ H : X × I → 𝔼 k →L[ℝ] 𝔼 N, Continuous H ∧ (∀ x t, Injective (H (x, t))) ∧
      (∀ x t v, P x (H (x, t) v) = H (x, t) v) ∧ (∀ x, H (x, 0) = A x) ∧
      (∀ z t, H (ι z, t) = γ (z, t)) ∧
      ∀ x, (∀ hx : x ∈ U, ∀ t, γ (ρ ⟨x, hx⟩, t) = γ (ρ ⟨x, hx⟩, 0)) → ∀ t, H (x, t) = A x := by
  set G : U × I → 𝔼 k →L[ℝ] 𝔼 N := fun w =>
    P w.1 ∘L (A w.1 + (γ (ρ w.1, w.2) - γ (ρ w.1, 0))) with hG
  have hGc : Continuous G := by
    have h1 : Continuous fun w : U × I => (w.1 : X) := continuous_subtype_val.comp continuous_fst
    refine (hP.continuous.comp h1).clm_comp ((hA.continuous.comp h1).add (Continuous.sub ?_ ?_))
    · exact hγc.comp ((ρ.continuous.comp continuous_fst).prodMk continuous_snd)
    · exact hγc.comp ((ρ.continuous.comp continuous_fst).prodMk continuous_const)
  have hPA : ∀ x, P x ∘L A x = A x := fun x => ContinuousLinearMap.ext (hA.mem x)
  have hG0 : ∀ x : U, G (x, 0) = A x := fun x => by
    rw [hG]
    dsimp only
    rw [sub_self, add_zero, hPA]
  set O : Set U := {x | ∀ t, Injective (G (x, t))} with hO
  have hOo : IsOpen O := by
    have h1 : IsOpen {w : U × I | Injective (G w)} :=
      ContinuousLinearMap.isOpen_injective.preimage hGc
    have h2 : Oᶜ = Prod.fst '' {w : U × I | Injective (G w)}ᶜ := by
      ext x
      constructor
      · intro hx
        obtain ⟨t, ht⟩ := not_forall.1 hx
        exact ⟨(x, t), ht, rfl⟩
      · rintro ⟨w, hw, rfl⟩ h
        exact hw (h w.2)
    rw [← isClosed_compl_iff, h2]
    exact isClosedMap_fst_of_compactSpace _ h1.isClosed_compl
  have hGι : ∀ z t, G (⟨ι z, hι z⟩, t) = γ (z, t) := by
    intro z t
    rw [hG]
    dsimp only
    rw [hρ, ← hγ0, add_sub_cancel]
    exact ContinuousLinearMap.ext (hγm z t)
  have hrange : range ι ⊆ Subtype.val '' O := by
    rintro _ ⟨z, rfl⟩
    refine ⟨⟨ι z, hι z⟩, fun t => ?_, rfl⟩
    rw [hGι]
    exact hγi z t
  obtain ⟨V, hVo, hιV, hVO⟩ := normal_exists_closure_subset (isCompact_range ι.continuous).isClosed
    (hU.isOpenMap_subtype_val _ hOo) hrange
  obtain ⟨β, hβ0, hβ1, hβI⟩ := exists_continuous_zero_one_of_isClosed hVo.isClosed_compl
    (isCompact_range ι.continuous).isClosed (disjoint_left.2 fun x hx hr => hx (hιV hr))
  set b : X → I := fun x => ⟨β x, hβI x⟩ with hb
  have hbc : Continuous b := β.continuous.subtype_mk _
  have hVU : closure V ⊆ U := fun x hx => by
    obtain ⟨u, -, rfl⟩ := hVO hx
    exact u.2
  have hVi : ∀ x (hx : x ∈ closure V), ∀ t, Injective (G (⟨x, hVU hx⟩, t)) := by
    intro x hx t
    obtain ⟨u, hu, he⟩ := hVO hx
    have : u = ⟨x, hVU hx⟩ := Subtype.ext he
    exact this ▸ hu t
  have hb0 : ∀ x ∉ V, b x = 0 := fun x hx => Subtype.ext (hβ0 hx)
  classical
  set H : X × I → 𝔼 k →L[ℝ] 𝔼 N := fun w =>
    if h : w.1 ∈ closure V then G (⟨w.1, hVU h⟩, w.2 * b w.1) else A w.1 with hH
  have hHin : ∀ x (h : x ∈ closure V) t, H (x, t) = G (⟨x, hVU h⟩, t * b x) := fun x h t =>
    dite_eq_left h
  have hHout : ∀ x ∉ V, ∀ t, H (x, t) = A x := by
    intro x hx t
    by_cases h : x ∈ closure V
    · rw [hHin x h, hb0 x hx, mul_zero, hG0]
    · exact dite_eq_right h
  have hHc : Continuous H := by
    have h1 : IsClosed (Prod.fst ⁻¹' closure V : Set (X × I)) :=
      isClosed_closure.preimage continuous_fst
    have h2 : IsClosed (Prod.fst ⁻¹' Vᶜ : Set (X × I)) :=
      hVo.isClosed_compl.preimage continuous_fst
    have hu : (Prod.fst ⁻¹' closure V : Set (X × I)) ∪ Prod.fst ⁻¹' Vᶜ = univ :=
      eq_univ_of_forall fun w => by
        by_cases h : w.1 ∈ V
        exacts [Or.inl (subset_closure h), Or.inr h]
    rw [← continuousOn_univ, ← hu]
    refine ContinuousOn.union_of_isClosed ?_ ?_ h1 h2
    · rw [continuousOn_iff_continuous_domRestrict]
      have h3 : Continuous fun w : (Prod.fst ⁻¹' closure V : Set (X × I)) =>
          G (⟨w.1.1, hVU w.2⟩, w.1.2 * b w.1.1) :=
        hGc.comp (((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
          ((continuous_snd.comp continuous_subtype_val).mul
            (hbc.comp (continuous_fst.comp continuous_subtype_val))))
      exact h3.congr fun w => (hHin w.1.1 w.2 w.1.2).symm
    · exact (hA.continuous.comp continuous_fst).continuousOn.congr fun w hw => hHout w.1 hw w.2
  refine ⟨H, hHc, fun x t => ?_, fun x t v => ?_, fun x => ?_, fun z t => ?_, fun x hx t => ?_⟩
  · by_cases h : x ∈ closure V
    · rw [hHin x h]
      exact hVi x h _
    · rw [hHout x (fun h' => h (subset_closure h'))]
      exact hA.injective x
  · by_cases h : x ∈ closure V
    · rw [hHin x h]
      exact hP.idem _ _
    · rw [hHout x (fun h' => h (subset_closure h'))]
      exact hA.mem x v
  · by_cases h : x ∈ closure V
    · rw [hHin x h, zero_mul, hG0]
    · exact hHout x (fun h' => h (subset_closure h')) _
  · have h1 : ι z ∈ closure V := subset_closure (hιV (mem_range_self z))
    have h2 : b (ι z) = 1 := Subtype.ext (hβ1 (mem_range_self z))
    rw [hHin _ h1, h2, mul_one, hGι]
  · by_cases h : x ∈ closure V
    · rw [hHin x h, hG]
      dsimp only
      rw [hx (hVU h) (t * b x), sub_self, add_zero, hPA]
    · exact hHout x (fun h' => h (subset_closure h')) _

def cellMap (d : ℕ) : C(Disk d, Sphere (d + 1)) where
  toFun z := ⟨coordinateInclusion d (d + 1) ((2 * √(1 - ‖(z : 𝔼 d)‖ ^ 2)) • (z : 𝔼 d)) +
      (2 * ‖(z : 𝔼 d)‖ ^ 2 - 1) • EuclideanSpace.single (Fin.last d) 1, by
    set u : 𝔼 d := (2 * √(1 - ‖(z : 𝔼 d)‖ ^ 2)) • (z : 𝔼 d) with hu
    set a : ℝ := 2 * ‖(z : 𝔼 d)‖ ^ 2 - 1 with ha
    have hz : ‖(z : 𝔼 d)‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
    have h1 : 0 ≤ 1 - ‖(z : 𝔼 d)‖ ^ 2 :=
      sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) hz)
    have h2 : ‖u‖ ^ 2 + a ^ 2 = 1 := by
      rw [hu, ha, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt h1]
      ring
    have h3 : ‖coordinateInclusion d (d + 1) u + a • EuclideanSpace.single (Fin.last d) 1‖ ^ 2 =
        ‖u‖ ^ 2 + a ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        change (if h : (i.castSucc : ℕ) < d then u ⟨(i.castSucc : ℕ), h⟩ else 0) +
          a * (EuclideanSpace.single (Fin.last d) (1 : ℝ) : 𝔼 (d + 1)) i.castSucc = u i
        rw [dite_eq_left (show (i.castSucc : ℕ) < d from i.isLt)]
        simp [Fin.castSucc_ne_last]
      · congr 1
        change (if h : (Fin.last d : ℕ) < d then u ⟨(Fin.last d : ℕ), h⟩ else 0) +
          a * (EuclideanSpace.single (Fin.last d) (1 : ℝ) : 𝔼 (d + 1)) (Fin.last d) = a
        rw [dite_eq_right (by simp)]
        simp
    rw [mem_sphere_zero_iff_norm, ← pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero,
      h3, h2, one_pow]⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (((coordinateInclusion d (d + 1)).continuous.comp ?_).add ?_) _
    · exact (continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_const.sub (continuous_subtype_val.norm.pow 2)))).smul continuous_subtype_val
    · exact ((continuous_const.mul (continuous_subtype_val.norm.pow 2)).sub
        continuous_const).smul continuous_const

def northPole (d : ℕ) : Sphere (d + 1) :=
  ⟨EuclideanSpace.single (Fin.last d) 1, by simp⟩

theorem cellMap_coords (d : ℕ) (z : Disk d) :
    initCoords d (cellMap d z) = (2 * √(1 - ‖(z : 𝔼 d)‖ ^ 2)) • (z : 𝔼 d) ∧
      lastCoord d (cellMap d z) = 2 * ‖(z : 𝔼 d)‖ ^ 2 - 1 := by
  constructor
  · change initCoords d (coordinateInclusion d (d + 1) _ +
      (_ : ℝ) • EuclideanSpace.single (Fin.last d) 1) = _
    simp only [map_add, map_smul, initCoords_coordinateInclusion, initCoords_single, smul_zero,
      add_zero]
  · change lastCoord d (coordinateInclusion d (d + 1) _ +
      (_ : ℝ) • EuclideanSpace.single (Fin.last d) 1) = _
    simp only [map_add, map_smul, lastCoord_coordinateInclusion, lastCoord_single,
      smul_eq_mul, mul_zero, zero_add, mul_one]

theorem cellMap_of_norm_eq_one (d : ℕ) (z : Disk d) (hz : ‖(z : 𝔼 d)‖ = 1) :
    cellMap d z = northPole d := by
  refine Subtype.ext ?_
  change coordinateInclusion d (d + 1) _ + (_ : ℝ) • EuclideanSpace.single (Fin.last d) 1 =
    EuclideanSpace.single (Fin.last d) 1
  rw [hz, one_pow, sub_self, Real.sqrt_zero, mul_zero, zero_smul, map_zero, zero_add, mul_one,
    show (2 : ℝ) - 1 = 1 by norm_num, one_smul]

theorem cellMap_eq_cellMap (d : ℕ) {z z' : Disk d} (h : cellMap d z = cellMap d z') :
    z = z' ∨ ‖(z : 𝔼 d)‖ = 1 ∧ ‖(z' : 𝔼 d)‖ = 1 := by
  have h1 := congrArg (fun y : Sphere (d + 1) => lastCoord d y) h
  have h2 := congrArg (fun y : Sphere (d + 1) => initCoords d y) h
  simp only [(cellMap_coords d _).1, (cellMap_coords d _).2] at h1 h2
  have hn : ‖(z : 𝔼 d)‖ = ‖(z' : 𝔼 d)‖ :=
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)
  by_cases hz : ‖(z : 𝔼 d)‖ = 1
  · exact Or.inr ⟨hz, hn ▸ hz⟩
  have hlt : ‖(z : 𝔼 d)‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.1 z.2) hz
  have hpos : 0 < 2 * √(1 - ‖(z : 𝔼 d)‖ ^ 2) :=
    mul_pos two_pos (Real.sqrt_pos.2 (sub_pos.2 (pow_lt_one₀ (norm_nonneg _) hlt two_ne_zero)))
  rw [← hn] at h2
  exact Or.inl (Subtype.ext (smul_right_injective _ hpos.ne' h2))

theorem eq_northPole_or_mem_range_cellMap (d : ℕ) (y : Sphere (d + 1)) :
    y = northPole d ∨ y ∈ range (cellMap d) := by
  set u : 𝔼 d := initCoords d y with hu
  set a : ℝ := lastCoord d y with ha
  have hy : coordinateInclusion d (d + 1) u + a • EuclideanSpace.single (Fin.last d) (1 : ℝ) = y :=
    coordinateInclusion_initCoords _
  have h1 : ‖u‖ ^ 2 + a ^ 2 = 1 := by
    have h2 : ‖(y : 𝔼 (d + 1))‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.1 y.2, one_pow]
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc] at h2
    rw [EuclideanSpace.real_norm_sq_eq]
    exact h2
  by_cases ha1 : a = 1
  · left
    have h2 : u = 0 := norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (by
      rw [ha1] at h1
      linarith))
    refine Subtype.ext ?_
    rw [← hy, h2, ha1, map_zero, zero_add, one_smul]
    rfl
  right
  have hab : -1 ≤ a ∧ a ≤ 1 := abs_le.1 (abs_le_of_sq_le_sq (by
    rw [one_pow]
    linarith [sq_nonneg ‖u‖]) zero_le_one)
  have halt : a < 1 := lt_of_le_of_ne hab.2 ha1
  set c : ℝ := 2 * √((1 - a) / 2) with hc
  have hc0 : 0 < c := mul_pos two_pos (Real.sqrt_pos.2 (by linarith))
  have hc2 : c ^ 2 = 2 * (1 - a) := by
    rw [hc, mul_pow, Real.sq_sqrt (by linarith)]
    ring
  have hzn : ‖c⁻¹ • u‖ ^ 2 = (1 + a) / 2 := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, hc2,
      show ‖u‖ ^ 2 = (1 - a) * (1 + a) by linear_combination h1]
    have : (1 - a) ≠ 0 := by linarith
    field_simp
  have hmem : c⁻¹ • u ∈ closedBall (0 : 𝔼 d) 1 := by
    rw [mem_closedBall_zero_iff, ← pow_le_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, hzn]
    linarith
  refine ⟨⟨_, hmem⟩, Subtype.ext ?_⟩
  change coordinateInclusion d (d + 1) ((2 * √(1 - ‖c⁻¹ • u‖ ^ 2)) • c⁻¹ • u) +
    (2 * ‖c⁻¹ • u‖ ^ 2 - 1) • EuclideanSpace.single (Fin.last d) (1 : ℝ) = (y : 𝔼 (d + 1))
  rw [hzn, show 1 - (1 + a) / 2 = (1 - a) / 2 by ring, ← hc, smul_inv_smul₀ hc0.ne',
    show 2 * ((1 + a) / 2) - 1 = a by ring]
  exact hy

theorem deformable_sphere {Q : Type*} [TopologicalSpace Q] [CompactSpace Q] [T2Space Q] {d : ℕ}
    {B : Set Q} (hpt : Deformable Q B k r)
    (hcell : Deformable (Disk d × Q) {w | ‖(w.1 : 𝔼 d)‖ = 1 ∨ w.2 ∈ B} k r) :
    Deformable (Sphere (d + 1) × Q) {w | w.2 ∈ B} k r := by
  intro N P A S hP hA hS hAS
  have : CompactSpace (Disk d) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : CompactSpace (Sphere (d + 1)) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  let ι : C(Q, Sphere (d + 1) × Q) := ⟨fun q => (northPole d, q),
    continuous_const.prodMk continuous_id⟩
  obtain ⟨γ, hγc, hγi, hγm, hγ0, hγ1, hγr⟩ := (hpt N (P ∘ ι) (A ∘ ι) (S ∘ ι)
    ⟨hP.continuous.comp ι.continuous, fun q => hP.idem _, fun q => hP.rank _⟩
    ⟨hA.continuous.comp ι.continuous, fun q => hA.injective _, fun q => hA.mem _⟩
    ⟨hS.continuous.comp ι.continuous, fun q => hS.injective _, fun q => hS.mem _⟩
    (fun q hq => hAS (show ι q ∈ {w : Sphere (d + 1) × Q | w.2 ∈ B} from hq))).exists_family
  obtain ⟨H, hHc, hHi, hHm, hH0, hHι, hHr⟩ := exists_extend_deformation isOpen_univ
    (⟨fun w => w.1.2, continuous_snd.comp continuous_subtype_val⟩ :
      C((univ : Set (Sphere (d + 1) × Q)), Q)) ι (fun _ => mem_univ _) (fun _ => rfl) hP hA hγc
    hγi hγm hγ0
  set A₁ : Sphere (d + 1) × Q → 𝔼 k →L[ℝ] 𝔼 N := fun w => H (w, 1) with hA₁
  have hA₁s : IsSubframe P A₁ := ⟨hHc.comp (continuous_id.prodMk continuous_const),
    fun w => hHi _ _, fun w => hHm _ _⟩
  have hrel : ∀ w : Sphere (d + 1) × Q, w.2 ∈ B → ∀ t, H (w, t) = A w := fun w hw t =>
    hHr w (fun _ s => by
      change γ (w.2, s) = γ (w.2, 0)
      rw [hγr _ hw, hγr _ hw]) t
  have h₁ : Deforms P {w | w.2 ∈ B} A A₁ :=
    ⟨H, hHc, hHi, hHm, hH0, fun _ => rfl, hrel⟩
  have hA₁N : ∀ q, A₁ (northPole d, q) = S (northPole d, q) := fun q => by
    change H (ι q, 1) = S (ι q)
    rw [hHι, hγ1]
    rfl
  let χ : C(Disk d × Q, Sphere (d + 1) × Q) := (cellMap d).prodMap (.id Q)
  have hagree : EqOn (A₁ ∘ χ) (S ∘ χ) {w | ‖(w.1 : 𝔼 d)‖ = 1 ∨ w.2 ∈ B} := by
    rintro ⟨z, q⟩ (hz | hq)
    · change A₁ (cellMap d z, q) = S (cellMap d z, q)
      rw [cellMap_of_norm_eq_one d z hz, hA₁N]
    · change H ((cellMap d z, q), 1) = S (cellMap d z, q)
      rw [hrel _ hq]
      exact hAS (show (cellMap d z, q) ∈ {w : Sphere (d + 1) × Q | w.2 ∈ B} from hq)
  obtain ⟨K, hKc, hKi, hKm, hK0, hK1, hKr⟩ := (hcell N (P ∘ χ) (A₁ ∘ χ) (S ∘ χ)
    ⟨hP.continuous.comp χ.continuous, fun w => hP.idem _, fun w => hP.rank _⟩
    ⟨hA₁s.continuous.comp χ.continuous, fun w => hA₁s.injective _, fun w => hA₁s.mem _⟩
    ⟨hS.continuous.comp χ.continuous, fun w => hS.injective _, fun w => hS.mem _⟩
    hagree).exists_family
  let m : C(((Disk d × Q) × I) ⊕ (Q × I), (Sphere (d + 1) × Q) × I) :=
    ⟨Sum.elim (Prod.map χ id) (Prod.map ι id),
      (χ.continuous.prodMap continuous_id).sumElim (ι.continuous.prodMap continuous_id)⟩
  have hm : Surjective m := by
    rintro ⟨⟨y, q⟩, t⟩
    rcases eq_northPole_or_mem_range_cellMap d y with rfl | ⟨z, rfl⟩
    · exact ⟨Sum.inr (q, t), rfl⟩
    · exact ⟨Sum.inl ((z, q), t), rfl⟩
  have hq : IsQuotientMap m := m.continuous.isClosedMap.isQuotientMap m.continuous hm
  let g : C(((Disk d × Q) × I) ⊕ (Q × I), 𝔼 k →L[ℝ] 𝔼 N) :=
    ⟨Sum.elim K fun w => S (ι w.1), hKc.sumElim (hS.continuous.comp (ι.continuous.comp
      continuous_fst))⟩
  have hside : ∀ z q t z' q', cellMap d z = northPole d → q = q' → ‖(z : 𝔼 d)‖ = 1 → z' = z →
      K ((z, q), t) = S (northPole d, q') := by
    rintro z q t - - hz rfl hz1 -
    rw [hKr (z, q) (Or.inl hz1) t]
    change A₁ (cellMap d z, q) = _
    rw [hz, hA₁N]
  have hnorm : ∀ z, cellMap d z = northPole d → ‖(z : 𝔼 d)‖ = 1 := by
    intro z hz
    have h1 := congrArg (fun y : Sphere (d + 1) => lastCoord d y) hz
    simp only [(cellMap_coords d z).2] at h1
    change _ = lastCoord d (EuclideanSpace.single (Fin.last d) 1) at h1
    rw [lastCoord_single] at h1
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by rw [one_pow]; linarith)
  have hfac : FactorsThrough g m := by
    rintro (⟨⟨z, q⟩, t⟩ | ⟨q, t⟩) (⟨⟨z', q'⟩, t'⟩ | ⟨q', t'⟩) he
    · have h1 : cellMap d z = cellMap d z' := congrArg (fun w => w.1.1) he
      have h2 : q = q' := congrArg (fun w => w.1.2) he
      have h3 : t = t' := congrArg (fun w => w.2) he
      subst h2 h3
      rcases cellMap_eq_cellMap d h1 with rfl | ⟨hz, hz'⟩
      · rfl
      change K ((z, q), t) = K ((z', q), t)
      rw [hKr (z, q) (Or.inl hz), hKr (z', q) (Or.inl hz')]
      change A₁ (cellMap d z, q) = A₁ (cellMap d z', q)
      rw [h1]
    · have h1 : cellMap d z = northPole d := congrArg (fun w => w.1.1) he
      have h2 : q = q' := congrArg (fun w => w.1.2) he
      exact hside z q t z q' h1 h2 (hnorm z h1) rfl
    · have h1 : cellMap d z' = northPole d := (congrArg (fun w => w.1.1) he).symm
      have h2 : q' = q := (congrArg (fun w => w.1.2) he).symm
      exact (hside z' q' t' z' q h1 h2 (hnorm z' h1) rfl).symm
    · have h2 : q = q' := congrArg (fun w => w.1.2) he
      change S (ι q) = S (ι q')
      rw [h2]
  set L := hq.lift g hfac with hL
  have hLm : ∀ w, L (m w) = g w := fun w => DFunLike.congr_fun (hq.lift_comp g hfac) w
  have hLK : ∀ z q t, L ((cellMap d z, q), t) = K ((z, q), t) := fun z q t =>
    hLm (Sum.inl ((z, q), t))
  have hLS : ∀ q t, L ((northPole d, q), t) = S (northPole d, q) := fun q t =>
    hLm (Sum.inr (q, t))
  have h₂ : Deforms P {w | w.2 ∈ B} A₁ S := by
    refine ⟨L, L.continuous, fun x t => ?_, fun x t v => ?_, fun x => ?_, fun x => ?_,
      fun x hx t => ?_⟩
    all_goals obtain ⟨y, q⟩ := x
    all_goals rcases eq_northPole_or_mem_range_cellMap d y with rfl | ⟨z, rfl⟩
    · rw [hLS]
      exact hS.injective (northPole d, q)
    · rw [hLK]
      exact hKi (z, q) t
    · rw [hLS]
      exact hS.mem (northPole d, q) v
    · rw [hLK]
      exact hKm (z, q) t v
    · rw [hLS, hA₁N]
    · rw [hLK, hK0]
      rfl
    · rw [hLS]
    · rw [hLK, hK1]
      rfl
    · rw [hLS, hA₁N]
    · rw [hLK, hKr (z, q) (Or.inr hx)]
      rfl
  exact h₁.trans h₂

theorem exists_deforms_of_boundary {Q : Type*} [TopologicalSpace Q] [CompactSpace Q] [T2Space Q]
    {p r' : ℕ} {B : Set Q} (hbd : Deformable (Sphere p × Q) {w | w.2 ∈ B} k r')
    (hin : Deformable (Disk p × Q) {w | ‖(w.1 : 𝔼 p)‖ = 1 ∨ w.2 ∈ B} k r)
    {P : Disk p × Q → 𝔼 N →L[ℝ] 𝔼 N} {P' : Sphere p × Q → 𝔼 N →L[ℝ] 𝔼 N}
    {A S : Disk p × Q → 𝔼 k →L[ℝ] 𝔼 N} (hP : IsProjField P r) (hP' : IsProjField P' r')
    (hPP' : ∀ w v, P (sphereToDisk w.1, w.2) (P' w v) = P' w v) (hA : IsSubframe P A)
    (hS : IsSubframe P S) (hA' : ∀ w v, P' w (A (sphereToDisk w.1, w.2) v) =
      A (sphereToDisk w.1, w.2) v)
    (hS' : ∀ w v, P' w (S (sphereToDisk w.1, w.2) v) = S (sphereToDisk w.1, w.2) v)
    (hAS : EqOn A S {w | w.2 ∈ B}) :
    ∃ H : (Disk p × Q) × I → 𝔼 k →L[ℝ] 𝔼 N, Continuous H ∧ (∀ x t, Injective (H (x, t))) ∧
      (∀ x t v, P x (H (x, t) v) = H (x, t) v) ∧ (∀ x, H (x, 0) = A x) ∧
      (∀ x, H (x, 1) = S x) ∧ (∀ x ∈ {w : Disk p × Q | w.2 ∈ B}, ∀ t, H (x, t) = A x) ∧
      ∀ w t v, P' w (H ((sphereToDisk w.1, w.2), t) v) = H ((sphereToDisk w.1, w.2), t) v := by
  have : CompactSpace (Disk p) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have : CompactSpace (Sphere p) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  set ι : C(Sphere p × Q, Disk p × Q) := (sphereToDisk (k := p)).prodMap (.id Q) with hι
  obtain ⟨γ, hγc, hγi, hγm, hγ0, hγ1, hγr⟩ := (hbd N P' (A ∘ ι) (S ∘ ι) hP'
    ⟨hA.continuous.comp ι.continuous, fun w => hA.injective _, hA'⟩
    ⟨hS.continuous.comp ι.continuous, fun w => hS.injective _, hS'⟩
    (fun w hw => hAS (show ι w ∈ {w : Disk p × Q | w.2 ∈ B} from hw))).exists_family
  set U : Set (Disk p × Q) := {w | (w.1 : 𝔼 p) ≠ 0} with hU
  have hUo : IsOpen U :=
    isOpen_ne.preimage (continuous_subtype_val.comp continuous_fst)
  have hdir : ∀ w : U, ‖(w.1.1 : 𝔼 p)‖⁻¹ • (w.1.1 : 𝔼 p) ∈ sphere (0 : 𝔼 p) 1 := fun w =>
    mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) w.2)
  have hdirc : Continuous fun w : U => ‖(w.1.1 : 𝔼 p)‖⁻¹ • (w.1.1 : 𝔼 p) := by
    have h1 : Continuous fun w : U => (w.1.1 : 𝔼 p) :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    exact (h1.norm.inv₀ fun w => norm_ne_zero_iff.2 w.2).smul h1
  let ρ : C(U, Sphere p × Q) := ⟨fun w => (⟨_, hdir w⟩, w.1.2),
    (hdirc.subtype_mk _).prodMk (continuous_snd.comp continuous_subtype_val)⟩
  have hιU : ∀ w, ι w ∈ U := fun w => Sphere.ne_zero w.1
  have hρι : ∀ w, ρ ⟨ι w, hιU w⟩ = w := by
    rintro ⟨y, q⟩
    refine Prod.ext (Subtype.ext ?_) rfl
    change ‖(y : 𝔼 p)‖⁻¹ • (y : 𝔼 p) = y
    rw [mem_sphere_zero_iff_norm.1 y.2, inv_one, one_smul]
  obtain ⟨H, hHc, hHi, hHm, hH0, hHι, hHr⟩ := exists_extend_deformation hUo ρ ι hιU hρι hP hA hγc
    hγi (fun w t v => by
      have h1 := hPP' w (γ (w, t) v)
      rw [hγm] at h1
      exact h1) hγ0
  set A₁ : Disk p × Q → 𝔼 k →L[ℝ] 𝔼 N := fun w => H (w, 1) with hA₁
  have hA₁s : IsSubframe P A₁ := ⟨hHc.comp (continuous_id.prodMk continuous_const),
    fun w => hHi _ _, fun w => hHm _ _⟩
  have hrel : ∀ w : Disk p × Q, w.2 ∈ B → ∀ t, H (w, t) = A w := fun w hw t =>
    hHr w (fun hwU s => by rw [hγr (ρ ⟨w, hwU⟩) hw, hγr (ρ ⟨w, hwU⟩) hw]) t
  have hA₁b : ∀ w, A₁ (ι w) = S (ι w) := fun w => by
    change H (ι w, 1) = S (ι w)
    rw [hHι, hγ1]
    rfl
  have hsph : ∀ w : Disk p × Q, ‖(w.1 : 𝔼 p)‖ = 1 → ∃ y, ι y = w := fun w hw =>
    ⟨(⟨w.1, mem_sphere_zero_iff_norm.2 hw⟩, w.2), Prod.ext (Subtype.ext rfl) rfl⟩
  have hagree : EqOn A₁ S {w | ‖(w.1 : 𝔼 p)‖ = 1 ∨ w.2 ∈ B} := by
    rintro w (hw | hw)
    · obtain ⟨y, rfl⟩ := hsph w hw
      exact hA₁b y
    · change H (w, 1) = S w
      rw [hrel w hw]
      exact hAS hw
  obtain ⟨K, hKc, hKi, hKm, hK0, hK1, hKr⟩ := (hin N P A₁ S hP hA₁s hS hagree).exists_family
  set a : I → I := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ)) with ha
  set b : I → I := fun t => projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1) with hb
  have hac : Continuous a := continuous_projIcc.comp (continuous_const.mul continuous_subtype_val)
  have hbc : Continuous b := continuous_projIcc.comp
    ((continuous_const.mul continuous_subtype_val).sub continuous_const)
  refine ⟨fun w => if (w.2 : ℝ) ≤ 1 / 2 then H (w.1, a w.2) else K (w.1, b w.2), ?_,
    fun x t => ?_, fun x t v => ?_, fun x => ?_, fun x => ?_, fun x hx t => ?_,
    fun w t v => ?_⟩
  · refine continuous_if_le (continuous_subtype_val.comp continuous_snd) continuous_const
      (hHc.comp (continuous_fst.prodMk (hac.comp continuous_snd))).continuousOn
      (hKc.comp (continuous_fst.prodMk (hbc.comp continuous_snd))).continuousOn fun w hw => ?_
    have h1 : a w.2 = 1 := by
      simp only [ha, hw]
      norm_num
    have h2 : b w.2 = 0 := by
      simp only [hb, hw]
      norm_num
    rw [h1, h2, hK0]
  · dsimp only
    split_ifs
    exacts [hHi _ _, hKi _ _]
  · dsimp only
    split_ifs
    exacts [hHm _ _ _, hKm _ _ _]
  · have h0 : a 0 = 0 := by simp [ha]
    dsimp only
    rw [ite_eq_left (by norm_num : ((0 : I) : ℝ) ≤ 1 / 2), h0, hH0]
  · have h1 : b 1 = 1 := by
      simp only [hb, Set.Icc.coe_one]
      norm_num
    dsimp only
    rw [ite_eq_right (by norm_num : ¬((1 : I) : ℝ) ≤ 1 / 2), h1, hK1]
  · have hB : A₁ x = A x := hrel x hx 1
    dsimp only
    split_ifs
    exacts [hrel x hx _, (hKr x (Or.inr hx) _).trans hB]
  · change P' w ((if (t : ℝ) ≤ 1 / 2 then H (ι w, a t) else K (ι w, b t)) v) =
      (if (t : ℝ) ≤ 1 / 2 then H (ι w, a t) else K (ι w, b t)) v
    split_ifs
    · rw [hHι]
      exact hγm _ _ _
    · have h1 : ‖((ι w).1 : 𝔼 p)‖ = 1 := mem_sphere_zero_iff_norm.1 w.1.2
      rw [hKr (ι w) (Or.inl h1), hA₁b]
      exact hS' w v

end Novikov.WallSurgery
