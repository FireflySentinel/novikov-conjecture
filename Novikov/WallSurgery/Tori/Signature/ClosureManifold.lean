module

public import Novikov.WallSurgery.Tori.Signature.ClosureCompat

@[expose] public section

noncomputable section

open Set Function Topology Filter
open scoped Manifold ContDiff NNReal

namespace Novikov.WallSurgery.Tori

open Novikov.HomotopySphere
open SmoothCobordism (closedModel)
open Novikov.LefschetzDuality

namespace SeamData

variable {N : ℕ} {M Y : Type} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (N + 1)) M]
  [IsManifold (manifoldModel (N + 1)) ∞ M] [TopologicalSpace Y] (D : SeamData N M Y)

theorem exists_chart_apply (x : D.Space) : ∃ a v, D.chartMap a v = x := by
  obtain ⟨p, rfl⟩ : ∃ p, D.pt p = x := Quot.mk_surjective x
  by_cases hp : p ∈ (manifoldModel (N + 1)).boundary M
  swap
  · obtain ⟨χ, hd, hi, hn, v, hv⟩ := exists_interior_chart hp
    exact ⟨.inl ⟨χ, hd, hi, hn⟩, v, congrArg D.pt hv⟩
  obtain ⟨q, hq⟩ := D.gluing.exists_pair hp
  have e : D.pt p = D.pt (D.lower q) := by
    rcases hq with rfl | rfl
    exacts [rfl, D.pt_upper q]
  rw [e]
  by_cases hq : q ∈ D.B
  · obtain ⟨a, w, h⟩ := D.cover q hq
    refine ⟨.inr (.inr a), D.seamEquiv.symm (w, 0), ?_⟩
    change D.seamMap a (D.seamEquiv (D.seamEquiv.symm (w, 0))) = _
    rw [D.seamEquiv.apply_symm_apply]
    have z : D.seamRoot 0 = 0 := by
      refine upperRoot_eq ?_ (Or.inr ⟨rfl, le_rfl⟩)
      rw [squash, smul_zero, zero_pow two_ne_zero]
    change D.pt (D.κ (D.Θ a (w, (D.seamRoot 0).re), timeLine (D.seamRoot 0).im)) = _
    rw [z, Complex.zero_re, Complex.zero_im, D.κ_timeLine_zero, h]
  · obtain ⟨χl, χu, dl, du, il, iu, η, hη, v, hv⟩ := D.face q hq
    let c : FaceChart D := ⟨χl, χu, dl, du, il, iu, η, fun v => (hη v).1, fun v => (hη v).2.1,
      fun v => (hη v).2.2⟩
    refine ⟨.inr (.inl c), D.faceEquiv.symm (v, 0), ?_⟩
    change D.faceMap c (D.faceEquiv (D.faceEquiv.symm (v, 0))) = _
    rw [D.faceEquiv.apply_symm_apply, D.faceMap_zero]
    rw [← c.upper_η, D.pt_upper]
    exact congrArg (fun q => D.pt (D.lower q)) hv

def pointChart (x : D.Space) : D.Chart := (D.exists_chart_apply x).choose

def atlasChart (a : D.Chart) [Nonempty (Fin (N + 1) → ℝ)] :
    OpenPartialHomeomorph D.Space (Fin (N + 1) → ℝ) :=
  ((D.isOpenEmbedding_chartMap a).toOpenPartialHomeomorph (D.chartMap a)).symm

@[implicit_reducible] def chartedSpace : ChartedSpace (Fin (N + 1) → ℝ) D.Space where
  atlas := range fun a => D.atlasChart a
  chartAt x := D.atlasChart (D.pointChart x)
  mem_chart_source x := by
    rw [atlasChart, OpenPartialHomeomorph.symm_source,
      IsOpenEmbedding.toOpenPartialHomeomorph_target]
    exact (D.exists_chart_apply x).choose_spec
  chart_mem_atlas x := mem_range_self (D.pointChart x)

theorem atlasChart_apply (a : D.Chart) (v : Fin (N + 1) → ℝ) :
    D.atlasChart a (D.chartMap a v) = v :=
  (D.isOpenEmbedding_chartMap a).toOpenPartialHomeomorph_left_inv _

theorem atlasChart_source (a : D.Chart) : (D.atlasChart a).source = range (D.chartMap a) := by
  rw [atlasChart, OpenPartialHomeomorph.symm_source,
    IsOpenEmbedding.toOpenPartialHomeomorph_target]

theorem isManifold :
    letI := D.chartedSpace
    IsManifold 𝓘(ℝ, Fin (N + 1) → ℝ) ∞ D.Space := by
  let := D.chartedSpace
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  obtain ⟨a, rfl⟩ := he
  obtain ⟨b, rfl⟩ := he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id_eq, id_eq, range_id, inter_univ]
  intro v hv
  have m : D.chartMap a v ∈ range (D.chartMap b) := by
    have h := hv.2
    rw [mem_preimage, D.atlasChart_source] at h
    exact h
  obtain ⟨y, hy⟩ := m
  obtain ⟨g, gs, gv, ge⟩ := D.lifts a b v y hy.symm
  have ev : (fun u => D.atlasChart b (D.chartMap a u)) =ᶠ[𝓝 v] g := by
    filter_upwards [ge] with u hu
    rw [← hu, D.atlasChart_apply]
  exact (gs.congr_of_eventuallyEq ev).contDiffWithinAt

theorem contMDiffAt_chartMap (a : D.Chart) (v : Fin (N + 1) → ℝ) :
    letI := D.chartedSpace
    ContMDiffAt 𝓘(ℝ, Fin (N + 1) → ℝ) 𝓘(ℝ, Fin (N + 1) → ℝ) ∞ (D.chartMap a) v := by
  let := D.chartedSpace
  have := D.isManifold
  have m : D.atlasChart a ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin (N + 1) → ℝ) ∞ D.Space :=
    IsManifold.subset_maximalAtlas (mem_range_self a)
  have h := contMDiffOn_symm_of_mem_maximalAtlas m
  refine h.contMDiffAt ((D.atlasChart a).open_target.mem_nhds ?_)
  rw [atlasChart, OpenPartialHomeomorph.symm_target,
    IsOpenEmbedding.toOpenPartialHomeomorph_source]
  exact mem_univ v

theorem isLocalDiffeomorphAt_chartMap (a : D.Chart) (v : Fin (N + 1) → ℝ) :
    letI := D.chartedSpace
    IsLocalDiffeomorphAt 𝓘(ℝ, Fin (N + 1) → ℝ) 𝓘(ℝ, Fin (N + 1) → ℝ) ∞ (D.chartMap a) v := by
  let := D.chartedSpace
  have := D.isManifold
  have m : D.atlasChart a ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin (N + 1) → ℝ) ∞ D.Space :=
    IsManifold.subset_maximalAtlas (mem_range_self a)
  let Φ : PartialDiffeomorph 𝓘(ℝ, Fin (N + 1) → ℝ) 𝓘(ℝ, Fin (N + 1) → ℝ) (Fin (N + 1) → ℝ)
      D.Space ∞ :=
    { toPartialEquiv := (D.atlasChart a).symm.toPartialEquiv
      open_source := (D.atlasChart a).open_target
      open_target := (D.atlasChart a).open_source
      contMDiffOn_toFun := contMDiffOn_symm_of_mem_maximalAtlas m
      contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas m }
  have s : v ∈ Φ.source := by
    change v ∈ (D.atlasChart a).target
    rw [atlasChart, OpenPartialHomeomorph.symm_target,
      IsOpenEmbedding.toOpenPartialHomeomorph_source]
    exact mem_univ v
  exact Φ.isLocalDiffeomorphAt _ _ _ s

theorem exists_factor (p : M) (hp : ¬∃ q, D.lower q = p ∧ D.upper q = p) :
    ∃ (a : D.Chart) (H : M → (Fin (N + 1) → ℝ)),
      ContMDiffAt (manifoldModel (N + 1)) 𝓘(ℝ, Fin (N + 1) → ℝ) ∞ H p ∧
        (∀ᶠ q in 𝓝 p, D.chartMap a (H q) = D.pt q) ∧
          Injective (mfderiv (manifoldModel (N + 1)) 𝓘(ℝ, Fin (N + 1) → ℝ) H p) := by
  have n : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  by_cases hi : p ∈ (manifoldModel (N + 1)).boundary M
  swap
  · obtain ⟨χ, hd, hinj, hn, v, hv⟩ := exists_interior_chart hi
    set c : InteriorChart N M := ⟨χ, hd, hinj, hn⟩ with hc
    have d := hd v
    have e : d.localInverse p = v := by
      rw [← hv]
      exact d.localInverse_left_inv d.localInverse_mem_target
    refine ⟨.inl c, d.localInverse, ?_, ?_, ?_⟩
    · rw [← hv]
      exact d.contMDiffAt_localInverse
    · rw [← hv]
      filter_upwards [d.localInverse_eventuallyEq_right] with q hq
      exact congrArg D.pt hq
    · have s : MDifferentiableAt (manifoldModel (N + 1)) 𝓘(ℝ, Fin (N + 1) → ℝ) d.localInverse
          p := by
        rw [← hv]
        exact d.contMDiffAt_localInverse.mdifferentiableAt n
      refine injective_mfderiv_of_leftInverse (g := χ) s ?_ ?_
      · rw [e]
        exact d.contMDiffAt.mdifferentiableAt n
      · rw [← hv]
        exact d.localInverse_eventuallyEq_right
  obtain ⟨q, hq⟩ := D.gluing.exists_pair hi
  have qB : q ∉ D.B := fun h => by
    have e := (D.gluing.eq_iff q q).2 ⟨rfl, h⟩
    refine hp ⟨q, ?_⟩
    rcases hq with rfl | rfl
    exacts [⟨rfl, e.symm⟩, ⟨e, rfl⟩]
  obtain ⟨χl, χu, dl, du, il, iu, η, hη, v, hv⟩ := D.face q qB
  let c : FaceChart D := ⟨χl, χu, dl, du, il, iu, η, fun v => (hη v).1, fun v => (hη v).2.1,
    fun v => (hη v).2.2⟩
  obtain ⟨σ, χ, hσ, χd, pv, hf⟩ : ∃ (σ : ℝ) (χ : (Fin N → ℝ) →
      (manifoldModel (N + 1)).boundary M), σ * σ = 1 ∧
      (∀ v, IsLocalDiffeomorphAt 𝓘(ℝ, Fin N → ℝ) (closedModel N) ∞ χ v) ∧ (χ v : M) = p ∧
      ∀ (u : Fin N → ℝ) (t : ℝ), 0 ≤ t →
        D.faceMap c (u, σ * t) = D.pt (D.κ (χ u, timeLine (flatten D.ε t))) := by
    rcases hq with h | h
    · refine ⟨-1, χl, by ring, dl, by rw [h, ← hv, (hη v).1], fun u t ht => ?_⟩
      rcases eq_or_lt_of_le ht with rfl | ht'
      · rw [mul_zero, D.faceMap_zero, (flatten_eq_zero_iff D.εpos).2 rfl, D.κ_timeLine_zero]
        exact D.pt_χ_eq c u
      · rw [D.faceMap_neg c u (by linarith), neg_one_mul, neg_neg]
    · refine ⟨1, χu, by ring, du, by rw [h, ← hv, (hη v).2.1], fun u t ht => ?_⟩
      rw [one_mul, D.faceMap_pos c u ht]
  have z0 : (timeLine 0).1 0 < D.ε := by
    change max (0 : ℝ) 0 < D.ε
    rw [max_self]
    exact D.εpos
  have κ0 : D.κ (χ v, timeLine 0) = p := by rw [D.κ_timeLine_zero, pv]
  obtain ⟨R, Rs, Rx, Rr, Rl⟩ := D.κ_lift (x := χ v) (s := timeLine 0) z0
  have dκ := D.κdiffeo (χ v, timeLine 0) z0
  have Rinj : Injective (mfderiv (manifoldModel (N + 1)) ((closedModel N).prod (𝓡∂ 1)) R p) := by
    rw [← κ0]
    refine injective_mfderiv_of_leftInverse (g := D.κ) (Rs.mdifferentiableAt n) ?_ Rr
    rw [Rx]
    exact dκ.contMDiffAt.mdifferentiableAt n
  rw [κ0] at Rs Rx Rr
  have d := χd v
  have li : d.localInverse (χ v) = v := d.localInverse_left_inv d.localInverse_mem_target
  set A : (manifoldModel (N + 1)).boundary M × EuclideanHalfSpace 1 → (Fin N → ℝ) × ℝ :=
    Prod.map d.localInverse (fun s => σ * unflatten D.ε (s.1 0)) with hA
  have t0 : (timeLine 0).1 0 = 0 := max_self (0 : ℝ)
  have us : ContDiffAt ℝ ∞ (fun t => σ * unflatten D.ε t) 0 :=
    contDiffAt_const.mul (contDiffAt_unflatten (by rw [abs_zero]; exact D.εpos))
  have cs : ContMDiffAt (𝓡∂ 1) 𝓘(ℝ) ∞ (fun s : EuclideanHalfSpace 1 => σ * unflatten D.ε (s.1 0))
      (timeLine 0) := by
    have g : ContDiffAt ℝ ∞ (fun t => σ * unflatten D.ε t) ((timeLine 0).1 0) := by
      rw [t0]
      exact us
    exact (ContMDiffAt.comp (timeLine 0) g.contMDiffAt
      contMDiff_halfLineCoordinate.contMDiffAt :)
  have ds : ContMDiffAt (closedModel N) 𝓘(ℝ, Fin N → ℝ) ∞ d.localInverse (χ v) :=
    d.contMDiffAt_localInverse
  have Asm : ContMDiffAt ((closedModel N).prod (𝓡∂ 1)) (𝓘(ℝ, Fin N → ℝ).prod 𝓘(ℝ)) ∞ A
      (χ v, timeLine 0) := ds.prodMap cs
  have coordinj : Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ) (fun s : EuclideanHalfSpace 1 =>
      σ * unflatten D.ε (s.1 0)) (timeLine 0)) := by
    have inv : Injective (mfderiv (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (extChartAt (𝓡∂ 1) (timeLine 0)) (timeLine 0)) :=
      (isInvertible_mfderiv_extChartAt (I := 𝓡∂ 1) (mem_extChartAt_source _)).bijective.injective
    set L : EuclideanSpace ℝ (Fin 1) → ℝ := fun e => σ * unflatten D.ε (e 0) with hL
    have e : (fun s : EuclideanHalfSpace 1 => σ * unflatten D.ε (s.1 0)) =
        L ∘ extChartAt (𝓡∂ 1) (timeLine 0) := rfl
    have at0 : extChartAt (𝓡∂ 1) (timeLine 0) (timeLine 0) = (timeLine 0).1 := rfl
    have Ld : ContDiffAt ℝ ∞ L (timeLine 0).1 := by
      have g : ContDiffAt ℝ ∞ (fun t => σ * unflatten D.ε t) ((timeLine 0).1 0) := by
        rw [t0]
        exact us
      exact ContDiffAt.comp (g := fun t => σ * unflatten D.ε t)
        (f := fun e : EuclideanSpace ℝ (Fin 1) => e 0) _ g
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contDiffAt
    have Lm : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ) L
        (extChartAt (𝓡∂ 1) (timeLine 0) (timeLine 0)) := by
      rw [at0]
      exact Ld.contMDiffAt.mdifferentiableAt n
    have Linj : Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ) L
        (extChartAt (𝓡∂ 1) (timeLine 0) (timeLine 0))) := by
      refine injective_mfderiv_of_leftInverse (g := fun t : ℝ =>
        EuclideanSpace.single (0 : Fin 1) (flatten D.ε (σ * t))) Lm ?_ ?_
      · have g : ContDiff ℝ ∞ fun t : ℝ =>
            EuclideanSpace.single (0 : Fin 1) (flatten D.ε (σ * t)) := by
          refine contDiff_euclidean.2 fun i => ?_
          have e : (fun t : ℝ => (EuclideanSpace.single (0 : Fin 1) (flatten D.ε (σ * t))) i) =
              fun t => flatten D.ε (σ * t) := by
            funext t
            rw [Subsingleton.elim i 0, PiLp.single_apply, ite_eq_left rfl]
          rw [e]
          exact (contDiff_flatten D.ε).comp (contDiff_const.mul contDiff_id)
        exact g.contMDiff.contMDiffAt.mdifferentiableAt n
      · rw [at0]
        have c : ∀ᶠ e : EuclideanSpace ℝ (Fin 1) in 𝓝 (timeLine 0).1, |e 0| < D.ε := by
          have cc : Continuous fun e : EuclideanSpace ℝ (Fin 1) => |e 0| :=
            (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.abs
          refine cc.continuousAt.eventually_lt_const ?_
          change |(timeLine 0).1 0| < D.ε
          rw [t0, abs_zero]
          exact D.εpos
        filter_upwards [c] with e he
        change EuclideanSpace.single (0 : Fin 1) (flatten D.ε (σ * (σ * unflatten D.ε (e 0)))) = e
        rw [← mul_assoc, hσ, one_mul, flatten_unflatten D.εpos he]
        refine PiLp.ext fun i => ?_
        rw [Subsingleton.elim i 0, PiLp.single_apply, ite_eq_left rfl]
    have md : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
        (extChartAt (𝓡∂ 1) (timeLine 0)) (timeLine 0) :=
      (contMDiffAt_extChartAt (n := ∞)).mdifferentiableAt n
    rw [e, mfderiv_comp (timeLine 0) Lm md]
    exact Linj.comp inv
  have Ainj : Injective (mfderiv ((closedModel N).prod (𝓡∂ 1)) (𝓘(ℝ, Fin N → ℝ).prod 𝓘(ℝ)) A
      (χ v, timeLine 0)) := by
    have h₁ : Injective (mfderiv (closedModel N) 𝓘(ℝ, Fin N → ℝ) d.localInverse (χ v)) := by
      refine injective_mfderiv_of_leftInverse (g := χ) (ds.mdifferentiableAt n) ?_ ?_
      · rw [li]
        exact d.contMDiffAt.mdifferentiableAt n
      · exact d.localInverse_eventuallyEq_right
    rw [hA, mfderiv_prodMap (ds.mdifferentiableAt n) (cs.mdifferentiableAt n)]
    intro a b h
    exact Prod.ext (h₁ (congrArg Prod.fst h)) (coordinj (congrArg Prod.snd h))
  set H : M → (Fin (N + 1) → ℝ) := fun q => D.faceEquiv.symm (A (R q)) with hH
  have Ls : ContDiff ℝ ∞ D.faceEquiv.symm := D.faceEquiv.symm.contDiff
  have ARs : ContMDiffAt (manifoldModel (N + 1)) (𝓘(ℝ, Fin N → ℝ).prod 𝓘(ℝ)) ∞ (A ∘ R) p := by
    have g := Asm
    rw [← Rx] at g
    exact g.comp p Rs
  have ARs' : ContMDiffAt (manifoldModel (N + 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) ∞ (A ∘ R) p := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact ARs
  refine ⟨.inr (.inl c), H, ?_, ?_, ?_⟩
  · exact Ls.contMDiff.contMDiffAt.comp p ARs'
  · have co : ContinuousAt (fun q => (R q).2.1 0) p :=
      contMDiff_halfLineCoordinate.continuous.continuousAt.comp
        (continuousAt_snd.comp Rs.continuousAt)
    have R20 : (R p).2.1 0 = 0 := by
      rw [Rx]
      exact t0
    have h₁ : ∀ᶠ q in 𝓝 p, (R q).2.1 0 < D.ε := by
      refine co.eventually_lt_const ?_
      change (R p).2.1 0 < D.ε
      rw [R20]
      exact D.εpos
    have h₂ : ∀ᶠ q in 𝓝 p, χ (d.localInverse (R q).1) = (R q).1 := by
      have g := d.localInverse_eventuallyEq_right
      have R10 : (R p).1 = χ v := by rw [Rx]
      rw [← R10] at g
      exact (continuousAt_fst.comp Rs.continuousAt).eventually g
    filter_upwards [h₁, h₂, Rr] with q hq hq' hq''
    change D.faceMap c (D.faceEquiv (D.faceEquiv.symm (A (R q)))) = _
    rw [D.faceEquiv.apply_symm_apply]
    change D.faceMap c (d.localInverse (R q).1, σ * unflatten D.ε ((R q).2.1 0)) = _
    have u0 : 0 ≤ unflatten D.ε ((R q).2.1 0) := unflatten_nonneg (R q).2.2
    rw [hf _ _ u0, flatten_unflatten D.εpos (by
      rw [abs_of_nonneg (show 0 ≤ (R q).2.1 0 from (R q).2.2)]
      exact hq), hq', timeLine_coordinate_self, Prod.mk.eta, hq'']
  · have ARi : Injective (mfderiv (manifoldModel (N + 1)) 𝓘(ℝ, (Fin N → ℝ) × ℝ) (A ∘ R) p) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      have g := Asm.mdifferentiableAt n
      rw [← Rx] at g
      rw [mfderiv_comp p g (Rs.mdifferentiableAt n)]
      have Ai := Ainj
      rw [← Rx] at Ai
      exact Ai.comp Rinj
    have Ld : MDifferentiableAt 𝓘(ℝ, (Fin N → ℝ) × ℝ) 𝓘(ℝ, Fin (N + 1) → ℝ) D.faceEquiv.symm
        ((A ∘ R) p) := Ls.contMDiff.contMDiffAt.mdifferentiableAt n
    have Li : Injective (mfderiv 𝓘(ℝ, (Fin N → ℝ) × ℝ) 𝓘(ℝ, Fin (N + 1) → ℝ) D.faceEquiv.symm
        ((A ∘ R) p)) :=
      injective_mfderiv_of_leftInverse (g := D.faceEquiv) Ld
        (D.faceEquiv.contDiff.contMDiff.contMDiffAt.mdifferentiableAt n)
        (Eventually.of_forall fun x => D.faceEquiv.apply_symm_apply x)
    have e : H = D.faceEquiv.symm ∘ (A ∘ R) := rfl
    rw [e, mfderiv_comp p Ld (ARs'.mdifferentiableAt n)]
    exact Li.comp ARi

theorem exists_factor_seam (p : M) {q : Y} (hq : q ∈ D.B) (h : D.lower q = p) :
    ∃ (a : D.Chart) (H : M → (Fin (N + 1) → ℝ)),
      ContMDiffAt (manifoldModel (N + 1)) 𝓘(ℝ, Fin (N + 1) → ℝ) ∞ H p ∧
        ∀ᶠ m in 𝓝 p, D.chartMap a (H m) = D.pt m := by
  have ρpos : 0 < D.ε ^ 2 := pow_pos D.εpos 2
  obtain ⟨a, w, ha⟩ := D.cover q hq
  have pa : p = D.Θ a (w, 0) := h ▸ ha
  have z0 : (timeLine 0).1 0 < D.ε := by
    change max (0 : ℝ) 0 < D.ε
    rw [max_self]
    exact D.εpos
  have κ0 : D.κ (D.Θ a (w, 0), timeLine 0) = p := by rw [D.κ_timeLine_zero, pa]
  obtain ⟨R, Rs, Rx, Rr, -⟩ := D.κ_lift (x := D.Θ a (w, 0)) (s := timeLine 0) z0
  rw [κ0] at Rs Rx Rr
  have zb : |((w, (0 : ℝ)) : (Fin D.j → ℝ) × ℝ).2| < D.ε := by
    change |(0 : ℝ)| < D.ε
    rw [abs_zero]
    exact D.εpos
  have dΘ := D.Θdiffeo a (w, 0) zb
  have li : dΘ.localInverse (D.Θ a (w, 0)) = (w, 0) :=
    dΘ.localInverse_left_inv dΘ.localInverse_mem_target
  have R10 : (R p).1 = D.Θ a (w, 0) := by rw [Rx]
  have R20 : (R p).2.1 0 = 0 := by
    rw [Rx]
    exact max_self (0 : ℝ)
  have R1 : ContMDiffAt (manifoldModel (N + 1)) (closedModel N) ∞ (fun m => (R m).1) p :=
    contMDiffAt_fst.comp p Rs
  have R2 : ContMDiffAt (manifoldModel (N + 1)) 𝓘(ℝ) ∞ (fun m => (R m).2.1 0) p :=
    contMDiff_halfLineCoordinate.contMDiffAt.comp p (contMDiffAt_snd.comp p Rs :)
  have a₁ : ContMDiffAt (manifoldModel (N + 1)) 𝓘(ℝ, (Fin D.j → ℝ) × ℝ) ∞
      (fun m => dΘ.localInverse (R m).1) p := by
    have g := dΘ.contMDiffAt_localInverse
    rw [← R10] at g
    exact g.comp p R1
  set z : M → ℂ := fun m =>
    (⟨(dΘ.localInverse (R m).1).2, (R m).2.1 0⟩ : ℂ) ^ 2 with hz
  have zs : ContMDiffAt (manifoldModel (N + 1)) 𝓘(ℝ, ℂ) ∞ z p := by
    have l : ContDiff ℝ ∞ fun t : ℝ × ℝ => ((t.1 : ℂ) + (t.2 : ℂ) * Complex.I) ^ 2 :=
      ((Complex.ofRealCLM.contDiff.comp contDiff_fst).add
        ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).pow 2
    have b₁ : ContMDiffAt (manifoldModel (N + 1)) 𝓘(ℝ) ∞
        (fun m => (dΘ.localInverse (R m).1).2) p := contDiff_snd.contMDiff.contMDiffAt.comp p a₁
    refine (l.contMDiff.contMDiffAt.comp p (b₁.prodMk_space R2)).congr_of_eventuallyEq
      (Eventually.of_forall fun m => ?_)
    change (⟨_, _⟩ : ℂ) ^ 2 = _
    rw [Complex.mk_eq_add_mul_I]
    rfl
  have zp : z p = 0 := by
    change (⟨(dΘ.localInverse (R p).1).2, (R p).2.1 0⟩ : ℂ) ^ 2 = 0
    rw [R10, li, R20]
    change (0 : ℂ) ^ 2 = 0
    exact zero_pow two_ne_zero
  have zn : ‖z p‖ < D.ε ^ 2 := by
    rw [zp, norm_zero]
    exact ρpos
  refine ⟨.inr (.inr a), fun m =>
    D.seamEquiv.symm ((dΘ.localInverse (R m).1).1, unsquash (D.ε ^ 2) (z m)), ?_, ?_⟩
  · have c₁ : ContMDiffAt (manifoldModel (N + 1)) 𝓘(ℝ, Fin D.j → ℝ) ∞
        (fun m => (dΘ.localInverse (R m).1).1) p := contDiff_fst.contMDiff.contMDiffAt.comp p a₁
    have c₂ : ContMDiffAt (manifoldModel (N + 1)) 𝓘(ℝ, ℂ) ∞
        (fun m => unsquash (D.ε ^ 2) (z m)) p :=
      (contDiffAt_unsquash ρpos zn).contMDiffAt.comp p zs
    exact D.seamEquiv.symm.contDiff.contMDiff.contMDiffAt.comp p (c₁.prodMk_space c₂)
  · have h₂ : ∀ᶠ m in 𝓝 p, D.Θ a (dΘ.localInverse (R m).1) = (R m).1 := by
      have g := dΘ.localInverse_eventuallyEq_right
      rw [← R10] at g
      exact R1.continuousAt.eventually g
    have h₃ : ∀ᶠ m in 𝓝 p, ‖z m‖ < D.ε ^ 2 := zs.continuousAt.norm.eventually_lt_const zn
    filter_upwards [h₂, h₃, Rr] with m m₂ m₃ m₄
    have m₁ : 0 ≤ (R m).2.1 0 := (R m).2.2
    have n : (dΘ.localInverse (R m).1).2 ^ 2 + ((R m).2.1 0) ^ 2 < D.ε ^ 2 := by
      have e := m₃
      change ‖(⟨(dΘ.localInverse (R m).1).2, (R m).2.1 0⟩ : ℂ) ^ 2‖ < D.ε ^ 2 at e
      rw [norm_pow, Complex.sq_norm, Complex.normSq_mk] at e
      rwa [sq, sq ((R m).2.1 0)]
    change D.seamMap a (D.seamEquiv (D.seamEquiv.symm _)) = _
    rw [D.seamEquiv.apply_symm_apply]
    change D.seamMap a ((dΘ.localInverse (R m).1).1, unsquash (D.ε ^ 2)
      ((⟨(dΘ.localInverse (R m).1).2, (R m).2.1 0⟩ : ℂ) ^ 2)) = _
    rw [D.seam_formula a _ m₁ n, Prod.mk.eta, m₂, timeLine_coordinate_self, Prod.mk.eta, m₄]

theorem contMDiff_pt :
    letI := D.chartedSpace
    ContMDiff (manifoldModel (N + 1)) 𝓘(ℝ, Fin (N + 1) → ℝ) ∞ D.pt := by
  let := D.chartedSpace
  intro p
  obtain ⟨a, H, Hs, He⟩ : ∃ (a : D.Chart) (H : M → (Fin (N + 1) → ℝ)),
      ContMDiffAt (manifoldModel (N + 1)) 𝓘(ℝ, Fin (N + 1) → ℝ) ∞ H p ∧
        ∀ᶠ m in 𝓝 p, D.chartMap a (H m) = D.pt m := by
    by_cases h : ∃ q, D.lower q = p ∧ D.upper q = p
    · obtain ⟨q, hl, hu⟩ := h
      have hq : q ∈ D.B := ((D.gluing.eq_iff q q).1 (hl.trans hu.symm)).2
      exact D.exists_factor_seam p hq hl
    · obtain ⟨a, H, Hs, He, -⟩ := D.exists_factor p h
      exact ⟨a, H, Hs, He⟩
  refine ((D.contMDiffAt_chartMap a (H p)).comp p Hs).congr_of_eventuallyEq ?_
  filter_upwards [He] with m hm
  exact hm.symm

theorem injective_mfderiv_pt (p : M) (hp : ¬∃ q, D.lower q = p ∧ D.upper q = p) :
    letI := D.chartedSpace
    Injective (mfderiv (manifoldModel (N + 1)) 𝓘(ℝ, Fin (N + 1) → ℝ) D.pt p) := by
  let := D.chartedSpace
  have n : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  obtain ⟨a, H, Hs, He, Hi⟩ := D.exists_factor p hp
  have e : D.pt =ᶠ[𝓝 p] D.chartMap a ∘ H := by
    filter_upwards [He] with m hm
    exact hm.symm
  have c := D.contMDiffAt_chartMap a (H p)
  rw [e.mfderiv_eq, mfderiv_comp p (c.mdifferentiableAt n) (Hs.mdifferentiableAt n)]
  exact (injective_mfderiv_of_localDiffeo (D.isLocalDiffeomorphAt_chartMap a (H p))).comp Hi

theorem isLocalDiffeomorphAt_seam (a : D.S) {x : (Fin D.j → ℝ) × ℂ} (hx : ‖x.2‖ < D.ε ^ 2) :
    letI := D.chartedSpace
    IsLocalDiffeomorphAt 𝓘(ℝ, (Fin D.j → ℝ) × ℂ) 𝓘(ℝ, Fin (N + 1) → ℝ) ∞
      (fun y : (Fin D.j → ℝ) × ℂ => D.seamMap a (y.1, unsquash (D.ε ^ 2) y.2)) x := by
  let := D.chartedSpace
  have ρpos : 0 < D.ε ^ 2 := pow_pos D.εpos 2
  set U : Set ((Fin D.j → ℝ) × ℂ) := {y | ‖y.2‖ < D.ε ^ 2} with hU
  have Uo : IsOpen U := isOpen_lt (continuous_norm.comp continuous_snd) continuous_const
  let Φ : PartialDiffeomorph 𝓘(ℝ, (Fin D.j → ℝ) × ℂ) 𝓘(ℝ, Fin (N + 1) → ℝ)
      ((Fin D.j → ℝ) × ℂ) (Fin (N + 1) → ℝ) ∞ :=
    { toFun := fun y => D.seamEquiv.symm (y.1, unsquash (D.ε ^ 2) y.2)
      invFun := fun v => ((D.seamEquiv v).1, squash (D.ε ^ 2) (D.seamEquiv v).2)
      source := U
      target := univ
      map_source' := fun _ _ => mem_univ _
      map_target' := fun v _ => norm_squash_lt ρpos _
      left_inv' := fun y hy => by
        refine Prod.ext ?_ ?_
        · change (D.seamEquiv (D.seamEquiv.symm _)).1 = y.1
          rw [D.seamEquiv.apply_symm_apply]
        · change squash (D.ε ^ 2) (D.seamEquiv (D.seamEquiv.symm _)).2 = y.2
          rw [D.seamEquiv.apply_symm_apply]
          exact squash_unsquash ρpos hy
      right_inv' := fun v _ => by
        apply D.seamEquiv.injective
        rw [D.seamEquiv.apply_symm_apply]
        exact Prod.ext rfl (unsquash_squash ρpos _)
      open_source := Uo
      open_target := isOpen_univ
      contMDiffOn_toFun := by
        refine contMDiffOn_iff_contDiffOn.2 fun y hy => ?_
        refine (D.seamEquiv.symm.contDiff.contDiffAt.comp y ?_).contDiffWithinAt
        refine contDiffAt_fst.prodMk ?_
        exact ContDiffAt.comp (g := unsquash (D.ε ^ 2)) (f := Prod.snd) y
          (contDiffAt_unsquash ρpos hy) contDiffAt_snd
      contMDiffOn_invFun := by
        refine contMDiffOn_iff_contDiffOn.2 (ContDiff.contDiffOn ?_)
        exact (contDiff_fst.comp D.seamEquiv.contDiff).prodMk
          ((contDiff_squash _).comp (contDiff_snd.comp D.seamEquiv.contDiff)) }
  have h₁ : IsLocalDiffeomorphAt 𝓘(ℝ, (Fin D.j → ℝ) × ℂ) 𝓘(ℝ, Fin (N + 1) → ℝ) ∞
      (fun y => D.seamEquiv.symm (y.1, unsquash (D.ε ^ 2) y.2)) x :=
    Φ.isLocalDiffeomorphAt _ _ _ hx
  have h₂ := D.isLocalDiffeomorphAt_chartMap (.inr (.inr a))
    (D.seamEquiv.symm (x.1, unsquash (D.ε ^ 2) x.2))
  have h := IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ, Fin (N + 1) → ℝ)) (P := D.Space) h₁ h₂
  have e : (fun y : (Fin D.j → ℝ) × ℂ => D.seamMap a (y.1, unsquash (D.ε ^ 2) y.2)) =
      D.chartMap (.inr (.inr a)) ∘ fun y => D.seamEquiv.symm (y.1, unsquash (D.ε ^ 2) y.2) := by
    funext y
    change _ = D.seamMap a (D.seamEquiv (D.seamEquiv.symm _))
    rw [D.seamEquiv.apply_symm_apply]
  rw [e]
  exact h

end SeamData

end Novikov.WallSurgery.Tori
