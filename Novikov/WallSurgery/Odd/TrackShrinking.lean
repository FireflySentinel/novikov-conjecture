module

public import Novikov.WallSurgery.Odd.TrackDefs
public import Novikov.WallSurgery.Odd.FramedHomotopy
public import Novikov.WallSurgery.Odd.FingerTubes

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

section

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

local notation "𝕀" => tubeModel (k + 1) k

local notation "S" => HandleSphere (k + 1)

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

omit [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)] in
theorem exists_radius_of_notMem_crossingTimes {M : Type u} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M]
    {U' : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
    {φ : C(M, Y)} {ι : Type*} [Finite ι] (K : ι → TubeTrack U' φ k) (hK : IsTubeTrack K) (t : ℝ)
    (ht : t ∈ Icc (0 : ℝ) 1) (hfree : t ∉ crossingTimes K) :
    ∃ κ > 0, ∀ (i j : ι) (p q : S × F₁), ‖p.2‖ < κ → ‖q.2‖ < κ →
      (K i (t, p)).1.1 = (K j (t, q)).1.1 → i = j ∧ p = q := by
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let Φ : (ι × S) × F₁ → M := fun x => (K x.1.1 (t, (x.1.2, x.2))).1.1
  have at_index (x : (ι × S) × F₁) :
      ∀ᶠ y in 𝓝 x, y.1.1 = x.1.1 := by
    have h : Continuous fun y : (ι × S) × F₁ => y.1.1 := continuous_fst.comp continuous_fst
    exact h.continuousAt.preimage_mem_nhds ((isOpen_discrete {x.1.1}).mem_nhds rfl)
  have hc : Continuous Φ := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    have h : Continuous fun y : (ι × S) × F₁ => (K x.1.1 (t, (y.1.2, y.2))).1.1 :=
      continuous_fst.comp (continuous_subtype_val.comp ((K x.1.1).continuous.comp
        (continuous_const.prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd))))
    refine h.continuousAt.congr ?_
    filter_upwards [at_index x] with y hy
    change _ = (K y.1.1 (t, (y.1.2, y.2))).1.1
    rw [hy]
  have hloc : ∀ x, ∃ u ∈ 𝓝 x, InjOn Φ u := by
    intro x
    obtain ⟨e, he, heq⟩ := (hK.isLocalDiffeomorph x.1.1 t).isLocalHomeomorph (x.1.2, x.2)
    have near : ∀ᶠ y in 𝓝 x, (y.1.2, y.2) ∈ e.source := by
      have h : Continuous fun y : (ι × S) × F₁ => (y.1.2, y.2) :=
        (continuous_snd.comp continuous_fst).prodMk continuous_snd
      exact h.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds he)
    refine ⟨{y | y.1.1 = x.1.1 ∧ (y.1.2, y.2) ∈ e.source}, (at_index x).and near,
      fun a ha b hb hab => ?_⟩
    have hab' : (K x.1.1 (t, (a.1.2, a.2))).1.1 = (K x.1.1 (t, (b.1.2, b.2))).1.1 := by
      change (K a.1.1 (t, (a.1.2, a.2))).1.1 = (K b.1.1 (t, (b.1.2, b.2))).1.1 at hab
      rwa [ha.1, hb.1] at hab
    have eab : e (a.1.2, a.2) = e (b.1.2, b.2) :=
      (congrFun heq _).symm.trans (hab'.trans (congrFun heq _))
    have pair := e.injOn ha.2 hb.2 eab
    exact Prod.ext (Prod.ext (ha.1.trans hb.1.symm) (congrArg (fun x : S × F₁ => x.1) pair))
      (congrArg (fun x : S × F₁ => x.2) pair)
  have h0 : InjOn Φ (univ ×ˢ {0}) := by
    rintro ⟨⟨i, a⟩, b⟩ ⟨-, hb⟩ ⟨⟨j, c⟩, e⟩ ⟨-, he⟩ h
    obtain rfl : b = 0 := hb
    obtain rfl : e = 0 := he
    by_contra hne
    refine hfree ⟨ht, (i, a), (j, c), fun h' => hne (by rw [h']), h⟩
  obtain ⟨T, hT, hinj⟩ := h0.exists_mem_nhdsSet (isCompact_univ.prod isCompact_singleton)
    (fun x _ => hc.continuousAt) (fun x _ => hloc x)
  obtain ⟨O, hO, hsO, hOT⟩ := mem_nhdsSet_iff_exists.1 hT
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma (s := (univ : Set (ι × S)))
    isCompact_univ (t := ({0} : Set F₁)) isCompact_singleton hO hsO
  obtain ⟨κ, κ0, hκ⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  refine ⟨κ, κ0, fun i j p q hp hq h => ?_⟩
  have mem (i : ι) (p : S × F₁) (hp : ‖p.2‖ < κ) : ((i, p.1), p.2) ∈ T :=
    hOT (huv ⟨hu (mem_univ _), hκ (mem_ball_zero_iff.2 hp)⟩)
  have e := hinj (mem i p hp) (mem j q hq) h
  exact ⟨congrArg (fun x => x.1.1) e,
    Prod.ext (congrArg (fun x : (ι × S) × F₁ => x.1.2) e)
      (congrArg (fun x : (ι × S) × F₁ => x.2) e)⟩

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem exists_isTubeSystem_capShrink
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) {ι : Type} [Finite ι]
    (K : ι → TubeTrack U P.map k) (hK : IsTubeTrack K) (f : ι → FramedTube U P.map k)
    (hf : P.IsTubeSystem f) (h0 : ∀ i p, K i (0, p) = f i p) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hfree : t ∉ crossingTimes K) :
    ∃ κ₀ > 0, ∀ κ ∈ Ioc 0 κ₀, ∃ g : ι → FramedTube U P.map k, P.IsTubeSystem g ∧
      ∀ i p, g i p = K i (t, capShrink κ 1 p) := by
  obtain ⟨κ₀, κ₀0, hinj₀⟩ := exists_radius_of_notMem_crossingTimes K hK t ht hfree
  refine ⟨κ₀, κ₀0, fun κ ⟨κ0, hκ⟩ => ?_⟩
  have hinj : ∀ (i j : ι) (p q : S × F₁), ‖p.2‖ < κ → ‖q.2‖ < κ →
      (K i (t, p)).1.1 = (K j (t, q)).1.1 → i = j ∧ p = q := fun i j p q hp hq =>
    hinj₀ i j p q (hp.trans_le hκ) (hq.trans_le hκ)
  have n : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let g : ι → FramedTube U P.map k := fun i =>
    (K i).comp ⟨fun p => (t, capShrink κ 1 p),
      continuous_const.prodMk (contMDiff_capShrink κ 1).continuous⟩
  have gval (i : ι) (p : S × F₁) : (g i p).1.1 = (K i (t, capShrink κ 1 p)).1.1 := rfl
  have small (p : S × F₁) : ‖(capShrink κ 1 p).2‖ < κ := norm_capRadial_one_lt κ0 p.2
  have capInj := (isOpenEmbedding_capShrink (d := k) (m := k) κ0.ne')
  have framed (i : ι) :
      IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) (g i) := by
    have slice (s : ℝ) : IsLocalDiffeomorph 𝕀 (manifoldModel (2 * k + 1)) ∞
        fun p => (K i (s, p)).1.1 := hK.isLocalDiffeomorph i s
    let h : I → S × F₁ → P.manifold := fun τ p =>
      (K i ((τ : ℝ) * t, capShrink κ (τ : ℝ) p)).1.1
    have capSmooth (τ : ℝ) : ContMDiff 𝕀 𝕀 ∞ (capShrink (d := k) (m := k) κ τ) :=
      contMDiff_capShrink κ τ
    let Γ : C(I × (S × F₁), Cover U P.map) := (K i).comp
      ⟨fun q => ((q.1 : ℝ) * t, capShrink κ (q.1 : ℝ) q.2),
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const).prodMk
          (contMDiff_capShrink_time κ).continuous⟩
    have hs (τ : I) : ContMDiff 𝕀 (manifoldModel (2 * k + 1)) ∞ (h τ) :=
      (slice _).contMDiff.comp (capSmooth _)
    have hb (τ : I) (p : S × F₁) : Bijective (mfderiv 𝕀 (manifoldModel (2 * k + 1)) (h τ) p) := by
      change Bijective (mfderiv 𝕀 (manifoldModel (2 * k + 1))
        ((fun p => (K i ((τ : ℝ) * t, p)).1.1) ∘ capShrink κ (τ : ℝ)) p)
      rw [mfderiv_comp p ((slice _).contMDiff.mdifferentiable n _)
        ((capSmooth _).mdifferentiable n p)]
      have outer : Bijective (mfderiv 𝕀 (manifoldModel (2 * k + 1))
          (fun p => (K i ((τ : ℝ) * t, p)).1.1) (capShrink κ (τ : ℝ) p)) := by
        rw [← (slice _ _).mfderivToContinuousLinearEquiv_coe n]
        exact ((slice _ _).mfderivToContinuousLinearEquiv n).bijective
      exact outer.comp (bijective_mfderiv_capShrink κ0 τ.2 p)
    have hG : ContMDiff ((𝓡∂ 1).prod 𝕀) (manifoldModel (2 * k + 1)) ∞
        fun q : I × (S × F₁) => h q.1 q.2 := by
      have time : ContMDiff ((𝓡∂ 1).prod 𝕀) 𝓘(ℝ, ℝ) ∞ fun q : I × (S × F₁) => (q.1 : ℝ) * t :=
        (contMDiff_subtypeVal_Icc.comp contMDiff_fst).mul contMDiff_const
      exact (hK.smooth i).comp (time.prodMk (contMDiff_capShrink_time κ))
    have hc : Continuous fun q : I × TangentBundle 𝕀 (S × F₁) =>
        tangentMap 𝕀 (manifoldModel (2 * k + 1)) (h q.1) q.2 :=
      continuous_tangentMap_slice hG
    have hg : IsOpenEmbedding fun p => (g i p).1.1 := by
      refine IsOpenEmbedding.of_continuous_injective_isOpenMap
        (continuous_fst.comp (continuous_subtype_val.comp (g i).continuous)) (fun p q e => ?_) ?_
      · exact capInj.injective (hinj i i _ _ (small p) (small q) e).2
      · exact (slice t).isLocalHomeomorph.isOpenMap.comp capInj.isOpenMap
    have hi (τ : I) (p : S × F₁) : (manifoldModel (2 * k + 1)).IsInteriorPoint (h τ p) := by
      rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
      intro hp
      have e := (slice ((τ : ℝ) * t)).preimage_boundary n
      have mem : capShrink κ (τ : ℝ) p ∈ (𝕀).boundary (S × F₁) := by
        rw [← e]
        exact hp
      rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at mem
      exact mem
    refine isFramedTube_of_regularHomotopy P.framing P.degreeOne.orientation (oddCoordinates k)
      (f i) (g i) (hf.framed i) h hs hb hc Γ (fun _ _ => rfl) (fun p => ?_) (fun p => ?_) hg hi
    · change K i (((0 : I) : ℝ) * t, capShrink κ ((0 : I) : ℝ) p) = f i p
      rw [Set.Icc.coe_zero, zero_mul, show capShrink κ 0 p = p from
        Prod.ext rfl (capRadial_zero κ p.2), h0]
    · change K i (((1 : I) : ℝ) * t, capShrink κ ((1 : I) : ℝ) p) = K i (t, capShrink κ 1 p)
      rw [Set.Icc.coe_one, one_mul]
  refine ⟨g, ⟨framed, fun i j hij => Set.disjoint_left.2 ?_⟩, fun _ _ => rfl⟩
  rintro x ⟨p, rfl⟩ ⟨q, e⟩
  exact hij (hinj j i _ _ (small q) (small p) e).1.symm

omit [T2Space Y] [RelCWComplex.Finite (univ : Set Y)] in
theorem exists_shrinking_tubeSystem
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) {ι : Type} [Finite ι]
    (K : ι → TubeTrack U P.map k) (hK : IsTubeTrack K) (f : ι → FramedTube U P.map k)
    (hf : P.IsTubeSystem f) (h0 : ∀ i p, K i (0, p) = f i p) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (hfree : t ∉ crossingTimes K) :
    ∃ g : ι → FramedTube U P.map k, P.IsTubeSystem g ∧ IsShrinking K g t := by
  obtain ⟨κ, κ0, h⟩ := exists_isTubeSystem_capShrink P K hK f hf h0 t ht hfree
  obtain ⟨g, hg, he⟩ := h κ ⟨κ0, le_rfl⟩
  refine ⟨g, hg, fun i =>
    ⟨fun b => κ * (√(1 + ‖b‖ ^ 2))⁻¹, ?_, fun b => ?_, fun a b => ?_⟩⟩
  · exact continuous_const.mul (((continuous_const.add (continuous_norm.pow 2)).sqrt).inv₀
      fun b => (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + ‖b‖ ^ 2 by positivity)).ne')
  · exact mul_pos κ0 (inv_pos.2 (Real.sqrt_pos.2 (show (0 : ℝ) < 1 + ‖b‖ ^ 2 by positivity)))
  · rw [he]
    have e : capShrink (d := k) (m := k) κ 1 (a, b) = (a, (κ * (√(1 + ‖b‖ ^ 2))⁻¹) • b) := by
      refine Prod.ext rfl ?_
      change capRadial κ 1 b = _
      simp [capRadial]
    rw [e]

end

end Novikov.WallSurgery.Odd
