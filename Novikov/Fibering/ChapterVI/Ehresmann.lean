module

public import Novikov.Fibering.Statements
public import Novikov.Fibering.ChapterVI.CutTotal
public import Novikov.Fibering.ChapterVI.Flows
public import Mathlib.Geometry.Manifold.PartitionOfUnity

@[expose] public section

noncomputable section

open Set Function Topology Filter TopologicalSpace
open Novikov.SmoothCobordism Novikov.HomotopySphere Novikov.Fibering.ChapterII
open scoped Manifold ContDiff

namespace Novikov.Fibering.ChapterVI

universe u

variable {k : ℕ} {M : CompactManifold.{u} (manifoldModel (k + 2))}
  {B : CompactManifold.{u} (closedModel (k + 1))} {β : BoundaryParametrization B M}
  {g : C(M, Circle)}

theorem contMDiff_into_opens {E H E' H' N P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace P] [ChartedSpace H' P] {U : Opens P}
    {h : N → U} (hh : ContMDiff I J ∞ fun x => (h x).1) : ContMDiff I J ∞ h := fun x => by
  have hx := hh x
  rw [contMDiffAt_iff] at hx ⊢
  exact ⟨IsInducing.subtypeVal.continuousAt_iff.2 hx.1, hx.2⟩

section Fibre

variable (hg : RegularAtOne β g)

theorem contMDiff_fibre_val :
    ContMDiff (manifoldModel (k + 1)) (manifoldModel (k + 2)) ∞
      (fun y : fibre hg => (y : {m : M // g m = 1}).1) := by
  intro x
  set m : {m : M // g m = 1} := x with hm
  let I := manifoldModel (k + 1)
  let J := manifoldModel (k + 2)
  set e := adaptedChart hg m with he
  have hsrc : (fibreChart hg m).source ∈ 𝓝 (x : {m : M // g m = 1}) :=
    (fibreChart hg m).open_source.mem_nhds (mem_adaptedChart_source hg m)
  have h1 : ContMDiffOn I 𝓘(ℝ, Fin (k + 1) → ℝ) ∞ (fun y : fibre hg => I (fibreChart hg m y))
      (fibreChart hg m).source :=
    OpenPartialHomeomorph.contMDiffOn_extend (I := I) (M := (fibre hg).carrier)
      (fibreChart_mem_maximalAtlas hg m)
  have h2 : ContMDiffOn I 𝓘(ℝ, Fin (k + 2) → ℝ) ∞
      (fun y : fibre hg => snocZeroL (I (fibreChart hg m y))) (fibreChart hg m).source :=
    contDiff_snocZeroL.contMDiff.comp_contMDiffOn h1
  have h3 : ContMDiffOn 𝓘(ℝ, Fin (k + 2) → ℝ) J ∞ (e.extend J).symm (e.extend J).target := by
    rw [e.extend_target']
    exact contMDiffOn_extend_symm (adaptedChart_mem hg m)
  have hkey (y : fibre hg) (hy : (y : {m : M // g m = 1}) ∈ (fibreChart hg m).source) :
      snocZeroL (I (fibreChart hg m y)) = e.extend J (y : {m : M // g m = 1}).1 := by
    change Fin.snoc (Fin.init (e (y : {m : M // g m = 1}).1).1) 0 = (e _).1
    exact congrArg Subtype.val (snocZero_initHalf_adaptedChart hg m y hy)
  have h4 : ContMDiffOn I J ∞
      (fun y : fibre hg => (e.extend J).symm (snocZeroL (I (fibreChart hg m y))))
      (fibreChart hg m).source :=
    h3.comp h2 fun y hy => by
      rw [mem_preimage, hkey y hy]
      exact (e.extend J).map_source (by rw [e.extend_source]; exact hy)
  refine (h4.contMDiffAt hsrc).congr_of_eventuallyEq ?_
  filter_upwards [(show (fibreChart hg m).source ∈ 𝓝 x from hsrc)] with y hy
  rw [hkey y hy, (e.extend J).left_inv (by rw [e.extend_source]; exact hy)]

theorem contMDiff_into_fibre {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    {h : N → fibre hg} (hh : ContMDiff I (manifoldModel (k + 2)) ∞
      fun x => (h x : {m : M // g m = 1}).1) :
    ContMDiff I (manifoldModel (k + 1)) ∞ h := by
  intro x
  have hc : Continuous h := continuous_induced_rng.2 hh.continuous
  let J := manifoldModel (k + 2)
  set m : {m : M // g m = 1} := h x with hm
  set e := adaptedChart hg m with he
  refine contMDiffAt_iff_target.2 ⟨hc.continuousAt, ?_⟩
  have h1 : ContMDiffAt I 𝓘(ℝ, Fin (k + 2) → ℝ) ∞
      (fun w => e.extend J (h w : {m : M // g m = 1}).1) x :=
    ((e.contMDiffOn_extend (adaptedChart_mem hg m)).contMDiffAt
      (e.open_source.mem_nhds (mem_adaptedChart_source hg m))).comp x (hh x)
  exact contDiff_initL.contMDiff.contMDiffAt.comp x h1

end Fibre

def rotate (z : Circle) (g : C(M, Circle)) : C(M, Circle) :=
  ⟨fun x => z⁻¹ * g x, continuous_const.mul g.continuous⟩

theorem angle_rotate {X : Type*} (g : X → Circle) (z : Circle) :
    angle (fun x => z⁻¹ * g x) 1 = angle g z := by
  funext y
  simp [angle]

structure Submersive (β : BoundaryParametrization B M) (g : C(M, Circle)) : Prop where
  smooth : ContMDiff (manifoldModel (k + 2)) (𝓡 1) ∞ g
  regular : ∀ x, Surjective (mfderiv (manifoldModel (k + 2)) (𝓡 1) g x)
  regular_boundary : ∀ b,
    Surjective (mfderiv (closedModel (k + 1)) (𝓡 1) (g ∘ β) b)

theorem surjective_mfderiv_rotate {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N]
    {p : N → Circle} (hp : ContMDiff I (𝓡 1) ∞ p) (z : Circle) (x : N)
    (h : Surjective (mfderiv I (𝓡 1) p x)) :
    Surjective (mfderiv I (𝓡 1) (fun y => z⁻¹ * p y) x) := by
  have hr : ContMDiff I (𝓡 1) ∞ fun y => z⁻¹ * p y :=
    (contMDiff_mul_left (I := 𝓡 1) (G := Circle) (a := z⁻¹)).comp hp
  have hθ : MDifferentiableAt I 𝓘(ℝ) (angle p (p x)) x :=
    ((contMDiffOn_angle hp (p x)).contMDiffAt
      ((isOpen_angleDomain hp.continuous _).mem_nhds (mem_angleDomain p x))
        ).mdifferentiableAt (by simp)
  have h0 := (surjective_mfderiv_iff_of_eventuallyEq_exp (g := p) (z := p x)
    (hp.mdifferentiableAt (by simp)) hθ
    (Eventually.of_forall fun y => eq_mul_exp_angle p (p x) y)).1 h
  exact (surjective_mfderiv_iff_of_eventuallyEq_exp (g := fun y => z⁻¹ * p y) (z := z⁻¹ * p x)
    (hr.mdifferentiableAt (by simp)) hθ (Eventually.of_forall fun y => by
      change z⁻¹ * p y = z⁻¹ * p x * Circle.exp (angle p (p x) y)
      rw [mul_assoc, ← eq_mul_exp_angle p (p x) y])).2 h0

theorem Submersive.rotate (hg : Submersive β g) (z : Circle) : RegularAtOne β (rotate z g) where
  smooth := (contMDiff_mul_left (I := 𝓡 1) (G := Circle) (a := z⁻¹)).comp hg.smooth
  regular x _ := surjective_mfderiv_rotate hg.smooth z x (hg.regular x)
  regular_boundary b _ := surjective_mfderiv_rotate
    (hg.smooth.comp β.isSmoothEmbedding.contMDiff) z b (hg.regular_boundary b)

def IsSubmersiveAt (β : BoundaryParametrization B M) (g : C(M, Circle)) (x : M) : Prop :=
  Surjective (mfderiv (manifoldModel (k + 2)) (𝓡 1) g x) ∧
    ∀ b, β b = x → Surjective (mfderiv (closedModel (k + 1)) (𝓡 1) (g ∘ β) b)

theorem mfderiv_angle_eq (hsm : ContMDiff (manifoldModel (k + 2)) (𝓡 1) ∞ g) {z : Circle}
    {y : M}
    (hy : y ∈ angleDomain g z) :
    mfderiv (manifoldModel (k + 2)) 𝓘(ℝ) (angle g z) y =
      mfderiv (manifoldModel (k + 2)) 𝓘(ℝ) (angle g (g y)) y := by
  let J := manifoldModel (k + 2)
  have h1 : ∀ᶠ w in 𝓝 y, w ∈ angleDomain g z ∧ w ∈ angleDomain g (g y) :=
    inter_mem ((isOpen_angleDomain g.continuous z).mem_nhds hy)
      ((isOpen_angleDomain g.continuous (g y)).mem_nhds (mem_angleDomain g y))
  have hd (z' : Circle) (hz' : y ∈ angleDomain g z') :
      MDifferentiableAt J 𝓘(ℝ) (angle g z') y :=
    ((contMDiffOn_angle hsm z').contMDiffAt
      ((isOpen_angleDomain g.continuous z').mem_nhds hz')).mdifferentiableAt (by simp)
  have h2 : angle g z =ᶠ[𝓝 y] fun w => angle g (g y) w + angle g z y := by
    have h3 : ∀ᶠ w in 𝓝 y, |angle g (g y) w + angle g z y| < Real.pi ∧
        angle g z w - (angle g (g y) w + angle g z y) ∈ Ioo (-Real.pi) Real.pi := by
      have hc1 : ContinuousAt (angle g (g y)) y := (hd _ (mem_angleDomain g y)).continuousAt
      have hc2 : ContinuousAt (angle g z) y := (hd _ hy).continuousAt
      have h0 : angle g (g y) y = 0 := by
        rw [angle, inv_mul_cancel, Circle.coe_one, Complex.arg_one]
      have hpi : |angle g z y| < Real.pi :=
        abs_lt.2 ⟨Complex.neg_pi_lt_arg _,
          lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hy)⟩
      refine Filter.Eventually.and ?_ ?_
      · have : ContinuousAt (fun w => |angle g (g y) w + angle g z y|) y :=
          (hc1.add continuousAt_const).abs
        refine this.eventually (gt_mem_nhds ?_)
        change |angle g (g y) y + angle g z y| < Real.pi
        rwa [h0, zero_add]
      · have : ContinuousAt (fun w => angle g z w - (angle g (g y) w + angle g z y)) y :=
          hc2.sub (hc1.add continuousAt_const)
        refine this.eventually (Ioo_mem_nhds ?_ ?_)
        · simp only [h0, zero_add, sub_self]
          exact neg_neg_of_pos Real.pi_pos
        · simp only [h0, zero_add, sub_self]
          exact Real.pi_pos
    filter_upwards [h3] with w hw
    have he : Circle.exp (angle g z w) = Circle.exp (angle g (g y) w + angle g z y) := by
      refine mul_left_cancel (a := z) ?_
      rw [← eq_mul_exp_angle g z w, add_comm (angle g (g y) w), Circle.exp_add, ← mul_assoc,
        ← eq_mul_exp_angle g z y, ← eq_mul_exp_angle g (g y) w]
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 he
    have h4 : n = 0 := by
      have h5 := hw.2
      rw [hn, add_sub_cancel_left] at h5
      have hpi := Real.pi_pos
      have h6 : -1 < (n : ℝ) := by
        by_contra hcon
        have := mul_le_mul_of_nonneg_right (not_lt.1 hcon)
          (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
        linarith [h5.1]
      have h7 : (n : ℝ) < 1 := by
        by_contra hcon
        have := mul_le_mul_of_nonneg_right (not_lt.1 hcon)
          (show (0 : ℝ) ≤ 2 * Real.pi by positivity)
        linarith [h5.2]
      have h8 : -1 < n := by exact_mod_cast h6
      have h9 : n < 1 := by exact_mod_cast h7
      omega
    rw [hn, h4, Int.cast_zero, zero_mul, add_zero]
  rw [h2.mfderiv_eq]
  have hT : HasFDerivAt (fun a : ℝ => a + angle g z y) (ContinuousLinearMap.id ℝ ℝ)
      (angle g (g y) y) := (hasFDerivAt_id _).add_const _
  have h4 := hT.hasMFDerivAt.comp y (hd _ (mem_angleDomain g y)).hasMFDerivAt
  exact h4.mfderiv.trans (ContinuousLinearMap.id_comp _)

theorem fderivWithin_coord_zero {e₁ e₂ : OpenPartialHomeomorph M (ManifoldHalfSpace (k + 2))}
    (h₁ : e₁ ∈ IsManifold.maximalAtlas (manifoldModel (k + 2)) ∞ M)
    (h₂ : e₂ ∈ IsManifold.maximalAtlas (manifoldModel (k + 2)) ∞ M) {y : M}
    (hy₁ : y ∈ e₁.source) (hy₂ : y ∈ e₂.source)
    (hb : ∀ w ∈ e₁.source ∩ e₂.source, (e₁ w).1 0 = 0 → (e₂ w).1 0 = 0)
    (h0 : (e₁ y).1 0 = 0) {v : Fin (k + 2) → ℝ} (hv : v 0 = 0) :
    fderivWithin ℝ (e₂.extend (manifoldModel (k + 2)) ∘ (e₁.extend (manifoldModel (k + 2))).symm)
      (range (manifoldModel (k + 2))) (e₁.extend (manifoldModel (k + 2)) y) v 0 = 0 := by
  let J := manifoldModel (k + 2)
  set a := e₁.extend J y with ha
  set T := e₂.extend J ∘ (e₁.extend J).symm with hT
  have har : a ∈ range J := ⟨e₁ y, rfl⟩
  have hsymm : (e₁.extend J).symm a = y :=
    (e₁.extend J).left_inv (by rw [e₁.extend_source]; exact hy₁)
  have hγr (s : ℝ) : a + s • v ∈ range J := by
    refine (mem_range_manifoldModel _).2 (le_of_eq ?_)
    change 0 = (e₁ y).1 0 + s * v 0
    rw [h0, hv, mul_zero, add_zero]
  have hTd : DifferentiableWithinAt ℝ T (range J) a := by
    have h := ModelWithCorners.contDiffOn_extendCoordChange (I := J) (n := ∞) h₁ h₂
    have hmem : a ∈ (J.extendCoordChange e₁ e₂).source := by
      rw [ModelWithCorners.extendCoordChange, PartialEquiv.trans_source, PartialEquiv.symm_source]
      refine ⟨(e₁.extend J).map_source (by rw [e₁.extend_source]; exact hy₁), ?_⟩
      change (e₁.extend J).symm a ∈ (e₂.extend J).source
      rw [hsymm, e₂.extend_source]
      exact hy₂
    exact ((h a hmem).differentiableWithinAt (by simp)).mono_of_mem_nhdsWithin
      (ModelWithCorners.extendCoordChange_source_mem_nhdsWithin hmem)
  have hline : HasDerivAt (fun s : ℝ => a + s • v) v 0 := by
    have h := ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add a
    simpa using h
  have hF : HasFDerivWithinAt T (fderivWithin ℝ T (range J) a) (range J) (a + (0 : ℝ) • v) := by
    rw [zero_smul, add_zero]
    exact hTd.hasFDerivWithinAt
  have hc := hF.comp_hasDerivAt (0 : ℝ) hline (Eventually.of_forall hγr)
  have hc0 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 2) => ℝ)
    0).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
  have hz : (fun s : ℝ => T (a + s • v) 0) =ᶠ[𝓝 0] fun _ => 0 := by
    have hcont : ContinuousAt (fun s : ℝ => (e₁.extend J).symm (a + s • v)) 0 := by
      have h1 : ContinuousWithinAt (e₁.extend J).symm (range J) a :=
        (e₁.continuousAt_extend_symm' (I := J)
          ((e₁.extend J).map_source (by rw [e₁.extend_source]; exact hy₁))).continuousWithinAt
      have h2 : Tendsto (fun s : ℝ => a + s • v) (𝓝 0) (𝓝[range J] a) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hγr⟩
        have h3 := hline.continuousAt.tendsto
        rwa [zero_smul, add_zero] at h3
      have h4 := h1.tendsto.comp h2
      change Tendsto _ (𝓝 0) (𝓝 ((e₁.extend J).symm (a + (0 : ℝ) • v)))
      rwa [zero_smul, add_zero]
    have htarget : ∀ᶠ s : ℝ in 𝓝 0, a + s • v ∈ (e₁.extend J).target := by
      have h1 : ∀ᶠ w in 𝓝[range J] a, w ∈ (e₁.extend J).target :=
        e₁.extend_target_mem_nhdsWithin hy₁
      have h2 : Tendsto (fun s : ℝ => a + s • v) (𝓝 0) (𝓝[range J] a) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hγr⟩
        have h3 := hline.continuousAt.tendsto
        rwa [zero_smul, add_zero] at h3
      exact h2.eventually h1
    have hsrc : ∀ᶠ s : ℝ in 𝓝 0, (e₁.extend J).symm (a + s • v) ∈ e₁.source ∩ e₂.source := by
      refine hcont.preimage_mem_nhds ((e₁.open_source.inter e₂.open_source).mem_nhds ?_)
      rw [zero_smul, add_zero, hsymm]
      exact ⟨hy₁, hy₂⟩
    filter_upwards [hsrc, htarget] with s hs ht
    refine hb _ hs ?_
    change e₁.extend J ((e₁.extend J).symm (a + s • v)) 0 = 0
    rw [(e₁.extend J).right_inv ht]
    change (e₁ y).1 0 + s * v 0 = 0
    rw [h0, hv, mul_zero, add_zero]
  exact hc0.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hz)

theorem exists_vectorField (hsm : ContMDiff (manifoldModel (k + 2)) (𝓡 1) ∞ g) (S : Set M)
    (hS : ∀ x, IsSubmersiveAt β g x ∨
      ∃ U ∈ 𝓝 x, ∀ y ∈ U, y ∉ S ∧ y ∉ (manifoldModel (k + 2)).boundary M) :
    ∃ v : Π x : M, TangentSpace (manifoldModel (k + 2)) x,
      ContMDiff (manifoldModel (k + 2)) (manifoldModel (k + 2)).tangent ∞
          (fun x => (⟨x, v x⟩ : TangentBundle (manifoldModel (k + 2)) M)) ∧
        (∀ y ∈ S,
          mfderiv (manifoldModel (k + 2)) 𝓘(ℝ) (angle g (g y)) y (v y) = (1 : ℝ)) ∧
          ∀ y ∈ (manifoldModel (k + 2)).boundary M, (v y : Fin (k + 2) → ℝ) 0 = 0 := by
  let J := manifoldModel (k + 2)
  let t : Π x : M, Set (TangentSpace J x) := fun y =>
    {w | (y ∈ S → mfderiv J 𝓘(ℝ) (angle g (g y)) y w = (1 : ℝ)) ∧
      (y ∈ J.boundary M → (w : Fin (k + 2) → ℝ) 0 = 0)}
  have ht (y : M) : Convex ℝ (t y) := by
    intro w₁ h₁ w₂ h₂ a b ha hb hab
    refine ⟨fun hyS => ?_, fun hy => ?_⟩
    · have e1 : mfderiv J 𝓘(ℝ) (angle g (g y)) y (a • w₁ + b • w₂) =
          a • mfderiv J 𝓘(ℝ) (angle g (g y)) y w₁ +
            b • mfderiv J 𝓘(ℝ) (angle g (g y)) y w₂ := by
        rw [map_add, map_smul, map_smul]
      rw [e1, h₁.1 hyS, h₂.1 hyS]
      change a * 1 + b * 1 = (1 : ℝ)
      rw [mul_one, mul_one, hab]
    · change a * (w₁ : Fin (k + 2) → ℝ) 0 + b * (w₂ : Fin (k + 2) → ℝ) 0 = 0
      rw [h₁.2 hy, h₂.2 hy, mul_zero, mul_zero, add_zero]
  have hloc (x₀ : M) : ∃ U ∈ 𝓝 x₀, ∃ s : (x : M) → TangentSpace J x,
      ContMDiffOn J J.tangent ∞ (fun x => (⟨x, s x⟩ : TangentBundle J M)) U ∧
        ∀ y ∈ U, s y ∈ t y := by
    rcases hS x₀ with hx₀ | ⟨V, hV, hV'⟩
    swap
    · refine ⟨V, hV, fun _ => 0, ?_, fun y hy => ⟨fun h => ((hV' y hy).1 h).elim,
        fun h => ((hV' y hy).2 h).elim⟩⟩
      exact (Bundle.contMDiff_zeroSection ℝ (TangentSpace J : M → Type _)).contMDiffOn
    set z := g x₀ with hz
    have h1 : rotate z g x₀ = 1 := by
      change z⁻¹ * g x₀ = 1
      rw [hz, inv_mul_cancel]
    have hrs : ContMDiff J (𝓡 1) ∞ (rotate z g) :=
      (contMDiff_mul_left (I := 𝓡 1) (G := Circle) (a := z⁻¹)).comp hsm
    obtain ⟨e, hem, hxe, heD, hlasteq, hbd⟩ := exists_adapted_chart (β := β) hrs x₀ h1
      (surjective_mfderiv_rotate hsm z x₀ hx₀.1) (fun b hb =>
        surjective_mfderiv_rotate (hsm.comp β.isSmoothEmbedding.contMDiff) z b (hx₀.2 b hb))
    set f := chartAt (ManifoldHalfSpace (k + 2)) x₀ with hf
    have hfm : f ∈ IsManifold.maximalAtlas J ∞ M := IsManifold.chart_mem_maximalAtlas x₀
    set U := e.source ∩ f.source with hU
    have hUo : IsOpen U := e.open_source.inter f.open_source
    have hxU : x₀ ∈ U := ⟨hxe, mem_chart_source _ _⟩
    set last : Fin (k + 2) → ℝ := Pi.single (Fin.last (k + 1)) 1 with hlast
    set s : (x : M) → TangentSpace J x := fun y =>
      (mfderivWithin 𝓘(ℝ, Fin (k + 2) → ℝ) J (e.extend J).symm (range J) (e.extend J y) last :
        Fin (k + 2) → ℝ) with hs
    have hsym (y : M) (hy : y ∈ e.source) : (e.extend J).symm (e.extend J y) = y :=
      (e.extend J).left_inv (by rw [e.extend_source]; exact hy)
    have hsymd (y : M) (hy : y ∈ e.source) : MDifferentiableWithinAt 𝓘(ℝ, Fin (k + 2) → ℝ) J
        (e.extend J).symm (range J) (e.extend J y) := by
      have h2 : ContMDiffOn 𝓘(ℝ, Fin (k + 2) → ℝ) J ∞ (e.extend J).symm (e.extend J).target := by
        rw [e.extend_target']
        exact contMDiffOn_extend_symm hem
      have h3 : e.extend J y ∈ (e.extend J).target :=
        (e.extend J).map_source (by rw [e.extend_source]; exact hy)
      exact ((h2 _ h3).mono_of_mem_nhdsWithin
        (e.extend_target_mem_nhdsWithin hy)).mdifferentiableWithinAt (by simp)
    refine ⟨U, hUo.mem_nhds hxU, s, ?_, fun y hy => ⟨fun _ => ?_, fun hyb => ?_⟩⟩
    · intro y hy
      refine (((trivializationAt (Fin (k + 2) → ℝ) (TangentSpace J) x₀).contMDiffAt_section_iff
        (IB := J) (s := s)
        (by rw [TangentBundle.trivializationAt_baseSet]; exact hy.2)).2 ?_).contMDiffWithinAt
      set T := J.extendCoordChange e f with hT
      have hTs : ContDiffOn ℝ ∞ T T.source :=
        ModelWithCorners.contDiffOn_extendCoordChange hem hfm
      have hTsrc (w : M) (hw : w ∈ U) : e.extend J w ∈ T.source := by
        rw [hT, ModelWithCorners.extendCoordChange, PartialEquiv.trans_source,
          PartialEquiv.symm_source]
        refine ⟨(e.extend J).map_source (by rw [e.extend_source]; exact hw.1), ?_⟩
        change (e.extend J).symm (e.extend J w) ∈ (f.extend J).source
        rw [hsym w hw.1, f.extend_source]
        exact hw.2
      have hu : UniqueDiffOn ℝ T.source :=
        ModelWithCorners.uniqueDiffOn_extendCoordChange_source
      have hD : ContDiffOn ℝ ∞ (fun a => fderivWithin ℝ T T.source a last) T.source :=
        (hTs.fderivWithin hu (by simp)).clm_apply contDiffOn_const
      have hcomp : ContMDiffOn J 𝓘(ℝ, Fin (k + 2) → ℝ) ∞
          (fun w => fderivWithin ℝ T T.source (e.extend J w) last) U :=
        hD.contMDiffOn.comp ((e.contMDiffOn_extend hem).mono inter_subset_left) hTsrc
      refine (hcomp.contMDiffAt (hUo.mem_nhds hy)).congr_of_eventuallyEq ?_
      filter_upwards [hUo.mem_nhds hy] with w hw
      have hwf : w ∈ (chartAt (ManifoldHalfSpace (k + 2)) x₀).source := hw.2
      change (trivializationAt (Fin (k + 2) → ℝ) (TangentSpace J) x₀ ⟨w, s w⟩).2 = _
      have hmemb : w ∈ (trivializationAt (Fin (k + 2) → ℝ) (TangentSpace J) x₀).baseSet := by
        rw [TangentBundle.trivializationAt_baseSet]
        exact hwf
      have h5 : (trivializationAt (Fin (k + 2) → ℝ) (TangentSpace J) x₀ ⟨w, s w⟩).2 =
          mfderiv J 𝓘(ℝ, Fin (k + 2) → ℝ) (extChartAt J x₀) w (s w) := by
        rw [← TangentBundle.continuousLinearMapAt_trivializationAt hwf]
        exact (congrFun (Bundle.Trivialization.coe_linearMapAt_of_mem (R := ℝ)
          (trivializationAt (Fin (k + 2) → ℝ) (TangentSpace J) x₀) hmemb) (s w)).symm
      have h6 : fderivWithin ℝ T T.source (e.extend J w) =
          fderivWithin ℝ T (range J) (e.extend J w) :=
        (fderivWithin_of_mem_nhdsWithin
          (ModelWithCorners.extendCoordChange_source_mem_nhdsWithin (hTsrc w hw))
          (J.uniqueDiffOn _ ⟨e w, rfl⟩)
          (((hTs _ (hTsrc w hw)).differentiableWithinAt (by simp)))).symm
      let A : (Fin (k + 2) → ℝ) →L[ℝ] (Fin (k + 2) → ℝ) :=
        (mfderiv J 𝓘(ℝ, Fin (k + 2) → ℝ) (extChartAt J x₀) w).comp
          (mfderivWithin 𝓘(ℝ, Fin (k + 2) → ℝ) J (e.extend J).symm (range J) (e.extend J w))
      have h7 : HasMFDerivWithinAt 𝓘(ℝ, Fin (k + 2) → ℝ) 𝓘(ℝ, Fin (k + 2) → ℝ) T (range J)
          (e.extend J w) A := by
        have h8 : HasMFDerivAt J 𝓘(ℝ, Fin (k + 2) → ℝ) (extChartAt J x₀)
            ((e.extend J).symm (e.extend J w))
            (mfderiv J 𝓘(ℝ, Fin (k + 2) → ℝ) (extChartAt J x₀) w) := by
          rw [hsym w hw.1]
          exact (mdifferentiableAt_extChartAt hwf).hasMFDerivAt
        exact h8.comp_hasMFDerivWithinAt _ (hsymd w hw.1).hasMFDerivWithinAt
      have h9 : fderivWithin ℝ T (range J) (e.extend J w) = A :=
        HasFDerivWithinAt.fderivWithin (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h7)
          (J.uniqueDiffOn _ ⟨e w, rfl⟩)
      rw [h5, h6, h9]
      rfl
    · have hy' : y ∈ angleDomain g z := by
        have := heD hy.1
        change ((1 : Circle)⁻¹ * (z⁻¹ * g y) : Circle).1 ∈ Complex.slitPlane at this
        rwa [inv_one, one_mul] at this
      rw [← mfderiv_angle_eq hsm hy']
      have hθ : MDifferentiableAt J 𝓘(ℝ) (angle g z) y :=
        ((contMDiffOn_angle hsm z).contMDiffAt
          ((isOpen_angleDomain g.continuous z).mem_nhds hy')).mdifferentiableAt (by simp)
      let A : (Fin (k + 2) → ℝ) →L[ℝ] ℝ :=
        (mfderiv J 𝓘(ℝ) (angle g z) y).comp
          (mfderivWithin 𝓘(ℝ, Fin (k + 2) → ℝ) J (e.extend J).symm (range J) (e.extend J y))
      have h2 : HasMFDerivWithinAt 𝓘(ℝ, Fin (k + 2) → ℝ) 𝓘(ℝ) (angle g z ∘ (e.extend J).symm)
          (range J) (e.extend J y) A := by
        have h3 : HasMFDerivAt J 𝓘(ℝ) (angle g z) ((e.extend J).symm (e.extend J y))
            (mfderiv J 𝓘(ℝ) (angle g z) y) := by
          rw [hsym y hy.1]
          exact hθ.hasMFDerivAt
        exact h3.comp_hasMFDerivWithinAt _ (hsymd y hy.1).hasMFDerivWithinAt
      have h4 : HasFDerivWithinAt (angle g z ∘ (e.extend J).symm)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 2) => ℝ)
            (Fin.last (k + 1))) (range J) (e.extend J y) := by
        have h5 : ∀ a ∈ (e.extend J).target, (angle g z ∘ (e.extend J).symm) a =
            a (Fin.last (k + 1)) := by
          intro a ha
          have hw : (e.extend J).symm a ∈ e.source := by
            have := (e.extend J).map_target ha
            rwa [e.extend_source] at this
          have h6 : (e ((e.extend J).symm a)).1 (Fin.last (k + 1)) =
              angle (rotate z g) 1 ((e.extend J).symm a) := hlasteq _ hw
          have h7 : angle (rotate z g) 1 = angle g z := angle_rotate g z
          rw [h7] at h6
          change angle g z ((e.extend J).symm a) = a (Fin.last (k + 1))
          rw [← h6]
          change e.extend J ((e.extend J).symm a) (Fin.last (k + 1)) = _
          rw [(e.extend J).right_inv ha]
        refine ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 2) => ℝ)
          (Fin.last (k + 1))).hasFDerivWithinAt).congr_of_eventuallyEq ?_ (h5 _
            ((e.extend J).map_source (by rw [e.extend_source]; exact hy.1)))
        filter_upwards [e.extend_target_mem_nhdsWithin (I := J) hy.1] with a ha using h5 a ha
      have h8 : A = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 2) => ℝ)
          (Fin.last (k + 1)) :=
        UniqueMDiffWithinAt.eq (J.uniqueDiffOn.uniqueMDiffOn _ ⟨e y, rfl⟩) h2
          (hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 h4)
      have h9 := DFunLike.congr_fun h8 last
      refine h9.trans ?_
      change (Pi.single (Fin.last (k + 1)) 1 : Fin (k + 2) → ℝ) (Fin.last (k + 1)) = 1
      rw [Pi.single_eq_same]
    · set c := chartAt (ManifoldHalfSpace (k + 2)) y with hc
      have hcm : c ∈ IsManifold.maximalAtlas J ∞ M := IsManifold.chart_mem_maximalAtlas y
      have hyc : y ∈ c.source := mem_chart_source _ _
      have h0 : (e y).1 0 = 0 := (hbd y hy.1).1 hyb
      have hlast0 : last 0 = 0 := Pi.single_eq_of_ne (Fin.last_pos.ne) 1
      have h1 := fderivWithin_coord_zero hem hcm hy.1 hyc (fun w hw hw0 => by
        have hwb : w ∈ J.boundary M := (hbd w hw.1).2 hw0
        exact (mem_boundary_iff_coordinate (chart_mem_atlas _ y) hw.2).1 hwb) h0 hlast0
      let A : (Fin (k + 2) → ℝ) →L[ℝ] (Fin (k + 2) → ℝ) :=
        (mfderiv J 𝓘(ℝ, Fin (k + 2) → ℝ) (extChartAt J y) y).comp
          (mfderivWithin 𝓘(ℝ, Fin (k + 2) → ℝ) J (e.extend J).symm (range J) (e.extend J y))
      have h2 : HasMFDerivWithinAt 𝓘(ℝ, Fin (k + 2) → ℝ) 𝓘(ℝ, Fin (k + 2) → ℝ)
          (c.extend J ∘ (e.extend J).symm) (range J) (e.extend J y) A := by
        have h3 : HasMFDerivAt J 𝓘(ℝ, Fin (k + 2) → ℝ) (extChartAt J y)
            ((e.extend J).symm (e.extend J y))
            (mfderiv J 𝓘(ℝ, Fin (k + 2) → ℝ) (extChartAt J y) y) := by
          rw [hsym y hy.1]
          exact (mdifferentiableAt_extChartAt hyc).hasMFDerivAt
        exact h3.comp_hasMFDerivWithinAt _ (hsymd y hy.1).hasMFDerivWithinAt
      have h4 : fderivWithin ℝ (c.extend J ∘ (e.extend J).symm) (range J) (e.extend J y) = A :=
        HasFDerivWithinAt.fderivWithin (hasMFDerivWithinAt_iff_hasFDerivWithinAt.1 h2)
          (J.uniqueDiffOn _ ⟨e y, rfl⟩)
      have h6 : A last 0 = 0 := by
        rw [← h4]
        exact h1
      have h5 : mfderiv J 𝓘(ℝ, Fin (k + 2) → ℝ) (extChartAt J y) y =
          ContinuousLinearMap.id ℝ (TangentSpace J y) := by
        rw [← TangentBundle.continuousLinearMapAt_trivializationAt (mem_chart_source _ y)]
        refine ContinuousLinearMap.ext fun w => ?_
        rw [TangentBundle.continuousLinearMapAt_trivializationAt_eq_core (mem_chart_source _ y)]
        exact (tangentBundleCore J M).coordChange_self (achart _ y) y (mem_chart_source _ y) w
      have h7 : A last = s y := by
        change (mfderiv J 𝓘(ℝ, Fin (k + 2) → ℝ) (extChartAt J y) y) (s y) = s y
        rw [h5]
        rfl
      rw [h7] at h6
      exact h6
  obtain ⟨v, hv⟩ := exists_contMDiffSection_forall_mem_convex_of_local (I := J) (n := (⊤ : ℕ∞))
    (F_fiber := Fin (k + 2) → ℝ) (TangentSpace J) t ht hloc
  exact ⟨v, v.contMDiff, fun y => (hv y).1, fun y hy => (hv y).2 hy⟩

theorem exists_angularFlow (hsm : ContMDiff (manifoldModel (k + 2)) (𝓡 1) ∞ g) {S : Set M}
    (hSo : IsOpen S)
    (hS : ∀ x, IsSubmersiveAt β g x ∨
      ∃ U ∈ 𝓝 x, ∀ y ∈ U, y ∉ S ∧ y ∉ (manifoldModel (k + 2)).boundary M) :
    ∃ Φ : M → ℝ → M, ContMDiff ((manifoldModel (k + 2)).prod 𝓘(ℝ)) (manifoldModel (k + 2)) ∞
        (fun z : M × ℝ => Φ z.1 z.2) ∧
      (∀ x, Φ x 0 = x) ∧ (∀ x s t, Φ (Φ x s) t = Φ x (s + t)) ∧
        (∀ x t, Φ x t ∈ (manifoldModel (k + 2)).boundary M ↔
          x ∈ (manifoldModel (k + 2)).boundary M) ∧
          ∀ x t, (∀ s ∈ uIcc 0 t, Φ x s ∈ S) → g (Φ x t) = g x * Circle.exp t := by
  let J := manifoldModel (k + 2)
  obtain ⟨v, hv, hv1, hvb⟩ := exists_vectorField hsm S hS
  have htan : ∀ p : M, ∀ w ∈ (extChartAt J p).target, w 0 = 0 → chartField v p w 0 = 0 := by
    intro p w hw hw0
    set y := (extChartAt J p).symm w with hy
    have hyp : y ∈ (chartAt (ManifoldHalfSpace (k + 2)) p).source := by
      have := (extChartAt J p).map_target hw
      rwa [extChartAt_source] at this
    set e := chartAt (ManifoldHalfSpace (k + 2)) y with he
    set c := chartAt (ManifoldHalfSpace (k + 2)) p with hc
    have hem : e ∈ IsManifold.maximalAtlas J ∞ M := IsManifold.chart_mem_maximalAtlas y
    have hcm : c ∈ IsManifold.maximalAtlas J ∞ M := IsManifold.chart_mem_maximalAtlas p
    have hye : y ∈ e.source := mem_chart_source _ _
    have hcy : extChartAt J p y = w := (extChartAt J p).right_inv hw
    have hyb : y ∈ J.boundary M := by
      refine (mem_boundary_iff_coordinate (chart_mem_atlas _ p) hyp).2 ?_
      change extChartAt J p y 0 = 0
      rw [hcy, hw0]
    have h0 : (e y).1 0 = 0 := (mem_boundary_iff_coordinate (chart_mem_atlas _ y) hye).1 hyb
    have h1 := fderivWithin_coord_zero hem hcm hye hyp (fun z hz hz0 => by
      have hzb : z ∈ J.boundary M :=
        (mem_boundary_iff_coordinate (chart_mem_atlas _ y) hz.1).2 hz0
      exact (mem_boundary_iff_coordinate (chart_mem_atlas _ p) hz.2).1 hzb) h0 (hvb y hyb)
    have hsym : (e.extend J).symm (e.extend J y) = y :=
      (e.extend J).left_inv (by rw [e.extend_source]; exact hye)
    have h2 : mfderiv J 𝓘(ℝ, Fin (k + 2) → ℝ) (extChartAt J p) y =
        fderivWithin ℝ (c.extend J ∘ (e.extend J).symm) (range J) (e.extend J y) :=
      (mdifferentiableAt_extChartAt hyp).mfderiv
    have h3 : chartField v p w = mfderiv J 𝓘(ℝ, Fin (k + 2) → ℝ) (extChartAt J p) y (v y) := by
      change (trivializationAt (Fin (k + 2) → ℝ) (TangentSpace J) p ⟨y, v y⟩).2 = _
      have hmemb : y ∈ (trivializationAt (Fin (k + 2) → ℝ) (TangentSpace J) p).baseSet := by
        rw [TangentBundle.trivializationAt_baseSet]
        exact hyp
      rw [← TangentBundle.continuousLinearMapAt_trivializationAt hyp]
      exact (congrFun (Bundle.Trivialization.coe_linearMapAt_of_mem (R := ℝ)
        (trivializationAt (Fin (k + 2) → ℝ) (TangentSpace J) p) hmemb) (v y)).symm
    rw [h3, h2]
    exact h1
  obtain ⟨Φ, hΦs, h0, hΦ, hgroup⟩ := exists_globalFlow_of_tangent hv htan
  have hslice (t : ℝ) : ContMDiff J J ∞ fun x => Φ x t :=
    hΦs.comp (contMDiff_id.prodMk contMDiff_const)
  have hbd (x : M) (t : ℝ) : Φ x t ∈ J.boundary M ↔ x ∈ J.boundary M := by
    let D : M ≃ₘ⟮J, J⟯ M :=
      ⟨⟨fun y => Φ y t, fun y => Φ y (-t), fun y => by
        change Φ (Φ y t) (-t) = y
        rw [hgroup, add_neg_cancel, h0], fun y => by
        change Φ (Φ y (-t)) t = y
        rw [hgroup, neg_add_cancel, h0]⟩, hslice t, hslice (-t)⟩
    exact Set.ext_iff.1 (D.preimage_boundary (by simp)) x
  refine ⟨Φ, hΦs, h0, hgroup, hbd, fun x t hx => ?_⟩
  have hcurve : Continuous (Φ x) := hΦs.continuous.comp (continuous_const.prodMk continuous_id)
  have hloc (s₀ : ℝ) (hs₀ : Φ x s₀ ∈ S) :
      ∀ᶠ s in 𝓝 s₀, g (Φ x s) = g (Φ x s₀) * Circle.exp (s - s₀) := by
    set z := g (Φ x s₀) with hz
    have hD : ∀ᶠ s in 𝓝 s₀, Φ x s ∈ angleDomain g z ∩ S :=
      hcurve.continuousAt.preimage_mem_nhds
        (((isOpen_angleDomain g.continuous z).inter hSo).mem_nhds ⟨mem_angleDomain g _, hs₀⟩)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hD
    have hderiv (s : ℝ) (hs : s ∈ Metric.ball s₀ ε) :
        HasDerivAt (fun r => angle g z (Φ x r) - r) 0 s := by
      have hy := (hball s hs).1
      have hθ : MDifferentiableAt J 𝓘(ℝ) (angle g z) (Φ x s) :=
        ((contMDiffOn_angle hsm z).contMDiffAt
          ((isOpen_angleDomain g.continuous z).mem_nhds hy)).mdifferentiableAt (by simp)
      let A : ℝ →L[ℝ] ℝ := (mfderiv J 𝓘(ℝ) (angle g z) (Φ x s)).comp
        ((1 : ℝ →L[ℝ] ℝ).smulRight (v (Φ x s)))
      have h1 : HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (angle g z ∘ Φ x) s A := hθ.hasMFDerivAt.comp s (hΦ x s)
      have h2 : HasDerivAt (angle g z ∘ Φ x) 1 s := by
        have h4 : HasFDerivAt (angle g z ∘ Φ x) A s := hasMFDerivAt_iff_hasFDerivAt.1 h1
        have h3 : HasDerivAt (angle g z ∘ Φ x) (A 1) s := h4.hasDerivAt
        refine h3.congr_deriv ?_
        change mfderiv J 𝓘(ℝ) (angle g z) (Φ x s) ((1 : ℝ) • v (Φ x s)) = (1 : ℝ)
        rw [one_smul, mfderiv_angle_eq hsm hy]
        exact hv1 _ (hball s hs).2
      have h4 := h2.sub (hasDerivAt_id s)
      rwa [sub_self] at h4
    have hconst (s : ℝ) (hs : s ∈ Metric.ball s₀ ε) :
        angle g z (Φ x s) - s = angle g z (Φ x s₀) - s₀ := by
      refine Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball s₀ ε).isPreconnected
        (fun r hr => (hderiv r hr).differentiableAt.differentiableWithinAt)
        (fun r hr => (hderiv r hr).deriv) hs (Metric.mem_ball_self hε)
    filter_upwards [Metric.ball_mem_nhds s₀ hε] with s hs
    have h0' : angle g z (Φ x s₀) = 0 := by
      rw [hz, angle, inv_mul_cancel, Circle.coe_one, Complex.arg_one]
    have h5 := hconst s hs
    rw [h0', zero_sub] at h5
    have h6 : angle g z (Φ x s) = s - s₀ := by linarith
    rw [← h6]
    exact eq_mul_exp_angle g z (Φ x s)
  have : PreconnectedSpace (uIcc (0 : ℝ) t) :=
    Subtype.preconnectedSpace isPreconnected_uIcc
  have hcst : IsLocallyConstant fun s : uIcc (0 : ℝ) t => g (Φ x s.1) * (Circle.exp s.1)⁻¹ := by
    refine (IsLocallyConstant.iff_eventually_eq _).2 fun s₀ => ?_
    have h1 : ∀ᶠ s : uIcc (0 : ℝ) t in 𝓝 s₀,
        g (Φ x s.1) = g (Φ x s₀.1) * Circle.exp (s.1 - s₀.1) :=
      continuous_subtype_val.continuousAt.eventually (hloc s₀.1 (hx _ s₀.2))
    filter_upwards [h1] with s hs
    rw [hs, Circle.exp_sub, mul_assoc, div_eq_mul_inv, mul_comm (Circle.exp s.1), mul_assoc,
      mul_inv_cancel, mul_one]
  have h := hcst.apply_eq_of_preconnectedSpace ⟨t, right_mem_uIcc⟩ ⟨0, left_mem_uIcc⟩
  change g (Φ x t) * (Circle.exp t)⁻¹ = g (Φ x 0) * (Circle.exp 0)⁻¹ at h
  rw [h0, Circle.exp_zero, inv_one, mul_one] at h
  rw [← h, mul_assoc, inv_mul_cancel, mul_one]

theorem isSmoothFiberBundle_of_submersive (hg : Submersive β g) :
    IsSmoothFiberBundle (manifoldModel (k + 2)) (manifoldModel (k + 1)) g := by
  obtain ⟨Φ, hΦs, h0, hgroup, -, hgΦ'⟩ := exists_angularFlow (β := β) hg.smooth isOpen_univ
    fun x => Or.inl ⟨hg.regular x, fun b _ => hg.regular_boundary b⟩
  have hgΦ (x : M) (t : ℝ) : g (Φ x t) = g x * Circle.exp t :=
    hgΦ' x t fun _ _ => mem_univ _
  refine ⟨fun z => ?_⟩
  have hreg := hg.rotate z
  let U : Opens Circle := ⟨angleDomain (id : Circle → Circle) z,
    isOpen_angleDomain continuous_id z⟩
  have hzU : z ∈ U := mem_angleDomain (id : Circle → Circle) z
  have hθU : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ fun u : U => angle (id : Circle → Circle) z u.1 :=
    (contMDiffOn_angle contMDiff_id z).comp_contMDiff contMDiff_subtype_val fun u => u.2
  have hg1 (y : M) : rotate z g y = 1 ↔ g y = z := inv_mul_eq_one.trans eq_comm
  have hf (x : fibre hreg) : g (x : {m : M // rotate z g m = 1}).1 = z :=
    (hg1 _).1 (x : {m : M // rotate z g m = 1}).2
  have hang (u : Circle) : z * Circle.exp (angle (id : Circle → Circle) z u) = u :=
    (eq_mul_exp_angle (id : Circle → Circle) z u).symm
  have hto (p : fibre hreg × U) :
      g (Φ (p.1 : {m : M // rotate z g m = 1}).1 (angle (id : Circle → Circle) z p.2.1)) =
        p.2.1 := by
    rw [hgΦ, hf, hang]
  have hback (y : M) : rotate z g (Φ y (-angle g z y)) = 1 := by
    refine (hg1 _).2 ?_
    rw [hgΦ]
    conv_lhs => arg 1; rw [eq_mul_exp_angle g z y]
    rw [Circle.exp_neg, mul_assoc, mul_inv_cancel, mul_one]
  let P : Opens M := ⟨g ⁻¹' U, U.isOpen.preimage g.continuous⟩
  let toFun : fibre hreg × U → P := fun p =>
    ⟨Φ (p.1 : {m : M // rotate z g m = 1}).1 (angle (id : Circle → Circle) z p.2.1), by
      change g _ ∈ U
      rw [hto p]
      exact p.2.2⟩
  let invFun : P → fibre hreg × U := fun y =>
    (⟨Φ y.1 (-angle g z y.1), hback y.1⟩, ⟨g y.1, y.2⟩)
  have hsame (y : M) (u : Circle) (h : g y = u) :
      angle g z y = angle (id : Circle → Circle) z u := by
    change Complex.arg ((z⁻¹ * g y : Circle) : ℂ) = Complex.arg ((z⁻¹ * u : Circle) : ℂ)
    rw [h]
  have hleft : LeftInverse invFun toFun := by
    intro p
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext (hto p))
    change Φ (Φ (p.1 : {m : M // rotate z g m = 1}).1 (angle (id : Circle → Circle) z p.2.1))
      (-angle g z (Φ (p.1 : {m : M // rotate z g m = 1}).1
        (angle (id : Circle → Circle) z p.2.1))) = (p.1 : {m : M // rotate z g m = 1}).1
    rw [hsame _ _ (hto p), hgroup, add_neg_cancel, h0]
  have hright : RightInverse invFun toFun := by
    intro y
    refine Subtype.ext ?_
    change Φ (Φ y.1 (-angle g z y.1)) (angle (id : Circle → Circle) z (g y.1)) = y.1
    rw [← hsame y.1 _ rfl, hgroup, neg_add_cancel, h0]
  have htos : ContMDiff ((manifoldModel (k + 1)).prod (𝓡 1)) (manifoldModel (k + 2)) ∞ toFun := by
    refine contMDiff_into_opens ?_
    exact hΦs.comp (((contMDiff_fibre_val hreg).comp contMDiff_fst).prodMk
      (hθU.comp contMDiff_snd))
  have hbacks : ContMDiff (manifoldModel (k + 2)) ((manifoldModel (k + 1)).prod (𝓡 1)) ∞
      invFun := by
    have hθP : ContMDiff (manifoldModel (k + 2)) 𝓘(ℝ) ∞ fun y : P => angle g z y.1 :=
      (contMDiffOn_angle hg.smooth z).comp_contMDiff contMDiff_subtype_val fun y => y.2
    refine ContMDiff.prodMk (contMDiff_into_fibre hreg ?_) (contMDiff_into_opens ?_)
    · exact hΦs.comp (contMDiff_subtype_val.prodMk hθP.neg)
    · exact hg.smooth.comp contMDiff_subtype_val
  exact ⟨U, hzU, fibre hreg, ⟨⟨toFun, invFun, hleft, hright⟩, htos, hbacks⟩, hto⟩

end Novikov.Fibering.ChapterVI
