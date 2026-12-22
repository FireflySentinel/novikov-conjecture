module

public import Novikov.WallSurgery.Tori.Normal.ProjClass
public import Novikov.GaussMapClasses

@[expose] public section

noncomputable section

open Matrix Set Function Topology CategoryTheory Opposite Convexity Novikov.PontryaginDef
open scoped Simplicial Manifold ContDiff

namespace Novikov.WallSurgery.Tori

def blockSplit (d r : ℕ) : (Fin (d+r) → ℝ) →ₗ[ℝ] ((Fin d → ℝ) × (Fin r → ℝ)) :=
  (LinearMap.funLeft ℝ ℝ (Fin.castAdd r)).prod (LinearMap.funLeft ℝ ℝ (Fin.natAdd d))

theorem append_blockSplit {d r : ℕ} (v : Fin (d+r) → ℝ) :
    Fin.append (blockSplit d r v).1 (blockSplit d r v).2 = v :=
  Fin.append_castAdd_natAdd

theorem blockSplit_append {d r : ℕ} (u : Fin d → ℝ) (w : Fin r → ℝ) :
    blockSplit d r (Fin.append u w) = (u, w) :=
  Prod.ext (funext fun i => Fin.append_left u w i) (funext fun i => Fin.append_right u w i)

theorem blockSplit_injective (d r : ℕ) : Injective (blockSplit d r) := fun v w h => by
  rw [← append_blockSplit v, ← append_blockSplit w, h]

def blockPadMap {d : ℕ} (r : ℕ) (g : Matrix (Fin d) (Fin d) ℝ) :
    (Fin (d+r) → ℝ) →ₗ[ℝ] (Fin (d+r) → ℝ) where
  toFun v := Fin.append (g *ᵥ (blockSplit d r v).1) (blockSplit d r v).2
  map_add' x y := by
    funext a
    induction a using Fin.addCases with
    | left i => simp [mulVec_add]
    | right i => simp
  map_smul' c x := by
    funext a
    induction a using Fin.addCases with
    | left i => simp [mulVec_smul]
    | right i => simp

def blockPad {d : ℕ} (r : ℕ) (g : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin (d+r)) (Fin (d+r)) ℝ :=
  LinearMap.toMatrix' (blockPadMap r g)

theorem blockPad_mulVec {d r : ℕ} (g : Matrix (Fin d) (Fin d) ℝ) (v : Fin (d+r) → ℝ) :
    blockPad r g *ᵥ v = Fin.append (g *ᵥ (blockSplit d r v).1) (blockSplit d r v).2 :=
  LinearMap.toMatrix'_mulVec (blockPadMap r g) v

theorem blockSplit_blockPad {d r : ℕ} (g : Matrix (Fin d) (Fin d) ℝ) (v : Fin (d+r) → ℝ) :
    blockSplit d r (blockPad r g *ᵥ v) = (g *ᵥ (blockSplit d r v).1, (blockSplit d r v).2) := by
  rw [blockPad_mulVec, blockSplit_append]

theorem blockPad_mul {d r : ℕ} (g h : Matrix (Fin d) (Fin d) ℝ) :
    blockPad r (g * h) = blockPad r g * blockPad r h := by
  refine ext_of_mulVec_single fun i => blockSplit_injective d r ?_
  rw [← mulVec_mulVec, blockSplit_blockPad, blockSplit_blockPad, blockSplit_blockPad,
    mulVec_mulVec]

theorem blockPad_one {d r : ℕ} : blockPad r (1 : Matrix (Fin d) (Fin d) ℝ) = 1 := by
  refine ext_of_mulVec_single fun i => blockSplit_injective d r ?_
  rw [blockSplit_blockPad, one_mulVec, one_mulVec]

theorem blockPad_succ {d r : ℕ} (g : Matrix (Fin d) (Fin d) ℝ) (v : Fin (d+r+1) → ℝ) :
    blockPad (r+1) g *ᵥ v =
      Fin.snoc (α := fun _ => ℝ) (blockPad r g *ᵥ Fin.init v) (v (Fin.last (d+r))) := by
  have e : v = Fin.append (blockSplit d r (Fin.init v)).1
      (Fin.snoc (α := fun _ => ℝ) (blockSplit d r (Fin.init v)).2 (v (Fin.last (d+r)))) := by
    rw [Fin.append_snoc, append_blockSplit]
    exact (Fin.snoc_init_self (α := fun _ => ℝ) v).symm
  conv_lhs => rw [e]
  rw [blockPad_mulVec, blockSplit_append, blockPad_mulVec, ← Fin.append_snoc]

def padSimplex {d : ℕ} {n : SimplexCategory} (r : ℕ) (g : LinearBarSimplex d n) :
    LinearBarSimplex (d+r) n :=
  fun i j => ⟨fun x => blockPad r (g i j x), by
    refine continuous_matrix fun a b => ?_
    have e : (fun x => blockPad r (g i j x) a b) = fun x =>
        Fin.append (g i j x *ᵥ (blockSplit d r (Pi.single b 1)).1)
          (blockSplit d r (Pi.single b 1)).2 a := by
      funext x
      have h := congrFun (blockPad_mulVec (r := r) (g i j x) (Pi.single b 1)) a
      rw [mulVec_single_one] at h
      exact h
    rw [e]
    induction a using Fin.addCases with
    | left a =>
      simp only [Fin.append_left]
      exact (continuous_apply a).comp ((g i j).continuous.matrix_mulVec continuous_const)
    | right a =>
      simp only [Fin.append_right]
      exact continuous_const⟩

theorem isLinearBarSimplex_padSimplex {d : ℕ} {n : SimplexCategory} (r : ℕ)
    {g : LinearBarSimplex d n} (hg : IsLinearBarSimplex g) :
    IsLinearBarSimplex (padSimplex r g) := by
  refine ⟨fun i x => ?_, fun i j k x => ?_⟩
  · change blockPad r (g i i x) = 1
    rw [hg.1, blockPad_one]
  · change blockPad r (g i k x) = blockPad r (g j k x) * blockPad r (g i j x)
    rw [hg.2 i j k x, blockPad_mul]

theorem padSimplex_zero {d : ℕ} {n : SimplexCategory} (g : LinearBarSimplex d n) :
    padSimplex 0 g = g := by
  funext i j
  refine ContinuousMap.ext fun x => ?_
  change blockPad 0 (g i j x) = g i j x
  refine ext_of_mulVec_single fun b => blockSplit_injective d 0 ?_
  rw [blockSplit_blockPad]
  exact Prod.ext rfl (Subsingleton.elim _ _)

theorem stableCochain_padSimplex {d j : ℕ} {c : LinearStableCochain j}
    (hc : IsLinearStableCocycle c) {g : LinearBarSimplex d ⦋j⦌} (hg : IsLinearBarSimplex g) :
    ∀ r, c (d+r) (padSimplex r g) = c d g := by
  intro r
  induction r with
  | zero =>
    rw [padSimplex_zero]
    rfl
  | succ r ih =>
    refine Eq.trans ?_ ih
    exact (hc.1 (d+r) (padSimplex r g) (padSimplex (r+1) g) (isLinearBarSimplex_padSimplex r hg)
      (isLinearBarSimplex_padSimplex (r+1) hg)
      fun i k x v => blockPad_succ _ _).symm

section Frames

variable {d r m : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℝ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M]

omit [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M] in
theorem mfderiv_chart_comp_symm {φ : OpenPartialHomeomorph M (Fin d → ℝ)}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℝ) ∞ M) {x : M} (hx : x ∈ φ.source)
    (v : Fin d → ℝ) :
    mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) φ x
      (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) φ.symm (φ x) v) = v := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have ha : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) φ.symm (φ x) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_target.mem_nhds (φ.map_source hx))).mdifferentiableAt h1
  have hb : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) φ (φ.symm (φ x)) := by
    rw [φ.left_inv hx]
    exact ((contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt
      (φ.open_source.mem_nhds hx)).mdifferentiableAt h1
  have hid : φ ∘ φ.symm =ᶠ[𝓝 (φ x)] id :=
    Filter.eventuallyEq_of_mem (φ.open_target.mem_nhds (φ.map_source hx))
      fun y hy => φ.right_inv hy
  have hc := mfderiv_comp (I' := 𝓘(ℝ, Fin d → ℝ)) (φ x) hb ha
  rw [hid.mfderiv_eq, mfderiv_id] at hc
  have h := DFunLike.congr_fun hc v
  refine Eq.trans ?_ h.symm
  exact congrArg (fun z => mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) φ z
    (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) φ.symm (φ x) v)) (φ.left_inv hx).symm

variable (D : (x : M) →
    (TangentSpace 𝓘(ℝ, Fin d → ℝ) x × (Fin r → ℝ)) →L[ℝ] (Fin m → ℝ))

def tangentFrameMatrix (φ : OpenPartialHomeomorph M (Fin d → ℝ)) (x : M) :
    Matrix (Fin m) (Fin (d+r)) ℝ :=
  LinearMap.toMatrix'
    ((show ((Fin d → ℝ) × (Fin r → ℝ)) →ₗ[ℝ] (Fin m → ℝ) from (D x).toLinearMap).comp
      (((show (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) from
          (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) φ.symm (φ x)).toLinearMap).prodMap
        LinearMap.id).comp (blockSplit d r)))

omit [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M] in
theorem frameMatrix_mulVec (φ : OpenPartialHomeomorph M (Fin d → ℝ)) (x : M)
    (v : Fin (d+r) → ℝ) :
    tangentFrameMatrix D φ x *ᵥ v =
      D x (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) φ.symm (φ x) (blockSplit d r v).1,
        (blockSplit d r v).2) := by
  unfold tangentFrameMatrix
  rw [LinearMap.toMatrix'_mulVec]
  rfl

omit [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M] in
theorem continuousOn_frameMatrix {φ : OpenPartialHomeomorph M (Fin d → ℝ)}
    (value : ∀ (v : Fin d → ℝ) (w : Fin r → ℝ), ContinuousOn
      (fun x => D x (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) φ.symm (φ x) v, w)) φ.source) :
    ContinuousOn (tangentFrameMatrix D φ) φ.source := by
  refine continuousOn_pi.2 fun a => continuousOn_pi.2 fun i => ?_
  have h := (continuous_apply a).comp_continuousOn
    (value (blockSplit d r (Pi.single i 1)).1 (blockSplit d r (Pi.single i 1)).2)
  refine h.congr fun x _ => ?_
  have e := congrFun (frameMatrix_mulVec D φ x (Pi.single i 1)) a
  rw [mulVec_single_one] at e
  exact e

omit [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M] in
theorem independent_frameMatrix (hi : ∀ x, Injective (D x))
    {φ : OpenPartialHomeomorph M (Fin d → ℝ)}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℝ) ∞ M) {x : M} (hx : x ∈ φ.source) :
    ((tangentFrameMatrix D φ x)ᵀ * tangentFrameMatrix D φ x).det ≠ 0 := by
  refine det_gram_ne_zero _ fun v hv => blockSplit_injective d r ?_
  rw [frameMatrix_mulVec] at hv
  have h := hi x (hv.trans (map_zero (D x)).symm)
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  have z : (blockSplit d r v).1 = 0 := by
    have c := congrArg (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) φ x) h1
    rw [mfderiv_chart_comp_symm hφ hx] at c
    exact c.trans (map_zero _)
  rw [map_zero]
  exact Prod.ext z h2

omit [IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M] in
theorem frameMatrix_transition {n : SimplexCategory} (p : SmoothChartSimplex M d n)
    (i j : Fin (n.len+1)) (x : Weight n) :
    tangentFrameMatrix D (p.charts i) (p.point x) =
      tangentFrameMatrix D (p.charts j) (p.point x) * blockPad r (p.derivative i j x) := by
  have key : ∀ u : Fin d → ℝ,
      mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (p.charts i).symm (p.charts i (p.point x)) u =
        mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (p.charts j).symm (p.charts j (p.point x))
          (p.derivativeMap i j x u) := by
    intro u
    have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
    have hv : (p.charts j ∘ (p.charts i).symm) (p.coordinate i x) = p.charts j (p.point x) := by
      change p.charts j ((p.charts i).symm (p.charts i (p.point x))) = _
      rw [(p.charts i).left_inv (p.point_mem i x)]
    have he : (p.charts i).symm =ᶠ[𝓝 (p.coordinate i x)]
        (p.charts j).symm ∘ (p.charts j ∘ (p.charts i).symm) := by
      filter_upwards [((p.charts i).symm.trans (p.charts j)).open_source.mem_nhds
        (p.coordinate_mem i j x)] with z hz
      rw [OpenPartialHomeomorph.trans_source] at hz
      change (p.charts i).symm z = (p.charts j).symm (p.charts j ((p.charts i).symm z))
      rw [(p.charts j).left_inv hz.2]
    have ha : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (p.charts j).symm
        ((p.charts j ∘ (p.charts i).symm) (p.coordinate i x)) := by
      rw [hv]
      exact ((contMDiffOn_symm_of_mem_maximalAtlas (p.smooth j)).contMDiffAt
        ((p.charts j).open_target.mem_nhds
          ((p.charts j).map_source (p.point_mem j x)))).mdifferentiableAt h1
    have hb : MDifferentiableAt 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ)
        (p.charts j ∘ (p.charts i).symm) (p.coordinate i x) :=
      (p.differentiableAt_transition i j x).mdifferentiableAt
    have hc := mfderiv_comp (I' := 𝓘(ℝ, Fin d → ℝ)) (p.coordinate i x) ha hb
    refine (DFunLike.congr_fun he.mfderiv_eq u).trans ((DFunLike.congr_fun hc u).trans ?_)
    rw [mfderiv_eq_fderiv, hv]
    rfl
  refine ext_of_mulVec_single fun l => ?_
  rw [← mulVec_mulVec, frameMatrix_mulVec, frameMatrix_mulVec, blockSplit_blockPad]
  refine congrArg (D (p.point x)) (Prod.ext ?_ rfl)
  change _ = mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) (p.charts j).symm (p.charts j (p.point x))
    (p.derivative i j x *ᵥ (blockSplit d r (Pi.single l 1)).1)
  rw [p.derivative_mulVec]
  exact key _

end Frames

theorem isSmoothTangentPullback_of_isFrameClass {d r m j : ℕ} (M : ClosedOrientedManifold.{0} d)
    (hM : IsSmoothAtlas M)
    (D : letI := M.charts
      (x : M.space) → (TangentSpace 𝓘(ℝ, Fin d → ℝ) x × (Fin r → ℝ)) →L[ℝ] (Fin m → ℝ))
    (hD : letI := M.charts
      ∀ φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℝ) ∞ M.space,
        ∀ (v : Fin d → ℝ) (w : Fin r → ℝ), ContinuousOn
          (fun x => D x (mfderiv 𝓘(ℝ, Fin d → ℝ) 𝓘(ℝ, Fin d → ℝ) φ.symm (φ x) v, w)) φ.source)
    (hi : ∀ x, Injective (D x)) (π : M.space → Matrix (Fin m) (Fin m) ℝ)
    (hπ : IsProjField (d+r) π) (hπD : ∀ x v, π x *ᵥ D x v = D x v)
    {c : LinearStableCochain (j+1)} (hc : IsLinearStableCocycle c)
    {a : rationalCohomology M.space (j+1)} (ha : IsFrameClass (d := d+r) π c a) :
    IsSmoothTangentPullback M j c a := by
  let := M.charts
  have : IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ M.space := hM
  have := M.hausdorff
  have := M.compact
  have := M.secondCountable
  have : TopologicalSpace.MetrizableSpace M.space := by
    have : LocallyCompactSpace M.space := ChartedSpace.locallyCompactSpace (Fin d → ℝ) M.space
    exact TopologicalSpace.metrizableSpace_of_t3_secondCountable M.space
  obtain ⟨S⟩ := exists_smoothChartCover M.space d
  have h (y : M.space) : ∃ z, y ∈ S.U z := mem_iUnion.mp (S.covers (mem_univ y))
  choose p hp using h
  let C : TangentChartCover M :=
    ⟨fun y => S.U (p y), fun _ => S.open_U _, fun y _ => mem_iUnion.mpr ⟨y, hp y⟩, S.charts,
      fun x y hx => S.chart_contains x (p y) hx⟩
  have hC : ∀ x, IsSmoothChart M (C.charts x) := S.smooth
  let chart {n : SimplexCategory} (s : C.small.obj (op n)) : SmoothChartSimplex M.space d n :=
    { simplex := s.val
      charts := (C.chartSimplex s).charts
      smooth := fun _ => hC _
      image_mem := (C.chartSimplex s).image_mem }
  have chart_natural : ∀ {n l : SimplexCategory} (f : l ⟶ n) (s : C.small.obj (op n)),
      chart ((C.small : SSet.{0}).map f.op s) = (chart s).restrict f := fun f s =>
    SmoothChartSimplex.extensionality _ _ rfl
      (congrArg TangentChartSimplex.charts (C.chartSimplex_natural f s))
  have cont : ∀ {n : SimplexCategory} (s : C.small.obj (op n)) (i : Fin (n.len+1)),
      Continuous fun x => tangentFrameMatrix D ((chart s).charts i) ((chart s).point x) := fun s i =>
    (continuousOn_frameMatrix D (hD _ ((chart s).smooth i))).comp_continuous
      (chart s).continuous_point ((chart s).image_mem i)
  have ind : ∀ {n : SimplexCategory} (s : C.small.obj (op n)) (i : Fin (n.len+1)) (x : Weight n),
      ((tangentFrameMatrix D ((chart s).charts i) ((chart s).point x))ᵀ *
        tangentFrameMatrix D ((chart s).charts i) ((chart s).point x)).det ≠ 0 := fun s i x =>
    independent_frameMatrix D hi ((chart s).smooth i) ((chart s).image_mem i x)
  have proj : ∀ {n : SimplexCategory} (s : C.small.obj (op n)) (i : Fin (n.len+1)) (x : Weight n),
      tangentFrameMatrix D ((chart s).charts i) ((chart s).point x) *
          leftInverse (tangentFrameMatrix D ((chart s).charts i) ((chart s).point x)) =
        π ((chart s).point x) := by
    intro n s i x
    refine mul_leftInverse_eq_of_trace (ind s i x) (hπ.symm _) (hπ.idem _) (hπ.trace _) ?_
    refine ext_of_mulVec_single fun l => ?_
    rw [← mulVec_mulVec, frameMatrix_mulVec]
    exact hπD _ _
  let φ : (C.small : SSet.{0}) ⟶ frameNerve m (d+r) :=
    { app := fun n => TypeCat.ofHom fun s =>
        ({ frame := fun i => ⟨fun x => tangentFrameMatrix D ((chart s).charts i) ((chart s).point x),
              cont s i⟩
           independent := ind s
           spans := fun i k x => (proj s i x).trans (proj s k x).symm } :
          FrameSimplex m (d+r) n.unop)
      naturality := fun n l f => by
        apply ConcreteCategory.hom_ext
        intro s
        apply FrameSimplex.extensionality
        funext i
        ext1 x
        have e : chart (n := l.unop) ((C.small : SSet.{0}).map f s) = (chart s).restrict f.unop :=
          chart_natural f.unop s
        change tangentFrameMatrix D ((chart (n := l.unop) ((C.small : SSet.{0}).map f s)).charts i)
            ((chart (n := l.unop) ((C.small : SSet.{0}).map f s)).point x) =
          tangentFrameMatrix D ((chart s).charts (f.unop i)) ((chart s).point (weightMap f.unop x))
        rw [e, SmoothChartSimplex.point_restrict]
        rfl }
  have cocycle : ∀ s : C.small.obj (op ⦋j+1⦌),
      (show FrameSimplex m (d+r) ⦋j+1⦌ from φ.app (op ⦋j+1⦌) s).cocycle =
        padSimplex r (chart s).derivative := by
    intro s
    funext i k
    ext1 x
    change leftInverse (tangentFrameMatrix D ((chart s).charts k) ((chart s).point x)) *
        tangentFrameMatrix D ((chart s).charts i) ((chart s).point x) =
      blockPad r ((chart s).derivative i k x)
    rw [frameMatrix_transition D (chart s) i k x, ← Matrix.mul_assoc,
      leftInverse_mul (ind s k x), Matrix.one_mul]
  obtain ⟨b, hb⟩ := rationalCohomologyClass_surjective M.space (j+1) a
  refine ⟨b, hb, C, hC, ?_⟩
  let θ := simplicialFreeCohomologyClass (frameCochain (q := m) (d := d+r) c)
  have h1 : (C.homologyIso (j+1)).toLinearEquiv.dualMap a = simplicialClassPullback φ (j+1) θ := by
    have h2 : (C.homologyIso (j+1)).toLinearEquiv.dualMap a =
        simplicialClassPullback C.small.ι (j+1) (Novikov.Serre.dualClass M.space (j+1) a) := by
      refine LinearMap.ext fun z => ?_
      rw [simplicialClassPullback_apply_homology]
      rfl
    rw [h2]
    exact ha.restrict C.U φ (fun n s i x => proj (n := n.unop) s i x) C.open_U C.covers
  have h2 : simplicialFreeCohomologyClass (cochainPullback C.small.ι
      (simplicialCochainValues (TopCat.toSSet.obj M.space) (j+1) b.1)) =
      simplicialFreeCohomologyClass (cochainPullback φ (frameCochain c)) := by
    rw [C.cocycleClass_pullback, hb, h1]
    exact simplicialClassPullback_classes φ _ (frameCochain_closed hc)
  obtain ⟨corr, hcorr⟩ := exists_coboundary_of_equal_simplicialClass _ _
    (cochainPullback_cocycle C.small.ι _ (rationalCocycle_values_closed M.space (j+1) b))
    (cochainPullback_cocycle φ _ (frameCochain_closed hc)) h2
  refine ⟨corr, fun s g _ htan => ?_⟩
  have e : g = (chart s).derivative := by
    funext i l
    ext1 x
    refine ext_of_mulVec_single fun a => ?_
    rw [(chart s).derivative_mulVec]
    exact htan i l x _
  have h3 := congrFun hcorr s
  change simplicialCochainValues (TopCat.toSSet.obj M.space) (j+1) b.1 s.val -
    c (d+r) (show FrameSimplex m (d+r) ⦋j+1⦌ from φ.app (op ⦋j+1⦌) s).cocycle = _ at h3
  rw [cocycle s, stableCochain_padSimplex hc (chart s).isLinearBarSimplex_derivative, ← e] at h3
  exact h3.trans (by rfl)

end Novikov.WallSurgery.Tori
