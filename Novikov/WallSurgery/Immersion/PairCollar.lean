module

public import Novikov.WallSurgery.Immersion.DestabilizePair
public import Novikov.SmoothStructure.Collar.Existence
public import Novikov.HomotopySphere.OddSurgery.Finiteness

@[expose] public section

noncomputable section

open Set Function Metric Module Topology Bundle TopologicalSpace Novikov.SmoothCobordism
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery

def halfLine (t : ℝ) : EuclideanHalfSpace 1 :=
  ⟨EuclideanSpace.single 0 (max t 0), by simp⟩

theorem halfLine_val (t : ℝ) : (halfLine t).1 = EuclideanSpace.single 0 (max t 0) := rfl

theorem halfLine_apply {t : ℝ} (ht : 0 ≤ t) : (halfLine t).1 0 = t := by
  change (EuclideanSpace.single (0 : Fin 1) (max t 0) : EuclideanSpace ℝ (Fin 1)) 0 = t
  simp [max_eq_left ht]

theorem halfLine_height (t : EuclideanHalfSpace 1) : halfLine (t.1 0) = t := by
  refine Subtype.ext ?_
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  change (EuclideanSpace.single (0 : Fin 1) (max (t.1 0) 0) : EuclideanSpace ℝ (Fin 1)) 0 = t.1 0
  have h : 0 ≤ t.1 0 := t.2
  simp [max_eq_left h]

theorem continuous_single_one :
    Continuous fun a : ℝ => (EuclideanSpace.single (0 : Fin 1) a : EuclideanSpace ℝ (Fin 1)) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 1 => ℝ)).comp
    (continuous_single (A := fun _ : Fin 1 => ℝ) 0)

theorem continuous_halfLine : Continuous halfLine :=
  (continuous_single_one.comp (continuous_id.max continuous_const)).subtype_mk _

abbrev boundaryOf (m : ℕ) (N : Type*) [TopologicalSpace N]
    [ChartedSpace (ManifoldHalfSpace (m + 1)) N] : Set N :=
  (manifoldModel (m + 1)).boundary N

abbrev collarModel (m : ℕ) := (closedModel m).prod (𝓡∂ 1)

section Collar

variable {m : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (ManifoldHalfSpace (m + 1)) N]
  [IsManifold (manifoldModel (m + 1)) ∞ N]

structure BoundaryCollar (m : ℕ) (N : Type*) [TopologicalSpace N]
    [ChartedSpace (ManifoldHalfSpace (m + 1)) N] [IsManifold (manifoldModel (m + 1)) ∞ N] where
  toFun : (manifoldModel (m + 1)).boundary N × EuclideanHalfSpace 1 → N
  isSmoothOpenEmbedding : IsSmoothOpenEmbedding ((closedModel m).prod (𝓡∂ 1))
    (manifoldModel (m + 1)) toFun
  apply_zero : ∀ x, toFun (x, 0) = x

theorem nonempty_boundaryCollar [T2Space N] [SecondCountableTopology N] :
    Nonempty (BoundaryCollar m N) := by
  have : LocallyCompactSpace (ManifoldHalfSpace (m + 1)) :=
    (manifoldModel (m + 1)).locallyCompactSpace
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace (ManifoldHalfSpace (m + 1)) N
  have : MetrizableSpace N := inferInstance
  obtain ⟨c, hc, h0⟩ := Novikov.Collaring.exists_boundary_collar (n := m) (M := N)
  exact ⟨⟨c, hc, h0⟩⟩

theorem boundary_halfLine_iff (t : EuclideanHalfSpace 1) :
    (𝓡∂ 1).IsBoundaryPoint t ↔ t.1 0 = 0 := by
  have h : (𝓡∂ 1).boundary (EuclideanHalfSpace 1) = {t | t.1 0 = 0} := by
    ext u
    change (𝓡∂ 1).IsBoundaryPoint u ↔ u.1 0 = 0
    rw [ModelWithCorners.isBoundaryPoint_iff]
    change u.1 ∈ frontier (range (𝓡∂ 1)) ↔ _
    rw [frontier_range_modelWithCornersEuclideanHalfSpace]
    exact eq_comm
  exact Set.ext_iff.1 h t

namespace BoundaryCollar

variable (c : BoundaryCollar m N)

theorem injective : Injective c.toFun := c.isSmoothOpenEmbedding.isOpenEmbedding.injective

theorem isOpen_range : IsOpen (range c.toFun) :=
  c.isSmoothOpenEmbedding.isOpenEmbedding.isOpen_range

theorem contMDiff : ContMDiff (collarModel m) (manifoldModel (m + 1)) ∞ c.toFun :=
  c.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff

theorem mem_boundary_iff (y : (boundaryOf m N)) (t : EuclideanHalfSpace 1) :
    c.toFun (y, t) ∈ (boundaryOf m N) ↔ t.1 0 = 0 := by
  have h := (c.isSmoothOpenEmbedding.isLocalDiffeomorph (y, t)).isBoundaryPoint_iff (by simp)
  change (manifoldModel (m + 1)).IsBoundaryPoint (c.toFun (y, t)) ↔ _
  rw [← h]
  have hb : (collarModel m).boundary ((boundaryOf m N) × EuclideanHalfSpace 1) =
      Set.prod univ ((𝓡∂ 1).boundary (EuclideanHalfSpace 1)) :=
    ModelWithCorners.boundary_of_boundaryless_left
  change (y, t) ∈ (collarModel m).boundary ((boundaryOf m N) × EuclideanHalfSpace 1) ↔ _
  rw [hb]
  exact ⟨fun h => (boundary_halfLine_iff t).1 h.2,
    fun h => ⟨mem_univ _, (boundary_halfLine_iff t).2 h⟩⟩

def vec (y : (boundaryOf m N)) (t : ℝ) (u : Fin m → ℝ) (a : ℝ) : TangentBundle (manifoldModel (m + 1)) N :=
  tangentMap (collarModel m) (manifoldModel (m + 1)) c.toFun
    ⟨(y, halfLine t), (u, EuclideanSpace.single 0 a)⟩

theorem vec_proj (y : (boundaryOf m N)) (t : ℝ) (u : Fin m → ℝ) (a : ℝ) :
    (c.vec y t u a).proj = c.toFun (y, halfLine t) := rfl

theorem continuous_vec {Z : Type*} [TopologicalSpace Z] {y : Z → (boundaryOf m N)} {t a : Z → ℝ}
    {u : Z → Fin m → ℝ} (hy : Continuous fun z => (⟨y z, u z⟩ : TangentBundle (closedModel m) (boundaryOf m N)))
    (ht : Continuous t) (ha : Continuous a) :
    Continuous fun z => c.vec (y z) (t z) (u z) (a z) := by
  have h1 : Continuous (equivTangentBundleProd (closedModel m) (boundaryOf m N) (𝓡∂ 1)
      (EuclideanHalfSpace 1)).symm :=
    (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous
  have h2 : Continuous fun z => (tangentBundleModelSpaceHomeomorph (𝓡∂ 1)).symm
      (halfLine (t z), EuclideanSpace.single (0 : Fin 1) (a z)) :=
    (tangentBundleModelSpaceHomeomorph (𝓡∂ 1)).symm.continuous.comp
      ((continuous_halfLine.comp ht).prodMk (continuous_single_one.comp ha))
  exact (c.contMDiff.continuous_tangentMap (by simp)).comp (h1.comp (hy.prodMk h2))

variable [Nonempty (boundaryOf m N)]

instance : Nonempty ((boundaryOf m N) × EuclideanHalfSpace 1) := ⟨(Classical.arbitrary _, halfLine 0)⟩

def back : N → (boundaryOf m N) × EuclideanHalfSpace 1 := Function.invFun c.toFun

theorem back_apply (p : (boundaryOf m N) × EuclideanHalfSpace 1) : c.back (c.toFun p) = p :=
  Function.leftInverse_invFun c.injective p

theorem apply_back {x : N} (hx : x ∈ range c.toFun) : c.toFun (c.back x) = x :=
  Function.invFun_eq hx

theorem contMDiffOn_back : ContMDiffOn (manifoldModel (m + 1)) (collarModel m) ∞ c.back (range c.toFun) := by
  rintro _ ⟨p, rfl⟩
  have h := c.isSmoothOpenEmbedding.isLocalDiffeomorph p
  refine (h.contMDiffAt_localInverse.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [h.localInverse_eventuallyEq_right] with x hx
  change c.toFun (h.localInverse x) = x at hx
  conv_lhs => rw [← hx]
  exact c.back_apply _

theorem mdifferentiableAt_back {x : N} (hx : x ∈ range c.toFun) :
    MDifferentiableAt (manifoldModel (m + 1)) (collarModel m) c.back x :=
  ((c.contMDiffOn_back.contMDiffAt (c.isOpen_range.mem_nhds hx)).mdifferentiableAt (by simp))

def comps (q : TangentBundle (manifoldModel (m + 1)) N) :
    TangentBundle (collarModel m) ((boundaryOf m N) × EuclideanHalfSpace 1) :=
  tangentMapWithin (manifoldModel (m + 1)) (collarModel m) c.back (range c.toFun) q

theorem comps_eq {q : TangentBundle (manifoldModel (m + 1)) N} (hq : q.proj ∈ range c.toFun) :
    c.comps q = tangentMap (manifoldModel (m + 1)) (collarModel m) c.back q := by
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  change mfderivWithin (manifoldModel (m + 1)) (collarModel m) c.back (range c.toFun) q.proj q.snd =
    mfderiv (manifoldModel (m + 1)) (collarModel m) c.back q.proj q.snd
  rw [mfderivWithin_of_isOpen c.isOpen_range hq]

theorem continuousOn_comps :
    ContinuousOn c.comps (Bundle.TotalSpace.proj ⁻¹' range c.toFun) :=
  c.contMDiffOn_back.continuousOn_tangentMapWithin (by simp) c.isOpen_range.uniqueMDiffOn

theorem tangentMap_comps {q : TangentBundle (manifoldModel (m + 1)) N}
    (hq : q.proj ∈ range c.toFun) :
    tangentMap (collarModel m) (manifoldModel (m + 1)) c.toFun (c.comps q) = q := by
  have h1 : MDifferentiableAt (collarModel m) (manifoldModel (m + 1)) c.toFun (c.back q.proj) :=
    c.contMDiff.mdifferentiableAt (by simp)
  have h2 := tangentMap_comp_at q h1 (c.mdifferentiableAt_back hq)
  rw [c.comps_eq hq, ← h2]
  have h3 : c.toFun ∘ c.back =ᶠ[𝓝 q.proj] id := by
    filter_upwards [c.isOpen_range.mem_nhds hq] with x hx
    exact c.apply_back hx
  refine Bundle.TotalSpace.ext (c.apply_back hq) ?_
  have h4 : mfderiv (manifoldModel (m + 1)) (manifoldModel (m + 1)) (c.toFun ∘ c.back) q.proj =
      mfderiv (manifoldModel (m + 1)) (manifoldModel (m + 1)) id q.proj := h3.mfderiv_eq
  rw [mfderiv_id] at h4
  exact heq_of_eq (DFunLike.congr_fun h4 q.snd)

theorem comps_tangentMap (p : TangentBundle (collarModel m) ((boundaryOf m N) × EuclideanHalfSpace 1)) :
    c.comps (tangentMap (collarModel m) (manifoldModel (m + 1)) c.toFun p) = p := by
  have hp : c.toFun p.proj ∈ range c.toFun := mem_range_self _
  have h1 : MDifferentiableAt (collarModel m) (manifoldModel (m + 1)) c.toFun p.proj :=
    c.contMDiff.mdifferentiableAt (by simp)
  have h2 := tangentMap_comp_at p (c.mdifferentiableAt_back hp) h1
  rw [c.comps_eq (show (tangentMap (collarModel m) (manifoldModel (m + 1)) c.toFun p).proj ∈ range c.toFun
    from hp), ← h2]
  have h3 : c.back ∘ c.toFun = id := funext c.back_apply
  rw [h3, tangentMap_id]
  rfl

def base (q : TangentBundle (manifoldModel (m + 1)) N) : (boundaryOf m N) := (c.comps q).proj.1

def height (q : TangentBundle (manifoldModel (m + 1)) N) : ℝ := (c.comps q).proj.2.1 0

def tangential (q : TangentBundle (manifoldModel (m + 1)) N) : Fin m → ℝ := (c.comps q).snd.1

def normal (q : TangentBundle (manifoldModel (m + 1)) N) : ℝ :=
  (show EuclideanSpace ℝ (Fin 1) from (c.comps q).snd.2) 0

theorem vec_comps {q : TangentBundle (manifoldModel (m + 1)) N} (hq : q.proj ∈ range c.toFun) :
    c.vec (c.base q) (c.height q) (c.tangential q) (c.normal q) = q := by
  conv_rhs => rw [← c.tangentMap_comps hq]
  refine congrArg (tangentMap (collarModel m) (manifoldModel (m + 1)) c.toFun) ?_
  refine Bundle.TotalSpace.ext (Prod.ext rfl (halfLine_height _)) (heq_of_eq (Prod.ext rfl ?_))
  change EuclideanSpace.single (0 : Fin 1) (c.normal q) = (c.comps q).snd.2
  ext i
  have hi : i = 0 := Subsingleton.elim _ _
  subst hi
  simp [normal]

theorem comps_vec (y : (boundaryOf m N)) (t : ℝ) (u : Fin m → ℝ) (a : ℝ) :
    c.comps (c.vec y t u a) = ⟨(y, halfLine t), (u, EuclideanSpace.single 0 a)⟩ :=
  c.comps_tangentMap _

theorem base_vec (y : (boundaryOf m N)) (t : ℝ) (u : Fin m → ℝ) (a : ℝ) : c.base (c.vec y t u a) = y := by
  rw [base, c.comps_vec]

theorem height_vec (y : (boundaryOf m N)) {t : ℝ} (ht : 0 ≤ t) (u : Fin m → ℝ) (a : ℝ) :
    c.height (c.vec y t u a) = t := by
  rw [height, c.comps_vec]
  exact halfLine_apply ht

theorem tangential_vec (y : (boundaryOf m N)) (t : ℝ) (u : Fin m → ℝ) (a : ℝ) :
    c.tangential (c.vec y t u a) = u := by
  rw [tangential, c.comps_vec]

theorem normal_vec (y : (boundaryOf m N)) (t : ℝ) (u : Fin m → ℝ) (a : ℝ) : c.normal (c.vec y t u a) = a := by
  rw [normal, c.comps_vec]
  simp

theorem continuousOn_base_tangential :
    ContinuousOn (fun q => (⟨c.base q, c.tangential q⟩ : TangentBundle (closedModel m) (boundaryOf m N)))
      (Bundle.TotalSpace.proj ⁻¹' range c.toFun) := by
  have h : Continuous (equivTangentBundleProd (closedModel m) (boundaryOf m N) (𝓡∂ 1)
      (EuclideanHalfSpace 1)) := (contMDiff_equivTangentBundleProd (n := 0)).continuous
  exact (continuous_fst.comp h).comp_continuousOn c.continuousOn_comps

theorem continuousOn_height_normal :
    ContinuousOn (fun q => (c.height q, c.normal q))
      (Bundle.TotalSpace.proj ⁻¹' range c.toFun) := by
  have h : Continuous (equivTangentBundleProd (closedModel m) (boundaryOf m N) (𝓡∂ 1)
      (EuclideanHalfSpace 1)) := (contMDiff_equivTangentBundleProd (n := 0)).continuous
  have h' : Continuous fun p : TangentBundle (collarModel m) ((boundaryOf m N) × EuclideanHalfSpace 1) =>
      tangentBundleModelSpaceHomeomorph (𝓡∂ 1)
        (equivTangentBundleProd (closedModel m) (boundaryOf m N) (𝓡∂ 1) (EuclideanHalfSpace 1) p).2 :=
    (tangentBundleModelSpaceHomeomorph (𝓡∂ 1)).continuous.comp (continuous_snd.comp h)
  have h'' : Continuous fun w : ModelProd (EuclideanHalfSpace 1) (EuclideanSpace ℝ (Fin 1)) =>
      (w.1.1 0, w.2 0) :=
    (((PiLp.continuous_apply 2 _ 0).comp (continuous_subtype_val.comp continuous_fst))).prodMk
      ((PiLp.continuous_apply 2 _ 0).comp continuous_snd)
  exact (h''.comp h').comp_continuousOn c.continuousOn_comps

end BoundaryCollar

end Collar

end Novikov.WallSurgery
