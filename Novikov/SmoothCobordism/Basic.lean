module

public import Novikov.SmoothStructure.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.Geometry.Manifold.SmoothEmbedding
public import Mathlib.Topology.Homotopy.Equiv

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism

universe u

structure CompactManifold {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) where
  carrier : Type u
  [topology : TopologicalSpace carrier]
  [hausdorff : T2Space carrier]
  [secondCountable : SecondCountableTopology carrier]
  [compact : CompactSpace carrier]
  [charts : ChartedSpace H carrier]
  [smooth : IsManifold I ∞ carrier]

attribute [instance] CompactManifold.topology CompactManifold.hausdorff
  CompactManifold.secondCountable CompactManifold.compact CompactManifold.charts
  CompactManifold.smooth

instance {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} : CoeSort (CompactManifold.{u} I) (Type u) :=
  ⟨CompactManifold.carrier⟩

abbrev closedModel (n : ℕ) : ModelWithCorners ℝ (Fin n → ℝ) (Fin n → ℝ) :=
  𝓘(ℝ, Fin n → ℝ)

abbrev cobordismModel (n : ℕ) :
    ModelWithCorners ℝ ((Fin n → ℝ) × EuclideanSpace ℝ (Fin 1))
      (ModelProd (ManifoldHalfSpace n) (EuclideanHalfSpace 1)) :=
  (manifoldModel n).prod (𝓡∂ 1)

structure IsSmoothOpenEmbedding {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H') {M N : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
    (f : M → N) : Prop where
  isOpenEmbedding : IsOpenEmbedding f
  isLocalDiffeomorph : IsLocalDiffeomorph I J ∞ f

def IsCorner {n : ℕ} {W : Type*} [TopologicalSpace W]
    [ChartedSpace (ModelProd (ManifoldHalfSpace n) (EuclideanHalfSpace 1)) W] (x : W) : Prop :=
  let z := chartAt (ModelProd (ManifoldHalfSpace n) (EuclideanHalfSpace 1)) x x
  manifoldModel n z.1 ∈ frontier (range (manifoldModel n)) ∧
    (𝓡∂ 1) z.2 ∈ frontier (range (𝓡∂ 1))

structure BoundaryParametrization {k : ℕ} (B : CompactManifold.{u} (closedModel k))
    (V : CompactManifold.{u} (manifoldModel (k + 1))) where
  toFun : B → V
  isSmoothEmbedding :
    Manifold.IsSmoothEmbedding (closedModel k) (manifoldModel (k + 1)) ∞ toFun
  range_eq : range toFun = (manifoldModel (k + 1)).boundary V

instance {k : ℕ} {B : CompactManifold.{u} (closedModel k)}
    {V : CompactManifold.{u} (manifoldModel (k + 1))} :
    CoeFun (BoundaryParametrization B V) (fun _ => B → V) :=
  ⟨BoundaryParametrization.toFun⟩

structure RelativeCobordism {k : ℕ} (V V' : CompactManifold.{u} (manifoldModel (k + 1)))
    (B : CompactManifold.{u} (closedModel k)) where
  boundary₀ : BoundaryParametrization B V
  boundary₁ : BoundaryParametrization B V'
  total : CompactManifold.{u} (cobordismModel (k + 1))
  lower : V → total
  upper : V' → total
  side : B × unitInterval → total
  lower_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞ lower
  upper_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding (manifoldModel (k + 1)) (cobordismModel (k + 1)) ∞ upper
  side_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding ((closedModel k).prod (𝓡∂ 1)) (cobordismModel (k + 1)) ∞ side
  disjoint_lower_upper : Disjoint (range lower) (range upper)
  side_zero : ∀ b, side (b, 0) = lower (boundary₀ b)
  side_one : ∀ b, side (b, 1) = upper (boundary₁ b)
  eq_zero_of_side_mem_lower : ∀ p, side p ∈ range lower → p.2 = 0
  eq_one_of_side_mem_upper : ∀ p, side p ∈ range upper → p.2 = 1
  boundary_total :
    (cobordismModel (k + 1)).boundary total = range lower ∪ range side ∪ range upper
  isCorner_side_zero : ∀ b, IsCorner (n := k + 1) (side (b, 0))
  isCorner_side_one : ∀ b, IsCorner (n := k + 1) (side (b, 1))

namespace RelativeCobordism

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)}

structure IsHCobordism (c : RelativeCobordism V V' B) : Prop where
  lower : ∃ e : ContinuousMap.HomotopyEquiv V c.total, ⇑e.toFun = c.lower
  upper : ∃ e : ContinuousMap.HomotopyEquiv V' c.total, ⇑e.toFun = c.upper

def IsProduct (c : RelativeCobordism V V' B) : Prop :=
  ∃ Φ : (V × unitInterval) ≃ₘ⟮cobordismModel (k + 1), cobordismModel (k + 1)⟯ c.total,
    (∀ x, Φ (x, 0) = c.lower x) ∧ (∀ b t, Φ (c.boundary₀ b, t) = c.side (b, t)) ∧
      range (fun x => Φ (x, 1)) = range c.upper

end RelativeCobordism

abbrev HandleSphere (q : ℕ) := sphere (0 : EuclideanSpace ℝ (Fin q)) 1

instance : IsEmpty (HandleSphere 0) :=
  ⟨fun x => by
    have h := mem_sphere_zero_iff_norm.mp x.2
    rw [Subsingleton.elim (x : EuclideanSpace ℝ (Fin 0)) 0, norm_zero] at h
    exact zero_ne_one h⟩

instance chartedSpaceHandleSphere (q : ℕ) :
    ChartedSpace (EuclideanSpace ℝ (Fin (q - 1))) (HandleSphere q) :=
  match q with
  | 0 => ChartedSpace.empty _ _
  | p + 1 =>
    (inferInstance : ChartedSpace (EuclideanSpace ℝ (Fin p))
      (sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1))

instance isManifoldHandleSphere (q : ℕ) : IsManifold (𝓡 (q - 1)) ∞ (HandleSphere q) :=
  match q with
  | 0 =>
    haveI : HasGroupoid (HandleSphere 0) (contDiffGroupoid ∞ (𝓡 (0 - 1))) :=
      ⟨fun h _ => h.elim⟩
    IsManifold.mk' _ _ _
  | p + 1 =>
    haveI : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (p + 1))) = p + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    (inferInstance : IsManifold (𝓡 p) ∞ (sphere (0 : EuclideanSpace ℝ (Fin (p + 1))) 1))

def openUnitBall (q : ℕ) : Opens (EuclideanSpace ℝ (Fin q)) :=
  ⟨ball 0 1, isOpen_ball⟩

def handleCollar (m : ℕ) : Opens (HandleSphere m × unitInterval) :=
  ⟨{p | (p.2 : ℝ) < 1 / 2},
    isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const⟩

def rimPoint {m : ℕ} (p : handleCollar m) : EuclideanSpace ℝ (Fin m) :=
  (1 - (p.1.2 : ℝ)) • (p.1.1 : EuclideanSpace ℝ (Fin m))

theorem norm_rimPoint_le {m : ℕ} (p : handleCollar m) : ‖rimPoint p‖ ≤ 1 := by
  have h₀ : (0 : ℝ) ≤ p.1.2 := p.1.2.2.1
  have h₁ : (p.1.2 : ℝ) ≤ 1 := p.1.2.2.2
  rw [rimPoint, norm_smul, mem_sphere_zero_iff_norm.mp p.1.1.2, mul_one,
    Real.norm_of_nonneg (sub_nonneg.mpr h₁)]
  linarith

theorem norm_le_of_mem_openUnitBall {m : ℕ} (z : openUnitBall m) :
    ‖(z : EuclideanSpace ℝ (Fin m))‖ ≤ 1 :=
  (mem_ball_zero_iff.mp z.2).le

def halfSpaceOrigin (m : ℕ) : ManifoldHalfSpace m :=
  ⟨0, fun _ _ => le_rfl⟩

def handlePoint {m : ℕ} (r : ℝ) (hr : 0 ≤ r) (z : EuclideanSpace ℝ (Fin m)) (hz : ‖z‖ ≤ 1) :
    ManifoldHalfSpace (m + 1) :=
  ⟨Fin.cons (r * ((1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2))) fun i => r * (2 * z i / (1 + ‖z‖ ^ 2)),
    fun i hi => by
      obtain rfl : i = 0 := Fin.ext hi
      have h : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      simpa using mul_nonneg hr (div_nonneg h (by positivity))⟩

structure AttachingTube {n : ℕ} (X : CompactManifold.{u} (cobordismModel n)) (q m : ℕ) where
  dim_eq : q + m = n + 1
  toFun : HandleSphere q × ManifoldHalfSpace (m + 1) → X
  isSmoothOpenEmbedding :
    IsSmoothOpenEmbedding ((𝓡 (q - 1)).prod (manifoldModel (m + 1))) (cobordismModel n) toFun

namespace AttachingTube

variable {n q m : ℕ} {X : CompactManifold.{u} (cobordismModel n)}

def core (T : AttachingTube X q m) : Set X :=
  range fun a => T.toFun (a, halfSpaceOrigin (m + 1))

def complement (T : AttachingTube X q m) : Opens X :=
  ⟨T.coreᶜ, (isCompact_range (T.isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl⟩

end AttachingTube

structure HandleAttachment {n q m : ℕ} {X : CompactManifold.{u} (cobordismModel n)}
    (T : AttachingTube X q m) (Y : CompactManifold.{u} (cobordismModel n)) where
  old : T.complement → Y
  disc : openUnitBall q × openUnitBall m → Y
  rim : openUnitBall q × handleCollar m → Y
  old_isSmoothOpenEmbedding :
    IsSmoothOpenEmbedding (cobordismModel n) (cobordismModel n) old
  disc_isSmoothOpenEmbedding :
    IsSmoothOpenEmbedding ((𝓡 q).prod (𝓡 m)) (cobordismModel n) disc
  rim_isSmoothOpenEmbedding :
    IsSmoothOpenEmbedding ((𝓡 q).prod ((𝓡 (m - 1)).prod (𝓡∂ 1))) (cobordismModel n) rim
  covers : range old ∪ range disc ∪ range rim = univ
  disc_eq_rim : ∀ x x' z p,
    disc (x, z) = rim (x', p) ↔ x = x' ∧ (z : EuclideanSpace ℝ (Fin m)) = rimPoint p
  old_eq_disc : ∀ a x z, old a = disc (x, z) ↔
    (x : EuclideanSpace ℝ (Fin q)) ≠ 0 ∧ ∃ s : HandleSphere q,
      (x : EuclideanSpace ℝ (Fin q)) =
          ‖(x : EuclideanSpace ℝ (Fin q))‖ • (s : EuclideanSpace ℝ (Fin q)) ∧
        (a : X) = T.toFun (s, handlePoint ‖(x : EuclideanSpace ℝ (Fin q))‖ (norm_nonneg _)
          (z : EuclideanSpace ℝ (Fin m)) (norm_le_of_mem_openUnitBall z))
  old_eq_rim : ∀ a x p, old a = rim (x, p) ↔
    (x : EuclideanSpace ℝ (Fin q)) ≠ 0 ∧ ∃ s : HandleSphere q,
      (x : EuclideanSpace ℝ (Fin q)) =
          ‖(x : EuclideanSpace ℝ (Fin q))‖ • (s : EuclideanSpace ℝ (Fin q)) ∧
        (a : X) = T.toFun (s, handlePoint ‖(x : EuclideanSpace ℝ (Fin q))‖ (norm_nonneg _)
          (rimPoint p) (norm_rimPoint_le p))

namespace HandleAttachment

variable {n q m : ℕ} {X Y : CompactManifold.{u} (cobordismModel n)} {T : AttachingTube X q m}

def coreDisc (h : HandleAttachment T Y) (x : openUnitBall q) : Y :=
  h.disc (x, ⟨0, mem_ball_self one_pos⟩)

def beltSphere (h : HandleAttachment T Y) (s : HandleSphere m) : Y :=
  h.rim (⟨0, mem_ball_self one_pos⟩, ⟨(s, 0), show (0 : ℝ) < 1 / 2 by norm_num⟩)

end HandleAttachment

structure SurgeryTube {n : ℕ} (V : CompactManifold.{u} (manifoldModel n)) (q m : ℕ) where
  dim_eq : q + m = n
  toFun : HandleSphere q × EuclideanSpace ℝ (Fin (m + 1)) → V
  isSmoothOpenEmbedding :
    IsSmoothOpenEmbedding ((𝓡 (q - 1)).prod (𝓡 (m + 1))) (manifoldModel n) toFun

namespace SurgeryTube

variable {n q m : ℕ} {V : CompactManifold.{u} (manifoldModel n)}

def core (T : SurgeryTube V q m) : Set V :=
  range fun a => T.toFun (a, 0)

def complement (T : SurgeryTube V q m) : Opens V :=
  ⟨T.coreᶜ, (isCompact_range (T.isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
    (continuous_id.prodMk continuous_const))).isClosed.isOpen_compl⟩

end SurgeryTube

structure Surgery {n q m : ℕ} {V : CompactManifold.{u} (manifoldModel n)}
    (T : SurgeryTube V q m) (V' : CompactManifold.{u} (manifoldModel n)) where
  old : T.complement → V'
  new : openUnitBall q × HandleSphere (m + 1) → V'
  old_isSmoothOpenEmbedding :
    IsSmoothOpenEmbedding (manifoldModel n) (manifoldModel n) old
  new_isSmoothOpenEmbedding :
    IsSmoothOpenEmbedding ((𝓡 q).prod (𝓡 m)) (manifoldModel n) new
  covers : range old ∪ range new = univ
  old_eq_new : ∀ a x (y : HandleSphere (m + 1)), old a = new (x, y) ↔
    (x : EuclideanSpace ℝ (Fin q)) ≠ 0 ∧ ∃ s : HandleSphere q,
      (x : EuclideanSpace ℝ (Fin q)) =
          ‖(x : EuclideanSpace ℝ (Fin q))‖ • (s : EuclideanSpace ℝ (Fin q)) ∧
        (a : V) = T.toFun (s, ‖(x : EuclideanSpace ℝ (Fin q))‖ •
          (y : EuclideanSpace ℝ (Fin (m + 1))))

end Novikov.SmoothCobordism
