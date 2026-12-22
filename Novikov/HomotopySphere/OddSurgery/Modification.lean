module

public import Novikov.HomotopySphere.PontryaginThom
public import Novikov.SmoothCobordism.Gluing
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.OddSurgery

universe u

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization SurgeryTube Surgery
  HandleSphere openUnitBall contMDiffAt_of_comp_isLocalDiffeomorphAt)

theorem exists_boundaryParametrization {n q m : ℕ} {B : CompactManifold.{u} (closedModel n)}
    {V W : CompactManifold.{u} (manifoldModel (n + 1))} (β : BoundaryParametrization B V)
    {T : SurgeryTube V q m} (s : Surgery T W) :
    ∃ β' : BoundaryParametrization B W, ∀ b, ∃ h : β b ∈ T.complement, β' b = s.old ⟨β b, h⟩ := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have htube : ∀ p, (manifoldModel (n + 1)).IsInteriorPoint (T.toFun p) := fun p =>
    ((T.isSmoothOpenEmbedding.isLocalDiffeomorph p).isInteriorPoint_iff hne).1
      BoundarylessManifold.isInteriorPoint
  have hβ : ∀ b, (manifoldModel (n + 1)).IsBoundaryPoint (β b) := fun b => by
    change β b ∈ (manifoldModel (n + 1)).boundary V
    rw [← β.range_eq]
    exact mem_range_self b
  have hmem : ∀ b, β b ∈ T.complement := fun b => by
    rintro ⟨a, ha⟩
    have h := hβ b
    rw [← ha] at h
    exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 h (htube _)
  let β₀ : B → T.complement := fun b => ⟨β b, hmem b⟩
  have hrange : range (s.old ∘ β₀) = (manifoldModel (n + 1)).boundary W := by
    ext y
    constructor
    · rintro ⟨b, rfl⟩
      exact ((s.old_isSmoothOpenEmbedding.isLocalDiffeomorph (β₀ b)).isBoundaryPoint_iff hne).1
        ((manifoldModel (n + 1)).isBoundaryPoint_iff_isBoundaryPoint_val.2 (hβ b))
    · intro hy
      have hc : y ∈ range s.old ∪ range s.new := s.covers ▸ mem_univ y
      rcases hc with ⟨a, rfl⟩ | ⟨z, rfl⟩
      · have ha : (manifoldModel (n + 1)).IsBoundaryPoint a.1 :=
          (manifoldModel (n + 1)).isBoundaryPoint_iff_isBoundaryPoint_val.1
            (((s.old_isSmoothOpenEmbedding.isLocalDiffeomorph a).isBoundaryPoint_iff hne).2 hy)
        have ha' : a.1 ∈ range β.toFun := by
          rw [β.range_eq]
          exact ha
        obtain ⟨b, hb⟩ := ha'
        exact ⟨b, congrArg s.old (Subtype.ext hb)⟩
      · have h := ((s.new_isSmoothOpenEmbedding.isLocalDiffeomorph z).isInteriorPoint_iff hne).1
          BoundarylessManifold.isInteriorPoint
        exact absurd h ((ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 hy)
  have hemb : IsEmbedding (s.old ∘ β₀) :=
    s.old_isSmoothOpenEmbedding.isOpenEmbedding.isEmbedding.comp
      (β.isSmoothEmbedding.isEmbedding.codRestrict _ hmem)
  have himm : Manifold.IsImmersion (closedModel n) (manifoldModel (n + 1)) ∞ (s.old ∘ β₀) := by
    refine Manifold.IsImmersionOfComplement.isImmersion
      (F := β.isSmoothEmbedding.isImmersion.complement) fun b => ?_
    have h := β.isSmoothEmbedding.isImmersion.isImmersionOfComplement_complement b
    have : Nonempty T.complement := ⟨β₀ b⟩
    have hold := s.old_isSmoothOpenEmbedding.isOpenEmbedding
    let o := hold.toOpenPartialHomeomorph s.old
    let S := T.complement.openPartialHomeomorphSubtypeCoe ⟨β₀ b⟩
    let c := h.codChart
    have ho : ∀ a, o.symm (s.old a) = a := fun a => hold.toOpenPartialHomeomorph_left_inv _
    have hsm : ∀ y ∈ o.target, ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
        o.symm y := by
      intro y hy
      rw [hold.toOpenPartialHomeomorph_target] at hy
      obtain ⟨a, rfl⟩ := hy
      refine contMDiffAt_of_comp_isLocalDiffeomorphAt
        (s.old_isSmoothOpenEmbedding.isLocalDiffeomorph a) ?_
      rw [show o.symm ∘ s.old = id from funext ho]
      exact contMDiffAt_id
    have hSsm : ∀ v ∈ S.target, ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
        S.symm v := by
      intro v hv
      refine (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 (contMDiffAt_id.congr_of_eventuallyEq ?_)
      filter_upwards [S.open_target.mem_nhds hv] with w hw
      exact S.right_inv hw
    have hmax : (o.symm.trans S).trans c ∈
        IsManifold.maximalAtlas (manifoldModel (n + 1)) ∞ W := by
      refine (IsManifold.mem_maximalAtlas_iff_contMDiffOn _).2 ⟨fun y hy => ?_, fun z hz => ?_⟩
      · have hy₁ : y ∈ o.target := hy.1.1
        have hy₂ : (o.symm y).1 ∈ c.source := hy.2
        refine ContMDiffAt.contMDiffWithinAt ?_
        have h₁ : ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞
            (fun w => (o.symm w).1) y :=
          (ContMDiffAt.subtypeVal_comp_iff _ _ _).2 (hsm y hy₁)
        have h₂ := ContMDiffAt.comp y
          (contMDiffAt_of_mem_maximalAtlas h.codChart_mem_maximalAtlas hy₂) h₁
        exact h₂
      · have hz₁ : z ∈ c.target := hz.1
        have hz₂ : c.symm z ∈ S.target := hz.2.1
        refine ContMDiffAt.contMDiffWithinAt ?_
        have hc := contMDiffAt_symm_of_mem_maximalAtlas h.codChart_mem_maximalAtlas hz₁
        exact (s.old_isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff _).comp z
          ((hSsm _ hz₂).comp z hc)
    have hsource : s.old (β₀ b) ∈ ((o.symm.trans S).trans c).source := by
      refine ⟨⟨?_, mem_univ _⟩, ?_⟩
      · change s.old (β₀ b) ∈ o.target
        rw [hold.toOpenPartialHomeomorph_target]
        exact mem_range_self _
      · change (o.symm (s.old (β₀ b))).1 ∈ c.source
        rw [ho]
        exact h.mem_codChart_source
    refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt
      (hold.continuous.comp (β.isSmoothEmbedding.isEmbedding.continuous.subtype_mk hmem)).continuousAt
      h.equiv h.domChart ((o.symm.trans S).trans c) h.mem_domChart_source hsource
      h.domChart_mem_maximalAtlas hmax fun v hv => ?_
    have hw := h.writtenInCharts hv
    change (manifoldModel (n + 1))
      (c (o.symm (s.old (β₀ ((h.domChart.extend (closedModel n)).symm v)))).1) = _
    rw [ho]
    exact hw
  refine ⟨⟨s.old ∘ β₀, ⟨himm, hemb⟩, hrange⟩, fun b => ⟨hmem b, rfl⟩⟩

variable {k : ℕ}

structure Filling (k : ℕ) (S : CompactManifold.{u} (closedModel (2 * k))) where
  total : CompactManifold.{u} (manifoldModel (2 * k + 1))
  boundary : BoundaryParametrization S total
  isParallelizable : IsParallelizable total

abbrev Filling.homology {S : CompactManifold.{u} (closedModel (2 * k))} (V : Filling k S) :
    ModuleCat.{u} ℤ :=
  integralHomology (TopCat.of V.total) k

def Filling.surgery {S : CompactManifold.{u} (closedModel (2 * k))} (V : Filling k S) {q m : ℕ}
    {T : SurgeryTube V.total q m} {W : CompactManifold.{u} (manifoldModel (2 * k + 1))}
    (s : Surgery T W) (h : IsParallelizable W) : Filling k S where
  total := W
  boundary := (exists_boundaryParametrization V.boundary s).choose
  isParallelizable := h

def IsConnectedBelow (k : ℕ) (X : Type u) [TopologicalSpace X] : Prop :=
  PathConnectedSpace X ∧ ∀ i, 0 < i → i < k → ∀ x : X, Subsingleton (HomotopyGroup.Pi i X x)

def sphereClasses (k : ℕ) {X : Type u} [TopologicalSpace X] (f : C(HandleSphere (k + 1), X)) :
    AddSubgroup (integralHomology (TopCat.of X) k) :=
  (integralHomologyMap (X := TopCat.of (ULift.{u} (HandleSphere (k + 1)))) (Y := TopCat.of X)
    (TopCat.ofHom (f.comp ⟨ULift.down, continuous_uliftDown⟩)) k).toAddMonoidHom.range

variable {V W : CompactManifold.{u} (manifoldModel (2 * k + 1))}

def coreMap (T : SurgeryTube V (k + 1) k) : C(HandleSphere (k + 1), V) :=
  ⟨fun a => T.toFun (a, 0), T.isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
    (continuous_id.prodMk continuous_const)⟩

def beltMap {T : SurgeryTube V (k + 1) k} (s : Surgery T W) : C(HandleSphere (k + 1), W) :=
  ⟨fun b => s.new (⟨0, mem_ball_self one_pos⟩, b),
    s.new_isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
      (continuous_const.prodMk continuous_id)⟩

def coreClasses (T : SurgeryTube V (k + 1) k) : AddSubgroup (integralHomology (TopCat.of V) k) :=
  sphereClasses k (coreMap T)

def beltClasses {T : SurgeryTube V (k + 1) k} (s : Surgery T W) :
    AddSubgroup (integralHomology (TopCat.of W) k) :=
  sphereClasses k (beltMap s)

def doubles (A : Type*) [AddCommGroup A] : AddSubgroup A :=
  (nsmulAddMonoidHom 2 : A →+ A).range

end Novikov.HomotopySphere.OddSurgery
