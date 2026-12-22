module

public import Novikov.WallSurgery.Tori.Normal.DoubleContCore
public import Novikov.WallSurgery.Tori.Normal.DoubleContOuter
public import Novikov.WallSurgery.Tori.Normal.DoubleGlueFrame
public import Novikov.WallSurgery.Tori.Normal.DoubleLocal
public import Novikov.WallSurgery.Tori.Normal.DoubleTheorem
public import Novikov.WallSurgery.Tori.Normal.Orientation
public import Novikov.WallSurgery.Tori.Normal.TangentFrames

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter Matrix Novikov.PontryaginDef
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)
open SmoothCobordism.Slide (ManifoldInterior)
open _root_.Novikov.WallSurgery.Normal (exists_isManifold_glued)

variable {k n r m K : ℕ} {y : StructureRep k n}

theorem pathConnectedSpace_of_homotopyEquiv {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (e : ContinuousMap.HomotopyEquiv A B) [PathConnectedSpace B] :
    PathConnectedSpace A := by
  obtain ⟨H⟩ := e.left_inv
  refine ⟨⟨e.invFun (Classical.arbitrary B)⟩, fun x z => ?_⟩
  have s : ∀ a : A, Joined (e.invFun (e.toFun a)) a := fun a => ⟨H.evalAt a⟩
  have mid : Joined (e.invFun (e.toFun x)) (e.invFun (e.toFun z)) :=
    (PathConnectedSpace.joined (e.toFun x) (e.toFun z)).map e.invFun.continuous
  exact (s x).symm.trans (mid.trans (s z))

theorem pathConnectedSpace_sphereProduct (k0 : 0 < k) :
    PathConnectedSpace (SphereProduct k n) := by
  have s : PathConnectedSpace (HandleSphere (k+1)) := by
    refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ _ zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast Nat.succ_lt_succ k0
  infer_instance

namespace NormalFraming

variable (F : NormalFraming y r m K)

section Charts

variable [ChartedSpace (Fin (k + n) → ℝ) (Double y)]
  [IsManifold 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (Double y)]
  (hl : IsLocalDiffeomorph 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (Double.core y))
  (hr : IsLocalDiffeomorph 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (Double.outer y))

omit [IsManifold 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (Double y)] in
theorem continuousAt_leftFrame (a : CoreInterior y)
    {φ : OpenPartialHomeomorph (Double y) (Fin (k + n) → ℝ)}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (Double y))
    (ha : Double.core y a ∈ φ.source) (v : Fin (k + n) → ℝ) (w : Fin r → ℝ) :
    ContinuousAt (fun a' => F.leftFrame hl a'
      (mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) φ.symm (φ (Double.core y a')) v,
        w)) a := by
  obtain ⟨W, χ, Wo, χs, fχ, near⟩ := exists_local_inverse hl a hφ ha
  have s₀ : ContMDiffOn 𝓘(ℝ, Fin (k + n) → ℝ) (manifoldModel (k + n)) ∞
      (ManifoldInterior.val ∘ χ) W :=
    fun z hz => (ManifoldInterior.contMDiff_val (χ z)).comp_contMDiffWithinAt z (χs z hz)
  have Gc := F.continuousOn_chartFrame Wo s₀ v w
  have c : ContinuousAt (fun a' => φ (Double.core y a')) a :=
    (φ.continuousAt ha).comp (hl a).contMDiffAt.continuousAt
  have Ga : ContinuousAt (F.chartFrame (ManifoldInterior.val ∘ χ) v w)
      (φ (Double.core y a)) := Gc.continuousAt (Wo.mem_nhds near.self_of_nhds.1)
  refine (ContinuousAt.comp (g := F.chartFrame (ManifoldInterior.val ∘ χ) v w)
    (f := fun a' => φ (Double.core y a')) (x := a) Ga c).congr ?_
  filter_upwards [near] with a' ⟨h1, _, h3⟩
  set z := φ (Double.core y a') with hz
  have d := mfderiv_local_inverse hl Wo χs fχ h1 v
  have i : coreInv hl (χ z)
      (mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) φ.symm z v) =
        mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) χ z v := by
    refine (congrArg (coreInv hl (χ z)) d).trans ?_
    exact coreInv_coreDer hl (χ z) _
  have main : F.leftFrame hl (χ z)
      (mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) φ.symm z v, w) =
        F.chartFrame (ManifoldInterior.val ∘ χ) v w z := by
    exact (congrArg (fun u => F.coreFrame (χ z) (u, w)) i).trans (F.coreFrame_chart χ z
      ((χs.contMDiffAt (Wo.mem_nhds h1)).mdifferentiableAt (by simp)) v w)
  have key : ∀ x, χ z = x → F.chartFrame (ManifoldInterior.val ∘ χ) v w z =
      F.leftFrame hl x
        (mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) φ.symm z v, w) := by
    intro x hx
    subst hx
    exact main.symm
  exact key _ h3

omit [IsManifold 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (Double y)] in
theorem continuousAt_rightFrame (b : outerSet k n)
    {φ : OpenPartialHomeomorph (Double y) (Fin (k + n) → ℝ)}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (Double y))
    (hb : Double.outer y b ∈ φ.source) (v : Fin (k + n) → ℝ) (w : Fin r → ℝ) :
    ContinuousAt (fun b' => F.rightFrame hr b'
      (mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) φ.symm (φ (Double.outer y b')) v,
        w)) b := by
  obtain ⟨W, χ, Wo, χs, fχ, near⟩ := exists_local_inverse hr b hφ hb
  have s₀ : ContMDiffOn 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) ∞
      (fun z => (χ z).1) W :=
    fun z hz => ((contMDiff_subtype_val (I := 𝓘(ℝ, Fin (k + n) → ℝ)) (n := ∞)
      (U := outerSet k n)) (χ z)).comp_contMDiffWithinAt z (χs z hz)
  have Gc := F.continuousOn_chartOuter Wo s₀ v w
  have c : ContinuousAt (fun b' => φ (Double.outer y b')) b :=
    (φ.continuousAt hb).comp (hr b).contMDiffAt.continuousAt
  have Ga : ContinuousAt (F.chartOuter (fun z => (χ z).1) v w) (φ (Double.outer y b)) :=
    Gc.continuousAt (Wo.mem_nhds near.self_of_nhds.1)
  refine (ContinuousAt.comp (g := F.chartOuter (fun z => (χ z).1) v w)
    (f := fun b' => φ (Double.outer y b')) (x := b) Ga c).congr ?_
  filter_upwards [near] with b' ⟨h1, _, h3⟩
  set z := φ (Double.outer y b') with hz
  have d := mfderiv_local_inverse hr Wo χs fχ h1 v
  have i : outerInv hr (χ z)
      (mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) φ.symm z v) =
        mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) χ z v := by
    refine (congrArg (outerInv hr (χ z)) d).trans ?_
    exact outerInv_outerDer hr (χ z) _
  have main : F.rightFrame hr (χ z)
      (mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) φ.symm z v, w) =
        F.chartOuter (fun z => (χ z).1) v w z := by
    exact (congrArg (fun u => F.outerFrame (χ z) (u, w)) i).trans (F.outerFrame_chart χ z
      ((χs.contMDiffAt (Wo.mem_nhds h1)).mdifferentiableAt (by simp)) v w)
  have key : ∀ x, χ z = x → F.chartOuter (fun z => (χ z).1) v w z =
      F.rightFrame hr x
        (mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) φ.symm z v, w) := by
    intro x hx
    subst hx
    exact main.symm
  exact key _ h3

omit [IsManifold 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (Double y)] in
theorem continuousOn_gluedFrame {φ : OpenPartialHomeomorph (Double y) (Fin (k + n) → ℝ)}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (Double y))
    (v : Fin (k + n) → ℝ) (w : Fin r → ℝ) :
    ContinuousOn (fun x => F.gluedFrame hl hr x
      (mfderiv 𝓘(ℝ, Fin (k + n) → ℝ) 𝓘(ℝ, Fin (k + n) → ℝ) φ.symm (φ x) v, w)) φ.source := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  have o1 : IsOpenEmbedding (Double.core y) :=
    _root_.Novikov.WallSurgery.Normal.isOpenEmbedding_glueInl _
      (isSmoothMatching_matched y).isOpenMatching
  have o2 : IsOpenEmbedding (Double.outer y) :=
    _root_.Novikov.WallSurgery.Normal.isOpenEmbedding_glueInr _
      (isSmoothMatching_matched y).isOpenMatching
  rcases glued_cases (isPartialMatching_matched y) x with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · change ContinuousAt _ (Double.core y a)
    refine o1.continuousAt_iff.1 ?_
    refine (F.continuousAt_leftFrame hl a hφ hx v w).congr (Eventually.of_forall fun a' => ?_)
    change _ = F.gluedFrame hl hr (Double.core y a') _
    rw [F.gluedFrame_core]
  · change ContinuousAt _ (Double.outer y b)
    refine o2.continuousAt_iff.1 ?_
    refine (F.continuousAt_rightFrame hr b hφ hx v w).congr (Eventually.of_forall fun b' => ?_)
    change _ = F.gluedFrame hl hr (Double.outer y b') _
    rw [F.gluedFrame_outer]

end Charts

theorem exists_closedManifold (k0 : 0 < k) (Γ : C(SphereProduct k n, NormalGrass m K))
    (hΓ : ∀ z ∈ outerSet k n, Γ z = F.P₀) (G : C(y.manifold, NormalGrass m K))
    (hG : ∀ x, G x = Γ (doubleMap (y.map x)))
    (H : ContinuousMap.HomotopyRel F.P G {x | 7 / 8 ≤ ‖discVec y x‖}) :
    ∃ M : ClosedOrientedManifold.{0} (k + n), IsSmoothAtlas M ∧
      ∃ h : ContinuousMap.HomotopyEquiv M.space (sphereProductOriented k n).space,
        OrientationPreserving (sphereProductOriented k n) M h ∧
        ∀ (j : ℕ) (c : LinearStableCochain (j+1)), IsLinearStableCocycle c →
          ∀ a : rationalCohomology (TopCat.of (SphereProduct k n)) (j+1),
            IsFrameClass (d := k + n + r) (fun z => 1 - (Γ z).1) c a →
              IsSmoothTangentPullback M j c
                (rationalCohomologyMap (TopCat.ofHom h.toFun) (j+1) a) := by
  obtain ⟨cs, mf, hl, hr⟩ := exists_isManifold_glued (isSmoothMatching_matched y)
  let : ChartedSpace (Fin (k + n) → ℝ) (Double y) := cs
  have : IsManifold 𝓘(ℝ, Fin (k + n) → ℝ) ∞ (Double y) := mf
  obtain ⟨e, he⟩ := exists_homotopyEquiv_double (y := y)
  have := pathConnectedSpace_sphereProduct (n := n) k0
  have : PathConnectedSpace (Double y) := pathConnectedSpace_of_homotopyEquiv e
  let : ChartedSpace (Fin (k + n) → ℝ) (TopCat.of (Double y)) := cs
  have : T2Space (TopCat.of (Double y)) := inferInstanceAs (T2Space (Double y))
  have : CompactSpace (TopCat.of (Double y)) := inferInstanceAs (CompactSpace (Double y))
  have : SecondCountableTopology (TopCat.of (Double y)) :=
    inferInstanceAs (SecondCountableTopology (Double y))
  have : ConnectedSpace (TopCat.of (Double y)) := inferInstanceAs (ConnectedSpace (Double y))
  obtain ⟨z, hz, push⟩ := exists_integralFundamentalClass_of_homotopyEquiv
    (sphereProductOriented k n) (TopCat.of (Double y)) e
  let M : ClosedOrientedManifold.{0} (k + n) :=
    { space := TopCat.of (Double y)
      hausdorff := inferInstance
      compact := inferInstance
      secondCountable := inferInstance
      charts := cs
      fundamentalClass := z
      localOrientation := hz }
  refine ⟨M, mf, e, push, fun j c hc a ha => ?_⟩
  have π : IsProjField (k + n + r) (fun x : Double y => F.projField 1 x) :=
    F.isProjField_projField.comp ((ContinuousMap.const (Double y) (1 : unitInterval)).prodMk
      (ContinuousMap.id (Double y)))
  have cls : IsFrameClass (d := k + n + r) (F.projField 1) c
      (rationalCohomologyMap (TopCat.ofHom e.toFun :
        TopCat.of (Double y) ⟶ TopCat.of (SphereProduct k n)) (j+1) a) := by
    rw [he]
    exact F.isFrameClass_projField k0 Γ hΓ G hG H ha
  exact isSmoothTangentPullback_of_isFrameClass M mf (F.gluedFrame hl hr)
    (fun φ hφ v w => F.continuousOn_gluedFrame hl hr hφ v w)
    (F.injective_gluedFrame hl hr) _ π (F.proj_gluedFrame hl hr) hc cls

end NormalFraming

end Novikov.WallSurgery.Tori
