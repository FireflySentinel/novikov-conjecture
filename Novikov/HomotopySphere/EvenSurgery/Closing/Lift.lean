module

public import Novikov.HomotopySphere.EvenSurgery.Closing.Puncture
public import Novikov.HomotopySphere.OddSurgery.Modification
public import Novikov.HomotopySphere.Framed.Parallelizable.Bounds
public import Novikov.SerreClass.HomotopyMap

@[expose] public section

noncomputable section

open Set Function Metric Topology Bundle
open scoped Manifold ContDiff Topology.Homotopy

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (closedModel CompactManifold)

universe u

def uliftManifold {m : ℕ} (M : CompactManifold.{0} (closedModel m)) :
    CompactManifold.{u} (closedModel m) :=
  letI := uliftCharts.{u} (H := Fin m → ℝ) M
  { carrier := ULift.{u} M
    secondCountable := (Homeomorph.ulift : ULift.{u} M ≃ₜ M).secondCountableTopology
    charts := uliftCharts.{u} M
    smooth := isManifold_uliftCharts.{u} (J := closedModel m) M }

def uliftDiffeomorph {m : ℕ} (M : CompactManifold.{0} (closedModel m)) :
    M ≃ₘ⟮closedModel m, closedModel m⟯ uliftManifold.{u} M where
  toEquiv := Equiv.ulift.symm
  contMDiff_toFun := fun y => by
    refine contMDiffAt_iff.2 ⟨continuous_uliftUp.continuousAt, ?_⟩
    refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [extChartAt_target_mem_nhdsWithin (I := closedModel m) y] with w hw
      exact (extChartAt (closedModel m) y).right_inv hw
    · exact (extChartAt (closedModel m) y).right_inv (mem_extChartAt_target y)
  contMDiff_invFun := fun y => by
    refine contMDiffAt_iff.2 ⟨continuous_uliftDown.continuousAt, ?_⟩
    refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [extChartAt_target_mem_nhdsWithin (I := closedModel m) y] with w hw
      change chartAt (Fin m → ℝ) y.down ((chartAt (Fin m → ℝ) y.down).symm w) = w
      refine (chartAt (Fin m → ℝ) y.down).right_inv ?_
      simp only [extChartAt_target, modelWithCornersSelf_coe_symm, preimage_id_eq, id_eq,
        modelWithCornersSelf_coe, range_id, inter_univ] at hw
      exact hw
    · exact (extChartAt (closedModel m) y.down).right_inv (mem_extChartAt_target y.down)

theorem isParallelizable_of_diffeomorph {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {V : CompactManifold.{0} J}
    {W : CompactManifold.{u} J} (g : W ≃ₘ⟮J, J⟯ V) (hV : IsParallelizable V) :
    IsParallelizable W := by
  obtain ⟨Φ, hΦ, hΦl⟩ := hV
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have left : tangentMap J J g.symm ∘ tangentMap J J g = id := by
    funext v
    rw [comp_apply, ← tangentMap_comp_at v (g.symm.contMDiff.mdifferentiableAt hne)
      (g.contMDiff.mdifferentiableAt hne), show g.symm ∘ g = id from funext g.symm_apply_apply,
      tangentMap_id]
  have right : tangentMap J J g ∘ tangentMap J J g.symm = id := by
    funext v
    rw [comp_apply, ← tangentMap_comp_at v (g.contMDiff.mdifferentiableAt hne)
      (g.symm.contMDiff.mdifferentiableAt hne), show g ∘ g.symm = id from funext g.apply_symm_apply,
      tangentMap_id]
  have key (v : TangentBundle J W) : Φ (tangentMap J J g v) =
      (g v.proj, (Φ (tangentMap J J g v)).2) := Prod.ext (hΦ _) rfl
  refine ⟨⟨⟨fun v => (v.proj, (Φ (tangentMap J J g v)).2),
    fun p => tangentMap J J g.symm (Φ.symm (g p.1, p.2)), fun v => ?_, fun p => ?_⟩, ?_, ?_⟩,
    fun _ => rfl, fun x => ?_⟩
  · dsimp only
    rw [← key v, Φ.symm_apply_apply]
    exact congrFun left v
  · have h1 : tangentMap J J g (tangentMap J J g.symm (Φ.symm (g p.1, p.2))) =
        Φ.symm (g p.1, p.2) := congrFun right _
    have h2 : (Φ.symm (g p.1, p.2)).proj = g p.1 := by
      rw [← hΦ, Φ.apply_symm_apply]
    refine Prod.ext ?_ ?_
    · change g.symm (Φ.symm (g p.1, p.2)).proj = p.1
      rw [h2, g.symm_apply_apply]
    · dsimp only
      rw [h1, Φ.apply_symm_apply]
  · exact (FiberBundle.continuous_proj E (TangentSpace J)).prodMk
      (continuous_snd.comp (Φ.continuous.comp (g.contMDiff.continuous_tangentMap (mod_cast le_top))))
  · exact (g.symm.contMDiff.continuous_tangentMap (mod_cast le_top)).comp
      (Φ.symm.continuous.comp ((g.continuous.comp continuous_fst).prodMk continuous_snd))
  · have h := hΦl (g x)
    let L : E →L[ℝ] E := mfderiv J J g x
    exact ((IsLinearMap.mk' _ h).comp L.toLinearMap).isLinear

theorem subsingleton_homotopyGroup_of_homeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (g : X ≃ₜ Y) (i : ℕ) (x : X)
    (h : Subsingleton (HomotopyGroup.Pi i Y (g x))) : Subsingleton (HomotopyGroup.Pi i X x) := by
  refine ⟨fun a b => Quotient.inductionOn₂ a b fun p q => Quotient.sound ?_⟩
  have e := Quotient.exact (h.elim
    (Quotient.mk _ (Serre.genLoopMap (g : C(X, Y)) x p))
    (Quotient.mk _ (Serre.genLoopMap (g : C(X, Y)) x q)))
  have back (r : C(Fin i → unitInterval, X)) :
      (g.symm : C(Y, X)).comp ((g : C(X, Y)).comp r) = r :=
    ContinuousMap.ext fun t => g.symm_apply_apply _
  have h' := e.map fun H => H.compContinuousMap (g.symm : C(Y, X))
  change ContinuousMap.HomotopicRel ((g.symm : C(Y, X)).comp ((g : C(X, Y)).comp p.1))
    ((g.symm : C(Y, X)).comp ((g : C(X, Y)).comp q.1)) (Cube.boundary (Fin i)) at h'
  rwa [back, back] at h'

variable {n : ℕ} {M : CompactManifold.{0} (closedModel (n + 1))} (d : Disc M)

def Disc.ulift : Disc (uliftManifold.{u} M) where
  toFun := uliftDiffeomorph.{u} M ∘ d.toFun
  isSmoothOpenEmbedding :=
    ⟨(uliftDiffeomorph.{u} M).toHomeomorph.isOpenEmbedding.comp
      d.isSmoothOpenEmbedding.isOpenEmbedding,
      fun y => (d.isSmoothOpenEmbedding.isLocalDiffeomorph y).comp (closedModel (n + 1)) _
        ((uliftDiffeomorph.{u} M).isLocalDiffeomorph _)⟩

theorem Disc.mem_ulift_image (s : Set (EuclideanSpace ℝ (Fin (n + 1))))
    (x : uliftManifold.{u} M) :
    x ∈ (Disc.ulift.{u} d).toFun '' s ↔ (uliftDiffeomorph.{u} M).symm x ∈ d.toFun '' s := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, h⟩
    exact ⟨y, hy, (congrArg (uliftDiffeomorph.{u} M) h).trans
      ((uliftDiffeomorph.{u} M).apply_symm_apply x)⟩

def Disc.uliftExteriorHomeomorph : (Disc.ulift.{u} d).Exterior ≃ₜ d.Exterior where
  toFun x := ⟨(uliftDiffeomorph.{u} M).symm x.1,
    fun h => x.2 ((d.mem_ulift_image _ x.1).2 h)⟩
  invFun x := ⟨uliftDiffeomorph.{u} M x.1, fun h => x.2 (by
    have := (d.mem_ulift_image _ _).1 h
    rwa [(uliftDiffeomorph.{u} M).symm_apply_apply] at this)⟩
  left_inv x := Subtype.ext ((uliftDiffeomorph.{u} M).apply_symm_apply _)
  right_inv x := Subtype.ext ((uliftDiffeomorph.{u} M).symm_apply_apply _)
  continuous_toFun := ((uliftDiffeomorph.{u} M).symm.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((uliftDiffeomorph.{u} M).continuous.comp continuous_subtype_val).subtype_mk _

theorem Disc.ulift_chart (x y : (Disc.ulift.{u} d).Exterior)
    (hy : y ∈ (chartAt (ManifoldHalfSpace (n + 1)) x).source) :
    chartAt (ManifoldHalfSpace (n + 1)) x y =
      chartAt (ManifoldHalfSpace (n + 1)) (d.uliftExteriorHomeomorph x)
        (d.uliftExteriorHomeomorph y) ∧
      d.uliftExteriorHomeomorph y ∈
        (chartAt (ManifoldHalfSpace (n + 1)) (d.uliftExteriorHomeomorph x)).source := by
  have hcore (z : (Disc.ulift.{u} d).Exterior) :
      z.1 ∈ (Disc.ulift.{u} d).core ↔ (d.uliftExteriorHomeomorph z).1 ∈ d.core :=
    not_congr (d.mem_ulift_image _ z.1)
  have hinv (w : EuclideanSpace ℝ (Fin (n + 1))) :
      (Disc.ulift.{u} d).inverse ((Disc.ulift.{u} d).toFun w) = d.inverse (d.toFun w) := by
    rw [Disc.inverse_apply, Disc.inverse_apply]
  by_cases h : x.1 ∈ (Disc.ulift.{u} d).core
  · have e₁ : chartAt (ManifoldHalfSpace (n + 1)) x = (Disc.ulift.{u} d).interiorChart ⟨x.1, h⟩ :=
      dite_eq_left h
    have e₂ : chartAt (ManifoldHalfSpace (n + 1)) (d.uliftExteriorHomeomorph x) =
        d.interiorChart ⟨(d.uliftExteriorHomeomorph x).1, (hcore x).1 h⟩ :=
      dite_eq_left ((hcore x).1 h)
    rw [e₁] at hy
    rw [e₁, e₂]
    exact ⟨rfl, hy.1, (hcore y).1 hy.2⟩
  · have h' := mt (hcore x).2 h
    obtain ⟨z, -, hz⟩ := (Disc.ulift.{u} d).exists_sphere_of_notMem_core h
    have hx : (Disc.ulift.{u} d).inverse x.1 = d.inverse (d.uliftExteriorHomeomorph x).1 := by
      have hz' : (d.uliftExteriorHomeomorph x).1 = d.toFun z := by
        change (uliftDiffeomorph.{u} M).symm x.1 = d.toFun z
        rw [← hz]
        rfl
      rw [hz', ← hz, hinv]
    have e₁ : chartAt (ManifoldHalfSpace (n + 1)) x =
        (Disc.ulift.{u} d).polarChart (direction ((Disc.ulift.{u} d).inverse x.1)) := dite_eq_right h
    have e₂ : chartAt (ManifoldHalfSpace (n + 1)) (d.uliftExteriorHomeomorph x) =
        d.polarChart (direction ((Disc.ulift.{u} d).inverse x.1)) := by
      rw [hx]
      exact dite_eq_right h'
    rw [e₁] at hy
    rw [e₁, e₂]
    obtain ⟨w, hw, hwy⟩ := hy
    have hwy' : (d.uliftExteriorHomeomorph y).1 = d.toFun w := by
      change (uliftDiffeomorph.{u} M).symm y.1 = d.toFun w
      rw [← hwy]
      rfl
    refine ⟨?_, w, hw, hwy'.symm⟩
    change (manifoldModel (n + 1)).symm (polarForward _ ((Disc.ulift.{u} d).inverse y.1)) =
      (manifoldModel (n + 1)).symm
        (polarForward _ (d.inverse (d.uliftExteriorHomeomorph y).1))
    rw [hwy', ← hwy, hinv]

def Disc.uliftExteriorDiffeomorph :
    (Disc.ulift.{u} d).exterior ≃ₘ⟮manifoldModel (n + 1), manifoldModel (n + 1)⟯ d.exterior := by
  let g : (Disc.ulift.{u} d).exterior ≃ₜ d.exterior := d.uliftExteriorHomeomorph
  have source (x y : (Disc.ulift.{u} d).exterior)
      (hy : g y ∈ (chartAt (ManifoldHalfSpace (n + 1)) (g x)).source) :
      y ∈ (chartAt (ManifoldHalfSpace (n + 1)) x).source := by
    by_cases h : (g x).1 ∈ d.core
    · have h' : x.1 ∈ (Disc.ulift.{u} d).core := fun c => h ((d.mem_ulift_image _ _).1 c)
      rw [show chartAt (ManifoldHalfSpace (n + 1)) x =
        (Disc.ulift.{u} d).interiorChart ⟨x.1, h'⟩ from dite_eq_left h']
      rw [show chartAt (ManifoldHalfSpace (n + 1)) (g x) = d.interiorChart ⟨(g x).1, h⟩ from
        dite_eq_left h] at hy
      exact ⟨hy.1, fun c => hy.2 ((d.mem_ulift_image _ _).1 c)⟩
    · have h' : x.1 ∉ (Disc.ulift.{u} d).core := fun c => h fun a => c ((d.mem_ulift_image _ _).2 a)
      obtain ⟨z, -, hz⟩ := (Disc.ulift.{u} d).exists_sphere_of_notMem_core h'
      have hz' : (g x).1 = d.toFun z := by
        change (uliftDiffeomorph.{u} M).symm x.1 = d.toFun z
        rw [← hz]
        rfl
      have hx : d.inverse (g x).1 = (Disc.ulift.{u} d).inverse x.1 := by
        rw [hz', ← hz, Disc.inverse_apply, Disc.inverse_apply]
      rw [show chartAt (ManifoldHalfSpace (n + 1)) x =
        (Disc.ulift.{u} d).polarChart (direction ((Disc.ulift.{u} d).inverse x.1)) from dite_eq_right h']
      rw [show chartAt (ManifoldHalfSpace (n + 1)) (g x) =
        d.polarChart (direction (d.inverse (g x).1)) from dite_eq_right h, hx] at hy
      obtain ⟨w, hw, hwy⟩ := hy
      refine ⟨w, hw, ?_⟩
      exact (congrArg (uliftDiffeomorph.{u} M) hwy).trans
        ((uliftDiffeomorph.{u} M).apply_symm_apply y.1)
  refine ⟨g.toEquiv, fun x => ?_, fun x => ?_⟩
  · refine contMDiffAt_iff.2 ⟨g.continuous.continuousAt, ?_⟩
    refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [extChartAt_target_mem_nhdsWithin (I := manifoldModel (n + 1)) x] with w hw
      have hs := (extChartAt (manifoldModel (n + 1)) x).map_target hw
      rw [extChartAt_source] at hs
      refine (congrArg (manifoldModel (n + 1))
        (d.ulift_chart x _ hs).1.symm).trans ?_
      exact (extChartAt (manifoldModel (n + 1)) x).right_inv hw
    · refine (congrArg (extChartAt (manifoldModel (n + 1)) (g x) ∘ g)
        (extChartAt_to_inv x)).trans ?_
      exact congrArg (manifoldModel (n + 1))
        (d.ulift_chart x x (mem_chart_source _ x)).1.symm
  · obtain ⟨y, rfl⟩ := g.surjective x
    change ContMDiffAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ g.symm (g y)
    refine contMDiffAt_iff.2 ⟨g.symm.continuous.continuousAt, ?_⟩
    rw [g.symm_apply_apply]
    refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [extChartAt_target_mem_nhdsWithin (I := manifoldModel (n + 1)) (g y)]
        with w hw
      have hs := (extChartAt (manifoldModel (n + 1)) (g y)).map_target hw
      rw [extChartAt_source] at hs
      set z := (extChartAt (manifoldModel (n + 1)) (g y)).symm w with hz
      have hz' : g (g.symm z) = z := g.apply_symm_apply z
      have hm := source y (g.symm z) (hz'.symm ▸ hs)
      refine (congrArg (manifoldModel (n + 1)) (d.ulift_chart y _ hm).1).trans ?_
      change (manifoldModel (n + 1)) (chartAt (ManifoldHalfSpace (n + 1)) (g y) (g (g.symm z))) = w
      rw [hz']
      exact (extChartAt (manifoldModel (n + 1)) (g y)).right_inv hw
    · refine (congrArg (extChartAt (manifoldModel (n + 1)) y ∘ g.symm)
        (extChartAt_to_inv (g y))).trans ?_
      change extChartAt (manifoldModel (n + 1)) y (g.symm (g y)) = _
      rw [g.symm_apply_apply]
      exact congrArg (manifoldModel (n + 1)) (d.ulift_chart y y (mem_chart_source _ y)).1

theorem Disc.isParallelizable_ulift (h : IsParallelizable d.exterior) :
    IsParallelizable (Disc.ulift.{u} d).exterior :=
  isParallelizable_of_diffeomorph d.uliftExteriorDiffeomorph h

theorem Disc.isConnectedBelow_ulift {k : ℕ} (h : OddSurgery.IsConnectedBelow k d.exterior) :
    OddSurgery.IsConnectedBelow k (Disc.ulift.{u} d).exterior := by
  let g : (Disc.ulift.{u} d).exterior ≃ₜ d.exterior :=
    d.uliftExteriorHomeomorph
  have := h.1
  exact ⟨g.symm.surjective.pathConnectedSpace g.symm.continuous,
    fun i h0 hi x => subsingleton_homotopyGroup_of_homeomorph g i x (h.2 i h0 hi (g x))⟩

end Novikov.HomotopySphere.EvenSurgery.Closing
