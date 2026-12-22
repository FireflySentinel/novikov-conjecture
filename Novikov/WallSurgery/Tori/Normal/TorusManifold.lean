module

public import Novikov.WallSurgery.Tori.Basic
public import Novikov.ClosedFundamentalClass
public import Novikov.ClassifyingSupport
public import NovikovDefinitions.SmoothHirzebruchClass

@[expose] public section

noncomputable section

open Set Function Metric Topology CategoryTheory Opposite Convexity
open scoped Manifold ContDiff Simplicial unitInterval

namespace Novikov.WallSurgery.Tori

theorem isOpenQuotientMap_torusMk (d : ℕ) : IsOpenQuotientMap (torusMk (n := d)) :=
  IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk

def torusBase {d : ℕ} (x : Torus d) : Fin d → ℝ :=
  fun i => surjInv (QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℝ))) (x i) - 1 / 2

def torusBaseChart {d : ℕ} (a : Fin d → ℝ) : OpenPartialHomeomorph (Torus d) (Fin d → ℝ) :=
  (OpenPartialHomeomorph.pi fun i => AddCircle.openPartialHomeomorphCoe (1 : ℝ) (a i)).symm

theorem torusMk_torusBase {d : ℕ} (x : Torus d) (i : Fin d) :
    ((torusBase x i + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) = x i := by
  rw [torusBase, sub_add_cancel]
  exact surjInv_eq (QuotientAddGroup.mk_surjective (s := AddSubgroup.zmultiples (1 : ℝ))) (x i)

theorem mem_torusBaseChart_source {d : ℕ} (x : Torus d) : x ∈ (torusBaseChart (torusBase x)).source := by
  intro i _
  have h : x i = ((torusBase x i + 1 / 2 : ℝ) : AddCircle (1 : ℝ)) := (torusMk_torusBase x i).symm
  rw [h]
  refine (AddCircle.openPartialHomeomorphCoe (1 : ℝ) (torusBase x i)).map_source ?_
  change torusBase x i + 1 / 2 ∈ Ioo (torusBase x i) (torusBase x i + 1)
  constructor <;> linarith

instance torusChartedSpace (d : ℕ) : ChartedSpace (Fin d → ℝ) (Torus d) where
  atlas := range fun x : Torus d => torusBaseChart (torusBase x)
  chartAt x := torusBaseChart (torusBase x)
  mem_chart_source := mem_torusBaseChart_source
  chart_mem_atlas x := mem_range_self x

theorem torusMk_torusBaseChart {d : ℕ} (a : Fin d → ℝ) {x : Torus d} (hx : x ∈ (torusBaseChart a).source) :
    torusMk (torusBaseChart a x) = x :=
  (torusBaseChart a).left_inv hx

theorem torusTransition_eventually {d : ℕ} (a b : Fin d → ℝ) {z : Fin d → ℝ}
    (hz : z ∈ ((torusBaseChart a).symm.trans (torusBaseChart b)).source) :
    ∃ v : Fin d → ℝ, ∀ᶠ w in 𝓝 z, (torusBaseChart a).symm.trans (torusBaseChart b) w = w + v := by
  set T := (torusBaseChart a).symm.trans (torusBaseChart b) with hT
  refine ⟨T z - z, ?_⟩
  have mk : ∀ w ∈ T.source, torusMk (T w) = torusMk w := fun w hw =>
    torusMk_torusBaseChart b hw.2
  have int : ∀ w ∈ T.source, ∀ i, ∃ m : ℤ, (m : ℝ) = T w i - w i := by
    intro w hw i
    have h : ((T w i - w i : ℝ) : AddCircle (1 : ℝ)) = 0 := by
      rw [AddCircle.coe_sub]
      exact sub_eq_zero.mpr (congrFun (mk w hw) i)
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).1 h
    exact ⟨m, by simpa using hm⟩
  have cont : ContinuousAt (fun w => T w - w) z :=
    (T.continuousAt hz).sub continuousAt_id
  have near : ∀ᶠ w in 𝓝 z, dist (T w - w) (T z - z) < 1 :=
    cont.eventually (Metric.ball_mem_nhds _ one_pos)
  filter_upwards [near, T.open_source.mem_nhds hz] with w hw hs
  have e : T w - w = T z - z := by
    funext i
    obtain ⟨m, hm⟩ := int w hs i
    obtain ⟨m', hm'⟩ := int z hz i
    have h := (dist_le_pi_dist (T w - w) (T z - z) i).trans_lt hw
    rw [Pi.sub_apply, Pi.sub_apply, ← hm, ← hm', Int.dist_cast_real, Int.dist_eq] at h
    have h' : |m - m'| < 1 := by exact_mod_cast h
    have : m = m' := by
      have := Int.abs_lt_one_iff.mp h'
      omega
    change T w i - w i = T z i - z i
    rw [← hm, ← hm', this]
  rw [← e]
  abel

instance torusIsManifold (d : ℕ) : IsManifold 𝓘(ℝ, Fin d → ℝ) ∞ (Torus d) := by
  refine isManifold_of_contDiffOn 𝓘(ℝ, Fin d → ℝ) ∞ (Torus d) ?_
  rintro _ _ ⟨x, rfl⟩ ⟨x', rfl⟩
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id,
    Function.id_comp, range_id, inter_univ, preimage_id_eq, id_eq]
  intro z hz
  obtain ⟨v, hv⟩ := torusTransition_eventually (torusBase x) (torusBase x') hz
  refine (ContDiffAt.congr_of_eventuallyEq ?_ hv).contDiffWithinAt
  exact contDiffAt_id.add contDiffAt_const

theorem torus_positivelyOriented (d : ℕ) : PositivelyOriented d (Torus d) := by
  rintro _ ⟨x, rfl⟩ _ ⟨x', rfl⟩ z hz
  obtain ⟨v, hv⟩ := torusTransition_eventually (torusBase x) (torusBase x') hz
  rw [Filter.EventuallyEq.fderiv_eq (f := fun w => w + v) hv, fderiv_add_const, fderiv_fun_id]
  change 0 < LinearMap.det (LinearMap.id : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
  rw [LinearMap.det_id]
  exact one_pos

def torusManifold (d : ℕ) : ClosedOrientedManifold.{0} d where
  space := TopCat.of (Torus d)
  hausdorff := inferInstanceAs (T2Space (Torus d))
  compact := inferInstanceAs (CompactSpace (Torus d))
  secondCountable := inferInstanceAs (SecondCountableTopology (Torus d))
  charts := inferInstanceAs (ChartedSpace (Fin d → ℝ) (Torus d))
  fundamentalClass :=
    (exists_orientedIntegralFundamentalClass d (TopCat.of (Torus d))
      (torus_positivelyOriented d)).choose
  localOrientation :=
    (exists_orientedIntegralFundamentalClass d (TopCat.of (Torus d))
      (torus_positivelyOriented d)).choose_spec

theorem isSmoothAtlas_torusManifold (d : ℕ) :
    PontryaginDef.IsSmoothAtlas (torusManifold d) := torusIsManifold d

end Novikov.WallSurgery.Tori
