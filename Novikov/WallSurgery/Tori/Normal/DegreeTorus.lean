module

public import Novikov.WallSurgery.Tori.Normal.DegreeTower
public import Novikov.WallSurgery.Tori.Tools
public import Novikov.FundamentalClass
public import Novikov.CollaredFundamentalClass
public import Novikov.OrientationSign
public import OAI.Topology.LocalHomology

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori

open _root_.Set Function Metric Filter Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Topology.HomotopyGroup
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped unitInterval Manifold

section Torus

variable (n : ℕ)

theorem isOpenMap_torusMk : IsOpenMap (torusMk (n := n)) :=
  (IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk).isOpenMap

theorem exists_torusChart_translate (a b : Fin n → ℝ) {z : Fin n → ℝ}
    (hz : z ∈ ((torusChart a).trans (torusChart b).symm).source) :
    ∃ v : Fin n → ℝ, ∀ᶠ w in 𝓝 z, (torusChart a).trans (torusChart b).symm w = w + v := by
  set T := (torusChart a).trans (torusChart b).symm with hT
  have hm (w : Fin n → ℝ) (hw : w ∈ T.source) (i : Fin n) : ∃ m : ℤ, T w i = w i + m := by
    have h : torusMk (T w) = torusMk w := (torusChart b).right_inv hw.2
    exact (torusMk_eq_iff _ _).1 h i
  refine ⟨T z - z, ?_⟩
  have hs : T.source ∈ 𝓝 z := T.open_source.mem_nhds hz
  have hc : ContinuousAt (fun w => T w - w) z := (T.continuousAt hz).sub continuousAt_id
  filter_upwards [hs, hc.preimage_mem_nhds (ball_mem_nhds _ one_pos)] with w hw hd
  have h : T w - w = T z - z := by
    funext i
    obtain ⟨k, hk⟩ := hm w hw i
    obtain ⟨l, hl⟩ := hm z hz i
    have h₁ : dist (T w i - w i) (T z i - z i) < 1 :=
      (dist_le_pi_dist (T w - w) (T z - z) i).trans_lt hd
    rw [hk, hl, add_sub_cancel_left, add_sub_cancel_left, Real.dist_eq] at h₁
    have h₂ : k = l := by
      have : |k - l| < 1 := by exact_mod_cast h₁
      exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 this)
    change T w i - w i = T z i - z i
    rw [hk, hl, h₂, add_sub_cancel_left, add_sub_cancel_left]
  rw [← h, add_sub_cancel]

theorem isOpenEmbedding_torusMk_ball :
    IsOpenEmbedding (torusMk ∘ OpenPartialHomeomorph.univBall (0 : Fin n → ℝ) (1 / 4)) := by
  set r := OpenPartialHomeomorph.univBall (0 : Fin n → ℝ) (1 / 4) with hr
  have hs : r.source = univ := OpenPartialHomeomorph.univBall_source _ _
  have hro : IsOpenEmbedding r := r.isOpenEmbedding hs
  have hb (u : Fin n → ℝ) : ‖r u‖ < 1 / 4 := by
    have h := r.map_source (hs.symm ▸ mem_univ u)
    rwa [OpenPartialHomeomorph.univBall_target (0 : Fin n → ℝ) (by norm_num : (0 : ℝ) < 1 / 4),
      mem_ball_zero_iff] at h
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    ((continuous_torusMk n).comp hro.continuous) (fun u u' h => hro.injective ?_)
    ((isOpenMap_torusMk n).comp hro.isOpenMap)
  funext i
  obtain ⟨k, hk⟩ := (torusMk_eq_iff _ _).1 h i
  have h₁ : |(k : ℝ)| < 1 := by
    have h₂ := (norm_le_pi_norm (r u) i).trans_lt (hb u)
    have h₃ := (norm_le_pi_norm (r u') i).trans_lt (hb u')
    rw [Real.norm_eq_abs, abs_lt] at h₂ h₃
    rw [abs_lt]
    constructor <;> linarith [h₂.1, h₂.2, h₃.1, h₃.2]
  have h₄ : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h₁)
  rw [h₄, Int.cast_zero, add_zero] at hk
  exact hk

def torusNear (t : Torus n) : C(Fin n → ℝ, Torus n) :=
  ⟨fun u => t + torusMk (OpenPartialHomeomorph.univBall (0 : Fin n → ℝ) (1 / 4) u),
    continuous_const.add (isOpenEmbedding_torusMk_ball n).continuous⟩

theorem torusNear_zero (t : Torus n) : torusNear n t 0 = t := by
  change t + torusMk (OpenPartialHomeomorph.univBall (0 : Fin n → ℝ) (1 / 4) 0) = t
  rw [OpenPartialHomeomorph.univBall_apply_zero]
  exact add_zero t

theorem isOpenEmbedding_torusNear (t : Torus n) : IsOpenEmbedding (torusNear n t) :=
  (Homeomorph.addLeft t).isOpenEmbedding.comp (isOpenEmbedding_torusMk_ball n)

variable (K : ℕ)

def nearChart (t : Torus n) : C(Fin (K + n) → ℝ, Torus n × Fibre K) :=
  ⟨fun v => (torusNear n t (splitHomeo K n v).1, toFibre K (splitHomeo K n v).2),
    ((torusNear n t).continuous.comp (continuous_fst.comp (splitHomeo K n).continuous)).prodMk
      ((toFibre K).continuous.comp (continuous_snd.comp (splitHomeo K n).continuous))⟩

theorem isOpenEmbedding_nearChart (t : Torus n) : IsOpenEmbedding (nearChart n K t) :=
  ((isOpenEmbedding_torusNear n t).prodMap (toFibre K).toHomeomorph.isOpenEmbedding).comp
    (splitHomeo K n).toHomeomorph.isOpenEmbedding

def nearPoint (t : Torus n) : C(Fin (K + n) → ℝ, OnePoint (Torus n × Fibre K)) :=
  ⟨fun v => (nearChart n K t v : OnePoint (Torus n × Fibre K)),
    OnePoint.continuous_coe.comp (nearChart n K t).continuous⟩

theorem isOpenEmbedding_nearPoint (t : Torus n) : IsOpenEmbedding (nearPoint n K t) :=
  OnePoint.isOpenEmbedding_coe.comp (isOpenEmbedding_nearChart n K t)

theorem nearChart_split (t : Torus n) (w : Fibre K) :
    nearChart n K t ((splitHomeo K n).symm (0, (toFibre K).symm w)) = (t, w) := by
  change (torusNear n t (splitHomeo K n ((splitHomeo K n).symm (0, (toFibre K).symm w))).1,
    toFibre K (splitHomeo K n ((splitHomeo K n).symm (0, (toFibre K).symm w))).2) = (t, w)
  rw [ContinuousLinearEquiv.apply_symm_apply, torusNear_zero,
    ContinuousLinearEquiv.apply_symm_apply]

theorem nearChart_zero (t : Torus n) : nearChart n K t 0 = (t, 0) := by
  have h := nearChart_split n K t 0
  rwa [map_zero, Prod.mk_zero_zero, map_zero] at h

theorem bijective_res_near (t : Torus n) (C : Set (Fin (K + n) → ℝ)) (hC : IsCompact C)
    (hCc : Convex ℝ C) (x : Fin (K + n) → ℝ) (hx : x ∈ C)
    (h : MapsTo (ContinuousMap.id (OnePoint (Torus n × Fibre K))) (nearPoint n K t '' C)ᶜ
      {nearPoint n K t x}ᶜ) (N : ℕ) :
    Bijective (relMap (ContinuousMap.id (OnePoint (Torus n × Fibre K))) h N) := by
  have w : (nearPoint n K t '' C)ᶜ ⊆ {nearPoint n K t x}ᶜ := h
  unfold relMap
  rw [Relative.inducedMap_id ℤ w]
  exact OAI.Topology.LocalHomology.HomologyWithSupport.quasiIso_of_convex ℤ
    ⟨nearPoint n K t, isOpenEmbedding_nearPoint n K t⟩ hC hCc hx w N

def chartSpace : ((Fin n → ℝ) × Fibre K) ≃L[ℝ] (Fin (K + n) → ℝ) :=
  ContinuousLinearEquiv.ofFinrankEq (by
    rw [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_fin_fun,
      Module.finrank_fin_fun, Nat.add_comm])

def productChart (a : Fin n → ℝ) :
    OpenPartialHomeomorph (Torus n × Fibre K) (Fin (K + n) → ℝ) :=
  ((torusChart a).symm.prod (OpenPartialHomeomorph.refl (Fibre K))).transHomeomorph
    (chartSpace n K).toHomeomorph

theorem exists_mem_productChart (p : Torus n × Fibre K) :
    ∃ a : Fin n → ℝ, p ∈ (productChart n K a).source := by
  choose r hr using fun i => QuotientAddGroup.mk_surjective (p.1 i)
  refine ⟨fun i => r i - 1 / 2, ?_, mem_univ _⟩
  have h : r ∈ (torusChart fun i => r i - 1 / 2).source := fun i _ =>
    ⟨by linarith, by linarith⟩
  have e : torusChart (fun i => r i - 1 / 2) r = p.1 := funext hr
  exact e ▸ (torusChart fun i => r i - 1 / 2).map_source h

@[implicit_reducible]
def productCharted : ChartedSpace (Fin (K + n) → ℝ) (Torus n × Fibre K) where
  atlas := range (productChart n K)
  chartAt p := productChart n K (exists_mem_productChart n K p).choose
  mem_chart_source p := (exists_mem_productChart n K p).choose_spec
  chart_mem_atlas _ := mem_range_self _

theorem productCharted_positivelyOriented :
    letI := productCharted n K
    PositivelyOriented (K + n) (Torus n × Fibre K) := by
  let := productCharted n K
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ z hz
  have hz' : ((chartSpace n K).symm z).1 ∈ ((torusChart a).trans (torusChart b).symm).source :=
    ⟨hz.1.1, hz.2.1⟩
  obtain ⟨v, hv⟩ := exists_torusChart_translate n a b hz'
  have hc : Continuous fun w => ((chartSpace n K).symm w).1 :=
    continuous_fst.comp (chartSpace n K).symm.continuous
  have he : ((productChart n K a).symm.trans (productChart n K b) :
      (Fin (K + n) → ℝ) → (Fin (K + n) → ℝ)) =ᶠ[𝓝 z] fun w => w + chartSpace n K (v, 0) := by
    filter_upwards [hc.continuousAt.eventually hv] with w hw
    change chartSpace n K ((torusChart a).trans (torusChart b).symm ((chartSpace n K).symm w).1,
      ((chartSpace n K).symm w).2) = _
    rw [hw]
    conv_rhs => rw [← (chartSpace n K).apply_symm_apply w]
    rw [← map_add]
    exact congrArg _ (Prod.ext rfl (add_zero _).symm)
  rw [he.fderiv_eq, fderiv_add_const, fderiv_fun_id]
  change 0 < LinearMap.det (LinearMap.id : (Fin (K + n) → ℝ) →ₗ[ℝ] (Fin (K + n) → ℝ))
  rw [LinearMap.det_id]
  exact one_pos

end Torus

end Novikov.WallSurgery.Tori
