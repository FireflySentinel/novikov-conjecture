module

public import Novikov.SmoothCobordism.Rearrange.Orbits
public import Novikov.SmoothCobordism.Slide.Critical
public import Novikov.SmoothCobordism.Slide.MorseReverse
public import Novikov.SmoothCobordism.Trajectory
import Novikov.SmoothCobordism.MorseExistence.Quadrant
import Novikov.SmoothCobordism.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Level

universe u

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem isSmoothEmbedding_slice {d m : ℕ} (hd : 1 ≤ d) (hdm : d + m = k + 1)
    {L : Type u} [TopologicalSpace L] [T2Space L] [ChartedSpace (ManifoldHalfSpace (k + 1)) L]
    [IsManifold (manifoldModel (k + 1)) ∞ L]
    {H : HandleSphere (d + 1) × EuclideanSpace ℝ (Fin m) → L}
    (hH : IsSmoothOpenEmbedding ((𝓡 d).prod (𝓡 m)) (manifoldModel (k + 1)) H) :
    Manifold.IsSmoothEmbedding (𝓡 d) (manifoldModel (k + 1)) ∞
      (fun s : HandleSphere (d + 1) => H (s, 0)) := by
  classical
  have hinj : Injective (fun s : HandleSphere (d + 1) => H (s, 0)) := fun s t h =>
    (Prod.ext_iff.mp (hH.isOpenEmbedding.injective h)).1
  have hcont : Continuous (fun s : HandleSphere (d + 1) => H (s, 0)) :=
    hH.isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const)
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : CompactSpace (HandleSphere (d + 1)) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  refine ⟨?_, hcont.isClosedEmbedding hinj |>.isEmbedding⟩
  set I := manifoldModel (k + 1) with hI
  have key : ∀ s₀ : HandleSphere (d + 1), Manifold.IsImmersionAtOfComplement
      (EuclideanSpace ℝ (Fin m)) (𝓡 d) I ∞ (fun s : HandleSphere (d + 1) => H (s, 0)) s₀ := by
    intro s₀
    have : Nonempty (HandleSphere (d + 1)) := ⟨s₀⟩
    set e1 : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] (Fin (k + 1) → ℝ) :=
      (((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin d => ℝ).prodCongr
        (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin m => ℝ)).toLinearEquiv.trans
        ((LinearEquiv.sumArrowLequivProdArrow (Fin d) (Fin m) ℝ ℝ).symm.trans
          (LinearEquiv.funCongrLeft ℝ ℝ
            (finSumFinEquiv.trans (finCongr hdm)).symm))).toContinuousLinearEquiv with he1
    have he10 : ∀ (u : EuclideanSpace ℝ (Fin d)) (w : EuclideanSpace ℝ (Fin m)),
        e1 (u, w) 0 = u ⟨0, hd⟩ := by
      intro u w
      have h : (finSumFinEquiv.trans (finCongr hdm)).symm (0 : Fin (k + 1)) =
          Sum.inl ⟨0, hd⟩ := by
        rw [Equiv.symm_apply_eq]
        exact Fin.ext (by simp)
      change Sum.elim (fun i => u i) (fun j => w j)
        ((finSumFinEquiv.trans (finCongr hdm)).symm (0 : Fin (k + 1))) = _
      rw [h]
      rfl
    set χ := chartAt (EuclideanSpace ℝ (Fin d)) s₀ with hχ
    set v : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1 - χ s₀ with hv
    set χ' : OpenPartialHomeomorph (HandleSphere (d + 1)) (EuclideanSpace ℝ (Fin d)) :=
      χ.transHomeomorph (Homeomorph.addRight v) with hχ'
    have hχ'a : ∀ s, χ' s = χ s + v := fun s => rfl
    have hχ'max : χ' ∈ IsManifold.maximalAtlas (𝓡 d) ∞ (HandleSphere (d + 1)) := by
      refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn χ' ?_ ?_
      · have h1 : ContMDiffOn (𝓡 d) (𝓡 d) ∞ χ χ.source :=
          contMDiffOn_chart (I := 𝓡 d) (x := s₀)
        exact (show ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin d) => u + v by
          fun_prop).contMDiff.comp_contMDiffOn h1
      · have h1 : ContMDiffOn (𝓡 d) (𝓡 d) ∞ χ.symm χ.target :=
          contMDiffOn_chart_symm (I := 𝓡 d) (x := s₀)
        have h2 : ContMDiffOn (𝓡 d) (𝓡 d) ∞ (fun u : EuclideanSpace ℝ (Fin d) => u + -v)
            χ'.target :=
          (show ContDiff ℝ ∞ fun u : EuclideanSpace ℝ (Fin d) => u + -v by
            fun_prop).contMDiff.contMDiffOn
        exact h1.comp h2 fun u hu => hu
    set Hh := hH.isOpenEmbedding.toOpenPartialHomeomorph H with hHh
    have hHinv : ContMDiffOn I ((𝓡 d).prod (𝓡 m)) ∞ Hh.symm (range H) := by
      rintro _ ⟨z, rfl⟩
      have hz := hH.isLocalDiffeomorph z
      refine ((hz.contMDiffOn_localInverse.contMDiffAt
        (hz.localInverse_open_source.mem_nhds hz.localInverse_mem_source)).congr_of_eventuallyEq
          ?_).contMDiffWithinAt
      filter_upwards [hz.localInverse_open_source.mem_nhds hz.localInverse_mem_source] with y hy
      have h1 : H (hz.localInverse y) = y := hz.localInverse_right_inv hy
      conv_lhs => rw [← h1]
      exact hH.isOpenEmbedding.toOpenPartialHomeomorph_left_inv
    set O : Set L := range H ∩ Hh.symm ⁻¹' (χ.source ×ˢ univ) with hO
    have hOo : IsOpen O :=
      hHinv.continuousOn.isOpen_inter_preimage hH.isOpenEmbedding.isOpen_range
        (χ.open_source.prod isOpen_univ)
    set Φ : L → ManifoldHalfSpace (k + 1) :=
      fun z => I.symm (e1 (χ' (Hh.symm z).1, (Hh.symm z).2)) with hΦ
    set Ψ : ManifoldHalfSpace (k + 1) → L :=
      fun y => H (χ'.symm (e1.symm (I y)).1, (e1.symm (I y)).2) with hΨ
    set P : Set L := O ∩ (fun z => e1 (χ' (Hh.symm z).1, (Hh.symm z).2)) ⁻¹' {w | 0 < w 0}
      with hP
    have hcoord : ContinuousOn (fun z => e1 (χ' (Hh.symm z).1, (Hh.symm z).2)) O := by
      refine e1.continuous.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
      · exact χ'.continuousOn.comp (continuous_fst.comp_continuousOn
          (hHinv.continuousOn.mono inter_subset_left)) fun z hz => hz.2.1
      · exact continuous_snd.comp_continuousOn (hHinv.continuousOn.mono inter_subset_left)
    have hPo : IsOpen P :=
      hcoord.isOpen_inter_preimage hOo (isOpen_lt continuous_const (continuous_apply 0))
    have hrange : ∀ w : Fin (k + 1) → ℝ, 0 < w 0 → w ∈ range I := fun w hw => by
      rw [hI, MorseExistence.range_manifoldModel]
      exact le_of_lt hw
    set Q : Set (ManifoldHalfSpace (k + 1)) := {y | (e1.symm (I y)).1 ∈ χ'.target ∧ 0 < I y 0}
      with hQ
    have hQo : IsOpen Q := by
      have h1 : Continuous fun y : ManifoldHalfSpace (k + 1) => (e1.symm (I y)).1 :=
        continuous_fst.comp (e1.symm.continuous.comp I.continuous)
      exact (χ'.open_target.preimage h1).inter
        (isOpen_lt continuous_const ((continuous_apply 0).comp I.continuous))
    have hHs : ∀ z, Hh.symm (H z) = z := fun z =>
      hH.isOpenEmbedding.toOpenPartialHomeomorph_left_inv
    have hΦval : ∀ z ∈ P, I (Φ z) = e1 (χ' (Hh.symm z).1, (Hh.symm z).2) := fun z hz =>
      I.right_inv (hrange _ hz.2)
    have hΦΨ : ∀ z ∈ P, Φ z ∈ Q ∧ Ψ (Φ z) = z := by
      intro z hz
      have h1 := hΦval z hz
      have h2 : e1.symm (I (Φ z)) = (χ' (Hh.symm z).1, (Hh.symm z).2) := by
        rw [h1, e1.symm_apply_apply]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [h2]
        exact χ'.map_source hz.1.2.1
      · rw [h1]
        exact hz.2
      · change H (χ'.symm (e1.symm (I (Φ z))).1, (e1.symm (I (Φ z))).2) = z
        rw [h2]
        change H (χ'.symm (χ' (Hh.symm z).1), (Hh.symm z).2) = z
        rw [χ'.left_inv hz.1.2.1, Prod.mk.eta]
        obtain ⟨w, rfl⟩ := hz.1.1
        rw [hHs]
    set R : Set (ManifoldHalfSpace (k + 1)) := Q ∩ Ψ ⁻¹' P with hR
    have hΨc : ContinuousOn Ψ Q := by
      refine hH.isOpenEmbedding.continuous.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
      · exact χ'.continuousOn_symm.comp (continuous_fst.comp (e1.symm.continuous.comp
          I.continuous)).continuousOn fun y hy => hy.1
      · exact (continuous_snd.comp (e1.symm.continuous.comp I.continuous)).continuousOn
    have hRo : IsOpen R := hΨc.isOpen_inter_preimage hQo hPo
    have hΨΦ : ∀ y ∈ R, Φ (Ψ y) = y := by
      intro y hy
      have h1 : Hh.symm (Ψ y) = (χ'.symm (e1.symm (I y)).1, (e1.symm (I y)).2) := hHs _
      change I.symm (e1 (χ' (Hh.symm (Ψ y)).1, (Hh.symm (Ψ y)).2)) = y
      rw [h1]
      change I.symm (e1 (χ' (χ'.symm (e1.symm (I y)).1), (e1.symm (I y)).2)) = y
      rw [χ'.right_inv hy.1.1, Prod.mk.eta, e1.apply_symm_apply, I.left_inv]
    set S : Set L := P ∩ Φ ⁻¹' R with hS
    have hΦc : ContinuousOn Φ P :=
      I.continuous_symm.comp_continuousOn (hcoord.mono inter_subset_left)
    have hSo : IsOpen S := hΦc.isOpen_inter_preimage hPo hRo
    set Θ : OpenPartialHomeomorph L (ManifoldHalfSpace (k + 1)) :=
      { toFun := Φ
        invFun := Ψ
        source := S
        target := R
        map_source' := fun z hz => hz.2
        map_target' := fun y hy => ⟨hy.2, by rw [mem_preimage, hΨΦ y hy]; exact hy⟩
        left_inv' := fun z hz => (hΦΨ z hz.1).2
        right_inv' := fun y hy => hΨΦ y hy
        open_source := hSo
        open_target := hRo
        continuousOn_toFun := hΦc.mono inter_subset_left
        continuousOn_invFun := hΨc.mono inter_subset_left } with hΘ
    have hΘmax : Θ ∈ IsManifold.maximalAtlas I ∞ L := by
      refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn Θ ?_ ?_
      · have h1 : ContMDiffOn I ((𝓡 d).prod (𝓡 m)) ∞ Hh.symm S :=
          hHinv.mono fun z hz => hz.1.1.1
        have h2 : ContMDiffOn I (𝓡 d) ∞ (fun z => χ' (Hh.symm z).1) S :=
          (contMDiffOn_of_mem_maximalAtlas hχ'max).comp
            (contMDiff_fst.comp_contMDiffOn h1) fun z hz => hz.1.1.2.1
        have h3 : ContMDiffOn I (𝓡 m) ∞ (fun z => (Hh.symm z).2) S :=
          contMDiff_snd.comp_contMDiffOn h1
        have h4 : ContMDiffOn I 𝓘(ℝ, Fin (k + 1) → ℝ) ∞
            (fun z => e1 (χ' (Hh.symm z).1, (Hh.symm z).2)) S :=
          e1.toContinuousLinearMap.contMDiff.comp_contMDiffOn (h2.prodMk_space h3)
        exact I.contMDiffOn_symm.comp h4 fun z hz => hrange _ hz.1.2
      · have h1 : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m)) ∞
            (fun y => e1.symm (I y)) R :=
          (e1.symm.toContinuousLinearMap.contMDiff.comp I.contMDiff).contMDiffOn
        have h2 : ContMDiffOn I (𝓡 d) ∞ (fun y => χ'.symm (e1.symm (I y)).1) R :=
          (contMDiffOn_symm_of_mem_maximalAtlas hχ'max).comp
            ((contDiff_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))
              (F := EuclideanSpace ℝ (Fin m))).contMDiff.comp_contMDiffOn h1)
            fun y hy => hy.1.1
        have h3 : ContMDiffOn I (𝓡 m) ∞ (fun y => (e1.symm (I y)).2) R :=
          (contDiff_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin d))
            (F := EuclideanSpace ℝ (Fin m))).contMDiff.comp_contMDiffOn h1
        exact hH.isLocalDiffeomorph.contMDiff.comp_contMDiffOn (h2.prodMk h3)
    have hbase : χ' s₀ = EuclideanSpace.single ⟨0, hd⟩ 1 := by
      rw [hχ'a, hv]
      abel
    have hs₀χ : s₀ ∈ χ.source := mem_chart_source _ s₀
    have hP0 : H (s₀, 0) ∈ P := by
      refine ⟨⟨mem_range_self _, ?_⟩, ?_⟩
      · rw [mem_preimage, hHs]
        exact ⟨hs₀χ, mem_univ _⟩
      · change 0 < e1 (χ' (Hh.symm (H (s₀, 0))).1, (Hh.symm (H (s₀, 0))).2) 0
        rw [hHs, he10, hbase]
        simp
    have hS0 : H (s₀, 0) ∈ Θ.source := by
      refine ⟨hP0, (hΦΨ _ hP0).1, ?_⟩
      rw [mem_preimage, (hΦΨ _ hP0).2]
      exact hP0
    set D : Set (HandleSphere (d + 1)) := χ.source ∩ (fun s => H (s, 0)) ⁻¹' Θ.source with hD
    have hDo : IsOpen D := χ.open_source.inter (Θ.open_source.preimage hcont)
    set χ'' := χ'.restr D with hχ''
    refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hcont.continuousAt e1 χ'' Θ
      (show s₀ ∈ χ'.source ∩ interior D by rw [hDo.interior_eq]; exact ⟨hs₀χ, hs₀χ, hS0⟩) hS0
      (restr_mem_maximalAtlas (contDiffGroupoid ∞ (𝓡 d)) hχ'max hDo) hΘmax
      ?_
    intro u hu
    rw [χ''.extend_target] at hu
    have hu' : u ∈ χ''.target := by simpa using hu.1
    have hsD : χ''.symm u ∈ D := interior_subset (χ''.map_target hu').2
    have hχu : χ' (χ''.symm u) = u := χ''.right_inv hu'
    have hPs : H (χ''.symm u, 0) ∈ P := hsD.2.1
    change I (Θ (H (χ''.symm u, 0))) = e1 (u, 0)
    change I (Φ (H (χ''.symm u, 0))) = e1 (u, 0)
    rw [hΦval _ hPs, hHs]
    change e1 (χ' (χ''.symm u), 0) = e1 (u, 0)
    rw [hχu]
  exact Manifold.IsImmersionOfComplement.isImmersion (F := EuclideanSpace ℝ (Fin m)) key

theorem exists_level_time (ξ : f.GradientLikeField) {b : ℝ} {x : c.total}
    (hx : f x ∈ Ioo (0 : ℝ) 1) (hc : x ∉ f.criticalPoints) {t t' : ℝ}
    (ht : f (flow ξ t x) = b) (ht' : f (flow ξ t' x) = b) : t = t' :=
  (strictMono_value_flow ξ hx hc).injective (ht.trans ht'.symm)

def hitSet (ξ : f.GradientLikeField) (b : ℝ) : Set c.total :=
  {x | f x ∈ Ioo (0 : ℝ) 1 ∧ x ∉ f.criticalPoints ∧ ∃ t, f (flow ξ t x) = b}

def hitTime (ξ : f.GradientLikeField) (b : ℝ) (x : c.total) : ℝ :=
  Classical.epsilon fun t => f (flow ξ t x) = b

def hitPoint (ξ : f.GradientLikeField) (b : ℝ) (x : c.total) : c.total :=
  flow ξ (hitTime ξ b x) x

theorem value_hitPoint {ξ : f.GradientLikeField} {b : ℝ} {x : c.total} (hx : x ∈ hitSet ξ b) :
    f (hitPoint ξ b x) = b :=
  Classical.epsilon_spec hx.2.2

theorem hitTime_eq {ξ : f.GradientLikeField} {b : ℝ} {x : c.total} (hx : x ∈ hitSet ξ b) {t : ℝ}
    (ht : f (flow ξ t x) = b) : hitTime ξ b x = t :=
  exists_level_time ξ hx.1 hx.2.1 (value_hitPoint hx) ht

theorem hitSet_local (ξ : f.GradientLikeField) {b : ℝ} {x : c.total} (hx : x ∈ hitSet ξ b) :
    ∃ U : Set c.total, IsOpen U ∧ x ∈ U ∧ U ⊆ hitSet ξ b ∧
      ContMDiffOn (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ (hitPoint ξ b) U := by
  have hc : flow ξ (hitTime ξ b x) x ∉ f.criticalPoints :=
    flow_notMem_criticalPoints ξ hx.2.1 _
  obtain ⟨U, hUo, hxU, τ, -, hτs, hτv⟩ := exists_hit ξ hx.1 hc
  set W : Set c.total := U ∩ (f ⁻¹' Ioo (0 : ℝ) 1 ∩ f.criticalPointsᶜ) with hW
  have hWo : IsOpen W :=
    hUo.inter ((isOpen_Ioo.preimage f.contMDiff.continuous).inter
      ξ.isClosed_criticalPoints.isOpen_compl)
  have hval : ∀ y ∈ W, f (flow ξ (τ y) y) = b := fun y hy => by
    rw [hτv y hy.1]
    exact value_hitPoint hx
  have hsub : W ⊆ hitSet ξ b := fun y hy => ⟨hy.2.1, hy.2.2, τ y, hval y hy⟩
  refine ⟨W, hWo, ⟨hxU, hx.1, hx.2.1⟩, hsub, ?_⟩
  have h : ContMDiffOn (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞
      (fun y => uncurry (flow ξ) (τ y, y)) W :=
    (contMDiff_flow ξ).comp_contMDiffOn
      ((hτs.mono inter_subset_left).prodMk contMDiffOn_id)
  refine h.congr fun y hy => ?_
  change flow ξ (hitTime ξ b y) y = flow ξ (τ y) y
  rw [hitTime_eq (hsub hy) (hval y hy)]

theorem isOpen_hitSet (ξ : f.GradientLikeField) (b : ℝ) : IsOpen (hitSet ξ b) := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  obtain ⟨U, hUo, hxU, hUs, -⟩ := hitSet_local ξ hx
  exact mem_of_superset (hUo.mem_nhds hxU) hUs

theorem contMDiffOn_hitPoint (ξ : f.GradientLikeField) (b : ℝ) :
    ContMDiffOn (cobordismModel (k + 1)) (cobordismModel (k + 1)) ∞ (hitPoint ξ b)
      (hitSet ξ b) := by
  intro x hx
  obtain ⟨U, hUo, hxU, -, hs⟩ := hitSet_local ξ hx
  exact ((hs x hxU).contMDiffAt (hUo.mem_nhds hxU)).contMDiffWithinAt

theorem hitPoint_hitPoint {ξ : f.GradientLikeField} {b b' : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1)
    {x : c.total} (hx : x ∈ hitSet ξ b) (hxb : f x = b') :
    hitPoint ξ b x ∈ hitSet ξ b' ∧ hitPoint ξ b' (hitPoint ξ b x) = x := by
  have hv := value_hitPoint hx
  have hback : f (flow ξ (-hitTime ξ b x) (hitPoint ξ b x)) = b' := by
    change f (flow ξ (-hitTime ξ b x) (flow ξ (hitTime ξ b x) x)) = b'
    rw [flow_neg_flow]
    exact hxb
  have hmem : hitPoint ξ b x ∈ hitSet ξ b' :=
    ⟨hv.symm ▸ hb, flow_notMem_criticalPoints ξ hx.2.1 _, _, hback⟩
  refine ⟨hmem, ?_⟩
  change flow ξ (hitTime ξ b' (hitPoint ξ b x)) (hitPoint ξ b x) = x
  rw [hitTime_eq hmem hback]
  exact flow_neg_flow ξ _ x

theorem tendsto_flow_flow_iff (ξ : f.GradientLikeField) (s : ℝ) (x p : c.total) :
    Tendsto (fun t => flow ξ t (flow ξ s x)) atTop (𝓝 p) ↔
      Tendsto (fun t => flow ξ t x) atTop (𝓝 p) := by
  have h1 : (fun t => flow ξ t (flow ξ s x)) = (fun t => flow ξ t x) ∘ fun t => t + s :=
    funext fun t => flow_flow ξ t s x
  rw [h1, ← tendsto_map'_iff, map_add_atTop_eq]

theorem exists_value_eq_of_lt {ξ : f.GradientLikeField} {x : c.total} {b t₁ t₂ : ℝ}
    (h₁ : f (flow ξ t₁ x) ≤ b) (h₂ : b ≤ f (flow ξ t₂ x)) : ∃ t, f (flow ξ t x) = b := by
  have hc : Continuous fun t => f (flow ξ t x) :=
    f.contMDiff.continuous.comp (continuous_flow_time ξ x)
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨t₁, h₁⟩ ⟨t₂, h₂⟩
  exact ⟨t, ht⟩

structure ModelDisc (ξ : f.GradientLikeField) (p : c.total) (l : ℕ) where
  radius : ℝ
  radius_pos : 0 < radius
  toFun : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l)) → c.total
  inv : c.total → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l))
  domain : Set (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l)))
  isOpen_domain : IsOpen domain
  mem_domain : ∀ z, ‖z.1‖ ≤ 2 * radius → ‖z.2‖ ≤ 2 * radius → z ∈ domain
  apply_zero : toFun 0 = p
  isOpen_image : IsOpen (toFun '' domain)
  inv_apply : ∀ z ∈ domain, inv (toFun z) = z
  apply_inv : ∀ y ∈ toFun '' domain, inv y ∈ domain ∧ toFun (inv y) = y
  contMDiffOn : ContMDiffOn
    𝓘(ℝ, EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l)))
    (cobordismModel (k + 1)) ∞ toFun domain
  contMDiffOn_inv : ContMDiffOn (cobordismModel (k + 1))
    𝓘(ℝ, EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l))) ∞ inv (toFun '' domain)
  value : ∀ z ∈ domain, f (toFun z) = f p - ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2
  field : ∀ z ∈ domain,
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l)))
      (cobordismModel (k + 1)) toFun z (-z.1, z.2) = ξ.toFun (toFun z)

theorem nonempty_modelDisc (ξ : f.GradientLikeField) {p : c.total} {l : ℕ}
    (hp : p ∈ ξ.criticalOfIndex l) : Nonempty (ModelDisc ξ p l) := by
  classical
  obtain ⟨hpc, hl⟩ := hp
  obtain ⟨C⟩ := ξ.criticalChart p hpc
  have hCl : C.index = l := (CriticalChart.index_eq_index ξ C hpc).trans hl
  subst hCl
  set I := cobordismModel (k + 1) with hI
  set toFun : EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index)) →
      c.total := fun z => if h : z ∈ C.domain then C.toFun ⟨z, h⟩ else p with htoFun
  have hap : ∀ z (h : z ∈ C.domain), toFun z = C.toFun ⟨z, h⟩ := fun z h => dite_eq_left h
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp C.domain.isOpen 0 C.zero_mem
  have hmem : ∀ z : EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index)),
      ‖z.1‖ ≤ 2 * (r / 3) → ‖z.2‖ ≤ 2 * (r / 3) → z ∈ C.domain := by
    intro z h1 h2
    refine hball ?_
    rw [mem_ball_zero_iff, Prod.norm_def]
    exact max_lt (by linarith) (by linarith)
  have himage : toFun '' C.domain = range C.toFun := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, (hap z hz).symm⟩
    · rintro ⟨⟨z, hz⟩, rfl⟩
      exact ⟨z, hz, hap z hz⟩
  have hemb := C.isSmoothOpenEmbedding.isOpenEmbedding
  have : Nonempty C.domain := ⟨⟨0, C.zero_mem⟩⟩
  set E := hemb.toOpenPartialHomeomorph C.toFun with hE
  set inv : c.total → EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index)) :=
    fun y => (E.symm y : C.domain).1 with hinv
  have hleft : ∀ w : C.domain, E.symm (C.toFun w) = w := fun w =>
    hemb.toOpenPartialHomeomorph_left_inv
  have hsm : ∀ z (h : z ∈ C.domain), HasMFDerivAt
      𝓘(ℝ, EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index))) I toFun z
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index)))
        I C.toFun ⟨z, h⟩) ∧
      ContMDiffAt
        𝓘(ℝ, EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index))) I ∞
        toFun z := by
    intro z h
    have hC : ContMDiffAt
        𝓘(ℝ, EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index))) I ∞
        C.toFun ⟨z, h⟩ := C.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff _
    have heq : (fun w : C.domain => toFun w.1) = C.toFun := funext fun w => hap _ w.2
    have h1 : ContMDiffAt
        𝓘(ℝ, EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index))) I ∞
        toFun z := by
      rw [← contMDiffAt_subtype_iff (U := C.domain) (x := ⟨z, h⟩), heq]
      exact hC
    refine ⟨?_, h1⟩
    have h2 := (h1.mdifferentiableAt (by simp)).hasMFDerivAt
    have h3 := h2.comp (⟨z, h⟩ : C.domain) (GradientLikeField.hasMFDerivAt_opens_val C.domain _)
    have h4 : HasMFDerivAt
        𝓘(ℝ, EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index))) I
        C.toFun ⟨z, h⟩ (mfderiv
          𝓘(ℝ, EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index)))
          I toFun z) := by
      rw [← heq]
      exact h3
    rw [h4.mfderiv]
    exact h2
  refine ⟨{ radius := r / 3
            radius_pos := by positivity
            toFun := toFun
            inv := inv
            domain := C.domain
            isOpen_domain := C.domain.isOpen
            mem_domain := hmem
            apply_zero := (hap 0 C.zero_mem).trans C.apply_zero
            isOpen_image := himage ▸ hemb.isOpen_range
            inv_apply := fun z hz => by
              change (E.symm (toFun z)).1 = z
              rw [hap z hz, hleft]
            apply_inv := fun y hy => by
              rw [himage] at hy
              obtain ⟨w, rfl⟩ := hy
              have h : inv (C.toFun w) = w.1 := congrArg Subtype.val (hleft w)
              rw [h]
              exact ⟨w.2, hap _ w.2⟩
            contMDiffOn := fun z hz => (hsm z hz).2.contMDiffWithinAt
            contMDiffOn_inv := ?_
            value := fun z hz => by
              rw [hap z hz]
              exact C.value ⟨z, hz⟩
            field := fun z hz => by
              rw [(hsm z hz).1.mfderiv, hap z hz]
              exact C.field ⟨z, hz⟩ }⟩
  rw [himage]
  rintro _ ⟨w, rfl⟩
  have hw := C.isSmoothOpenEmbedding.isLocalDiffeomorph w
  have h1 : ContMDiffAt I
      𝓘(ℝ, EuclideanSpace ℝ (Fin C.index) × EuclideanSpace ℝ (Fin (k + 2 - C.index))) ∞
      (fun y => (hw.localInverse y).1) (C.toFun w) :=
    contMDiff_subtype_val.contMDiffAt.comp _ (hw.contMDiffOn_localInverse.contMDiffAt
      (hw.localInverse_open_source.mem_nhds hw.localInverse_mem_source))
  refine (h1.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hw.localInverse_open_source.mem_nhds hw.localInverse_mem_source] with y hy
  have h2 : C.toFun (hw.localInverse y) = y := hw.localInverse_right_inv hy
  change (E.symm y).1 = (hw.localInverse y).1
  conv_lhs => rw [← h2]
  rw [hleft]

namespace ModelDisc

variable {ξ : f.GradientLikeField} {p : c.total} {l : ℕ} (D : ModelDisc ξ p l)

theorem hasMFDerivAt_curve {x : EuclideanSpace ℝ (Fin l)}
    {y : EuclideanSpace ℝ (Fin (k + 2 - l))} {σ t : ℝ}
    (h : (Real.exp (-σ * t) • x, Real.exp (σ * t) • y) ∈ D.domain) :
    HasMFDerivAt 𝓘(ℝ) (cobordismModel (k + 1))
      (fun s => D.toFun (Real.exp (-σ * s) • x, Real.exp (σ * s) • y)) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (σ • ξ.toFun (D.toFun (Real.exp (-σ * t) • x, Real.exp (σ * t) • y)))) := by
  set I := cobordismModel (k + 1) with hI
  set γ : ℝ → EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l)) :=
    fun s => (Real.exp (-σ * s) • x, Real.exp (σ * s) • y) with hγ
  set z := γ t with hz
  have h1 : HasDerivAt γ (σ • (-z.1, z.2)) t := by
    have ha : HasDerivAt (fun s => Real.exp (-σ * s)) (Real.exp (-σ * t) * -σ) t := by
      simpa using ((hasDerivAt_id' t).const_mul (-σ)).exp
    have hb : HasDerivAt (fun s => Real.exp (σ * s)) (Real.exp (σ * t) * σ) t := by
      simpa using ((hasDerivAt_id' t).const_mul σ).exp
    refine (HasDerivAt.prodMk (ha.smul_const x) (hb.smul_const y)).congr_deriv (Prod.ext ?_ ?_)
    · change (Real.exp (-σ * t) * -σ) • x = σ • -(Real.exp (-σ * t) • x)
      rw [smul_neg, smul_smul, ← neg_smul, mul_neg, mul_comm]
    · change (Real.exp (σ * t) * σ) • y = σ • (Real.exp (σ * t) • y)
      rw [smul_smul, mul_comm]
  have h2 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l))) I
      D.toFun z (mfderiv _ I D.toFun z) :=
    (((D.contMDiffOn z h).contMDiffAt (D.isOpen_domain.mem_nhds h)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  have h3 := h2.comp t (hasMFDerivAt_iff_hasFDerivAt.mpr h1.hasFDerivAt)
  refine h3.congr_mfderiv (ContinuousLinearMap.ext_ring ?_)
  change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l))) I
    D.toFun z ((1 : ℝ) • (σ • (-z.1, z.2))) = (1 : ℝ) • (σ • ξ.toFun (D.toFun z))
  rw [one_smul, one_smul]
  refine ((mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l))) I
    D.toFun z).map_smul σ (-z.1, z.2)).trans ?_
  rw [D.field z h]

theorem notMem_criticalPoints_apply
    {z : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l))} (hz : z ∈ D.domain)
    (h0 : z ≠ 0) : D.toFun z ∉ f.criticalPoints := by
  intro hc
  have h1 := ξ.field_eq_zero_of_mem_criticalPoints hc
  rw [← D.field z hz] at h1
  have hinj : ∀ v, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l)))
      (cobordismModel (k + 1)) D.toFun z v = 0 → v = 0 := by
    intro v hv
    have hzi : D.toFun z ∈ D.toFun '' D.domain := mem_image_of_mem _ hz
    have hG : MDifferentiableAt (cobordismModel (k + 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l))) D.inv (D.toFun z) :=
      ((D.contMDiffOn_inv _ hzi).contMDiffAt (D.isOpen_image.mem_nhds hzi)).mdifferentiableAt
        (by simp)
    have hF : MDifferentiableAt
        𝓘(ℝ, EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l)))
        (cobordismModel (k + 1)) D.toFun z :=
      ((D.contMDiffOn z hz).contMDiffAt (D.isOpen_domain.mem_nhds hz)).mdifferentiableAt
        (by simp)
    have h2 := mfderiv_comp_apply z (g := D.inv) hG hF v
    have h3 : (D.inv ∘ D.toFun) =ᶠ[𝓝 z] id := by
      filter_upwards [D.isOpen_domain.mem_nhds hz] with w hw using D.inv_apply w hw
    rw [h3.mfderiv_eq, mfderiv_id, hv] at h2
    exact h2.trans (map_zero _)
  have h4 := hinj _ h1
  refine h0 (Prod.ext ?_ ?_)
  · exact neg_eq_zero.mp (congrArg Prod.fst h4)
  · exact (Prod.ext_iff.mp h4).2

theorem mem_leftHandSet {x : EuclideanSpace ℝ (Fin l)} (hx : ‖x‖ ≤ 2 * D.radius) :
    D.toFun (x, 0) ∈ ξ.leftHandSet p := by
  have hdom : ∀ t : ℝ, 0 ≤ t → (Real.exp (-1 * t) • x, Real.exp (1 * t) • (0 :
      EuclideanSpace ℝ (Fin (k + 2 - l)))) ∈ D.domain := by
    intro t ht
    refine D.mem_domain _ ?_ ?_
    · change ‖Real.exp (-1 * t) • x‖ ≤ _
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      refine le_trans (mul_le_of_le_one_left (norm_nonneg _) ?_) hx
      exact Real.exp_le_one_iff.mpr (by linarith)
    · simp [D.radius_pos.le]
  refine ⟨fun t => D.toFun (Real.exp (-1 * t) • x, Real.exp (1 * t) • 0), by simp, ?_, ?_⟩
  · intro t ht
    have h := D.hasMFDerivAt_curve (hdom t ht)
    rw [one_smul] at h
    exact h.hasMFDerivWithinAt
  · have h0 : (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l))) ∈ D.domain :=
      D.mem_domain 0 (by simp [D.radius_pos.le]) (by simp [D.radius_pos.le])
    have hc : ContinuousAt D.toFun 0 :=
      (D.contMDiffOn.continuousOn).continuousAt (D.isOpen_domain.mem_nhds h0)
    have he : Tendsto (fun t : ℝ => Real.exp (-1 * t) • x) atTop (𝓝 0) := by
      have h := (Real.tendsto_exp_neg_atTop_nhds_zero).smul_const x
      rw [zero_smul] at h
      simpa using h
    have hg : Tendsto (fun t : ℝ => (Real.exp (-1 * t) • x,
        Real.exp (1 * t) • (0 : EuclideanSpace ℝ (Fin (k + 2 - l))))) atTop (𝓝 0) := by
      refine he.prodMk_nhds ?_
      simp
    have h := hc.tendsto.comp hg
    rwa [D.apply_zero] at h

theorem exists_eq_of_mem_leftHandSet (hp : p ∈ f.criticalPoints) {w : c.total}
    (hw : w ∈ ξ.leftHandSet p) (hv : f w = f p - D.radius ^ 2) :
    ∃ x : EuclideanSpace ℝ (Fin l), ‖x‖ = D.radius ∧ D.toFun (x, 0) = w := by
  set I := cobordismModel (k + 1) with hI
  set r := D.radius with hr
  have hr0 : 0 < r := D.radius_pos
  obtain ⟨γ, h0, hγ, hlim⟩ := hw
  set O : Set (EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l))) :=
    ball 0 r ×ˢ ball 0 r with hO
  have hOd : O ⊆ D.domain := fun z hz => by
    have h1 := mem_ball_zero_iff.mp hz.1
    have h2 := mem_ball_zero_iff.mp hz.2
    exact D.mem_domain z (by linarith) (by linarith)
  have hOo : IsOpen (D.toFun '' O) := by
    have h : D.toFun '' O = D.toFun '' D.domain ∩ D.inv ⁻¹' O := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨mem_image_of_mem _ (hOd hz), ?_⟩
        rw [mem_preimage, D.inv_apply z (hOd hz)]
        exact hz
      · rintro ⟨hy, hyO⟩
        exact ⟨D.inv y, hyO, (D.apply_inv y hy).2⟩
    rw [h]
    exact D.contMDiffOn_inv.continuousOn.isOpen_inter_preimage D.isOpen_image
      (isOpen_ball.prod isOpen_ball)
  have h0O : (0 : EuclideanSpace ℝ (Fin l) × EuclideanSpace ℝ (Fin (k + 2 - l))) ∈ O :=
    ⟨mem_ball_self hr0, mem_ball_self hr0⟩
  have hpO : p ∈ D.toFun '' O := ⟨0, h0O, D.apply_zero⟩
  obtain ⟨T, hT⟩ := eventually_atTop.mp
    ((hlim.eventually (hOo.mem_nhds hpO)).and (eventually_ge_atTop (0 : ℝ)))
  have hT0 : 0 ≤ T := (hT T le_rfl).2
  obtain ⟨⟨x1, y1⟩, hz1, hγT⟩ := (hT T le_rfl).1
  have hx1 : ‖x1‖ < r := mem_ball_zero_iff.mp hz1.1
  have hy1r : ‖y1‖ < r := mem_ball_zero_iff.mp hz1.2
  have hsmooth := ξ.contMDiff
  have hsmooth' : ContMDiff I I.tangent ∞ fun x =>
      (⟨x, (-1 : ℝ) • ξ.toFun x⟩ : TangentBundle I c.total) :=
    ContMDiff.const_smul_section (a := (-1 : ℝ)) ξ.contMDiff
  have hshift : ∀ S : ℝ, IsMIntegralCurveOn (fun s => γ (s + T)) ξ.toFun (Icc 0 S) := by
    intro S
    refine (hγ.comp_add T).mono fun s hs => ?_
    change 0 ≤ s + T
    linarith [hs.1]
  have hback : ∀ S : ℝ, S ≤ T → IsMIntegralCurveOn (fun s => γ (T - s))
      (fun x => (-1 : ℝ) • ξ.toFun x) (Icc 0 S) := by
    intro S hS
    have h := (hγ.comp_add T).comp_mul (-1)
    have e : ((fun s => γ (s + T)) ∘ fun s => s * -1) = fun s => γ (T - s) := by
      funext s
      change γ (s * -1 + T) = γ (T - s)
      congr 1
      ring
    have h' : IsMIntegralCurveOn (fun s => γ (T - s)) (fun x => (-1 : ℝ) • ξ.toFun x)
        {t | t * -1 ∈ {s | s + T ∈ Ici 0}} := by
      rw [← e]
      exact h
    refine h'.mono fun s hs => ?_
    change 0 ≤ s * -1 + T
    linarith [hs.2]
  have hy1 : y1 = 0 := by
    by_contra hne
    have hny : 0 < ‖y1‖ := norm_pos_iff.mpr hne
    set S := Real.log (r / ‖y1‖) with hS
    have hS0 : 0 < S := Real.log_pos ((one_lt_div hny).mpr hy1r)
    have heS : Real.exp S = r / ‖y1‖ := Real.exp_log (div_pos hr0 hny)
    have hdom : ∀ s ∈ Icc (0 : ℝ) S,
        (Real.exp (-1 * s) • x1, Real.exp (1 * s) • y1) ∈ D.domain := by
      intro s hs
      refine D.mem_domain _ ?_ ?_
      · change ‖Real.exp (-1 * s) • x1‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        have h1 : Real.exp (-1 * s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
        calc Real.exp (-1 * s) * ‖x1‖ ≤ 1 * ‖x1‖ :=
              mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
          _ ≤ 2 * D.radius := by rw [one_mul, ← hr]; linarith
      · change ‖Real.exp (1 * s) • y1‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
        have h1 : Real.exp s ≤ r / ‖y1‖ := heS ▸ Real.exp_le_exp.mpr hs.2
        have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg y1)
        rw [div_mul_cancel₀ _ hny.ne'] at h2
        linarith
    have hδ : IsMIntegralCurveOn
        (fun s => D.toFun (Real.exp (-1 * s) • x1, Real.exp (1 * s) • y1)) ξ.toFun (Icc 0 S) := by
      intro s hs
      have h := D.hasMFDerivAt_curve (hdom s hs)
      rw [one_smul] at h
      exact h.hasMFDerivWithinAt
    have heq := eqOn_Icc_of_isMIntegralCurveOn hsmooth (hshift S) hδ (by
      change γ (0 + T) = D.toFun (Real.exp (-1 * 0) • x1, Real.exp (1 * 0) • y1)
      rw [zero_add, mul_zero, mul_zero, Real.exp_zero, one_smul, one_smul]
      exact hγT.symm) (right_mem_Icc.mpr hS0.le)
    obtain ⟨z', hz', hγ'⟩ := (hT (S + T) (by linarith)).1
    have heq' : γ (S + T) = D.toFun (Real.exp (-1 * S) • x1, Real.exp (1 * S) • y1) := heq
    have h1 : z' = (Real.exp (-1 * S) • x1, Real.exp (1 * S) • y1) := by
      have h2 := D.inv_apply z' (hOd hz')
      rw [hγ', heq', D.inv_apply _ (hdom S (right_mem_Icc.mpr hS0.le))] at h2
      exact h2.symm
    have h3 := mem_ball_zero_iff.mp hz'.2
    rw [h1] at h3
    change ‖Real.exp (1 * S) • y1‖ < r at h3
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul, heS,
      div_mul_cancel₀ _ hny.ne'] at h3
    exact lt_irrefl r h3
  subst hy1
  have hx10 : x1 ≠ 0 := by
    rintro rfl
    have hγp : γ T = p := hγT.symm.trans D.apply_zero
    have hconst : IsMIntegralCurveOn (fun _ : ℝ => p) (fun x => (-1 : ℝ) • ξ.toFun x)
        (Icc 0 T) := by
      refine (isMIntegralCurve_const (I := I) ?_).isMIntegralCurveOn _
      change (-1 : ℝ) • ξ.toFun p = 0
      rw [ξ.field_eq_zero_of_mem_criticalPoints hp, smul_zero]
    have heq := eqOn_Icc_of_isMIntegralCurveOn hsmooth' (hback T le_rfl) hconst (by
      change γ (T - 0) = p
      rw [sub_zero]
      exact hγp) (right_mem_Icc.mpr hT0)
    have h1 : γ (T - T) = p := heq
    rw [sub_self, h0] at h1
    rw [h1] at hv
    have := pow_pos hr0 2
    linarith
  have hnx : 0 < ‖x1‖ := norm_pos_iff.mpr hx10
  set S := Real.log (r / ‖x1‖) with hS
  have hS0 : 0 < S := Real.log_pos ((one_lt_div hnx).mpr hx1)
  have heS : Real.exp S = r / ‖x1‖ := Real.exp_log (div_pos hr0 hnx)
  set M := min S T with hM
  have hM0 : 0 ≤ M := le_min hS0.le hT0
  have hnorm : ∀ s ≤ S, ‖Real.exp s • x1‖ ≤ r := by
    intro s hs
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 : Real.exp s ≤ r / ‖x1‖ := heS ▸ Real.exp_le_exp.mpr hs
    have h2 := mul_le_mul_of_nonneg_right h1 (norm_nonneg x1)
    rwa [div_mul_cancel₀ _ hnx.ne'] at h2
  have hdom : ∀ s ∈ Icc (0 : ℝ) M,
      (Real.exp (- -1 * s) • x1, Real.exp (-1 * s) • (0 :
        EuclideanSpace ℝ (Fin (k + 2 - l)))) ∈ D.domain := by
    intro s hs
    refine D.mem_domain _ ?_ ?_
    · change ‖Real.exp (- -1 * s) • x1‖ ≤ _
      rw [neg_neg, one_mul]
      have := hnorm s (hs.2.trans (min_le_left _ _))
      linarith
    · simp [D.radius_pos.le]
  have hδ : IsMIntegralCurveOn
      (fun s => D.toFun (Real.exp (- -1 * s) • x1, Real.exp (-1 * s) • 0))
      (fun x => (-1 : ℝ) • ξ.toFun x) (Icc 0 M) := fun s hs =>
    (D.hasMFDerivAt_curve (hdom s hs)).hasMFDerivWithinAt
  have heq := eqOn_Icc_of_isMIntegralCurveOn hsmooth' (hback M (min_le_right _ _)) hδ (by
    change γ (T - 0) = D.toFun (Real.exp (- -1 * 0) • x1, Real.exp (-1 * 0) • 0)
    rw [sub_zero, mul_zero, mul_zero, Real.exp_zero, one_smul, smul_zero]
    exact hγT.symm) (right_mem_Icc.mpr hM0)
  have hγM : γ (T - M) = D.toFun (Real.exp M • x1, 0) := by
    have h : γ (T - M) = D.toFun (Real.exp (- -1 * M) • x1, Real.exp (-1 * M) • 0) := heq
    rwa [neg_neg, one_mul, smul_zero] at h
  have hval : f (γ (T - M)) = f p - ‖Real.exp M • x1‖ ^ 2 := by
    rw [hγM, D.value]
    · simp
    · refine D.mem_domain _ ?_ (by simp [D.radius_pos.le])
      change ‖Real.exp M • x1‖ ≤ _
      have := hnorm M (min_le_left _ _)
      linarith
  have hder : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt (fun s => f (γ s)) (rate ξ (γ t)) (Ici 0) t := by
    intro t ht
    have hf : MDifferentiableAt I 𝓘(ℝ) f (γ t) := (f.contMDiff _).mdifferentiableAt (by simp)
    have hc := hf.hasMFDerivAt.comp_hasMFDerivWithinAt t (hγ t ht)
    have hc' : HasFDerivWithinAt (𝕜 := ℝ) (fun s : ℝ => (show ℝ from f (γ s)))
        (show ℝ →L[ℝ] ℝ from (mfderiv I 𝓘(ℝ) f (γ t)).comp
          ((1 : ℝ →L[ℝ] ℝ).smulRight (ξ.toFun (γ t)))) (Ici 0) t :=
      hasMFDerivWithinAt_iff_hasFDerivWithinAt.mp hc
    refine hc'.hasDerivWithinAt.congr_deriv ?_
    change (show ℝ from mfderiv I 𝓘(ℝ) f (γ t) ((1 : ℝ) • ξ.toFun (γ t))) = _
    rw [one_smul]
    rfl
  have hmono : MonotoneOn (fun s => f (γ s)) (Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t => rate ξ (γ t)) (convex_Ici 0)
      (fun t ht => (hder t ht).continuousWithinAt) (fun t ht => ?_) fun t _ => rate_nonneg ξ _
    rw [interior_Ici] at ht ⊢
    exact (hder t (le_of_lt ht)).mono Ioi_subset_Ici_self
  have hfw : f (γ 0) = f p - r ^ 2 := by rw [h0]; exact hv
  have hMS : M = S := by
    rcases le_total S T with h | h
    · exact min_eq_left h
    have hMT : M = T := min_eq_right h
    have h1 := hval
    rw [hMT, sub_self, hfw] at h1
    have h2 : ‖Real.exp T • x1‖ = r := by
      have h3 := sq_eq_sq₀ (norm_nonneg (Real.exp T • x1)) hr0.le
      exact h3.mp (by linarith)
    rw [hMT]
    have h4 : Real.exp T = Real.exp S := by
      rw [heS, eq_div_iff hnx.ne']
      rwa [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le] at h2
    exact (Real.exp_injective h4)
  have hnormM : ‖Real.exp M • x1‖ = r := by
    rw [hMS, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, heS,
      div_mul_cancel₀ _ hnx.ne']
  have hTS : S ≤ T := by
    rw [← hMS]
    exact min_le_right _ _
  have hTeq : T - S = 0 := by
    by_contra hne
    have hpos : 0 < T - S := lt_of_le_of_ne (sub_nonneg.mpr hTS) (Ne.symm hne)
    have h1 : f (γ (T - S)) = f p - r ^ 2 := by rw [← hMS, hval, hnormM]
    have hconst : ∀ t ∈ Icc 0 (T - S), f (γ t) = f p - r ^ 2 := by
      intro t ht
      have h2 := hmono self_mem_Ici ht.1 ht.1
      have h3 := hmono ht.1 hpos.le ht.2
      change f (γ 0) ≤ f (γ t) at h2
      change f (γ t) ≤ f (γ (T - S)) at h3
      rw [hfw] at h2
      rw [h1] at h3
      exact le_antisymm h3 h2
    have h4 : HasDerivWithinAt (fun s => f (γ s)) 0 (Icc 0 (T - S)) (T - S) :=
      (hasDerivWithinAt_const (T - S) (Icc 0 (T - S)) (f p - r ^ 2)).congr
        (fun t ht => hconst t ht) h1
    have h5 := (hder (T - S) hpos.le).mono
      (show Icc 0 (T - S) ⊆ Ici (0 : ℝ) from Icc_subset_Ici_self)
    have h6 := (uniqueDiffOn_Icc hpos (T - S) (right_mem_Icc.mpr hpos.le)).eq_deriv _ h5 h4
    have h7 : γ (T - S) ∉ f.criticalPoints := by
      rw [← hMS, hγM]
      refine D.notMem_criticalPoints_apply ?_ fun h => ?_
      · refine D.mem_domain _ ?_ (by simp [D.radius_pos.le])
        change ‖Real.exp M • x1‖ ≤ _
        rw [hnormM, ← hr]
        linarith
      · have h8 : Real.exp M • x1 = 0 := congrArg Prod.fst h
        rw [h8, norm_zero] at hnormM
        exact hr0.ne hnormM
    exact (rate_pos ξ h7).ne' h6
  refine ⟨Real.exp M • x1, hnormM, ?_⟩
  rw [← hγM, hMS, hTeq, h0]

theorem exists_disc_point (hp : p ∈ f.criticalPoints) {a : ℝ} (L : f.Level a) (ha : 0 < a)
    (hap : a < f p - D.radius ^ 2) {z : L.manifold} (hz : L.incl z ∈ ξ.leftHandSet p) :
    L.incl z ∈ hitSet ξ (f p - D.radius ^ 2) ∧ ∃ x : EuclideanSpace ℝ (Fin l),
      ‖x‖ = D.radius ∧ D.toFun (x, 0) = hitPoint ξ (f p - D.radius ^ 2) (L.incl z) := by
  set c0 := f p - D.radius ^ 2 with hc0
  have hfp := mem_Ioo_of_mem_criticalPoints hp
  have hr2 : 0 < D.radius ^ 2 := pow_pos D.radius_pos 2
  have hc0I : c0 ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans ha hap, by linarith [hfp.2]⟩
  have hincla : f (L.incl z) = a := by
    have h : L.incl z ∈ range L.incl := mem_range_self z
    rw [L.range_eq] at h
    exact h
  have hzI : f (L.incl z) ∈ Ioo (0 : ℝ) 1 := hincla.symm ▸ ⟨ha, lt_trans hap hc0I.2⟩
  have hlim := (mem_leftHandSet_iff ξ hzI hp).mp hz
  have hzc : L.incl z ∉ f.criticalPoints := fun hc => by
    have h1 : (fun t => flow ξ t (L.incl z)) = fun _ => L.incl z :=
      funext fun t => flow_criticalPoint ξ hc t
    rw [h1, tendsto_const_nhds_iff] at hlim
    have h2 := hincla
    rw [hlim] at h2
    linarith
  have hhit : L.incl z ∈ hitSet ξ c0 := by
    refine ⟨hzI, hzc, ?_⟩
    have hfl : Tendsto (fun t => f (flow ξ t (L.incl z))) atTop (𝓝 (f p)) :=
      (f.contMDiff.continuous.tendsto p).comp hlim
    obtain ⟨t, ht⟩ := (hfl.eventually (lt_mem_nhds (show c0 < f p by linarith))).exists
    refine exists_value_eq_of_lt (t₁ := 0) (t₂ := t) ?_ ht.le
    rw [flow_zero, hincla]
    exact hap.le
  have hvv : f (hitPoint ξ c0 (L.incl z)) = c0 := value_hitPoint hhit
  have hvl : hitPoint ξ c0 (L.incl z) ∈ ξ.leftHandSet p :=
    (mem_leftHandSet_iff ξ (hvv.symm ▸ hc0I) hp).mpr ((tendsto_flow_flow_iff ξ _ _ _).mpr hlim)
  exact ⟨hhit, D.exists_eq_of_mem_leftHandSet hp hvl hvv⟩

def shrink {r : ℝ} (hr : 0 < r) (h : r ≤ D.radius) : ModelDisc ξ p l :=
  { D with
    radius := r
    radius_pos := hr
    mem_domain := fun z h1 h2 => D.mem_domain z (by linarith) (by linarith) }

end ModelDisc

theorem exists_sphereChart (ξ : f.GradientLikeField) {p : c.total} {d : ℕ}
    (D : ModelDisc ξ p (d + 1)) (hp : p ∈ f.criticalPoints) {a : ℝ}
    (L : f.Level a) (ha : 0 < a) (hap : a < f p - D.radius ^ 2)
    (hreg : ∀ q ∈ f.criticalPoints, q ≠ p → a ≤ f q →
      ¬(ξ.rightHandSet q ∩ ξ.leftHandSet p).Nonempty) :
    ∃ H : HandleSphere (d + 1) × EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) → L.manifold,
      IsSmoothOpenEmbedding ((𝓡 d).prod (𝓡 (k + 2 - (d + 1)))) (manifoldModel (k + 1)) H ∧
      range (fun θ => H (θ, 0)) = L.incl ⁻¹' ξ.leftHandSet p ∧
      ∃ sc : EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) →
          EuclideanSpace ℝ (Fin (k + 2 - (d + 1))),
        ContDiff ℝ ∞ sc ∧ sc 0 = 0 ∧ Injective sc ∧ (∀ y, ‖sc y‖ ≤ D.radius) ∧
        ∀ (θ : HandleSphere (d + 1)) y, D.toFun (√(D.radius ^ 2 + ‖sc y‖ ^ 2) •
              (θ : EuclideanSpace ℝ (Fin (d + 1))), sc y) ∈ hitSet ξ a ∧
          L.incl (H (θ, y)) = hitPoint ξ a (D.toFun (√(D.radius ^ 2 + ‖sc y‖ ^ 2) •
              (θ : EuclideanSpace ℝ (Fin (d + 1))), sc y)) := by
  classical
  set I := cobordismModel (k + 1) with hI
  set J := manifoldModel (k + 1) with hJ
  set r := D.radius with hr
  have hr0 : 0 < r := D.radius_pos
  set c0 := f p - r ^ 2 with hc0
  have hfp := mem_Ioo_of_mem_criticalPoints hp
  have hr2 : 0 < r ^ 2 := pow_pos hr0 2
  have hc0I : c0 ∈ Ioo (0 : ℝ) 1 := ⟨lt_trans ha hap, by linarith [hfp.2]⟩
  have haI : a ∈ Ioo (0 : ℝ) 1 := ⟨ha, lt_trans hap hc0I.2⟩
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : CompactSpace (HandleSphere (d + 1)) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  have hθ : ∀ θ : HandleSphere (d + 1), ‖(θ : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := fun θ =>
    mem_sphere_zero_iff_norm.mp θ.2
  set X : HandleSphere (d + 1) × EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) →
      EuclideanSpace ℝ (Fin (d + 1)) :=
    fun q => √(r ^ 2 + ‖q.2‖ ^ 2) • (q.1 : EuclideanSpace ℝ (Fin (d + 1))) with hX
  set h0 : HandleSphere (d + 1) × EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) → c.total :=
    fun q => D.toFun (X q, q.2) with hh0
  have hXn : ∀ q, ‖X q‖ = √(r ^ 2 + ‖q.2‖ ^ 2) := fun q => by
    rw [hX]
    change ‖√(r ^ 2 + ‖q.2‖ ^ 2) • (q.1 : EuclideanSpace ℝ (Fin (d + 1)))‖ = _
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), hθ, mul_one]
  have hXsq : ∀ q, ‖X q‖ ^ 2 = r ^ 2 + ‖q.2‖ ^ 2 := fun q => by
    rw [hXn, Real.sq_sqrt (by positivity)]
  have hXpos : ∀ q, 0 < ‖X q‖ := fun q => by
    rw [hXn]
    exact Real.sqrt_pos.mpr (by positivity)
  have hXlt : ∀ q, ‖q.2‖ ≤ r → ‖X q‖ < 2 * r := fun q hq => by
    have h1 : ‖q.2‖ ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hq 2
    have h2 := hXsq q
    have h3 : ‖X q‖ ^ 2 < (2 * r) ^ 2 := by
      rw [h2]
      linarith [show (2 * r) ^ 2 = 4 * r ^ 2 by ring]
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) h3
  have hdom : ∀ q : HandleSphere (d + 1) × EuclideanSpace ℝ (Fin (k + 2 - (d + 1))),
      ‖q.2‖ ≤ r → (X q, q.2) ∈ D.domain := fun q hq =>
    D.mem_domain _ (hXlt q hq).le (by change ‖q.2‖ ≤ 2 * D.radius; linarith)
  have hval : ∀ q, ‖q.2‖ ≤ r → f (h0 q) = c0 := fun q hq => by
    change f (D.toFun (X q, q.2)) = c0
    rw [D.value _ (hdom q hq)]
    change f p - ‖X q‖ ^ 2 + ‖q.2‖ ^ 2 = c0
    rw [hXsq, hc0]
    ring
  have hncrit : ∀ q, ‖q.2‖ ≤ r → h0 q ∉ f.criticalPoints := fun q hq => by
    refine D.notMem_criticalPoints_apply (hdom q hq) fun h => ?_
    have h1 : X q = 0 := congrArg Prod.fst h
    have h2 := hXpos q
    rw [h1, norm_zero] at h2
    exact lt_irrefl 0 h2
  have hbase : ∀ θ : HandleSphere (d + 1), h0 (θ, 0) ∈ hitSet ξ a := by
    intro θ
    have h0r : ‖((θ, 0) : HandleSphere (d + 1) ×
        EuclideanSpace ℝ (Fin (k + 2 - (d + 1)))).2‖ ≤ r := by simp [hr0.le]
    set w := h0 (θ, 0) with hw
    have hwv : f w = c0 := hval _ h0r
    have hwI : f w ∈ Ioo (0 : ℝ) 1 := hwv.symm ▸ hc0I
    have hwc : w ∉ f.criticalPoints := hncrit _ h0r
    have hwl : w ∈ ξ.leftHandSet p := by
      refine D.mem_leftHandSet ?_
      rw [← hr]
      exact (hXlt _ h0r).le
    refine ⟨hwI, hwc, ?_⟩
    have hstart : a ≤ f (flow ξ 0 w) := by
      rw [flow_zero, hwv]
      exact hap.le
    rcases tendsto_criticalPoint_or_tendsto_zero ξ hwI with ⟨q, hq, hlim⟩ | hlim
    swap
    · obtain ⟨t, ht⟩ := (hlim.eventually (gt_mem_nhds ha)).exists
      exact exists_value_eq_of_lt ht.le hstart
    have hfl : Tendsto (fun t => f (flow ξ t w)) atBot (𝓝 (f q)) :=
      (f.contMDiff.continuous.tendsto q).comp hlim
    by_cases hqa : f q < a
    · obtain ⟨t, ht⟩ := (hfl.eventually (gt_mem_nhds hqa)).exists
      exact exists_value_eq_of_lt ht.le hstart
    have hqc : f q ≤ c0 := by
      refine le_of_tendsto hfl ?_
      filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
      have h := monotone_value_flow ξ w ht
      change f (flow ξ t w) ≤ f (flow ξ 0 w) at h
      rwa [flow_zero, hwv] at h
    have hqp : q ≠ p := fun h => by
      rw [h, hc0] at hqc
      linarith
    exact (hreg q hq hqp (not_lt.mp hqa)
      ⟨w, (mem_rightHandSet_iff ξ hwI hq).mpr hlim, hwl⟩).elim
  have hXc : Continuous X := by
    have h1 : Continuous fun q : HandleSphere (d + 1) ×
        EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) => √(r ^ 2 + ‖q.2‖ ^ 2) :=
      (continuous_const.add ((continuous_norm.comp continuous_snd).pow 2)).sqrt
    have h2 : Continuous fun q : HandleSphere (d + 1) ×
        EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) => (q.1 : EuclideanSpace ℝ (Fin (d + 1))) :=
      continuous_subtype_val.comp continuous_fst
    exact h1.smul h2
  have hh0c : ∀ q : HandleSphere (d + 1) × EuclideanSpace ℝ (Fin (k + 2 - (d + 1))),
      ‖q.2‖ < r → ContinuousAt h0 q := by
    intro q hq
    have h1 : ContinuousAt D.toFun (X q, q.2) :=
      D.contMDiffOn.continuousOn.continuousAt (D.isOpen_domain.mem_nhds (hdom q hq.le))
    exact h1.comp (f := fun q => (X q, q.2)) (hXc.prodMk continuous_snd).continuousAt
  have htube : ∀ᶠ y in 𝓝 (0 : EuclideanSpace ℝ (Fin (k + 2 - (d + 1)))),
      ∀ θ ∈ (univ : Set (HandleSphere (d + 1))), h0 (θ, y) ∈ hitSet ξ a := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun θ _ => ?_
    have h1 : ContinuousAt h0 (θ, 0) := hh0c _ (by simpa using hr0)
    have h2 : ContinuousAt (fun z : EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) ×
        HandleSphere (d + 1) => h0 (z.2, z.1)) (0, θ) :=
      h1.comp_of_eq (f := fun z : EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) ×
        HandleSphere (d + 1) => (z.2, z.1)) continuous_swap.continuousAt rfl
    exact h2.preimage_mem_nhds ((isOpen_hitSet ξ a).mem_nhds (hbase θ))
  obtain ⟨δ0, hδ0, hball⟩ := Metric.eventually_nhds_iff.mp htube
  set δ := min (δ0 / 2) r with hδ
  have hδ0' : 0 < δ := lt_min (half_pos hδ0) hr0
  have hδr : δ ≤ r := min_le_right _ _
  set sc : EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) →
      EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) :=
    fun y => (δ / √(1 + ‖y‖ ^ 2)) • y with hsc
  have hsq : ∀ y : EuclideanSpace ℝ (Fin (k + 2 - (d + 1))), 0 < √(1 + ‖y‖ ^ 2) := fun y =>
    Real.sqrt_pos.mpr (by positivity)
  have hscn : ∀ y, ‖sc y‖ < δ := by
    intro y
    change ‖(δ / √(1 + ‖y‖ ^ 2)) • y‖ < δ
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hδ0'.le (hsq y).le), div_mul_eq_mul_div,
      div_lt_iff₀ (hsq y)]
    refine mul_lt_mul_of_pos_left ?_ hδ0'
    exact (Real.lt_sqrt (norm_nonneg _)).mpr (by linarith)
  set g0 : HandleSphere (d + 1) × EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) → c.total :=
    fun q => h0 (q.1, sc q.2) with hg0
  have hg0r : ∀ q : HandleSphere (d + 1) × EuclideanSpace ℝ (Fin (k + 2 - (d + 1))),
      ‖sc q.2‖ ≤ r := fun q => (hscn q.2).le.trans hδr
  have hg0hit : ∀ q, g0 q ∈ hitSet ξ a := by
    intro q
    refine hball ?_ q.1 (mem_univ _)
    rw [dist_zero_right]
    exact lt_of_lt_of_le (hscn q.2) ((min_le_left _ _).trans (by linarith))
  have hg0v : ∀ q, f (g0 q) = c0 := fun q => hval (q.1, sc q.2) (hg0r q)
  have hmemL : ∀ q, hitPoint ξ a (g0 q) ∈ range L.incl := fun q => by
    rw [L.range_eq]
    exact value_hitPoint (hg0hit q)
  choose H hH using hmemL
  have hscs : ContDiff ℝ ∞ sc := by
    have h1 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) => 1 + ‖y‖ ^ 2 :=
      contDiff_const.add (contDiff_norm_sq ℝ)
    have h2 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) =>
        √(1 + ‖y‖ ^ 2) := h1.sqrt fun y => (show (0 : ℝ) < 1 + ‖y‖ ^ 2 by positivity).ne'
    exact (contDiff_const.div h2 fun y => (hsq y).ne').smul contDiff_id
  have hg0s : ContMDiff ((𝓡 d).prod (𝓡 (k + 2 - (d + 1)))) I ∞ g0 := by
    have h1 : ContMDiff ((𝓡 d).prod (𝓡 (k + 2 - (d + 1))))
        (𝓡 (k + 2 - (d + 1))) ∞
        (fun q : HandleSphere (d + 1) × EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) => sc q.2) :=
      hscs.contMDiff.comp contMDiff_snd
    have h2 : ContMDiff ((𝓡 d).prod (𝓡 (k + 2 - (d + 1)))) 𝓘(ℝ, ℝ) ∞
        (fun q : HandleSphere (d + 1) × EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) =>
          √(r ^ 2 + ‖sc q.2‖ ^ 2)) := by
      have h3 : ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) =>
          √(r ^ 2 + ‖y‖ ^ 2) :=
        (contDiff_const.add (contDiff_norm_sq ℝ)).sqrt fun y =>
          (show (0 : ℝ) < r ^ 2 + ‖y‖ ^ 2 by positivity).ne'
      exact h3.contMDiff.comp h1
    have h4 : ContMDiff ((𝓡 d).prod (𝓡 (k + 2 - (d + 1))))
        (𝓡 (d + 1)) ∞
        (fun q : HandleSphere (d + 1) × EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) =>
          (q.1 : EuclideanSpace ℝ (Fin (d + 1)))) :=
      (contMDiff_coe_sphere (m := ∞) (n := d) (E := EuclideanSpace ℝ (Fin (d + 1)))).comp
        contMDiff_fst
    have h5 : ContMDiff ((𝓡 d).prod (𝓡 (k + 2 - (d + 1))))
        𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (k + 2 - (d + 1)))) ∞
        (fun q : HandleSphere (d + 1) × EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) =>
          (X (q.1, sc q.2), sc q.2)) := (h2.smul h4).prodMk_space h1
    intro q
    have h6 : ContMDiffAt
        𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (k + 2 - (d + 1)))) I ∞
        D.toFun (X (q.1, sc q.2), sc q.2) :=
      (D.contMDiffOn _ (hdom (q.1, sc q.2) (hg0r q))).contMDiffAt
        (D.isOpen_domain.mem_nhds (hdom (q.1, sc q.2) (hg0r q)))
    exact h6.comp q (h5 q)
  have hHs : ContMDiff ((𝓡 d).prod (𝓡 (k + 2 - (d + 1)))) J ∞ H := by
    refine UnitField.contMDiff_of_comp_isSmoothEmbedding L.isSmoothEmbedding ?_
    have h : ContMDiff ((𝓡 d).prod (𝓡 (k + 2 - (d + 1)))) I ∞ fun q => hitPoint ξ a (g0 q) :=
      fun q => ((contMDiffOn_hitPoint ξ a _ (hg0hit q)).contMDiffAt
        ((isOpen_hitSet ξ a).mem_nhds (hg0hit q))).comp q (hg0s q)
    exact h.congr fun q => hH q
  set W : Set (EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (k + 2 - (d + 1)))) :=
    {z | z.1 ≠ 0 ∧ ‖z.1‖ < 2 * r ∧ ‖z.2‖ < δ} with hW
  have hWo : IsOpen W :=
    (isOpen_ne.preimage continuous_fst).inter
      ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const))
  have hWd : W ⊆ D.domain := fun z hz =>
    D.mem_domain z hz.2.1.le (by
      have := hz.2.2
      rw [← hr]
      linarith)
  have hWimo : IsOpen (D.toFun '' W) := by
    have h : D.toFun '' W = D.toFun '' D.domain ∩ D.inv ⁻¹' W := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        refine ⟨mem_image_of_mem _ (hWd hz), ?_⟩
        rw [mem_preimage, D.inv_apply z (hWd hz)]
        exact hz
      · rintro ⟨hy, hyW⟩
        exact ⟨D.inv y, hyW, (D.apply_inv y hy).2⟩
    rw [h]
    exact D.contMDiffOn_inv.continuousOn.isOpen_inter_preimage D.isOpen_image hWo
  have hinclc : Continuous L.incl := L.isSmoothEmbedding.isEmbedding.continuous
  set T : Set L.manifold := (L.incl ⁻¹' hitSet ξ c0) ∩
    (fun z => hitPoint ξ c0 (L.incl z)) ⁻¹' (D.toFun '' W) with hT
  have hTo : IsOpen T := by
    have h1 : ContinuousOn (fun z => hitPoint ξ c0 (L.incl z)) (L.incl ⁻¹' hitSet ξ c0) :=
      (contMDiffOn_hitPoint ξ c0).continuousOn.comp hinclc.continuousOn fun z hz => hz
    exact h1.isOpen_inter_preimage ((isOpen_hitSet ξ c0).preimage hinclc) hWimo
  have hincla : ∀ z, f (L.incl z) = a := fun z => by
    have h : L.incl z ∈ range L.incl := mem_range_self z
    rw [L.range_eq] at h
    exact h
  have hback : ∀ q, L.incl (H q) ∈ hitSet ξ c0 ∧ hitPoint ξ c0 (L.incl (H q)) = g0 q := by
    intro q
    rw [hH q]
    exact hitPoint_hitPoint haI (hg0hit q) (hg0v q)
  set w : L.manifold → EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) :=
    fun z => D.inv (hitPoint ξ c0 (L.incl z)) with hw
  have hwT : ∀ z ∈ T, w z ∈ W ∧ D.toFun (w z) = hitPoint ξ c0 (L.incl z) := by
    intro z hz
    obtain ⟨v, hv, hve⟩ := hz.2
    have h1 : w z = v := by
      change D.inv (hitPoint ξ c0 (L.incl z)) = v
      have hve' : D.toFun v = hitPoint ξ c0 (L.incl z) := hve
      rw [← hve', D.inv_apply v (hWd hv)]
    exact ⟨h1.symm ▸ hv, h1.symm ▸ hve⟩
  have hsph : (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨θ0, hθ0⟩ := hsph
  set ang : L.manifold → HandleSphere (d + 1) := fun z =>
    if h : ‖(w z).1‖⁻¹ • (w z).1 ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 then
      Subtype.mk _ h
    else Subtype.mk θ0 hθ0 with hang
  have hmemS : ∀ z ∈ T, ‖(w z).1‖⁻¹ • (w z).1 ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 :=
    fun z hz => mem_sphere_zero_iff_norm.mpr (norm_smul_inv_norm (hwT z hz).1.1)
  have hangv : ∀ z ∈ T, (ang z : EuclideanSpace ℝ (Fin (d + 1))) = ‖(w z).1‖⁻¹ • (w z).1 := by
    intro z hz
    have h : ang z = Subtype.mk _ (hmemS z hz) := dite_eq_left (hmemS z hz)
    rw [h]
  set un : EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) →
      EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) := fun y => (√(δ ^ 2 - ‖y‖ ^ 2))⁻¹ • y with hun
  have hunpos : ∀ y : EuclideanSpace ℝ (Fin (k + 2 - (d + 1))), ‖y‖ < δ → 0 < δ ^ 2 - ‖y‖ ^ 2 :=
    fun y hy => sub_pos.mpr (pow_lt_pow_left₀ hy (norm_nonneg _) two_ne_zero)
  have hun_sc : ∀ y, un (sc y) = y := by
    intro y
    have h1 : ‖sc y‖ ^ 2 = δ ^ 2 * ‖y‖ ^ 2 / (1 + ‖y‖ ^ 2) := by
      change ‖(δ / √(1 + ‖y‖ ^ 2)) • y‖ ^ 2 = _
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (div_nonneg hδ0'.le (hsq y).le), div_pow,
        Real.sq_sqrt (by positivity)]
      ring
    have h2 : √(δ ^ 2 - ‖sc y‖ ^ 2) = δ / √(1 + ‖y‖ ^ 2) := by
      have h3 : δ ^ 2 - ‖sc y‖ ^ 2 = (δ / √(1 + ‖y‖ ^ 2)) ^ 2 := by
        rw [h1, div_pow, Real.sq_sqrt (by positivity)]
        field_simp
        ring
      rw [h3, Real.sqrt_sq (div_nonneg hδ0'.le (hsq y).le)]
    change (√(δ ^ 2 - ‖sc y‖ ^ 2))⁻¹ • sc y = y
    rw [h2]
    change (δ / √(1 + ‖y‖ ^ 2))⁻¹ • ((δ / √(1 + ‖y‖ ^ 2)) • y) = y
    rw [inv_smul_smul₀ (div_pos hδ0' (hsq y)).ne']
  have hsc_un : ∀ y, ‖y‖ < δ → sc (un y) = y := by
    intro y hy
    have h1 := hunpos y hy
    have h2 : 0 < √(δ ^ 2 - ‖y‖ ^ 2) := Real.sqrt_pos.mpr h1
    have h3 : 1 + ‖un y‖ ^ 2 = (δ / √(δ ^ 2 - ‖y‖ ^ 2)) ^ 2 := by
      change 1 + ‖(√(δ ^ 2 - ‖y‖ ^ 2))⁻¹ • y‖ ^ 2 = _
      rw [norm_smul, mul_pow, Real.norm_of_nonneg (inv_nonneg.mpr h2.le), inv_pow, div_pow,
        Real.sq_sqrt h1.le]
      field_simp
      ring
    change (δ / √(1 + ‖un y‖ ^ 2)) • un y = y
    rw [h3, Real.sqrt_sq (div_nonneg hδ0'.le h2.le), div_div_cancel₀ hδ0'.ne']
    exact smul_inv_smul₀ h2.ne' y
  set inv : L.manifold → HandleSphere (d + 1) × EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) :=
    fun z => (ang z, un (w z).2) with hinv
  have hmapT : ∀ q, H q ∈ T ∧ inv (H q) = q := by
    intro q
    have h1 := hback q
    have hr1 := hg0r q
    have hq : (X (q.1, sc q.2), sc q.2) ∈ W := by
      refine ⟨fun h => ?_, hXlt _ hr1, hscn q.2⟩
      have h2 := hXpos (q.1, sc q.2)
      have h3 : X (q.1, sc q.2) = 0 := h
      rw [h3, norm_zero] at h2
      exact lt_irrefl 0 h2
    have hT' : H q ∈ T := by
      refine ⟨h1.1, ?_⟩
      change hitPoint ξ c0 (L.incl (H q)) ∈ D.toFun '' W
      rw [h1.2]
      exact ⟨_, hq, rfl⟩
    have hwq : w (H q) = (X (q.1, sc q.2), sc q.2) := by
      change D.inv (hitPoint ξ c0 (L.incl (H q))) = _
      rw [h1.2]
      exact D.inv_apply _ (hWd hq)
    refine ⟨hT', Prod.ext (Subtype.ext ?_) ?_⟩
    · change (ang (H q) : EuclideanSpace ℝ (Fin (d + 1))) = q.1
      rw [hangv _ hT', hwq]
      change ‖X (q.1, sc q.2)‖⁻¹ • X (q.1, sc q.2) = q.1
      rw [hXn]
      exact inv_smul_smul₀ (Real.sqrt_pos.mpr (by positivity)).ne' _
    · change un (w (H q)).2 = q.2
      rw [hwq]
      exact hun_sc _
  have hright : ∀ z ∈ T, H (inv z) = z := by
    intro z hz
    obtain ⟨hwW, hwe⟩ := hwT z hz
    set x' := (w z).1 with hx'
    set y' := (w z).2 with hy'
    have hy'd : ‖y'‖ < δ := hwW.2.2
    have hfw : f (D.toFun (w z)) = c0 := by
      rw [hwe]
      exact value_hitPoint hz.1
    have hxsq : ‖x'‖ ^ 2 = r ^ 2 + ‖y'‖ ^ 2 := by
      rw [D.value _ (hWd hwW)] at hfw
      change f p - ‖x'‖ ^ 2 + ‖y'‖ ^ 2 = c0 at hfw
      rw [hc0] at hfw
      linarith
    have hg : g0 (inv z) = D.toFun (w z) := by
      change D.toFun (X (ang z, sc (un y')), sc (un y')) = D.toFun (w z)
      rw [hsc_un y' hy'd]
      congr 1
      refine Prod.ext ?_ rfl
      change √(r ^ 2 + ‖y'‖ ^ 2) • (ang z : EuclideanSpace ℝ (Fin (d + 1))) = x'
      rw [← hxsq, Real.sqrt_sq (norm_nonneg _), hangv z hz]
      exact smul_inv_smul₀ (norm_ne_zero_iff.mpr hwW.1) x'
    apply L.isSmoothEmbedding.isEmbedding.injective
    rw [hH, hg, hwe]
    exact (hitPoint_hitPoint hc0I hz.1 (hincla z)).2
  have hinvs : ContMDiffOn J ((𝓡 d).prod (𝓡 (k + 2 - (d + 1)))) ∞ inv T := by
    have h1 : ContMDiffOn J I ∞ (fun z => hitPoint ξ c0 (L.incl z)) T :=
      (contMDiffOn_hitPoint ξ c0).comp L.isSmoothEmbedding.contMDiff.contMDiffOn fun z hz => hz.1
    have h2 : ContMDiffOn J
        𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1)) × EuclideanSpace ℝ (Fin (k + 2 - (d + 1)))) ∞ w T :=
      D.contMDiffOn_inv.comp h1 fun z hz => image_mono hWd hz.2
    have hx : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ∞ (fun z => (w z).1) T :=
      (contDiff_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (d + 1)))
        (F := EuclideanSpace ℝ (Fin (k + 2 - (d + 1))))).contMDiff.comp_contMDiffOn h2
    have hy : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 2 - (d + 1)))) ∞
        (fun z => (w z).2) T :=
      (contDiff_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (d + 1)))
        (F := EuclideanSpace ℝ (Fin (k + 2 - (d + 1))))).contMDiff.comp_contMDiffOn h2
    have hun_s : ContMDiffOn J (𝓡 (k + 2 - (d + 1))) ∞ (fun z => un (w z).2) T := by
      have h3 : ContDiffOn ℝ ∞ un (ball 0 δ) := by
        intro y hy
        have hyd := mem_ball_zero_iff.mp hy
        have h4 : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (k + 2 - (d + 1))) =>
            √(δ ^ 2 - ‖y‖ ^ 2)) y :=
          (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).sqrt (hunpos y hyd).ne'
        exact ((h4.inv (Real.sqrt_pos.mpr (hunpos y hyd)).ne').smul
          contDiffAt_id).contDiffWithinAt
      exact h3.contMDiffOn.comp hy fun z hz => mem_ball_zero_iff.mpr (hwT z hz).1.2.2
    have hang_s : ContMDiffOn J (𝓡 d) ∞ ang T := by
      set U : Opens L.manifold := ⟨T, hTo⟩ with hU
      set e : U → EuclideanSpace ℝ (Fin (d + 1)) := fun z => ‖(w z.1).1‖⁻¹ • (w z.1).1 with he
      have he1 : ContMDiff J 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ∞ e := by
        intro z
        have h3 : ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) ∞
            (fun y => ‖(w y).1‖⁻¹ • (w y).1) z.1 := by
          have h4 : ContDiffAt ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (d + 1)) => ‖x‖⁻¹ • x)
              (w z.1).1 := by
            have hne : (w z.1).1 ≠ 0 := (hwT _ z.2).1.1
            exact ((contDiffAt_norm ℝ hne).inv (norm_ne_zero_iff.mpr hne)).smul contDiffAt_id
          exact h4.comp_contMDiffAt (f := fun y => (w y).1)
            ((hx _ z.2).contMDiffAt (hTo.mem_nhds z.2))
        exact h3.comp z contMDiff_subtype_val.contMDiffAt
      have h5 := he1.codRestrict_sphere (n := d) fun z => hmemS _ z.2
      intro z hz
      have h6 : ContMDiffAt J (𝓡 d) ∞ (fun y : U => ang y.1) ⟨z, hz⟩ := by
        refine (h5 ⟨z, hz⟩).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
        exact Subtype.ext (hangv _ y.2)
      exact (contMDiffAt_subtype_iff.mp h6).contMDiffWithinAt
    exact hang_s.prodMk hun_s
  have hlocal : IsLocalDiffeomorph ((𝓡 d).prod (𝓡 (k + 2 - (d + 1)))) J ∞ H := by
    intro q
    let Ψ : PartialDiffeomorph ((𝓡 d).prod (𝓡 (k + 2 - (d + 1)))) J
        (HandleSphere (d + 1) × EuclideanSpace ℝ (Fin (k + 2 - (d + 1)))) L.manifold ∞ :=
      { toFun := H
        invFun := inv
        source := univ
        target := T
        map_source' := fun q _ => (hmapT q).1
        map_target' := fun _ _ => mem_univ _
        left_inv' := fun q _ => (hmapT q).2
        right_inv' := fun z hz => hright z hz
        open_source := isOpen_univ
        open_target := hTo
        contMDiffOn_toFun := hHs.contMDiffOn
        contMDiffOn_invFun := hinvs }
    exact Ψ.isLocalDiffeomorphAt _ _ _ (mem_univ q)
  have hinj : Injective H := LeftInverse.injective fun q => (hmapT q).2
  refine ⟨H, ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hHs.continuous hinj
    hlocal.isOpenMap, hlocal⟩, ?_, sc, hscs, smul_zero _, LeftInverse.injective hun_sc,
    fun y => (hscn y).le.trans hδr, fun θ y => ⟨hg0hit (θ, y), hH (θ, y)⟩⟩
  have hsc0 : sc 0 = 0 := smul_zero _
  have hg00 : ∀ θ, g0 (θ, 0) = h0 (θ, 0) := fun θ => by
    change h0 (θ, sc 0) = h0 (θ, 0)
    rw [hsc0]
  ext z
  constructor
  · rintro ⟨θ, rfl⟩
    change L.incl (H (θ, 0)) ∈ ξ.leftHandSet p
    have hn : ‖((θ, 0) : HandleSphere (d + 1) ×
        EuclideanSpace ℝ (Fin (k + 2 - (d + 1)))).2‖ ≤ r := by simp [hr0.le]
    have hwl : h0 (θ, 0) ∈ ξ.leftHandSet p := by
      refine D.mem_leftHandSet ?_
      rw [← hr]
      exact (hXlt _ hn).le
    have hwI : f (h0 (θ, 0)) ∈ Ioo (0 : ℝ) 1 := (hval _ hn).symm ▸ hc0I
    have hlim := (mem_leftHandSet_iff ξ hwI hp).mp hwl
    have hzI : f (L.incl (H (θ, 0))) ∈ Ioo (0 : ℝ) 1 := (hincla _).symm ▸ haI
    refine (mem_leftHandSet_iff ξ hzI hp).mpr ?_
    rw [hH, hg00]
    exact (tendsto_flow_flow_iff ξ _ _ _).mpr hlim
  · intro hz
    obtain ⟨hhit, x, hx, hxv⟩ := D.exists_disc_point hp L ha hap hz
    have hθx : r⁻¹ • x ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr0.le), hx,
        ← hr, inv_mul_cancel₀ hr0.ne']
    refine ⟨⟨_, hθx⟩, ?_⟩
    apply L.isSmoothEmbedding.isEmbedding.injective
    have h1 : h0 (⟨_, hθx⟩, 0) = hitPoint ξ c0 (L.incl z) := by
      rw [← hxv]
      change D.toFun (√(r ^ 2 + ‖(0 : EuclideanSpace ℝ (Fin (k + 2 - (d + 1))))‖ ^ 2) •
        (r⁻¹ • x), 0) = D.toFun (x, 0)
      rw [norm_zero, zero_pow two_ne_zero, add_zero, Real.sqrt_sq hr0.le,
        smul_inv_smul₀ hr0.ne']
    change L.incl (H (⟨_, hθx⟩, 0)) = L.incl z
    rw [hH, hg00, h1]
    exact (hitPoint_hitPoint hc0I hhit (hincla z)).2

theorem exists_shrunk_disc (ξ : f.GradientLikeField) {p : c.total} {l : ℕ}
    (hp : p ∈ ξ.criticalOfIndex l) {a : ℝ} (hap : a < f p) :
    ∃ D : ModelDisc ξ p l, a < f p - D.radius ^ 2 := by
  obtain ⟨D0⟩ := nonempty_modelDisc ξ hp
  have hgap : 0 < f p - a := sub_pos.mpr hap
  set ρ := min D0.radius (min (f p - a) 1 / 2) with hρ
  have hρ0 : 0 < ρ := lt_min D0.radius_pos (half_pos (lt_min hgap one_pos))
  refine ⟨D0.shrink hρ0 (min_le_left _ _), ?_⟩
  change a < f p - ρ ^ 2
  have h1 : ρ ≤ min (f p - a) 1 / 2 := min_le_right _ _
  have h2 : min (f p - a) 1 ≤ 1 := min_le_right _ _
  have h3 : min (f p - a) 1 ≤ f p - a := min_le_left _ _
  have h4 : ρ ^ 2 ≤ ρ * 1 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith) hρ0.le
  linarith

theorem exists_levelSphere (ξ : f.GradientLikeField) {p : c.total} {l : ℕ}
    (hp : p ∈ ξ.criticalOfIndex l) (hl : l ≤ k + 2) (hl1 : l ≠ 1) {a : ℝ} (L : f.Level a)
    (ha : 0 < a) (hap : a < f p)
    (hreg : ∀ q ∈ f.criticalPoints, q ≠ p → a ≤ f q →
      ¬(ξ.rightHandSet q ∩ ξ.leftHandSet p).Nonempty) :
    ∃ H : HandleSphere l × EuclideanSpace ℝ (Fin (k + 2 - l)) → L.manifold,
      IsSmoothOpenEmbedding ((𝓡 (l - 1)).prod (𝓡 (k + 2 - l))) (manifoldModel (k + 1)) H ∧
      Manifold.IsSmoothEmbedding (𝓡 (l - 1)) (manifoldModel (k + 1)) ∞ (fun θ => H (θ, 0)) ∧
      range (fun θ => H (θ, 0)) = L.incl ⁻¹' ξ.leftHandSet p := by
  have hpc : p ∈ f.criticalPoints := hp.1
  obtain ⟨D, hDr⟩ := exists_shrunk_disc ξ hp hap
  rcases Nat.lt_or_ge l 2 with h | h
  · obtain rfl : l = 0 := by omega
    have : IsEmpty (HandleSphere 0 × EuclideanSpace ℝ (Fin (k + 2 - 0))) :=
      ⟨fun q => isEmptyElim q.1⟩
    refine ⟨fun q => isEmptyElim q, ⟨?_, fun q => isEmptyElim q⟩, ⟨?_, ?_⟩, ?_⟩
    · exact IsOpenEmbedding.of_continuous_injective_isOpenMap
        (continuous_of_discreteTopology) (fun q => isEmptyElim q)
        (fun s _ => by
          rw [show (fun q : HandleSphere 0 × EuclideanSpace ℝ (Fin (k + 2 - 0)) =>
            (isEmptyElim q : L.manifold)) '' s = ∅ from
              eq_empty_of_forall_notMem fun _ ⟨q, _⟩ => isEmptyElim q]
          exact isOpen_empty)
    · exact Manifold.IsImmersionOfComplement.isImmersion (F := PUnit.{1}) fun θ => isEmptyElim θ
    · exact (IsOpenEmbedding.of_continuous_injective_isOpenMap
        (f := fun θ : HandleSphere 0 => (isEmptyElim θ : L.manifold))
        continuous_of_discreteTopology (fun q => isEmptyElim q) (fun s _ => by
          rw [show (fun θ : HandleSphere 0 => (isEmptyElim θ : L.manifold)) '' s = ∅ from
            eq_empty_of_forall_notMem fun _ ⟨q, _⟩ => isEmptyElim q]
          exact isOpen_empty)).isEmbedding
    · rw [range_eq_empty]
      refine (eq_empty_of_forall_notMem fun z hz => ?_).symm
      obtain ⟨-, x, hx, -⟩ := D.exists_disc_point hpc L ha hDr hz
      rw [Subsingleton.elim x 0, norm_zero] at hx
      exact D.radius_pos.ne hx
  obtain ⟨d, rfl⟩ : ∃ d, l = d + 1 := ⟨l - 1, by omega⟩
  obtain ⟨H, hH, hrange, -⟩ := exists_sphereChart ξ D hpc L ha hDr hreg
  refine ⟨H, hH, ?_, hrange⟩
  exact isSmoothEmbedding_slice (by omega) (by omega) hH

end Novikov.SmoothCobordism.Level

namespace Novikov.SmoothCobordism.RelativeCobordism.MorseFunction

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

def Level.reverse {a : ℝ} (L : f.Level a) : f.reverse.Level (1 - a) where
  manifold := L.manifold
  incl := L.incl
  isSmoothEmbedding := L.isSmoothEmbedding
  range_eq := by
    rw [L.range_eq]
    ext x
    change f x = a ↔ 1 - f x = 1 - a
    exact ⟨fun h => by rw [h], fun h => by linarith⟩

end Novikov.SmoothCobordism.RelativeCobordism.MorseFunction

namespace Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField

universe u

open Novikov.SmoothCobordism.Level

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem exists_leftHandSphere (ξ : f.GradientLikeField) {p : c.total} {l : ℕ}
    (hp : p ∈ ξ.criticalOfIndex l) (hl : l ≤ k + 1) (hl1 : l ≠ 1) {a : ℝ} (L : f.Level a)
    (ha : 0 < a) (hap : a < f p)
    (hreg : ∀ r ∈ f.criticalPoints, r ≠ p → a ≤ f r →
      ¬(ξ.rightHandSet r ∩ ξ.leftHandSet p).Nonempty) :
    ∃ S : HandleSphere l → L.manifold,
      Manifold.IsSmoothEmbedding (𝓡 (l - 1)) (manifoldModel (k + 1)) ∞ S ∧
      range S = L.incl ⁻¹' ξ.leftHandSet p ∧
      range S ⊆ (manifoldModel (k + 1)).interior L.manifold ∧
      ∃ T : SurgeryTube L.manifold l (k + 1 - l), ∀ s, T.toFun (s, 0) = S s := by
  obtain ⟨H, hH, hS, hrange⟩ :=
    exists_levelSphere ξ hp (by omega) hl1 L ha hap hreg
  have hint : ∀ q, H q ∈ (manifoldModel (k + 1)).interior L.manifold := fun q =>
    ((hH.isLocalDiffeomorph q).isInteriorPoint_iff (by simp)).mp
      BoundarylessManifold.isInteriorPoint
  refine ⟨fun θ => H (θ, 0), hS, hrange, range_subset_iff.mpr fun θ => hint _, ?_⟩
  have key : ∀ m, k + 2 - l = m + 1 → m = k + 1 - l := fun m h => by omega
  obtain ⟨m, hm⟩ : ∃ m, k + 2 - l = m + 1 := ⟨k + 1 - l, by omega⟩
  obtain rfl := key m hm
  revert H
  rw [hm]
  intro H hH _ _ _
  exact ⟨{ dim_eq := by omega
           toFun := H
           isSmoothOpenEmbedding := hH }, fun _ => rfl⟩

theorem exists_leftHandSphereEmbedding (ξ : f.GradientLikeField) {p : c.total} {l : ℕ}
    (hp : p ∈ ξ.criticalOfIndex l) (hl1 : l ≠ 1) {a : ℝ} (L : f.Level a) (ha : 0 < a)
    (hap : a < f p)
    (hreg : ∀ r ∈ f.criticalPoints, r ≠ p → a ≤ f r →
      ¬(ξ.rightHandSet r ∩ ξ.leftHandSet p).Nonempty) :
    ∃ S : HandleSphere l → L.manifold,
      Manifold.IsSmoothEmbedding (𝓡 (l - 1)) (manifoldModel (k + 1)) ∞ S ∧
      range S = L.incl ⁻¹' ξ.leftHandSet p ∧
      range S ⊆ (manifoldModel (k + 1)).interior L.manifold := by
  have hle : l ≤ k + 2 := hp.2 ▸ ξ.index_le p hp.1
  obtain ⟨H, hH, hS, hrange⟩ := exists_levelSphere ξ hp hle hl1 L ha hap hreg
  have hint : ∀ q, H q ∈ (manifoldModel (k + 1)).interior L.manifold := fun q =>
    ((hH.isLocalDiffeomorph q).isInteriorPoint_iff (by simp)).mp
      BoundarylessManifold.isInteriorPoint
  exact ⟨fun θ => H (θ, 0), hS, hrange, range_subset_iff.mpr fun θ => hint _⟩

theorem exists_leftHandSet_pair (ξ : f.GradientLikeField) {p : c.total}
    (hp : p ∈ ξ.criticalOfIndex 1) {a : ℝ} (L : f.Level a) (ha : 0 < a) (hap : a < f p)
    (hreg : ∀ r ∈ f.criticalPoints, r ≠ p → a ≤ f r →
      ¬(ξ.rightHandSet r ∩ ξ.leftHandSet p).Nonempty) :
    ∃ x y : L.manifold, x ≠ y ∧ L.incl ⁻¹' ξ.leftHandSet p = {x, y} ∧
      x ∈ (manifoldModel (k + 1)).interior L.manifold ∧
      y ∈ (manifoldModel (k + 1)).interior L.manifold := by
  obtain ⟨D, hDr⟩ := exists_shrunk_disc ξ hp hap
  obtain ⟨H, hH, hrange, -⟩ := exists_sphereChart (d := 0) ξ D hp.1 L ha hDr hreg
  have hint : ∀ q, H q ∈ (manifoldModel (k + 1)).interior L.manifold := fun q =>
    ((hH.isLocalDiffeomorph q).isInteriorPoint_iff (by simp)).mp
      BoundarylessManifold.isInteriorPoint
  have hmem : ∀ t : ℝ, |t| = 1 →
      EuclideanSpace.single (0 : Fin 1) t ∈ sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := by
    intro t ht
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, Real.norm_eq_abs, ht]
  set θp : HandleSphere 1 := ⟨_, hmem 1 abs_one⟩ with hθp
  set θm : HandleSphere 1 := ⟨_, hmem (-1) (by rw [abs_neg, abs_one])⟩ with hθm
  have hθ : ∀ θ : HandleSphere 1, θ = θp ∨ θ = θm := by
    intro θ
    have h1 : (θ : EuclideanSpace ℝ (Fin 1)) =
        EuclideanSpace.single 0 ((θ : EuclideanSpace ℝ (Fin 1)) 0) := by
      refine PiLp.ext fun i => ?_
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [PiLp.single_eq_same]
    have h2 : |(θ : EuclideanSpace ℝ (Fin 1)) 0| = 1 := by
      have h3 := mem_sphere_zero_iff_norm.mp θ.2
      rw [h1, PiLp.norm_single, Real.norm_eq_abs] at h3
      exact h3
    rcases (abs_eq zero_le_one).mp h2 with h | h
    · exact Or.inl (Subtype.ext (by rw [h1, h]))
    · exact Or.inr (Subtype.ext (by rw [h1, h]))
  have hne : θp ≠ θm := by
    intro h
    have h1 := congrArg (fun θ : HandleSphere 1 => (θ : EuclideanSpace ℝ (Fin 1)) 0) h
    change (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 =
      (EuclideanSpace.single (0 : Fin 1) (-1 : ℝ)) 0 at h1
    rw [PiLp.single_eq_same, PiLp.single_eq_same] at h1
    norm_num at h1
  refine ⟨H (θp, 0), H (θm, 0), fun h => hne (Prod.ext_iff.mp
    (hH.isOpenEmbedding.injective h)).1, ?_, hint _, hint _⟩
  rw [← hrange]
  ext z
  constructor
  · rintro ⟨θ, rfl⟩
    rcases hθ θ with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    exacts [⟨θp, rfl⟩, ⟨θm, rfl⟩]

theorem exists_rightHandSet_pair (ξ : f.GradientLikeField) {p : c.total}
    (hp : p ∈ ξ.criticalOfIndex (k + 1)) {a : ℝ} (L : f.Level a) (ha : a < 1) (hap : f p < a)
    (hreg : ∀ r ∈ f.criticalPoints, r ≠ p → f r ≤ a →
      ¬(ξ.rightHandSet p ∩ ξ.leftHandSet r).Nonempty) :
    ∃ x y : L.manifold, x ≠ y ∧ L.incl ⁻¹' ξ.rightHandSet p = {x, y} ∧
      x ∈ (manifoldModel (k + 1)).interior L.manifold ∧
      y ∈ (manifoldModel (k + 1)).interior L.manifold := by
  obtain ⟨hpc, hidx⟩ := hp
  have hpr : p ∈ f.reverse.criticalPoints := by rwa [criticalPoints_reverse]
  have hp' : p ∈ ξ.reverse.criticalOfIndex 1 :=
    ⟨hpr, by rw [ξ.index_reverse p hpr hpc, hidx]; omega⟩
  have h := exists_leftHandSet_pair ξ.reverse hp' (L.reverse) (sub_pos.mpr ha)
    (by change 1 - a < 1 - f p; linarith) fun q hq hqp hqa => by
      rw [criticalPoints_reverse] at hq
      rw [ξ.rightHandSet_reverse, ξ.leftHandSet_reverse, inter_comm]
      refine hreg q hq hqp ?_
      change 1 - a ≤ 1 - f q at hqa
      linarith
  rw [ξ.leftHandSet_reverse] at h
  exact h

theorem exists_rightHandSphere (ξ : f.GradientLikeField) {p : c.total} {l : ℕ}
    (hp : p ∈ ξ.criticalOfIndex l) (hl1 : l ≠ k + 1) {a : ℝ} (L : f.Level a) (ha : a < 1)
    (hap : f p < a)
    (hreg : ∀ r ∈ f.criticalPoints, r ≠ p → f r ≤ a →
      ¬(ξ.rightHandSet p ∩ ξ.leftHandSet r).Nonempty) :
    ∃ S : HandleSphere (k + 2 - l) → L.manifold,
      Manifold.IsSmoothEmbedding (𝓡 (k + 2 - l - 1)) (manifoldModel (k + 1)) ∞ S ∧
      range S = L.incl ⁻¹' ξ.rightHandSet p ∧
      range S ⊆ (manifoldModel (k + 1)).interior L.manifold := by
  obtain ⟨hpc, hidx⟩ := hp
  have hle : l ≤ k + 2 := hidx ▸ ξ.index_le p hpc
  have hpr : p ∈ f.reverse.criticalPoints := by rwa [criticalPoints_reverse]
  have hp' : p ∈ ξ.reverse.criticalOfIndex (k + 2 - l) :=
    ⟨hpr, by rw [ξ.index_reverse p hpr hpc, hidx]⟩
  obtain ⟨H, hH, hS, hrange⟩ := exists_levelSphere ξ.reverse hp' (by omega) (by omega) L.reverse
    (sub_pos.mpr ha) (by change 1 - a < 1 - f p; linarith) fun q hq hqp hqa => by
      rw [criticalPoints_reverse] at hq
      rw [ξ.rightHandSet_reverse, ξ.leftHandSet_reverse, inter_comm]
      refine hreg q hq hqp ?_
      change 1 - a ≤ 1 - f q at hqa
      linarith
  have hint : ∀ q, H q ∈ (manifoldModel (k + 1)).interior L.manifold := fun q =>
    ((hH.isLocalDiffeomorph q).isInteriorPoint_iff (by simp)).mp
      BoundarylessManifold.isInteriorPoint
  rw [ξ.leftHandSet_reverse] at hrange
  exact ⟨fun θ => H (θ, 0), hS, hrange, range_subset_iff.mpr fun θ => hint _⟩

end Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.GradientLikeField
