module

public import Novikov.SmoothStructure.Handle.Collar
public import Novikov.SmoothStructure.Handle.HalfBox
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff

namespace Novikov.Collaring

variable {p : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace p) M]
  [IsManifold (manifoldModel p) ∞ M]

abbrev parameterModel (p : ℕ) := 𝓘(ℝ, ℝ).prod (collarModel p)

structure CollarIsotopy (p : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (ManifoldHalfSpace p) M] extends
    (ℝ × M × Time) ≃ₘ^∞⟮parameterModel p, parameterModel p⟯ (ℝ × M × Time) where
  fst_apply : ∀ z, (toFun z).1 = z.1
  zero_apply : ∀ z : M × Time, toFun (0, z) = (0, z)

def CollarEmbedding.IsTimePreserving (κ : CollarEmbedding p M) (W : Set (M × Time)) : Prop :=
  IsOpen W ∧ (∀ x, (x, atTime 0) ∈ W) ∧ W ⊆ κ.source ∧ ∀ z ∈ W, (κ.toFun z).2 = z.2

theorem exists_boundary_preservation {κ : CollarEmbedding p M} {W : Set (M × Time)}
    (hκ : κ.IsTimePreserving W) (x₀ : M) {ρ a : ℝ}
    (hbox : box (extChartAt (manifoldModel p) x₀ x₀) (5 * ρ)
      ⊆ (extChartAt (manifoldModel p) x₀).target) (hρ : 0 < ρ)
    (ha : ∀ v ∈ box (extChartAt (manifoldModel p) x₀ x₀) (4 * ρ), ∀ r ∈ Icc (0 : ℝ) a,
      ((extChartAt (manifoldModel p) x₀).symm v, atTime r) ∈ W ∧
        (κ.toFun ((extChartAt (manifoldModel p) x₀).symm v, atTime r)).1
          ∈ (extChartAt (manifoldModel p) x₀).source)
    {F : ℝ × (Fin p → ℝ) → (Fin p → ℝ)}
    (hF : ∀ r v, F (r, v) = extChartAt (manifoldModel p) x₀
      (κ.toFun ((extChartAt (manifoldModel p) x₀).symm v, atTime r)).1)
    (hFs : ∀ r ∈ Icc (0 : ℝ) a, ∀ v ∈ box (extChartAt (manifoldModel p) x₀ x₀) (4 * ρ),
      DifferentiableWithinAt ℝ (fun u => F (r, u))
        (box (extChartAt (manifoldModel p) x₀ x₀) (4 * ρ)) v)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) a) {v : Fin p → ℝ}
    (hv : v ∈ openBox (extChartAt (manifoldModel p) x₀ x₀) (4 * ρ)) (i : Fin p) (hi : i.val = 0)
    (hvi : v i = 0) : F (r, v) i = 0 := by
  set e := extChartAt (manifoldModel p) x₀ with he
  set v₀ := e x₀ with hv₀
  have hvbox : v ∈ box v₀ (4 * ρ) := openBox_subset_box _ _ hv
  have box45 : box v₀ (4 * ρ) ⊆ box v₀ (5 * ρ) :=
    inter_subset_inter_left _ (closedBall_subset_closedBall (by linarith))
  have hvt : v ∈ e.target := hbox (box45 hvbox)
  set x := e.symm v with hx
  have hxW := ha v hvbox r hr
  set z : M × Time := (x, atTime r) with hz
  have hzs : z ∈ κ.source := hκ.2.2.1 hxW.1
  set y := (κ.toFun z).1 with hy
  have hy2 : (κ.toFun z).2 = atTime r := hκ.2.2.2 z hxW.1
  have hκz : κ.toFun z = (y, atTime r) := Prod.ext rfl hy2
  have hFv : F (r, v) = e y := hF r v
  have hys : y ∈ e.source := hxW.2
  have hFmem : F (r, v) ∈ halfSpace p := by
    have h := extChartAt_target_subset_range (I := manifoldModel p) x₀ (e.map_source hys)
    rw [range_manifoldModel_eq] at h
    rwa [hFv]
  refine le_antisymm (not_lt.1 fun hpos => ?_) (hFmem i hi)
  set w := F (r, v) with hw
  set U : Set (Fin p → ℝ) := {u | 0 < u i} with hU
  have hUo : IsOpen U := isOpen_lt continuous_const (continuous_apply i)
  have hUh : U ⊆ halfSpace p := fun u hu j hj => by
    obtain rfl : j = i := Fin.ext (hj.trans hi.symm)
    exact le_of_lt hu
  have hwt : w ∈ e.target := by
    rw [hFv]
    exact e.map_source hys
  have hew : e.symm w = y := by rw [hFv, e.left_inv hys]
  have htn : e.target ∈ 𝓝 w := by
    have h1 := extChartAt_target_mem_nhdsWithin_of_mem (I := manifoldModel p) hwt
    rw [range_manifoldModel_eq] at h1
    rwa [nhdsWithin_eq_nhds.2 (Filter.mem_of_superset (hUo.mem_nhds hpos) hUh)] at h1
  let ι : (Fin p → ℝ) → M × Time := fun u => (e.symm u, atTime r)
  have ιc : ContinuousAt ι w :=
    ((continuousOn_extChartAt_symm (I := manifoldModel p) x₀).continuousAt htn).prodMk
      continuousAt_const
  have ιw : ι w = κ.toFun z := by
    rw [hκz]
    exact Prod.ext hew rfl
  have hzt : κ.toFun z ∈ κ.target := κ.map_source hzs
  have invc : ContinuousAt κ.invFun (κ.toFun z) :=
    κ.contMDiffOn_invFun.continuousOn.continuousAt (κ.open_target.mem_nhds hzt)
  have hinv : κ.invFun (κ.toFun z) = z := κ.left_inv hzs
  have cinv : ContinuousAt (fun u => κ.invFun (ι u)) w := by
    refine ContinuousAt.comp ?_ ιc
    rw [ιw]
    exact invc
  have cinvw : κ.invFun (ι w) = z := by rw [ιw, hinv]
  set G : (Fin p → ℝ) → (Fin p → ℝ) := fun u => e (κ.invFun (ι u)).1 with hG
  have ev : ∀ᶠ u in 𝓝 w, u ∈ e.target ∧ u ∈ U ∧ ι u ∈ κ.target ∧ κ.invFun (ι u) ∈ W ∧
      (κ.invFun (ι u)).1 ∈ e.source ∧ G u ∈ openBox v₀ (4 * ρ) := by
    have h3 : ∀ᶠ u in 𝓝 w, ι u ∈ κ.target :=
      ιc.eventually_mem (κ.open_target.mem_nhds (ιw ▸ hzt))
    have h4 : ∀ᶠ u in 𝓝 w, κ.invFun (ι u) ∈ W :=
      cinv.eventually_mem (hκ.1.mem_nhds (cinvw.symm ▸ hxW.1))
    have h5 : ∀ᶠ u in 𝓝 w, (κ.invFun (ι u)).1 ∈ e.source := by
      refine cinv.fst.eventually_mem (extChartAt_source_mem_nhds' (I := manifoldModel p) ?_)
      rw [cinvw]
      exact e.map_target hvt
    have h6 : ∀ᶠ u in 𝓝 w, G u ∈ ball v₀ (4 * ρ) := by
      have c : ContinuousAt G w := by
        refine ContinuousAt.comp (g := e) ?_ cinv.fst
        rw [cinvw]
        exact continuousAt_extChartAt' (e.map_target hvt)
      refine c.eventually_mem (isOpen_ball.mem_nhds ?_)
      have : G w = v := by
        change e (κ.invFun (ι w)).1 = v
        rw [cinvw]
        exact e.right_inv hvt
      rw [this]
      exact hv.1
    filter_upwards [htn, hUo.mem_nhds hpos, h3, h4, h5, h6] with u h1 h2 h3 h4 h5 h6
    refine ⟨h1, h2, h3, h4, h5, h6, ?_⟩
    have h := extChartAt_target_subset_range (I := manifoldModel p) x₀ (e.map_source h5)
    rw [range_manifoldModel_eq] at h
    exact h
  have Gw : G w = v := by
    change e (κ.invFun (ι w)).1 = v
    rw [cinvw]
    exact e.right_inv hvt
  have FG : ∀ᶠ u in 𝓝 w, F (r, G u) = u := by
    filter_upwards [ev] with u ⟨h1, _, h3, h4, h5, _⟩
    set z' := κ.invFun (ι u) with hz'
    have k1 : κ.toFun z' = ι u := κ.right_inv h3
    have k2 : z'.2 = atTime r := by
      rw [← hκ.2.2.2 z' h4, k1]
    have k3 : (e.symm (G u), atTime r) = z' := Prod.ext (e.left_inv h5) k2.symm
    rw [hF, k3, k1]
    exact e.right_inv h1
  have Gd : DifferentiableAt ℝ G w := by
    have s1 : ContMDiffAt 𝓘(ℝ, Fin p → ℝ) (manifoldModel p) ∞ e.symm w :=
      (contMDiffOn_extChartAt_symm x₀).contMDiffAt htn
    have s2 : ContMDiffAt 𝓘(ℝ, Fin p → ℝ) (collarModel p) ∞ ι w := s1.prodMk contMDiffAt_const
    have s3 : ContMDiffAt 𝓘(ℝ, Fin p → ℝ) (collarModel p) ∞ (fun u => κ.invFun (ι u)) w := by
      refine ContMDiffAt.comp w ?_ s2
      rw [ιw]
      exact κ.contMDiffOn_invFun.contMDiffAt (κ.open_target.mem_nhds hzt)
    have s4 : ContMDiffAt 𝓘(ℝ, Fin p → ℝ) 𝓘(ℝ, Fin p → ℝ) ∞ G w := by
      refine ContMDiffAt.comp (g := e) w ?_ s3.fst
      rw [cinvw]
      exact contMDiffAt_extChartAt' (by
        rw [← extChartAt_source (manifoldModel p)]
        exact e.map_target hvt)
    exact (contMDiffAt_iff_contDiffAt.1 s4).differentiableAt (by simp)
  have dG0 : ∀ h : Fin p → ℝ, fderiv ℝ G w h i = 0 := by
    intro h
    have hmin : IsLocalMin (fun u => G u i) w := by
      filter_upwards [ev] with u ⟨_, _, _, _, _, h6⟩
      rw [Gw, hvi]
      exact h6.2 i hi
    have d := (hasFDerivAt_apply (𝕜 := ℝ) i (G w)).comp w Gd.hasFDerivAt
    have z0 := hmin.hasFDerivAt_eq_zero d
    exact DFunLike.congr_fun z0 h
  have boxn : box v₀ (4 * ρ) ∈ 𝓝[openBox v₀ (4 * ρ)] v :=
    mem_of_superset self_mem_nhdsWithin (openBox_subset_box _ _)
  have dF := (hFs r hr v hvbox).hasFDerivWithinAt
  set A := fderivWithin ℝ (fun u => F (r, u)) (box v₀ (4 * ρ)) v with hA
  have dF' : HasFDerivWithinAt (fun u => F (r, u)) A (openBox v₀ (4 * ρ)) (G w) := by
    rw [Gw]
    exact dF.mono (openBox_subset_box _ _)
  have ev' : ∀ᶠ u in 𝓝 w, G u ∈ openBox v₀ (4 * ρ) := ev.mono fun u h => h.2.2.2.2.2
  have comp : HasFDerivWithinAt ((fun u => F (r, u)) ∘ G) (A.comp (fderiv ℝ G w))
      (G ⁻¹' openBox v₀ (4 * ρ)) w :=
    dF'.comp w Gd.hasFDerivAt.hasFDerivWithinAt (mapsTo_preimage _ _)
  have comp' : HasFDerivAt ((fun u => F (r, u)) ∘ G) (A.comp (fderiv ℝ G w)) w :=
    comp.hasFDerivAt ev'
  have idd : HasFDerivAt ((fun u => F (r, u)) ∘ G) (ContinuousLinearMap.id ℝ (Fin p → ℝ)) w :=
    (hasFDerivAt_id w).congr_of_eventuallyEq (FG.mono fun u h => h)
  have eq := comp'.unique idd
  have surj : Surjective (fderiv ℝ G w) := by
    have inj : Injective (fderiv ℝ G w) := by
      intro h1 h2 h
      have k1 := DFunLike.congr_fun eq h1
      have k2 := DFunLike.congr_fun eq h2
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at k1 k2
      rw [← k1, ← k2, h]
    exact surjective_of_injective_endomorphism _ inj
  obtain ⟨h, hh⟩ := surj (Pi.single i 1)
  have := dG0 h
  rw [hh, Pi.single_eq_same] at this
  exact one_ne_zero this

theorem exists_chart_step [T2Space M] (x₀ : M) {U : Set M} (hU : IsOpen U) (hx₀ : x₀ ∈ U) :
    ∃ (V K : Set M) (φ : M → ℝ), IsOpen V ∧ x₀ ∈ V ∧ IsCompact K ∧ V ⊆ K ∧ K ⊆ U ∧
      (∀ x ∈ V, φ x = 1) ∧ (∀ x, 0 ≤ φ x ∧ φ x ≤ 1) ∧ Continuous φ ∧
      ∀ (κ : CollarEmbedding p M) (W : Set (M × Time)), κ.IsTimePreserving W →
      ∀ N : Set ((M × Time) × (M × Time)), IsOpen N → (∀ z, (z, z) ∈ N) → ∀ cmax > (0 : ℝ),
        ∃ c > (0 : ℝ), c ≤ cmax ∧ ∃ Q : CollarIsotopy p M,
          (∀ l z, z.1 ∉ K ∨ c ≤ time z.2 → Q.toFun (l, z) = (l, z)) ∧
          (∀ l z, ((Q.toFun (l, z)).2, z) ∈ N) ∧
          (∀ l z, z ∉ W → Q.toFun (l, z) = (l, z)) ∧
          ∀ l z, z ∈ W → (Q.toFun (l, z)).2 ∈ κ.source ∧
            κ.toFun (Q.toFun (l, z)).2 = ((κ.toFun (z.1,
              atTime (time z.2 * (1 - step l * (1 - step (time z.2 / c)) * φ z.1)))).1, z.2) := by
  classical
  set e := extChartAt (manifoldModel p) x₀ with he
  set v₀ := e x₀ with hv₀
  have hv₀t : v₀ ∈ e.target := mem_extChartAt_target x₀
  have hv₀h : v₀ ∈ halfSpace p := by
    rw [← range_manifoldModel_eq]
    exact extChartAt_target_subset_range x₀ hv₀t
  obtain ⟨ρ, hρ, hboxU⟩ : ∃ ρ > (0 : ℝ), box v₀ (7 * ρ) ⊆ e.target ∩ e.symm ⁻¹' U := by
    have h := extChartAt_target_mem_nhdsWithin (I := manifoldModel p) x₀
    rw [range_manifoldModel_eq] at h
    have h' : e.symm ⁻¹' U ∈ 𝓝 v₀ := by
      refine (continuousAt_extChartAt_symm x₀).preimage_mem_nhds (hU.mem_nhds ?_)
      rwa [extChartAt_to_inv]
    obtain ⟨ε, hε, hs⟩ := Metric.mem_nhdsWithin_iff.1
      (inter_mem h (mem_nhdsWithin_of_mem_nhds h'))
    refine ⟨ε / 8, by positivity, fun v hv => hs ⟨?_, hv.2⟩⟩
    exact closedBall_subset_ball (by linarith) hv.1
  have hbox : box v₀ (7 * ρ) ⊆ e.target := hboxU.trans inter_subset_left
  have box57 : box v₀ (5 * ρ) ⊆ box v₀ (7 * ρ) :=
    inter_subset_inter_left _ (closedBall_subset_closedBall (by linarith))
  have box45 : box v₀ (4 * ρ) ⊆ box v₀ (5 * ρ) :=
    inter_subset_inter_left _ (closedBall_subset_closedBall (by linarith))
  have box5t : box v₀ (5 * ρ) ⊆ e.target := box57.trans hbox
  have box4t : box v₀ (4 * ρ) ⊆ e.target := box45.trans box5t
  have esc : ContinuousOn e.symm (box v₀ (5 * ρ)) :=
    (continuousOn_extChartAt_symm x₀).mono box5t
  obtain ⟨f, hf0, hf1⟩ : ∃ f : ContDiffBump v₀, f.rIn = ρ / 2 ∧ f.rOut = ρ :=
    ⟨⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩, rfl, rfl⟩
  have fs : ContDiff ℝ ∞ f := f.contDiff
  obtain ⟨Lf, hLf⟩ : ∃ Lf : NNReal, LipschitzWith Lf f :=
    fs.lipschitzWith_of_hasCompactSupport f.hasCompactSupport (by simp)
  have f_zero : ∀ v, v ∉ ball v₀ ρ → f v = 0 := fun v hv => by
    refine f.zero_of_le_dist ?_
    rw [hf1]
    exact not_lt.1 hv
  set φ : M → ℝ := fun x => if x ∈ e.source then f (e x) else 0 with hφ
  set K : Set M := e.symm '' box v₀ ρ with hK
  have box1 : box v₀ ρ ⊆ box v₀ (4 * ρ) :=
    inter_subset_inter_left _ (closedBall_subset_closedBall (by linarith))
  have Kc : IsCompact K := (isCompact_box v₀ ρ).image_of_continuousOn (esc.mono (box1.trans box45))
  have halfmem : ∀ x ∈ e.source, e x ∈ halfSpace p := fun x hx => by
    rw [← range_manifoldModel_eq]
    exact extChartAt_target_subset_range x₀ (e.map_source hx)
  have φK : ∀ x, x ∉ K → φ x = 0 := fun x hx => by
    simp only [hφ]
    split_ifs with h
    · refine f_zero _ fun hb => hx ⟨e x, ⟨ball_subset_closedBall hb, halfmem x h⟩, e.left_inv h⟩
    · rfl
  have φs : ContMDiff (manifoldModel p) 𝓘(ℝ, ℝ) ∞ φ := by
    refine contMDiff_of_tsupport fun x hx => ?_
    have hxK : x ∈ K := closure_minimal (fun y hy => by
      by_contra h
      exact hy (φK y h)) Kc.isClosed hx
    obtain ⟨v, hv, rfl⟩ := hxK
    have hs : e.symm v ∈ e.source := e.map_target (box4t (box1 hv))
    have hs' : e.symm v ∈ (chartAt (ManifoldHalfSpace p) x₀).source := by
      rwa [← extChartAt_source (manifoldModel p)]
    have h : ContMDiffAt (manifoldModel p) 𝓘(ℝ, ℝ) ∞ (f ∘ e) (e.symm v) :=
      fs.contMDiff.contMDiffAt.comp _ (contMDiffAt_extChartAt' hs')
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_extChartAt_source x₀).mem_nhds hs] with y hy
    exact ite_eq_left hy
  have φ01 : ∀ x, 0 ≤ φ x ∧ φ x ≤ 1 := fun x => by
    simp only [hφ]
    split_ifs
    exacts [⟨f.nonneg, f.le_one⟩, ⟨le_rfl, zero_le_one⟩]
  set V : Set M := e.source ∩ e ⁻¹' ball v₀ (ρ / 2) with hV
  have Vo : IsOpen V := (continuousOn_extChartAt x₀).isOpen_inter_preimage
    (isOpen_extChartAt_source x₀) isOpen_ball
  have x0V : x₀ ∈ V := ⟨mem_extChartAt_source x₀, mem_ball_self (half_pos hρ)⟩
  have VK : V ⊆ K := fun x hx => ⟨e x,
    ⟨closedBall_subset_closedBall (by linarith) (ball_subset_closedBall hx.2), halfmem x hx.1⟩,
    e.left_inv hx.1⟩
  have φ1 : ∀ x ∈ V, φ x = 1 := fun x hx => by
    simp only [hφ, ite_eq_left hx.1]
    refine f.one_of_mem_closedBall ?_
    rw [hf0]
    exact ball_subset_closedBall hx.2
  have KU : K ⊆ U := by
    rintro _ ⟨v, hv, rfl⟩
    exact (hboxU (inter_subset_inter_left _ (closedBall_subset_closedBall (by linarith)) hv)).2
  refine ⟨V, K, φ, Vo, x0V, Kc, VK, KU, φ1, φ01, φs.continuous,
    fun κ W hκ N hN hNd cmax hcmax => ?_⟩
  have h0box : ∀ v ∈ box v₀ (5 * ρ), (e.symm v, atTime 0) ∈ W ∧
      (κ.toFun (e.symm v, atTime 0)).1 ∈ e.source := by
    intro v hv
    refine ⟨hκ.2.1 _, ?_⟩
    rw [κ.map_zero]
    exact e.map_target (box5t hv)
  obtain ⟨a, ha0, ha5⟩ : ∃ a > (0 : ℝ), ∀ v ∈ box v₀ (5 * ρ), ∀ r ∈ Icc (0 : ℝ) a,
      (e.symm v, atTime r) ∈ W ∧ (κ.toFun (e.symm v, atTime r)).1 ∈ e.source := by
    have tube : ∀ v ∈ box v₀ (5 * ρ), ∀ᶠ q : (Fin p → ℝ) × ℝ in 𝓝[box v₀ (5 * ρ)] v ×ˢ 𝓝 0,
        (e.symm q.1, atTime q.2) ∈ W ∧ (κ.toFun (e.symm q.1, atTime q.2)).1 ∈ e.source := by
      intro v hv
      have c : Tendsto (fun q : (Fin p → ℝ) × ℝ => (e.symm q.1, atTime q.2))
          (𝓝[box v₀ (5 * ρ)] v ×ˢ 𝓝 0) (𝓝 (e.symm v, atTime 0)) :=
        ((esc v hv).tendsto.comp tendsto_fst).prodMk_nhds
          ((continuous_atTime.tendsto 0).comp tendsto_snd)
      have h1 := c.eventually (hκ.1.mem_nhds (h0box v hv).1)
      have c2 : ContinuousAt κ.toFun (e.symm v, atTime 0) :=
        κ.contMDiffOn_toFun.continuousOn.continuousAt (κ.open_source.mem_nhds (κ.zero_mem _))
      have h2 := (c2.fst.tendsto.comp c).eventually
        ((isOpen_extChartAt_source (I := manifoldModel p) x₀).mem_nhds (h0box v hv).2)
      exact h1.and h2
    have all : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ v ∈ box v₀ (5 * ρ), v ∈ box v₀ (5 * ρ) →
        (e.symm v, atTime r) ∈ W ∧ (κ.toFun (e.symm v, atTime r)).1 ∈ e.source := by
      refine (isCompact_box v₀ (5 * ρ)).eventually_forall_of_forall_eventually fun v hv => ?_
      have h := tube v hv
      rw [← nhdsWithin_univ (0 : ℝ), ← nhdsWithin_prod_eq, eventually_nhdsWithin_iff] at h
      exact ((continuous_swap.tendsto ((0 : ℝ), v)).eventually h).mono
        fun z hz hzb => hz ⟨hzb, mem_univ _⟩
    obtain ⟨ε, hε, hs⟩ := Metric.eventually_nhds_iff.1 all
    refine ⟨ε / 2, half_pos hε, fun v hv r hr => hs ?_ v hv hv⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
    exact hr.2.trans_lt (half_lt_self hε)
  have ha : ∀ v ∈ box v₀ (4 * ρ), ∀ r ∈ Icc (0 : ℝ) a,
      (e.symm v, atTime r) ∈ W ∧ (κ.toFun (e.symm v, atTime r)).1 ∈ e.source :=
    fun v hv r hr => ha5 v (box45 hv) r hr
  set F : ℝ × (Fin p → ℝ) → (Fin p → ℝ) := fun q =>
    e (κ.toFun (e.symm q.2, atTime q.1)).1 with hF
  have hFs5 : ContDiffOn ℝ ∞ F (Icc 0 a ×ˢ box v₀ (5 * ρ)) := by
    have h : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin p → ℝ)) 𝓘(ℝ, Fin p → ℝ) ∞ F
        (Icc 0 a ×ˢ box v₀ (5 * ρ)) := by
      have s1 : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin p → ℝ)) (collarModel p) ∞
          (fun q : ℝ × (Fin p → ℝ) => (e.symm q.2, atTime q.1)) (Icc 0 a ×ˢ box v₀ (5 * ρ)) := by
        refine ContMDiffOn.prodMk ?_ ?_
        · exact (contMDiffOn_extChartAt_symm x₀).comp contMDiffOn_snd fun q hq => box5t hq.2
        · exact contMDiffOn_atTime.comp contMDiffOn_fst fun q hq => hq.1.1
      have s2 := κ.contMDiffOn_toFun.comp s1 fun q hq => hκ.2.2.1 (ha5 _ hq.2 _ hq.1).1
      refine (contMDiffOn_extChartAt (I := manifoldModel p) (x := x₀)).comp
        (contMDiff_fst.comp_contMDiffOn s2) fun q hq => ?_
      rw [← extChartAt_source (manifoldModel p)]
      exact (ha5 _ hq.2 _ hq.1).2
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
    exact contMDiffOn_iff_contDiffOn.1 h
  set S : Set (ℝ × (Fin p → ℝ)) := Icc 0 a ×ˢ box v₀ (4 * ρ) with hS
  have hFs : ContDiffOn ℝ ∞ F S := hFs5.mono (prod_mono Subset.rfl box45)
  have boxu : UniqueDiffOn ℝ (box v₀ (4 * ρ)) := by
    refine uniqueDiffOn_convex (convex_box _ _) ?_
    have : (ball v₀ (4 * ρ) ∩ {v | ∀ i : Fin p, i.val = 0 → 0 < v i}).Nonempty := by
      refine ⟨fun i => if i.val = 0 then v₀ i + ρ else v₀ i, ?_, fun i hi => ?_⟩
      · refine mem_ball.2 (lt_of_le_of_lt ((dist_pi_le_iff hρ.le).2 fun i => ?_) (by linarith))
        split_ifs
        · rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hρ]
        · rw [dist_self]
          exact hρ.le
      · have := hv₀h i hi
        simp only [hi, ite_true]
        linarith
    refine this.mono (interior_maximal (fun v hv => ⟨ball_subset_closedBall hv.1,
      fun i hi => (hv.2 i hi).le⟩) (isOpen_ball.inter ?_))
    have : {v : Fin p → ℝ | ∀ i : Fin p, i.val = 0 → 0 < v i}
        = ⋂ i : Fin p, {v | i.val = 0 → 0 < v i} := by
      ext v
      simp
    rw [this]
    refine isOpen_iInter_of_finite fun i => ?_
    by_cases hi : i.val = 0
    · simp only [hi, true_implies]
      exact isOpen_lt continuous_const (continuous_apply i)
    · simp [hi]
  have Su : UniqueDiffOn ℝ S := (uniqueDiffOn_Icc ha0).prod boxu
  have F0 : ∀ v ∈ box v₀ (4 * ρ), F (0, v) = v := fun v hv => by
    change e (κ.toFun (e.symm v, atTime 0)).1 = v
    rw [κ.map_zero]
    exact e.right_inv (box4t hv)
  set D := fderivWithin ℝ F S with hD
  have Dc : ContinuousOn D S := hFs.continuousOn_fderivWithin Su (by simp)
  have Sc : IsCompact S := isCompact_Icc.prod (isCompact_box _ _)
  obtain ⟨C, hC⟩ := Sc.exists_bound_of_continuousOn Dc
  set L := max C 0 + 1 with hL
  have L0 : 0 < L := by
    have := le_max_right C 0
    linarith
  have DL : ∀ q ∈ S, ‖D q‖ ≤ L := fun q hq =>
    (hC q hq).trans ((le_max_left _ _).trans (by linarith))
  set inr := ContinuousLinearMap.inr ℝ ℝ (Fin p → ℝ) with hinr
  have partialD : ∀ r ∈ Icc (0 : ℝ) a, ∀ v ∈ box v₀ (4 * ρ),
      HasFDerivWithinAt (fun u => F (r, u)) ((D (r, v)).comp inr) (box v₀ (4 * ρ)) v := by
    intro r hr v hv
    have h1 := ((hFs (r, v) ⟨hr, hv⟩).differentiableWithinAt (by simp)).hasFDerivWithinAt
    have h2 : HasFDerivWithinAt (fun u : Fin p → ℝ => (r, u)) inr (box v₀ (4 * ρ)) v :=
      (hasFDerivAt_prodMk_right r v).hasFDerivWithinAt
    exact h1.comp v h2 fun u hu => ⟨hr, hu⟩
  have D0 : ∀ v ∈ box v₀ (4 * ρ), (D (0, v)).comp inr = ContinuousLinearMap.id ℝ (Fin p → ℝ) := by
    intro v hv
    have h1 := partialD 0 (left_mem_Icc.2 ha0.le) v hv
    have h2 : HasFDerivWithinAt (fun u => F (0, u)) (ContinuousLinearMap.id ℝ (Fin p → ℝ))
        (box v₀ (4 * ρ)) v := (hasFDerivWithinAt_id v _).congr F0 (F0 v hv)
    exact (boxu v hv).eq h1 h2
  obtain ⟨b, hb0, hba, hb⟩ : ∃ b > (0 : ℝ), b ≤ a ∧ ∀ r ∈ Icc (0 : ℝ) b, ∀ v ∈ box v₀ (4 * ρ),
      ‖(D (r, v)).comp inr - ContinuousLinearMap.id ℝ (Fin p → ℝ)‖ ≤ 1 / 4 := by
    have uc := Sc.uniformContinuousOn_of_continuous Dc
    rw [Metric.uniformContinuousOn_iff] at uc
    set n := ‖inr‖ + 1 with hn
    have n0 : 0 < n := by positivity
    obtain ⟨δ, hδ, h⟩ := uc (1 / (4 * n)) (by positivity)
    refine ⟨min (δ / 2) a, lt_min (half_pos hδ) ha0, min_le_right _ _, fun r hr v hv => ?_⟩
    have hra : r ∈ Icc (0 : ℝ) a := ⟨hr.1, hr.2.trans (min_le_right _ _)⟩
    have h0a : (0 : ℝ) ∈ Icc (0 : ℝ) a := left_mem_Icc.2 ha0.le
    have hd : dist (r, v) ((0 : ℝ), v) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq, sub_zero,
        abs_of_nonneg hr.1]
      exact (hr.2.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
    have := h (r, v) ⟨hra, hv⟩ (0, v) ⟨h0a, hv⟩ hd
    rw [dist_eq_norm] at this
    rw [← D0 v hv, ← ContinuousLinearMap.sub_comp]
    calc ‖(D (r, v) - D (0, v)).comp inr‖ ≤ ‖D (r, v) - D (0, v)‖ * ‖inr‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 / (4 * n) * n := by
          refine mul_le_mul this.le (by simp [hn]) (norm_nonneg _) (by positivity)
      _ = 1 / 4 := by field_simp
  obtain ⟨η, hη, hηN⟩ : ∃ η > (0 : ℝ), ∀ v ∈ box v₀ (4 * ρ), ∀ u ∈ box v₀ (4 * ρ),
      dist u v ≤ η → ∀ r ∈ Icc (0 : ℝ) η, ((e.symm u, atTime r), (e.symm v, atTime r)) ∈ N := by
    set A : Set ((Fin p → ℝ) × (Fin p → ℝ) × ℝ) :=
      box v₀ (4 * ρ) ×ˢ box v₀ (4 * ρ) ×ˢ Icc 0 1 with hA
    set g : (Fin p → ℝ) × (Fin p → ℝ) × ℝ → (M × Time) × (M × Time) := fun q =>
      ((e.symm q.1, atTime q.2.2), (e.symm q.2.1, atTime q.2.2)) with hg
    have esc4 : ContinuousOn e.symm (box v₀ (4 * ρ)) := (continuousOn_extChartAt_symm x₀).mono box4t
    have gc : ContinuousOn g A := by
      have t : ContinuousOn (fun q : (Fin p → ℝ) × (Fin p → ℝ) × ℝ => atTime q.2.2) A :=
        (continuous_atTime.comp (continuous_snd.comp continuous_snd)).continuousOn
      refine ContinuousOn.prodMk (ContinuousOn.prodMk ?_ t) (ContinuousOn.prodMk ?_ t)
      · exact esc4.comp continuousOn_fst fun q hq => hq.1
      · exact esc4.comp (continuous_fst.comp continuous_snd).continuousOn fun q hq => hq.2.1
    have Ac : IsClosed A := (isCompact_box _ _).isClosed.prod
      ((isCompact_box _ _).isClosed.prod isClosed_Icc)
    set B := A ∩ g ⁻¹' Nᶜ with hB
    have Bc : IsClosed B := gc.preimage_isClosed_of_isClosed Ac hN.isClosed_compl
    set Δ := (fun v : Fin p → ℝ => (v, v, (0 : ℝ))) '' box v₀ (4 * ρ) with hΔ
    have Δc : IsCompact Δ := (isCompact_box _ _).image (by fun_prop)
    have disj : Disjoint Δ B := by
      refine disjoint_left.2 ?_
      rintro _ ⟨v, hv, rfl⟩ h
      exact h.2 (hNd _)
    obtain ⟨δ, hδ, hd⟩ := disj.exists_thickenings Δc Bc
    refine ⟨min (δ / 2) 1, lt_min (half_pos hδ) one_pos, fun v hv u hu huv r hr => ?_⟩
    by_contra hn
    have mem : (u, v, r) ∈ B :=
      ⟨⟨hu, hv, hr.1, hr.2.trans (min_le_right _ _)⟩, hn⟩
    have near : (u, v, r) ∈ thickening δ Δ := by
      refine mem_thickening_iff.2 ⟨(v, v, 0), ⟨v, hv, rfl⟩, ?_⟩
      have h1 : dist u v < δ := (huv.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
      have h2 : dist r 0 < δ := by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hr.1]
        exact (hr.2.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
      rw [Prod.dist_eq, Prod.dist_eq]
      dsimp only
      rw [dist_self]
      exact max_lt h1 (max_lt hδ h2)
    exact disjoint_left.1 hd near (self_subset_thickening hδ _ mem)
  set c := min cmax
    (min (min b (ρ / (4 * L))) (min (1 / (4 * L * (Lf + 1))) (min η (η / (2 * L))))) with hc
  have c0 : 0 < c := by
    have : (0 : ℝ) < Lf + 1 := by positivity
    exact lt_min hcmax (lt_min (lt_min hb0 (by positivity)) (lt_min (by positivity)
      (lt_min hη (by positivity))))
  have cm : c ≤ cmax := min_le_left _ _
  have c' : c ≤ min (min b (ρ / (4 * L))) (min (1 / (4 * L * (Lf + 1))) (min η (η / (2 * L)))) :=
    min_le_right _ _
  have cb : c ≤ b := c'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have cρ : L * c ≤ ρ / 4 := by
    have h : c ≤ ρ / (4 * L) := c'.trans ((min_le_left _ _).trans (min_le_right _ _))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have cLf : L * c * Lf ≤ 1 / 4 := by
    have h : c ≤ 1 / (4 * L * (Lf + 1)) := c'.trans ((min_le_right _ _).trans (min_le_left _ _))
    have hpos : (0 : ℝ) < Lf + 1 := by positivity
    rw [le_div_iff₀ (by positivity)] at h
    have : L * c * Lf ≤ L * c * (Lf + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg L0.le c0.le)
    linarith
  have cη : c ≤ η :=
    c'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have cη2 : 2 * (L * c) ≤ η := by
    have h : c ≤ η / (2 * L) :=
      c'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    rw [le_div_iff₀ (by positivity)] at h
    linarith
  have ca : c ≤ a := cb.trans hba
  have lipr : ∀ v ∈ box v₀ (4 * ρ), ∀ s ∈ Icc (0 : ℝ) c, ∀ t ∈ Icc (0 : ℝ) c,
      dist (F (s, v)) (F (t, v)) ≤ L * dist s t := by
    intro v hv s hs t ht
    have cs : Convex ℝ S := (convex_Icc 0 a).prod (convex_box v₀ (4 * ρ))
    have h := cs.norm_image_sub_le_of_norm_fderivWithin_le (𝕜 := ℝ) (f := F) (C := L)
      (hFs.differentiableOn (by simp)) DL
      (show (t, v) ∈ S from ⟨⟨ht.1, ht.2.trans ca⟩, hv⟩)
      (show (s, v) ∈ S from ⟨⟨hs.1, hs.2.trans ca⟩, hv⟩)
    rw [dist_eq_norm, dist_eq_norm]
    have e1 : ((s, v) - (t, v) : ℝ × (Fin p → ℝ)) = (s - t, 0) := by
      rw [Prod.mk_sub_mk, sub_self]
    rw [e1, Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _)] at h
    exact h
  have lipv : ∀ s ∈ Icc (0 : ℝ) c, ∀ u ∈ box v₀ (4 * ρ), ∀ v ∈ box v₀ (4 * ρ),
      dist (F (s, u) - u) (F (s, v) - v) ≤ 1 / 4 * dist u v := by
    intro s hs u hu v hv
    have hsa : s ∈ Icc (0 : ℝ) a := ⟨hs.1, hs.2.trans ca⟩
    have h := (convex_box v₀ (4 * ρ)).norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ)
      (f := fun u => F (s, u) - u) (C := 1 / 4)
      (f' := fun u => (D (s, u)).comp inr - ContinuousLinearMap.id ℝ (Fin p → ℝ))
      (fun u hu => (partialD s hsa u hu).sub (hasFDerivWithinAt_id u _))
      (fun u hu => hb s ⟨hs.1, hs.2.trans cb⟩ u hu) hv hu
    rw [dist_eq_norm, dist_eq_norm]
    exact h
  have closeF : ∀ s ∈ Icc (0 : ℝ) c, ∀ v ∈ box v₀ (4 * ρ), dist (F (s, v)) v ≤ L * c := by
    intro s hs v hv
    have h := lipr v hv s hs 0 (left_mem_Icc.2 c0.le)
    rw [F0 v hv, Real.dist_eq, sub_zero, abs_of_nonneg hs.1] at h
    exact h.trans (mul_le_mul_of_nonneg_left hs.2 L0.le)
  have Fhalf : ∀ s ∈ Icc (0 : ℝ) c, ∀ v ∈ box v₀ (4 * ρ), F (s, v) ∈ halfSpace p :=
    fun s hs v hv => halfmem _ (ha v hv s ⟨hs.1, hs.2.trans ca⟩).2
  have Fbd : ∀ s ∈ Icc (0 : ℝ) c, ∀ v ∈ box v₀ (4 * ρ), ∀ i : Fin p, i.val = 0 → v i = 0 →
      F (s, v) i = 0 := by
    intro s hs v hv i hi hvi
    have e54 : 4 * (5 / 4 * ρ) = 5 * ρ := by ring
    have e74 : box v₀ (5 * (5 / 4 * ρ)) ⊆ e.target :=
      (inter_subset_inter_left _ (closedBall_subset_closedBall (by linarith))).trans hbox
    refine exists_boundary_preservation hκ x₀ (ρ := 5 / 4 * ρ) (a := a) e74 (by positivity)
      (by rw [e54]; exact ha5) (F := F) (fun _ _ => rfl) (fun r hr v hv => ?_)
      (r := s) ⟨hs.1, hs.2.trans ca⟩ (v := v) ?_ i hi hvi
    · rw [e54] at hv ⊢
      have h := (hFs5 (r, v) ⟨hr, hv⟩).differentiableWithinAt (by simp)
      exact h.comp v (differentiableWithinAt_const r |>.prodMk differentiableWithinAt_id)
        fun u hu => ⟨hr, hu⟩
    · rw [e54]
      exact ⟨mem_ball.2 (lt_of_le_of_lt (mem_closedBall.1 hv.1) (by linarith)), hv.2⟩
  have nF : ∀ s ∈ Icc (0 : ℝ) c, NearIdentity v₀ ρ fun v => F (s, v) := fun s hs =>
    { lipschitz := fun u hu v hv => (lipv s hs u hu v hv).trans
        (mul_le_mul_of_nonneg_right (by norm_num) dist_nonneg)
      close := fun v hv => (closeF s hs v hv).trans cρ
      mapsTo := Fhalf s hs
      boundary := Fbd s hs }
  set σ : (ℝ × ℝ) × (Fin p → ℝ) → ℝ := fun q =>
    q.1.2 * (1 - step q.1.1 * (1 - step (q.1.2 / c)) * f q.2) with hσ
  have weight : ∀ l r v, 0 ≤ step l * (1 - step (r / c)) * f v ∧
      step l * (1 - step (r / c)) * f v ≤ 1 := by
    intro l r v
    have a1 := step_nonneg l
    have a2 := step_le_one l
    have a3 := step_le_one (r / c)
    have a4 := step_nonneg (r / c)
    have a5 : 0 ≤ f v := f.nonneg
    have a6 : f v ≤ 1 := f.le_one
    exact ⟨mul_nonneg (mul_nonneg a1 (by linarith)) a5,
      (mul_le_of_le_one_left a5 ((mul_le_of_le_one_left (by linarith : (0 : ℝ) ≤ 1 - step (r / c))
        a2).trans (by linarith))).trans a6⟩
  have σm : ∀ l, ∀ r ∈ Icc (0 : ℝ) c, ∀ v, σ ((l, r), v) ∈ Icc (0 : ℝ) c := by
    intro l r hr v
    have w := weight l r v
    refine ⟨mul_nonneg hr.1 (sub_nonneg.2 w.2), ?_⟩
    have : σ ((l, r), v) ≤ r := mul_le_of_le_one_right hr.1 (by linarith [w.1])
    exact this.trans hr.2
  have σlip : ∀ l, ∀ r ∈ Icc (0 : ℝ) c, ∀ u v,
      dist (σ ((l, r), u)) (σ ((l, r), v)) ≤ c * Lf * dist u v := by
    intro l r hr u v
    have e1 : σ ((l, r), u) - σ ((l, r), v)
        = (r * (step l * (1 - step (r / c)))) * (f v - f u) := by
      simp only [hσ]
      ring
    have a1 := step_nonneg l
    have a2 := step_le_one l
    have a3 := step_le_one (r / c)
    have a4 := step_nonneg (r / c)
    have w0 : 0 ≤ step l * (1 - step (r / c)) := mul_nonneg a1 (by linarith)
    have w1 : step l * (1 - step (r / c)) ≤ 1 :=
      (mul_le_of_le_one_left (by linarith : (0 : ℝ) ≤ 1 - step (r / c)) a2).trans (by linarith)
    have m0 : 0 ≤ r * (step l * (1 - step (r / c))) := mul_nonneg hr.1 w0
    have m1 : r * (step l * (1 - step (r / c))) ≤ c :=
      (mul_le_of_le_one_right hr.1 w1).trans hr.2
    rw [Real.dist_eq, e1, abs_mul, abs_of_nonneg m0, ← Real.dist_eq]
    have hL' : dist (f v) (f u) ≤ Lf * dist u v := by
      rw [dist_comm u v]
      exact hLf.dist_le_mul v u
    calc r * (step l * (1 - step (r / c))) * dist (f v) (f u) ≤ c * (Lf * dist u v) :=
          mul_le_mul m1 hL' dist_nonneg c0.le
      _ = c * Lf * dist u v := by ring
  set G : (ℝ × ℝ) × (Fin p → ℝ) → (Fin p → ℝ) := fun q => F (σ q, q.2) with hG
  have closeG : ∀ l, ∀ r ∈ Icc (0 : ℝ) c, ∀ v ∈ box v₀ (4 * ρ), dist (G ((l, r), v)) v ≤ L * c :=
    fun l r hr v hv => closeF _ (σm l r hr v) v hv
  have nG : ∀ q ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) c, NearIdentity v₀ ρ fun v => G (q, v) := by
    rintro ⟨l, r⟩ ⟨-, hr⟩
    refine
      { lipschitz := fun u hu v hv => ?_
        close := fun v hv => (closeG l r hr v hv).trans cρ
        mapsTo := fun v hv => Fhalf _ (σm l r hr v) v hv
        boundary := fun v hv => Fbd _ (σm l r hr v) v hv }
    set su := σ ((l, r), u) with hsu
    set sv := σ ((l, r), v) with hsv
    have h1 := lipv su (σm l r hr u) u hu v hv
    have h2 := lipr v hv su (σm l r hr u) sv (σm l r hr v)
    have h3 := σlip l r hr u v
    have h4 : dist (G ((l, r), u) - u) (G ((l, r), v) - v)
        ≤ dist (F (su, u) - u) (F (su, v) - v) + dist (F (su, v)) (F (sv, v)) := by
      have t := dist_triangle (F (su, u) - u) (F (su, v) - v) (F (sv, v) - v)
      rwa [dist_sub_right (F (su, v)) (F (sv, v)) v] at t
    have h5 : L * dist su sv ≤ 1 / 4 * dist u v := by
      calc L * dist su sv ≤ L * (c * Lf * dist u v) := mul_le_mul_of_nonneg_left h3 L0.le
        _ = L * c * Lf * dist u v := by ring
        _ ≤ 1 / 4 * dist u v := mul_le_mul_of_nonneg_right cLf dist_nonneg
    linarith
  obtain ⟨gF, gFs, gF1, gF2⟩ := exists_inverse_family (p := p) (P := ℝ) (uniqueDiffOn_Icc c0) hρ
    hv₀h (H := F) (hFs.mono (prod_mono (Icc_subset_Icc_right ca) Subset.rfl)) nF
  have σs : ContDiff ℝ ∞ σ := by
    have s1 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (Fin p → ℝ) => step q.1.1 :=
      contDiff_step.comp (contDiff_fst.comp contDiff_fst)
    have s2 : ContDiff ℝ ∞ fun q : (ℝ × ℝ) × (Fin p → ℝ) => step (q.1.2 / c) :=
      contDiff_step.comp ((contDiff_snd.comp contDiff_fst).div_const c)
    exact (contDiff_snd.comp contDiff_fst).mul
      (contDiff_const.sub ((s1.mul (contDiff_const.sub s2)).mul (fs.comp contDiff_snd)))
  have Gs : ContDiffOn ℝ ∞ G (((univ : Set ℝ) ×ˢ Icc (0 : ℝ) c) ×ˢ box v₀ (4 * ρ)) := by
    refine hFs.comp (σs.contDiffOn.prodMk contDiffOn_snd) ?_
    rintro ⟨⟨l, r⟩, v⟩ ⟨⟨-, hr⟩, hv⟩
    have := σm l r hr v
    exact ⟨⟨this.1, this.2.trans ca⟩, hv⟩
  obtain ⟨gG, gGs, gG1, gG2⟩ := exists_inverse_family (p := p) (P := ℝ × ℝ)
    (uniqueDiffOn_univ.prod (uniqueDiffOn_Icc c0)) hρ hv₀h (H := G) Gs nG
  have GF : ∀ l r v, v ∉ ball v₀ ρ ∨ 2 / 3 * c ≤ r → G ((l, r), v) = F (r, v) := by
    intro l r v h
    have : σ ((l, r), v) = r := by
      rcases h with h | h
      · simp only [hσ, f_zero v h]
        ring
      · have : step (r / c) = 1 := step_of_ge (by rwa [le_div_iff₀ c0])
        simp only [hσ, this]
        ring
    simp only [hG, this]
  have Lρ : L * c ≤ ρ / 4 := cρ
  have box2 : box v₀ (2 * ρ) ⊆ box v₀ (4 * ρ) :=
    inter_subset_inter_left _ (closedBall_subset_closedBall (by linarith))
  have move : ∀ (w v : Fin p → ℝ), v ∈ openBox v₀ (2 * ρ) → dist w v ≤ L * c →
      w ∈ halfSpace p → w ∈ openBox v₀ (3 * ρ) := by
    intro w v hv h hw
    refine ⟨mem_ball.2 ?_, hw⟩
    have h1 := dist_triangle w v v₀
    have h2 := mem_ball.1 hv.1
    linarith
  have O2box : openBox v₀ (2 * ρ) ⊆ box v₀ (4 * ρ) := (openBox_subset_box _ _).trans box2
  have O3box : openBox v₀ (3 * ρ) ⊆ box v₀ (3 * ρ) := openBox_subset_box _ _
  set qh : (ℝ × ℝ) × (Fin p → ℝ) → (Fin p → ℝ) := fun q => gF (q.1.2, G q) with hqh
  set qi : (ℝ × ℝ) × (Fin p → ℝ) → (Fin p → ℝ) := fun q => gG (q.1, F (q.1.2, q.2)) with hqi
  have Gmem : ∀ l, ∀ r ∈ Icc (0 : ℝ) c, ∀ v ∈ openBox v₀ (2 * ρ),
      G ((l, r), v) ∈ openBox v₀ (3 * ρ) := fun l r hr v hv =>
    move _ v hv (closeG l r hr v (O2box hv)) (Fhalf _ (σm l r hr v) v (O2box hv))
  have Fmem : ∀ r ∈ Icc (0 : ℝ) c, ∀ v ∈ openBox v₀ (2 * ρ), F (r, v) ∈ openBox v₀ (3 * ρ) :=
    fun r hr v hv => move _ v hv (closeF r hr v (O2box hv)) (Fhalf r hr v (O2box hv))
  have qh1 : ∀ l, ∀ r ∈ Icc (0 : ℝ) c, ∀ v ∈ openBox v₀ (2 * ρ),
      qh ((l, r), v) ∈ box v₀ (4 * ρ) ∧ F (r, qh ((l, r), v)) = G ((l, r), v) :=
    fun l r hr v hv => gF1 r hr _ (O3box (Gmem l r hr v hv))
  have qi1 : ∀ l, ∀ r ∈ Icc (0 : ℝ) c, ∀ v ∈ openBox v₀ (2 * ρ),
      qi ((l, r), v) ∈ box v₀ (4 * ρ) ∧ G ((l, r), qi ((l, r), v)) = F (r, v) :=
    fun l r hr v hv => gG1 (l, r) ⟨mem_univ _, hr⟩ _ (O3box (Fmem r hr v hv))
  have qh_near : ∀ l, ∀ r ∈ Icc (0 : ℝ) c, ∀ v ∈ openBox v₀ (2 * ρ),
      dist (qh ((l, r), v)) v ≤ 2 * (L * c) := by
    intro l r hr v hv
    have h := (nF r hr).antilipschitz (qh1 l r hr v hv).1 (O2box hv)
    rw [(qh1 l r hr v hv).2] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    have s := σm l r hr v
    have := lipr v (O2box hv) _ s r hr
    refine this.trans (mul_le_mul_of_nonneg_left ?_ L0.le)
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨by linarith [s.2, hr.1], by linarith [s.1, hr.2]⟩
  have qi_near : ∀ l, ∀ r ∈ Icc (0 : ℝ) c, ∀ v ∈ openBox v₀ (2 * ρ),
      dist (qi ((l, r), v)) v ≤ 2 * (L * c) := by
    intro l r hr v hv
    have h := (nG (l, r) ⟨mem_univ _, hr⟩).antilipschitz (qi1 l r hr v hv).1 (O2box hv)
    rw [(qi1 l r hr v hv).2] at h
    refine h.trans (mul_le_mul_of_nonneg_left ?_ zero_le_two)
    have s := σm l r hr v
    have := lipr v (O2box hv) r hr _ s
    refine this.trans (mul_le_mul_of_nonneg_left ?_ L0.le)
    rw [Real.dist_eq, abs_sub_le_iff]
    exact ⟨by linarith [s.1, hr.2], by linarith [s.2, hr.1]⟩
  have qh_id : ∀ l, ∀ r ∈ Icc (0 : ℝ) c, ∀ v ∈ openBox v₀ (2 * ρ),
      v ∉ ball v₀ ρ ∨ 2 / 3 * c ≤ r → qh ((l, r), v) = v := by
    intro l r hr v hv h
    simp only [hqh, GF l r v h]
    exact gF2 r hr v (O2box hv) (O3box (Fmem r hr v hv))
  have qi_id : ∀ l, ∀ r ∈ Icc (0 : ℝ) c, ∀ v ∈ openBox v₀ (2 * ρ),
      v ∉ ball v₀ ρ ∨ 2 / 3 * c ≤ r → qi ((l, r), v) = v := by
    intro l r hr v hv h
    simp only [hqi, ← GF l r v h]
    refine gG2 (l, r) ⟨mem_univ _, hr⟩ v (O2box hv) ?_
    rw [GF l r v h]
    exact O3box (Fmem r hr v hv)
  have stay : ∀ (w v : Fin p → ℝ), v ∈ box v₀ ρ → dist w v ≤ 2 * (L * c) → w ∈ halfSpace p →
      w ∈ openBox v₀ (2 * ρ) := by
    intro w v hv h hw
    refine ⟨mem_ball.2 ?_, hw⟩
    have h1 := dist_triangle w v v₀
    have h2 := mem_closedBall.1 hv.1
    linarith
  have inner : ∀ v ∈ openBox v₀ (2 * ρ), v ∈ ball v₀ ρ → v ∈ box v₀ ρ := fun v hv h =>
    ⟨ball_subset_closedBall h, hv.2⟩
  have qhb : ∀ l, ∀ r ∈ Icc (0 : ℝ) c, ∀ v ∈ openBox v₀ (2 * ρ),
      qh ((l, r), v) ∈ openBox v₀ (2 * ρ) := by
    intro l r hr v hv
    by_cases h : v ∈ ball v₀ ρ
    · exact stay _ v (inner v hv h) (qh_near l r hr v hv) (qh1 l r hr v hv).1.2
    · rw [qh_id l r hr v hv (Or.inl h)]
      exact hv
  have qib : ∀ l, ∀ r ∈ Icc (0 : ℝ) c, ∀ v ∈ openBox v₀ (2 * ρ),
      qi ((l, r), v) ∈ openBox v₀ (2 * ρ) := by
    intro l r hr v hv
    by_cases h : v ∈ ball v₀ ρ
    · exact stay _ v (inner v hv h) (qi_near l r hr v hv) (qi1 l r hr v hv).1.2
    · rw [qi_id l r hr v hv (Or.inl h)]
      exact hv
  have qhi : ∀ l, ∀ r ∈ Icc (0 : ℝ) c, ∀ v ∈ openBox v₀ (2 * ρ),
      qh ((l, r), qi ((l, r), v)) = v := by
    intro l r hr v hv
    simp only [hqh, (qi1 l r hr v hv).2]
    exact gF2 r hr v (O2box hv) (O3box (Fmem r hr v hv))
  have qih : ∀ l, ∀ r ∈ Icc (0 : ℝ) c, ∀ v ∈ openBox v₀ (2 * ρ),
      qi ((l, r), qh ((l, r), v)) = v := by
    intro l r hr v hv
    simp only [hqi, (qh1 l r hr v hv).2]
    refine gG2 (l, r) ⟨mem_univ _, hr⟩ v (O2box hv) (O3box (Gmem l r hr v hv))
  set R : Set (ℝ × M × Time) :=
    {z | z.2.1 ∈ e.source ∧ e z.2.1 ∈ ball v₀ (2 * ρ) ∧ time z.2.2 < c} with hR
  set T : Set (ℝ × M × Time) := {z | z.2.1 ∈ K ∧ time z.2.2 ≤ 2 / 3 * c} with hT
  have Ro : IsOpen R := by
    have h1 : IsOpen (e.source ∩ e ⁻¹' ball v₀ (2 * ρ)) :=
      (continuousOn_extChartAt x₀).isOpen_inter_preimage (isOpen_extChartAt_source x₀) isOpen_ball
    have h2 : IsOpen {z : ℝ × M × Time | time z.2.2 < c} :=
      isOpen_lt (continuous_time.comp (continuous_snd.comp continuous_snd)) continuous_const
    have e1 : R = (fun z : ℝ × M × Time => z.2.1) ⁻¹' (e.source ∩ e ⁻¹' ball v₀ (2 * ρ))
        ∩ {z | time z.2.2 < c} := by
      ext z
      simp [hR, and_assoc]
    rw [e1]
    exact (h1.preimage (continuous_fst.comp continuous_snd)).inter h2
  have Tc : IsClosed T :=
    (Kc.isClosed.preimage (continuous_fst.comp continuous_snd)).inter
      (isClosed_le (continuous_time.comp (continuous_snd.comp continuous_snd)) continuous_const)
  have TR : T ⊆ R := by
    rintro z ⟨⟨v, hv, hvz⟩, ht⟩
    have hvt : v ∈ e.target := box4t (box1 hv)
    refine ⟨hvz ▸ e.map_target hvt, ?_, ht.trans_lt (by linarith)⟩
    rw [← hvz, e.right_inv hvt]
    exact closedBall_subset_ball (by linarith) hv.1
  have Rv : ∀ z ∈ R, e z.2.1 ∈ openBox v₀ (2 * ρ) := fun z hz => ⟨hz.2.1, halfmem _ hz.1⟩
  have Rr : ∀ z ∈ R, time z.2.2 ∈ Icc (0 : ℝ) c := fun z hz => ⟨time_nonneg _, hz.2.2.le⟩
  have vt : ∀ v ∈ openBox v₀ (2 * ρ), v ∈ e.target := fun v hv => box4t (O2box hv)
  let lift (q : (ℝ × ℝ) × (Fin p → ℝ) → (Fin p → ℝ)) (z : ℝ × M × Time) : ℝ × M × Time :=
    if z ∈ R then (z.1, e.symm (q ((z.1, time z.2.2), e z.2.1)), z.2.2) else z
  have lift_id : ∀ q : (ℝ × ℝ) × (Fin p → ℝ) → (Fin p → ℝ),
      (∀ l, ∀ r ∈ Icc (0 : ℝ) c, ∀ v ∈ openBox v₀ (2 * ρ),
        v ∉ ball v₀ ρ ∨ 2 / 3 * c ≤ r → q ((l, r), v) = v) →
      ∀ z, z.2.1 ∉ K ∨ 2 / 3 * c ≤ time z.2.2 → lift q z = z := by
    intro q hq z hz
    simp only [lift]
    split_ifs with h
    · have : q ((z.1, time z.2.2), e z.2.1) = e z.2.1 := by
        refine hq _ _ (Rr z h) _ (Rv z h) (hz.imp_left fun hK' hb => hK' ?_)
        exact ⟨e z.2.1, inner _ (Rv z h) hb, e.left_inv h.1⟩
      rw [this, e.left_inv h.1]
    · rfl
  have lift_R : ∀ q : (ℝ × ℝ) × (Fin p → ℝ) → (Fin p → ℝ),
      (∀ l, ∀ r ∈ Icc (0 : ℝ) c, ∀ v ∈ openBox v₀ (2 * ρ), q ((l, r), v) ∈ openBox v₀ (2 * ρ)) →
      ∀ z ∈ R, lift q z ∈ R ∧ (lift q z).1 = z.1 ∧ (lift q z).2.2 = z.2.2 ∧
        (lift q z).2.1 = e.symm (q ((z.1, time z.2.2), e z.2.1)) ∧
        e (lift q z).2.1 = q ((z.1, time z.2.2), e z.2.1) := by
    intro q hq z hz
    have m := hq z.1 _ (Rr z hz) _ (Rv z hz)
    have h : lift q z = (z.1, e.symm (q ((z.1, time z.2.2), e z.2.1)), z.2.2) := ite_eq_left hz
    have h2 : e (e.symm (q ((z.1, time z.2.2), e z.2.1))) = q ((z.1, time z.2.2), e z.2.1) :=
      e.right_inv (vt _ m)
    rw [h]
    refine ⟨⟨e.map_target (vt _ m), ?_, hz.2.2⟩, rfl, rfl, rfl, h2⟩
    rw [h2]
    exact m.1
  have lift_comp : ∀ q q' : (ℝ × ℝ) × (Fin p → ℝ) → (Fin p → ℝ),
      (∀ l, ∀ r ∈ Icc (0 : ℝ) c, ∀ v ∈ openBox v₀ (2 * ρ), q ((l, r), v) ∈ openBox v₀ (2 * ρ)) →
      (∀ l, ∀ r ∈ Icc (0 : ℝ) c, ∀ v ∈ openBox v₀ (2 * ρ), q' ((l, r), q ((l, r), v)) = v) →
      ∀ z, lift q' (lift q z) = z := by
    intro q q' hq hqq z
    by_cases hz : z ∈ R
    · obtain ⟨m, h1, h2, -, h4⟩ := lift_R q hq z hz
      have h : lift q' (lift q z) = ((lift q z).1, e.symm (q' (((lift q z).1,
          time (lift q z).2.2), e (lift q z).2.1)), (lift q z).2.2) := ite_eq_left m
      rw [h, h1, h2, h4, hqq _ _ (Rr z hz) _ (Rv z hz), e.left_inv hz.1]
    · have h : lift q z = z := ite_eq_right hz
      rw [h]
      exact ite_eq_right hz
  have lift_smooth : ∀ q : (ℝ × ℝ) × (Fin p → ℝ) → (Fin p → ℝ),
      (∀ l, ∀ r ∈ Icc (0 : ℝ) c, ∀ v ∈ openBox v₀ (2 * ρ), q ((l, r), v) ∈ openBox v₀ (2 * ρ)) →
      (∀ l, ∀ r ∈ Icc (0 : ℝ) c, ∀ v ∈ openBox v₀ (2 * ρ),
        v ∉ ball v₀ ρ ∨ 2 / 3 * c ≤ r → q ((l, r), v) = v) →
      ContDiffOn ℝ ∞ q (((univ : Set ℝ) ×ˢ Icc (0 : ℝ) c) ×ˢ openBox v₀ (2 * ρ)) →
      ContMDiff (parameterModel p) (parameterModel p) ∞ (lift q) := by
    intro q hq hqid hqs z
    by_cases hz : z ∈ R
    · have sl : ContMDiffOn (parameterModel p) 𝓘(ℝ, ℝ) ∞ (fun w : ℝ × M × Time => w.1) R :=
        contMDiffOn_fst
      have st : ContMDiffOn (parameterModel p) 𝓘(ℝ, ℝ) ∞ (fun w : ℝ × M × Time => time w.2.2) R :=
        (contMDiff_time.comp (contMDiff_snd.comp contMDiff_snd)).contMDiffOn
      have sm : ContMDiffOn (parameterModel p) (manifoldModel p) ∞
          (fun w : ℝ × M × Time => w.2.1) R := (contMDiff_fst.comp contMDiff_snd).contMDiffOn
      have sv : ContMDiffOn (parameterModel p) 𝓘(ℝ, Fin p → ℝ) ∞
          (fun w : ℝ × M × Time => e w.2.1) R := by
        refine (contMDiffOn_extChartAt (I := manifoldModel p) (x := x₀)).comp sm fun w hw => ?_
        rw [← extChartAt_source (manifoldModel p)]
        exact hw.1
      have arg : ContMDiffOn (parameterModel p) 𝓘(ℝ, (ℝ × ℝ) × (Fin p → ℝ)) ∞
          (fun w : ℝ × M × Time => ((w.1, time w.2.2), e w.2.1)) R := by
        have := (sl.prodMk_space st).prodMk_space sv
        exact this
      have sq : ContMDiffOn (parameterModel p) 𝓘(ℝ, Fin p → ℝ) ∞
          (fun w : ℝ × M × Time => q ((w.1, time w.2.2), e w.2.1)) R :=
        hqs.contMDiffOn.comp arg fun w hw => ⟨⟨mem_univ _, Rr w hw⟩, Rv w hw⟩
      have se : ContMDiffOn (parameterModel p) (manifoldModel p) ∞
          (fun w : ℝ × M × Time => e.symm (q ((w.1, time w.2.2), e w.2.1))) R :=
        (contMDiffOn_extChartAt_symm x₀).comp sq fun w hw =>
          vt _ (hq _ _ (Rr w hw) _ (Rv w hw))
      have all : ContMDiffOn (parameterModel p) (parameterModel p) ∞
          (fun w : ℝ × M × Time => (w.1, e.symm (q ((w.1, time w.2.2), e w.2.1)), w.2.2)) R :=
        contMDiffOn_fst.prodMk (se.prodMk (contMDiff_snd.comp contMDiff_snd).contMDiffOn)
      refine (all.contMDiffAt (Ro.mem_nhds hz)).congr_of_eventuallyEq ?_
      filter_upwards [Ro.mem_nhds hz] with w hw
      exact ite_eq_left hw
    · have hzT : z ∈ Tᶜ := fun h => hz (TR h)
      refine contMDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [Tc.isOpen_compl.mem_nhds hzT] with w hw
      refine lift_id q hqid w ?_
      by_cases h : w.2.1 ∈ K
      · exact Or.inr (le_of_lt (not_le.1 fun h' => hw ⟨h, h'⟩))
      · exact Or.inl h
  have qhs : ContDiffOn ℝ ∞ qh (((univ : Set ℝ) ×ˢ Icc (0 : ℝ) c) ×ˢ openBox v₀ (2 * ρ)) := by
    refine gFs.comp ((contDiff_snd.comp contDiff_fst).contDiffOn.prodMk
      (Gs.mono (prod_mono Subset.rfl O2box))) ?_
    rintro ⟨⟨l, r⟩, v⟩ ⟨⟨-, hr⟩, hv⟩
    exact ⟨hr, Gmem l r hr v hv⟩
  have qis : ContDiffOn ℝ ∞ qi (((univ : Set ℝ) ×ˢ Icc (0 : ℝ) c) ×ˢ openBox v₀ (2 * ρ)) := by
    have inner' : ContDiffOn ℝ ∞ (fun q : (ℝ × ℝ) × (Fin p → ℝ) => F (q.1.2, q.2))
        (((univ : Set ℝ) ×ˢ Icc (0 : ℝ) c) ×ˢ openBox v₀ (2 * ρ)) := by
      refine hFs.comp ((contDiff_snd.comp contDiff_fst).contDiffOn.prodMk contDiffOn_snd) ?_
      rintro ⟨⟨l, r⟩, v⟩ ⟨⟨-, hr⟩, hv⟩
      exact ⟨⟨hr.1, hr.2.trans ca⟩, O2box hv⟩
    refine gGs.comp (contDiffOn_fst.prodMk inner') ?_
    rintro ⟨⟨l, r⟩, v⟩ ⟨⟨-, hr⟩, hv⟩
    exact ⟨⟨mem_univ _, hr⟩, Fmem r hr v hv⟩
  let Q : CollarIsotopy p M :=
    { toFun := lift qh
      invFun := lift qi
      left_inv := lift_comp qh qi qhb qih
      right_inv := lift_comp qi qh qib qhi
      contMDiff_toFun := lift_smooth qh qhb qh_id qhs
      contMDiff_invFun := lift_smooth qi qib qi_id qis
      fst_apply := fun z => by
        simp only [lift]
        split_ifs <;> rfl
      zero_apply := fun z => by
        simp only [lift]
        split_ifs with h
        · have s0 : step 0 = 0 := step_of_le (by norm_num)
          have hz := Rv _ h
          have hr := Rr _ h
          have : qh ((0, time z.2), e z.1) = e z.1 := by
            have eG : G ((0, time z.2), e z.1) = F (time z.2, e z.1) := by
              have : σ ((0, time z.2), e z.1) = time z.2 := by
                simp only [hσ, s0]
                ring
              simp only [hG, this]
            simp only [hqh, eG]
            exact gF2 _ hr _ (O2box hz) (O3box (Fmem _ hr _ hz))
          change (0, e.symm (qh ((0, time z.2), e z.1)), z.2) = (0, z)
          rw [this, e.left_inv h.1]
        · rfl }
  have Wmem : ∀ v ∈ box v₀ (4 * ρ), ∀ r ∈ Icc (0 : ℝ) c, (e.symm v, atTime r) ∈ W :=
    fun v hv r hr => (ha v hv r ⟨hr.1, hr.2.trans ca⟩).1
  refine ⟨c, c0, cm, Q, fun l z hz => ?_, fun l z => ?_, fun l z hzW => ?_, fun l z hzW => ?_⟩
  · change lift qh (l, z) = (l, z)
    rcases hz with hz | hz
    · exact lift_id qh qh_id (l, z) (Or.inl hz)
    · exact lift_id qh qh_id (l, z) (Or.inr (le_trans (by linarith) hz))
  · change ((lift qh (l, z)).2, z) ∈ N
    by_cases h : (l, z) ∈ R
    · have hv := Rv _ h
      have hr := Rr _ h
      have m := qhb l _ hr _ hv
      have eq : (lift qh (l, z)).2 = (e.symm (qh ((l, time z.2), e z.1)), z.2) := by
        have : lift qh (l, z) = (l, e.symm (qh ((l, time z.2), e z.1)), z.2) := ite_eq_left h
        rw [this]
      have hz : z = (e.symm (e z.1), atTime (time z.2)) :=
        Prod.ext (e.left_inv h.1).symm (atTime_time _).symm
      rw [eq]
      have := hηN (e z.1) (O2box hv) (qh ((l, time z.2), e z.1)) (O2box m)
        ((qh_near l _ hr _ hv).trans cη2) (time z.2) ⟨hr.1, hr.2.trans cη⟩
      rw [atTime_time, e.left_inv h.1] at this
      exact this
    · have : lift qh (l, z) = (l, z) := ite_eq_right h
      rw [this]
      exact hNd z
  · refine ite_eq_right fun h => hzW ?_
    have hv : e z.1 ∈ openBox v₀ (2 * ρ) := Rv (l, z) h
    have hr : time z.2 ∈ Icc (0 : ℝ) c := Rr (l, z) h
    have := Wmem (e z.1) (O2box hv) _ hr
    rwa [e.left_inv h.1, atTime_time] at this
  · change (lift qh (l, z)).2 ∈ κ.source ∧ κ.toFun (lift qh (l, z)).2 = _
    by_cases h : (l, z) ∈ R
    · have hv : e z.1 ∈ openBox v₀ (2 * ρ) := Rv _ h
      have hr : time z.2 ∈ Icc (0 : ℝ) c := Rr _ h
      have m := qhb l _ hr _ hv
      set u := qh ((l, time z.2), e z.1) with hu
      have eq : (lift qh (l, z)).2 = (e.symm u, atTime (time z.2)) := by
        have : lift qh (l, z) = (l, e.symm u, z.2) := ite_eq_left h
        rw [this, atTime_time]
      have s := σm l _ hr (e z.1)
      have uW := Wmem u (O2box m) _ hr
      have ex : e.symm (e z.1) = z.1 := e.left_inv h.1
      have φz : φ z.1 = f (e z.1) := by
        simp only [hφ, ite_eq_left (show z.1 ∈ e.source from h.1)]
      have es : time z.2 * (1 - step l * (1 - step (time z.2 / c)) * φ z.1)
          = σ ((l, time z.2), e z.1) := by rw [φz]
      rw [eq, es]
      refine ⟨hκ.2.2.1 uW, Prod.ext ?_ ?_⟩
      · have k1 := (ha u (O2box m) _ ⟨hr.1, hr.2.trans ca⟩).2
        have k2 := (ha (e z.1) (O2box hv) _ ⟨s.1, s.2.trans ca⟩).2
        have k3 : F (time z.2, u) = F (σ ((l, time z.2), e z.1), e z.1) :=
          (qh1 l _ hr _ hv).2
        have k4 := e.injOn k1 k2 k3
        rw [ex] at k4
        exact k4
      · have := hκ.2.2.2 _ uW
        rw [this, atTime_time]
    · have : lift qh (l, z) = (l, z) := ite_eq_right h
      have zs : z ∈ κ.source := hκ.2.2.1 hzW
      have es : time z.2 * (1 - step l * (1 - step (time z.2 / c)) * φ z.1) = time z.2 := by
        have : (1 - step (time z.2 / c)) * φ z.1 = 0 := by
          by_cases hK' : z.1 ∈ K
          · obtain ⟨v, hv, hvz⟩ := hK'
            have hvt : v ∈ e.target := box4t (box1 hv)
            have : c ≤ time z.2 := by
              refine not_lt.1 fun hlt => h ⟨hvz ▸ e.map_target hvt, ?_, hlt⟩
              change e z.1 ∈ ball v₀ (2 * ρ)
              rw [← hvz, e.right_inv hvt]
              exact closedBall_subset_ball (by linarith) hv.1
            rw [step_of_ge (le_trans (by norm_num) ((one_le_div c0).2 this)), sub_self, zero_mul]
          · rw [φK _ hK', mul_zero]
        rw [mul_assoc (step l), this, mul_zero, sub_zero, mul_one]
      rw [this, es, atTime_time]
      exact ⟨zs, Prod.ext rfl (hκ.2.2.2 z hzW)⟩
end Novikov.Collaring
