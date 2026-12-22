module

public import Novikov.WallSurgery.Odd.Transfer
public import Novikov.WallSurgery.Odd.Germ
public import Novikov.CollaredBoundaryClass
public import Novikov.LefschetzDuality.Collar
public import Novikov.CollaredFundamentalClass

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori

open _root_.Set Function Metric Filter Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open _root_.Novikov.WallSurgery.Even (simplexCoord)
open _root_.Novikov.WallSurgery.Odd (germChain germClass pointBoundaries squash unsquash
  squashChart exists_germ simplex_sub_germ_mem germClass_eq_sign_smul_chart
  germClass_eq_relativeClass relativeClass relativeClass_eq_zero_iff push_mem_pointBoundaries
  detSign detSign_coe)
open scoped Manifold ContDiff

theorem mem_range_sup_of_local {d : Type} [TopologicalSpace d] [T2Space d] [CompactSpace d]
    {m : ℕ} (A N : Set d) (hA : IsClosed A) (hN : IsOpen N) (hAN : A ⊆ N)
    (D : C(unitInterval × d, d)) (hD0 : ∀ x, D (0, x) = x) (hDA : ∀ t, ∀ a ∈ A, D (t, a) ∈ A)
    (hD1 : ∀ x ∈ N, D (1, x) ∈ A) [ChartedSpace (Fin (m + 1) → ℝ) (Aᶜ : Set d)]
    (e : Chains ℤ d (m + 1)) (he : boundary ℤ m e ∈ supportedIn ℤ A m)
    (hloc : ∀ x ∉ A, e ∈ pointBoundaries x m) :
    e ∈ LinearMap.range (boundary ℤ (m + 1)) ⊔ supportedIn ℤ A (m + 1) := by
  let f : C((Aᶜ : Set d), d) := ⟨Subtype.val, continuous_subtype_val⟩
  have hf : IsOpenEmbedding f := hA.isOpen_compl.isOpenEmbedding_subtypeVal
  set U : Set (Aᶜ : Set d) := f ⁻¹' N with hU
  have hfU : MapsTo f U N := mapsTo_preimage f N
  have cover : range f ∪ N = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x ∈ A
    · exact Or.inr (hAN hx)
    · exact Or.inl ⟨⟨x, hx⟩, rfl⟩
  have exc := Novikov.relativeExcision_of_preimage f hU hfU hN hf cover
  have hz : (supportedComplex ℤ N).projection.f (m + 1) e ∈
      (Relative.complex ℤ N).cycles (m + 1) := by
    refine (Subcomplex.projection_mem_cycles _).2 ?_
    change boundary ℤ m e ∈ supportedIn ℤ N m
    exact (mem_supportedIn _).2 (((mem_supportedIn _).1 he).trans hAN)
  have zero : (Relative.complex ℤ N).cycleClass _ hz = 0 := by
    obtain ⟨b, hb⟩ := (exc (m + 1)).2 ((Relative.complex ℤ N).cycleClass _ hz)
    set K : Set (Aᶜ : Set d) := Uᶜ with hK
    have hKc : IsCompact K := by
      have e1 : K = f ⁻¹' Nᶜ := rfl
      rw [e1]
      refine hf.isEmbedding.isCompact_preimage_iff ?_ |>.2 hN.isClosed_compl.isCompact
      exact fun x hx => ⟨⟨x, fun h => hx (hAN h)⟩, rfl⟩
    have hUK : U = Kᶜ := (compl_compl U).symm
    have b0 : b = 0 := by
      have key : ∀ (W : Set (Aᶜ : Set d)) (hW : W = U) (c : Relative.Homology ℤ W (m + 1))
          (hc : ∀ x ∈ K, ∀ h : MapsTo (ContinuousMap.id (Aᶜ : Set d)) W ({x}ᶜ : Set _),
            (Relative.inducedMap ℤ W ({x}ᶜ : Set _) (ContinuousMap.id _) h).homologyMap (m + 1)
              c = 0), c = 0 := by
        intro W hW c hc
        rw [hUK] at hW
        subst hW
        refine Novikov.relative_point_ext (m + 1) K hKc c 0 fun x hx => ?_
        rw [map_zero]
        exact hc x hx _
      refine key U rfl b fun x hx h => ?_
      have hxU : x ∉ U := hx
      have hfx : MapsTo f ({x}ᶜ : Set (Aᶜ : Set d)) ({f x}ᶜ : Set d) := fun y hy e1 =>
        hy (hf.injective e1)
      have exx := Novikov.relativeExcision_of_preimage f
        (U := ({x}ᶜ : Set (Aᶜ : Set d))) (V := ({f x}ᶜ : Set d))
        (by
          ext y
          exact ⟨fun hy e1 => hy (hf.injective e1), fun hy e1 => hy (congrArg f e1)⟩)
        hfx isOpen_compl_singleton hf
        (by
          refine eq_univ_of_forall fun y => ?_
          by_cases hy : y = f x
          · exact Or.inl ⟨x, hy.symm⟩
          · exact Or.inr hy)
      refine (exx (m + 1)).1 ?_
      rw [map_zero]
      have hNx : MapsTo (ContinuousMap.id d) N ({f x}ᶜ : Set d) := fun y hy e1 =>
        hxU (show f x ∈ N from (e1 : y = f x) ▸ hy)
      have comm : (Relative.inducedMap ℤ ({x}ᶜ : Set _) ({f x}ᶜ : Set d) f hfx).homologyMap (m + 1)
            ((Relative.inducedMap ℤ U ({x}ᶜ : Set _)
              (ContinuousMap.id _) h).homologyMap (m + 1) b) =
          (Relative.inducedMap ℤ N ({f x}ᶜ : Set d) (ContinuousMap.id d) hNx).homologyMap (m + 1)
            ((Relative.inducedMap ℤ U N f hfU).homologyMap (m + 1) b) := by
        rw [Novikov.relativeInducedMap_comp, Novikov.relativeInducedMap_comp]
        rfl
      refine comm.trans ?_
      rw [hb]
      erw [ChainMap.homologyMap_cycleClass]
      have he' : e ∈ pointBoundaries (f x) m := hloc (f x) x.2
      obtain ⟨_, ⟨w, rfl⟩, s, hs, es⟩ := Submodule.mem_sup.1 he'
      refine (Complex.cycleClass_eq_zero_iff _ _).2 ((Subcomplex.projection_mem_boundaries _).2
        ⟨w, ?_⟩)
      change push ℤ (ContinuousMap.id d) (m + 1) e - boundary ℤ (m + 1) w ∈ _
      rw [push_id, ← es, add_sub_cancel_left]
      exact hs
    rw [← hb, b0, map_zero]
  have inN : e ∈ LinearMap.range (boundary ℤ (m + 1)) ⊔ supportedIn ℤ N (m + 1) := by
    have h := (Complex.cycleClass_eq_zero_iff _ _).1 zero
    obtain ⟨w, hw⟩ := (Subcomplex.projection_mem_boundaries _).1 h
    exact Submodule.mem_sup.2 ⟨_, ⟨w, rfl⟩, _, hw, add_sub_cancel _ _⟩
  obtain ⟨_, ⟨w, rfl⟩, s, hs, es⟩ := Submodule.mem_sup.1 inN
  have moved : push ℤ (⟨fun x => D (1, x), D.continuous.comp
        (continuous_const.prodMk continuous_id)⟩ : C(d, d)) (m + 1) e ∈
      LinearMap.range (boundary ℤ (m + 1)) ⊔ supportedIn ℤ A (m + 1) := by
    rw [← es, map_add, push_boundary]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
      (push_supportedIn ℤ _ (fun x hx => hD1 x hx) _ hs)
  let T : ContinuousMap.Homotopy (ContinuousMap.id d)
      (⟨fun x => D (1, x), D.continuous.comp (continuous_const.prodMk continuous_id)⟩ : C(d, d)) :=
    { toFun := D
      continuous_toFun := D.continuous
      map_zero_left := hD0
      map_one_left := fun _ => rfl }
  have prism := Novikov.LefschetzDuality.push_sub_mem ℤ T (m + 1) (S := A) (S₀ := A)
    (fun t x hx => hDA t x hx) e (fun k hk => by
      obtain rfl : k = m := by omega
      exact he)
  rw [push_id] at prism
  have := sub_mem moved (neg_mem prism)
  have e2 : e = push ℤ (⟨fun x => D (1, x), D.continuous.comp
      (continuous_const.prodMk continuous_id)⟩ : C(d, d)) (m + 1) e -
      -(e - push ℤ (⟨fun x => D (1, x), D.continuous.comp
        (continuous_const.prodMk continuous_id)⟩ : C(d, d)) (m + 1) e) := by abel
  rw [e2]
  exact this

theorem generator_comp_sub_mem {M₁ M₂ : Type} [TopologicalSpace M₁] [T2Space M₁]
    [TopologicalSpace M₂] [T2Space M₂] {m N : ℕ}
    [ChartedSpace (ManifoldHalfSpace N) M₁] [IsManifold (manifoldModel N) ∞ M₁]
    [ChartedSpace (ManifoldHalfSpace N) M₂] [IsManifold (manifoldModel N) ∞ M₂]
    (g : C(M₁, M₂)) (hg : Injective g) (x : M₁)
    (hx : (manifoldModel N).IsInteriorPoint x)
    (hd : IsLocalDiffeomorphAt (manifoldModel N) (manifoldModel N) ∞ g x)
    (T : (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin N → ℝ))
    (μ : C(Simplex (m + 1), M₁)) {r : ℝ} (hr : 0 < r)
    (hμ : ∀ a, μ a ∈ (chartAt (ManifoldHalfSpace N) x).source ∧
      extChartAt (manifoldModel N) x (μ a) =
        extChartAt (manifoldModel N) x x + r • T (simplexCoord (m + 1) a))
    (μ' : C(Simplex (m + 1), M₂)) {r' : ℝ} (hr' : 0 < r')
    (hμ' : ∀ a, μ' a ∈ (chartAt (ManifoldHalfSpace N) (g x)).source ∧
      extChartAt (manifoldModel N) (g x) (μ' a) =
        extChartAt (manifoldModel N) (g x) (g x) + r' • T (simplexCoord (m + 1) a)) :
    generator (g.comp μ) - (detSign (show (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) from
        mfderiv (manifoldModel N) (manifoldModel N) g x).det : ℤ) • generator μ' ∈
      pointBoundaries (g x) m := by
  set J := manifoldModel N with hJ
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set A : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ) := mfderiv J J g x with hA
  have hA0 : A.det ≠ 0 := by
    let e := hd.mfderivToContinuousLinearEquiv hn
    have h : A = (show (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ) from e).toContinuousLinearMap := rfl
    rw [h]
    exact (LinearEquiv.isUnit_det' (show (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ) from
      e).toLinearEquiv).ne_zero
  have hgx : J.IsInteriorPoint (g x) := (hd.isInteriorPoint_iff hn).1 hx
  obtain ⟨Φ, hxΦ, hΦ⟩ : ∃ Φ : PartialDiffeomorph J J M₁ M₂ ∞,
      x ∈ Φ.source ∧ EqOn g Φ Φ.source := by
    refine ⟨hd.localInverse.symm, ?_, fun y hy => ?_⟩
    · change x ∈ hd.localInverse.target
      exact hd.localInverse_mem_target
    · have hy' : y ∈ hd.localInverse.target := hy
      have m := hd.localInverse.toOpenPartialHomeomorph.map_target hy'
      change hd.localInverse.symm y ∈ hd.localInverse.source at m
      have r := hd.localInverse_right_inv m
      have l : hd.localInverse (hd.localInverse.symm y) = y :=
        hd.localInverse.toOpenPartialHomeomorph.right_inv hy'
      rw [l] at r
      exact r
  obtain ⟨δ, hδ, h, hho, hh⟩ := exists_germ J hx T
  obtain ⟨δ', hδ', h', hho', hh'⟩ := exists_germ J hgx T
  have h0 : h 0 = x := by
    refine (extChartAt J x).injOn (by rw [extChartAt_source]; exact (hh 0).1)
      (mem_extChartAt_source x) ?_
    rw [(hh 0).2.2, _root_.Novikov.WallSurgery.Odd.squashChart_zero, map_zero, smul_zero,
      add_zero]
  have h'0 : h' 0 = g x := by
    refine (extChartAt J (g x)).injOn (by rw [extChartAt_source]; exact (hh' 0).1)
      (mem_extChartAt_source (g x)) ?_
    rw [(hh' 0).2.2, _root_.Novikov.WallSurgery.Odd.squashChart_zero, map_zero, smul_zero,
      add_zero]
  have nb : h ⁻¹' Φ.source ∈ 𝓝 (0 : Fin (m + 1) → ℝ) :=
    h.continuous.continuousAt.preimage_mem_nhds (by
      rw [h0]
      exact Φ.open_source.mem_nhds hxΦ)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 nb
  obtain ⟨l, hl0, hl1, hl⟩ : ∃ l : ℝ, 0 < l ∧ l < 1 ∧
      ∀ u : Fin (m + 1) → ℝ, unsquash (l * squash (u 0)) = unsquash (l * squash (u 0)) ∧
        ‖fun i => unsquash (l * squash (u i))‖ < ρ := by
    set t : ℝ := min (ρ / 2) 1 with ht
    have t0 : 0 < t := lt_min (by positivity) one_pos
    refine ⟨t / 2, by positivity, by linarith [min_le_right (ρ / 2) (1 : ℝ)], fun u => ⟨rfl, ?_⟩⟩
    have tρ : t ≤ ρ / 2 := min_le_left _ _
    have t1 : t ≤ 1 := min_le_right _ _
    refine (pi_norm_lt_iff hρ).2 fun i => ?_
    set s : ℝ := t / 2 * squash (u i) with hs
    have sb : |s| ≤ t / 2 := by
      rw [hs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < t / 2)]
      exact mul_le_of_le_one_right (by positivity)
        (_root_.Novikov.WallSurgery.Odd.abs_squash_lt_one _).le
    have s2 : s ^ 2 ≤ 1 / 4 := by
      have : s ^ 2 = |s| ^ 2 := (sq_abs s).symm
      rw [this]
      nlinarith [abs_nonneg s]
    have q : (3 / 4 : ℝ) ≤ Real.sqrt (1 - s ^ 2) := by
      rw [show (3 / 4 : ℝ) = Real.sqrt ((3 / 4) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by nlinarith)
    rw [Real.norm_eq_abs, unsquash, abs_div, abs_of_pos (lt_of_lt_of_le (by norm_num) q),
      div_lt_iff₀ (lt_of_lt_of_le (by norm_num) q)]
    nlinarith
  have cube : ∀ u : Fin (m + 1) → ℝ, l • squashChart (m + 1) u ∈ (squashChart (m + 1)).target := by
    intro u i _
    change |l * squash (u i)| < 1
    rw [abs_mul, abs_of_pos hl0]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hl0.le
      (_root_.Novikov.WallSurgery.Odd.abs_squash_lt_one _).le) hl1
  let σ : C(Fin (m + 1) → ℝ, Fin (m + 1) → ℝ) :=
    ⟨fun u => (squashChart (m + 1)).symm (l • squashChart (m + 1) u),
      (squashChart (m + 1)).continuousOn_symm.comp_continuous
        ((_root_.Novikov.WallSurgery.Odd.isOpenEmbedding_squashChart (m + 1)).continuous.const_smul
          l) cube⟩
  have σs : ∀ u, squashChart (m + 1) (σ u) = l • squashChart (m + 1) u := fun u =>
    (squashChart (m + 1)).right_inv (cube u)
  have σ0 : σ 0 = 0 := by
    change (squashChart (m + 1)).symm (l • squashChart (m + 1) 0) = 0
    rw [_root_.Novikov.WallSurgery.Odd.squashChart_zero, smul_zero]
    conv_lhs => rw [← _root_.Novikov.WallSurgery.Odd.squashChart_zero (m + 1)]
    exact (squashChart (m + 1)).left_inv (mem_univ _)
  have σo : IsOpenEmbedding σ := by
    have lin : IsOpenEmbedding fun v : Fin (m + 1) → ℝ => l • v :=
      (Homeomorph.smulOfNeZero l hl0.ne').isOpenEmbedding
    have inner : IsOpenEmbedding fun u => l • squashChart (m + 1) u :=
      lin.comp (_root_.Novikov.WallSurgery.Odd.isOpenEmbedding_squashChart (m + 1))
    have e : (fun u => squashChart (m + 1) (σ u)) = fun u => l • squashChart (m + 1) u :=
      funext σs
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap σ.continuous
      (fun a b hab => inner.injective (by
        rw [← σs, ← σs, hab])) fun O hO => ?_
    have img : σ '' O = (squashChart (m + 1)) ⁻¹'
        ((fun u => l • squashChart (m + 1) u) '' O) := by
      ext v
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨u, hu, (σs u).symm⟩
      · rintro ⟨u, hu, e1⟩
        refine ⟨u, hu, ?_⟩
        exact (_root_.Novikov.WallSurgery.Odd.isOpenEmbedding_squashChart (m + 1)).injective
          ((σs u).trans e1)
    rw [img]
    exact (inner.isOpenMap O hO).preimage
      (_root_.Novikov.WallSurgery.Odd.isOpenEmbedding_squashChart (m + 1)).continuous
  set h₁ : C(Fin (m + 1) → ℝ, M₁) := h.comp σ with hh₁
  have h₁o : IsOpenEmbedding h₁ := hho.comp σo
  have h₁c : ∀ u, h₁ u ∈ (chartAt (ManifoldHalfSpace N) x).source ∧
      extChartAt J x (h₁ u) = extChartAt J x x + (δ * l) • T (squashChart (m + 1) u) := by
    intro u
    refine ⟨(hh (σ u)).1, ?_⟩
    change extChartAt J x (h (σ u)) = _
    rw [(hh (σ u)).2.2, σs, map_smul, smul_smul]
  have h₁Φ : ∀ u, h₁ u ∈ Φ.source := fun u => by
    refine hball (mem_ball_zero_iff.2 ?_)
    have e : σ u = fun i => unsquash (l * squash (u i)) := rfl
    rw [e]
    exact (hl u).2
  set G : C(Fin (m + 1) → ℝ, M₂) := g.comp h₁ with hG
  have Go : IsOpenEmbedding G := by
    have e : (G : (Fin (m + 1) → ℝ) → M₂) = fun u => Φ (h₁ u) :=
      funext fun u => hΦ (h₁Φ u)
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap G.continuous
      (hg.comp h₁o.injective) fun O hO => ?_
    have img : G '' O = Φ.toOpenPartialHomeomorph '' (h₁ '' O) := by
      rw [image_image, e]
      rfl
    rw [img]
    exact Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source (h₁o.isOpenMap O hO)
      (by
        rintro _ ⟨u, -, rfl⟩
        exact h₁Φ u)
  have G0 : G 0 = g x := by
    change g (h (σ 0)) = g x
    rw [σ0, h0]
  have Gm : MapsTo G {0}ᶜ ({g x}ᶜ : Set M₂) := fun u hu e =>
    hu (Go.injective (e.trans G0.symm))
  have h'm : MapsTo h' {0}ᶜ ({g x}ᶜ : Set M₂) := fun u hu e =>
    hu (hho'.injective (e.trans h'0.symm))
  have hsrc : g x ∈ (hho'.toOpenPartialHomeomorph h').symm.source := by
    change g x ∈ (hho'.toOpenPartialHomeomorph h').target
    rw [hho'.toOpenPartialHomeomorph_target]
    exact ⟨0, h'0⟩
  set Ds : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
    _root_.Novikov.WallSurgery.Odd.squashDerivative (0 : Fin (m + 1) → ℝ) with hDs
  have dsq : HasFDerivAt (squashChart (m + 1)) Ds 0 :=
    _root_.Novikov.WallSurgery.Odd.hasFDerivAt_squashChart 0
  have Ds0 : 0 < Ds.det := _root_.Novikov.WallSurgery.Odd.det_squashDerivative_pos 0
  set w₀ := extChartAt J x x with hw₀
  set q : (Fin (m + 1) → ℝ) → Fin N → ℝ := fun u =>
    w₀ + (δ * l) • T (squashChart (m + 1) u) with hq
  have q0 : q 0 = w₀ := by
    simp only [hq, _root_.Novikov.WallSurgery.Odd.squashChart_zero, map_zero, smul_zero, add_zero]
  have dq : HasFDerivAt q ((δ * l) • T.toContinuousLinearMap.comp Ds) 0 := by
    have h := (T.toContinuousLinearMap.hasFDerivAt.comp 0 dsq).const_smul (δ * l)
    exact h.const_add w₀
  have dg : HasFDerivAt (writtenInExtChartAt J J x g) A w₀ := by
    have md : MDifferentiableAt J J g x := hd.contMDiffAt.mdifferentiableAt hn
    have nb : range J ∈ 𝓝 w₀ := mem_interior_iff_mem_nhds.1 hx
    exact (md.hasMFDerivAt.2).hasFDerivAt nb
  have dG : HasFDerivAt (fun u => extChartAt J (g x) (G u))
      (A.comp ((δ * l) • T.toContinuousLinearMap.comp Ds)) 0 := by
    have dg' : HasFDerivAt (writtenInExtChartAt J J x g) A (q 0) := by
      rw [q0]
      exact dg
    have h := dg'.comp 0 dq
    refine h.congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    have e : (extChartAt J x).symm (q u) = h₁ u := by
      change (extChartAt J x).symm (w₀ + (δ * l) • T (squashChart (m + 1) u)) = h₁ u
      rw [← (h₁c u).2]
      exact (extChartAt J x).left_inv (by rw [extChartAt_source]; exact (h₁c u).1)
    change extChartAt J (g x) (G u) = extChartAt J (g x) (g ((extChartAt J x).symm (q u)))
    rw [e]
    rfl
  set w₁ := extChartAt J (g x) (g x) with hw₁
  have dh' : HasFDerivAt (fun u => extChartAt J (g x) (h' u))
      (δ' • T.toContinuousLinearMap.comp Ds) 0 := by
    have h := (T.toContinuousLinearMap.hasFDerivAt.comp 0 dsq).const_smul δ'
    refine (h.const_add w₁).congr_of_eventuallyEq (Eventually.of_forall fun u => ?_)
    exact (hh' u).2.2
  have detL : ∀ (c : ℝ), 0 < c → ∀ B : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ), B.det ≠ 0 →
      (T.symm.toContinuousLinearMap.comp (B.comp (c • T.toContinuousLinearMap.comp Ds))).det ≠ 0 ∧
      SignType.sign (T.symm.toContinuousLinearMap.comp
          (B.comp (c • T.toContinuousLinearMap.comp Ds))).det = SignType.sign B.det := by
    intro c hc B hB
    have e : (T.symm.toContinuousLinearMap.comp
        (B.comp (c • T.toContinuousLinearMap.comp Ds))).det =
        c ^ (m + 1) * B.det * Ds.det := by
      have h : (T.symm.toContinuousLinearMap.comp
          (B.comp (c • T.toContinuousLinearMap.comp Ds))).toLinearMap =
          c • ((T.symm.toLinearEquiv.toLinearMap ∘ₗ B.toLinearMap ∘ₗ
            T.symm.toLinearEquiv.symm.toLinearMap) ∘ₗ Ds.toLinearMap) := by
        refine LinearMap.ext fun v => ?_
        change T.symm (B (c • T (Ds v))) = c • T.symm (B (T (Ds v)))
        rw [map_smul B, map_smul T.symm]
      change LinearMap.det _ = _
      rw [h, LinearMap.det_smul, LinearMap.det_comp, LinearMap.det_conj, Module.finrank_fin_fun,
        mul_assoc]
    have pos : 0 < c ^ (m + 1) := pow_pos hc _
    rw [e]
    refine ⟨mul_ne_zero (mul_ne_zero pos.ne' hB) Ds0.ne', ?_⟩
    rw [sign_mul, sign_mul, sign_pos pos, sign_pos Ds0, one_mul, mul_one]
  have idet : (ContinuousLinearMap.id ℝ (Fin N → ℝ)).det ≠ 0 := by
    change LinearMap.det LinearMap.id ≠ 0
    rw [LinearMap.det_id]
    exact one_ne_zero
  have s₁ := detL (δ * l) (mul_pos hδ hl0) A hA0
  have s₂ := detL δ' hδ' (ContinuousLinearMap.id ℝ _) idet
  rw [ContinuousLinearMap.id_comp] at s₂
  have c₁ := germClass_eq_sign_smul_chart (J := J) (ContinuousMap.id M₂) (g x) T hδ' h' hho'
    (fun u => ⟨(hh' u).1, (hh' u).2.2⟩) G Go (g x) G0 Gm hsrc _ dG s₁.1
  have c₂ := germClass_eq_sign_smul_chart (J := J) (ContinuousMap.id M₂) (g x) T hδ' h' hho'
    (fun u => ⟨(hh' u).1, (hh' u).2.2⟩) h' hho' (g x) h'0 h'm hsrc _ dh' s₂.1
  rw [s₁.2] at c₁
  have one : SignType.sign (ContinuousLinearMap.id ℝ (Fin N → ℝ)).det = 1 := by
    change SignType.sign (LinearMap.det LinearMap.id) = 1
    rw [LinearMap.det_id, sign_one]
  rw [s₂.2, one, SignType.coe_one, one_smul] at c₂
  have sA : ((SignType.sign A.det : SignType) : ℤ) = (detSign A.det : ℤ) := (detSign_coe hA0).symm
  rw [← c₂, sA, germClass_eq_relativeClass, germClass_eq_relativeClass] at c₁
  have germs : germChain G - (detSign A.det : ℤ) • germChain h' ∈ pointBoundaries (g x) m := by
    have hb : boundary ℤ m (germChain G - (detSign A.det : ℤ) • germChain h') ∈
        supportedIn ℤ ({g x}ᶜ : Set M₂) m := by
      rw [map_sub, map_zsmul]
      exact sub_mem (_root_.Novikov.WallSurgery.Odd.boundary_germChain G Gm)
        (Submodule.smul_mem _ _ (_root_.Novikov.WallSurgery.Odd.boundary_germChain h' h'm))
    refine (relativeClass_eq_zero_iff hb).1 ?_
    have split : relativeClass (germChain G - (detSign A.det : ℤ) • germChain h') hb =
        relativeClass (germChain G) (_root_.Novikov.WallSurgery.Odd.boundary_germChain G Gm) -
          (detSign A.det : ℤ) •
            relativeClass (germChain h')
              (_root_.Novikov.WallSurgery.Odd.boundary_germChain h' h'm) := by
      unfold relativeClass
      change (Relative.complex ℤ ({g x}ᶜ : Set M₂)).quotientMap (m + 1) _ =
        (Relative.complex ℤ ({g x}ᶜ : Set M₂)).quotientMap (m + 1) _ -
          (detSign A.det : ℤ) • (Relative.complex ℤ ({g x}ᶜ : Set M₂)).quotientMap (m + 1) _
      rw [← map_zsmul, ← map_sub]
      refine congrArg _ (Subtype.ext ?_)
      change (supportedComplex ℤ ({g x}ᶜ : Set M₂)).projection.f (m + 1)
          (germChain G - (detSign A.det : ℤ) • germChain h') =
        (supportedComplex ℤ ({g x}ᶜ : Set M₂)).projection.f (m + 1) (germChain G) -
          (detSign A.det : ℤ) •
            (supportedComplex ℤ ({g x}ᶜ : Set M₂)).projection.f (m + 1) (germChain h')
      exact (map_sub ((supportedComplex ℤ ({g x}ᶜ : Set M₂)).projection.f (m + 1)) _ _).trans
        (congrArg _ (map_zsmul _ _ _))
    rw [split, c₁, sub_self]
  have a₁ := simplex_sub_germ_mem J x T μ hr hμ h₁ (mul_pos hδ hl0) h₁c
  have a₂ := simplex_sub_germ_mem J (g x) T μ' hr' hμ' h' hδ' fun u => ⟨(hh' u).1, (hh' u).2.2⟩
  have a₁' := push_mem_pointBoundaries g (x := x) (y := g x)
    (fun z hz => hg hz) a₁
  rw [map_sub, map_zsmul, push_generator] at a₁'
  have push₁ : push ℤ g (m + 1) (germChain h₁) = germChain G := by
    rw [germChain, germChain, push_comp]
  rw [push₁] at a₁'
  set s : ℤ := (_root_.Novikov.WallSurgery.Odd.simplexSign m : ℤ) with hs
  have key : generator (g.comp μ) - (detSign A.det : ℤ) • generator μ' =
      (generator (g.comp μ) - s • germChain G) -
        (detSign A.det : ℤ) • (generator μ' - s • germChain h') +
        s • (germChain G - (detSign A.det : ℤ) • germChain h') := by
    rw [smul_sub, smul_sub, smul_comm s]
    abel
  rw [key]
  exact add_mem (sub_mem a₁' (Submodule.smul_mem _ _ a₂)) (Submodule.smul_mem _ _ germs)

end Novikov.WallSurgery.Tori
