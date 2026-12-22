module

public import Novikov.StableHomeomorphism.End.Cut.Steps
public import Novikov.StableHomeomorphism.End.Region
public import Novikov.StableHomeomorphism.End.Glue.Product
public import Novikov.SmoothCobordism.SCobordism
public import Novikov.SmoothCobordism.MorseExistence.Quadrant
public import Novikov.SmoothCobordism.Slide.Sphere
public import Novikov.HomotopySphere.CollaredPair
public import Novikov.HomotopySphere.Basic
public import Novikov.HomotopySphere.StandardSphere
public import Novikov.HomotopySphere.EvenSurgery.FundamentalChain
public import Novikov.ClosedFundamentalClass
public import Novikov.WhiteheadGroup.BassHellerSwan
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Topology.LocalAtTarget
public import Mathlib.Analysis.Normed.Module.Connected

@[expose] public section

noncomputable section

open Set Function Topology
open Novikov.SmoothCobordism
open scoped Manifold ContDiff NNReal

namespace Novikov.EndCollar

section

universe u

variable {m : ℕ} {W : Type u} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]


section

variable [IsManifold (closedModel (m + 2)) ∞ W] [T2Space W] [SecondCountableTopology W]
  (c₀ c₁ : Cut m W)

theorem isProduct_regionCobordism [SimplyConnectedSpace W] (hm : 4 ≤ m)
    (hsub : c₁.side ⊆ interior c₀.side) (hc : IsCompact (region c₀ c₁))
    (h₀ : c₀.IsHomotopyCut) (h₁ : c₁.IsHomotopyCut) :
    (regionCobordism c₀ c₁ hsub hc).IsProduct := by
  have hh := isHCobordism_regionCobordism c₀ c₁ hsub hc h₀ h₁
  generalize regionCobordism c₀ c₁ hsub hc = c at hh ⊢
  have : SimplyConnectedSpace c.total := by
    obtain ⟨e, -⟩ := hh.lower
    obtain ⟨e'⟩ := c₀.nonempty_homotopyEquiv h₀
    let q₀ : thicken c₀.S ≃ₜ c₀.S := Homeomorph.Set.univ c₀.S
    exact (e.symm.trans (q₀.toHomotopyEquiv.trans e')).simplyConnectedSpace
  obtain ⟨x⟩ : Nonempty c.total := PathConnectedSpace.nonempty
  have hWh : Subsingleton (WhiteheadGroup (FundamentalGroup c.total x)) := by
    have : Subsingleton (FundamentalGroup c.total x) := inferInstance
    have h0 : ∀ y : WhiteheadGroup (FundamentalGroup c.total x), y = 0 := fun y => by
      let f : FundamentalGroup c.total x →* Multiplicative (Fin 0 → ℤ) := 1
      let g : Multiplicative (Fin 0 → ℤ) →* FundamentalGroup c.total x := 1
      have h : WhiteheadGroup.map g (WhiteheadGroup.map f y) = y := by
        rw [WhiteheadGroup.map_map, show g.comp f = MonoidHom.id _ from
          MonoidHom.ext fun _ => Subsingleton.elim _ _, WhiteheadGroup.map_id]
      rw [← h, WhiteheadGroup.freeAbelian_eq_zero 0 (WhiteheadGroup.map f y), map_zero]
    exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩
  exact SmoothCobordism.sCobordism hm c hh x hWh

end

theorem exists_cut_diffeomorph (hm : 4 ≤ m) [IsManifold (closedModel (m + 2)) ∞ W]
    (h : W ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 × ℝ) :
    ∃ c : Cut m W, Nonempty (ContinuousMap.HomotopyEquiv c.S
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1)) ∧
      (∃ Φ : W ≃ₘ^∞⟮closedModel (m + 2), (closedModel (m + 1)).prod 𝓘(ℝ, ℝ)⟯ c.S × ℝ,
        Φ ⁻¹' (univ ×ˢ Ici 0) = c.side) ∧
      (∃ b : ℝ, {x | b ≤ (h x).2} ⊆ c.side) ∧ ∃ a : ℝ, c.side ⊆ {x | a ≤ (h x).2} := by
  have : T2Space W := h.symm.t2Space
  have : SecondCountableTopology W := h.secondCountableTopology
  have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1) := by
    refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < m + 1 + 1)
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1) :=
    SmoothCobordism.Slide.simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨contract⟩ := ContractibleSpace.hequiv_unit ℝ
  let eW : ContinuousMap.HomotopyEquiv W
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1) :=
    h.toHomotopyEquiv.trans (((ContinuousMap.HomotopyEquiv.refl _).prodCongr contract).trans
      (Homeomorph.prodPUnit _).toHomotopyEquiv)
  have : SimplyConnectedSpace W := eW.simplyConnectedSpace
  have step := exists_homotopyCut (m := m) h hm
  choose cut hcut hlow b hb using step
  let h' : W ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 × ℝ :=
    h.trans ((Homeomorph.refl _).prodCongr (Homeomorph.neg ℝ))
  have step' := exists_homotopyCut (m := m) h' hm
  choose cut' hcut' hlow' b' hb' using step'
  have ht : Continuous fun x => (h x).2 := continuous_snd.comp h.continuous
  have above : ∀ r, {x | b r < (h x).2} ⊆ interior (cut r).side := fun r =>
    interior_maximal (fun x (hx : b r < (h x).2) => hb r (show b r ≤ _ from hx.le))
      (isOpen_lt continuous_const ht)
  have side' : ∀ r, {x | -r < (h x).2} ⊆ interior ((cut' r).reverse).side := fun r =>
    interior_maximal (fun x (hx : -r < (h x).2) hx' => by
      have h1 : r ≤ -(h x).2 := hlow' r (interior_subset hx')
      linarith) (isOpen_lt continuous_const ht)
  have coside' : ∀ r, ((cut' r).reverse).side ⊆ {x | -b' r ≤ (h x).2} := fun r x hx => by
    by_contra hn
    have h1 : (h x).2 < -b' r := not_le.1 hn
    have h2 : {x | b' r < -(h x).2} ⊆ interior (cut' r).side :=
      interior_maximal (fun y (hy : b' r < -(h y).2) => hb' r (show b' r ≤ -(h y).2 from hy.le))
        (isOpen_lt continuous_const ht.neg)
    exact hx (h2 (show b' r < -(h x).2 by linarith))
  let next : (ℝ → ℝ) → ℝ → ℕ → ℝ := fun β r₀ n =>
    Nat.rec r₀ (fun i ri => max (β ri) (max ri (i : ℝ)) + 1) n
  have hnext : ∀ β r₀ i, β (next β r₀ i) + 1 ≤ next β r₀ (i + 1) ∧
      next β r₀ i + 1 ≤ next β r₀ (i + 1) ∧ (i : ℝ) + 1 ≤ next β r₀ (i + 1) := fun β r₀ i =>
    ⟨add_le_add_left (le_max_left _ _) 1,
      add_le_add_left ((le_max_left _ _).trans (le_max_right _ _)) 1,
      add_le_add_left ((le_max_right _ _).trans (le_max_right _ _)) 1⟩
  let r : ℕ → ℝ := next b 0
  let q : ℕ → ℝ := next b' 1
  let c : ℤ → Cut m W := fun i =>
    match i with
    | Int.ofNat n => cut (r n)
    | Int.negSucc n => (cut' (q n)).reverse
  have homotopy : ∀ i, (c i).IsHomotopyCut := fun i => by
    cases i with
    | ofNat n => exact hcut _
    | negSucc n => exact (hcut' _).reverse
  have bounds : ∀ i, ∃ lo hi : ℝ, (c i).side ⊆ {x | lo ≤ (h x).2} ∧
      {x | hi < (h x).2} ⊆ interior (c i).side := fun i => by
    cases i with
    | ofNat n => exact ⟨r n, b (r n), hlow _, above _⟩
    | negSucc n => exact ⟨-b' (q n), -q n, coside' _, side' _⟩
  have hsub : ∀ i, (c (i + 1)).side ⊆ interior (c i).side := fun i => by
    cases i with
    | ofNat n =>
      intro x hx
      have h1 : r (n + 1) ≤ (h x).2 := hlow (r (n + 1)) hx
      exact above (r n) (show b (r n) < (h x).2 by
        linarith [show b (r n) + 1 ≤ r (n + 1) from (hnext b 0 n).1])
    | negSucc n =>
      cases n with
      | zero =>
        intro x hx
        have h1 : r 0 ≤ (h x).2 := hlow (r 0) hx
        have h2 : r 0 = 0 := rfl
        have h3 : q 0 = 1 := rfl
        exact side' (q 0) (show -q 0 < (h x).2 by linarith)
      | succ n =>
        intro x hx
        have h1 : -b' (q n) ≤ (h x).2 := coside' (q n) hx
        exact side' (q (n + 1)) (show -q (n + 1) < (h x).2 by
          linarith [show b' (q n) + 1 ≤ q (n + 1) from (hnext b' 1 n).1])
  have hc : ∀ i, IsCompact (region (c i) (c (i + 1))) := fun i => by
    obtain ⟨lo, -, hlo, -⟩ := bounds i
    obtain ⟨-, hi, -, hhi⟩ := bounds (i + 1)
    have hK : IsCompact (h ⁻¹' (univ ×ˢ Icc lo hi)) :=
      h.isCompact_preimage.2 (isCompact_univ.prod isCompact_Icc)
    refine hK.of_isClosed_subset ((c i).isClosed.inter (c (i + 1)).isClosed_coside)
      fun x hx => ⟨mem_univ _, hlo hx.1, ?_⟩
    by_contra hn
    exact hx.2 (hhi (show hi < (h x).2 from not_le.1 hn))
  have hexh : ∀ K : Set W, IsCompact K → ∃ i, Disjoint K (c i).side := fun K hK => by
    obtain ⟨M, hM⟩ := (hK.image ht).bddAbove
    obtain ⟨i, hi⟩ := exists_nat_gt M
    refine ⟨Int.ofNat (i + 1), disjoint_left.2 fun x hx hx' => ?_⟩
    have h1 : (h x).2 ≤ M := hM (mem_image_of_mem _ hx)
    have h2 : r (i + 1) ≤ (h x).2 := hlow (r (i + 1)) hx'
    linarith [show (i : ℝ) + 1 ≤ r (i + 1) from (hnext b 0 i).2.2]
  have hcoexh : ∀ K : Set W, IsCompact K → ∃ i, K ⊆ interior (c i).side := fun K hK => by
    obtain ⟨M, hM⟩ := (hK.image ht).bddBelow
    obtain ⟨i, hi⟩ := exists_nat_gt (-M)
    refine ⟨Int.negSucc (i + 1), fun x hx => side' (q (i + 1)) ?_⟩
    have h1 : M ≤ (h x).2 := hM (mem_image_of_mem _ hx)
    change -q (i + 1) < (h x).2
    linarith [show (i : ℝ) + 1 ≤ q (i + 1) from (hnext b' 1 i).2.2]
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_isProduct c hsub hc hexh hcoexh fun i =>
    isProduct_regionCobordism (c i) (c (i + 1)) hm (hsub i) (hc i) (homotopy _) (homotopy _)
  refine ⟨c 0, ?_, ⟨Φ, hΦ⟩, ⟨b (r 0), hb (r 0)⟩, ⟨r 0, hlow (r 0)⟩⟩
  obtain ⟨e⟩ := (c 0).nonempty_homotopyEquiv (homotopy 0)
  exact ⟨e.trans eW⟩

theorem exists_smooth_end_collar {k : ℕ} (hk : 5 ≤ k) (W : Type u) [TopologicalSpace W]
    [ChartedSpace (Fin (k + 1) → ℝ) W] [IsManifold (closedModel (k + 1)) ∞ W]
    (h : W ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 × ℝ) :
    ∃ (S : CompactManifold.{u} (closedModel k)) (β : S × ℝ → W),
      Nonempty (ContinuousMap.HomotopyEquiv S
        (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)) ∧
      IsSmoothOpenEmbedding ((closedModel k).prod 𝓘(ℝ, ℝ)) (closedModel (k + 1)) β ∧
      IsClosed (β '' (univ ×ˢ Ici 0)) ∧
      (∃ b : ℝ, {x | b ≤ (h x).2} ⊆ β '' (univ ×ˢ Ici 0)) ∧
      ∃ a : ℝ, β '' (univ ×ˢ Ici 0) ⊆ {x | a ≤ (h x).2} := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨c, he, ⟨Φ, hΦ⟩, hb, ha⟩ := exists_cut_diffeomorph (m := m) (by omega) h
  have himage : Φ.symm '' (univ ×ˢ Ici 0) = c.side := by
    rw [← hΦ]
    exact Φ.toEquiv.image_symm_eq_preimage _
  refine ⟨c.S, Φ.symm, he, ⟨Φ.symm.toHomeomorph.isOpenEmbedding, Φ.symm.isLocalDiffeomorph⟩,
    ?_, ?_, ?_⟩
  · rw [himage]
    exact c.isClosed
  · rwa [himage]
  · rwa [himage]

theorem exists_orientedClass (S : CompactManifold.{0} (closedModel (m + 1)))
    [SimplyConnectedSpace S] :
    ∃ z : integralHomology (TopCat.of S) (m + 1), ∀ x : TopCat.of S,
      ∃ e : localIntegralHomology (TopCat.of S) x (m + 1) ≃ₗ[ℤ] ℤ,
        e (localIntegralHomologyMap (TopCat.of S) x (m + 1) z) = 1 := by
  have : SimplyConnectedSpace (thicken S) :=
    (Homeomorph.Set.univ S.carrier).toHomotopyEquiv.simplyConnectedSpace
  have ball : ∀ x : S, ∃ r > 0, Metric.ball ((sliceChart S x).chart x) r ⊆
      (sliceChart S x).chart.target := fun x =>
    Metric.isOpen_iff.1 (sliceChart S x).chart.open_target _
      ((sliceChart S x).chart.map_source (mem_sliceChart_source S x))
  choose ρ hρ hball using ball
  let ψ : ∀ x : S, AmbientChart (E := Fin (m + 1) → ℝ) (manifoldModel (m + 1)) (univ : Set S) :=
    fun x =>
      { chart := (sliceChart S x).chart.trans
          (OpenPartialHomeomorph.ofSet (Metric.ball ((sliceChart S x).chart x) (ρ x))
            Metric.isOpen_ball)
        smooth := (sliceChart S x).smooth.mono fun y hy => hy.1
        smooth_symm := (sliceChart S x).smooth_symm.mono fun v hv => hv.2
        mem_iff := fun y hy => (sliceChart S x).mem_iff y hy.1 }
  have target : ∀ x : S, (ψ x).chart.target =
      Metric.ball ((sliceChart S x).chart x) (ρ x) := fun x => by
    refine Subset.antisymm (fun v hv => hv.1) fun v hv => ⟨hv, hball x hv⟩
  have source : ∀ x : S, x ∈ (ψ x).chart.source := fun x =>
    ⟨mem_sliceChart_source S x, Metric.mem_ball_self (hρ x)⟩
  have pos : ∀ (x : S) (v : Fin (m + 1) → ℝ), v ∈ (ψ x).chart.target →
      v ∈ range (manifoldModel (m + 1)) ∧ range (manifoldModel (m + 1)) ∈ 𝓝 v := by
    intro x v hv
    rw [target] at hv
    have h0 : 0 < v 0 := sliceChart_pos S x (hball x hv)
    have hsub : {w : Fin (m + 1) → ℝ | 0 < w 0} ⊆ range (manifoldModel (m + 1)) := fun w hw => by
      rw [MorseExistence.range_manifoldModel]
      exact le_of_lt (show (0 : ℝ) < w 0 from hw)
    exact ⟨hsub h0, Filter.mem_of_superset
      ((isOpen_lt continuous_const (continuous_apply 0)).mem_nhds h0) hsub⟩
  let pt : thicken S → (univ : Set S) := fun x => x
  let a : thicken S → OpenPartialHomeomorph (thicken S) (ManifoldHalfSpace (m + 1)) :=
    fun x => (ψ (pt x).1).restrict (pt x)
  have ha : ∀ x, a x ∈ IsManifold.maximalAtlas (manifoldModel (m + 1)) ∞ (thicken S) :=
    fun x => restrict_mem_maximalAtlas (fun x : (univ : Set S) => sliceChart S x.1)
      (fun x => mem_sliceChart_source S x.1) _ _
  have hx : ∀ x, x ∈ (a x).source := fun x => source (pt x).1
  have hconn : ∀ x, IsPreconnected (a x).source := fun x => by
    have himage : (a x).source =
        (fun v => (a x).symm ((manifoldModel (m + 1)).symm v)) '' (ψ (pt x).1).chart.target := by
      refine Subset.antisymm (fun y hy => ?_) ?_
      · refine ⟨(ψ (pt x).1).chart (pt y).1, (ψ (pt x).1).chart.map_source hy, ?_⟩
        exact (a x).left_inv hy
      · rintro _ ⟨v, hv, rfl⟩
        refine (a x).map_target ?_
        change (manifoldModel (m + 1)) ((manifoldModel (m + 1)).symm v) ∈ (ψ (pt x).1).chart.target
        rwa [(manifoldModel (m + 1)).right_inv (pos _ v hv).1]
    rw [himage]
    refine IsPreconnected.image ?_ _ ((a x).continuousOn_symm.comp
      (manifoldModel (m + 1)).continuous_symm.continuousOn fun v hv => ?_)
    · rw [target]
      exact (convex_ball _ _).isPreconnected
    · change (manifoldModel (m + 1)) ((manifoldModel (m + 1)).symm v) ∈ (ψ (pt x).1).chart.target
      rwa [(manifoldModel (m + 1)).right_inv (pos _ v hv).1]
  obtain ⟨d, hd⟩ := HomotopySphere.EvenSurgery.exists_orientationSigns_of_simplyConnected
    a ha hx hconn
  let τ : S → (Fin (m + 1) → ℝ) ≃L[ℝ] (Fin (m + 1) → ℝ) := fun x =>
    if d ⟨x, mem_univ _⟩ = 1 then ContinuousLinearEquiv.refl ℝ _
    else HomotopySphere.flipCoordinate 0
  have hτ : ∀ x : S, (τ x : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)).det =
      ((d ⟨x, mem_univ _⟩ : ℤ) : ℝ) := fun x => by
    rcases Int.units_eq_one_or (d ⟨x, mem_univ _⟩) with h | h
    · simp only [τ, h, ↓reduceIte]
      change LinearMap.det (LinearMap.id : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) = _
      simp
    · have h' : d ⟨x, mem_univ _⟩ ≠ 1 := by
        rw [h]
        decide
      simp only [τ, ite_eq_right h']
      rw [HomotopySphere.det_flipCoordinate, h]
      simp
  have hτs : ∀ x : S, ((τ x).symm : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)).det =
      ((d ⟨x, mem_univ _⟩ : ℤ) : ℝ) := fun x => by
    have h1 : ((τ x : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)).comp
        ((τ x).symm : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ))).det = 1 := by
      rw [(τ x).coe_comp_coe_symm]
      change LinearMap.det (LinearMap.id : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) = _
      simp
    change LinearMap.det (((τ x : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)) :
      (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) ∘ₗ _) = 1 at h1
    rw [LinearMap.det_comp] at h1
    change (τ x : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)).det *
      ((τ x).symm : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)).det = 1 at h1
    rw [hτ] at h1
    rcases Int.units_eq_one_or (d ⟨x, mem_univ _⟩) with h | h <;> rw [h] at h1 ⊢ <;>
      simp at h1 ⊢ <;> linarith
  let e : S → OpenPartialHomeomorph S (Fin (m + 1) → ℝ) := fun x =>
    (ψ x).chart.trans (τ x).toHomeomorph.toOpenPartialHomeomorph
  have hpos : ∀ x y : S, ∀ z ∈ ((e x).symm.trans (e y)).source,
      0 < (fderiv ℝ ((e x).symm.trans (e y)) z).det := by
    intro x y z hz
    set u := (τ x).symm z with hu
    have hux : u ∈ (ψ x).chart.target := hz.1.2
    set p := (ψ x).chart.symm u with hp
    have hpx : p ∈ (ψ x).chart.source := (ψ x).chart.map_target hux
    have hpy : p ∈ (ψ y).chart.source := hz.2.1
    have hψu : (ψ x).chart p = u := (ψ x).chart.right_inv hux
    set T : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) :=
      fun v => (ψ y).chart ((ψ x).chart.symm v) with hT
    set O := (ψ x).chart.target ∩ (ψ x).chart.symm ⁻¹' (ψ y).chart.source with hO
    have hOo : IsOpen O := (ψ x).chart.isOpen_inter_preimage_symm (ψ y).chart.open_source
    have huO : u ∈ O := ⟨hux, hpy⟩
    have hTs : ContDiffOn ℝ ∞ T O :=
      contMDiffOn_iff_contDiffOn.1 ((ψ y).smooth.comp ((ψ x).smooth_symm.mono inter_subset_left)
        fun v hv => hv.2)
    have hTd : DifferentiableAt ℝ T u :=
      (hTs.contDiffAt (hOo.mem_nhds huO)).differentiableAt (by simp)
    have htr : HomotopySphere.EvenSurgery.transitionMap (a ⟨x, mem_univ _⟩) (a ⟨y, mem_univ _⟩)
        =ᶠ[𝓝 u] T := by
      filter_upwards [hOo.mem_nhds huO] with v hv
      have hI : (manifoldModel (m + 1)) ((manifoldModel (m + 1)).symm v) = v :=
        (manifoldModel (m + 1)).right_inv (pos x v hv.1).1
      have h1 : (((a ⟨x, mem_univ _⟩).symm ((manifoldModel (m + 1)).symm v) : thicken S) :
          (univ : Set S)).1 = (ψ x).chart.symm v := by
        have := (ψ x).restrict_symm_coe (pt ⟨x, mem_univ _⟩)
          (h := (manifoldModel (m + 1)).symm v) (by rw [hI]; exact hv.1)
        rw [hI] at this
        exact this
      set w := (a ⟨x, mem_univ _⟩).symm ((manifoldModel (m + 1)).symm v) with hw
      change (manifoldModel (m + 1)) ((manifoldModel (m + 1)).symm
        ((ψ y).chart (pt w).1)) = T v
      have h2 : (pt w).1 = (ψ x).chart.symm v := h1
      rw [(ψ y).coe_symm (pt w) (by rw [h2]; exact hv.2), h2]
    have hbase : (manifoldModel (m + 1)) (a ⟨x, mem_univ _⟩ ⟨p, mem_univ _⟩) = u :=
      ((ψ x).coe_symm ⟨p, mem_univ _⟩ hpx).trans hψu
    have hD : HomotopySphere.EvenSurgery.transitionDerivative (a ⟨x, mem_univ _⟩)
        (a ⟨y, mem_univ _⟩) ⟨p, mem_univ _⟩ = fderiv ℝ T u := by
      unfold HomotopySphere.EvenSurgery.transitionDerivative
      rw [hbase, fderivWithin_of_mem_nhds (pos x u hux).2]
      exact htr.fderiv_eq
    have hsign := hd ⟨x, mem_univ _⟩ ⟨y, mem_univ _⟩ ⟨p, mem_univ _⟩ hpx hpy
    rw [hD] at hsign
    have hcomp : ((e x).symm.trans (e y) : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ)) =
        τ y ∘ T ∘ (τ x).symm := rfl
    have h1 : HasFDerivAt (τ y ∘ T ∘ (τ x).symm)
        ((τ y : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)).comp ((fderiv ℝ T u).comp
          ((τ x).symm : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)))) z :=
      (τ y).hasFDerivAt.comp z (hTd.hasFDerivAt.comp z (τ x).symm.hasFDerivAt)
    rw [hcomp, h1.fderiv]
    change 0 < LinearMap.det (((τ y : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)) :
      (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ)) ∘ₗ
        (((fderiv ℝ T u : (Fin (m + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ))) ∘ₗ _))
    rw [LinearMap.det_comp, LinearMap.det_comp]
    change 0 < (τ y : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)).det *
      ((fderiv ℝ T u).det * ((τ x).symm : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)).det)
    rw [hτ, hτs]
    linarith [show ((d ⟨x, mem_univ _⟩ : ℤ) : ℝ) * ((d ⟨y, mem_univ _⟩ : ℤ) : ℝ) *
      (fderiv ℝ T u).det = ((d ⟨y, mem_univ _⟩ : ℤ) : ℝ) * ((fderiv ℝ T u).det *
        ((d ⟨x, mem_univ _⟩ : ℤ) : ℝ)) by ring]
  exact @exists_orientedIntegralFundamentalClass (m + 1) (TopCat.of S) S.hausdorff S.compact
    { atlas := range e
      chartAt := e
      mem_chart_source := fun x => ⟨source x, mem_univ _⟩
      chart_mem_atlas := mem_range_self }
    (by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ z hz
      exact hpos x y z hz)

theorem exists_diffeomorph_homotopySphere_prod_line (m : ℕ) (hm : 5 ≤ m) (E : Type)
    [TopologicalSpace E] [T2Space E] [SecondCountableTopology E]
    [ChartedSpace (Fin (m + 1) → ℝ) E] [IsManifold 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ E]
    (h : E ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1 × ℝ) :
    ∃ S : Novikov.HomotopySphere.OrientedHomotopySphere.{0} m,
      Nonempty (E ≃ₘ⟮Novikov.SmoothCobordism.closedModel (m + 1),
        (Novikov.SmoothCobordism.closedModel m).prod 𝓘(ℝ, ℝ)⟯ S.space × ℝ) := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have : IsManifold (closedModel (n + 1 + 1)) ∞ E :=
    ‹IsManifold 𝓘(ℝ, Fin (n + 1 + 1) → ℝ) ∞ E›
  obtain ⟨c, ⟨e⟩, ⟨Φ, -⟩, -, -⟩ := exists_cut_diffeomorph (m := n) (by omega) h
  have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) := by
    refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < n + 1 + 1)
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1 + 1))) 1) :=
    SmoothCobordism.Slide.simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)
  have : SimplyConnectedSpace c.S := e.simplyConnectedSpace
  obtain ⟨z, hz⟩ := exists_orientedClass c.S
  exact ⟨{ space := TopCat.of c.S
           hausdorff := c.S.hausdorff
           compact := c.S.compact
           secondCountable := c.S.secondCountable
           charts := c.S.charts
           fundamentalClass := z
           localOrientation := hz
           smooth := c.S.smooth
           homotopyEquivSphere := ⟨e⟩ }, ⟨Φ⟩⟩

end

end Novikov.EndCollar
