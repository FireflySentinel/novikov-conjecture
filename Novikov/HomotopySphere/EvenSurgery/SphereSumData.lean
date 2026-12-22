module

public import Novikov.HomotopySphere.EvenSurgery.SphereSumCharts
public import Novikov.HomotopySphere.EvenSurgery.SphereSumModel
public import Novikov.HomotopySphere.EvenSurgery.NormalBundle
public import Novikov.SmoothCobordism.HandleSlide.SlideTools

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module unitInterval
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)
open SmoothCobordism.Whitney (Ambient)
open SmoothCobordism.SphereSum (disc discPoint)
open Framed (HasFrame IsFrameOf normalProjection tangentPart derivativeMap)

universe u

local instance factFinrankSphere (m : ℕ) :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin (m + 3))) = m + 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

variable {n m : ℕ}

def dilateDiffeomorph (m : ℕ) (l : ℝ) (hl : 0 < l) :
    Diffeomorph (𝓡 (m + 2)) (𝓡 (m + 2)) (HandleSphere (m + 3)) (HandleSphere (m + 3)) ∞ where
  toFun := dilate l hl
  invFun := dilate l⁻¹ (inv_pos.2 hl)
  left_inv := dilate_inv_dilate l hl
  right_inv := dilate_dilate_inv l hl
  contMDiff_toFun := contMDiff_dilate l hl
  contMDiff_invFun := contMDiff_dilate l⁻¹ (inv_pos.2 hl)

theorem lastReflect_lastReflect (s : HandleSphere (m + 3)) :
    OddSurgery.lastReflect m (OddSurgery.lastReflect m s) = s := by
  refine Subtype.ext (PiLp.ext fun i => ?_)
  rw [OddSurgery.lastReflect_apply, OddSurgery.lastReflect_apply]
  split_ifs with h
  · exact neg_neg _
  · rfl

theorem contMDiff_lastReflect :
    ContMDiff (𝓡 (m + 2)) (𝓡 (m + 2)) ∞ (OddSurgery.lastReflect m) := by
  have h : ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (m + 3))) ∞
      fun s : HandleSphere (m + 3) =>
        OddSurgery.sphereReflect (EuclideanSpace.single (Fin.last (m + 2)) 1) s.1 :=
    (OddSurgery.sphereReflect (EuclideanSpace.single (Fin.last (m + 2))
      (1 : ℝ))).contDiff.contMDiff.comp (contMDiff_coe_sphere (m := ∞))
  exact h.codRestrict_sphere fun s => (OddSurgery.lastReflect m s).2

def lastReflectDiffeomorph (m : ℕ) :
    Diffeomorph (𝓡 (m + 2)) (𝓡 (m + 2)) (HandleSphere (m + 3)) (HandleSphere (m + 3)) ∞ where
  toFun := OddSurgery.lastReflect m
  invFun := OddSurgery.lastReflect m
  left_inv := lastReflect_lastReflect
  right_inv := lastReflect_lastReflect
  contMDiff_toFun := contMDiff_lastReflect
  contMDiff_invFun := contMDiff_lastReflect

section Immersion

variable {V : Type u} [TopologicalSpace V] [ChartedSpace (Fin (n + 1) → ℝ) V]

structure IsSphereImmersion (n : ℕ) [ChartedSpace (Fin (n + 1) → ℝ) V]
    (w : C(HandleSphere (m + 3), V)) : Prop where
  contMDiff : ContMDiff (𝓡 (m + 2)) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ w
  injective : Injective w
  injective_mfderiv : ∀ s, Injective (mfderiv (𝓡 (m + 2)) 𝓘(ℝ, Fin (n + 1) → ℝ) w s)

variable [IsManifold 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ V]

omit [IsManifold 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ V] in
theorem IsSphereImmersion.comp_diffeomorph {w : C(HandleSphere (m + 3), V)}
    (hw : IsSphereImmersion n w)
    (θ : Diffeomorph (𝓡 (m + 2)) (𝓡 (m + 2)) (HandleSphere (m + 3)) (HandleSphere (m + 3)) ∞) :
    IsSphereImmersion n (w.comp ⟨θ, θ.continuous⟩) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨hw.contMDiff.comp θ.contMDiff, hw.injective.comp θ.injective, fun s => ?_⟩
  have h : mfderiv (𝓡 (m + 2)) 𝓘(ℝ, Fin (n + 1) → ℝ) (w ∘ θ) s =
      (mfderiv (𝓡 (m + 2)) 𝓘(ℝ, Fin (n + 1) → ℝ) w (θ s)).comp
        (mfderiv (𝓡 (m + 2)) (𝓡 (m + 2)) θ s) :=
    mfderiv_comp s ((hw.contMDiff _).mdifferentiableAt hne) (θ.contMDiff.mdifferentiableAt hne)
  change Injective (mfderiv (𝓡 (m + 2)) 𝓘(ℝ, Fin (n + 1) → ℝ) (w ∘ θ) s)
  rw [h]
  exact (hw.injective_mfderiv _).comp
    ((θ.isLocalDiffeomorph s).mfderivToContinuousLinearEquiv hne).injective

omit [IsManifold 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ V] in
theorem IsSphereImmersion.diffeomorph_comp {w : C(HandleSphere (m + 3), V)}
    (hw : IsSphereImmersion n w)
    (φ : Diffeomorph 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, Fin (n + 1) → ℝ) V V ∞) :
    IsSphereImmersion n ((⟨φ, φ.continuous⟩ : C(V, V)).comp w) := by
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  refine ⟨φ.contMDiff.comp hw.contMDiff, φ.injective.comp hw.injective, fun s => ?_⟩
  have h : mfderiv (𝓡 (m + 2)) 𝓘(ℝ, Fin (n + 1) → ℝ) (φ ∘ w) s =
      (mfderiv 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, Fin (n + 1) → ℝ) φ (w s)).comp
        (mfderiv (𝓡 (m + 2)) 𝓘(ℝ, Fin (n + 1) → ℝ) w s) :=
    mfderiv_comp s (φ.contMDiff.mdifferentiableAt hne) ((hw.contMDiff _).mdifferentiableAt hne)
  change Injective (mfderiv (𝓡 (m + 2)) 𝓘(ℝ, Fin (n + 1) → ℝ) (φ ∘ w) s)
  rw [h]
  exact ((φ.isLocalDiffeomorph (w s)).mfderivToContinuousLinearEquiv hne).injective.comp
    (hw.injective_mfderiv s)

variable [T2Space V] [SecondCountableTopology V]

def IsSphereImmersion.normalData {w : C(HandleSphere (m + 3), V)} (hw : IsSphereImmersion n w)
    (A : Ambient (Fin (n + 1) → ℝ) V) : NormalData n (m + 1) V :=
  ⟨A, w, hw.contMDiff, hw.injective, hw.injective_mfderiv⟩

theorem IsSphereImmersion.normal_congr {w w' : C(HandleSphere (m + 3), V)}
    (hw : IsSphereImmersion n w) (hw' : IsSphereImmersion n w')
    (A : Ambient (Fin (n + 1) → ℝ) V) {s : HandleSphere (m + 3)}
    (h : (w : HandleSphere (m + 3) → V) =ᶠ[𝓝 s] w') :
    (hw.normalData A).normal s = (hw'.normalData A).normal s := by
  have h1 : (hw.normalData A).immersion =ᶠ[𝓝 s] (hw'.normalData A).immersion :=
    h.fun_comp A.e
  have h2 : derivativeMap (𝓡 (m + 1 + 1)) (hw.normalData A).immersion s =
      derivativeMap (𝓡 (m + 1 + 1)) (hw'.normalData A).immersion s := by
    unfold derivativeMap
    rw [h1.mfderiv_eq]
    rfl
  unfold NormalData.normal normalProjection
  rw [h2]
  change A.proj (w s) - _ = A.proj (w' s) - _
  rw [h.self_of_nhds]
  rfl

end Immersion

theorem mem_closure_connectedComponentIn_compl_range {p : ℕ} {E V N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin p)) N] [PreconnectedSpace N] [TopologicalSpace V]
    [ChartedSpace E V] [PreconnectedSpace V] {g : N → V}
    (hg : Manifold.IsSmoothEmbedding (𝓡 p) 𝓘(ℝ, E) ∞ g) (hp : p + 2 ≤ finrank ℝ E)
    (hcl : IsClosed (range g)) {x₀ : V} (h₀ : x₀ ∉ range g) (s : N) :
    g s ∈ closure (connectedComponentIn (range g)ᶜ x₀) := by
  have : LocallyConnectedSpace V := ChartedSpace.locallyConnectedSpace E V
  set C := connectedComponentIn (range g)ᶜ x₀ with hC
  have hCo : IsOpen C := hcl.isOpen_compl.connectedComponentIn
  have hx₀ : x₀ ∈ C := mem_connectedComponentIn h₀
  have hlocal (s : N) : ∃ W : Set V, IsOpen W ∧ g s ∈ W ∧ IsPreconnected (W \ range g) ∧
      W ⊆ closure (W \ range g) := by
    have h := hg.isImmersion.isImmersionAt s
    set d := h.domChart with hd
    set c := h.codChart with hc
    set L := h.equiv with hL
    have : FiniteDimensional ℝ h.complement :=
      FiniteDimensional.of_injective (L.toLinearEquiv.toLinearMap.comp
        (LinearMap.inr ℝ (EuclideanSpace ℝ (Fin p)) h.complement))
        (L.injective.comp LinearMap.inr_injective)
    have hdim : 2 ≤ finrank ℝ h.complement := by
      have h1 := L.toLinearEquiv.finrank_eq
      rw [finrank_prod, finrank_euclideanSpace_fin] at h1
      omega
    set e : EuclideanSpace ℝ (Fin (finrank ℝ h.complement)) ≃L[ℝ] h.complement :=
      ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin])
    have hsd : s ∈ d.source := h.mem_domChart_source
    have hplane (s' : N) (hs' : s' ∈ d.source) : c (g s') = L (d s', 0) ∧ g s' ∈ c.source := by
      have hm : d s' ∈ (d.extend (𝓡 p)).target := by
        have := (d.extend (𝓡 p)).map_source (show s' ∈ (d.extend (𝓡 p)).source by
          rwa [d.extend_source])
        exact this
      have h1 := h.writtenInCharts hm
      have h2 : (d.extend (𝓡 p)).symm (d s') = s' :=
        (d.extend (𝓡 p)).left_inv (by rwa [d.extend_source])
      change c (g ((d.extend (𝓡 p)).symm (d s'))) = L (d s', 0) at h1
      rw [h2] at h1
      exact ⟨h1, h.source_subset_preimage_source hs'⟩
    obtain ⟨O, hOo, hOd⟩ := hg.isEmbedding.isInducing.isOpen_iff.1 d.open_source
    set Φ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin (finrank ℝ h.complement)) → E :=
      fun q => L (q.1, e q.2) with hΦ
    have hΦc : Continuous Φ :=
      L.continuous.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd))
    have hΦi : Injective Φ := fun a b hab => by
      have h1 := Prod.ext_iff.1 (L.injective hab)
      exact Prod.ext h1.1 (e.injective h1.2)
    set T : Set (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin (finrank ℝ h.complement))) :=
      {q | q.1 ∈ d.target} ∩ Φ ⁻¹' (c.target ∩ c.symm ⁻¹' O) with hT
    have hTo : IsOpen T := (d.open_target.preimage continuous_fst).inter
      ((c.isOpen_inter_preimage_symm hOo).preimage hΦc)
    have hgsO : g s ∈ O := by
      have : s ∈ g ⁻¹' O := hOd ▸ hsd
      exact this
    have h0 : Φ (d s, 0) = c (g s) := by
      change L (d s, e 0) = c (g s)
      rw [map_zero, (hplane s hsd).1]
    have h0T : (d s, 0) ∈ T := by
      refine ⟨d.map_source hsd, ?_, ?_⟩
      · rw [h0]
        exact c.map_source (hplane s hsd).2
      · change c.symm (Φ (d s, 0)) ∈ O
        rw [h0, c.left_inv (hplane s hsd).2]
        exact hgsO
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hTo _ h0T
    rw [← ball_prod_same] at hball
    set B := ball (d s) r ×ˢ ball (0 : EuclideanSpace ℝ (Fin (finrank ℝ h.complement))) r with hB
    set ψ : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin (finrank ℝ h.complement)) → V :=
      c.symm ∘ Φ with hψ
    have hψc : ContinuousOn ψ B :=
      c.continuousOn_symm.comp hΦc.continuousOn fun q hq => (hball hq).2.1
    have hW : IsOpen (ψ '' B) := by
      have h1 : IsOpen (Φ '' B) := by
        have h2 : Φ = L ∘ Prod.map id e := rfl
        rw [h2, image_comp]
        exact L.toHomeomorph.isOpenMap _
          ((IsOpenMap.id.prodMap e.toHomeomorph.isOpenMap) _ (isOpen_ball.prod isOpen_ball))
      rw [hψ, image_comp]
      exact c.symm.isOpen_image_of_subset_source h1 (image_subset_iff.2 fun q hq => (hball hq).2.1)
    have hrange (q) (hq : q ∈ B) : ψ q ∈ range g ↔ q.2 = 0 := by
      have hcq : c (ψ q) = Φ q := c.right_inv (hball hq).2.1
      constructor
      · rintro ⟨s', hs'⟩
        have h1 : s' ∈ d.source := by
          rw [← hOd]
          change g s' ∈ O
          rw [hs']
          exact (hball hq).2.2
        have h2 := (hplane s' h1).1
        rw [hs', hcq] at h2
        have h3 := (Prod.ext_iff.1 (L.injective h2)).2
        exact e.injective (h3.trans (map_zero e).symm)
      · intro hq0
        have h1 : q.1 ∈ d.target := (hball hq).1
        refine ⟨d.symm q.1, ?_⟩
        have h2 := hplane _ (d.map_target h1)
        rw [d.right_inv h1] at h2
        have h3 : Φ q = c (g (d.symm q.1)) := by
          change L (q.1, e q.2) = c (g (d.symm q.1))
          rw [hq0, map_zero, h2.1]
        change g (d.symm q.1) = c.symm (Φ q)
        rw [h3, c.left_inv h2.2]
    have hdiff : ψ '' B \ range g = ψ '' (ball (d s) r ×ˢ (ball 0 r \ {0})) := by
      apply Subset.antisymm
      · rintro _ ⟨⟨q, hq, rfl⟩, hn⟩
        exact ⟨q, ⟨hq.1, hq.2, fun h0 => hn ((hrange q hq).2 h0)⟩, rfl⟩
      · rintro _ ⟨q, ⟨hq1, hq2, hq3⟩, rfl⟩
        exact ⟨mem_image_of_mem ψ ⟨hq1, hq2⟩, fun h => hq3 ((hrange q ⟨hq1, hq2⟩).1 h)⟩
    refine ⟨ψ '' B, hW, ⟨(d s, 0), ⟨mem_ball_self hr, mem_ball_self hr⟩, ?_⟩, ?_, ?_⟩
    · change c.symm (Φ (d s, 0)) = g s
      rw [h0, c.left_inv (hplane s hsd).2]
    · rw [hdiff]
      refine IsPreconnected.image ?_ ψ (hψc.mono (prod_mono Subset.rfl sdiff_subset))
      exact (convex_ball _ _).isPreconnected.prod
        (SmoothCobordism.HandleSlide.isPathConnected_ball_diff hdim hr).isConnected.isPreconnected
    · rw [hdiff]
      have h1 : B ⊆ closure (ball (d s) r ×ˢ (ball 0 r \ {0})) := by
        rw [closure_prod_eq]
        refine prod_mono subset_closure fun v hv => ?_
        have : Nontrivial (EuclideanSpace ℝ (Fin (finrank ℝ h.complement))) :=
          nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
        have h2 : Dense ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (finrank ℝ h.complement)))) :=
          dense_compl_singleton 0
        exact h2.open_subset_closure_inter isOpen_ball hv
      rintro _ ⟨q, hq, rfl⟩
      have h2 : ContinuousWithinAt ψ (ball (d s) r ×ˢ (ball 0 r \ {0})) q :=
        (hψc q hq).mono (prod_mono Subset.rfl sdiff_subset)
      exact h2.mem_closure_image (h1 hq)
  set S : Set N := g ⁻¹' closure C with hS
  have hSc : IsClosed S := isClosed_closure.preimage hg.isEmbedding.continuous
  have hstep (s : N) (W : Set V) (hWo : IsOpen W) (hW : IsPreconnected (W \ range g))
      (hWc : W ⊆ closure (W \ range g)) (hs : g s ∈ W) (hsC : g s ∈ closure C) :
      W ⊆ closure C := by
    obtain ⟨y, hyW, hyC⟩ := mem_closure_iff.1 hsC W hWo hs
    have hyn : y ∉ range g := connectedComponentIn_subset _ _ hyC
    have hsub : W \ range g ⊆ C := by
      have h1 := hW.subset_connectedComponentIn (F := (range g)ᶜ) ⟨hyW, hyn⟩ fun z hz => hz.2
      rwa [← connectedComponentIn_eq hyC] at h1
    exact hWc.trans (closure_mono hsub)
  have hSo : IsOpen S := by
    refine isOpen_iff_mem_nhds.2 fun s hs => ?_
    obtain ⟨W, hWo, hsW, hW, hWc⟩ := hlocal s
    have h1 := hstep s W hWo hW hWc hsW hs
    exact mem_of_superset ((hWo.preimage hg.isEmbedding.continuous).mem_nhds hsW)
      fun t ht => h1 ht
  have hSne : S.Nonempty := by
    by_contra hne
    have h1 : closure C ⊆ (range g)ᶜ := by
      rintro y hy ⟨t, rfl⟩
      exact hne ⟨t, hy⟩
    have h2 : closure C ⊆ C :=
      (isPreconnected_connectedComponentIn.subset_closure subset_closure
        Subset.rfl).subset_connectedComponentIn (subset_closure hx₀) h1
    have h3 : IsClopen C := ⟨isClosed_of_closure_subset h2, hCo⟩
    have h4 := h3.eq_univ ⟨x₀, hx₀⟩
    exact connectedComponentIn_subset _ _ (h4 ▸ mem_univ (g s) : g s ∈ C) (mem_range_self s)
  have hSu : S = univ := IsClopen.eq_univ ⟨hSc, hSo⟩ hSne
  exact (hSu ▸ mem_univ s : s ∈ S)

theorem isPreconnected_ball_diff_plane {p q : ℕ} (hq : 2 ≤ q) {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball (0 : SmoothCobordism.SphereSum.Model p q) r \ {z | z.2 = 0}) := by
  set Bx := ball (0 : EuclideanSpace ℝ (Fin p)) r
  set Bt := ball (0 : ℝ) r
  set Bw := ball (0 : EuclideanSpace ℝ (Fin q)) r
  set Pos := Bt ∩ Ioi (0 : ℝ)
  set Neg := Bt ∩ Iio (0 : ℝ)
  have hball : ball (0 : SmoothCobordism.SphereSum.Model p q) r = Bx ×ˢ (Bt ×ˢ Bw) := by
    rw [ball_prod_same, ball_prod_same]
    rfl
  set Z := Bx ×ˢ (Bt ×ˢ (Bw \ {0})) with hZ
  set P := Bx ×ˢ (Pos ×ˢ Bw) with hP
  set N := Bx ×ˢ (Neg ×ˢ Bw) with hN
  have hZc : IsPreconnected Z :=
    (convex_ball _ _).isPreconnected.prod ((convex_ball _ _).isPreconnected.prod
      (SmoothCobordism.HandleSlide.isPathConnected_ball_diff hq hr).isConnected.isPreconnected)
  have hPc : IsPreconnected P :=
    (convex_ball _ _).isPreconnected.prod
      (((convex_ball _ _).inter (convex_Ioi 0)).isPreconnected.prod
        (convex_ball _ _).isPreconnected)
  have hNc : IsPreconnected N :=
    (convex_ball _ _).isPreconnected.prod
      (((convex_ball _ _).inter (convex_Iio 0)).isPreconnected.prod
        (convex_ball _ _).isPreconnected)
  obtain ⟨w, hw, hw0⟩ : ∃ w ∈ Bw, w ≠ 0 := by
    refine ⟨EuclideanSpace.single ⟨0, by omega⟩ (r / 2), ?_, ?_⟩
    · rw [mem_ball_zero_iff, PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
      linarith
    · rw [Ne, ← norm_eq_zero, PiLp.norm_single, Real.norm_of_nonneg (by linarith)]
      exact (by linarith : (0 : ℝ) < r / 2).ne'
  have hpos : r / 2 ∈ Pos := by
    refine ⟨?_, show (0 : ℝ) < r / 2 by linarith⟩
    rw [mem_ball_zero_iff, Real.norm_of_nonneg (by linarith)]
    linarith
  have hneg : -(r / 2) ∈ Neg := by
    refine ⟨?_, show -(r / 2) < (0 : ℝ) by linarith⟩
    rw [mem_ball_zero_iff, norm_neg, Real.norm_of_nonneg (by linarith)]
    linarith
  have hx : (0 : EuclideanSpace ℝ (Fin p)) ∈ Bx := mem_ball_self hr
  have h1 : IsPreconnected (Z ∪ P) :=
    hZc.union (0, r / 2, w) ⟨hx, hpos.1, hw, hw0⟩ ⟨hx, hpos, hw⟩ hPc
  have h2 : IsPreconnected (Z ∪ P ∪ N) :=
    h1.union (0, -(r / 2), w) (Or.inl ⟨hx, hneg.1, hw, hw0⟩) ⟨hx, hneg, hw⟩ hNc
  have h3 : ball (0 : SmoothCobordism.SphereSum.Model p q) r \ {z | z.2 = 0} = Z ∪ P ∪ N := by
    rw [hball]
    apply Subset.antisymm
    · rintro ⟨x, t, v⟩ ⟨⟨hx, ht, hv⟩, h0⟩
      by_cases hv0 : v = 0
      · have ht0 : t ≠ 0 := fun h => h0 (Prod.ext h hv0)
        rcases ht0.lt_or_gt with h | h
        · exact Or.inr ⟨hx, ⟨ht, h⟩, hv⟩
        · exact Or.inl (Or.inr ⟨hx, ⟨ht, h⟩, hv⟩)
      · exact Or.inl (Or.inl ⟨hx, ht, hv, hv0⟩)
    · rintro ⟨x, t, v⟩ ((⟨hx, ht, hv, hv0⟩ | ⟨hx, ⟨ht, h⟩, hv⟩) | ⟨hx, ⟨ht, h⟩, hv⟩)
      · exact ⟨⟨hx, ht, hv⟩, fun h => hv0 (Prod.ext_iff.1 h).2⟩
      · exact ⟨⟨hx, ht, hv⟩, fun h' => (ne_of_gt h) (Prod.ext_iff.1 h').1⟩
      · exact ⟨⟨hx, ht, hv⟩, fun h' => (ne_of_lt h) (Prod.ext_iff.1 h').1⟩
  rw [h3]
  exact h2

end Novikov.HomotopySphere.EvenSurgery
