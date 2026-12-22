module

public import Novikov.HomotopySphere.Framed.Parallelizable.TubeEmbedding
public import Novikov.HomotopySphere.Framed.Parallelizable.NullHomotopic
public import Novikov.HomotopySphere.Framed.Parallelizable.Orient
public import Novikov.HomotopySphere.Framed.Cobordant.Tube
public import Novikov.HomotopySphere.Framed.Transversality

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module Bundle
open scoped Manifold ContDiff unitInterval Topology.Homotopy RealInnerProductSpace

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization)

namespace Framed

section Local

variable {n : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (ManifoldHalfSpace (n + 1)) X]
  [IsManifold (manifoldModel (n + 1)) ∞ X] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace ℝ F]

variable (n) in
structure LocalCoordinates (j : X → F) (z : X) where
  ψ : F → (Fin (n + 1) → ℝ)
  H : (Fin (n + 1) → ℝ) → F
  O : Set F
  P : Set (Fin (n + 1) → ℝ)
  isOpen_O : IsOpen O
  isOpen_P : IsOpen P
  contDiffOn_ψ : ContDiffOn ℝ ∞ ψ O
  contDiffOn_H : ContDiffOn ℝ ∞ H P
  mem_O : ∀ y ∈ (chartAt (ManifoldHalfSpace (n + 1)) z).source, j y ∈ O
  mem_P : ∀ y ∈ (chartAt (ManifoldHalfSpace (n + 1)) z).source,
    extChartAt (manifoldModel (n + 1)) z y ∈ P
  ψ_eq : ∀ y ∈ (chartAt (ManifoldHalfSpace (n + 1)) z).source,
    ψ (j y) = extChartAt (manifoldModel (n + 1)) z y
  H_eq : ∀ y ∈ (chartAt (ManifoldHalfSpace (n + 1)) z).source,
    H (extChartAt (manifoldModel (n + 1)) z y) = j y

variable {j : X → F}

omit [IsManifold (manifoldModel (n + 1)) ∞ X] in
theorem contMDiff_of_localCoordinates (h : ∀ z : X, Nonempty (LocalCoordinates n j z)) :
    ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, F) ∞ j := by
  intro z
  obtain ⟨c⟩ := h z
  have hz := mem_chart_source (ManifoldHalfSpace (n + 1)) z
  have h1 : ContMDiffAt 𝓘(ℝ, Fin (n + 1) → ℝ) 𝓘(ℝ, F) ∞ c.H
      (extChartAt (manifoldModel (n + 1)) z z) :=
    (c.contDiffOn_H.contDiffAt (c.isOpen_P.mem_nhds (c.mem_P z hz))).contMDiffAt
  refine (h1.comp z contMDiffAt_extChartAt).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (ManifoldHalfSpace (n + 1)) z).open_source.mem_nhds hz] with y hy
  exact (c.H_eq y hy).symm

theorem injective_mfderiv_of_localCoordinates (h : ∀ z : X, Nonempty (LocalCoordinates n j z))
    (z : X) (v : TangentSpace (manifoldModel (n + 1)) z)
    (hv : mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, F) j z v = 0) : v = 0 := by
  obtain ⟨c⟩ := h z
  have hz := mem_chart_source (ManifoldHalfSpace (n + 1)) z
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hψ : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, Fin (n + 1) → ℝ) c.ψ (j z) :=
    ((c.contDiffOn_ψ.contDiffAt (c.isOpen_O.mem_nhds (c.mem_O z hz))).contMDiffAt
      (n := ∞)).mdifferentiableAt h1
  have hj := (contMDiff_of_localCoordinates h z).mdifferentiableAt h1
  have heq : c.ψ ∘ j =ᶠ[𝓝 z] extChartAt (manifoldModel (n + 1)) z := by
    filter_upwards [(chartAt (ManifoldHalfSpace (n + 1)) z).open_source.mem_nhds hz] with y hy
    exact c.ψ_eq y hy
  have hc := mfderiv_comp (I' := 𝓘(ℝ, F)) z hψ hj
  rw [heq.mfderiv_eq] at hc
  have hi : (mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, Fin (n + 1) → ℝ)
      (extChartAt (manifoldModel (n + 1)) z) z).IsInvertible :=
    isInvertible_mfderiv_extChartAt (mem_extChartAt_source z)
  refine hi.injective ?_
  have h2 := DFunLike.congr_fun hc v
  change _ = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, Fin (n + 1) → ℝ) c.ψ (j z)
    (mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, F) j z v) at h2
  rw [hv, map_zero] at h2
  rw [map_zero]
  exact h2

theorem isSmoothEmbedding_of_boundary [T2Space X] {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold (closedModel n) ∞ M] [CompactSpace M]
    (h : ∀ z : X, Nonempty (LocalCoordinates n j z)) {β : M → X} (hβ : Continuous β)
    (hinj : Injective β) (hbd : ∀ x, β x ∈ (manifoldModel (n + 1)).boundary X)
    (hjβ : ContMDiff (closedModel n) 𝓘(ℝ, F) ∞ (j ∘ β))
    (hjd : ∀ x (v : TangentSpace (closedModel n) x),
      mfderiv (closedModel n) 𝓘(ℝ, F) (j ∘ β) x v = 0 → v = 0) :
    Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ β := by
  refine ⟨?_, (hβ.isClosedEmbedding hinj).isEmbedding⟩
  refine Manifold.IsImmersionOfComplement.isImmersion (F := ℝ) fun x₀ => ?_
  set q := β x₀ with hq
  obtain ⟨c⟩ := h q
  set e := chartAt (ManifoldHalfSpace (n + 1)) q with he
  set G : M → (Fin n → ℝ) := fun x => Fin.tail (c.ψ ((j ∘ β) x)) with hG
  set U : Set M := β ⁻¹' e.source with hU
  have hUo : IsOpen U := e.open_source.preimage hβ
  have hx₀ : x₀ ∈ U := mem_chart_source (ManifoldHalfSpace (n + 1)) q
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have h0 : ∀ x ∈ U, extChartAt (manifoldModel (n + 1)) q (β x) 0 = 0 := by
    intro x hx
    have hn : extChartAt (manifoldModel (n + 1)) q (β x) 0 ≥ 0 :=
      (e (β x)).2 0 (Fin.val_zero _)
    refine le_antisymm (not_lt.mp fun hpos => ?_) hn
    have hint : β x ∈ (manifoldModel (n + 1)).interior X := by
      refine ((manifoldModel (n + 1)).isInteriorPoint_iff_of_mem_atlas h1
        (chart_mem_atlas _ q) hx).2 ?_
      rw [mem_interior_iff_mem_nhds]
      have hopen : IsOpen {w : Fin (n + 1) → ℝ | 0 < w 0 ∧
          (manifoldModel (n + 1)).symm w ∈ e.target} :=
        (isOpen_lt continuous_const (continuous_apply 0)).inter
          (e.open_target.preimage (manifoldModel (n + 1)).continuous_symm)
      have hval : (manifoldModel (n + 1)).symm (e.extend (manifoldModel (n + 1)) (β x)) =
          e (β x) := (manifoldModel (n + 1)).left_inv _
      refine mem_of_superset (hopen.mem_nhds ⟨hpos, ?_⟩) fun w hw => ?_
      · rw [hval]
        exact e.map_source hx
      · rw [OpenPartialHomeomorph.extend_target]
        refine ⟨hw.2, ?_⟩
        have hr : ∀ i : Fin (n + 1), i.val = 0 → 0 ≤ w i := fun i hi => by
          obtain rfl : i = 0 := Fin.ext hi
          exact hw.1.le
        exact ⟨⟨w, hr⟩, rfl⟩
    exact ((manifoldModel (n + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 hint (hbd x)
  have hcons : ∀ x ∈ U, extChartAt (manifoldModel (n + 1)) q (β x) = Fin.cons 0 (G x) := by
    intro x hx
    have h2 : c.ψ ((j ∘ β) x) = extChartAt (manifoldModel (n + 1)) q (β x) := c.ψ_eq _ hx
    rw [hG]
    dsimp only
    rw [h2]
    exact (Fin.cons_self_tail _).symm.trans (congrArg₂ Fin.cons (h0 x hx) rfl)
  have hGs : ContMDiffOn (closedModel n) 𝓘(ℝ, Fin n → ℝ) ∞ G U := by
    have h2 : ContMDiffOn (closedModel n) 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ (c.ψ ∘ (j ∘ β)) U :=
      (contMDiffOn_iff_contDiffOn.mpr c.contDiffOn_ψ).comp hjβ.contMDiffOn fun x hx =>
        c.mem_O _ hx
    have h3 : ContDiff ℝ ∞ fun w : Fin (n + 1) → ℝ => (Fin.tail w : Fin n → ℝ) :=
      contDiff_pi.2 fun i => contDiff_apply ℝ (fun _ : Fin (n + 1) => ℝ) i.succ
    exact h3.contMDiff.comp_contMDiffOn h2
  have hinsert : ContDiff ℝ ∞ fun u : Fin n → ℝ => (Fin.cons 0 u : Fin (n + 1) → ℝ) := by
    refine contDiff_pi.2 fun i => ?_
    refine Fin.cases ?_ (fun k => ?_) i
    · simpa using contDiff_const
    · simpa using contDiff_apply ℝ (fun _ : Fin n => ℝ) k
  have hGd : ∀ x ∈ U, Bijective (mfderiv (closedModel n) 𝓘(ℝ, Fin n → ℝ) G x) := by
    intro x hx
    have hGa : MDifferentiableAt (closedModel n) 𝓘(ℝ, Fin n → ℝ) G x :=
      (hGs.contMDiffAt (hUo.mem_nhds hx)).mdifferentiableAt h1
    set K : (Fin n → ℝ) → F := fun u => c.H (Fin.cons 0 u) with hK
    have hKd : DifferentiableAt ℝ K (G x) := by
      refine ((c.contDiffOn_H.contDiffAt (c.isOpen_P.mem_nhds ?_)).differentiableAt h1).comp
        (G x) ((hinsert.differentiable h1) (G x))
      rw [← hcons x hx]
      exact c.mem_P _ hx
    have heq : j ∘ β =ᶠ[𝓝 x] K ∘ G := by
      filter_upwards [hUo.mem_nhds hx] with y hy
      change j (β y) = c.H (Fin.cons 0 (G y))
      rw [← hcons y hy, c.H_eq _ hy]
    have hc := mfderiv_comp (I' := 𝓘(ℝ, Fin n → ℝ)) x hKd.mdifferentiableAt hGa
    have hi : Injective (show (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) from
        mfderiv (closedModel n) 𝓘(ℝ, Fin n → ℝ) G x) := by
      refine (injective_iff_map_eq_zero _).mpr fun v hv => hjd x v ?_
      refine (DFunLike.congr_fun heq.mfderiv_eq v).trans ((DFunLike.congr_fun hc v).trans ?_)
      change mfderiv 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, F) K (G x)
        (mfderiv (closedModel n) 𝓘(ℝ, Fin n → ℝ) G x v) = 0
      rw [show mfderiv (closedModel n) 𝓘(ℝ, Fin n → ℝ) G x v = 0 from hv]
      exact map_zero _
    exact ⟨hi, (LinearMap.injective_iff_surjective
      (f := (show (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) from
        mfderiv (closedModel n) 𝓘(ℝ, Fin n → ℝ) G x).toLinearMap)).mp hi⟩
  obtain ⟨Φ, hΦ, hΦU, hΦG⟩ := exists_partialDiffeomorph_of_bijective_mfderiv (closedModel n)
    hUo hGs x₀ hx₀ (hGd x₀ hx₀)
  set d : OpenPartialHomeomorph M (Fin n → ℝ) := Φ.toOpenPartialHomeomorph with hd
  have hdm : d ∈ IsManifold.maximalAtlas (closedModel n) ∞ M :=
    OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn d Φ.contMDiffOn_toFun
      Φ.symm.contMDiffOn
  have hem : e ∈ IsManifold.maximalAtlas (manifoldModel (n + 1)) ∞ X :=
    IsManifold.chart_mem_maximalAtlas q
  set E : ((Fin n → ℝ) × ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
    (ContinuousLinearEquiv.prodComm ℝ (Fin n → ℝ) ℝ).trans
      (Fin.consEquivL ℝ fun _ : Fin (n + 1) => ℝ) with hE
  refine Manifold.IsImmersionAtOfComplement.mk_of_continuousAt hβ.continuousAt E d e hΦ hx₀ hdm
    hem fun w hw => ?_
  have hwt : w ∈ d.target := by simpa using hw
  have hxs : d.symm w ∈ d.source := d.map_target hwt
  have hxU : d.symm w ∈ U := hΦU hxs
  have hGw : G (d.symm w) = w := (hΦG hxs).trans (d.right_inv hwt)
  change extChartAt (manifoldModel (n + 1)) q (β (d.symm w)) = Fin.cons 0 w
  rw [hcons _ hxU, hGw]

end Local

theorem hasFrame_prod_prod_euclidean {X F : Type*} [TopologicalSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] {n k : ℕ} (hk : 1 ≤ k)
    (hF : finrank ℝ F = n + 1 + k) {Q : X → F →L[ℝ] F}
    (h : HasFrame F fun x => (Q x).prodMap (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k)))) :
    HasFrame (EuclideanSpace ℝ (Fin (n + 2 + (k - 1)))) fun x =>
      ((Q x).prodMap (ContinuousLinearMap.id ℝ ℝ)).prodMap
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (k - 1)))) := by
  have e1 : EuclideanSpace ℝ (Fin k) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin (k - 1)) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_euclideanSpace_fin, finrank_prod, finrank_self, finrank_euclideanSpace_fin]
      omega)
  have e3 : EuclideanSpace ℝ (Fin (n + 2 + (k - 1))) ≃L[ℝ] F :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [finrank_euclideanSpace_fin, hF]
      omega)
  exact HasFrame.conj (((ContinuousLinearEquiv.refl ℝ F).prodCongr e1).trans
    (ContinuousLinearEquiv.prodAssoc ℝ F ℝ (EuclideanSpace ℝ (Fin (k - 1)))).symm) e3
    (fun _ _ => rfl) h

section Parallel

variable {n k : ℕ} {X : Type*} [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
  [CompactSpace X] [ChartedSpace (ManifoldHalfSpace (n + 1)) X]
  [IsManifold (manifoldModel (n + 1)) ∞ X] {F : Type*} [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

theorem exists_tangentTrivialization [ConnectedSpace X] (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hF : finrank ℝ F = n + 1 + k) {j : X → F}
    (hj : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, F) ∞ j)
    (hji : ∀ x (v : TangentSpace (manifoldModel (n + 1)) x),
      mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, F) j x v = 0 → v = 0)
    (g : F → EuclideanSpace ℝ (Fin k)) (hg0 : ∀ y, g (j y) = 0)
    (hg : ∀ y, ContDiffAt ℝ ∞ g (j y)) (hgs : ∀ y, Surjective (fderiv ℝ g (j y)))
    {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
    [ChartedSpace (Fin n → ℝ) M] [IsManifold (closedModel n) ∞ M] {β : M → X}
    (hβ : Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ β)
    (hr : range β = (manifoldModel (n + 1)).boundary X) :
    ∃ Φ : TangentBundle (manifoldModel (n + 1)) X ≃ₜ X × (Fin (n + 1) → ℝ),
      (∀ v, (Φ v).1 = v.proj) ∧ ∀ x : X, IsLinearMap ℝ fun v : Fin (n + 1) → ℝ => (Φ ⟨x, v⟩).2 := by
  have : CompleteSpace F := FiniteDimensional.complete ℝ F
  set J := manifoldModel (n + 1) with hJ
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set P := normalProjection J j with hP
  set Q : X → F →L[ℝ] F := fun x => ContinuousLinearMap.id ℝ F - P x with hQ
  have hPc : Continuous P := continuous_normalProjection J hj hji
  have hQc : Continuous Q := continuous_const.sub hPc
  have hPi : ∀ x, P x * P x = P x := normalProjection_idem J hji
  have hPP : ∀ x v, P x (P x v) = P x v := fun x v => DFunLike.congr_fun (hPi x) v
  have hQv : ∀ x v, Q x v = v - P x v := fun _ _ => rfl
  have hPQ : ∀ x v, P x (Q x v) = 0 := fun x v => by rw [hQv, map_sub, hPP, sub_self]
  have hQQ : ∀ x v, Q x (Q x v) = Q x v := fun x v => by rw [hQv x (Q x v), hPQ, sub_zero]
  have hQi : ∀ x, Q x * Q x = Q x := fun x => ContinuousLinearMap.ext (hQQ x)
  set dj : X → (Fin (n + 1) → ℝ) →L[ℝ] F := fun x => mfderiv J 𝓘(ℝ, F) j x with hdj
  have hQdj : ∀ x v, Q x (dj x v) = dj x v := fun x v => by
    rw [hQv, show P x (dj x v) = 0 from normalProjection_mfderiv J hji x v, sub_zero]
  have hdjQ : ∀ x w, dj x (tangentPart J j x w) = Q x w := fun x w =>
    mfderiv_tangentPart J x w
  set dg : X → F →L[ℝ] EuclideanSpace ℝ (Fin k) := fun x => fderiv ℝ g (j x) with hdg
  have hdgc : Continuous dg := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    exact ((hg x).fderiv_right (m := 0) (mod_cast le_top)).continuousAt.comp hj.continuous.continuousAt
  set A : X → EuclideanSpace ℝ (Fin k) →L[ℝ] F := fun x =>
    ContinuousLinearMap.adjoint (dg x) with hA
  have hAc : Continuous A := ContinuousLinearMap.adjoint.continuous.comp hdgc
  have hAinj : ∀ x, Injective (A x) := by
    intro x
    refine (injective_iff_map_eq_zero _).mpr fun s hs => ?_
    obtain ⟨v, hv⟩ := hgs x s
    have h2 : ⟪s, s⟫ = 0 :=
      calc ⟪s, s⟫ = ⟪s, dg x v⟫ := by rw [hv]
        _ = ⟪ContinuousLinearMap.adjoint (dg x) s, v⟫ :=
          (ContinuousLinearMap.adjoint_inner_left (dg x) v s).symm
        _ = 0 := by rw [show ContinuousLinearMap.adjoint (dg x) s = 0 from hs, inner_zero_left]
    exact inner_self_eq_zero.mp h2
  have hgdj : ∀ x v, dg x (dj x v) = 0 := by
    intro x v
    have h2 : g ∘ j = fun _ => (0 : EuclideanSpace ℝ (Fin k)) := funext hg0
    have h3 := mfderiv_comp (I' := 𝓘(ℝ, F)) x (g := g) (f := j)
      (((hg x).contMDiffAt).mdifferentiableAt h1) ((hj x).mdifferentiableAt h1)
    rw [h2, mfderiv_const, mfderiv_eq_fderiv] at h3
    exact (DFunLike.congr_fun h3 v).symm
  have hPrange : ∀ x, range (A x) = range (P x) := by
    intro x
    have hr1 : LinearMap.range (dj x).toLinearMap = LinearMap.ker (dg x).toLinearMap := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rintro _ ⟨v, rfl⟩
        exact hgdj x v
      · have hi : Injective (dj x).toLinearMap :=
          (injective_iff_map_eq_zero _).mpr fun v hv => hji x v hv
        have h2 := (dg x).toLinearMap.finrank_range_add_finrank_ker
        rw [LinearMap.range_eq_top.mpr (show Surjective (dg x).toLinearMap from hgs x),
          finrank_top, finrank_euclideanSpace_fin, hF] at h2
        rw [LinearMap.finrank_range_of_inj hi, finrank_fin_fun]
        omega
    have hPx : P x = (LinearMap.range (dj x).toLinearMap)ᗮ.starProjection := by
      have hr2 : LinearMap.range (derivativeMap J j x).toLinearMap =
          LinearMap.range (dj x).toLinearMap := by
        apply le_antisymm
        · rintro _ ⟨a, rfl⟩
          exact ⟨coordinates (Fin (n + 1) → ℝ) a, rfl⟩
        · rintro _ ⟨v, rfl⟩
          exact ⟨(coordinates (Fin (n + 1) → ℝ)).symm v,
            congrArg (dj x) ((coordinates (Fin (n + 1) → ℝ)).apply_symm_apply v)⟩
      have hr2' : (LinearMap.range (derivativeMap J j x).toLinearMap).starProjection =
          (LinearMap.range (dj x).toLinearMap).starProjection := by
        simp only [hr2]
      rw [Submodule.starProjection_orthogonal, ← hr2',
        starProjection_range_eq (injective_derivativeMap J hji x)]
      rfl
    have hr3 : LinearMap.range (A x).toLinearMap = (LinearMap.range (dj x).toLinearMap)ᗮ := by
      rw [hr1, ContinuousLinearMap.orthogonal_ker]
      exact (IsClosed.submodule_topologicalClosure_eq
        (Submodule.closed_of_finiteDimensional _)).symm
    have hr4 : LinearMap.range (P x).toLinearMap = (LinearMap.range (dj x).toLinearMap)ᗮ := by
      rw [hPx]
      exact Submodule.range_starProjection _
    exact congrArg (fun S : Submodule ℝ F => (S : Set F)) (hr3.trans hr4.symm)
  set LA : X → F →L[ℝ] EuclideanSpace ℝ (Fin k) := fun x => leftInverseMap (A x) with hLA
  have hLAc : Continuous LA := by
    rw [← continuousOn_univ]
    exact continuousOn_leftInverseMap hAc.continuousOn fun x _ => hAinj x
  have hPA : ∀ x s, P x (A x s) = A x s := by
    intro x s
    have h2 : A x s ∈ range (P x) := hPrange x ▸ mem_range_self s
    obtain ⟨w, hw⟩ := h2
    rw [← hw, hPP]
  have hALP : ∀ x w, A x (LA x (P x w)) = P x w := by
    intro x w
    have h2 : P x w ∈ range (A x) := (hPrange x).symm ▸ mem_range_self w
    obtain ⟨s, hs⟩ := h2
    rw [← hs, hLA]
    dsimp only
    rw [leftInverseMap_apply_self (hAinj x)]
  set B : X → F →L[ℝ] F × EuclideanSpace ℝ (Fin k) := fun x =>
    (Q x).prod ((LA x).comp (P x)) with hB
  have hfr : HasFrame F fun x => (Q x).prodMap
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))) := by
    refine ⟨B, ?_, fun x => ?_, fun x => ?_⟩
    · exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp
        (hQc.prodMk (hLAc.clm_comp hPc))
    · refine (injective_iff_map_eq_zero (B x)).mpr fun w hw => ?_
      obtain ⟨h2, h3⟩ := Prod.mk.inj hw
      change Q x w = 0 at h2
      change LA x (P x w) = 0 at h3
      have h4 := hALP x w
      rw [h3, map_zero] at h4
      rw [hQv, ← h4, sub_zero] at h2
      exact h2
    · apply Subset.antisymm
      · rintro _ ⟨w, rfl⟩
        exact ⟨((B x w).1, (B x w).2), Prod.ext (hQQ x w) rfl⟩
      · rintro _ ⟨⟨u, s⟩, rfl⟩
        refine ⟨Q x u + A x s, Prod.ext ?_ ?_⟩
        · change Q x (Q x u + A x s) = Q x u
          rw [map_add, hQQ, hQv x (A x s), hPA, sub_self, add_zero]
        · change LA x (P x (Q x u + A x s)) = s
          rw [map_add, hPQ, zero_add, hPA]
          exact leftInverseMap_apply_self (hAinj x) s
  set Q1 : X → (F × ℝ) →L[ℝ] (F × ℝ) := fun x =>
    (Q x).prodMap (ContinuousLinearMap.id ℝ ℝ) with hQ1
  have hQ1i : ∀ x, Q1 x * Q1 x = Q1 x := fun x =>
    ContinuousLinearMap.ext fun v => Prod.ext (hQQ x v.1) rfl
  have hfr1 : HasFrame (EuclideanSpace ℝ (Fin (n + 2))) Q1 := by
    refine hasFrame_of_hasFrame_prod_euclidean J (k := n + 2) (by rw [finrank_fin_fun]; omega)
      (k - 1) Q1 hQ1i ?_
    exact hasFrame_prod_prod_euclidean hk hF hfr
  have hbd : (manifoldModel (n + 1)).boundary X = range β := hr.symm
  have hfr2 : HasFrame (EuclideanSpace ℝ (Fin (n + 1))) Q := by
    refine hasFrame_of_hasFrame_prod_of_nullhomotopic (k := n + 1) hQi (fun u hu => ?_) hfr1
    exact exists_homotopy_const_of_boundary hn hβ hr u hu
  obtain ⟨C, hC⟩ := hfr2
  set T : (Fin (n + 1) → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm with hT
  set LC : X → F →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) := fun x => leftInverseMap (C x) with hLC
  have hLCc : Continuous LC := by
    rw [← continuousOn_univ]
    exact continuousOn_leftInverseMap hC.continuous.continuousOn fun x _ => hC.injective x
  have hCLC : ∀ x v, C x (LC x (dj x v)) = dj x v := by
    intro x v
    have h2 : dj x v ∈ range (C x) := by
      rw [hC.range_eq x]
      exact ⟨dj x v, hQdj x v⟩
    obtain ⟨s, hs⟩ := h2
    rw [← hs, hLC]
    dsimp only
    rw [leftInverseMap_apply_self (hC.injective x)]
  have hQC : ∀ x s, Q x (C x s) = C x s := by
    intro x s
    have h2 : C x s ∈ range (Q x) := hC.range_eq x ▸ mem_range_self s
    obtain ⟨w, hw⟩ := h2
    rw [← hw, hQQ]
  set fw : TangentBundle J X → X × (Fin (n + 1) → ℝ) := fun v =>
    (v.proj, T.symm (LC v.proj (dj v.proj v.2))) with hfw
  set bw : X × (Fin (n + 1) → ℝ) → TangentBundle J X := fun p =>
    ⟨p.1, tangentPart J j p.1 (C p.1 (T p.2))⟩ with hbw
  have hleft : ∀ v, bw (fw v) = v := by
    rintro ⟨x, v⟩
    have h2 : tangentPart J j x (C x (T (T.symm (LC x (dj x v))))) = v := by
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact (congrArg (fun w => tangentPart J j x w) (hCLC x v)).trans (tangentPart_mfderiv J hji x v)
    exact congrArg (fun w : Fin (n + 1) → ℝ => (⟨x, w⟩ : TangentBundle J X)) h2
  have hright : ∀ p, fw (bw p) = p := by
    rintro ⟨x, s⟩
    refine Prod.ext rfl ?_
    change T.symm (LC x (dj x (tangentPart J j x (C x (T s))))) = s
    rw [hdjQ, hQC, hLC]
    dsimp only
    rw [leftInverseMap_apply_self (hC.injective x), ContinuousLinearEquiv.symm_apply_apply]
  have hfwc : Continuous fw := by
    have hpr : Continuous fun v : TangentBundle J X => v.proj :=
      FiberBundle.continuous_proj (Fin (n + 1) → ℝ) (TangentSpace J)
    have htm : Continuous fun v : TangentBundle J X => dj v.proj v.2 := by
      have h2 := hj.continuous_tangentMap (mod_cast le_top)
      exact continuous_snd.comp
        ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, F)).continuous.comp h2)
    exact hpr.prodMk (T.symm.continuous.comp ((hLCc.comp hpr).clm_apply htm))
  have hbwc : Continuous bw :=
    (continuous_tangentPart J hj hji).comp
      (continuous_fst.prodMk ((hC.continuous.comp continuous_fst).clm_apply
        (T.continuous.comp continuous_snd)))
  refine ⟨⟨⟨fw, bw, hleft, hright⟩, hfwc, hbwc⟩, fun _ => rfl, fun x => ?_⟩
  exact ((T.symm : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] (Fin (n + 1) → ℝ)).comp
    ((LC x).comp (dj x))).toLinearMap.isLinear

end Parallel

end Framed

section Lift

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H}

@[implicit_reducible]
def uliftCharts (X : Type) [TopologicalSpace X] [ChartedSpace H X] :
    ChartedSpace H (ULift.{u} X) :=
  let h : X ≃ₜ ULift.{u} X := Homeomorph.ulift.symm
  { atlas := (fun c : OpenPartialHomeomorph X H => h.symm.transOpenPartialHomeomorph c) '' atlas H X
    chartAt := fun y => h.symm.transOpenPartialHomeomorph (chartAt H y.down)
    mem_chart_source := fun y => mem_chart_source H y.down
    chart_mem_atlas := fun y => mem_image_of_mem _ (chart_mem_atlas H y.down) }

theorem isManifold_uliftCharts (X : Type) [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold J ∞ X] :
    letI := uliftCharts.{u} (H := H) X
    IsManifold J ∞ (ULift.{u} X) := by
  let := uliftCharts.{u} (H := H) X
  have : HasGroupoid (ULift.{u} X) (contDiffGroupoid ∞ J) := ⟨by
    rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    refine (contDiffGroupoid ∞ J).mem_of_eqOnSource (HasGroupoid.compatible hc hc')
      ⟨?_, fun x _ => ?_⟩
    · ext x
      simp
    · simp⟩
  exact IsManifold.mk' _ _ _

end Lift

theorem exists_boundingLevel {n k : ℕ} (hn : 1 ≤ n) (hkn : n < k)
    (M : OrientedHomotopySphere.{u} n) (S : FramedEmbedding M k)
    (hcls : haveI : NeZero (n + k) := ⟨by omega⟩
      S.datum.cls = Quotient.mk _ GenLoop.const) :
    ∃ (R : Framed.RegularLevel (n + k + 1) n k)
      (V : CompactManifold.{u} (manifoldModel (n + 1)))
      (β : BoundaryParametrization M.toCompactManifold V) (e : V ≃ₜ R.Carrier),
      IsParallelizable V ∧ (∀ x, (e (β x)).1 = Fin.cons 0 (S.cubeTube (x, 0))) ∧
        R.height = (fun p => p 0) ∧ ∃ ε > (0 : ℝ),
          (∀ q ∈ R.dom, q 0 ≤ 1 / 10 → R.map q = Framed.ballChart (ε⁻¹ • S.datum.map (Fin.tail q))) ∧
            ConnectedSpace R.Carrier ∧
              ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, Fin (n + k + 1) → ℝ) ∞
                (fun y : V => (e y).1) ∧
              ∀ y : V, Injective (mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, Fin (n + k + 1) → ℝ)
                (fun y : V => (e y).1) y) := by
  have : NeZero (n + k) := ⟨by omega⟩
  have : Nonempty (Fin (n + k)) := ⟨⟨0, by omega⟩⟩
  have hk1 : 1 ≤ k := by omega
  have := M.pathConnectedSpace hn
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hcube : ∀ x : M.space, ∀ v : Fin k → ℝ,
      S.datum.map (S.cubeTube (x, v)) = v := fun x v => S.datum_map_cubeTube (x, v)
  have hcs : ∀ x : M.space, ContDiff ℝ ∞ fun v : Fin k → ℝ => S.cubeTube (x, v) := by
    intro x
    have h2 : ContMDiff 𝓘(ℝ, Fin k → ℝ) 𝓘(ℝ, Fin (n + k) → ℝ) ∞
        fun v : Fin k → ℝ => S.cubeTube (x, v) :=
      S.contMDiff_cubeTube.comp (contMDiff_const.prodMk contMDiff_id)
    exact h2.contDiff
  have hsurj : ∀ y ∈ S.datum.zeros, Surjective (fderiv ℝ S.datum.map y) := by
    intro y hy
    rw [S.datum_zeros] at hy
    obtain ⟨x, rfl⟩ := hy
    have hd : DifferentiableAt ℝ S.datum.map (S.cubeTube (x, 0)) :=
      (S.contDiffOn_datum_map.contDiffAt (S.datum.isOpen_dom.mem_nhds
        (mem_range_self _))).differentiableAt h1
    have e : S.datum.map ∘ (fun v : Fin k → ℝ => S.cubeTube (x, v)) = id := funext (hcube x)
    have hc := fderiv_comp (0 : Fin k → ℝ) hd (((hcs x).differentiable h1) 0)
    rw [e, fderiv_id] at hc
    intro v
    exact ⟨fderiv ℝ (fun v : Fin k → ℝ => S.cubeTube (x, v)) 0 v,
      (DFunLike.congr_fun hc v).symm⟩
  obtain ⟨R, hRh, hR, ε, ε0, hcollar⟩ := Framed.exists_regularLevel_of_cls_eq_one S.datum
    S.contDiffOn_datum_map hsurj hcls
  set ι₀ : M.space → (Fin (n + k + 1) → ℝ) := fun x => Fin.cons 0 (S.cubeTube (x, 0)) with hι₀
  have hmem : ∀ x, ι₀ x ∈ R.dom ∧ R.map (ι₀ x) = 0 ∧ ι₀ x 0 = 0 := by
    intro x
    refine (hR _).2 ⟨Fin.cons_zero _ _, ?_⟩
    rw [hι₀]
    dsimp only
    rw [Fin.tail_cons, S.datum_zeros]
    exact mem_range_self x
  have hmemc : ∀ x, ι₀ x ∈ R.carrierSet := fun x =>
    ⟨(hmem x).1, (hmem x).2.1, by rw [hRh]; exact (hmem x).2.2.ge⟩
  set ι : M.space → R.Carrier := fun x => ⟨ι₀ x, hmemc x⟩ with hι
  have hcubec : Continuous fun x : M.space => S.cubeTube (x, 0) :=
    S.isOpenEmbedding_cubeTube.continuous.comp (continuous_id.prodMk continuous_const)
  have hιc : Continuous ι := by
    refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
    refine Fin.cases ?_ (fun a => ?_) i
    · simp only [hι₀, Fin.cons_zero]
      exact continuous_const
    · simp only [hι₀, Fin.cons_succ]
      exact (continuous_apply a).comp hcubec
  obtain ⟨x₀⟩ : Nonempty M.space := PathConnectedSpace.nonempty
  have : LocallyConnectedSpace (ManifoldHalfSpace (n + 1)) := by
    have hc : Convex ℝ {v : Fin (n + 1) → ℝ | ∀ i : Fin (n + 1), i.val = 0 → 0 ≤ v i} := by
      intro a ha b hb s t hs ht _ i hi
      exact add_nonneg (mul_nonneg hs (ha i hi)) (mul_nonneg ht (hb i hi))
    have := hc.locallyPathConnectedSpace
    exact inferInstanceAs (LocallyConnectedSpace
      {v : Fin (n + 1) → ℝ | ∀ i : Fin (n + 1), i.val = 0 → 0 ≤ v i})
  have : LocallyConnectedSpace R.Carrier :=
    ChartedSpace.locallyConnectedSpace (ManifoldHalfSpace (n + 1)) R.Carrier
  set C : Set R.Carrier := connectedComponent (ι x₀) with hC
  have hCo : IsOpen C := isOpen_connectedComponent
  have hCc : IsCompact C := isClosed_connectedComponent.isCompact
  have hιC : ∀ x, ι x ∈ C := fun x =>
    (isPreconnected_range hιc).subset_connectedComponent ⟨x₀, rfl⟩ ⟨x, rfl⟩
  set D : Set (Fin (n + k + 1) → ℝ) := Subtype.val '' Cᶜ with hD
  have hDc : IsClosed D :=
    (hCo.isClosed_compl.isCompact.image continuous_subtype_val).isClosed
  have hcarrier : {p | p ∈ R.dom \ D ∧ R.map p = 0 ∧ 0 ≤ R.height p} = Subtype.val '' C := by
    ext p
    constructor
    · rintro ⟨⟨hd, hnD⟩, h0, hh⟩
      refine ⟨⟨p, hd, h0, hh⟩, by_contra fun hc => hnD ⟨_, hc, rfl⟩, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      refine ⟨⟨q.2.1, ?_⟩, q.2.2⟩
      rintro ⟨q', hq', e⟩
      exact hq' (Subtype.ext e ▸ hq)
  set R' : Framed.RegularLevel (n + k + 1) n k :=
    { dom := R.dom \ D
      isOpen_dom := R.isOpen_dom.sdiff hDc
      map := R.map
      height := R.height
      contDiffOn_map := R.contDiffOn_map.mono sdiff_subset
      contDiffOn_height := R.contDiffOn_height.mono sdiff_subset
      dim_eq := R.dim_eq
      isCompact := by
        rw [hcarrier]
        exact hCc.image continuous_subtype_val
      surjective_fderiv := fun p hp => R.surjective_fderiv p hp.1
      surjective_boundary := fun p hp => R.surjective_boundary p hp.1 } with hR'
  have hR'c : R'.carrierSet = Subtype.val '' C := hcarrier
  have : ConnectedSpace R'.Carrier := by
    refine isConnected_iff_connectedSpace.mp ?_
    rw [hR'c]
    exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have hmem' : ∀ x, ι₀ x ∈ R'.carrierSet := by
    intro x
    rw [hR'c]
    exact ⟨ι x, hιC x, rfl⟩
  let := uliftCharts.{u} (H := ManifoldHalfSpace (n + 1)) R'.Carrier
  have := isManifold_uliftCharts.{u} (J := manifoldModel (n + 1)) R'.Carrier
  have : SecondCountableTopology (ULift.{u} R'.Carrier) :=
    (Homeomorph.ulift : ULift.{u} R'.Carrier ≃ₜ R'.Carrier).secondCountableTopology
  set T : EuclideanSpace ℝ (Fin (n + k + 1)) ≃L[ℝ] (Fin (n + k + 1) → ℝ) :=
    EuclideanSpace.equiv (Fin (n + k + 1)) ℝ with hT
  set j : ULift.{u} R'.Carrier → EuclideanSpace ℝ (Fin (n + k + 1)) := fun y =>
    T.symm y.down.1 with hj
  have hloc : ∀ z : ULift.{u} R'.Carrier,
      Nonempty (Framed.LocalCoordinates n j z) := by
    intro z
    set c := R'.chartData z.down with hc
    have hval : ∀ y : ULift.{u} R'.Carrier,
        y ∈ (chartAt (ManifoldHalfSpace (n + 1)) z).source → y.down.1 ∈ c.source :=
      fun _ hy => hy
    have hext : ∀ y : ULift.{u} R'.Carrier,
        y ∈ (chartAt (ManifoldHalfSpace (n + 1)) z).source →
          extChartAt (manifoldModel (n + 1)) z y = (c.toFun y.down.1).1 :=
      fun y hy => R'.halfChart_apply (c := c) (p := z.down) (z := y.down) hy
    have hsnd : ∀ y : ULift.{u} R'.Carrier,
        y ∈ (chartAt (ManifoldHalfSpace (n + 1)) z).source →
          c.toFun y.down.1 = ((c.toFun y.down.1).1, 0) :=
      fun y hy => R'.toFun_eq_of_mem (hval y hy) y.down.2
    exact ⟨{
      ψ := fun w => (c.toFun (T w)).1
      H := fun w => T.symm (c.invFun (w, 0))
      O := T ⁻¹' c.source
      P := {w | (w, (0 : Fin k → ℝ)) ∈ c.target}
      isOpen_O := c.isOpen_source.preimage T.continuous
      isOpen_P := c.isOpen_target.preimage (continuous_id.prodMk continuous_const)
      contDiffOn_ψ := contDiff_fst.comp_contDiffOn
        (c.contDiffOn_toFun.comp T.contDiff.contDiffOn fun _ hw => hw)
      contDiffOn_H := T.symm.contDiff.comp_contDiffOn
        (c.contDiffOn_invFun.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hw => hw)
      mem_O := fun y hy => by
        change T (T.symm y.down.1) ∈ c.source
        rw [T.apply_symm_apply]
        exact hval y hy
      mem_P := fun y hy => by
        change (extChartAt (manifoldModel (n + 1)) z y, (0 : Fin k → ℝ)) ∈ c.target
        rw [hext y hy, ← hsnd y hy]
        exact c.map_source (hval y hy)
      ψ_eq := fun y hy => by
        change (c.toFun (T (T.symm y.down.1))).1 = _
        rw [T.apply_symm_apply, hext y hy]
      H_eq := fun y hy => by
        change T.symm (c.invFun (extChartAt (manifoldModel (n + 1)) z y, 0)) = T.symm y.down.1
        rw [hext y hy, ← hsnd y hy, c.left_inv _ (hval y hy)] }⟩
  set β : M.space → ULift.{u} R'.Carrier := fun x => ULift.up ⟨ι₀ x, hmem' x⟩ with hβ
  have hβc : Continuous β := by
    refine continuous_uliftUp.comp (Continuous.subtype_mk ?_ _)
    exact continuous_subtype_val.comp hιc
  have hβinj : Injective β := by
    intro x y hxy
    have h2 : ι₀ x = ι₀ y := congrArg (fun z : ULift.{u} R'.Carrier => z.down.1) hxy
    have h3 := congrArg Fin.tail h2
    rw [hι₀] at h3
    dsimp only at h3
    rw [Fin.tail_cons, Fin.tail_cons] at h3
    exact (Prod.mk.inj (S.isOpenEmbedding_cubeTube.injective h3)).1
  have hboundary : ∀ y : ULift.{u} R'.Carrier,
      y ∈ (manifoldModel (n + 1)).boundary (ULift.{u} R'.Carrier) ↔ y.down.1 0 = 0 := by
    intro y
    have h2 : y ∈ (manifoldModel (n + 1)).boundary (ULift.{u} R'.Carrier) ↔
        y.down ∈ (manifoldModel (n + 1)).boundary R'.Carrier := Iff.rfl
    rw [h2, R'.isBoundaryPoint_iff]
    change R.height y.down.1 = 0 ↔ _
    rw [hRh]
  have hrange : range β = (manifoldModel (n + 1)).boundary (ULift.{u} R'.Carrier) := by
    ext y
    rw [hboundary]
    constructor
    · rintro ⟨x, rfl⟩
      exact (hmem x).2.2
    · intro h0
      have hy : y.down.1 ∈ R'.carrierSet := y.down.2
      have h2 := (hR y.down.1).1 ⟨hy.1.1, hy.2.1, h0⟩
      rw [S.datum_zeros] at h2
      obtain ⟨x, hx⟩ := h2.2
      refine ⟨x, ULift.down_injective (Subtype.ext ?_)⟩
      change Fin.cons 0 (S.cubeTube (x, 0)) = y.down.1
      rw [show S.cubeTube (x, 0) = Fin.tail y.down.1 from hx, ← h0, Fin.cons_self_tail]
  have hjβ : j ∘ β = fun x => T.symm (ι₀ x) := rfl
  have hι₀s : ContMDiff (closedModel n) 𝓘(ℝ, Fin (n + k + 1) → ℝ) ∞ ι₀ := by
    have h2 : ContMDiff (closedModel n) 𝓘(ℝ, Fin (n + k) → ℝ) ∞
        fun x : M.space => S.cubeTube (x, 0) :=
      S.contMDiff_cubeTube.comp (contMDiff_id.prodMk contMDiff_const)
    have h3 : ContDiff ℝ ∞ fun w : Fin (n + k) → ℝ => (Fin.cons 0 w : Fin (n + k + 1) → ℝ) := by
      refine contDiff_pi.2 fun i => ?_
      refine Fin.cases ?_ (fun a => ?_) i
      · simpa using contDiff_const
      · simpa using contDiff_apply ℝ (fun _ : Fin (n + k) => ℝ) a
    exact h3.contMDiff.comp h2
  have hjβs : ContMDiff (closedModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + 1))) ∞ (j ∘ β) := by
    rw [hjβ]
    exact T.symm.contDiff.contMDiff.comp hι₀s
  have hjβd : ∀ x (v : TangentSpace (closedModel n) x),
      mfderiv (closedModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + 1))) (j ∘ β) x v = 0 →
        v = 0 := by
    intro x v hv
    set Ψ : EuclideanSpace ℝ (Fin (n + k + 1)) → (Fin (n + k) → ℝ) := fun w => Fin.tail (T w)
      with hΨ
    have hΨs : ContDiff ℝ ∞ Ψ :=
      (contDiff_pi.2 fun a : Fin (n + k) =>
        contDiff_apply ℝ (fun _ : Fin (n + k + 1) => ℝ) a.succ).comp T.contDiff
    have e : Ψ ∘ (j ∘ β) = fun x : M.space => S.cubeTube (x, 0) := by
      funext y
      change Fin.tail (T (T.symm (ι₀ y))) = _
      rw [T.apply_symm_apply, hι₀]
      exact Fin.tail_cons _ _
    have hc := mfderiv_comp (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + 1)))) x (g := Ψ)
      (f := j ∘ β) ((hΨs.contMDiff).mdifferentiableAt h1) (hjβs.mdifferentiableAt h1)
    rw [e] at hc
    have h2 : mfderiv (closedModel n) 𝓘(ℝ, Fin (n + k) → ℝ)
        (fun x : M.space => S.cubeTube (x, 0)) x v = 0 := by
      refine (DFunLike.congr_fun hc v).trans ?_
      change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + 1))) 𝓘(ℝ, Fin (n + k) → ℝ) Ψ
        ((j ∘ β) x) (mfderiv (closedModel n) 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + 1)))
          (j ∘ β) x v) = 0
      rw [hv]
      exact map_zero _
    have htube : MDifferentiableAt ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin (n + k) → ℝ)
        S.tube (x, 0) :=
      S.isSmoothOpenEmbedding.isLocalDiffeomorph.contMDiff.mdifferentiableAt h1
    have hin : HasMFDerivAt (closedModel n) ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ))
        (fun y : M.space => (id y, (0 : Fin k → ℝ))) x
        ((ContinuousLinearMap.id ℝ (TangentSpace (closedModel n) x)).prod 0) :=
      (hasMFDerivAt_id x).prodMk (hasMFDerivAt_const (0 : Fin k → ℝ) x)
    have hcube := (hasFDerivAt_cubeCoords (n + k) (S.tube (x, 0))).hasMFDerivAt
    have hall := hcube.comp x (htube.hasMFDerivAt.comp x hin)
    have e2 : cubeCoords (n + k) ∘ S.tube ∘ (fun y : M.space => (id y, (0 : Fin k → ℝ))) =
        fun x : M.space => S.cubeTube (x, 0) := rfl
    rw [e2] at hall
    rw [hall.mfderiv] at h2
    change cubeCoordsDeriv (n + k) (S.tube (x, 0))
      (mfderiv ((closedModel n).prod 𝓘(ℝ, Fin k → ℝ)) 𝓘(ℝ, Fin (n + k) → ℝ) S.tube (x, 0)
        (v, 0)) = 0 at h2
    have hA : Injective (cubeCoordsDeriv (n + k) (S.tube (x, 0))) :=
      ((cubeCoordsDeriv (n + k) (S.tube (x, 0))).toContinuousLinearEquivOfDetNeZero
        (det_cubeCoordsDeriv_pos _ _).ne').injective
    have h3 := hA (h2.trans (map_zero _).symm)
    have hb := ((S.isSmoothOpenEmbedding.isLocalDiffeomorph (x, 0)).mfderivToContinuousLinearEquiv
      h1).injective
    have h4 : ((v, 0) : (Fin n → ℝ) × (Fin k → ℝ)) = 0 :=
      hb (h3.trans (map_zero _).symm)
    exact (Prod.mk.inj h4).1
  have hβs := Framed.isSmoothEmbedding_of_boundary hloc hβc hβinj
    (fun x => by
      rw [← hrange]
      exact mem_range_self x) hjβs hjβd
  have hjs := Framed.contMDiff_of_localCoordinates hloc
  have hji := Framed.injective_mfderiv_of_localCoordinates hloc
  set g : EuclideanSpace ℝ (Fin (n + k + 1)) → EuclideanSpace ℝ (Fin k) := fun w =>
    (EuclideanSpace.equiv (Fin k) ℝ).symm (R.map (T w)) with hg
  have hg0 : ∀ y, g (j y) = 0 := by
    intro y
    have hy : y.down.1 ∈ R'.carrierSet := y.down.2
    change (EuclideanSpace.equiv (Fin k) ℝ).symm (R.map (T (T.symm y.down.1))) = 0
    rw [T.apply_symm_apply, hy.2.1, map_zero]
  have hgd : ∀ y : ULift.{u} R'.Carrier, ContDiffAt ℝ ∞ g (j y) := by
    intro y
    have hy : y.down.1 ∈ R'.carrierSet := y.down.2
    have h2 : ContDiffAt ℝ ∞ R.map (T (j y)) := by
      rw [show T (j y) = y.down.1 from T.apply_symm_apply _]
      exact R.contDiffAt_map hy.1.1
    exact (EuclideanSpace.equiv (Fin k) ℝ).symm.contDiff.contDiffAt.comp _
      (h2.comp _ T.contDiff.contDiffAt)
  have hgs : ∀ y : ULift.{u} R'.Carrier, Surjective (fderiv ℝ g (j y)) := by
    intro y
    have hy : y.down.1 ∈ R'.carrierSet := y.down.2
    have hTj : T (j y) = y.down.1 := T.apply_symm_apply _
    have h2 : DifferentiableAt ℝ R.map (T (j y)) := by
      rw [hTj]
      exact (R.contDiffAt_map hy.1.1).differentiableAt h1
    have h3 : HasFDerivAt g (((EuclideanSpace.equiv (Fin k) ℝ).symm :
        (Fin k → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k)).comp ((fderiv ℝ R.map (T (j y))).comp
          (T : EuclideanSpace ℝ (Fin (n + k + 1)) →L[ℝ] (Fin (n + k + 1) → ℝ)))) (j y) :=
      ((EuclideanSpace.equiv (Fin k) ℝ).symm :
        (Fin k → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin k)).hasFDerivAt.comp _
          (h2.hasFDerivAt.comp _ T.hasFDerivAt)
    rw [h3.fderiv]
    intro w
    obtain ⟨v, hv⟩ := R.surjective_fderiv _ hy.1.1 hy.2.1 hy.2.2
      (EuclideanSpace.equiv (Fin k) ℝ w)
    refine ⟨T.symm v, ?_⟩
    change (EuclideanSpace.equiv (Fin k) ℝ).symm
      (fderiv ℝ R.map (T (j y)) (T (T.symm v))) = w
    rw [hTj, T.apply_symm_apply, hv, ContinuousLinearEquiv.symm_apply_apply]
  have : ConnectedSpace (ULift.{u} R'.Carrier) :=
    (Homeomorph.ulift : ULift.{u} R'.Carrier ≃ₜ R'.Carrier).symm.surjective.connectedSpace
      (Homeomorph.ulift : ULift.{u} R'.Carrier ≃ₜ R'.Carrier).symm.continuous
  set V : CompactManifold.{u} (manifoldModel (n + 1)) :=
    { carrier := ULift.{u} R'.Carrier } with hV
  obtain ⟨Φ, hΦ, hΦl⟩ := Framed.exists_tangentTrivialization (X := ULift.{u} R'.Carrier)
    (k := k) hn hk1 (by rw [finrank_euclideanSpace_fin]; omega) hjs hji g hg0 hgd hgs
    hβs hrange
  have val : (fun y : V => ((Homeomorph.ulift : V ≃ₜ R'.Carrier) y).1) = fun y => T (j y) :=
    funext fun y => (T.apply_symm_apply _).symm
  have valSmooth : ContMDiff (manifoldModel (n + 1)) 𝓘(ℝ, Fin (n + k + 1) → ℝ) ∞
      (fun y : V => ((Homeomorph.ulift : V ≃ₜ R'.Carrier) y).1) := by
    rw [val]
    exact T.contDiff.contMDiff.comp hjs
  have valInjective : ∀ y : V, Injective (mfderiv (manifoldModel (n + 1))
      𝓘(ℝ, Fin (n + k + 1) → ℝ) (fun y : V => ((Homeomorph.ulift : V ≃ₜ R'.Carrier) y).1) y) := by
    intro y
    have c := mfderiv_comp (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + 1)))) y (g := T)
      (f := j) (T.contDiff.contMDiff.mdifferentiableAt (n := ∞) h1) (hjs.mdifferentiableAt h1)
    rw [val]
    intro a b hab
    have ea := DFunLike.congr_fun c a
    have eb := DFunLike.congr_fun c b
    have eq := ea.symm.trans (hab.trans eb)
    refine (injective_iff_map_eq_zero (mfderiv (manifoldModel (n + 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + 1))) j y)).mpr (fun v hv => hji y v hv) (?_ : _ = _)
    have d : mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + 1))) 𝓘(ℝ, Fin (n + k + 1) → ℝ) T
        (j y) = (T : EuclideanSpace ℝ (Fin (n + k + 1)) →L[ℝ] (Fin (n + k + 1) → ℝ)) := by
      rw [mfderiv_eq_fderiv, T.fderiv]
      rfl
    change mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + 1))) 𝓘(ℝ, Fin (n + k + 1) → ℝ) T (j y)
        _ = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + k + 1))) 𝓘(ℝ, Fin (n + k + 1) → ℝ) T
        (j y) _ at eq
    rw [d] at eq
    exact T.injective eq
  refine ⟨R', V, ⟨β, hβs, hrange⟩, Homeomorph.ulift, ⟨Φ, hΦ, hΦl⟩, fun x => rfl, hRh, ε, ε0,
    fun q hq h0 => hcollar q hq.1 h0, ‹ConnectedSpace R'.Carrier›, valSmooth, valInjective⟩

theorem boundsParallelizable_of_one_mem {n : ℕ} (hn : 1 ≤ n)
    (M : OrientedHomotopySphere.{u} n) (h : (1 : StableStem n) ∈ pontryaginThomSet M) :
    BoundsParallelizable M := by
  obtain ⟨S, hS⟩ := h
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  have : Nonempty (Fin (n + (n + 2))) := ⟨⟨0, by omega⟩⟩
  have hcls : S.datum.cls = Quotient.mk _ GenLoop.const := by
    rw [S.cls_datum]
    have h2 : (1 : StableStem n) = Quotient.mk _ GenLoop.const := HomotopyGroup.one_def
    exact hS.trans h2
  obtain ⟨-, V, β, -, hV, -⟩ := exists_boundingLevel hn (by omega : n < n + 2) M S hcls
  exact ⟨V, ⟨β⟩, hV⟩

end Novikov.HomotopySphere
