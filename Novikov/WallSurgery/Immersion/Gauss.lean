module

public import Novikov.WallSurgery.Immersion.Deformation
public import Novikov.SmoothStructure.Basic
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

@[expose] public section

noncomputable section

open Set Function Metric Module Topology Bundle Novikov.WallSurgery.Smale
open scoped Manifold ContDiff

namespace Novikov.WallSurgery

variable {n L : ℕ} {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (Fin n → ℝ) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

variable (I) in
def chartCoord (x y : M) : (Fin n → ℝ) →L[ℝ] Fin n → ℝ :=
  (trivializationAt (Fin n → ℝ) (TangentSpace I) x).continuousLinearMapAt ℝ y

variable (I) in
structure GaussMap (K : Set M) (L : ℕ) where
  lin : M → (Fin n → ℝ) →ₗ[ℝ] 𝔼 L
  continuous_lin : Continuous fun p : TangentBundle I M => lin p.proj p.2
  injective : ∀ x ∈ K, Injective (lin x)

theorem nonempty_gaussMap [T2Space M] [LocallyCompactSpace M] {K : Set M} (hK : IsCompact K) :
    ∃ L, Nonempty (GaussMap I K L) := by
  have hbump : ∀ x : M, ∃ ρ : C(M, ℝ), ρ x = 1 ∧ tsupport ρ ⊆ (chartAt H x).source := by
    intro x
    obtain ⟨V, hV, hxV, hVs⟩ := exists_compact_subset (chartAt H x).open_source
      (mem_chart_source H x)
    obtain ⟨ρ, h1, h0, -, -⟩ := exists_continuous_one_zero_of_isCompact (isCompact_singleton (x := x))
      isOpen_interior.isClosed_compl (disjoint_singleton_left.2 fun h => h hxV)
    refine ⟨ρ, h1 rfl, (closure_minimal (fun y hy => ?_) hV.isClosed).trans hVs⟩
    exact interior_subset (by_contra fun h => hy (h0 h))
  choose ρ hρ1 hρs using hbump
  obtain ⟨s, -, hs⟩ := hK.elim_nhds_subcover (fun x => {y | 0 < ρ x y}) fun x _ =>
    (isOpen_lt continuous_const (ρ x).continuous).mem_nhds (by
      change 0 < ρ x x
      rw [hρ1]
      exact one_pos)
  set e : M → Trivialization (Fin n → ℝ) (π (Fin n → ℝ) (TangentSpace I : M → Type _)) :=
    fun x => trivializationAt (Fin n → ℝ) (TangentSpace I) x with he
  set eq := Fintype.equivFin (s × Fin n)
  let lin : M → (Fin n → ℝ) →ₗ[ℝ] 𝔼 (Fintype.card (s × Fin n)) := fun y =>
    { toFun := fun v => WithLp.toLp 2 fun j =>
        ρ (eq.symm j).1 y * chartCoord (M := M) I (eq.symm j).1 y v (eq.symm j).2
      map_add' := fun v w => by
        ext j
        change ρ (eq.symm j).1 y * chartCoord (M := M) I (eq.symm j).1 y (v + w) (eq.symm j).2 =
          ρ (eq.symm j).1 y * chartCoord (M := M) I (eq.symm j).1 y v (eq.symm j).2 +
          ρ (eq.symm j).1 y * chartCoord (M := M) I (eq.symm j).1 y w (eq.symm j).2
        rw [map_add]
        exact mul_add _ _ _
      map_smul' := fun a v => by
        ext j
        change ρ (eq.symm j).1 y * chartCoord (M := M) I (eq.symm j).1 y (a • v) (eq.symm j).2 =
          a * (ρ (eq.symm j).1 y * chartCoord (M := M) I (eq.symm j).1 y v (eq.symm j).2)
        rw [map_smul]
        exact mul_left_comm _ _ _ }
  refine ⟨_, ⟨⟨lin, ?_, fun y hy => ?_⟩⟩⟩
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
    set x : M := Subtype.val (eq.symm j).1
    set a : Fin n := (eq.symm j).2
    set f : TangentBundle I M → ℝ := fun p => ρ x p.proj * chartCoord I x p.proj p.2 a
    have hpr : Continuous (TotalSpace.proj : TangentBundle I M → M) :=
      FiberBundle.continuous_proj _ _
    have ho : IsOpen (TotalSpace.proj ⁻¹' (chartAt H x).source : Set (TangentBundle I M)) :=
      (chartAt H x).open_source.preimage hpr
    refine ContinuousOn.continuous_of_tsupport_subset (s := TotalSpace.proj ⁻¹' (chartAt H x).source)
      ?_ ho ?_
    · have h1 : ContinuousOn (fun p => ((e x) p).2 a)
          (TotalSpace.proj ⁻¹' (chartAt H x).source : Set (TangentBundle I M)) := by
        refine (continuous_apply a).comp_continuousOn (continuous_snd.comp_continuousOn ?_)
        exact (e x).continuousOn_toFun.mono fun p hp => (e x).mem_source.2 hp
      refine (((ρ x).continuous.comp hpr).continuousOn.mul h1).congr fun p hp => ?_
      have hb : p.proj ∈ (e x).baseSet := hp
      change ρ x p.proj * (e x).continuousLinearMapAt ℝ p.proj p.2 a = ρ x p.proj * ((e x) p).2 a
      have h := congrFun ((e x).coe_linearMapAt_of_mem (R := ℝ) hb) p.2
      exact congrArg (fun z : Fin n → ℝ => ρ x p.proj * z a) h
    · refine (closure_minimal (fun p hp => ?_)
        ((isClosed_tsupport (ρ x)).preimage hpr)).trans (preimage_mono (hρs x))
      exact subset_tsupport _ (left_ne_zero_of_mul hp)
  · refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    obtain ⟨x, hx, hpos⟩ : ∃ x ∈ s, 0 < ρ x y := by
      obtain ⟨x, hx⟩ := mem_iUnion.1 (hs hy)
      obtain ⟨hxs, h⟩ := mem_iUnion.1 hx
      exact ⟨x, hxs, h⟩
    have hb : y ∈ (e x).baseSet := hρs x (subset_tsupport _ hpos.ne')
    have h0 : chartCoord I x y v = 0 := by
      funext a
      have h1 := congrArg (fun z : 𝔼 (Fintype.card (s × Fin n)) => z (eq (⟨x, hx⟩, a))) hv
      change ρ (eq.symm (eq (⟨x, hx⟩, a))).1 y *
        chartCoord (M := M) I (eq.symm (eq (⟨x, hx⟩, a))).1 y v (eq.symm (eq (⟨x, hx⟩, a))).2 = 0 at h1
      rw [eq.symm_apply_apply] at h1
      exact (mul_eq_zero.1 h1).resolve_left hpos.ne'
    have h2 := (e x).symmL_continuousLinearMapAt (R := ℝ) hb v
    change (e x).symmL ℝ y (chartCoord I x y v) = v at h2
    rw [h0] at h2
    exact h2.symm.trans (map_zero ((e x).symmL ℝ y))

namespace GaussMap

variable {K : Set M} (G : GaussMap I K L)

def frame (x₀ x : M) : 𝔼 n →L[ℝ] 𝔼 L :=
  LinearMap.toContinuousLinearMap (G.lin x) ∘L
    (trivializationAt (Fin n → ℝ) (TangentSpace I) x₀).symmL ℝ x ∘L
      ((EuclideanSpace.equiv (Fin n) ℝ : 𝔼 n ≃L[ℝ] Fin n → ℝ) : 𝔼 n →L[ℝ] Fin n → ℝ)

theorem frame_apply (x₀ x : M) (w : 𝔼 n) :
    G.frame x₀ x w = G.lin x ((trivializationAt (Fin n → ℝ) (TangentSpace I) x₀).symmL ℝ x
      (EuclideanSpace.equiv (Fin n) ℝ w)) := rfl

theorem continuousOn_frame (x₀ : M) :
    ContinuousOn (G.frame x₀) (chartAt H x₀).source := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_clm_apply.2 fun w => ?_
  set e := trivializationAt (Fin n → ℝ) (TangentSpace I) x₀
  have h1 : Continuous fun x : (chartAt H x₀).source =>
      e.toOpenPartialHomeomorph.symm (x.1, EuclideanSpace.equiv (Fin n) ℝ w) :=
    e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
      (continuous_subtype_val.prodMk continuous_const) fun x => by
        exact e.mem_target.2 x.2
  refine (G.continuous_lin.comp h1).congr fun x => ?_
  have h2 : e.toOpenPartialHomeomorph.symm (x.1, EuclideanSpace.equiv (Fin n) ℝ w) =
      ⟨x.1, e.symm x.1 (EuclideanSpace.equiv (Fin n) ℝ w)⟩ :=
    (e.mk_symm x.2 _).symm
  change G.lin (e.toOpenPartialHomeomorph.symm (x.1, EuclideanSpace.equiv (Fin n) ℝ w)).proj
    (e.toOpenPartialHomeomorph.symm (x.1, EuclideanSpace.equiv (Fin n) ℝ w)).2 =
      G.frame x₀ x.1 w
  rw [h2, G.frame_apply, e.symmL_apply x.2]

theorem injective_frame {x₀ x : M} (hx : x ∈ (chartAt H x₀).source) (hK : x ∈ K) :
    Injective (G.frame x₀ x) := by
  set e := trivializationAt (Fin n → ℝ) (TangentSpace I) x₀
  have h1 : Injective (e.symmL ℝ x) := LeftInverse.injective
    (g := e.continuousLinearMapAt ℝ x) fun v => e.continuousLinearMapAt_symmL (R := ℝ) hx v
  exact (G.injective x hK).comp (h1.comp (EuclideanSpace.equiv (Fin n) ℝ).injective)

theorem range_frame {x₀ x : M} (hx : x ∈ (chartAt H x₀).source) :
    LinearMap.range (G.frame x₀ x : 𝔼 n →ₗ[ℝ] 𝔼 L) = LinearMap.range (G.lin x) := by
  set e := trivializationAt (Fin n → ℝ) (TangentSpace I) x₀
  refine le_antisymm ?_ ?_
  · rintro _ ⟨w, rfl⟩
    exact ⟨_, (G.frame_apply x₀ x w).symm⟩
  · rintro _ ⟨v, rfl⟩
    refine ⟨(EuclideanSpace.equiv (Fin n) ℝ).symm (e.continuousLinearMapAt ℝ x v), ?_⟩
    change G.frame x₀ x _ = G.lin x v
    rw [G.frame_apply, ContinuousLinearEquiv.apply_symm_apply]
    exact congrArg (G.lin x) (e.symmL_continuousLinearMapAt (R := ℝ) hx v)

theorem comp_pseudoInverse_eq_starProjection {m : ℕ} {A : 𝔼 m →L[ℝ] 𝔼 L} (hA : Injective A)
    (R : Submodule ℝ (𝔼 L)) (hR : R = LinearMap.range (A : 𝔼 m →ₗ[ℝ] 𝔼 L)) :
    A ∘L pseudoInverse A = R.starProjection := by
  refine ContinuousLinearMap.ext fun u => ?_
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_).symm
  · rw [hR]
    exact ⟨_, rfl⟩
  rw [hR] at hw
  obtain ⟨z, rfl⟩ := hw
  have h1 : ContinuousLinearMap.adjoint A (A (pseudoInverse A u)) =
      ContinuousLinearMap.adjoint A u :=
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ (Smale.isUnit_adjoint_comp hA))
      (ContinuousLinearMap.adjoint A u)
  change inner ℝ (u - A (pseudoInverse A u)) (A z) = (0 : ℝ)
  rw [← ContinuousLinearMap.adjoint_inner_left, map_sub, h1, sub_self, inner_zero_left]

theorem continuous_starProjection {X : Type*} [TopologicalSpace X] {f : X → M}
    (hf : Continuous f) (hfK : ∀ x, f x ∈ K) {m : ℕ} {j : 𝔼 m →L[ℝ] 𝔼 n} (hj : Injective j)
    (R : X → Submodule ℝ (𝔼 L))
    (hR : ∀ x₀ x, f x ∈ (chartAt H (f x₀)).source →
      R x = LinearMap.range (G.frame (f x₀) (f x) ∘L j : 𝔼 m →ₗ[ℝ] 𝔼 L)) :
    Continuous fun x => (R x).starProjection := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  set U : Set X := f ⁻¹' (chartAt H (f x₀)).source with hU
  have hUo : IsOpen U := (chartAt H (f x₀)).open_source.preimage hf
  refine ContinuousOn.continuousAt ?_ (hUo.mem_nhds (mem_chart_source H (f x₀)))
  rw [continuousOn_iff_continuous_domRestrict]
  have hA : Continuous fun x : U => G.frame (f x₀) (f x.1) ∘L j :=
    ((G.continuousOn_frame (f x₀)).comp_continuous (hf.comp continuous_subtype_val)
      fun x => x.2).clm_comp continuous_const
  have hAi : ∀ x : U, Injective (G.frame (f x₀) (f x.1) ∘L j) := fun x =>
    (G.injective_frame x.2 (hfK _)).comp hj
  refine (hA.clm_comp (continuous_pseudoInverse hA hAi)).congr fun x => ?_
  exact comp_pseudoInverse_eq_starProjection (hAi x) (R x.1) (hR x₀ x.1 x.2)

theorem continuous_totalSpace {X : Type*} [TopologicalSpace X] {f : X → M} (hf : Continuous f)
    (hfK : ∀ x, f x ∈ K) (v : X → Fin n → ℝ) (hv : Continuous fun x => G.lin (f x) (v x)) :
    Continuous fun x => (⟨f x, v x⟩ : TangentBundle I M) := by
  refine continuous_iff_continuousAt.2 fun x₀ => ?_
  set e := trivializationAt (Fin n → ℝ) (TangentSpace I) (f x₀) with he
  set U : Set X := f ⁻¹' (chartAt H (f x₀)).source with hU
  have hUo : IsOpen U := (chartAt H (f x₀)).open_source.preimage hf
  refine ContinuousOn.continuousAt ?_ (hUo.mem_nhds (mem_chart_source H (f x₀)))
  rw [continuousOn_iff_continuous_domRestrict]
  have hA : Continuous fun x : U => G.frame (f x₀) (f x.1) :=
    (G.continuousOn_frame (f x₀)).comp_continuous (hf.comp continuous_subtype_val) fun x => x.2
  have hAi : ∀ x : U, Injective (G.frame (f x₀) (f x.1)) := fun x =>
    G.injective_frame x.2 (hfK _)
  set w : U → Fin n → ℝ := fun x => EuclideanSpace.equiv (Fin n) ℝ
    (pseudoInverse (G.frame (f x₀) (f x.1)) (G.lin (f x.1) (v x.1))) with hw
  have hwc : Continuous w := (EuclideanSpace.equiv (Fin n) ℝ).continuous.comp
    ((continuous_pseudoInverse hA hAi).clm_apply (hv.comp continuous_subtype_val))
  have h1 : Continuous fun x : U => e.toOpenPartialHomeomorph.symm (f x.1, w x) :=
    e.toOpenPartialHomeomorph.continuousOn_symm.comp_continuous
      ((hf.comp continuous_subtype_val).prodMk hwc) fun x => by exact e.mem_target.2 x.2
  refine h1.congr fun x => ?_
  have h2 : e.toOpenPartialHomeomorph.symm (f x.1, w x) = ⟨f x.1, e.symm (f x.1) (w x)⟩ :=
    (e.mk_symm x.2 _).symm
  have h3 : e.symm (f x.1) (w x) = v x.1 := by
    have hm : G.lin (f x.1) (v x.1) ∈
        LinearMap.range (G.frame (f x₀) (f x.1) : 𝔼 n →ₗ[ℝ] 𝔼 L) := by
      rw [G.range_frame x.2]
      exact ⟨_, rfl⟩
    obtain ⟨z, hz⟩ := hm
    change G.frame (f x₀) (f x.1) z = G.lin (f x.1) (v x.1) at hz
    have h4 : pseudoInverse (G.frame (f x₀) (f x.1)) (G.lin (f x.1) (v x.1)) = z := by
      rw [← hz]
      exact DFunLike.congr_fun (pseudoInverse_comp (hAi x)) z
    have h5 : G.lin (f x.1) (e.symm (f x.1) (w x)) = G.lin (f x.1) (v x.1) := by
      rw [← hz, G.frame_apply, e.symmL_apply x.2, hw]
      dsimp only
      rw [h4]
    exact G.injective _ (hfK _) h5
  rw [h2, h3]
  rfl

end GaussMap

end Novikov.WallSurgery

namespace Novikov.WallSurgery

variable {n : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (ManifoldHalfSpace n) N]
  [IsManifold (manifoldModel n) ∞ N]

theorem mem_range_manifoldModel (v : Fin n → ℝ) :
    v ∈ range (manifoldModel n) ↔ ∀ i : Fin n, i.val = 0 → 0 ≤ v i := by
  constructor
  · rintro ⟨w, rfl⟩
    exact w.2
  · exact fun h => ⟨⟨v, h⟩, rfl⟩

theorem exists_normal_coefficient {x₀ x : N} (hx : x ∈ (chartAt (ManifoldHalfSpace n) x₀).source)
    (hb : x ∈ (manifoldModel n).boundary N) (i : Fin n) (hi : i.val = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Fin n → ℝ,
      (trivializationAt (Fin n → ℝ) (TangentSpace (manifoldModel n)) x₀).continuousLinearMapAt ℝ x
        v i = c * v i := by
  set J := manifoldModel n
  set e := trivializationAt (Fin n → ℝ) (TangentSpace J) x₀
  have hsame : ∀ j : Fin n, j.val = 0 → j = i := fun j hj => Fin.ext (hj.trans hi.symm)
  have hint : ∀ (y : N) (z : N), z ∈ (chartAt (ManifoldHalfSpace n) y).source →
      0 < extChartAt J y z i → J.IsInteriorPoint z := by
    intro y z hz hpos
    refine (J.isInteriorPoint_iff_of_mem_atlas one_ne_zero (chart_mem_atlas _ y) hz).2 ?_
    have hopen : IsOpen (J.symm ⁻¹' (chartAt (ManifoldHalfSpace n) y).target ∩ {w | 0 < w i}) :=
      ((chartAt (ManifoldHalfSpace n) y).open_target.preimage J.continuous_symm).inter
        (isOpen_lt continuous_const (continuous_apply i))
    refine interior_maximal (fun w hw => ?_) hopen ⟨?_, hpos⟩
    · rw [OpenPartialHomeomorph.extend_target]
      refine ⟨hw.1, (mem_range_manifoldModel w).2 fun j hj => ?_⟩
      rw [hsame j hj]
      exact hw.2.le
    · change J.symm (J ((chartAt (ManifoldHalfSpace n) y) z)) ∈
        (chartAt (ManifoldHalfSpace n) y).target
      rw [J.left_inv]
      exact (chartAt (ManifoldHalfSpace n) y).map_source hz
  have hnn : ∀ (y z : N), 0 ≤ extChartAt J y z i := fun y z =>
    (chartAt (ManifoldHalfSpace n) y z).2 i hi
  have hzero : ∀ y : N, x ∈ (chartAt (ManifoldHalfSpace n) y).source → extChartAt J y x i = 0 := by
    intro y hy
    refine le_antisymm (not_lt.1 fun hpos => ?_) (hnn _ _)
    exact (J.isInteriorPoint_iff_not_isBoundaryPoint x).1 (hint y x hy hpos) hb
  set p : Fin n → ℝ := extChartAt J x x with hp
  set τ : (Fin n → ℝ) → Fin n → ℝ := extChartAt J x₀ ∘ (extChartAt J x).symm with hτ
  set D : (Fin n → ℝ) →L[ℝ] Fin n → ℝ := tangentCoordChange J x x₀ x with hD
  have hDe : e.continuousLinearMapAt ℝ x = D :=
    TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hx
  have hder : HasFDerivWithinAt τ D (range J) p :=
    hasFDerivWithinAt_tangentCoordChange
      ⟨mem_extChartAt_source x, by rwa [extChartAt_source]⟩
  have hh : HasFDerivWithinAt (fun w => τ w i) ((ContinuousLinearMap.proj i).comp D) (range J) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt
      |>.comp_hasFDerivWithinAt p hder
  have hτp : τ p i = 0 := by
    change extChartAt J x₀ ((extChartAt J x).symm (extChartAt J x x)) i = 0
    rw [extChartAt_to_inv]
    exact hzero x₀ hx
  have hmin : IsLocalMinOn (fun w => τ w i) (range J) p :=
    Filter.Eventually.of_forall fun w => hτp.le.trans (hnn x₀ _)
  have hpi : p i = 0 := hzero x (mem_chart_source _ x)
  have hpr : p ∈ range J := ⟨_, rfl⟩
  have step : ∀ w : Fin n → ℝ, 0 ≤ w i → 0 ≤ D w i := by
    intro w hw
    have hmem : p + w ∈ range J := (mem_range_manifoldModel _).2 fun j hj => by
      rw [hsame j hj, Pi.add_apply, hpi, zero_add]
      exact hw
    exact hmin.hasFDerivWithinAt_nonneg hh
      (mem_posTangentConeAt_of_segment_subset (J.convex_range.segment_subset hpr hmem))
  have hface : ∀ w : Fin n → ℝ, w i = 0 → D w i = 0 := by
    intro w hw
    have h1 := step w hw.ge
    have h2 := step (-w) (by rw [Pi.neg_apply, hw, neg_zero])
    rw [map_neg, Pi.neg_apply] at h2
    linarith
  have hform : ∀ v : Fin n → ℝ, D v i = D (Pi.single i 1) i * v i := by
    intro v
    have h := hface (v - v i • Pi.single i 1) (by simp)
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_eq_zero] at h
    rw [h, mul_comm]
  refine ⟨D (Pi.single i 1) i, lt_of_le_of_ne (step _ (by simp)) fun h0 => ?_,
    fun v => by rw [hDe]; exact hform v⟩
  obtain ⟨v, hv⟩ := (e.continuousLinearEquivAt ℝ x hx).surjective (Pi.single i 1)
  have hv' : D v = Pi.single i 1 := by
    rw [← hDe]
    exact (congrFun (e.coe_continuousLinearEquivAt_eq (R := ℝ) hx) v).symm.trans hv
  have h := hform v
  rw [hv', Pi.single_eq_same, ← h0, zero_mul] at h
  exact one_ne_zero h

end Novikov.WallSurgery
