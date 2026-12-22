module

public import Novikov.WallSurgery.Tori.Signature.Chain
public import Novikov.WallSurgery.Tori.Signature.SurgeryChains
public import Novikov.TransverseFilling
public import Novikov.WallSurgery.Even.OrientedChain

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter CategoryTheory
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Even (simplexCoord simplexCoord_ne_zero_of_mem_boundary
  exists_simplex_chartLocalClass)

section LocalDegree

variable {M E H : Type*} [TopologicalSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] (J : ModelWithCorners ℝ E H) [ChartedSpace H M]

def interiorChart (x : M) : OpenPartialHomeomorph M E where
  toFun := extChartAt J x
  invFun := (extChartAt J x).symm
  source := (extChartAt J x).source ∩ extChartAt J x ⁻¹' interior (range J)
  target := (extChartAt J x).target ∩ interior (range J)
  map_source' _ hy := ⟨(extChartAt J x).map_source hy.1, hy.2⟩
  map_target' y hy := ⟨(extChartAt J x).map_target hy.1, by
    rw [mem_preimage, (extChartAt J x).right_inv hy.1]
    exact hy.2⟩
  left_inv' _ hy := (extChartAt J x).left_inv hy.1
  right_inv' _ hy := (extChartAt J x).right_inv hy.1
  open_source := (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
    isOpen_interior
  open_target := by
    have e : (extChartAt J x).target ∩ interior (range J) =
        interior (range J) ∩ J.symm ⁻¹' (chartAt H x).target := by
      rw [extChartAt_target]
      exact Set.ext fun y => ⟨fun h => ⟨h.2, h.1.1⟩, fun h => ⟨⟨h.2, interior_subset h.1⟩, h.1⟩⟩
    rw [e]
    exact isOpen_interior.inter ((chartAt H x).open_target.preimage J.continuous_symm)
  continuousOn_toFun := (continuousOn_extChartAt x).mono inter_subset_left
  continuousOn_invFun := (continuousOn_extChartAt_symm x).mono inter_subset_left

theorem exists_interior_simplex {m : ℕ} (e : (Fin m → ℝ) ≃L[ℝ] E) (x : M)
    (hx : J.IsInteriorPoint x) (O : Set M) (hO : O ∈ 𝓝 x) :
    ∃ (μ : C(Simplex m, M)) (r : ℝ), 0 < r ∧ (∀ a, μ a ∈ O) ∧
      (∀ a, μ a ∈ (interiorChart J x).source) ∧
      ∀ a, extChartAt J x (μ a) = extChartAt J x x + r • e (simplexCoord m a) := by
  set c := interiorChart J x with hc
  have hxc : x ∈ c.source := ⟨mem_extChartAt_source x, hx⟩
  set y := extChartAt J x x with hy
  have hyt : y ∈ c.target := c.map_source hxc
  have hsymm : c.symm y = x := c.left_inv hxc
  have hopen : IsOpen (c.target ∩ c.symm ⁻¹' interior O) :=
    c.symm.continuousOn.isOpen_inter_preimage c.open_target isOpen_interior
  have hmem : y ∈ c.target ∩ c.symm ⁻¹' interior O :=
    ⟨hyt, by rw [mem_preimage, hsymm]; exact mem_interior_iff_mem_nhds.2 hO⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen y hmem
  set L : ℝ := ‖(e : (Fin m → ℝ) →L[ℝ] E)‖ with hL
  have hL0 : 0 ≤ L := norm_nonneg _
  set r : ℝ := ε / (2 * (L + 1)) with hr
  have hr0 : 0 < r := by positivity
  have hcoord : ∀ a : Simplex m, ‖simplexCoord m a‖ ≤ 1 := by
    intro a
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    have h0 : 0 ≤ a.1 i.succ := a.2.1 _
    have h1 : a.1 i.succ ≤ 1 := (OAI.Analysis.FunctionSimplex.mem_Icc_of_mem_stdSimplex a.2 _).2
    have h2 : (0 : ℝ) ≤ ((m : ℝ) + 1)⁻¹ := by positivity
    have h3 : ((m : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
    change ‖a.1 i.succ - ((m : ℝ) + 1)⁻¹‖ ≤ 1
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hin : ∀ a : Simplex m, y + r • e (simplexCoord m a) ∈ ball y ε := by
    intro a
    rw [mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hr0.le]
    have h1 : ‖e (simplexCoord m a)‖ ≤ L := by
      refine ((e : (Fin m → ℝ) →L[ℝ] E).le_opNorm _).trans ?_
      exact mul_le_of_le_one_right hL0 (hcoord a)
    refine (mul_le_mul_of_nonneg_left h1 hr0.le).trans_lt ?_
    rw [hr, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hcont : Continuous fun a : Simplex m => c.symm (y + r • e (simplexCoord m a)) :=
    c.symm.continuousOn.comp_continuous (continuous_const.add
      ((e.continuous.comp _root_.Novikov.WallSurgery.Even.continuous_simplexCoord).const_smul r))
      fun a => (hball (hin a)).1
  refine ⟨⟨_, hcont⟩, r, hr0, fun a => ?_, fun a => c.map_target (hball (hin a)).1,
    fun a => c.right_inv (hball (hin a)).1⟩
  exact interior_subset (s := O) (hball (hin a)).2

theorem boundary_generator_mem_compl {m : ℕ} {X : Type*} [TopologicalSpace X]
    (τ : C(Simplex (m + 1), X)) (x : X) (h : ∀ a, τ a = x → simplexCoord (m + 1) a = 0) :
    boundary ℤ m (generator τ) ∈ supportedIn ℤ ({x}ᶜ : Set X) m := by
  rw [boundary_generator]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (generator_mem_supported fun b e => simplexCoord_ne_zero_of_mem_boundary
      (OAI.Topology.HomotopyGroup.SimplexBoundary.facet_mem_boundary i b) (h _ e))

end LocalDegree

theorem exists_simplex_comp_sub_mem {m : ℕ} (hm : 1 ≤ m) {M N : Type} [TopologicalSpace M]
    [T2Space M] [TopologicalSpace N] [T2Space N] {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
    [ChartedSpace H M] [ChartedSpace H N] [IsManifold J ∞ M] [IsManifold J ∞ N]
    (e : (Fin (m + 1) → ℝ) ≃L[ℝ] E) (L : M → N) (p : M) (hp : J.IsInteriorPoint p)
    (hL : IsLocalDiffeomorphAt J J ∞ L p) (S : Set M) (hS : S ∈ 𝓝 p) :
    ∃ (μ : C(Simplex (m + 1), M)) (ν : C(Simplex (m + 1), N)) (r : ℝ), 0 < r ∧ (∀ a, μ a ∈ S) ∧
      (∀ a, μ a ∈ (chartAt H p).source ∧
        extChartAt J p (μ a) = extChartAt J p p + r • e (simplexCoord (m + 1) a)) ∧
      (∀ a, ν a = L (μ a)) ∧ (∀ a, ν a = L p → simplexCoord (m + 1) a = 0) ∧
      ∀ (μ₁ : C(Simplex (m + 1), N)) (r₁ : ℝ), 0 < r₁ →
        (∀ a, μ₁ a ∈ (chartAt H (L p)).source ∧
          extChartAt J (L p) (μ₁ a) =
            extChartAt J (L p) (L p) + r₁ • e (simplexCoord (m + 1) a)) →
        generator ν - (SignType.sign (LinearMap.det
              (show E →L[ℝ] E from mfderiv J J L p).toLinearMap) : ℤ) • generator μ₁ ∈
          LinearMap.range (boundary ℤ (m + 1)) ⊔ supportedIn ℤ ({L p}ᶜ : Set N) (m + 1) := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hLp : J.IsInteriorPoint (L p) := (hL.isInteriorPoint_iff h1).1 hp
  set D : E →L[ℝ] E := show E →L[ℝ] E from mfderiv J J L p with hD
  have hG : HasFDerivAt (writtenInExtChartAt J J p L) D (extChartAt J p p) := by
    have h := (hL.mdifferentiableAt h1).hasMFDerivAt.2
    exact h.hasFDerivAt (mem_interior_iff_mem_nhds.1 hp)
  have Dne : LinearMap.det D.toLinearMap ≠ 0 := by
    have b : Bijective D := (hL.mfderivToContinuousLinearEquiv h1).bijective
    exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective D.toLinearMap b)).ne_zero
  set Φo : OpenPartialHomeomorph M N := hL.localInverse.toOpenPartialHomeomorph.symm with hΦo
  have hpΦ : p ∈ Φo.source := hL.localInverse_mem_target
  have hΦ : EqOn L Φo Φo.source := fun x hx =>
    (congrArg L (Φo.left_inv hx)).symm.trans (hL.localInverse_right_inv (Φo.map_source hx))
  have hLΦ : L p = Φo p := hΦ hpΦ
  obtain ⟨μ, r, hr, hμS, hμc, hμ⟩ := exists_interior_simplex J e p hp (S ∩ Φo.source)
    (inter_mem hS (Φo.open_source.mem_nhds hpΦ))
  have hν : Continuous fun a => Φo (μ a) :=
    Φo.continuousOn.comp_continuous μ.continuous fun a => (hμS a).2
  let ν : C(Simplex (m + 1), N) := ⟨_, hν⟩
  have hνL (a) : ν a = L (μ a) := (hΦ (hμS a).2).symm
  have hνz (a) (h : ν a = L p) : simplexCoord (m + 1) a = 0 := by
    rw [hLΦ] at h
    have h' : μ a = p := Φo.injOn (hμS a).2 hpΦ h
    have q := hμ a
    rw [h', left_eq_add, smul_eq_zero] at q
    exact e.map_eq_zero_iff.1 (q.resolve_left hr.ne')
  refine ⟨μ, ν, r, hr, fun a => (hμS a).1,
    fun a => ⟨by simpa only [extChartAt_source] using (hμc a).1, hμ a⟩, hνL, hνz,
    fun μ₁ r₁ hr₁ hμ₁ => ?_⟩
  obtain ⟨μ₂, r₂, hr₂, -, hμ₂c, hμ₂⟩ := exists_interior_simplex J e (L p) hLp univ univ_mem
  set f := (interiorChart J p).trans e.symm.toHomeomorph.toOpenPartialHomeomorph with hf
  set f₁ := (interiorChart J (L p)).trans e.symm.toHomeomorph.toOpenPartialHomeomorph with hf₁
  set g := Φo.symm.trans f with hg
  have hback : Φo.symm (L p) = p := by
    rw [hLΦ]
    exact Φo.left_inv hpΦ
  have hxg : L p ∈ g.source := by
    refine ⟨show L p ∈ Φo.target from hLΦ ▸ Φo.map_source hpΦ, ?_, mem_univ _⟩
    change Φo.symm (L p) ∈ (interiorChart J p).source
    rw [hback]
    exact ⟨mem_extChartAt_source p, hp⟩
  have hxf : L p ∈ f₁.source := ⟨⟨mem_extChartAt_source (L p), hLp⟩, mem_univ _⟩
  have hgx : g (L p) = e.symm (extChartAt J p p) := by
    change e.symm (extChartAt J p (Φo.symm (L p))) = _
    rw [hback]
  have gν (a) : ν a ∈ g.source ∧ g (ν a) = g (L p) + r • simplexCoord (m + 1) a := by
    have b : Φo.symm (ν a) = μ a := Φo.left_inv (hμS a).2
    refine ⟨⟨Φo.map_source (hμS a).2, ?_, mem_univ _⟩, ?_⟩
    · change Φo.symm (ν a) ∈ (interiorChart J p).source
      rw [b]
      exact hμc a
    · rw [hgx]
      change e.symm (extChartAt J p (Φo.symm (ν a))) = _
      rw [b, hμ a, map_add, map_smul, e.symm_apply_apply]
  have fμ (a) : μ₂ a ∈ f₁.source ∧ f₁ (μ₂ a) = f₁ (L p) + r₂ • simplexCoord (m + 1) a := by
    refine ⟨⟨hμ₂c a, mem_univ _⟩, ?_⟩
    change e.symm (extChartAt J (L p) (μ₂ a)) = e.symm (extChartAt J (L p) (L p)) + _
    rw [hμ₂ a, map_add, map_smul, e.symm_apply_apply]
  have cycν : (supportedComplex ℤ ({L p}ᶜ : Set N)).projection.f (m + 1) (generator ν) ∈
      (Relative.complex ℤ ({L p}ᶜ : Set N)).cycles (m + 1) :=
    (Subcomplex.projection_mem_cycles _).2 (boundary_generator_mem_compl ν _ hνz)
  have cycμ : (supportedComplex ℤ ({L p}ᶜ : Set N)).projection.f (m + 1) (generator μ₂) ∈
      (Relative.complex ℤ ({L p}ᶜ : Set N)).cycles (m + 1) := by
    refine (Subcomplex.projection_mem_cycles _).2 (boundary_generator_mem_compl μ₂ _ fun a h => ?_)
    have q := hμ₂ a
    rw [h, left_eq_add, smul_eq_zero] at q
    exact e.map_eq_zero_iff.1 (q.resolve_left hr₂.ne')
  obtain ⟨γ, hγ, hsimp⟩ := exists_simplex_chartLocalClass hm
  have eν := hsimp N g (L p) hxg r hr ν gν cycν
  have eμ := hsimp N f₁ (L p) hxf r₂ hr₂ μ₂ fμ cycμ
  have hs : HasFDerivAt (g.symm.trans f₁)
      ((e.symm : E →L[ℝ] (Fin (m + 1) → ℝ)).comp (D.comp (e : (Fin (m + 1) → ℝ) →L[ℝ] E)))
      (g (L p)) := by
    have hw : e (g (L p)) = extChartAt J p p := by rw [hgx, e.apply_symm_apply]
    have base : HasFDerivAt (fun v => e.symm (writtenInExtChartAt J J p L (e v)))
        ((e.symm : E →L[ℝ] (Fin (m + 1) → ℝ)).comp (D.comp (e : (Fin (m + 1) → ℝ) →L[ℝ] E)))
        (g (L p)) :=
      e.symm.hasFDerivAt.comp _ ((hw.symm ▸ hG).comp _ e.hasFDerivAt)
    refine base.congr_of_eventuallyEq ?_
    have c : ContinuousAt (fun v => (extChartAt J p).symm (e v)) (g (L p)) := by
      refine ContinuousAt.comp ?_ e.continuous.continuousAt
      rw [hw]
      exact continuousAt_extChartAt_symm p
    have at_p : (extChartAt J p).symm (e (g (L p))) = p := by
      rw [hw, extChartAt_to_inv]
    have near : ∀ᶠ v in 𝓝 (g (L p)), (extChartAt J p).symm (e v) ∈ Φo.source :=
      c.preimage_mem_nhds (by rw [at_p]; exact Φo.open_source.mem_nhds hpΦ)
    filter_upwards [near] with v hv
    have q : Φo ((extChartAt J p).symm (e v)) = L ((extChartAt J p).symm (e v)) := (hΦ hv).symm
    change e.symm (extChartAt J (L p) (Φo ((extChartAt J p).symm (e v)))) =
      e.symm (extChartAt J (L p) (L ((extChartAt J p).symm (e v))))
    rw [q]
  have det_eq : (fderiv ℝ (g.symm.trans f₁) (g (L p))).det = LinearMap.det D.toLinearMap := by
    rw [hs.fderiv]
    exact LinearMap.det_conj D.toLinearMap e.symm.toLinearEquiv
  have tr := _root_.Novikov.chartLocalClass_of_transition g f₁ (L p) hxg hxf
    (by rw [det_eq]; exact Dne)
  rw [det_eq, eν, eμ] at tr
  set σ : ℤ := (SignType.sign (LinearMap.det D.toLinearMap) : ℤ) with hσ
  have hσ2 : σ * σ = 1 := by
    rcases lt_or_gt_of_ne Dne with h | h
    · rw [hσ, sign_neg h]
      rfl
    · rw [hσ, sign_pos h]
      rfl
  have key : (Relative.complex ℤ ({L p}ᶜ : Set N)).cycleClass _ cycν =
      σ • (Relative.complex ℤ ({L p}ᶜ : Set N)).cycleClass _ cycμ := by
    have h := congrArg (fun z => (σ * γ) • z) tr
    simp only [smul_smul] at h
    have a : σ * γ * γ = σ := by rw [mul_assoc, hγ, mul_one]
    have b : σ * γ * (σ * γ) = 1 := by
      rw [mul_mul_mul_comm, hσ2, hγ, mul_one]
    rw [a, b, one_smul] at h
    exact h.symm
  have main := mem_range_sup_of_cycleClass_eq _ _ _ _ σ cycν cycμ key
  have other := generator_sub_mem_of_chart J e μ₂ μ₁ hr₂ hr₁
    (fun a => ⟨by simpa only [extChartAt_source] using (hμ₂c a).1, hμ₂ a⟩) hμ₁
  have eq : (generator ν : Chains ℤ N (m + 1)) - σ • generator μ₁ =
      (generator ν - σ • generator μ₂) + σ • (generator μ₂ - generator μ₁) := by
    rw [smul_sub]
    abel
  rw [eq]
  exact add_mem main (Submodule.smul_mem _ _ other)

theorem exists_isInteriorPoint_mem {M E H : Type*} [TopologicalSpace M] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (J : ModelWithCorners ℝ E H) [ChartedSpace H M]
    [IsManifold J ∞ M] (G : Set M) (hG : IsOpen G) (p : M) (hp : p ∈ G) :
    ∃ q ∈ G, J.IsInteriorPoint q := by
  set φ := extChartAt J p with hφ
  have h₁ : φ.target ∈ 𝓝[range J] (φ p) := extChartAt_target_mem_nhdsWithin p
  have h₂ : φ.symm ⁻¹' G ∈ 𝓝[range J] (φ p) := by
    refine mem_nhdsWithin_of_mem_nhds ((continuousAt_extChartAt_symm p).preimage_mem_nhds ?_)
    rw [extChartAt_to_inv]
    exact hG.mem_nhds hp
  have : (𝓝[interior (range J)] (φ p)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.1 (J.range_subset_closure_interior (mem_range_self _))
  obtain ⟨v, ⟨hv₁, hv₂⟩, hv₃⟩ := Filter.nonempty_of_mem (inter_mem (inter_mem
    (nhdsWithin_mono _ interior_subset h₁) (nhdsWithin_mono _ interior_subset h₂))
    (self_mem_nhdsWithin (a := φ p) (s := interior (range J))))
  refine ⟨φ.symm v, hv₂, ?_⟩
  have hs : φ.symm v ∈ (chartAt H p).source := by
    have h := φ.map_target hv₁
    rwa [hφ, extChartAt_source] at h
  refine (ModelWithCorners.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas H p) hs).2 ?_
  change φ (φ.symm v) ∈ interior φ.target
  rw [φ.right_inv hv₁]
  refine interior_maximal (t := interior (range J) ∩ J.symm ⁻¹' (chartAt H p).target) ?_
    (isOpen_interior.inter ((chartAt H p).open_target.preimage J.continuous_symm)) ⟨hv₃, ?_⟩
  · intro y hy
    rw [hφ, extChartAt_target]
    exact ⟨hy.2, interior_subset hy.1⟩
  · rw [hφ, extChartAt_target] at hv₁
    exact hv₁.1

end Novikov.WallSurgery.Tori
