module

public import Novikov.WallSurgery.Even.Fundamental
public import Novikov.CollarSign
public import Novikov.TransverseFilling

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology CategoryTheory
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Topology.SingularHomology.BarycentricSubdivision
open OAI.Topology.HomotopyGroup
open OAI.AlgebraicGeometry.CycleClass.Geometric
open Novikov.LefschetzDuality
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.WallSurgery.Even (simplexCoord simplexCoord_ne_zero_of_mem_boundary
  continuous_simplexCoord exists_shrink isLocalGenerator_simplexCoord sliceSimplex
  sub_mem_of_homotopy)

universe u v

abbrev pointBoundaries {X : Type u} [TopologicalSpace X] (x : X) (n : ℕ) :
    Submodule ℤ (Chains ℤ X (n + 1)) :=
  LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ ({x}ᶜ : Set X) (n + 1)

theorem push_mem_pointBoundaries {X : Type u} {Y : Type v} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) {x : X} {y : Y} (h : ∀ z, f z = y → z = x) {n : ℕ}
    {c : Chains ℤ X (n + 1)} (hc : c ∈ pointBoundaries x n) :
    push ℤ f (n + 1) c ∈ pointBoundaries y n := by
  obtain ⟨_, ⟨w, rfl⟩, s, hs, rfl⟩ := Submodule.mem_sup.1 hc
  rw [map_add, push_boundary]
  exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _)
    (push_supportedIn ℤ f (A := {x}ᶜ) (U := {y}ᶜ) (fun z hz e => hz (h z e)) _ hs)

def germChain {X : Type u} [TopologicalSpace X] {N : ℕ} (g : C(Fin N → ℝ, X)) : Chains ℤ X N :=
  push ℤ g N (modelChain N)

theorem boundary_modelChain (n : ℕ) :
    boundary ℤ n (modelChain (n + 1)) ∈
      supportedIn ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ)) n :=
  (supportedComplex ℤ _).projection_mem_cycles.1 (modelChain_cycle (n + 1))

theorem boundary_germChain {X : Type u} [TopologicalSpace X] {x : X} {n : ℕ}
    (g : C(Fin (n + 1) → ℝ, X)) (hg : MapsTo g {0}ᶜ {x}ᶜ) :
    boundary ℤ n (germChain g) ∈ supportedIn ℤ ({x}ᶜ : Set X) n := by
  rw [germChain, ← push_boundary]
  exact push_supportedIn ℤ g hg _ (boundary_modelChain n)

section Classes

variable {X : Type} [TopologicalSpace X] {x : X} {n : ℕ}

def relativeClass (c : Chains ℤ X (n + 1))
    (h : boundary ℤ n c ∈ supportedIn ℤ ({x}ᶜ : Set X) n) :
    Relative.Homology ℤ ({x}ᶜ : Set X) (n + 1) :=
  (Relative.complex ℤ ({x}ᶜ : Set X)).cycleClass
    ((supportedComplex ℤ ({x}ᶜ : Set X)).projection.f (n + 1) c)
    ((supportedComplex ℤ ({x}ᶜ : Set X)).projection_mem_cycles.2 h)

theorem boundary_sub_zsmul_mem {c d : Chains ℤ X (n + 1)} (k : ℤ)
    (hc : boundary ℤ n c ∈ supportedIn ℤ ({x}ᶜ : Set X) n)
    (hd : boundary ℤ n d ∈ supportedIn ℤ ({x}ᶜ : Set X) n) :
    boundary ℤ n (c - k • d) ∈ supportedIn ℤ ({x}ᶜ : Set X) n := by
  rw [map_sub, map_zsmul]
  exact sub_mem hc (Submodule.smul_mem _ _ hd)

theorem relativeClass_sub_zsmul {c d : Chains ℤ X (n + 1)} (k : ℤ)
    (hc : boundary ℤ n c ∈ supportedIn ℤ ({x}ᶜ : Set X) n)
    (hd : boundary ℤ n d ∈ supportedIn ℤ ({x}ᶜ : Set X) n) :
    relativeClass (c - k • d) (boundary_sub_zsmul_mem k hc hd) =
      relativeClass c hc - k • relativeClass d hd := by
  have e : (⟨(supportedComplex ℤ ({x}ᶜ : Set X)).projection.f (n + 1) (c - k • d),
      (supportedComplex ℤ ({x}ᶜ : Set X)).projection_mem_cycles.2
        (boundary_sub_zsmul_mem k hc hd)⟩ :
        (Relative.complex ℤ ({x}ᶜ : Set X)).cycles (n + 1)) =
      ⟨(supportedComplex ℤ ({x}ᶜ : Set X)).projection.f (n + 1) c,
          (supportedComplex ℤ ({x}ᶜ : Set X)).projection_mem_cycles.2 hc⟩ -
        k • ⟨(supportedComplex ℤ ({x}ᶜ : Set X)).projection.f (n + 1) d,
          (supportedComplex ℤ ({x}ᶜ : Set X)).projection_mem_cycles.2 hd⟩ := by
    refine Subtype.ext ?_
    exact (map_sub ((supportedComplex ℤ ({x}ᶜ : Set X)).projection.f (n + 1)) c (k • d)).trans
      (congrArg _ (map_zsmul ((supportedComplex ℤ ({x}ᶜ : Set X)).projection.f (n + 1)) k d))
  refine (congrArg ((Relative.complex ℤ ({x}ᶜ : Set X)).quotientMap (n + 1)) e).trans ?_
  rw [map_sub, map_zsmul]
  rfl

theorem relativeClass_eq_zero_iff {c : Chains ℤ X (n + 1)}
    (hc : boundary ℤ n c ∈ supportedIn ℤ ({x}ᶜ : Set X) n) :
    relativeClass c hc = 0 ↔ c ∈ pointBoundaries x n := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := decomposition_of_relative_cycleClass_eq_zero _ (n + 1) c _ h
    exact Submodule.mem_sup.2 ⟨_, ⟨e, rfl⟩, _, he, by abel⟩
  · intro h
    obtain ⟨_, ⟨e, rfl⟩, s, hs, h⟩ := Submodule.mem_sup.1 h
    exact relative_cycleClass_eq_zero_of_decomposition _ (n + 1) c _ e s hs h.symm

theorem mem_pointBoundaries_of_relativeClass_eq {c d : Chains ℤ X (n + 1)} (k : ℤ)
    (hc : boundary ℤ n c ∈ supportedIn ℤ ({x}ᶜ : Set X) n)
    (hd : boundary ℤ n d ∈ supportedIn ℤ ({x}ᶜ : Set X) n)
    (h : relativeClass c hc = k • relativeClass d hd) : c - k • d ∈ pointBoundaries x n := by
  rw [← relativeClass_eq_zero_iff (boundary_sub_zsmul_mem k hc hd),
    relativeClass_sub_zsmul k hc hd, h, sub_self]

theorem relativeClass_eq_of_mem_pointBoundaries {c d : Chains ℤ X (n + 1)} (k : ℤ)
    (hc : boundary ℤ n c ∈ supportedIn ℤ ({x}ᶜ : Set X) n)
    (hd : boundary ℤ n d ∈ supportedIn ℤ ({x}ᶜ : Set X) n)
    (h : c - k • d ∈ pointBoundaries x n) : relativeClass c hc = k • relativeClass d hd := by
  rw [← sub_eq_zero, ← relativeClass_sub_zsmul k hc hd, relativeClass_eq_zero_iff]
  exact h

def germClass (g : C(Fin (n + 1) → ℝ, X)) (hg : MapsTo g {0}ᶜ {x}ᶜ) :
    Relative.Homology ℤ ({x}ᶜ : Set X) (n + 1) :=
  (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ)) ({x}ᶜ : Set X) g hg).homologyMap (n + 1)
    (localStandardClass (n + 1))

theorem germClass_eq_relativeClass (g : C(Fin (n + 1) → ℝ, X)) (hg : MapsTo g {0}ᶜ {x}ᶜ) :
    germClass g hg = relativeClass (germChain g) (boundary_germChain g hg) := by
  unfold germClass
  rw [← modelChain_class]
  refine (ChainMap.homologyMap_cycleClass _ _).trans ?_
  rfl

theorem germChain_sub_mem_of_homotopy {h0 h1 : C(Fin (n + 1) → ℝ, X)}
    (T : ContinuousMap.Homotopy h0 h1) (hT : ∀ τ u, u ≠ 0 → T (τ, u) ≠ x) :
    germChain h0 - germChain h1 ∈ pointBoundaries x n := by
  have hg0 : MapsTo h0 {0}ᶜ {x}ᶜ := fun u hu => by
    have h := hT 0 u hu
    rwa [T.apply_zero] at h
  have hg1 : MapsTo h1 {0}ᶜ {x}ᶜ := fun u hu => by
    have h := hT 1 u hu
    rwa [T.apply_one] at h
  have h : germClass h0 hg0 = germClass h1 hg1 :=
    relative_homologyMap_eq_of_homotopy T _ _ hg0 hg1 (fun t u hu => hT t u hu) (n + 1) _
  rw [germClass_eq_relativeClass, germClass_eq_relativeClass] at h
  have h' := mem_pointBoundaries_of_relativeClass_eq 1 (boundary_germChain h0 hg0)
    (boundary_germChain h1 hg1) (by rw [one_zsmul]; exact h)
  rwa [one_zsmul] at h'

end Classes

def squash (t : ℝ) : ℝ := t / Real.sqrt (1 + t ^ 2)

def unsquash (s : ℝ) : ℝ := s / Real.sqrt (1 - s ^ 2)

theorem one_add_sq_pos (t : ℝ) : 0 < 1 + t ^ 2 := by positivity

theorem abs_squash_lt_one (t : ℝ) : |squash t| < 1 := by
  have h := Real.sqrt_pos.2 (one_add_sq_pos t)
  rw [squash, abs_div, abs_of_pos h, div_lt_one h, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_lt_sqrt (sq_nonneg t) (lt_one_add _)

theorem one_sub_sq_pos {s : ℝ} (hs : |s| < 1) : 0 < 1 - s ^ 2 := by
  have h := (sq_lt_one_iff_abs_lt_one s).2 hs
  linarith

theorem unsquash_squash (t : ℝ) : unsquash (squash t) = t := by
  have h := Real.sqrt_pos.2 (one_add_sq_pos t)
  have e : 1 - squash t ^ 2 = (Real.sqrt (1 + t ^ 2))⁻¹ ^ 2 := by
    rw [squash, div_pow, inv_pow, Real.sq_sqrt (one_add_sq_pos t).le]
    have h' := (one_add_sq_pos t).ne'
    field_simp
    ring
  rw [unsquash, e, Real.sqrt_sq (inv_nonneg.2 h.le), squash]
  field_simp

theorem squash_unsquash {s : ℝ} (hs : |s| < 1) : squash (unsquash s) = s := by
  have h1 := one_sub_sq_pos hs
  have h := Real.sqrt_pos.2 h1
  have e : 1 + unsquash s ^ 2 = (Real.sqrt (1 - s ^ 2))⁻¹ ^ 2 := by
    rw [unsquash, div_pow, inv_pow, Real.sq_sqrt h1.le]
    have h' := h1.ne'
    field_simp
    ring
  rw [squash, e, Real.sqrt_sq (inv_nonneg.2 h.le), unsquash]
  field_simp

theorem continuous_squash_real : Continuous squash :=
  continuous_id.div (Real.continuous_sqrt.comp (continuous_const.add (continuous_pow 2)))
    fun t => (Real.sqrt_pos.2 (one_add_sq_pos t)).ne'

theorem hasDerivAt_squash (t : ℝ) :
    HasDerivAt squash ((1 + t ^ 2) * Real.sqrt (1 + t ^ 2))⁻¹ t := by
  have h := Real.sqrt_pos.2 (one_add_sq_pos t)
  have h1 : HasDerivAt (fun s : ℝ => 1 + s ^ 2) (2 * t) t := by
    have h2 := (hasDerivAt_pow 2 t).const_add (1 : ℝ)
    simpa using h2
  have h3 := (hasDerivAt_id t).div (h1.sqrt (one_add_sq_pos t).ne') h.ne'
  refine h3.congr_deriv ?_
  have h4 := Real.sq_sqrt (one_add_sq_pos t).le
  have h5 := (one_add_sq_pos t).ne'
  have h6 := h.ne'
  simp only [id_eq]
  field_simp
  rw [h4]
  ring

def squashChart (N : ℕ) : OpenPartialHomeomorph (Fin N → ℝ) (Fin N → ℝ) where
  toFun u i := squash (u i)
  invFun v i := unsquash (v i)
  source := univ
  target := univ.pi fun _ => {s : ℝ | |s| < 1}
  map_source' u _ i _ := abs_squash_lt_one (u i)
  map_target' _ _ := mem_univ _
  left_inv' u _ := funext fun i => unsquash_squash (u i)
  right_inv' v hv := funext fun i => squash_unsquash (hv i (mem_univ i))
  open_source := isOpen_univ
  open_target := isOpen_set_pi finite_univ fun _ _ => isOpen_lt continuous_abs continuous_const
  continuousOn_toFun :=
    (continuous_pi fun i => continuous_squash_real.comp (continuous_apply i)).continuousOn
  continuousOn_invFun := by
    refine continuousOn_pi.2 fun i => ?_
    refine ContinuousOn.div (continuous_apply i).continuousOn
      (Real.continuous_sqrt.comp
        (continuous_const.sub ((continuous_apply i).pow 2))).continuousOn fun v hv => ?_
    exact (Real.sqrt_pos.2 (one_sub_sq_pos (hv i (mem_univ i)))).ne'

theorem squashChart_apply (N : ℕ) (u : Fin N → ℝ) (i : Fin N) :
    squashChart N u i = squash (u i) := rfl

theorem isOpenEmbedding_squashChart (N : ℕ) : IsOpenEmbedding (squashChart N) :=
  (squashChart N).isOpenEmbedding rfl

theorem squashChart_zero (N : ℕ) : squashChart N 0 = 0 :=
  funext fun _ => by rw [squashChart_apply, Pi.zero_apply, squash, zero_div]

theorem norm_squashChart_le (N : ℕ) (u : Fin N → ℝ) : ‖squashChart N u‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => (abs_squash_lt_one (u i)).le

def squashDerivative {N : ℕ} (u : Fin N → ℝ) : (Fin N → ℝ) →L[ℝ] Fin N → ℝ :=
  ContinuousLinearMap.pi fun i =>
    ((1 + u i ^ 2) * Real.sqrt (1 + u i ^ 2))⁻¹ • ContinuousLinearMap.proj i

theorem hasFDerivAt_squashChart {N : ℕ} (u : Fin N → ℝ) :
    HasFDerivAt (squashChart N) (squashDerivative u) u := by
  refine hasFDerivAt_pi.2 fun i => ?_
  have h : HasFDerivAt (fun v : Fin N → ℝ => v i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N => ℝ) i).hasFDerivAt
  exact (hasDerivAt_squash (u i)).comp_hasFDerivAt u h

theorem squashDerivative_zero (N : ℕ) :
    squashDerivative (0 : Fin N → ℝ) = ContinuousLinearMap.id ℝ (Fin N → ℝ) := by
  refine ContinuousLinearMap.ext fun v => funext fun i => ?_
  change ((1 + (0 : ℝ) ^ 2) * Real.sqrt (1 + (0 : ℝ) ^ 2))⁻¹ * v i = v i
  rw [zero_pow two_ne_zero, add_zero, Real.sqrt_one, mul_one, inv_one, one_mul]

theorem det_squashDerivative_pos {N : ℕ} (u : Fin N → ℝ) : 0 < (squashDerivative u).det := by
  have e : (squashDerivative u : (Fin N → ℝ) →ₗ[ℝ] Fin N → ℝ) =
      Matrix.toLin' (Matrix.diagonal fun i => ((1 + u i ^ 2) * Real.sqrt (1 + u i ^ 2))⁻¹) := by
    refine LinearMap.ext fun v => funext fun i => ?_
    rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal]
    rfl
  change 0 < LinearMap.det (squashDerivative u : (Fin N → ℝ) →ₗ[ℝ] Fin N → ℝ)
  rw [e, LinearMap.det_toLin', Matrix.det_diagonal]
  exact Finset.prod_pos fun i _ => inv_pos.2 (mul_pos (one_add_sq_pos _)
    (Real.sqrt_pos.2 (one_add_sq_pos _)))

theorem exists_germ {M : Type u} [TopologicalSpace M] {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (J : ModelWithCorners ℝ E H) [ChartedSpace H M]
    [IsManifold J ∞ M] {x : M} (hx : J.IsInteriorPoint x) {N : ℕ}
    (T : (Fin N → ℝ) ≃L[ℝ] E) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ g : C(Fin N → ℝ, M), IsOpenEmbedding g ∧ ∀ u,
      g u ∈ (chartAt H x).source ∧ J.IsInteriorPoint (g u) ∧
        extChartAt J x (g u) = extChartAt J x x + δ • T (squashChart N u) := by
  set y := extChartAt J x x with hy
  set c := chartAt H x with hc
  have hyc : J.symm y ∈ c.target := by
    have h : J.symm y = c x := by
      change J.symm (J (c x)) = c x
      exact J.left_inv _
    rw [h]
    exact c.map_source (mem_chart_source H x)
  set O : Set E := interior (range J) ∩ J.symm ⁻¹' c.target with hO
  have hOo : IsOpen O := isOpen_interior.inter (c.open_target.preimage J.continuous_symm)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hOo y ⟨hx, hyc⟩
  set L : ℝ := ‖(T : (Fin N → ℝ) →L[ℝ] E)‖ with hL
  have hL0 : 0 ≤ L := norm_nonneg _
  set δ : ℝ := ε / (L + 1) with hδ
  have hδ0 : 0 < δ := div_pos hε (by linarith)
  have hsmall : ∀ u, y + δ • T (squashChart N u) ∈ ball y ε := by
    intro u
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
    have h1 : ‖T (squashChart N u)‖ ≤ L :=
      ((T : (Fin N → ℝ) →L[ℝ] E).le_opNorm _).trans
        (mul_le_of_le_one_right hL0 (norm_squashChart_le N u))
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left h1 hδ0.le) ?_
    rw [hδ, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
    nlinarith
  set B : Set E := ball y ε with hB
  have hrange : ∀ v : B, J (J.symm v.1) = v.1 := fun v =>
    J.right_inv (interior_subset (hball v.2).1)
  let κ : C(B, M) := ⟨fun v => c.symm (J.symm v.1),
    c.continuousOn_symm.comp_continuous (J.continuous_symm.comp continuous_subtype_val)
      fun v => (hball v.2).2⟩
  have hκ : IsOpenEmbedding κ := by
    refine .of_continuous_injective_isOpenMap κ.continuous (fun v w h => ?_) fun U hU => ?_
    · have h' := c.symm.injOn (hball v.2).2 (hball w.2).2 h
      exact Subtype.ext (by rw [← hrange v, ← hrange w, h'])
    · have hU' : IsOpen (Subtype.val '' U : Set E) := isOpen_ball.isOpenMap_subtype_val U hU
      have himage : κ '' U = c.symm '' (J ⁻¹' (Subtype.val '' U)) := by
        ext m
        constructor
        · rintro ⟨v, hv, rfl⟩
          exact ⟨J.symm v.1, ⟨v, hv, (hrange v).symm⟩, rfl⟩
        · rintro ⟨h, ⟨v, hv, hvh⟩, rfl⟩
          refine ⟨v, hv, ?_⟩
          change c.symm (J.symm v.1) = c.symm h
          rw [hvh, J.left_inv]
      rw [himage]
      refine c.symm.isOpen_image_of_subset_source (hU'.preimage J.continuous) ?_
      intro h hh
      obtain ⟨v, -, hvh⟩ := hh
      have h' := (hball v.2).2
      rwa [mem_preimage, hvh, J.left_inv] at h'
  let A : (Fin N → ℝ) ≃ₜ E :=
    (T.toHomeomorph.trans (Homeomorph.smulOfNeZero δ hδ0.ne')).trans (Homeomorph.addLeft y)
  have hA : ∀ v, A v = y + δ • T v := fun _ => rfl
  let ρ : C(Fin N → ℝ, B) := ⟨fun u => ⟨A (squashChart N u), hsmall u⟩,
    (A.continuous.comp (isOpenEmbedding_squashChart N).continuous).subtype_mk _⟩
  have hρ : IsOpenEmbedding ρ :=
    (isOpen_ball.isOpenEmbedding_subtypeVal.of_comp_iff ρ).1
      (A.isOpenEmbedding.comp (isOpenEmbedding_squashChart N))
  refine ⟨δ, hδ0, κ.comp ρ, hκ.comp hρ, fun u => ?_⟩
  set v : B := ρ u with hv
  have hs : κ v ∈ c.source := c.map_target (hball v.2).2
  have hext : extChartAt J x (κ v) = v.1 := by
    change J (c (c.symm (J.symm v.1))) = v.1
    rw [c.right_inv (hball v.2).2, hrange v]
  refine ⟨hs, ?_, hext⟩
  refine (J.isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp) (chart_mem_atlas H x) hs).2 ?_
  have hsub : O ⊆ (c.extend J).target := by
    intro w hw
    rw [OpenPartialHomeomorph.extend_target]
    exact ⟨hw.2, interior_subset hw.1⟩
  have e : c.extend J (κ v) = v.1 := hext
  change c.extend J (κ v) ∈ interior (c.extend J).target
  rw [e]
  exact interior_maximal hsub hOo (hball v.2)

theorem relativeEquivChains_germ_eq_sign_smul {X : Type} [TopologicalSpace X] [T2Space X] {n : ℕ}
    (e : OpenPartialHomeomorph X (Fin (n + 1) → ℝ)) (g : C(Fin (n + 1) → ℝ, X))
    (hg : IsOpenEmbedding g) (hm : MapsTo g {0}ᶜ {g 0}ᶜ) (h0 : g 0 ∈ e.source)
    (L : (Fin (n + 1) → ℝ) →L[ℝ] Fin (n + 1) → ℝ) (hL : HasFDerivAt (e ∘ g) L 0)
    (hdet : L.det ≠ 0) :
    germClass g hm = (SignType.sign L.det : ℤ) •
      relativeEquivChains (TopCat.of X) ({g 0}ᶜ : Set X) (n + 1)
        (chartLocalClass (n + 1) e (g 0) h0) := by
  set e' := (hg.toOpenPartialHomeomorph g).symm with he'
  have hx' : g 0 ∈ e'.source := by
    change g 0 ∈ (hg.toOpenPartialHomeomorph g).target
    rw [hg.toOpenPartialHomeomorph_target]
    exact mem_range_self _
  have hinv : ∀ u, e' (g u) = u := fun u => hg.toOpenPartialHomeomorph_left_inv g
  have hinv' : ∀ p ∈ range g, g (e' p) = p := by
    rintro _ ⟨u, rfl⟩
    rw [hinv]
  set ψ := e.symm.trans e' with hψ
  have hz : e (g 0) ∈ ψ.source := by
    refine ⟨e.map_source h0, ?_⟩
    change e.symm (e (g 0)) ∈ e'.source
    rw [e.left_inv h0]
    exact hx'
  have hψ0 : ψ (e (g 0)) = 0 := by
    change e' (e.symm (e (g 0))) = 0
    rw [e.left_inv h0, hinv]
  let Le : (Fin (n + 1) → ℝ) ≃L[ℝ] Fin (n + 1) → ℝ :=
    (LinearMap.equivOfDetNeZero (L : (Fin (n + 1) → ℝ) →ₗ[ℝ] Fin (n + 1) → ℝ)
      hdet).toContinuousLinearEquiv
  have hLe : (Le : (Fin (n + 1) → ℝ) →L[ℝ] Fin (n + 1) → ℝ) = L :=
    ContinuousLinearMap.ext fun _ => rfl
  have hfd : HasFDerivAt ψ (Le.symm : (Fin (n + 1) → ℝ) →L[ℝ] Fin (n + 1) → ℝ) (e (g 0)) := by
    refine HasFDerivAt.of_local_left_inverse (f := e ∘ g) (ψ.continuousAt hz) ?_ ?_
    · rw [hψ0, hLe]
      exact hL
    · filter_upwards [ψ.open_source.mem_nhds hz] with z hz'
      have h1 : e.symm z ∈ range g := by
        have h2 := hz'.2
        change e.symm z ∈ (hg.toOpenPartialHomeomorph g).target at h2
        rwa [hg.toOpenPartialHomeomorph_target] at h2
      change e (g (e' (e.symm z))) = z
      rw [hinv' _ h1, e.right_inv hz'.1]
  have hdet' : (fderiv ℝ ψ (e (g 0))).det = L.det⁻¹ := by
    rw [hfd.fderiv]
    exact LinearEquiv.det_coe_symm Le.toLinearEquiv
  have h := Novikov.chartLocalClass_of_transition e e' (g 0) h0 hx' (by
    rw [← hψ, hdet']
    exact inv_ne_zero hdet)
  rw [← hψ, hdet'] at h
  have hs : (SignType.sign L.det⁻¹ : ℤ) = SignType.sign L.det := by
    rcases lt_or_gt_of_ne hdet with h | h
    · rw [sign_neg h, sign_neg (inv_lt_zero.2 h)]
    · rw [sign_pos h, sign_pos (inv_pos.2 h)]
  rw [hs] at h
  rw [← h]
  exact (relativeEquivChains_chartLocalClass (n + 1) g hg hm hx').symm

def simplexChain (n : ℕ) : Chains ℤ (Fin (n + 1) → ℝ) (n + 1) :=
  generator ⟨simplexCoord (n + 1), continuous_simplexCoord⟩

theorem boundary_simplexChain (n : ℕ) :
    boundary ℤ n (simplexChain n) ∈ supportedIn ℤ ({0}ᶜ : Set (Fin (n + 1) → ℝ)) n := by
  rw [simplexChain, boundary_generator]
  refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
    (generator_mem_supported fun b h => ?_)
  exact simplexCoord_ne_zero_of_mem_boundary (SimplexBoundary.facet_mem_boundary i b) h

theorem isUnit_of_simplexChain_mem {k : ℤ}
    (h : simplexChain 0 - k • modelChain 1 ∈ pointBoundaries (0 : Fin 1 → ℝ) 0) :
    IsUnit k := by
  classical
  let φ : Chains ℤ (Fin 1 → ℝ) 0 →ₗ[ℤ] ℤ :=
    Finsupp.linearCombination ℤ fun τ : SingularSimplex (Fin 1 → ℝ) 0 =>
      if 0 < τ (vertex 0) 0 then 1 else 0
  have hφ : ∀ τ : SingularSimplex (Fin 1 → ℝ) 0,
      φ (generator τ) = if 0 < τ (vertex 0) 0 then 1 else 0 := by
    intro τ
    have h := Finsupp.linearCombination_single ℤ
      (v := fun τ : SingularSimplex (Fin 1 → ℝ) 0 => if 0 < τ (vertex 0) 0 then (1 : ℤ) else 0)
      1 τ
    rw [one_smul] at h
    exact h
  obtain ⟨_, ⟨r, rfl⟩, s, hs, hrs⟩ := Submodule.mem_sup.1 h
  have hdd : boundary ℤ 0 (boundary ℤ (0 + 1) r) = 0 :=
    (singularComplex ℤ (Fin (0 + 1) → ℝ)).d_sq 0 r
  have hbd : boundary ℤ 0 s =
      boundary ℤ 0 (simplexChain 0) - k • boundary ℤ 0 (modelChain (0 + 1)) := by
    have h1 := congrArg (boundary ℤ 0) hrs
    rw [map_add, hdd] at h1
    exact ((zero_add _).symm.trans h1).trans ((map_sub _ _ _).trans
      (congrArg _ (map_zsmul _ _ _)))
  have hs0 : φ (boundary ℤ 0 s) = 0 := by
    have hsum : s = ∑ τ ∈ s.support, s τ • generator τ := by
      conv_lhs => rw [← Finsupp.sum_single s]
      refine Finset.sum_congr rfl fun τ _ => ?_
      exact (Finsupp.smul_single_one τ (s τ)).symm
    rw [hsum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun τ hτ => ?_
    have hτ0 : ∀ t, τ t 0 ≠ 0 := by
      intro t ht
      have h := (Finsupp.mem_supported ℤ s).1 hs hτ t
      refine h (funext fun i => ?_)
      rw [Subsingleton.elim i 0]
      exact ht
    have : PreconnectedSpace (Simplex 1) :=
      Subtype.preconnectedSpace
        (OAI.Analysis.FunctionSimplex.convex_stdSimplex ℝ (Fin 2)).isPreconnected
    have hc : Continuous fun t => τ t 0 := (continuous_apply 0).comp τ.continuous
    have hiff : ∀ a b : Simplex 1, (0 < τ a 0 ↔ 0 < τ b 0) := by
      have key : ∀ a b : Simplex 1, 0 < τ a 0 → 0 < τ b 0 := by
        intro a b ha
        refine lt_of_not_ge fun hb => ?_
        obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc ⟨b, hb⟩ ⟨a, ha.le⟩
        exact hτ0 t ht
      exact fun a b => ⟨key a b, key b a⟩
    rw [map_smul, map_smul, boundary_generator, map_sum, Fin.sum_univ_two, map_smul, map_smul,
      hφ, hφ]
    have e := if_congr (hiff (facet (0 : Fin 2) (vertex 0)) (facet (1 : Fin 2) (vertex 0)))
      (rfl : (1 : ℤ) = 1) (rfl : (0 : ℤ) = 0)
    change s τ • ((-1 : ℤ) ^ (0 : ℕ) • (if 0 < τ (facet (0 : Fin 2) (vertex 0)) 0 then (1 : ℤ) else 0) +
      (-1 : ℤ) ^ (1 : ℕ) • if 0 < τ (facet (1 : Fin 2) (vertex 0)) 0 then (1 : ℤ) else 0) = 0
    rw [e, pow_zero, pow_one, one_smul, neg_one_smul, add_neg_cancel, smul_zero]
  have h1 : φ (boundary ℤ 0 (simplexChain 0)) = k * φ (boundary ℤ 0 (modelChain 1)) := by
    have h2 := congrArg φ hbd
    rw [hs0, map_sub, map_zsmul, smul_eq_mul] at h2
    exact sub_eq_zero.1 h2.symm
  have h3 : IsUnit (φ (boundary ℤ 0 (simplexChain 0))) := by
    rw [simplexChain, boundary_generator, map_sum, Fin.sum_univ_two, map_smul, map_smul, hφ, hφ]
    have hv : ∀ i : Fin 2, ∀ a : Simplex 1, a.1 i = 0 →
        simplexCoord 1 a 0 = if i = 0 then (2 : ℝ)⁻¹ else -(2 : ℝ)⁻¹ := by
      intro i a ha
      have hsum : a.1 0 + a.1 1 = 1 := by
        have h := a.2.2
        rwa [Fin.sum_univ_two] at h
      have e : simplexCoord 1 a 0 = a.1 1 - 2⁻¹ := by
        change a.1 1 - (((1 : ℕ) : ℝ) + 1)⁻¹ = a.1 1 - 2⁻¹
        norm_num
      rw [e]
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      · rw [ite_eq_left rfl]
        have h : a.1 1 = 1 := by linarith
        rw [h]
        norm_num
      · rw [ite_eq_right (by decide), ha, zero_sub]
    have hf : ∀ i : Fin 2, (facet i (vertex (0 : Fin 1))).1 i = 0 := fun i =>
      SimplexCone.facet_apply_self i _
    have h0 := hv 0 _ (hf 0)
    have h1 := hv 1 _ (hf 1)
    rw [ite_eq_left rfl] at h0
    rw [ite_eq_right (by decide)] at h1
    change IsUnit ((-1 : ℤ) ^ (0 : ℕ) •
        (if 0 < simplexCoord 1 (facet (0 : Fin 2) (vertex 0)) 0 then (1 : ℤ) else 0) +
      (-1 : ℤ) ^ (1 : ℕ) •
        if 0 < simplexCoord 1 (facet (1 : Fin 2) (vertex 0)) 0 then (1 : ℤ) else 0)
    rw [h0, h1, ite_eq_left (by norm_num : (0 : ℝ) < 2⁻¹),
      ite_eq_right (by norm_num : ¬(0 : ℝ) < -2⁻¹), smul_zero, add_zero, pow_zero, one_smul]
    exact isUnit_one
  rw [h1] at h3
  exact isUnit_of_mul_isUnit_left h3

theorem exists_simplexSign (n : ℕ) :
    ∃ κ : ℤˣ, simplexChain n - (κ : ℤ) • modelChain (n + 1) ∈
      pointBoundaries (0 : Fin (n + 1) → ℝ) n := by
  have hm := boundary_modelChain n
  have hs := boundary_simplexChain n
  set k : ℤ := RealLocalHomology.Cycles.topEquiv (n + 1) (relativeClass (simplexChain n) hs)
    with hk
  have hstd : relativeClass (modelChain (n + 1)) hm = localStandardClass (n + 1) :=
    modelChain_class (n + 1)
  have he : relativeClass (simplexChain n) hs = k • relativeClass (modelChain (n + 1)) hm := by
    refine (RealLocalHomology.Cycles.topEquiv (n + 1)).injective ?_
    rw [map_zsmul, hstd, localStandardClass, LinearEquiv.apply_symm_apply, smul_eq_mul,
      mul_one]
  have hmem := mem_pointBoundaries_of_relativeClass_eq k hs hm he
  have hu : IsUnit k := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact isUnit_of_simplexChain_mem hmem
    · obtain ⟨_, f, hf⟩ := isLocalGenerator_simplexCoord hn
        ⟨simplexCoord (n + 1), continuous_simplexCoord⟩ fun _ => rfl
      change f (relativeClass (simplexChain n) hs) = 1 at hf
      rw [he, map_zsmul, smul_eq_mul] at hf
      exact IsUnit.of_mul_eq_one _ hf
  obtain ⟨κ, hκ⟩ := hu
  exact ⟨κ, by rw [hκ]; exact hmem⟩

def simplexSign (n : ℕ) : ℤˣ := (exists_simplexSign n).choose

theorem simplex_sub_germ_mem {M : Type u} [TopologicalSpace M] {E H : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] (J : ModelWithCorners ℝ E H)
    [ChartedSpace H M] {n : ℕ} (x : M) (T : (Fin (n + 1) → ℝ) ≃L[ℝ] E)
    (s : C(Simplex (n + 1), M)) {r : ℝ} (hr : 0 < r)
    (hs : ∀ a, s a ∈ (chartAt H x).source ∧
      extChartAt J x (s a) = extChartAt J x x + r • T (simplexCoord (n + 1) a))
    (g : C(Fin (n + 1) → ℝ, M)) {δ : ℝ} (hδ : 0 < δ)
    (hg : ∀ u, g u ∈ (chartAt H x).source ∧
      extChartAt J x (g u) = extChartAt J x x + δ • T (squashChart (n + 1) u)) :
    generator s - (simplexSign n : ℤ) • germChain g ∈ pointBoundaries x n := by
  have hgx : ∀ u, g u = x → u = 0 := by
    intro u hu
    have h := (hg u).2
    rw [hu, left_eq_add, smul_eq_zero] at h
    have h' := T.map_eq_zero_iff.1 (h.resolve_left hδ.ne')
    exact (isOpenEmbedding_squashChart (n + 1)).injective (h'.trans (squashChart_zero _).symm)
  set d : ℝ := min 1 (δ / (2 * r)) with hd
  have hd0 : 0 < d := lt_min one_pos (by positivity)
  have hd1 : d ≤ 1 := min_le_left _ _
  set c : ℝ := r * d / δ with hc
  have hc0 : 0 < c := div_pos (mul_pos hr hd0) hδ
  have hc1 : c < 1 := by
    have h : d * (2 * r) ≤ δ := by
      rw [← le_div_iff₀ (by positivity)]
      exact min_le_right _ _
    rw [hc, div_lt_one hδ]
    nlinarith
  have hcoord : ∀ a : Simplex (n + 1), ∀ i, |c * simplexCoord (n + 1) a i| < 1 := by
    intro a i
    have h0 : 0 ≤ a.1 i.succ := a.2.1 _
    have h1 : a.1 i.succ ≤ 1 := (OAI.Analysis.FunctionSimplex.mem_Icc_of_mem_stdSimplex a.2 _).2
    have h2 : (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) + 1)⁻¹ := by positivity
    have h3 : (((n + 1 : ℕ) : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
    have h4 : |simplexCoord (n + 1) a i| ≤ 1 := by
      change |a.1 i.succ - (((n + 1 : ℕ) : ℝ) + 1)⁻¹| ≤ 1
      rw [abs_le]
      constructor <;> linarith
    rw [abs_mul, abs_of_pos hc0]
    exact lt_of_le_of_lt (mul_le_of_le_one_right hc0.le h4) hc1
  obtain ⟨S, hS0, hSc⟩ := exists_shrink (n + 1) d hd0.le hd1
  set m : C(Simplex (n + 1), Simplex (n + 1)) := S.comp (sliceSimplex 1 (n + 1)) with hm
  have hmc : ∀ a, simplexCoord (n + 1) (m a) = d • simplexCoord (n + 1) a := by
    intro a
    change simplexCoord (n + 1) (S (1, a)) = _
    rw [hSc, Set.Icc.coe_one, one_mul, sub_sub_cancel]
  have h₁ : generator s - generator (s.comp m) ∈ pointBoundaries x n := by
    have hhom : ∀ t, ∀ a ∈ SimplexBoundary.boundary (n + 1),
        (s.comp S) (t, a) ∈ ({x}ᶜ : Set M) := by
      intro t a ha h
      have hpos : 0 < 1 - (t : ℝ) * (1 - d) := by
        have h0 := t.2.1
        have h1 := t.2.2
        nlinarith
      have hx' : extChartAt J x (s (S (t, a))) = extChartAt J x x := congrArg _ h
      rw [(hs _).2, hSc, map_smul, smul_smul, add_eq_left, smul_eq_zero] at hx'
      rcases hx' with h' | h'
      · exact (mul_pos hr hpos).ne' h'
      · exact simplexCoord_ne_zero_of_mem_boundary ha (T.map_eq_zero_iff.1 h')
    have h := sub_mem_of_homotopy (s.comp S) hhom
    have e0 : (s.comp S).comp (sliceSimplex 0 (n + 1)) = s :=
      ContinuousMap.ext fun a => congrArg s (hS0 a)
    rw [e0] at h
    exact h
  have hθc : Continuous fun a : Simplex (n + 1) =>
      (squashChart (n + 1)).symm (c • simplexCoord (n + 1) a) :=
    (squashChart (n + 1)).continuousOn_symm.comp_continuous
      (continuous_simplexCoord.const_smul c) fun a i _ => hcoord a i
  let θ : C(Simplex (n + 1), Fin (n + 1) → ℝ) := ⟨_, hθc⟩
  have hθ : ∀ a, squashChart (n + 1) (θ a) = c • simplexCoord (n + 1) a := fun a =>
    (squashChart (n + 1)).right_inv fun i _ => hcoord a i
  have hsθ : s.comp m = g.comp θ := by
    refine ContinuousMap.ext fun a => ?_
    refine (extChartAt J x).injOn ?_ ?_ ?_
    · rw [extChartAt_source]
      exact (hs (m a)).1
    · rw [extChartAt_source]
      exact (hg (θ a)).1
    change extChartAt J x (s (m a)) = extChartAt J x (g (θ a))
    rw [(hs (m a)).2, (hg (θ a)).2, hθ, hmc, map_smul, map_smul, smul_smul, smul_smul, hc,
      mul_div_cancel₀ _ hδ.ne']
  set sc : C(Simplex (n + 1), Fin (n + 1) → ℝ) :=
    ⟨simplexCoord (n + 1), continuous_simplexCoord⟩ with hscdef
  have h₂ : generator (g.comp θ) - generator (g.comp sc) ∈ pointBoundaries x n := by
    let K : C(I × Simplex (n + 1), Fin (n + 1) → ℝ) :=
      ⟨fun p => (1 - (p.1 : ℝ)) • θ p.2 + (p.1 : ℝ) • simplexCoord (n + 1) p.2,
        ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
          (θ.continuous.comp continuous_snd)).add
          ((continuous_subtype_val.comp continuous_fst).smul
            (continuous_simplexCoord.comp continuous_snd))⟩
    have hhom : ∀ t, ∀ a ∈ SimplexBoundary.boundary (n + 1),
        (g.comp K) (t, a) ∈ ({x}ᶜ : Set M) := by
      intro t a ha h
      have h0 : (1 - (t : ℝ)) • θ a + (t : ℝ) • simplexCoord (n + 1) a = 0 := hgx _ h
      refine simplexCoord_ne_zero_of_mem_boundary ha (funext fun i => ?_)
      have hi : (1 - (t : ℝ)) * θ a i + (t : ℝ) * simplexCoord (n + 1) a i = 0 := congrFun h0 i
      have hθi : θ a i = (c / Real.sqrt (1 - (c * simplexCoord (n + 1) a i) ^ 2)) *
          simplexCoord (n + 1) a i := by
        change unsquash (c * simplexCoord (n + 1) a i) = _
        rw [unsquash, div_mul_eq_mul_div]
        try rw [hc]
        ring
      set p : ℝ := c / Real.sqrt (1 - (c * simplexCoord (n + 1) a i) ^ 2) with hp
      have hp0 : 0 < p := div_pos hc0 (Real.sqrt_pos.2 (one_sub_sq_pos (hcoord a i)))
      rw [hθi] at hi
      have hpos : 0 < (1 - (t : ℝ)) * p + t := by
        have h0 := t.2.1
        have h1 := t.2.2
        rcases lt_or_eq_of_le h1 with h | h
        · have := mul_pos (sub_pos.2 h) hp0
          linarith
        · rw [h]
          norm_num
      have h2 : ((1 - (t : ℝ)) * p + t) * simplexCoord (n + 1) a i = 0 := by
        linear_combination hi
      exact (mul_eq_zero.1 h2).resolve_left hpos.ne'
    have h := sub_mem_of_homotopy (g.comp K) hhom
    have e0 : (g.comp K).comp (sliceSimplex 0 (n + 1)) = g.comp θ := by
      refine ContinuousMap.ext fun a => congrArg g ?_
      change (1 - ((0 : I) : ℝ)) • θ a + ((0 : I) : ℝ) • simplexCoord (n + 1) a = θ a
      rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
    have e1 : (g.comp K).comp (sliceSimplex 1 (n + 1)) = g.comp sc := by
      refine ContinuousMap.ext fun a => congrArg g ?_
      change (1 - ((1 : I) : ℝ)) • θ a + ((1 : I) : ℝ) • simplexCoord (n + 1) a =
        simplexCoord (n + 1) a
      rw [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
    rwa [e0, e1] at h
  have h₃ : push ℤ g (n + 1) (simplexChain n - (simplexSign n : ℤ) • modelChain (n + 1)) ∈
      pointBoundaries x n :=
    push_mem_pointBoundaries g hgx (exists_simplexSign n).choose_spec
  rw [map_sub, map_zsmul, simplexChain, push_generator] at h₃
  rw [hsθ] at h₁
  have h := add_mem (add_mem h₁ h₂) h₃
  rw [sub_add_sub_cancel, sub_add_sub_cancel] at h
  exact h

theorem compatibleLocalClasses_of_charts {M : Type} [TopologicalSpace M] [T2Space M] {N : ℕ}
    (o : ∀ x : M, Relative.Homology ℤ ({x}ᶜ : Set M) N)
    (h : ∀ x : M, ∃ e : OpenPartialHomeomorph M (Fin N → ℝ), x ∈ e.source ∧ ∃ c : ℤ,
      ∀ᶠ y in 𝓝 x, ∀ hy : y ∈ e.source, o y =
        c • relativeEquivChains (TopCat.of M) ({y}ᶜ : Set M) N (chartLocalClass N e y hy)) :
    CompatibleLocalClasses N o := by
  intro x
  obtain ⟨e, hx, c, hc⟩ := h x
  refine ⟨e.source ∩ {y | ∀ hy : y ∈ e.source, o y =
      c • relativeEquivChains (TopCat.of M) ({y}ᶜ : Set M) N (chartLocalClass N e y hy)},
    inter_mem (e.open_source.mem_nhds hx) hc, fun C hCV hC => ?_⟩
  have hCs : C ⊆ e.source := fun y hy => (hCV hy).1
  refine ⟨c • relativeEquivChains (TopCat.of M) Cᶜ N
    (ManifoldCompactSupport.Cycles.realChartCompactSupportClass N (X := TopCat.of M)
      e C hC hCs), fun y hy => ?_⟩
  have ht := relativeEquivChains_toPoint N C y hy
    (ManifoldCompactSupport.Cycles.realChartCompactSupportClass N (X := TopCat.of M) e C hC hCs)
  rw [map_zsmul, (hCV hy).2 (hCs hy), ht]
  refine congrArg (fun a => c • relativeEquivChains (TopCat.of M) ({y}ᶜ : Set M) N a) ?_
  rw [ManifoldCompactSupport.Cycles.realChartCompactSupportClass_atPoint,
    ← chartLocalClass_eq_coordinate N e y (hCs hy)]

end Novikov.WallSurgery.Odd
