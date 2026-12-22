module

public import Novikov.WallSurgery.Even.SimplexGenerator
public import Novikov.WallSurgery.Even.Intersections
public import Novikov.LefschetzDuality.Statements

@[expose] public section

noncomputable section

open Set Function Metric Filter Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Topology.SingularHomology.BarycentricSubdivision
open OAI.Topology.HomotopyGroup
open Novikov.LefschetzDuality
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Even

universe u v

section Excision

variable {E : Type u} {M : Type v} [TopologicalSpace E] [TopologicalSpace M] [T1Space E]
  [T1Space M]

omit [T1Space M] in
theorem push_mem_of_mem {n : ℕ} {f : C(E, M)} {V : Set E} (hV : IsOpen V) (hinj : InjOn f V)
    {e : E} (he : e ∈ V) {y : Chains ℤ E (n + 1)} (hyV : y ∈ supportedIn ℤ V (n + 1))
    (hy : y ∈ LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ ({e}ᶜ : Set E) (n + 1)) :
    push ℤ f (n + 1) y ∈
      LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ ({f e}ᶜ : Set M) (n + 1) := by
  set j : C(V, E) := ⟨Subtype.val, continuous_subtype_val⟩ with hj
  have hjo : IsOpenEmbedding j := hV.isOpenEmbedding_subtypeVal
  have hcover : range j ∪ ({e}ᶜ : Set E) = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x = e
    · exact Or.inl ⟨⟨e, he⟩, hx.symm⟩
    · exact Or.inr hx
  obtain ⟨y₀, -, hy₀⟩ : y ∈ (supportedIn ℤ (univ : Set V) (n + 1)).map (push ℤ j (n + 1)) := by
    rw [map_supportedIn ℤ j IsInducing.subtypeVal, image_univ,
      show range j = V from Subtype.range_val]
    exact hyV
  have hm : MapsTo j (j ⁻¹' {e}ᶜ) ({e}ᶜ : Set E) := mapsTo_preimage _ _
  set ρ := Relative.inducedMap ℤ (j ⁻¹' {e}ᶜ) ({e}ᶜ : Set E) j hm with hρ
  have hq : ρ.QuasiIso := Relative.excision ℤ j isOpen_compl_singleton hjo hcover
  obtain ⟨a, ⟨w, rfl⟩, r, hr, hab⟩ := Submodule.mem_sup.1 hy
  have hrel : (supportedComplex ℤ (j ⁻¹' {e}ᶜ)).projection.f (n + 1) y₀ ∈
      (Relative.complex ℤ (j ⁻¹' {e}ᶜ)).cycles (n + 1) := by
    refine (Subcomplex.projection_mem_cycles _).2 ?_
    change boundary ℤ n y₀ ∈ supportedIn ℤ (j ⁻¹' {e}ᶜ) n
    refine supportedIn_preimage ℤ j IsEmbedding.subtypeVal _ ?_
    rw [push_boundary, hy₀, ← hab, map_add,
      show boundary ℤ n (boundary ℤ (n + 1) w) = 0 from (singularComplex ℤ E).d_sq n w, zero_add]
    exact (supportedComplex ℤ ({e}ᶜ : Set E)).d_mem hr
  have h0 : ρ.homologyMap (n + 1)
      ((Relative.complex ℤ (j ⁻¹' {e}ᶜ)).cycleClass _ hrel) = 0 := by
    rw [ρ.homologyMap_cycleClass]
    refine (Complex.cycleClass_eq_zero_iff _ _).2 ?_
    change (supportedComplex ℤ ({e}ᶜ : Set E)).projection.f (n + 1) (push ℤ j (n + 1) y₀) ∈ _
    rw [hy₀]
    refine (Subcomplex.projection_mem_boundaries _).2 ⟨w, ?_⟩
    change y - boundary ℤ (n + 1) w ∈ supportedIn ℤ ({e}ᶜ : Set E) (n + 1)
    rwa [← hab, add_sub_cancel_left]
  have h1 := (Complex.cycleClass_eq_zero_iff _ _).1 ((hq (n + 1)).1 (h0.trans (map_zero _).symm))
  obtain ⟨(w₀ : Chains ℤ V (n + 2)), hw₀⟩ := (Subcomplex.projection_mem_boundaries _).1 h1
  change y₀ - boundary ℤ (n + 1) w₀ ∈ supportedIn ℤ (j ⁻¹' {e}ᶜ) (n + 1) at hw₀
  have himage : push ℤ (f.comp j) (n + 1) (y₀ - boundary ℤ (n + 1) w₀) ∈
      supportedIn ℤ ({f e}ᶜ : Set M) (n + 1) := by
    refine push_supportedIn ℤ (f.comp j) (A := j ⁻¹' {e}ᶜ)
      (U := ({f e}ᶜ : Set M)) (fun x hx h => hx ?_) _ hw₀
    exact hinj x.2 he h
  refine Submodule.mem_sup.2 ⟨_, ⟨push ℤ (f.comp j) (n + 2) w₀, rfl⟩, _, himage, ?_⟩
  rw [← push_boundary, ← map_add, add_sub_cancel, ← push_comp, hy₀]

end Excision

section Generator

variable {Y : Type u} [TopologicalSpace Y]

theorem isLocalGenerator_units_smul {n : ℕ} {x : Y} {c : Chains ℤ Y n} (s : ℤˣ)
    (h : IsLocalGenerator n x c) : IsLocalGenerator n x ((s : ℤ) • c) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · rwa [Units.val_one, one_smul]
  · obtain ⟨hc, ε, hε⟩ := h
    have e : (supportedComplex ℤ ({x}ᶜ : Set Y)).projection.f n (((-1 : ℤˣ) : ℤ) • c) =
        -(supportedComplex ℤ ({x}ᶜ : Set Y)).projection.f n c := by
      rw [Units.val_neg, Units.val_one, neg_one_smul]
      exact map_neg _ _
    have hc' : (supportedComplex ℤ ({x}ᶜ : Set Y)).projection.f n (((-1 : ℤˣ) : ℤ) • c) ∈
        (Relative.complex ℤ ({x}ᶜ : Set Y)).cycles n := e ▸ neg_mem hc
    refine ⟨hc', ε.trans (LinearEquiv.neg ℤ), ?_⟩
    have h1 : (Relative.complex ℤ ({x}ᶜ : Set Y)).cycleClass _ hc' =
        -(Relative.complex ℤ ({x}ᶜ : Set Y)).cycleClass _ hc :=
      (congrArg ((Relative.complex ℤ ({x}ᶜ : Set Y)).quotientMap n)
        (show (⟨_, hc'⟩ : (Relative.complex ℤ ({x}ᶜ : Set Y)).cycles n) = -⟨_, hc⟩ from
          Subtype.ext e)).trans (map_neg _ _)
    change -ε ((Relative.complex ℤ ({x}ᶜ : Set Y)).cycleClass _ hc') = 1
    rw [h1, map_neg, neg_neg, hε]

theorem exists_shrink (n : ℕ) (d : ℝ) (hd0 : 0 ≤ d) (hd1 : d ≤ 1) :
    ∃ H : C(I × Simplex n, Simplex n), (∀ a, H (0, a) = a) ∧
      ∀ t a, simplexCoord n (H (t, a)) = (1 - (t : ℝ) * (1 - d)) • simplexCoord n a := by
  have hs : ∀ (t : I), 0 ≤ 1 - (t : ℝ) * (1 - d) ∧ 1 - (t : ℝ) * (1 - d) ≤ 1 := by
    intro t
    have h0 := t.2.1
    have h1 := t.2.2
    constructor <;> nlinarith
  have hex : ∀ p : I × Simplex n, ∃ b : Simplex n,
      simplexCoord n b = (1 - (p.1 : ℝ) * (1 - d)) • simplexCoord n p.2 := fun p =>
    exists_simplexCoord_eq_smul p.2 (hs p.1).1
      ((mul_le_of_le_one_left (RadialPair.Simplex.gauge_nonneg p.2) (hs p.1).2).trans
        (RadialPair.Simplex.gauge_le_one p.2))
  choose H hH using hex
  have hc : Continuous H := by
    refine Continuous.subtype_mk (p := fun a : Fin (n + 1) → ℝ =>
      a ∈ OAI.Analysis.FunctionSimplex.stdSimplex ℝ (Fin (n + 1)))
      (f := fun q => (H q).1) (continuous_pi fun k => ?_) (fun q => (H q).2)
    have e : (fun q => (H q).1 k) = fun q : I × Simplex n => ((n : ℝ) + 1)⁻¹ +
        (1 - (q.1 : ℝ) * (1 - d)) * coordShift (simplexCoord n q.2) k := funext fun q => by
      rw [simplex_apply_eq (H q) k, hH q, coordShift_smul]
    rw [e]
    have hk : Continuous fun v : Fin n → ℝ => coordShift v k := by
      refine Fin.cases ?_ (fun i => ?_) k
      · change Continuous fun v : Fin n → ℝ => -∑ i, v i
        fun_prop
      · exact continuous_apply i
    exact continuous_const.add ((continuous_const.sub
      ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).mul
      (hk.comp (continuous_simplexCoord.comp continuous_snd)))
  refine ⟨⟨H, hc⟩, fun a => simplexCoord_injective ?_, fun t a => hH (t, a)⟩
  change simplexCoord n (H (0, a)) = _
  rw [hH, Set.Icc.coe_zero, zero_mul, sub_zero, one_smul]

end Generator

section Chart

variable {M : Type u} [TopologicalSpace M] [T2Space M] {E H : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [TopologicalSpace H] (J : ModelWithCorners ℝ E H) [ChartedSpace H M]

theorem isLocalGenerator_chart {n : ℕ} (hn : 1 ≤ n) (e : (Fin (n + 1) → ℝ) ≃L[ℝ] E) {x : M}
    (hx : J.IsInteriorPoint x) (μ : C(Simplex (n + 1), M)) {r : ℝ} (hr : 0 < r)
    (hμ : ∀ a, μ a ∈ (chartAt H x).source ∧
      extChartAt J x (μ a) = extChartAt J x x + r • e (simplexCoord (n + 1) a)) :
    IsLocalGenerator (n + 1) x (generator μ) := by
  set y := extChartAt J x x with hy
  set c := chartAt H x with hc
  have hyi : y ∈ interior (range J) := hx
  have hyc : J.symm y ∈ c.target := by
    have h : J.symm y = c x := by
      change J.symm (J (c x)) = c x
      exact J.left_inv _
    rw [h]
    exact c.map_source (mem_chart_source H x)
  obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ball y ε ⊆ interior (range J) ∩ J.symm ⁻¹' c.target :=
    Metric.isOpen_iff.1 (isOpen_interior.inter (c.open_target.preimage J.continuous_symm)) y
      ⟨hyi, hyc⟩
  set B : Set E := ball y ε with hB
  have hrange : ∀ v : B, J (J.symm v.1) = v.1 := fun v =>
    J.right_inv (interior_subset (hball v.2).1)
  let κ : C(B, M) := ⟨fun v => c.symm (J.symm v.1),
    c.continuousOn_symm.comp_continuous (J.continuous_symm.comp continuous_subtype_val)
      fun v => (hball v.2).2⟩
  have hκ : IsOpenEmbedding κ := by
    refine .of_continuous_injective_isOpenMap κ.continuous (fun v w h => ?_) fun O hO => ?_
    · have h' := c.symm.injOn (hball v.2).2 (hball w.2).2 h
      exact Subtype.ext (by rw [← hrange v, ← hrange w, h'])
    · have hO' : IsOpen (Subtype.val '' O : Set E) := isOpen_ball.isOpenMap_subtype_val O hO
      have himage : κ '' O = c.symm '' (J ⁻¹' (Subtype.val '' O)) := by
        ext m
        constructor
        · rintro ⟨v, hv, rfl⟩
          exact ⟨J.symm v.1, ⟨v, hv, (hrange v).symm⟩, rfl⟩
        · rintro ⟨h, ⟨v, hv, hvh⟩, rfl⟩
          refine ⟨v, hv, ?_⟩
          change c.symm (J.symm v.1) = c.symm h
          rw [hvh, J.left_inv]
      rw [himage]
      refine c.isOpen_image_symm_of_subset_target (hO'.preimage J.continuous) fun h hh => ?_
      obtain ⟨v, -, hvh⟩ := hh
      have h' := (hball v.2).2
      change J.symm v.1 ∈ c.target at h'
      rwa [hvh, J.left_inv] at h'
  set L : ℝ := ‖(e : (Fin (n + 1) → ℝ) →L[ℝ] E)‖ with hL
  have hL0 : 0 ≤ L := norm_nonneg _
  set d : ℝ := min 1 (ε / (2 * (r * L + 1))) with hd
  have hrL : 0 < r * L + 1 := by positivity
  have hd0 : 0 < d := lt_min one_pos (by positivity)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hcoord : ∀ a : Simplex (n + 1), ‖simplexCoord (n + 1) a‖ ≤ 1 := by
    intro a
    refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
    have h0 : 0 ≤ a.1 i.succ := a.2.1 _
    have h1 : a.1 i.succ ≤ 1 := (OAI.Analysis.FunctionSimplex.mem_Icc_of_mem_stdSimplex a.2 _).2
    have h2 : (0 : ℝ) ≤ (((n + 1 : ℕ) : ℝ) + 1)⁻¹ := by positivity
    have h3 : (((n + 1 : ℕ) : ℝ) + 1)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))
    change ‖a.1 i.succ - (((n + 1 : ℕ) : ℝ) + 1)⁻¹‖ ≤ 1
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  have hsmall : ∀ a : Simplex (n + 1),
      y + (r * d) • e (simplexCoord (n + 1) a) ∈ B := by
    intro a
    rw [hB, mem_ball_iff_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hr.le hd0.le)]
    have h1 : ‖e (simplexCoord (n + 1) a)‖ ≤ L :=
      ((e : (Fin (n + 1) → ℝ) →L[ℝ] E).le_opNorm _).trans
        (mul_le_of_le_one_right hL0 (hcoord a))
    have h2 : d * (2 * (r * L + 1)) ≤ ε := by
      rw [← le_div_iff₀ (by positivity)]
      exact min_le_right _ _
    have h3 : r * d * ‖e (simplexCoord (n + 1) a)‖ ≤ r * d * L :=
      mul_le_mul_of_nonneg_left h1 (mul_nonneg hr.le hd0.le)
    nlinarith
  obtain ⟨S, hS0, hSc⟩ := exists_shrink (n + 1) d hd0.le hd1
  set m : C(Simplex (n + 1), Simplex (n + 1)) := S.comp (sliceSimplex 1 (n + 1)) with hm
  have hmc : ∀ a, simplexCoord (n + 1) (m a) = d • simplexCoord (n + 1) a := by
    intro a
    change simplexCoord (n + 1) (S (1, a)) = _
    rw [hSc, Set.Icc.coe_one, one_mul, sub_sub_cancel]
  let τ₀ : C(Simplex (n + 1), Fin (n + 1) → ℝ) :=
    ⟨simplexCoord (n + 1), continuous_simplexCoord⟩
  have h₀ : IsLocalGenerator (n + 1) (0 : Fin (n + 1) → ℝ) (generator τ₀) :=
    isLocalGenerator_simplexCoord hn τ₀ fun _ => rfl
  have hface : ∀ (i : Fin (n + 2)) (b : Simplex n), simplexCoord (n + 1) (facet i b) ≠ 0 :=
    fun i b => simplexCoord_ne_zero_of_mem_boundary (SimplexBoundary.facet_mem_boundary i b)
  let A : (Fin (n + 1) → ℝ) ≃ₜ E :=
    (e.toHomeomorph.trans (Homeomorph.smulOfNeZero (r * d) (mul_pos hr hd0).ne')).trans
      (Homeomorph.addLeft y)
  have hA : ∀ v, A v = y + (r * d) • e v := fun _ => rfl
  let τB : C(Simplex (n + 1), B) :=
    ⟨fun a => ⟨A (simplexCoord (n + 1) a), hsmall a⟩,
      (A.continuous.comp continuous_simplexCoord).subtype_mk _⟩
  have h₁ : IsLocalGenerator (n + 1) (A 0) (push ℤ (A : C(Fin (n + 1) → ℝ, E)) (n + 1)
      (generator τ₀)) := by
    exact (localGenerator_push (j := (A : C(Fin (n + 1) → ℝ, E))) A.isOpenEmbedding h₀.1).1 h₀
  have hA0 : A 0 = y := by rw [hA, map_zero, smul_zero, add_zero]
  have hyB : y ∈ B := mem_ball_self hε
  let ι : C(B, E) := ⟨Subtype.val, continuous_subtype_val⟩
  have hτrel : (supportedComplex ℤ ({⟨y, hyB⟩}ᶜ : Set B)).projection.f (n + 1) (generator τB) ∈
      (Relative.complex ℤ ({⟨y, hyB⟩}ᶜ : Set B)).cycles (n + 1) := by
    refine (Subcomplex.projection_mem_cycles _).2 ?_
    change boundary ℤ n (generator τB) ∈ supportedIn ℤ ({⟨y, hyB⟩}ᶜ : Set B) n
    rw [boundary_generator]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (generator_mem_supported fun b h => hface i b ?_)
    have h' : A (simplexCoord (n + 1) (facet i b)) = A 0 := by
      rw [hA0]
      exact congrArg Subtype.val h
    exact A.injective h'
  have h₂ : IsLocalGenerator (n + 1) (⟨y, hyB⟩ : B) (generator τB) := by
    refine (localGenerator_push (j := ι) isOpen_ball.isOpenEmbedding_subtypeVal hτrel).2 ?_
    rw [hA0, push_generator] at h₁
    rw [push_generator]
    exact h₁
  have h₃ := (localGenerator_push hκ hτrel).1 h₂
  have hκy : κ ⟨y, hyB⟩ = x := by
    change c.symm (J.symm (J (c x))) = x
    rw [J.left_inv, c.left_inv (mem_chart_source H x)]
  have hκτ : κ.comp τB = μ.comp m := by
    refine ContinuousMap.ext fun a => ?_
    change c.symm (J.symm (y + (r * d) • e (simplexCoord (n + 1) a))) = μ (m a)
    have h := (hμ (m a)).2
    rw [hmc, map_smul, smul_smul] at h
    rw [← h]
    change c.symm (J.symm (J (c (μ (m a))))) = _
    rw [J.left_inv, c.left_inv (hμ (m a)).1]
  rw [hκy, push_generator, hκτ] at h₃
  refine localGenerator_congr ?_ h₃
  have hhom : ∀ t, ∀ a ∈ SimplexBoundary.boundary (n + 1), (μ.comp S) (t, a) ∈ ({x}ᶜ : Set M) := by
    intro t a ha h
    have hs : 0 < 1 - (t : ℝ) * (1 - d) := by
      have h0 := t.2.1
      have h1 := t.2.2
      nlinarith
    have hx' : extChartAt J x (μ (S (t, a))) = y := congrArg _ h
    rw [(hμ _).2, hSc, map_smul, smul_smul, add_eq_left, smul_eq_zero] at hx'
    rcases hx' with h' | h'
    · exact (mul_pos hr hs).ne' h'
    · exact simplexCoord_ne_zero_of_mem_boundary ha (e.map_eq_zero_iff.1 h')
  have h := sub_mem_of_homotopy (μ.comp S) hhom
  have e0 : (μ.comp S).comp (sliceSimplex 0 (n + 1)) = μ :=
    ContinuousMap.ext fun a => congrArg μ (hS0 a)
  rw [e0] at h
  exact h

end Chart

section Fundamental

variable {π : Type} [Group π] {E : Type u} {M : Type v} [TopologicalSpace E] [TopologicalSpace M]
  [T2Space M] [MulAction π E] [ContinuousConstSMul π E] {f : C(E, M)}

theorem push_sub_mem_of_sum (hf : IsQuotientCoveringMap f π) {n : ℕ}
    (z : Chains ℤ E (n + 1)) (μ : C(Simplex (n + 1), E)) (e : E) (s : ℤˣ)
    (hz : (supportedComplex ℤ ({f e}ᶜ : Set M)).projection.f (n + 1) (push ℤ f (n + 1) z) ∈
      (Relative.complex ℤ ({f e}ᶜ : Set M)).cycles (n + 1))
    (hfibre : ∀ a, f (μ a) = f e → μ a = e)
    (hμ : (supportedComplex ℤ ({f e}ᶜ : Set M)).projection.f (n + 1) (generator (f.comp μ)) ∈
      (Relative.complex ℤ ({f e}ᶜ : Set M)).cycles (n + 1))
    (hsum : ∀ᶠ S : Finset π in atTop,
      ∑ g ∈ S, push ℤ (translate π g) (n + 1) z - (s : ℤ) • generator μ ∈
        LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ ({e}ᶜ : Set E) (n + 1)) :
    push ℤ f (n + 1) z - (s : ℤ) • generator (f.comp μ) ∈
      LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ ({f e}ᶜ : Set M) (n + 1) := by
  classical
  have : T2Space E := ⟨fun a b hab => by
    by_cases h : f a = f b
    · exact hf.isCoveringMap.isSeparatedMap a b h hab
    · obtain ⟨U, V, hU, hV, ha, hb, hd⟩ := t2_separation h
      exact ⟨f ⁻¹' U, f ⁻¹' V, hU.preimage f.continuous, hV.preimage f.continuous, ha, hb,
        hd.preimage f⟩⟩
  have hfg : ∀ (g : π) y, f (g • y) = f y := fun g y => hf.apply_eq_iff_mem_orbit.2 ⟨g, rfl⟩
  obtain ⟨V, hVo, heV, hinj, hdisj⟩ : ∃ V : Set E, IsOpen V ∧ e ∈ V ∧ InjOn f V ∧
      ∀ (g h : π) (a b : E), a ∈ V → b ∈ V → g • a = h • b → g = h := by
    obtain ⟨U, hU, hdis⟩ := hf.disjoint e
    obtain ⟨φ, heφ, hφ⟩ := hf.isCoveringMap.isLocalHomeomorph e
    refine ⟨interior U ∩ φ.source, isOpen_interior.inter φ.open_source,
      ⟨mem_interior_iff_mem_nhds.2 hU, heφ⟩, ?_, fun g h a b ha hb hab => ?_⟩
    · rw [hφ]
      exact φ.injOn.mono inter_subset_right
    · have h1 : (h⁻¹ * g) • a = b := by rw [mul_smul, hab, inv_smul_smul]
      have h2 : h⁻¹ * g = 1 :=
        hdis _ ⟨b, ⟨a, interior_subset ha.1, h1⟩, interior_subset hb.1⟩
      exact (inv_mul_eq_one.1 h2).symm
  set x := f e with hx
  set W := ⋃ g : π, (translate π g : C(E, E)) '' V with hW
  have hWo : IsOpen W :=
    isOpen_iUnion fun g => (Homeomorph.smul (α := E) g).isOpenMap V hVo
  have hQo : IsOpen (f ⁻¹' {x}ᶜ) := isOpen_compl_singleton.preimage f.continuous
  have hcover : W ∪ f ⁻¹' {x}ᶜ = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : f y = x
    · obtain ⟨g, hg⟩ := hf.apply_eq_iff_mem_orbit.1 hy
      exact Or.inl (mem_iUnion.2 ⟨g, e, heV, hg⟩)
    · exact Or.inr hy
  have hcoverμ : generator (R := ℤ) μ ∈ supportedIn ℤ (V ∪ f ⁻¹' {x}ᶜ) (n + 1) := by
    refine generator_mem_supported fun a => ?_
    by_cases ha : f (μ a) = x
    · exact Or.inl (hfibre a ha ▸ heV)
    · exact Or.inr ha
  obtain ⟨k, hk⟩ := eventually_iterate_two ℤ (n := n + 1) (c := z) hWo hQo
    (by rw [hcover]; exact mem_supportedIn_univ _)
  obtain ⟨k', hk'⟩ := eventually_iterate_two ℤ (n := n + 1) (c := generator μ) hVo hQo hcoverμ
  have hz' : iterate ℤ (k + k') (n + 1) z ∈
      supportedIn ℤ W (n + 1) ⊔ supportedIn ℤ (f ⁻¹' {x}ᶜ) (n + 1) := by
    rw [Nat.add_comm k k', LefschetzDuality.iterate_add]
    exact iterate_two_mono ℤ k' hk
  have hμ' : iterate ℤ (k + k') (n + 1) (generator μ) ∈
      supportedIn ℤ V (n + 1) ⊔ supportedIn ℤ (f ⁻¹' {x}ᶜ) (n + 1) := by
    rw [LefschetzDuality.iterate_add]
    exact iterate_two_mono ℤ k hk'
  set K := k + k' with hK
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.1 hz'
  obtain ⟨α, hα, β, hβ, hαβ⟩ := Submodule.mem_sup.1 hμ'
  have hsheet : ∀ τ ∈ a.support, ∃ g : π, ∀ t, g • τ t ∈ V := by
    intro τ hτ
    have hτW : ∀ t, τ t ∈ W := (Finsupp.mem_supported ℤ a).1 ha hτ
    obtain ⟨g, v, hv, hgv⟩ := mem_iUnion.1 (hτW (vertex 0))
    have : PreconnectedSpace (Simplex (n + 1)) :=
      Subtype.preconnectedSpace
        (OAI.Analysis.FunctionSimplex.convex_stdSimplex ℝ (Fin (n + 2))).isPreconnected
    set P := τ ⁻¹' ((translate π g : C(E, E)) '' V) with hP
    set Q := τ ⁻¹' (⋃ h : π, ⋃ _ : h ≠ g, (translate π h : C(E, E)) '' V) with hQ
    have hPo : IsOpen P := ((Homeomorph.smul (α := E) g).isOpenMap V hVo).preimage τ.continuous
    have hQo' : IsOpen Q := (isOpen_iUnion fun h => isOpen_iUnion fun _ =>
      (Homeomorph.smul (α := E) h).isOpenMap V hVo).preimage τ.continuous
    have hPQ : Disjoint P Q := by
      refine disjoint_left.2 fun t htP htQ => ?_
      obtain ⟨v₁, hv₁, e₁⟩ := htP
      obtain ⟨h, htQ⟩ := mem_iUnion.1 htQ
      obtain ⟨hne, v₂, hv₂, e₂⟩ := mem_iUnion.1 htQ
      exact hne (hdisj h g v₂ v₁ hv₂ hv₁ (e₂.trans e₁.symm))
    have hcov' : univ ⊆ P ∪ Q := by
      intro t _
      obtain ⟨h, ht⟩ := mem_iUnion.1 (hτW t)
      by_cases hh : h = g
      · exact Or.inl (show τ t ∈ (translate π g : C(E, E)) '' V from hh ▸ ht)
      · exact Or.inr (mem_iUnion.2 ⟨h, mem_iUnion.2 ⟨hh, ht⟩⟩)
    have hsub := isPreconnected_univ.subset_left_of_subset_union hPo hQo' hPQ hcov'
      ⟨vertex 0, mem_univ _, v, hv, hgv⟩
    refine ⟨g⁻¹, fun t => ?_⟩
    obtain ⟨v₁, hv₁, e₁⟩ := hsub (mem_univ t)
    have e₁' : g • v₁ = τ t := e₁
    rwa [← e₁', inv_smul_smul]
  choose! gs hgs using hsheet
  set aV : Chains ℤ E (n + 1) :=
    ∑ τ ∈ a.support, a τ • generator ((translate π (gs τ)).comp τ) with haV
  have haVV : aV ∈ supportedIn ℤ V (n + 1) :=
    Submodule.sum_mem _ fun τ hτ => Submodule.smul_mem _ _
      (generator_mem_supported fun t => hgs τ hτ t)
  have ha_sum : a = ∑ τ ∈ a.support, a τ • generator τ := by
    conv_lhs => rw [← Finsupp.sum_single a]
    refine Finset.sum_congr rfl fun τ _ => ?_
    exact (Finsupp.smul_single_one τ (a τ)).symm
  have hfaV : push ℤ f (n + 1) aV = push ℤ f (n + 1) a := by
    conv_rhs => rw [ha_sum]
    rw [haV, map_sum, map_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [map_smul, map_smul, push_generator, push_generator]
    exact congrArg (fun m => a τ • generator m) (ContinuousMap.ext fun t => hfg _ _)
  have haS : ∀ᶠ S : Finset π in atTop, ∑ g ∈ S, push ℤ (translate π g) (n + 1) a - aV ∈
      supportedIn ℤ ({e}ᶜ : Set E) (n + 1) := by
    filter_upwards [eventually_ge_atTop (a.support.image gs)] with S hS
    have h : ∑ g ∈ S, push ℤ (translate π g) (n + 1) a =
        ∑ τ ∈ a.support, a τ • ∑ g ∈ S, generator ((translate π g).comp τ) := by
      conv_lhs => rw [ha_sum]
      simp only [map_sum, map_smul, push_generator, Finset.smul_sum]
      exact Finset.sum_comm
    rw [h, haV, ← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ fun τ hτ => ?_
    rw [← smul_sub]
    refine Submodule.smul_mem _ _ ?_
    have hmem : gs τ ∈ S := hS (Finset.mem_image_of_mem gs hτ)
    rw [← Finset.sum_erase_add S _ hmem, add_sub_cancel_right]
    refine Submodule.sum_mem _ fun g hg => generator_mem_supported fun t h => ?_
    have h' : g • τ t = (1 : π) • e := by rw [one_smul]; exact h
    have h'' : (g * (gs τ)⁻¹) • (gs τ • τ t) = (1 : π) • e := by
      rw [mul_smul, inv_smul_smul, h']
    have h1 := hdisj _ _ _ _ (hgs τ hτ t) heV h''
    exact (Finset.mem_erase.1 hg).1 (mul_inv_eq_one.1 h1)
  have hbS : ∀ S : Finset π, ∑ g ∈ S, push ℤ (translate π g) (n + 1) b ∈
      supportedIn ℤ ({e}ᶜ : Set E) (n + 1) := by
    intro S
    refine Submodule.sum_mem _ fun g _ => ?_
    refine push_supportedIn ℤ (translate π g) (A := f ⁻¹' {x}ᶜ) (U := ({e}ᶜ : Set E))
      (fun y hy h => hy ?_) _ hb
    change g • y = e at h
    change f y = x
    rw [← hfg g y, h]
  have hβe : β ∈ supportedIn ℤ ({e}ᶜ : Set E) (n + 1) :=
    supportedComplex_mono (show f ⁻¹' {x}ᶜ ⊆ ({e}ᶜ : Set E) from
      fun y hy h => hy (congrArg f h)) (n + 1) hβ
  have hup : aV - (s : ℤ) • α ∈
      LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ ({e}ᶜ : Set E) (n + 1) := by
    obtain ⟨S, hS1, hS2⟩ := (hsum.and haS).exists
    obtain ⟨_, ⟨w, rfl⟩, r, hr, hwr⟩ := Submodule.mem_sup.1 hS1
    have h := congrArg (iterate ℤ K (n + 1)) hwr
    rw [map_add, map_sub, map_sum, map_zsmul, iterate_boundary] at h
    have h1 : ∑ g ∈ S, iterate ℤ K (n + 1) (push ℤ (translate π g) (n + 1) z) =
        ∑ g ∈ S, push ℤ (translate π g) (n + 1) a +
          ∑ g ∈ S, push ℤ (translate π g) (n + 1) b := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun g _ => by rw [iterate_push, ← hab, map_add]
    rw [h1, ← hαβ, smul_add] at h
    refine Submodule.mem_sup.2 ⟨_, ⟨iterate ℤ K (n + 2) w, rfl⟩,
      iterate ℤ K (n + 1) r - (∑ g ∈ S, push ℤ (translate π g) (n + 1) a - aV) -
        ∑ g ∈ S, push ℤ (translate π g) (n + 1) b + (s : ℤ) • β,
      add_mem (sub_mem (sub_mem (iterate_supported ℤ K hr) hS2) (hbS S))
        (Submodule.smul_mem _ _ hβe), ?_⟩
    linear_combination (norm := abel) h
  have hdown := push_mem_of_mem hVo hinj heV
    (sub_mem haVV (Submodule.smul_mem _ (s : ℤ) hα)) hup
  rw [map_sub, map_zsmul, hfaV] at hdown
  have hfb : push ℤ f (n + 1) b ∈ supportedIn ℤ ({x}ᶜ : Set M) (n + 1) :=
    push_supportedIn ℤ f (A := f ⁻¹' {x}ᶜ) (mapsTo_preimage _ _) _ hb
  have hfβ : push ℤ f (n + 1) β ∈ supportedIn ℤ ({x}ᶜ : Set M) (n + 1) :=
    push_supportedIn ℤ f (A := f ⁻¹' {x}ᶜ) (mapsTo_preimage _ _) _ hβ
  have h1 := iterate_homotopic ℤ K hz
  rw [iterate_push, ← hab, map_add] at h1
  have h2 := iterate_homotopic ℤ K hμ
  rw [← push_generator ℤ f, iterate_push, ← hαβ, map_add, push_generator] at h2
  have e : push ℤ f (n + 1) z - (s : ℤ) • generator (f.comp μ) =
      (push ℤ f (n + 1) z - (push ℤ f (n + 1) a + push ℤ f (n + 1) b)) +
        (push ℤ f (n + 1) a - (s : ℤ) • push ℤ f (n + 1) α) + push ℤ f (n + 1) b -
        (s : ℤ) • (generator (f.comp μ) - (push ℤ f (n + 1) α + push ℤ f (n + 1) β)) -
        (s : ℤ) • push ℤ f (n + 1) β := by
    rw [smul_sub, smul_add]
    abel
  rw [e]
  exact sub_mem (sub_mem (add_mem (add_mem h1 hdown) (Submodule.mem_sup_right hfb))
    (Submodule.smul_mem _ _ h2)) (Submodule.mem_sup_right (Submodule.smul_mem _ _ hfβ))

theorem isLocalGenerator_push_of_sum (hf : IsQuotientCoveringMap f π) {n : ℕ}
    (z : Chains ℤ E (n + 1)) (μ : C(Simplex (n + 1), E)) (e : E) (s : ℤˣ)
    (hz : (supportedComplex ℤ ({f e}ᶜ : Set M)).projection.f (n + 1) (push ℤ f (n + 1) z) ∈
      (Relative.complex ℤ ({f e}ᶜ : Set M)).cycles (n + 1))
    (hfibre : ∀ a, f (μ a) = f e → μ a = e)
    (hμ : IsLocalGenerator (n + 1) (f e) (generator (f.comp μ)))
    (hsum : ∀ᶠ S : Finset π in atTop,
      ∑ g ∈ S, push ℤ (translate π g) (n + 1) z - (s : ℤ) • generator μ ∈
        LinearMap.range (boundary ℤ (n + 1)) ⊔ supportedIn ℤ ({e}ᶜ : Set E) (n + 1)) :
    IsLocalGenerator (n + 1) (f e) (push ℤ f (n + 1) z) :=
  localGenerator_congr (push_sub_mem_of_sum hf z μ e s hz hfibre hμ.1 hsum)
    (isLocalGenerator_units_smul s hμ)

end Fundamental

end Novikov.WallSurgery.Even
