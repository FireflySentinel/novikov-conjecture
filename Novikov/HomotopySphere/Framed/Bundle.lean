module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Geometry.Manifold.SmoothApprox
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Topology.UniformSpace.HeineCantor
public import Mathlib.Topology.UnitInterval

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff unitInterval RealInnerProductSpace

namespace Novikov.HomotopySphere.Framed

section Idempotent

variable {A : Type*} [NormedRing A] [CompleteSpace A]

omit [CompleteSpace A] in
theorem intertwines_of_idempotent {P Q : A} (hP : P * P = P) (hQ : Q * Q = Q) :
    Q * (Q * P + (1 - Q) * (1 - P)) = (Q * P + (1 - Q) * (1 - P)) * P := by
  have h1 : Q * (1 - Q) = 0 := by rw [mul_sub, mul_one, hQ, sub_self]
  have h2 : (1 - P) * P = 0 := by rw [sub_mul, one_mul, hP, sub_self]
  rw [mul_add, add_mul, ← mul_assoc Q Q, hQ, ← mul_assoc Q (1 - Q), h1, zero_mul, add_zero,
    mul_assoc Q P, hP, mul_assoc (1 - Q), h2, mul_zero, add_zero]

theorem exists_units_intertwine_of_close {X : Type*} [TopologicalSpace X] (P Q : C(X, A))
    (hP : ∀ x, P x * P x = P x) (hQ : ∀ x, Q x * Q x = Q x) {M : ℝ}
    (hM : ∀ x, ‖P x‖ ≤ M) (hclose : ∀ x, ‖Q x - P x‖ * (‖(2 : A)‖ * M + ‖(1 : A)‖) < 1) :
    ∃ U : C(X, Aˣ), ∀ x, Q x * U x = U x * P x := by
  set V : X → A := fun x => Q x * P x + (1 - Q x) * (1 - P x) with hV
  have hVc : Continuous V := (Q.continuous.mul P.continuous).add
    ((continuous_const.sub Q.continuous).mul (continuous_const.sub P.continuous))
  have hsmall : ∀ x, ‖1 - V x‖ < 1 := by
    intro x
    have e : V x - 1 = (Q x - P x) * (2 * P x - 1) := by
      have h : (Q x - P x) * (2 * P x - 1) =
          Q x * P x + Q x * P x - (P x * P x + P x * P x) - Q x + P x := by
        rw [two_mul]
        noncomm_ring
      rw [h, hP x]
      simp only [hV]
      noncomm_ring
    rw [norm_sub_rev, e]
    refine lt_of_le_of_lt (norm_mul_le _ _) (lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (hclose x))
    refine (norm_sub_le _ _).trans (add_le_add ?_ le_rfl)
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hM x) (norm_nonneg _))
  let W : X → Aˣ := fun x => Units.oneSub (1 - V x) (hsmall x)
  have hW : ∀ x, (W x : A) = V x := fun x => sub_sub_cancel 1 (V x)
  have hWc : Continuous W := by
    refine Units.continuous_iff.mpr ⟨?_, ?_⟩
    · exact hVc.congr fun x => (hW x).symm
    · refine continuous_iff_continuousAt.mpr fun x => ?_
      have e : (fun x => (↑(W x)⁻¹ : A)) = Ring.inverse ∘ V := by
        funext y
        rw [comp_apply, ← hW y, Ring.inverse_unit]
      rw [e, ContinuousAt]
      refine Tendsto.comp ?_ hVc.continuousAt
      rw [comp_apply, ← hW x]
      exact NormedRing.inverse_continuousAt (R := A) (W x)
  refine ⟨⟨W, hWc⟩, fun x => ?_⟩
  change Q x * (W x : A) = (W x : A) * P x
  rw [hW]
  exact intertwines_of_idempotent (hP x) (hQ x)

theorem exists_units_intertwine {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (P : C(I × X, A)) (hP : ∀ p, P p * P p = P p) :
    ∃ U : C(X, Aˣ), ∀ x, P (1, x) * U x = U x * P (0, x) := by
  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ p, ‖P p‖ ≤ M := by
    obtain ⟨M, hM⟩ := (isCompact_range P.continuous).isBounded.exists_norm_le
    exact ⟨max M 0, le_max_right _ _, fun p => (hM _ (mem_range_self p)).trans (le_max_left _ _)⟩
  set C := ‖(2 : A)‖ * M + ‖(1 : A)‖ with hC
  have hC0 : 0 ≤ C := add_nonneg (mul_nonneg (norm_nonneg _) hM0) (norm_nonneg _)
  have hε : 0 < (C + 1)⁻¹ := by positivity
  let Pc : C(I, C(X, A)) := P.curry
  have hu : UniformContinuous Pc := CompactSpace.uniformContinuous_of_continuous Pc.continuous
  obtain ⟨δ, hδ, hd⟩ := Metric.uniformContinuous_iff.mp hu _ hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
  set t : ℕ → I := fun j => Set.projIcc 0 1 zero_le_one (j / (n + 1)) with ht
  have hstep : ∀ j : ℕ, dist (t (j + 1)) (t j) < δ := by
    intro j
    refine lt_of_le_of_lt ((LipschitzWith.projIcc (zero_le_one' ℝ)).dist_le_mul _ _) ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq]
    have e : ((j + 1 : ℕ) : ℝ) / (n + 1) - (j : ℝ) / (n + 1) = 1 / (n + 1) := by
      push_cast
      ring
    rw [e, abs_of_pos (by positivity)]
    exact hn
  have key : ∀ j : ℕ, ∃ U : C(X, Aˣ), ∀ x, P (t j, x) * U x = U x * P (t 0, x) := by
    intro j
    induction j with
    | zero => exact ⟨ContinuousMap.const X 1, fun x => by simp⟩
    | succ j ih =>
      obtain ⟨U, hU⟩ := ih
      have hclose : ∀ x, ‖Pc (t (j + 1)) x - Pc (t j) x‖ * C < 1 := by
        intro x
        have h1 : dist (Pc (t (j + 1)) x) (Pc (t j) x) < (C + 1)⁻¹ :=
          lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist x) (hd (hstep j))
        rw [← dist_eq_norm]
        calc dist (Pc (t (j + 1)) x) (Pc (t j) x) * C
            ≤ (C + 1)⁻¹ * C := mul_le_mul_of_nonneg_right h1.le hC0
          _ < 1 := by
              rw [inv_mul_lt_iff₀ (by positivity), mul_one]
              exact lt_add_one C
      obtain ⟨V, hV⟩ := exists_units_intertwine_of_close (Pc (t j)) (Pc (t (j + 1)))
        (fun x => hP _) (fun x => hP _) (fun x => hM _) hclose
      refine ⟨V * U, fun x => ?_⟩
      have h1 : P (t (j + 1), x) * V x = V x * P (t j, x) := hV x
      change P (t (j + 1), x) * ((V x : A) * (U x : A)) =
        ((V x : A) * (U x : A)) * P (t 0, x)
      rw [← mul_assoc, h1, mul_assoc, hU x, mul_assoc]
  have h0 : t 0 = 0 := by
    simp [ht]
  have h1 : t (n + 1) = 1 := by
    have e : ((n + 1 : ℕ) : ℝ) / (n + 1) = 1 := by
      push_cast
      exact div_self (by positivity)
    simp only [ht, e]
    exact Set.projIcc_right zero_le_one
  obtain ⟨U, hU⟩ := key (n + 1)
  rw [h0, h1] at hU
  exact ⟨U, hU⟩

end Idempotent

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

structure IsFrameOf {X : Type*} [TopologicalSpace X] (P : X → E →L[ℝ] E) (A : X → F →L[ℝ] E) :
    Prop where
  continuous : Continuous A
  injective : ∀ x, Injective (A x)
  range_eq : ∀ x, range (A x) = range (P x)

def HasFrame {X : Type*} [TopologicalSpace X] (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : X → E →L[ℝ] E) : Prop :=
  ∃ A : X → F →L[ℝ] E, IsFrameOf P A

theorem HasFrame.of_homotopy [FiniteDimensional ℝ E] {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (P : C(I × X, E →L[ℝ] E)) (hP : ∀ p, P p * P p = P p)
    (h : HasFrame F fun x => P (0, x)) : HasFrame F fun x => P (1, x) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨A, hA⟩ := h
  obtain ⟨U, hU⟩ := exists_units_intertwine P hP
  refine ⟨fun x => (U x : E →L[ℝ] E).comp (A x),
    (Units.continuous_val.comp U.continuous).clm_comp hA.continuous, fun x => ?_, fun x => ?_⟩
  · intro v w hvw
    apply hA.injective x
    have h := congrArg ((↑(U x)⁻¹ : E →L[ℝ] E) ·) hvw
    change ((↑(U x)⁻¹ : E →L[ℝ] E) * (U x : E →L[ℝ] E)) (A x v) =
      ((↑(U x)⁻¹ : E →L[ℝ] E) * (U x : E →L[ℝ] E)) (A x w) at h
    rwa [Units.inv_mul] at h
  · have hUV : ∀ v, (U x : E →L[ℝ] E) ((↑(U x)⁻¹ : E →L[ℝ] E) v) = v := fun v => by
      change ((U x : E →L[ℝ] E) * (↑(U x)⁻¹ : E →L[ℝ] E)) v = v
      rw [Units.mul_inv]
      rfl
    have happ : ∀ v, P (1, x) ((U x : E →L[ℝ] E) v) = (U x : E →L[ℝ] E) (P (0, x) v) :=
      fun v => DFunLike.congr_fun (hU x) v
    apply Subset.antisymm
    · rintro _ ⟨v, rfl⟩
      have : A x v ∈ range (P (0, x)) := hA.range_eq x ▸ mem_range_self v
      obtain ⟨w, hw⟩ := this
      refine ⟨(U x : E →L[ℝ] E) w, ?_⟩
      rw [happ, hw]
      rfl
    · rintro _ ⟨v, rfl⟩
      have : P (0, x) ((↑(U x)⁻¹ : E →L[ℝ] E) v) ∈ range (A x) :=
        (hA.range_eq x).symm ▸ mem_range_self _
      obtain ⟨w, hw⟩ := this
      refine ⟨w, ?_⟩
      change (U x : E →L[ℝ] E) (A x w) = P (1, x) v
      rw [hw, ← happ, hUV]

section Sphere

variable {k : ℕ} {EM H : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [FiniteDimensional ℝ EM] [TopologicalSpace H] {J : ModelWithCorners ℝ EM H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] [CompactSpace M]

omit [T2Space M] in
theorem exists_notMem_range_of_contDiff (f : M → EuclideanSpace ℝ (Fin (k + 1)))
    (hf : ContMDiff J 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) ∞ f)
    (hf0 : ∀ x, f x ≠ 0) (hnk : finrank ℝ EM < k) :
    ∃ v : EuclideanSpace ℝ (Fin (k + 1)), ‖v‖ = 1 ∧ ∀ x, ∀ r : ℝ, 0 ≤ r → f x ≠ r • v := by
  have hcover : ∀ x : M, ∃ U ∈ 𝓝 x,
      dimH ((fun p : M × ℝ => p.2 • f p.1) '' (U ×ˢ univ)) ≤ (finrank ℝ EM + 1 : ℕ) := by
    intro x
    set e := extChartAt J x with he
    have hex : x ∈ e.source := mem_extChartAt_source x
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.mp
      (show e.target ∈ 𝓝[range J] (e x) from extChartAt_target_mem_nhdsWithin x)
    set S : Set EM := closedBall (e x) (r / 2) ∩ range J with hS
    have hSt : S ⊆ e.target := fun z hz =>
      hball ⟨lt_of_le_of_lt (mem_closedBall.mp hz.1) (half_lt_self hr), hz.2⟩
    refine ⟨e.source ∩ e ⁻¹' closedBall (e x) (r / 2), ?_, ?_⟩
    · exact inter_mem (extChartAt_source_mem_nhds x)
        ((continuousAt_extChartAt x).preimage_mem_nhds (closedBall_mem_nhds _ (half_pos hr)))
    · set g : EM × ℝ → EuclideanSpace ℝ (Fin (k + 1)) := fun q => q.2 • f (e.symm q.1) with hg
      have hfe : ContDiffOn ℝ ∞ (f ∘ e.symm) e.target :=
        contMDiffOn_iff_contDiffOn.mp (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))
      have hgc : ContDiffOn ℝ 1 g (S ×ˢ univ) := by
        refine (contDiff_snd.contDiffOn).smul ?_
        exact (hfe.of_le (mod_cast le_top)).comp contDiff_fst.contDiffOn fun q hq => hSt hq.1
      have himg : (fun p : M × ℝ => p.2 • f p.1) ''
          ((e.source ∩ e ⁻¹' closedBall (e x) (r / 2)) ×ˢ univ) ⊆ g '' (S ×ˢ univ) := by
        rintro _ ⟨⟨y, s⟩, ⟨⟨hy, hyb⟩, -⟩, rfl⟩
        refine ⟨(e y, s), ⟨⟨hyb, extChartAt_target_subset_range x (e.map_source hy)⟩,
          mem_univ _⟩, ?_⟩
        simp [hg, e.left_inv hy]
      refine (dimH_mono himg).trans ?_
      refine (DifferentiableOn.dimH_image_le (hgc.differentiableOn one_ne_zero)).trans ?_
      refine (dimH_mono (subset_univ _)).trans ?_
      rw [Real.dimH_univ_eq_finrank]
      simp
  have hdim : dimH (range fun p : M × ℝ => p.2 • f p.1) ≤ (finrank ℝ EM + 1 : ℕ) := by
    choose U hU hd using hcover
    obtain ⟨s, hs⟩ := finite_cover_nhds hU
    have e : (range fun p : M × ℝ => p.2 • f p.1) =
        ⋃ x ∈ (s : Set M), (fun p : M × ℝ => p.2 • f p.1) '' (U x ×ˢ univ) := by
      apply Subset.antisymm
      · rintro _ ⟨⟨y, t⟩, rfl⟩
        have : y ∈ ⋃ x ∈ s, U x := hs ▸ mem_univ y
        simp only [mem_iUnion] at this ⊢
        obtain ⟨x, hx, hy⟩ := this
        exact ⟨x, hx, (y, t), ⟨hy, mem_univ _⟩, rfl⟩
      · exact iUnion₂_subset fun _ _ => image_subset_range _ _
    rw [e, dimH_bUnion s.countable_toSet]
    exact iSup₂_le fun x _ => hd x
  have hlt : dimH (range fun p : M × ℝ => p.2 • f p.1) <
      finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) := by
    refine lt_of_le_of_lt hdim ?_
    rw [finrank_euclideanSpace_fin]
    exact_mod_cast Nat.succ_lt_succ hnk
  have hd := dense_compl_of_dimH_lt_finrank hlt
  have : Nontrivial (EuclideanSpace ℝ (Fin (k + 1))) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; omega)
  obtain ⟨w, hw, hw0⟩ := hd.inter_open_nonempty {0}ᶜ isOpen_compl_singleton
    (exists_ne (0 : EuclideanSpace ℝ (Fin (k + 1)))) |>.imp fun w h => And.symm h
  have hw0' : w ≠ 0 := hw0
  refine ⟨‖w‖⁻¹ • w, norm_smul_inv_norm hw0', fun x r hr h => hw ?_⟩
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hf0 x (by rw [h, zero_smul])
  refine ⟨(x, (r * ‖w‖⁻¹)⁻¹), ?_⟩
  change (r * ‖w‖⁻¹)⁻¹ • f x = w
  have hc : r * ‖w‖⁻¹ ≠ 0 := mul_ne_zero hr0 (inv_ne_zero (norm_ne_zero_iff.mpr hw0'))
  rw [h, smul_smul r, inv_smul_smul₀ hc]

include J in
theorem exists_homotopy_const_of_lt (u : C(M, EuclideanSpace ℝ (Fin (k + 1))))
    (hu : ∀ x, ‖u x‖ = 1) (hnk : finrank ℝ EM < k) :
    ∃ (v : EuclideanSpace ℝ (Fin (k + 1))) (H : C(I × M, EuclideanSpace ℝ (Fin (k + 1)))),
      (∀ p, ‖H p‖ = 1) ∧ (∀ x, H (0, x) = v) ∧ ∀ x, H (1, x) = u x := by
  obtain ⟨g, hg, -⟩ := u.continuous.exists_contMDiff_approx J (⊤ : ℕ∞)
    (ε := fun _ => 1 / 2) continuous_const fun _ => by norm_num
  have hgu : ∀ x, dist (g x) (u x) < 1 / 2 := hg
  have hnear : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • g x + t • u x ≠ 0 := by
    intro x t ht h
    have h1 : (1 - t) • g x + t • u x - u x = (1 - t) • (g x - u x) := by
      module
    have h2 : ‖u x‖ = (1 - t) * ‖g x - u x‖ := by
      have := congrArg norm h1
      rwa [h, zero_sub, norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2)] at this
    rw [hu x] at h2
    have h3 : ‖g x - u x‖ < 1 / 2 := by
      rw [← dist_eq_norm]
      exact hgu x
    nlinarith [ht.1, ht.2, norm_nonneg (g x - u x)]
  have hg0 : ∀ x, g x ≠ 0 := fun x => by
    have := hnear x 0 (by simp)
    simpa using this
  obtain ⟨v, hv, hmiss⟩ := exists_notMem_range_of_contDiff (J := J) g g.contMDiff hg0 hnk
  have hseg : ∀ x, ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • (-v) + t • g x ≠ 0 := by
    intro x t ht h
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · subst h0
      have : v = 0 := by simpa using h
      rw [this, norm_zero] at hv
      exact zero_ne_one hv
    · refine hmiss x ((1 - t) / t) (div_nonneg (sub_nonneg.mpr ht.2) h0.le) ?_
      have h1 : t • g x = (1 - t) • v := by
        rw [smul_neg, neg_add_eq_zero] at h
        exact h.symm
      rw [div_eq_inv_mul, ← smul_smul, ← h1, inv_smul_smul₀ h0.ne']
  let G : I × M → EuclideanSpace ℝ (Fin (k + 1)) := fun p =>
    if (p.1 : ℝ) ≤ 1 / 2 then (1 - 2 * (p.1 : ℝ)) • (-v) + (2 * (p.1 : ℝ)) • g p.2
    else (1 - (2 * (p.1 : ℝ) - 1)) • g p.2 + (2 * (p.1 : ℝ) - 1) • u p.2
  have hG : Continuous G := by
    have hgc : Continuous g := g.contMDiff.continuous
    refine continuous_if_le (by fun_prop) continuous_const (by fun_prop) (by fun_prop) ?_
    intro p hp
    rw [hp]
    norm_num
  have hG0 : ∀ p, G p ≠ 0 := by
    intro p
    have h0 := p.1.2.1
    have h1 := p.1.2.2
    simp only [G]
    split_ifs with h
    · exact hseg p.2 _ ⟨by linarith, by linarith⟩
    · exact hnear p.2 _ ⟨by linarith, by linarith⟩
  refine ⟨-v, ⟨fun p => ‖G p‖⁻¹ • G p,
    (hG.norm.inv₀ fun p => norm_ne_zero_iff.mpr (hG0 p)).smul hG⟩,
    fun p => norm_smul_inv_norm (hG0 p), fun x => ?_, fun x => ?_⟩
  · have e : G (0, x) = -v := by simp [G]
    change ‖G (0, x)‖⁻¹ • G (0, x) = -v
    rw [e, norm_neg, hv, inv_one, one_smul]
  · have e : G (1, x) = u x := by
      simp only [G, Set.Icc.coe_one]
      norm_num
    change ‖G (1, x)‖⁻¹ • G (1, x) = u x
    rw [e, hu, inv_one, one_smul]

end Sphere

section Cancel

variable {k : ℕ} {M : Type*} [TopologicalSpace M] [CompactSpace M]

omit [CompactSpace M] in
theorem hasFrame_of_hasFrame_prod_of_complement [FiniteDimensional ℝ E] {P : M → E →L[ℝ] E}
    (hP : ∀ x, P x * P x = P x)
    (hcompl : ∀ u : C(M, EuclideanSpace ℝ (Fin (k + 1))), (∀ x, ‖u x‖ = 1) →
      HasFrame (EuclideanSpace ℝ (Fin k))
        fun x => ContinuousLinearMap.id ℝ _ - (innerSL ℝ (u x)).smulRight (u x))
    (h : HasFrame (EuclideanSpace ℝ (Fin (k + 1)))
      fun x => (P x).prodMap (ContinuousLinearMap.id ℝ ℝ)) :
    HasFrame (EuclideanSpace ℝ (Fin k)) P := by
  obtain ⟨A, hA⟩ := h
  set a : M → EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] E := fun x =>
    (ContinuousLinearMap.fst ℝ E ℝ).comp (A x) with ha
  set b : M → EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ := fun x =>
    (ContinuousLinearMap.snd ℝ E ℝ).comp (A x) with hb
  have hac : Continuous a := continuous_const.clm_comp hA.continuous
  have hbc : Continuous b := continuous_const.clm_comp hA.continuous
  have hAab : ∀ x v, A x v = (a x v, b x v) := fun _ _ => rfl
  let e : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  set c : M → EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) :=
    fun x => (e : E →L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E))).comp (a x) with hc
  have hcc : Continuous c := continuous_const.clm_comp hac
  set G : M → EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) := fun x =>
    (ContinuousLinearMap.adjoint (c x)).comp (c x) +
      (ContinuousLinearMap.adjoint (b x)).comp (b x) with hG
  have hGc : Continuous G :=
    ((ContinuousLinearMap.adjoint.continuous.comp hcc).clm_comp hcc).add
      ((ContinuousLinearMap.adjoint.continuous.comp hbc).clm_comp hbc)
  have hGinj : ∀ x, Injective (G x) := by
    intro x
    refine (injective_iff_map_eq_zero (G x)).mpr fun v hv => ?_
    have h0 : ⟪c x v, c x v⟫ + ⟪b x v, b x v⟫ = 0 := by
      rw [← ContinuousLinearMap.adjoint_inner_left (c x),
        ← ContinuousLinearMap.adjoint_inner_left (b x), ← inner_add_left]
      change ⟪G x v, v⟫ = 0
      rw [hv, inner_zero_left]
    have h1 := (add_eq_zero_iff_of_nonneg real_inner_self_nonneg real_inner_self_nonneg).mp h0
    have h2 : c x v = 0 := inner_self_eq_zero.mp h1.1
    have h3 : b x v = 0 := inner_self_eq_zero.mp h1.2
    have h4 : a x v = 0 := e.injective (h2.trans (map_zero e).symm)
    refine hA.injective x ?_
    rw [hAab, h4, h3, map_zero]
    rfl
  have hGu : ∀ x, IsUnit (G x) := fun x => by
    have hs : Surjective (G x) :=
      LinearMap.injective_iff_surjective.mp (show Injective (G x).toLinearMap from hGinj x)
    let l := LinearEquiv.ofBijective (G x).toLinearMap ⟨hGinj x, hs⟩
    exact ⟨ContinuousLinearEquiv.toUnit l.toContinuousLinearEquiv, rfl⟩
  set w : M → EuclideanSpace ℝ (Fin (k + 1)) := fun x =>
    Ring.inverse (G x) (ContinuousLinearMap.adjoint (b x) 1) with hw
  have hwc : Continuous w := by
    have h1 : Continuous fun x => Ring.inverse (G x) := by
      refine continuous_iff_continuousAt.mpr fun x => ?_
      obtain ⟨u, hu⟩ := hGu x
      have h2 : ContinuousAt Ring.inverse (G x) := hu ▸ NormedRing.inverse_continuousAt u
      exact h2.comp hGc.continuousAt
    exact h1.clm_apply ((ContinuousLinearMap.adjoint.continuous.comp hbc).clm_apply
      continuous_const)
  have hsol : ∀ x, A x (w x) = (0, 1) := by
    intro x
    have h01 : ((0 : E), (1 : ℝ)) ∈ range (A x) := by
      rw [hA.range_eq x]
      exact ⟨(0, 1), Prod.ext (map_zero (P x)) rfl⟩
    obtain ⟨v, hv⟩ := h01
    have hav : a x v = 0 := congrArg Prod.fst hv
    have hbv : b x v = 1 := congrArg Prod.snd hv
    have hGv : G x v = ContinuousLinearMap.adjoint (b x) 1 := by
      have hcv : c x v = 0 := by
        change e (a x v) = 0
        rw [hav, map_zero]
      change ContinuousLinearMap.adjoint (c x) (c x v) +
        ContinuousLinearMap.adjoint (b x) (b x v) = _
      rw [hcv, hbv, map_zero, zero_add]
    have : w x = v := by
      change Ring.inverse (G x) (ContinuousLinearMap.adjoint (b x) 1) = v
      rw [← hGv]
      change (Ring.inverse (G x) * G x) v = v
      rw [Ring.inverse_mul_cancel _ (hGu x)]
      rfl
    rw [this, hv]
  have haw : ∀ x, a x (w x) = 0 := fun x => congrArg Prod.fst (hsol x)
  have hbw : ∀ x, b x (w x) = 1 := fun x => congrArg Prod.snd (hsol x)
  have hw0 : ∀ x, w x ≠ 0 := fun x h => by
    have := hbw x
    rw [h, map_zero] at this
    exact zero_ne_one this
  let u : C(M, EuclideanSpace ℝ (Fin (k + 1))) :=
    ⟨fun x => ‖w x‖⁻¹ • w x, (hwc.norm.inv₀ fun x => norm_ne_zero_iff.mpr (hw0 x)).smul hwc⟩
  have hu : ∀ x, ‖u x‖ = 1 := fun x => norm_smul_inv_norm (hw0 x)
  let Q : EuclideanSpace ℝ (Fin (k + 1)) →
      EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    fun v => ContinuousLinearMap.id ℝ _ - (innerSL ℝ v).smulRight v
  have hQap : ∀ v z, Q v z = z - ⟪v, z⟫ • v := fun _ _ => rfl
  have hQperp : ∀ v, ‖v‖ = 1 → ∀ z, ⟪v, Q v z⟫ = 0 := by
    intro v hv z
    rw [hQap, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
    ring
  obtain ⟨B, hB⟩ := hcompl u hu
  have hBperp : ∀ x z, ⟪u x, B x z⟫ = 0 := by
    intro x z
    have : B x z ∈ range (Q (u x)) := hB.range_eq x ▸ mem_range_self z
    obtain ⟨y, hy⟩ := this
    rw [← hy]
    exact hQperp _ (hu x) _
  have hau : ∀ x, a x (u x) = 0 := fun x => by
    change a x (‖w x‖⁻¹ • w x) = 0
    rw [map_smul, haw, smul_zero]
  refine ⟨fun x => (a x).comp (B x), hac.clm_comp hB.continuous, fun x => ?_, fun x => ?_⟩
  · refine (injective_iff_map_eq_zero ((a x).comp (B x))).mpr fun z hz => ?_
    have h2 : B x z = b x (B x z) • w x := by
      refine hA.injective x ?_
      rw [map_smul, hsol, hAab, show a x (B x z) = 0 from hz, Prod.smul_mk, smul_zero,
        smul_eq_mul, mul_one]
    have h3 := hBperp x z
    rw [h2] at h3
    change ⟪‖w x‖⁻¹ • w x, b x (B x z) • w x⟫ = 0 at h3
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq] at h3
    have hn : ‖w x‖ ≠ 0 := norm_ne_zero_iff.mpr (hw0 x)
    have h4 : b x (B x z) = 0 := by
      rcases mul_eq_zero.mp h3 with h5 | h5
      · exact absurd h5 (inv_ne_zero hn)
      · rcases mul_eq_zero.mp h5 with h6 | h6
        · exact h6
        · exact absurd h6 (pow_ne_zero 2 hn)
    refine hB.injective x ?_
    rw [h2, h4, zero_smul, map_zero]
  · apply Subset.antisymm
    · rintro _ ⟨z, rfl⟩
      have : A x (B x z) ∈ range ((P x).prodMap (ContinuousLinearMap.id ℝ ℝ)) :=
        hA.range_eq x ▸ mem_range_self _
      obtain ⟨y, hy⟩ := this
      exact ⟨y.1, congrArg Prod.fst hy⟩
    · rintro _ ⟨y, rfl⟩
      have : (P x y, (0 : ℝ)) ∈ range (A x) := by
        rw [hA.range_eq x]
        refine ⟨(P x y, 0), Prod.ext ?_ rfl⟩
        exact DFunLike.congr_fun (hP x) y
      obtain ⟨v, hv⟩ := this
      have hav : a x v = P x y := congrArg Prod.fst hv
      have hQv : Q (u x) v ∈ range (B x) := (hB.range_eq x).symm ▸ mem_range_self v
      obtain ⟨z, hz⟩ := hQv
      refine ⟨z, ?_⟩
      change a x (B x z) = P x y
      rw [hz, hQap, map_sub, map_smul, hau, smul_zero, sub_zero, hav]

theorem hasFrame_of_hasFrame_prod_of_nullhomotopic [FiniteDimensional ℝ E] {P : M → E →L[ℝ] E}
    (hP : ∀ x, P x * P x = P x)
    (hnull : ∀ u : C(M, EuclideanSpace ℝ (Fin (k + 1))), (∀ x, ‖u x‖ = 1) →
      ∃ (v : EuclideanSpace ℝ (Fin (k + 1))) (H : C(I × M, EuclideanSpace ℝ (Fin (k + 1)))),
        (∀ p, ‖H p‖ = 1) ∧ (∀ x, H (0, x) = v) ∧ ∀ x, H (1, x) = u x)
    (h : HasFrame (EuclideanSpace ℝ (Fin (k + 1)))
      fun x => (P x).prodMap (ContinuousLinearMap.id ℝ ℝ)) :
    HasFrame (EuclideanSpace ℝ (Fin k)) P := by
  refine hasFrame_of_hasFrame_prod_of_complement hP (fun u hu => ?_) h
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨fun x => isEmptyElim x, continuous_iff_continuousAt.mpr fun x => isEmptyElim x,
      fun x => isEmptyElim x, fun x => isEmptyElim x⟩
  obtain ⟨v₀, H, hH, hH0, hH1⟩ := hnull u hu
  let Q : EuclideanSpace ℝ (Fin (k + 1)) →
      EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    fun v => ContinuousLinearMap.id ℝ _ - (innerSL ℝ v).smulRight v
  have hQc : Continuous Q := by
    refine continuous_const.sub ?_
    exact (ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin (k + 1)))
      (EuclideanSpace ℝ (Fin (k + 1)))).continuous₂.comp
        ((innerSL ℝ).continuous.prodMk continuous_id)
  have hQap : ∀ v z, Q v z = z - ⟪v, z⟫ • v := fun _ _ => rfl
  have hQperp : ∀ v, ‖v‖ = 1 → ∀ z, ⟪v, Q v z⟫ = 0 := by
    intro v hv z
    rw [hQap, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv]
    ring
  have hQfix : ∀ v z, ⟪v, z⟫ = 0 → Q v z = z := by
    intro v z hz
    rw [hQap, hz, zero_smul, sub_zero]
  have hQidem : ∀ v, ‖v‖ = 1 → Q v * Q v = Q v := fun v hv =>
    ContinuousLinearMap.ext fun z => hQfix v _ (hQperp v hv z)
  have h0 : HasFrame (EuclideanSpace ℝ (Fin k)) fun _ : M => Q v₀ := by
    have hv₀ : ‖v₀‖ = 1 := by
      obtain ⟨x⟩ := hM
      rw [← hH0 x]
      exact hH _
    have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
      ⟨finrank_euclideanSpace_fin⟩
    have hv₀0 : v₀ ≠ 0 := fun h => by
      rw [h, norm_zero] at hv₀
      exact zero_ne_one hv₀
    let B := (OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℝ) k hv₀0).repr.symm
    let f : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
      (ℝ ∙ v₀)ᗮ.subtypeL.comp B.toContinuousLinearEquiv.toContinuousLinearMap
    have hfinj : Injective f := fun x y h => B.injective (Subtype.ext h)
    have hfr : range f = range (Q v₀) := by
      apply Subset.antisymm
      · rintro _ ⟨z, rfl⟩
        refine ⟨f z, hQfix v₀ _ ?_⟩
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (B z).2
      · rintro _ ⟨z, rfl⟩
        have hm : Q v₀ z ∈ (ℝ ∙ v₀)ᗮ :=
          Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (hQperp v₀ hv₀ z)
        refine ⟨B.symm ⟨_, hm⟩, ?_⟩
        change ((B (B.symm ⟨_, hm⟩) : (ℝ ∙ v₀)ᗮ) : EuclideanSpace ℝ (Fin (k + 1))) = _
        rw [B.apply_symm_apply]
    exact ⟨fun _ => f, continuous_const, fun _ => hfinj, fun _ => hfr⟩
  have h1 : HasFrame (EuclideanSpace ℝ (Fin k)) fun x => Q (u x) := by
    let Pf : C(I × M, EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1))) :=
      ⟨fun p => Q (H p), hQc.comp H.continuous⟩
    have h := HasFrame.of_homotopy (F := EuclideanSpace ℝ (Fin k)) Pf (fun p => hQidem _ (hH p))
      (show HasFrame _ fun x => Q (H (0, x)) by simpa only [hH0] using h0)
    change HasFrame _ fun x => Q (H (1, x)) at h
    simpa only [hH1] using h
  exact h1

end Cancel

section Dimension

variable {k : ℕ} {EM H : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  [FiniteDimensional ℝ EM] [TopologicalSpace H] {J : ModelWithCorners ℝ EM H} {M : Type*}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M] [CompactSpace M]

include J in
theorem hasFrame_of_hasFrame_prod [FiniteDimensional ℝ E] {P : M → E →L[ℝ] E}
    (hP : ∀ x, P x * P x = P x) (hnk : finrank ℝ EM < k)
    (h : HasFrame (EuclideanSpace ℝ (Fin (k + 1)))
      fun x => (P x).prodMap (ContinuousLinearMap.id ℝ ℝ)) :
    HasFrame (EuclideanSpace ℝ (Fin k)) P :=
  hasFrame_of_hasFrame_prod_of_nullhomotopic hP
    (fun u hu => exists_homotopy_const_of_lt (J := J) u hu hnk) h

end Dimension

end Novikov.HomotopySphere.Framed
