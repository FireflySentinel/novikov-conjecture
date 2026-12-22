module

public import Novikov.HomotopySphere.OddSurgery.Wu.Suspension

@[expose] public section

noncomputable section

open Set Function Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.LefschetzDuality
open scoped unitInterval
open Metric (ball closedBall)

namespace Novikov.HomotopySphere.OddSurgery.Wu

universe u

local notation "F" => ZMod 2

lemma cycles_mono {X : Type u} [TopologicalSpace X] {A B : Set X} (h : A ⊆ B) (d : ℕ) :
    cycles A d ≤ cycles B d := fun c hc => by
  have := push_mem_cycles (ContinuousMap.id X) (show MapsTo (ContinuousMap.id X) A B from h) hc
  rwa [push_id] at this

lemma boundaries_mono {X : Type u} [TopologicalSpace X] {A B : Set X} (h : A ⊆ B) (d : ℕ) :
    boundaries A d ≤ boundaries B d :=
  sup_le_sup_left (supportedComplex_mono h d) _

lemma essential_point : Essential (∅ : Set PUnit.{u + 1}) 0 := by
  refine ⟨generator (ContinuousMap.const _ PUnit.unit), Submodule.mem_top, fun h => ?_⟩
  obtain ⟨e, a, ha, he⟩ := mem_boundaries.1 h
  have h0 : supportedIn F (∅ : Set PUnit.{u + 1}) 0 = ⊥ := eq_bot_iff.2
    (supported_le fun r hr => (hr (vertex 0)).elim)
  rw [h0, Submodule.mem_bot] at ha
  rw [ha, add_zero] at he
  have h1 := congrArg (Chains.augment F) he
  rw [augment_boundary, augment_generator] at h1
  exact zero_ne_one h1

lemma small_point : Small (∅ : Set PUnit.{u + 1}) 0 := by
  intro z _ z' _
  have h (w : Chains F PUnit.{u + 1} 0) :
      w ∈ boundaries (∅ : Set PUnit.{u + 1}) 0 ∨
        w - generator (ContinuousMap.const _ PUnit.unit) ∈
          boundaries (∅ : Set PUnit.{u + 1}) 0 := by
    have hg : w = Chains.augment F w • generator (ContinuousMap.const _ PUnit.unit) := by
      have e : (LinearMap.id : Chains F PUnit.{u + 1} 0 →ₗ[F] _) =
          (LinearMap.toSpanSingleton F _ (generator (ContinuousMap.const _ PUnit.unit))).comp
            (Chains.augment F) := Chains.hom_ext fun s => by
        rw [LinearMap.comp_apply, augment_generator, LinearMap.toSpanSingleton_apply, one_smul,
          LinearMap.id_apply]
        exact congrArg generator (ContinuousMap.ext fun _ => rfl)
      exact LinearMap.congr_fun e w
    have h01 : ∀ a : F, a = 0 ∨ a = 1 := by decide
    rcases h01 (Chains.augment F w) with h0 | h0
    · rw [h0, zero_smul] at hg
      exact Or.inl (hg ▸ zero_mem _)
    · rw [h0, one_smul] at hg
      refine Or.inr ?_
      rw [← hg, sub_self]
      exact zero_mem _
  rcases h z with h1 | h1
  · exact Or.inl h1
  rcases h z' with h2 | h2
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  have := sub_mem h1 h2
  rwa [sub_sub_sub_cancel_right] at this

lemma acyclic_point (e : ℕ) (he : e ≠ 0) : Acyclic (∅ : Set PUnit.{u + 1}) e := by
  obtain ⟨d, rfl⟩ : ∃ d, e = d + 1 := ⟨e - 1, by omega⟩
  intro x hx
  have hx0 : boundary F d x = 0 := by
    have h0 : supportedIn F (∅ : Set PUnit.{u + 1}) d = ⊥ := eq_bot_iff.2
      (supported_le fun r hr => (hr (vertex 0)).elim)
    rwa [mem_cycles_succ, h0, Submodule.mem_bot] at hx
  have hc : x ∈ (singularComplex F PUnit.{u + 1}).cycles (d + 1) := hx0
  have : Subsingleton (Homology F PUnit.{u + 1} (d + 1)) := subsingleton_of_contractible F d
  obtain ⟨y, hy⟩ := ((singularComplex F PUnit.{u + 1}).cycleClass_eq_zero_iff hc).1
    (Subsingleton.elim _ _)
  exact Submodule.mem_sup_left ⟨y, hy⟩

lemma relIso_of_openEmbedding {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : C(X, Y)} (hf : IsOpenEmbedding f) {D : Set X} (hD : IsClosed (f '' D)) :
    MapsTo f Dᶜ (f '' D)ᶜ ∧ RelSurj f Dᶜ (f '' D)ᶜ ∧ RelInj f Dᶜ (f '' D)ᶜ := by
  have hpre : f ⁻¹' (f '' D)ᶜ = Dᶜ := by
    rw [preimage_compl, preimage_image_eq D hf.injective]
  have hcover : range f ∪ (f '' D)ᶜ = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ f '' D
    · exact Or.inl (image_subset_range _ _ hy)
    · exact Or.inr hy
  have h := excision_relSurj_relInj hD.isOpen_compl hf hcover
  rw [hpre] at h
  exact ⟨fun x hx => hpre.ge hx, h⟩

abbrev Space (M : ℕ) : Type u := ULift.{u} (Fin M → ℝ)

section Balls

variable {M : ℕ}

def outside (p : Fin M → ℝ) (r : ℝ) : Set (Space.{u} M) := {y | r < ‖y.down - p‖}

lemma outside_eq_compl (p : Fin M → ℝ) (r : ℝ) :
    outside.{u} p r = (ULift.down ⁻¹' closedBall p r)ᶜ := by
  ext y
  change r < ‖y.down - p‖ ↔ ¬y.down ∈ closedBall p r
  rw [_root_.mem_closedBall_iff_norm, not_le]

lemma outside_essential_acyclic (p : Fin M → ℝ) {r : ℝ} (hr : 0 < r) :
    Essential (outside.{u} p r) M ∧ Small (outside.{u} p r) M ∧
      ∀ e ≠ M, Acyclic (outside.{u} p r) e := by
  obtain ⟨Y, _, D, h, hD, himg, hsm, hes, hac, -⟩ :=
    exists_suspension_iterate (X := PUnit.{u + 1}) M univ isClosed_univ
  rw [compl_univ] at hsm hes hac
  have h1 := hes 0 essential_point
  have h3 := hsm 0 small_point
  rw [zero_add] at h3
  have h2 := hac 0 fun e he => acyclic_point e he
  rw [zero_add] at h1 h2
  let τ : (Fin M → ℝ) ≃ₜ (Fin M → ℝ) :=
    (Homeomorph.smulOfNeZero r hr.ne').trans (Homeomorph.addRight p)
  let β : Y ≃ₜ Space.{u} M :=
    h.trans ((Homeomorph.punitProd _).trans (τ.trans Homeomorph.ulift.symm))
  have hβD : β '' D = ULift.down ⁻¹' closedBall p r := by
    have e : β '' D = (fun v => ULift.up.{u} (τ v)) '' (Prod.snd '' (h '' D)) := by
      rw [image_image, image_image]
      rfl
    have hτ : τ '' closedBall 0 1 = closedBall p r := by
      ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        rw [_root_.mem_closedBall_iff_norm]
        change ‖r • v + p - p‖ ≤ r
        rw [add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hr.le]
        exact mul_le_of_le_one_right hr.le (_root_.mem_closedBall_zero_iff.1 hv)
      · intro hy
        refine ⟨r⁻¹ • (y - p), ?_, ?_⟩
        · rw [_root_.mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
            inv_mul_le_iff₀ hr, mul_one]
          exact _root_.mem_closedBall_iff_norm.1 hy
        · change r • r⁻¹ • (y - p) + p = y
          rw [smul_inv_smul₀ hr.ne', sub_add_cancel]
    rw [e, himg, snd_image_prod univ_nonempty]
    ext y
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hτ ▸ mem_image_of_mem τ hv
    · intro hy
      obtain ⟨v, hv, e⟩ := hτ.ge (show y.down ∈ closedBall p r from hy)
      exact ⟨v, hv, ULift.ext e⟩
  have hclosed : IsClosed (β '' D) := β.isClosed_image.2 hD
  let βc : C(Y, Space.{u} M) := β
  obtain ⟨hm, hs, hi⟩ := relIso_of_openEmbedding (f := βc) β.isOpenEmbedding (D := D) hclosed
  have e : (βc '' D)ᶜ = outside.{u} p r := by
    rw [outside_eq_compl, ← hβD]
    rfl
  rw [e] at hm hs hi
  refine ⟨?_, h3.of_relSurj hm hs, ?_⟩
  · obtain ⟨x, hx, hxn⟩ := h1
    exact ⟨_, push_mem_cycles βc hm hx, fun hb => hxn (hi M x hx hb)⟩
  · intro e he y hy
    obtain ⟨x, hx, hxy⟩ := hs e y hy
    have := add_mem hxy (push_mem_boundaries βc hm (h2 e he hx))
    rwa [sub_add_cancel] at this

lemma relIso_outside (p : Fin M → ℝ) {r R : ℝ} (hr : 0 ≤ r) (hrR : r ≤ R) :
    RelSurj (ContinuousMap.id (Space.{u} M)) (outside p R) (outside p r) ∧
      RelInj (ContinuousMap.id (Space.{u} M)) (outside p R) (outside p r) := by
  have hsub : outside.{u} p R ⊆ outside p r := fun y (hy : R < ‖y.down - p‖) => hrR.trans_lt hy
  have hn (y : outside.{u} p r) : ‖y.1.down - p‖ ≠ 0 := (hr.trans_lt y.2).ne'
  let c (s : ℝ) (y : outside.{u} p r) : ℝ := 1 + s * ((R - r) / ‖y.1.down - p‖)
  let g (s : I) (y : outside.{u} p r) : Space.{u} M := ⟨p + c s y • (y.1.down - p)⟩
  have hg (s : I) (y : outside.{u} p r) :
      ‖(g s y).down - p‖ = ‖y.1.down - p‖ + s * (R - r) := by
    have hc : 0 ≤ c s y := add_nonneg zero_le_one
      (mul_nonneg s.2.1 (div_nonneg (sub_nonneg.2 hrR) (norm_nonneg _)))
    change ‖p + c s y • (y.1.down - p) - p‖ = _
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hc]
    simp only [c]
    rw [add_mul, one_mul, mul_assoc, div_mul_cancel₀ _ (hn y)]
  have hgc : Continuous fun q : I × outside.{u} p r => g q.1 q.2 := by
    have hy : Continuous fun q : I × outside.{u} p r => q.2.1.down - p :=
      (continuous_uliftDown.comp (continuous_subtype_val.comp continuous_snd)).sub
        continuous_const
    refine continuous_uliftUp.comp (continuous_const.add
      (Continuous.smul (f := fun q : I × outside.{u} p r => c q.1 q.2) ?_ hy))
    exact continuous_const.add ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_const.div hy.norm fun q => hn q.2))
  have hgr (s : I) (y : outside.{u} p r) : g s y ∈ outside p r := by
    change r < ‖(g s y).down - p‖
    rw [hg]
    exact lt_of_lt_of_le y.2 (le_add_of_nonneg_right (mul_nonneg s.2.1 (sub_nonneg.2 hrR)))
  have hgR (y : outside.{u} p r) : g 1 y ∈ outside p R := by
    change R < ‖(g 1 y).down - p‖
    have h : r < ‖y.1.down - p‖ := y.2
    rw [hg, Set.Icc.coe_one, one_mul]
    linarith
  have hg0 (y : outside.{u} p r) : g 0 y = y.1 := by
    refine ULift.ext ?_
    change p + c 0 y • (y.1.down - p) = y.1.down
    simp only [c, zero_mul, add_zero, one_smul, add_sub_cancel]
  let i : C(outside.{u} p R, outside.{u} p r) := ⟨inclusion hsub, continuous_inclusion hsub⟩
  let k : C(outside.{u} p r, outside.{u} p R) :=
    ⟨fun y => ⟨g 1 y, hgR y⟩,
      (hgc.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  have hq : (inducedMap F i).QuasiIso := by
    refine Homology.quasiIso_of_homotopy_inverse F i k ?_ ?_
    · have hmem (s : I) (y : outside.{u} p R) : g s (i y) ∈ outside p R := by
        change R < ‖(g s (i y)).down - p‖
        rw [hg]
        exact lt_of_lt_of_le y.2 (le_add_of_nonneg_right (mul_nonneg s.2.1 (sub_nonneg.2 hrR)))
      refine ContinuousMap.Homotopic.symm ⟨{ toFun := fun q => ⟨_, hmem q.1 q.2⟩
                                             continuous_toFun := ?_
                                             map_zero_left := fun y => Subtype.ext (hg0 _)
                                             map_one_left := fun _ => rfl }⟩
      exact (hgc.comp (continuous_fst.prodMk (i.continuous.comp continuous_snd))).subtype_mk _
    · refine ContinuousMap.Homotopic.symm ⟨{ toFun := fun q => ⟨_, hgr q.1 q.2⟩
                                             continuous_toFun := hgc.subtype_mk _
                                             map_zero_left := fun y => Subtype.ext (hg0 _)
                                             map_one_left := fun _ => rfl }⟩
  have hid : (inducedMap F (ContinuousMap.id (Space.{u} M))).QuasiIso :=
    Homology.quasiIso_of_homotopy_inverse F _ (ContinuousMap.id _)
      (ContinuousMap.Homotopic.refl _) (ContinuousMap.Homotopic.refl _)
  exact relIso_of_quasiIso hsub hid hq rfl

end Balls

theorem vanishing_of_thickening {W N : Type u} [TopologicalSpace W] [T2Space W]
    [TopologicalSpace N] [T2Space N] {ι : C(W, N)} (hι : IsOpenEmbedding ι) {A : Set N}
    {C : Set W} (hC : IsCompact C) (hCi : (interior C).Nonempty) (hA : A ⊆ (ι '' C)ᶜ)
    (hq : (inducedMap F (⟨inclusion hA, continuous_inclusion hA⟩ :
      C(A, ((ι '' C)ᶜ : Set N)))).QuasiIso)
    {k K M : ℕ} (hM : 2 * k + 2 + K = M) (hsmall : Small A (2 * k + 2))
    {f : W × (Fin K → ℝ) → Fin M → ℝ} (hf : IsOpenEmbedding f) :
    Vanishing A (k + 1) (k + 1) := by
  have hid : (inducedMap F (ContinuousMap.id N)).QuasiIso :=
    Homology.quasiIso_of_homotopy_inverse F _ (ContinuousMap.id _)
      (ContinuousMap.Homotopic.refl _) (ContinuousMap.Homotopic.refl _)
  obtain ⟨hsA, hiA⟩ := relIso_of_quasiIso (f := ContinuousMap.id N) (A := A) (B := (ι '' C)ᶜ)
    hA hid hq rfl
  obtain ⟨hmW, hsW, hiW⟩ := relIso_of_openEmbedding hι (D := C) (hC.image ι.continuous).isClosed
  have hsmallW : Small Cᶜ (2 * k + 2) := (hsmall.of_relSurj (f := ContinuousMap.id N) hA hsA).of_relInj hmW hiW
  obtain ⟨Y, _, D, h, hD, himg, hsm, -, -, hva⟩ := exists_suspension_iterate K C hC.isClosed
  have hDimg : D = h ⁻¹' (C ×ˢ closedBall 0 1) := by
    rw [← himg, preimage_image_eq D h.injective]
  have hDc : IsCompact D :=
    hDimg ▸ h.isCompact_preimage.2 (hC.prod (isCompact_closedBall _ _))
  let φ : C(Y, Space.{u} M) :=
    ⟨fun y => ⟨f (h y)⟩, continuous_uliftUp.comp (hf.continuous.comp h.continuous)⟩
  have hφ : IsOpenEmbedding φ :=
    Homeomorph.ulift.symm.isOpenEmbedding.comp (hf.comp h.isOpenEmbedding)
  have hφD : IsCompact (φ '' D) := hDc.image φ.continuous
  obtain ⟨hm, hs, hi⟩ := relIso_of_openEmbedding hφ (D := D) hφD.isClosed
  have hsmallE : Small (φ '' D)ᶜ (2 * k + 2 + K) := (hsm _ hsmallW).of_relSurj hm hs
  obtain ⟨p, ε, hε, hball⟩ : ∃ p : Fin M → ℝ, ∃ ε > 0,
      ULift.down ⁻¹' closedBall p ε ⊆ φ '' D := by
    have hne : (interior (φ '' D)).Nonempty := by
      obtain ⟨w, hw⟩ := hCi
      have h0 : (w, (0 : Fin K → ℝ)) ∈ interior (C ×ˢ closedBall (0 : Fin K → ℝ) 1) := by
        rw [interior_prod_eq]
        exact ⟨hw, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self one_pos)⟩
      have h1 : h.symm (w, 0) ∈ interior D := by
        rw [hDimg, ← h.preimage_interior, mem_preimage, h.apply_symm_apply]
        exact h0
      exact ⟨_, hφ.isOpenMap.image_interior_subset D (mem_image_of_mem φ h1)⟩
    obtain ⟨y, hy⟩ := hne
    have hopen : IsOpen (ULift.up.{u} ⁻¹' interior (φ '' D)) :=
      isOpen_interior.preimage continuous_uliftUp
    obtain ⟨ε, hε, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (hopen.mem_nhds (show y.down ∈ ULift.up ⁻¹' interior (φ '' D) from hy))
    exact ⟨y.down, ε, hε, fun z hz => interior_subset (hsub hz)⟩
  obtain ⟨R, hεR, hR⟩ : ∃ R, ε ≤ R ∧ φ '' D ⊆ ULift.down ⁻¹' closedBall p R := by
    have hb := (hφD.image continuous_uliftDown).isBounded
    obtain ⟨R, hR⟩ := hb.subset_closedBall p
    exact ⟨max ε R, le_max_left _ _, fun y hy =>
      Metric.closedBall_subset_closedBall (le_max_right _ _) (hR (mem_image_of_mem _ hy))⟩
  have hsub1 : outside.{u} p R ⊆ (φ '' D)ᶜ := by
    rw [outside_eq_compl]
    exact compl_subset_compl.2 hR
  have hsub2 : (φ '' D)ᶜ ⊆ outside.{u} p ε := by
    rw [outside_eq_compl]
    exact compl_subset_compl.2 hball
  obtain ⟨x₁, hx₁, hx₁n⟩ := (outside_essential_acyclic.{u} p hε).1
  obtain ⟨x₀, hx₀, he⟩ := (relIso_outside p hε.le hεR).1 M x₁ hx₁
  rw [push_id] at he
  have hx₀n : x₀ ∉ boundaries (φ '' D)ᶜ M := fun hb => hx₁n (by
    have := add_mem he (boundaries_mono hsub2 M hb)
    rwa [sub_add_cancel] at this)
  have hvR : Vanishing (outside.{u} p R) (k + 1 + K) (k + 1) := by
    intro u hu n hn x hx
    have hne : k + K + 1 ≠ M := by omega
    have hac := (outside_essential_acyclic.{u} p (hε.trans_le hεR)).2.2 (k + K + 1) hne
    have e : k + 1 + K = k + K + 1 := by omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    revert u hu
    rw [e]
    intro u hu
    obtain ⟨ψ, hψ, hψu⟩ := exists_coboundary_of_cycles (u := u) (A := outside p R)
      fun c hc => hu c (hac hc)
    have h0 : IsRelCocycle (outside.{u} p R) (k + K + 1) 0 := fun _ _ => rfl
    have h1 := square_add_coboundary (i := k + K + 1 - (k + 1)) h0 hψ hx
    rw [zero_add, hψu] at h1
    rw [h1, square, cup_zero_left, map_zero, cup_zero_left, add_zero, LinearMap.zero_apply]
  have hvE : Vanishing (φ '' D)ᶜ (k + 1 + K) (k + 1) := by
    have hsmall' : Small (φ '' D)ᶜ M := hM ▸ hsmallE
    have key (n : ℕ) (hn : n = M) : ∀ y ∈ cycles (φ '' D)ᶜ n, ∃ x ∈ cycles (outside p R) n,
        y - push F (ContinuousMap.id (Space.{u} M)) n x ∈ boundaries (φ '' D)ᶜ n := by
      subst hn
      intro y hy
      rcases hsmall' y hy x₀ (cycles_mono hsub1 _ hx₀) with h1 | h1 | h1
      · refine ⟨0, zero_mem _, ?_⟩
        rwa [map_zero, sub_zero]
      · exact absurd h1 hx₀n
      · refine ⟨x₀, hx₀, ?_⟩
        rwa [push_id]
    exact hvR.of_relSurj (f := ContinuousMap.id _) hsub1 (key _ (by omega))
  have hvY : Vanishing Dᶜ (k + 1 + K) (k + 1) := by
    have e : k + 1 + K = k + K + 1 := by omega
    rw [e] at hvE ⊢
    exact hvE.of_relInj hm hi
  have hvW : Vanishing Cᶜ (k + 1) (k + 1) := hva k (k + 1) le_rfl hvY
  have hvB : Vanishing (ι '' C)ᶜ (k + 1) (k + 1) :=
    hvW.of_relSurj hmW fun y hy => hsW _ y hy
  exact hvB.of_relInj (f := ContinuousMap.id N) hA hiA

end Novikov.HomotopySphere.OddSurgery.Wu
