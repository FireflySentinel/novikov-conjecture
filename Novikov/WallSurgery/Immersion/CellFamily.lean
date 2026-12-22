module

public import Novikov.WallSurgery.Immersion.Cell
public import Novikov.WallSurgery.Immersion.PathLift

@[expose] public section

noncomputable section

open Set Function Metric Module Topology Novikov.Serre Novikov.WallSurgery.Smale
open scoped ContDiff unitInterval Manifold

namespace Novikov.WallSurgery

variable {i n : ℕ}

theorem exists_smooth_vanishing_family {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : C(I × Disk i, Y))
    (hf : ∀ t, ∀ y : Disk i, (y : 𝔼 i) ∈ sphere (0 : 𝔼 i) 1 → f (t, y) = 0) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ (η : ℝ) (w : I → 𝔼 i → Y), 0 < η ∧ η < 1 ∧ SmoothFamily w univ ∧
      (∀ t y, 1 - η ≤ ‖y‖ → w t y = 0) ∧ ∀ t, ∀ y : Disk i, ‖w t y - f (t, y)‖ < ε := by
  have : CompactSpace (Disk i) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  set O : I → Set I := fun a => {t | ∀ y : Disk i, ‖f (t, y) - f (a, y)‖ < ε / 2} with hO
  have hOo : ∀ a, IsOpen (O a) := by
    intro a
    refine isOpen_iff_mem_nhds.2 fun t ht => ?_
    have h1 : ∀ᶠ s in 𝓝 t, ∀ y ∈ (univ : Set (Disk i)), ‖f (s, y) - f (a, y)‖ < ε / 2 := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
      have hc : Continuous fun q : I × Disk i => ‖f q - f (a, q.2)‖ :=
        (f.continuous.sub (f.continuous.comp (continuous_const.prodMk continuous_snd))).norm
      exact hc.continuousAt.preimage_mem_nhds (Iio_mem_nhds (ht y))
    filter_upwards [h1] with s hs y
    exact hs y (mem_univ _)
  have hOm : ∀ a, a ∈ O a := fun a y => by
    rw [sub_self, norm_zero]
    linarith
  have hslice : ∀ a : I, ∃ (η : ℝ) (w : 𝔼 i → Y), 0 < η ∧ η < 1 ∧ ContDiff ℝ ∞ w ∧
      (∀ y, 1 - η ≤ ‖y‖ → w y = 0) ∧ ∀ y : Disk i, ‖w y - f (a, y)‖ < ε / 2 := fun a =>
    exists_smooth_vanishing (f.comp ⟨fun y => (a, y), by fun_prop⟩) (fun y hy => hf a y hy)
      (by linarith)
  choose η w hη0 hη1 hws hwz hwv using hslice
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover O hOo
    fun a _ => mem_iUnion.2 ⟨a, hOm a⟩
  have hsne : s.Nonempty := by
    obtain ⟨a, ha, -⟩ := mem_iUnion₂.1 (hs (mem_univ (0 : I)))
    exact ⟨a, ha⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate (s := (univ : Set I)) isClosed_univ
    (fun a : s => O a) (fun a => hOo a) fun t ht => by
      obtain ⟨a, ha, hta⟩ := mem_iUnion₂.1 (hs ht)
      exact mem_iUnion.2 ⟨⟨a, ha⟩, hta⟩
  have hρ1 : ∀ t, ∑ a, ρ a t = 1 := fun t => by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (mem_univ t)
  refine ⟨s.inf' hsne η, fun t y => ∑ a : s, ρ a t • w a y, (Finset.lt_inf'_iff _).2 fun a _ =>
    hη0 a, ?_, ?_, fun t y hy => ?_, fun t y => ?_⟩
  · obtain ⟨a, ha⟩ := hsne
    exact lt_of_le_of_lt (Finset.inf'_le _ ha) (hη1 a)
  · exact smoothFamily_sum _ fun a _ => (SmoothFamily.param (ρ a).continuous).smul
      (SmoothFamily.of_contDiff (hws a))
  · refine Finset.sum_eq_zero fun a _ => ?_
    rw [hwz a y (le_trans (by linarith [Finset.inf'_le η a.2]) hy), smul_zero]
  · have h1 : ∑ᶠ a : s, ρ a t • w a y ∈ ball (f (t, y)) ε := by
      refine (convex_ball (f (t, y)) ε).finsum_mem (fun a => ρ.nonneg a t)
        (ρ.sum_eq_one (mem_univ t)) fun a ha => ?_
      have h2 : t ∈ O a := hρ a (subset_tsupport _ ha)
      rw [mem_ball, dist_eq_norm]
      have h3 := h2 y
      have h4 := hwv a y
      have h5 := norm_sub_le_norm_sub_add_norm_sub (w a y) (f (a, y)) (f (t, y))
      rw [norm_sub_rev (f (a, y))] at h5
      linarith
    rw [finsum_eq_sum_of_fintype, mem_ball, dist_eq_norm] at h1
    exact h1

theorem exists_smooth_vanishing_rel {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : C(I × Disk i, Y))
    (hf : ∀ t, ∀ y : Disk i, (y : 𝔼 i) ∈ sphere (0 : 𝔼 i) 1 → f (t, y) = 0)
    {w₀ w₁ : 𝔼 i → Y} (hw₀ : ContDiff ℝ ∞ w₀) (hw₁ : ContDiff ℝ ∞ w₁)
    (h₀ : ∀ y : Disk i, w₀ y = f (0, y)) (h₁ : ∀ y : Disk i, w₁ y = f (1, y)) {η₀ : ℝ}
    (hη₀ : 0 < η₀) (hz₀ : ∀ y, 1 - η₀ ≤ ‖y‖ → w₀ y = 0) (hz₁ : ∀ y, 1 - η₀ ≤ ‖y‖ → w₁ y = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (w : I → 𝔼 i → Y), 0 < η ∧ η < 1 ∧ SmoothFamily w univ ∧
      (∀ t y, 1 - η ≤ ‖y‖ → w t y = 0) ∧ (∀ t, ∀ y : Disk i, ‖w t y - f (t, y)‖ < ε) ∧
      (∀ y : Disk i, w 0 y = f (0, y)) ∧ ∀ y : Disk i, w 1 y = f (1, y) := by
  obtain ⟨η, v, hη, hη1, hvs, hvz, hvv⟩ := exists_smooth_vanishing_family f hf
    (show 0 < ε / 4 by linarith)
  set w : I → 𝔼 i → Y := fun t y =>
    v t y + (1 - (t : ℝ)) • (w₀ y - v 0 y) + (t : ℝ) • (w₁ y - v 1 y) with hw
  have hw0 : ∀ y, w 0 y = w₀ y := fun y => by
    simp only [hw, Set.Icc.coe_zero]
    module
  have hw1 : ∀ y, w 1 y = w₁ y := fun y => by
    simp only [hw, Set.Icc.coe_one]
    module
  have hv : ∀ e : I, SmoothFamily (fun _ : I => v e) univ := fun e =>
    hvs.reindex (continuous_const (y := e))
  refine ⟨min η η₀, w, lt_min hη hη₀, (min_le_left _ _).trans_lt hη1, ?_, fun t y hy => ?_,
    fun t y => ?_, fun y => (hw0 y).trans (h₀ y), fun y => (hw1 y).trans (h₁ y)⟩
  · exact (hvs.add ((SmoothFamily.param (by fun_prop)).smul
      ((SmoothFamily.of_contDiff hw₀).sub (hv 0)))).add
      ((SmoothFamily.param (by fun_prop)).smul ((SmoothFamily.of_contDiff hw₁).sub (hv 1)))
  · have h1 : 1 - η ≤ ‖y‖ := by linarith [min_le_left η η₀]
    have h2 : 1 - η₀ ≤ ‖y‖ := by linarith [min_le_right η η₀]
    simp only [hw, hvz _ y h1, hz₀ y h2, hz₁ y h2, sub_zero, smul_zero, add_zero]
  · have h1 : ‖w₀ y - v 0 y‖ ≤ ε / 4 := by
      rw [h₀ y, norm_sub_rev]
      exact (hvv 0 y).le
    have h2 : ‖w₁ y - v 1 y‖ ≤ ε / 4 := by
      rw [h₁ y, norm_sub_rev]
      exact (hvv 1 y).le
    have h3 : ‖(1 - (t : ℝ)) • (w₀ y - v 0 y)‖ ≤ ε / 4 := by
      rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 t.2.2)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ t.2.1)).trans h1
    have h4 : ‖(t : ℝ) • (w₁ y - v 1 y)‖ ≤ ε / 4 := by
      rw [norm_smul, Real.norm_of_nonneg t.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans h2
    have h5 : w t y - f (t, y) = (v t y - f (t, y)) + (1 - (t : ℝ)) • (w₀ y - v 0 y) +
        (t : ℝ) • (w₁ y - v 1 y) := by
      simp only [hw]
      abel
    rw [h5]
    refine lt_of_le_of_lt (norm_add₃_le ..) ?_
    linarith [hvv t y]

structure CellExtensionFamily (i n : ℕ) (hin : i ≤ n) (h b : I → 𝔼 n → 𝔼 n)
    (L : I → 𝔼 n → 𝔼 n →L[ℝ] 𝔼 n) (g₀ g₁ : 𝔼 n → 𝔼 n) (A U : Set (𝔼 n)) where
  domain : Set (𝔼 n)
  rimDomain : Set (𝔼 n)
  toFun : I → 𝔼 n → 𝔼 n
  base : I → I → 𝔼 n → 𝔼 n
  frame : I → I → 𝔼 n → 𝔼 n →L[ℝ] 𝔼 n
  isOpen_domain : IsOpen domain
  core_subset : roundCore i n ⊆ domain
  domain_subset : domain ⊆ U
  isOpen_rimDomain : IsOpen rimDomain
  rim_subset : roundRim i n ⊆ rimDomain
  rimDomain_subset : rimDomain ⊆ A ∩ domain
  outer_subset : ∀ x ∈ domain, 1 ≤ ‖prCoords hin x‖ → x ∈ rimDomain
  smooth : SmoothFamily toFun domain
  injective_fderiv : ∀ t, ∀ x ∈ domain, Injective (fderiv ℝ (toFun t) x)
  eqOn : ∀ t, EqOn (toFun t) (h t) rimDomain
  eqOn_zero : EqOn (toFun 0) g₀ domain
  eqOn_one : EqOn (toFun 1) g₁ domain
  continuousOn_base : ContinuousOn (fun w : (I × I) × 𝔼 n => base w.1.1 w.1.2 w.2) (univ ×ˢ domain)
  continuousOn_frame :
    ContinuousOn (fun w : (I × I) × 𝔼 n => frame w.1.1 w.1.2 w.2) (univ ×ˢ domain)
  injective_frame : ∀ s t, ∀ x ∈ domain, Injective (frame s t x)
  base_zero : ∀ t, EqOn (base 0 t) (b t) domain
  base_one : ∀ t, EqOn (base 1 t) (toFun t) domain
  frame_zero : ∀ t, EqOn (frame 0 t) (L t) domain
  frame_one : ∀ t, EqOn (frame 1 t) (fderiv ℝ (toFun t)) domain
  base_rim : ∀ s t, EqOn (base s t) (b t) rimDomain
  frame_rim : ∀ s t, EqOn (frame s t) (L t) rimDomain
  base_left : ∀ s, EqOn (base s 0) (b 0) domain
  base_right : ∀ s, EqOn (base s 1) (b 1) domain
  frame_left : ∀ s, EqOn (frame s 0) (L 0) domain
  frame_right : ∀ s, EqOn (frame s 1) (L 1) domain

def relativeFrames {i n : ℕ} (Ψ : C(I × Disk i, 𝔼 n →L[ℝ] 𝔼 n)) :
    Set C(I × Disk i, 𝔼 n →L[ℝ] 𝔼 n) :=
  {M | (∀ w, Injective (M w)) ∧
    (∀ w : I × Disk i, (w.2 : 𝔼 i) ∈ sphere (0 : 𝔼 i) 1 → M w = Ψ w) ∧
    ∀ w : I × Disk i, w.1 = 0 ∨ w.1 = 1 → M w = Ψ w}

theorem joinedIn_relativeFrames {Ψ : C(I × Disk i, 𝔼 n →L[ℝ] 𝔼 n)}
    (c d : C(I × Disk i, 𝔼 n →L[ℝ] 𝔼 n))
    (M : C(I × (I × Disk i), 𝔼 n →L[ℝ] 𝔼 n)) (h0 : ∀ w, M (0, w) = c w)
    (h1 : ∀ w, M (1, w) = d w) (h2 : ∀ s w, Injective (M (s, w)))
    (h3 : ∀ s (w : I × Disk i), (w.2 : 𝔼 i) ∈ sphere (0 : 𝔼 i) 1 → M (s, w) = Ψ w)
    (h4 : ∀ s (w : I × Disk i), w.1 = 0 ∨ w.1 = 1 → M (s, w) = Ψ w) :
    JoinedIn (relativeFrames Ψ) c d :=
  ⟨⟨M.curry, ContinuousMap.ext h0, ContinuousMap.ext h1⟩, fun s => ⟨h2 s, h3 s, h4 s⟩⟩

theorem exists_familyThickening (hin : i < n)
    {h b : I → 𝔼 n → 𝔼 n} {L : I → 𝔼 n → 𝔼 n →L[ℝ] 𝔼 n} {g₀ g₁ : 𝔼 n → 𝔼 n} {A U : Set (𝔼 n)}
    (hA : IsOpen A) (hrim : roundRim i n ⊆ A) (hU : IsOpen U) (hcore : roundCore i n ⊆ U)
    (hh : SmoothFamily h A) (hhi : ∀ t, ∀ x ∈ A, Injective (fderiv ℝ (h t) x))
    (hL : ContinuousOn (fun w : I × 𝔼 n => L w.1 w.2) (univ ×ˢ U))
    (hLi : ∀ t, ∀ x ∈ U, Injective (L t x))
    (hbh : ∀ t, ∀ x ∈ A ∩ U, b t x = h t x ∧ L t x = fderiv ℝ (h t) x)
    (hg₀ : ContDiff ℝ ∞ g₀) (hg₁ : ContDiff ℝ ∞ g₁)
    (h0 : ∀ x ∈ U, b 0 x = g₀ x ∧ L 0 x = fderiv ℝ g₀ x)
    (h1 : ∀ x ∈ U, b 1 x = g₁ x ∧ L 1 x = fderiv ℝ g₁ x) :
    ∃ (Ωg : Set (𝔼 n)) (G : I → 𝔼 n → 𝔼 n) (Ψ Q : C(I × Disk i, 𝔼 n →L[ℝ] 𝔼 n)),
      IsOpen Ωg ∧ (∀ u : 𝔼 i, ‖u‖ ≤ 1 → coordinateInclusion i n u ∈ Ωg) ∧ SmoothFamily G Ωg ∧
      G 0 = g₀ ∧ G 1 = g₁ ∧ (∀ w, Ψ w = L w.1 (coordinateInclusion i n w.2)) ∧
      (∀ w, Q w = fderiv ℝ (G w.1) (coordinateInclusion i n w.2)) ∧
      (∀ t (x : Sphere i), G t (coordinateInclusion i n x) = h t (coordinateInclusion i n x) ∧
        fderiv ℝ (G t) (coordinateInclusion i n x) =
          fderiv ℝ (h t) (coordinateInclusion i n x)) ∧
      JoinedIn (relativeFrames Ψ) Ψ Q := by
  classical
  set ι := coordinateInclusion i n with hι
  set π := prCoords hin.le with hπ
  set N := cellNormal i n hin.le with hN
  have hπι : ∀ u, π (ι u) = u := prCoords_coordinateInclusion hin.le
  have hNι : ∀ u, N (ι u) = 0 := cellNormal_coordinateInclusion hin.le
  have hsplit : ∀ x, ι (π x) + N x = x := add_cellNormal hin.le
  have hNN : ∀ x, N (N x) = N x := fun x => by
    change N x - ι (π (N x)) = N x
    have h2 : π (N x) = 0 := by
      change π (x - ι (π x)) = 0
      rw [map_sub, hπι, sub_self]
    rw [h2, map_zero, sub_zero]
  have hπN : ∀ x, π (N x) = 0 := fun x => by
    change π (x - ι (π x)) = 0
    rw [map_sub, hπι, sub_self]
  have hπn1 : ‖π‖ ≤ 1 := π.opNorm_le_bound zero_le_one fun x =>
    (norm_prCoords_le hin.le x).trans_eq (one_mul _).symm
  have hNn : ‖N‖ ≤ 1 := N.opNorm_le_bound zero_le_one fun x =>
    (norm_cellNormal_le hin.le x).trans_eq (one_mul _).symm
  have hcoreU : ∀ y : 𝔼 i, ‖y‖ ≤ 1 → ι y ∈ U := fun y hy =>
    hcore ⟨y, mem_closedBall_zero_iff.2 hy, rfl⟩
  have hrimA : ∀ y : 𝔼 i, ‖y‖ = 1 → ι y ∈ A := fun y hy =>
    hrim ⟨y, mem_sphere_zero_iff_norm.2 hy, rfl⟩
  have hat : ∀ t, ∀ x ∈ A, ContDiffAt ℝ ∞ (h t) x := fun t x hx => hh.contDiffAt t x hx
  set Ωi : Set (𝔼 i) := ι ⁻¹' (A ∩ U) with hΩi
  have hΩio : IsOpen Ωi := (hA.inter hU).preimage ι.continuous
  have hSΩi : sphere (0 : 𝔼 i) 1 ⊆ Ωi := fun y hy => by
    have h1 := mem_sphere_zero_iff_norm.1 hy
    exact ⟨hrimA y h1, hcoreU y h1.le⟩
  set F : I → 𝔼 i → 𝔼 n := fun t y => h t (ι y) with hF
  have hFs : SmoothFamily F Ωi :=
    hh.comp (SmoothFamily.of_contDiff ι.contDiff) fun _ y hy => hy.1
  have hDF : ∀ t, ∀ y ∈ Ωi, ∀ w, fderiv ℝ (F t) y w = fderiv ℝ (h t) (ι y) (ι w) := by
    intro t y hy w
    have h1 := fderiv_comp y ((hat t _ hy.1).differentiableAt (by simp)) ι.differentiableAt
    change fderiv ℝ (h t ∘ ι) y w = _
    rw [h1, ContinuousLinearMap.comp_apply, ι.fderiv]
  have hDhc : ContinuousOn (fun w : I × 𝔼 n => fderiv ℝ (h w.1) w.2) (univ ×ˢ A) :=
    hh.fderiv.continuousOn_eval
  set ψ : I → Sphere i → 𝔼 n →L[ℝ] 𝔼 n := fun t x => fderiv ℝ (h t) (ι x) with hψ
  have hψc : Continuous fun w : I × Sphere i => ψ w.1 w.2 :=
    hDhc.comp_continuous (f := fun w : I × Sphere i => (w.1, ι w.2))
      (continuous_fst.prodMk (ι.continuous.comp (continuous_subtype_val.comp continuous_snd)))
      fun w => ⟨mem_univ _, (hSΩi w.2.2).1⟩
  have hψi : ∀ t x, Injective (ψ t x) := fun t x => hhi t _ (hSΩi x.2).1
  obtain ⟨Y, hY⟩ := exists_germData F hSΩi hFs ψ hin hψc hψi
    fun t x w => hDF t x (hSΩi x.2) w
  have hge : ∀ (g : 𝔼 n → 𝔼 n), ContDiff ℝ ∞ g → ∀ e : I,
      (∀ x ∈ U, b e x = g x ∧ L e x = fderiv ℝ g x) → ∃ z : TransversalDisk i n n,
        transversalRestriction z = Y e ∧ (∀ x : Disk i, z.1.2.1 x = L e (ι x)) ∧
          ∀ x : Disk i, z.1.1 x = g (ι x) := by
    intro g hg e he
    have hgι : ContDiff ℝ ∞ (g ∘ ι) := hg.comp ι.contDiff
    have hDg : ∀ y, fderiv ℝ (g ∘ ι) y = fderiv ℝ g (ι y) ∘L ι := fun y => by
      rw [fderiv_comp y (hg.differentiable (by simp) _) ι.differentiableAt, ι.fderiv]
    have hLD : ∀ x : Disk i, L e (ι x) = fderiv ℝ g (ι x) := fun x =>
      (he _ (hcoreU _ (mem_closedBall_zero_iff.1 x.2))).2
    have hgi : ∀ y ∈ closedBall (0 : 𝔼 i) 1, Injective (fderiv ℝ (g ∘ ι) y) := by
      intro y hy
      have hyU := hcoreU y (mem_closedBall_zero_iff.1 hy)
      rw [hDg, ← (he _ hyU).2]
      refine (hLi e _ hyU).comp fun a c hac => ?_
      rw [← hπι a, ← hπι c]
      exact congrArg π hac
    set zd : DiskImm i n := ⟨fun x => g (ι x), g ∘ ι, hgι, fun _ => rfl, hgi⟩ with hzd
    have hzderiv : ∀ x : Disk i, zd.deriv x = fderiv ℝ g (ι x) ∘L ι := fun x => by
      rw [zd.deriv_eq_fderiv hgι (fun _ => rfl) x, hDg]
    have hLc : Continuous fun x : Disk i => L e (ι x) :=
      hL.comp_continuous (f := fun x : Disk i => (e, ι x))
        (continuous_const.prodMk (ι.continuous.comp continuous_subtype_val))
        fun x => ⟨mem_univ _, hcoreU _ (mem_closedBall_zero_iff.1 x.2)⟩
    let z : TransversalDisk i n n := ⟨(zd, ⟨⟨fun x => L e (ι x), hLc⟩, fun x =>
      hLi e _ (hcoreU _ (mem_closedBall_zero_iff.1 x.2))⟩), fun x => by
        change L e (ι x) ∘L ι = zd.deriv x
        rw [hzderiv, hLD]⟩
    refine ⟨z, ?_, fun _ => rfl, fun _ => rfl⟩
    refine TransversalSphere.ext_of_data _ _ ?_ fun x => ?_
    · change (fun x : Sphere i => g (ι x)) = (Y e).1.1.g
      rw [(hY e).1]
      funext x
      have hx : ι x ∈ A ∩ U := hSΩi x.2
      exact (he _ hx.2).1.symm.trans (hbh e _ hx).1
    · change L e (ι x) = (Y e).1.2.1 x
      rw [(hY e).2 x]
      exact (hbh e _ (hSΩi x.2)).2
  obtain ⟨z₀, hz₀, hz₀L, hz₀g⟩ := hge g₀ hg₀ 0 h0
  obtain ⟨z₁, hz₁, hz₁L, hz₁g⟩ := hge g₁ hg₁ 1 h1
  have hΨc : Continuous fun w : I × Disk i => L w.1 (ι w.2) :=
    hL.comp_continuous (f := fun w : I × Disk i => (w.1, ι w.2))
      (continuous_fst.prodMk (ι.continuous.comp (continuous_subtype_val.comp continuous_snd)))
      fun w => ⟨mem_univ _, hcoreU _ (mem_closedBall_zero_iff.1 w.2.2)⟩
  set Ψ : C(I × Disk i, 𝔼 n →L[ℝ] 𝔼 n) := ⟨fun w => L w.1 (ι w.2), hΨc⟩ with hΨ
  have hΨi : ∀ w, Injective (Ψ w) := fun w =>
    hLi _ _ (hcoreU _ (mem_closedBall_zero_iff.1 w.2.2))
  have hΨS : ∀ t (y : Disk i), (y : 𝔼 i) ∈ sphere (0 : 𝔼 i) 1 →
      Ψ (t, y) = fderiv ℝ (h t) (ι y) := fun t y hy => (hbh t _ (hSΩi hy)).2
  obtain ⟨Z, hZ0, hZ1, hZr, Φ, hΦi, hΦ0, hΦ1, hΦS, hΦl, hΦr⟩ :=
    exists_transversalDisk_path hin hin Y z₀ z₁ hz₀ hz₁ Ψ hΨi
      (fun x => (hz₀L x).symm) (fun x => (hz₁L x).symm) fun t x => by
        rw [(hY t).2 x]
        exact hΨS t (sphereToDisk x) x.2
  set zd : I → DiskImm i n := fun t => (Z t).1.1 with hzd
  have hzdc : Continuous zd :=
    continuous_fst.comp (continuous_subtype_val.comp Z.continuous)
  have hφc : Continuous fun w : I × Disk i => (Z w.1).1.2.1 w.2 :=
    (continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp
      (Z.continuous.comp continuous_fst)))).eval continuous_snd
  set φ : C(I × Disk i, 𝔼 n →L[ℝ] 𝔼 n) := ⟨fun w => (Z w.1).1.2.1 w.2, hφc⟩ with hφ
  have hφi : ∀ w, Injective (φ w) := fun w => (Z w.1).1.2.2 w.2
  have hφι : ∀ t (y : Disk i), φ (t, y) ∘L ι = (zd t).deriv y := fun t y => (Z t).2 y
  have hzg : ∀ t (x : Sphere i), zd t (sphereToDisk x) = h t (ι x) := by
    intro t x
    have h1 := congrArg (fun w : TransversalSphere i n n => w.1.1.g x) (hZr t)
    change zd t (sphereToDisk x) = (Y t).1.1.g x at h1
    rw [h1, (hY t).1]
  have hzψ : ∀ t (x : Sphere i), φ (t, sphereToDisk x) = fderiv ℝ (h t) (ι x) := by
    intro t x
    have h1 := congrArg (fun w : TransversalSphere i n n => w.1.2.1 x) (hZr t)
    change φ (t, sphereToDisk x) = (Y t).1.2.1 x at h1
    rw [h1, (hY t).2 x]
  have : CompactSpace (Disk i) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  obtain ⟨ε, hε, hεi⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ (y : I × Disk i) (M : 𝔼 n →L[ℝ] 𝔼 n), ‖M‖ < ε →
      Injective ⇑(φ y + M : 𝔼 n →L[ℝ] 𝔼 n) := by
    have h1 : ∀ᶠ M in 𝓝 (0 : 𝔼 n →L[ℝ] 𝔼 n), ∀ y ∈ (univ : Set (I × Disk i)),
        Injective ⇑(φ y + M : 𝔼 n →L[ℝ] 𝔼 n) := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun y _ => ?_
      have hc : Continuous fun p : (𝔼 n →L[ℝ] 𝔼 n) × (I × Disk i) => φ p.2 + p.1 :=
        (φ.continuous.comp continuous_snd).add continuous_fst
      refine hc.continuousAt.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
      change Injective ⇑(φ y + 0 : 𝔼 n →L[ℝ] 𝔼 n)
      rw [add_zero]
      exact hφi y
    obtain ⟨ε, hε, hb'⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨ε, hε, fun y M hM => hb' (by rwa [dist_zero_right]) y (mem_univ _)⟩
  obtain ⟨r₀, hr₀0, hr₀1, hr₀⟩ : ∃ r₀ : ℝ, 0 < r₀ ∧ r₀ < 1 / 2 ∧
      ∀ y : 𝔼 i, 1 - r₀ ≤ ‖y‖ → ‖y‖ ≤ 1 + r₀ → y ∈ Ωi := by
    obtain ⟨δ, hδ, hsub⟩ := (isCompact_sphere (0 : 𝔼 i) 1).exists_cthickening_subset_open hΩio hSΩi
    refine ⟨min δ (1 / 4), lt_min hδ (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun y h1 h2 => hsub ?_⟩
    have h3 := min_le_left δ (1 / 4)
    have h4 := min_le_right δ (1 / 4)
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [norm_zero] at h1
      linarith
    refine mem_cthickening_of_dist_le y (‖y‖⁻¹ • y) δ _
      (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hy0)) ?_
    have hn : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have h5 : y - ‖y‖⁻¹ • y = (1 - ‖y‖⁻¹) • y := by rw [sub_smul, one_smul]
    have h6 : ‖y - ‖y‖⁻¹ • y‖ = |‖y‖ - 1| := by
      rw [h5, norm_smul, Real.norm_eq_abs]
      nth_rewrite 2 [← abs_of_pos hn]
      rw [← abs_mul, sub_mul, one_mul, inv_mul_cancel₀ hn.ne']
    rw [dist_eq_norm, h6]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hzs : SmoothFamily (fun t => (zd t).ext) (closedBall (0 : 𝔼 i) 1) := smoothFamily_ext hzdc
  have hFD : ∀ t, ∀ y ∈ Ωi, DifferentiableAt ℝ (F t) y := fun t y hy =>
    (hFs.contDiffAt t y hy).differentiableAt (by simp)
  have hzD : ∀ t (y : 𝔼 i), DifferentiableAt ℝ (zd t).ext y := fun t y =>
    (zd t).contDiff_ext.differentiable (by simp) y
  obtain ⟨Cκ, hCκ0, hCκ⟩ := norm_fderiv_rimCutoff_le (k := i)
  set ε' : ℝ := ε / 4 / (1 + 2 * Cκ) with hε'
  have hC1 : (0 : ℝ) < 1 + 2 * Cκ := by linarith
  have hε'0 : 0 < ε' := div_pos (by linarith) hC1
  obtain ⟨η, hη0, hη1, hηr, hηd⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ 2 * η ≤ r₀ ∧
      ∀ t, ∀ y : 𝔼 i, ‖y‖ ≤ 1 → 1 - 2 * η ≤ ‖y‖ → y ∈ Ωi ∧
        ‖fderiv ℝ (F t) y - fderiv ℝ (zd t).ext y‖ ≤ ε' ∧
          ‖F t y - (zd t).ext y‖ ≤ ε' * (2 * η) := by
    have hsph : ∀ t, ∀ x : Sphere i, F t x = (zd t).ext x ∧
        fderiv ℝ (F t) x = fderiv ℝ (zd t).ext x := by
      intro t x
      refine ⟨((hzg t x).symm.trans ((zd t).ext_apply (sphereToDisk x)).symm), ?_⟩
      have h1 : fderiv ℝ (zd t).ext x = φ (t, sphereToDisk x) ∘L ι := (hφι t (sphereToDisk x)).symm
      rw [h1, hzψ]
      ext1 u
      exact hDF t x (hSΩi x.2) u
    obtain ⟨δ₁, hδ₁, hsub⟩ :=
      (isCompact_sphere (0 : 𝔼 i) 1).exists_cthickening_subset_open hΩio hSΩi
    set K : Set (𝔼 i) := closedBall 0 1 ∩ cthickening δ₁ (sphere 0 1) with hK
    have hKc : IsCompact K := (isCompact_closedBall _ _).inter_right isClosed_cthickening
    set dD : I × 𝔼 i → 𝔼 i →L[ℝ] 𝔼 n := fun w =>
      fderiv ℝ (F w.1) w.2 - fderiv ℝ (zd w.1).ext w.2 with hdD
    have hdc : ContinuousOn dD (univ ×ˢ K) :=
      (hFs.fderiv.continuousOn_eval.mono (prod_mono_right fun y hy => hsub hy.2)).sub
        (hzs.fderiv.continuousOn_eval.mono (prod_mono_right inter_subset_left))
    obtain ⟨δu, hδu, huc⟩ := Metric.uniformContinuousOn_iff.1
      ((isCompact_univ.prod hKc).uniformContinuousOn_of_continuous hdc) ε' hε'0
    obtain ⟨η, hη0, hη1, hηδ, hηu, hηr⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ 2 * η ≤ δ₁ ∧
        2 * η < δu ∧ 2 * η ≤ r₀ := by
      refine ⟨min (min (1 / 4) (δ₁ / 2)) (min (δu / 3) (r₀ / 2)), lt_min (lt_min (by norm_num)
        (by linarith)) (lt_min (by linarith) (by linarith)), ?_, ?_, ?_, ?_⟩
      · exact (min_le_left _ _).trans (min_le_left _ _)
      · linarith [min_le_left (min (1 / 4) (δ₁ / 2)) (min (δu / 3) (r₀ / 2)),
          min_le_right (1 / 4 : ℝ) (δ₁ / 2)]
      · linarith [min_le_right (min (1 / 4) (δ₁ / 2)) (min (δu / 3) (r₀ / 2)),
          min_le_left (δu / 3) (r₀ / 2)]
      · linarith [min_le_right (min (1 / 4) (δ₁ / 2)) (min (δu / 3) (r₀ / 2)),
          min_le_right (δu / 3) (r₀ / 2)]
    refine ⟨η, hη0, hη1, hηr, fun t y hy1 hy2 => ?_⟩
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hy2
      linarith
    have hn : 0 < ‖y‖ := norm_pos_iff.2 hy0
    set p : 𝔼 i := ‖y‖⁻¹ • y with hp
    have hp1 : ‖p‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hy0
    have hpS : p ∈ sphere (0 : 𝔼 i) 1 := mem_sphere_zero_iff_norm.2 hp1
    have hyp : y = ‖y‖ • p := (smul_inv_smul₀ hn.ne' y).symm
    have hseg : ∀ q ∈ segment ℝ p y, q ∈ K ∧ dist q p ≤ 2 * η := by
      intro q hq
      have h1 : q ∈ closedBall (0 : 𝔼 i) 1 := (convex_closedBall (0 : 𝔼 i) 1).segment_subset
        (mem_closedBall_zero_iff.2 hp1.le) (mem_closedBall_zero_iff.2 hy1) hq
      have h2 : dist q p ≤ 2 * η := by
        have h3 : dist y p ≤ 2 * η := by
          have h4 : y - p = (‖y‖ - 1) • p := by
            conv_lhs => arg 1; rw [hyp]
            rw [sub_smul, one_smul]
          rw [dist_eq_norm, h4, norm_smul, hp1, mul_one, Real.norm_eq_abs,
            abs_of_nonpos (by linarith)]
          linarith
        have h5 := (convex_closedBall p (2 * η)).segment_subset
          (mem_closedBall_self (by linarith)) (mem_closedBall.2 h3) hq
        exact mem_closedBall.1 h5
      exact ⟨⟨h1, mem_cthickening_of_dist_le _ p _ _ hpS (h2.trans hηδ)⟩, h2⟩
    have hbound : ∀ q ∈ segment ℝ p y, ‖dD (t, q)‖ ≤ ε' := by
      intro q hq
      obtain ⟨h1, h2⟩ := hseg q hq
      have h3 : dD (t, p) = 0 := sub_eq_zero.2 (hsph t ⟨p, hpS⟩).2
      have hpK : p ∈ K := (hseg p (left_mem_segment ℝ p y)).1
      have h4 := huc (t, q) ⟨mem_univ _, h1⟩ (t, p) ⟨mem_univ _, hpK⟩ (by
        rw [dist_prod_same_left]
        exact h2.trans_lt hηu)
      rw [h3, dist_zero_right] at h4
      exact h4.le
    have hyK := (hseg y (right_mem_segment ℝ p y)).1
    refine ⟨hsub hyK.2, hbound y (right_mem_segment ℝ p y), ?_⟩
    have h1 := (convex_segment p y).norm_image_sub_le_of_norm_fderiv_le
      (f := F t - (zd t).ext) (C := ε')
      (fun q hq => (hFD t q (hsub (hseg q hq).1.2)).sub (hzD t q))
      (fun q hq => by
        rw [fderiv_sub (hFD t q (hsub (hseg q hq).1.2)) (hzD t q)]
        exact hbound q hq) (left_mem_segment ℝ p y) (right_mem_segment ℝ p y)
    have h2 : (F t - (zd t).ext) p = 0 := sub_eq_zero.2 (hsph t ⟨p, hpS⟩).1
    rw [h2, sub_zero] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ hε'0.le)
    rw [← dist_eq_norm]
    exact (hseg y (right_mem_segment ℝ p y)).2
  set κ : 𝔼 i → ℝ := rimCutoff η with hκ
  have hκs : ContDiff ℝ ∞ κ := contDiff_rimCutoff η
  have hsqle : ∀ y : 𝔼 i, ‖y‖ ≤ 1 → ‖y‖ ^ 2 ≤ ‖y‖ := fun y hy => by
    rw [sq]
    exact mul_le_of_le_one_left (norm_nonneg _) hy
  set zf : I → 𝔼 i → 𝔼 n := fun t y => (zd t).ext y + κ y • (F t y - (zd t).ext y) with hzf
  set Ωz : Set (𝔼 i) := ball 0 1 ∪ (Ωi ∩ {y | 1 - η / 2 < ‖y‖}) with hΩz
  have hΩzo : IsOpen Ωz := isOpen_ball.union (hΩio.inter (isOpen_lt continuous_const continuous_norm))
  have hdiskz : ∀ y : 𝔼 i, ‖y‖ ≤ 1 → y ∈ Ωz := by
    intro y hy
    rcases lt_or_eq_of_le hy with h | h
    · exact Or.inl (mem_ball_zero_iff.2 h)
    · refine Or.inr ⟨hSΩi (mem_sphere_zero_iff_norm.2 h), ?_⟩
      change 1 - η / 2 < ‖y‖
      linarith
  have hsq : Continuous fun y : 𝔼 i => ‖y‖ ^ 2 := continuous_norm.pow 2
  have hκ1 : ∀ y : 𝔼 i, 1 - η < ‖y‖ ^ 2 → ∀ t, zf t =ᶠ[𝓝 y] F t := by
    intro y hy t
    filter_upwards [(isOpen_lt continuous_const hsq).mem_nhds hy] with w hw
    have h1 : κ w = 1 := rimCutoff_of_ge hη0 (le_of_lt hw)
    simp only [hzf, h1, one_smul, add_sub_cancel]
  have hκ0 : ∀ y : 𝔼 i, ‖y‖ ^ 2 < 1 - 2 * η → ∀ t, zf t =ᶠ[𝓝 y] (zd t).ext := by
    intro y hy t
    filter_upwards [(isOpen_lt hsq continuous_const).mem_nhds hy] with w hw
    have h1 : κ w = 0 := rimCutoff_of_le hη0 (le_of_lt hw)
    simp only [hzf, h1, zero_smul, add_zero]
  have hzfs : SmoothFamily zf Ωz := by
    refine smoothFamily_of_local fun y hy => ?_
    by_cases h1 : y ∈ ball (0 : 𝔼 i) 1
    · have h1' := mem_ball_zero_iff.1 h1
      by_cases h2 : ‖y‖ ^ 2 < 1 - 2 * η
      · refine ⟨fun t => (zd t).ext, closedBall 0 1, hzs, mem_nhdsWithin_of_mem_nhds
          (Filter.mem_of_superset (isOpen_ball.mem_nhds h1) ball_subset_closedBall), ?_,
          ball_subset_closedBall h1⟩
        filter_upwards [(isOpen_lt hsq continuous_const).mem_nhds h2] with w hw t
        exact (hκ0 w hw t).eq_of_nhds
      · have h3 : y ∈ Ωi := (hηd 0 y h1'.le (by linarith [hsqle y h1'.le, not_lt.1 h2])).1
        refine ⟨zf, Ωi ∩ ball 0 1, ?_, mem_nhdsWithin_of_mem_nhds
          ((hΩio.inter isOpen_ball).mem_nhds ⟨h3, h1⟩), Filter.Eventually.of_forall
          fun _ _ => rfl, h3, h1⟩
        exact (hzs.mono (inter_subset_right.trans ball_subset_closedBall)).add
          ((SmoothFamily.of_contDiff hκs).smul ((hFs.mono inter_subset_left).sub
            (hzs.mono (inter_subset_right.trans ball_subset_closedBall))))
    · have h2 := hy.resolve_left h1
      have h3 : 1 - η < ‖y‖ ^ 2 := by
        have h4 : 1 - η / 2 < ‖y‖ := h2.2
        have h5 : (1 - η / 2) ^ 2 < ‖y‖ ^ 2 :=
          pow_lt_pow_left₀ h4 (by linarith) two_ne_zero
        nlinarith
      refine ⟨F, Ωi, hFs, mem_nhdsWithin_of_mem_nhds (hΩio.mem_nhds h2.1), ?_, h2.1⟩
      filter_upwards [(isOpen_lt continuous_const hsq).mem_nhds h3] with w hw t
      exact (hκ1 w hw t).eq_of_nhds
  have hzfD : ∀ t, ∀ y ∈ Ωz, DifferentiableAt ℝ (zf t) y := fun t y hy =>
    (hzfs.contDiffAt t y hy).differentiableAt (by simp)
  set δz : C(I × Disk i, 𝔼 i →L[ℝ] 𝔼 n) := ⟨fun w => fderiv ℝ (zf w.1) w.2 - (zd w.1).deriv w.2,
    (hzfs.fderiv.continuousOn_eval.comp_continuous (f := fun w : I × Disk i => (w.1, (w.2 : 𝔼 i)))
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      fun w => ⟨mem_univ _, hdiskz _ (mem_closedBall_zero_iff.1 w.2.2)⟩).sub
    (DiskImm.continuous_deriv.comp
      ((hzdc.comp continuous_fst).prodMk continuous_snd))⟩ with hδz
  have hδε : ∀ w, ‖δz w‖ ≤ ε / 4 := by
    rintro ⟨t, y⟩
    have hy1 : ‖(y : 𝔼 i)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
    change ‖fderiv ℝ (zf t) y - fderiv ℝ (zd t).ext y‖ ≤ ε / 4
    by_cases h2 : ‖(y : 𝔼 i)‖ ^ 2 < 1 - 2 * η
    · rw [(hκ0 _ h2 t).fderiv_eq, sub_self, norm_zero]
      linarith
    have h3 : 1 - 2 * η ≤ ‖(y : 𝔼 i)‖ := by linarith [hsqle _ hy1, not_lt.1 h2]
    obtain ⟨h4, h5, h6⟩ := hηd t y hy1 h3
    have h7 : HasFDerivAt (zf t) (fderiv ℝ (zd t).ext y +
        (κ y • (fderiv ℝ (F t) y - fderiv ℝ (zd t).ext y) +
          (fderiv ℝ κ y).smulRight (F t y - (zd t).ext y))) y :=
      (hzD t y).hasFDerivAt.add ((hκs.differentiable (by simp) (y : 𝔼 i)).hasFDerivAt.smul
        ((hFD t y h4).hasFDerivAt.sub (hzD t y).hasFDerivAt))
    rw [h7.fderiv, add_sub_cancel_left]
    refine (norm_add_le _ _).trans ?_
    have h8 : ‖κ y • (fderiv ℝ (F t) y - fderiv ℝ (zd t).ext y)‖ ≤ ε' := by
      rw [norm_smul, Real.norm_of_nonneg (show 0 ≤ κ y from Real.smoothTransition.nonneg _)]
      exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans h5
    have h9 : ‖(fderiv ℝ κ y).smulRight (F t y - (zd t).ext y)‖ ≤ Cκ / η * (ε' * (2 * η)) := by
      rw [ContinuousLinearMap.norm_smulRight_apply]
      exact mul_le_mul (hCκ η hη0 y hy1) h6 (norm_nonneg _) (div_nonneg hCκ0 hη0.le)
    have h10 : Cκ / η * (ε' * (2 * η)) = 2 * Cκ * ε' := by
      field_simp
    have h11 : ε' * (1 + 2 * Cκ) = ε / 4 := div_mul_cancel₀ _ hC1.ne'
    linarith
  set β : 𝔼 i → ℝ := fun y => radialStep ((‖y‖ - (1 - r₀)) / (r₀ / 3)) *
    radialStep ((1 + r₀ - ‖y‖) / (r₀ / 3)) with hβ
  have hβ0 : ∀ y : 𝔼 i, ‖y‖ ≤ 1 - r₀ + r₀ / 9 → β y = 0 := fun y hy => by
    have h1 : radialStep ((‖y‖ - (1 - r₀)) / (r₀ / 3)) = 0 := radialStep_of_le (by
      rw [div_le_iff₀ (by positivity)]
      linarith)
    simp only [hβ, h1, zero_mul]
  have hβ0' : ∀ y : 𝔼 i, 1 + r₀ - r₀ / 9 ≤ ‖y‖ → β y = 0 := fun y hy => by
    have h1 : radialStep ((1 + r₀ - ‖y‖) / (r₀ / 3)) = 0 := radialStep_of_le (by
      rw [div_le_iff₀ (by positivity)]
      linarith)
    simp only [hβ, h1, mul_zero]
  have hβ1 : ∀ y : 𝔼 i, 1 - r₀ / 3 ≤ ‖y‖ → ‖y‖ ≤ 1 → β y = 1 := fun y hy hy' => by
    have h1 : radialStep ((‖y‖ - (1 - r₀)) / (r₀ / 3)) = 1 := radialStep_of_ge (by
      rw [le_div_iff₀ (by positivity)]
      linarith)
    have h2 : radialStep ((1 + r₀ - ‖y‖) / (r₀ / 3)) = 1 := radialStep_of_ge (by
      rw [le_div_iff₀ (by positivity)]
      linarith)
    simp only [hβ, h1, h2, mul_one]
  have hβs : ∀ y : 𝔼 i, y ≠ 0 → ContDiffAt ℝ ∞ β y := fun y hy => by
    have hn : ContDiffAt ℝ ∞ (fun y : 𝔼 i => ‖y‖) y := contDiffAt_id.norm ℝ hy
    exact ((contDiff_radialStep (n := ⊤)).contDiffAt.comp y
      ((hn.sub contDiffAt_const).div_const _)).mul
      ((contDiff_radialStep (n := ⊤)).contDiffAt.comp y
        ((contDiffAt_const.sub hn).div_const _))
  have hβz : ∀ y : 𝔼 i, y ∉ Ωi ∨ y = 0 → β =ᶠ[𝓝 y] 0 := by
    intro y hy
    by_cases h1 : ‖y‖ < 1 - r₀ + r₀ / 9
    · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds h1] with w hw
      exact hβ0 w (le_of_lt hw)
    have h2 : y ≠ 0 := by
      rintro rfl
      rw [norm_zero] at h1
      exact h1 (by linarith)
    have hy' : y ∉ Ωi := hy.resolve_right h2
    have h3 : 1 + r₀ < ‖y‖ := by
      by_contra h4
      exact hy' (hr₀ y (by linarith [not_lt.1 h1]) (not_lt.1 h4))
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
      (show 1 + r₀ - r₀ / 9 < ‖y‖ by linarith)] with w hw
    exact hβ0' w (le_of_lt hw)
  set γ : I → 𝔼 i → 𝔼 n →L[ℝ] 𝔼 n := fun t y => β y • (fderiv ℝ (h t) (ι y) ∘L N) with hγ
  have hγs : SmoothFamily γ univ := by
    refine smoothFamily_of_local fun y _ => ?_
    by_cases hy : y ∈ Ωi ∧ y ≠ 0
    · have ho : IsOpen (Ωi ∩ {0}ᶜ) := hΩio.inter isOpen_compl_singleton
      refine ⟨γ, Ωi ∩ {0}ᶜ, ?_, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hy),
        Filter.Eventually.of_forall fun _ _ => rfl, hy⟩
      have h1 : SmoothFamily (fun t y => fderiv ℝ (h t) (ι y)) Ωi :=
        hh.fderiv.comp (SmoothFamily.of_contDiff ι.contDiff) fun _ y hy => hy.1
      exact (SmoothFamily.of_contDiffAt fun y hy => hβs y hy.2).smul
        ((h1.mono inter_subset_left).map (t := univ) (φ := fun M : 𝔼 n →L[ℝ] 𝔼 n => M ∘L N)
          (fun _ _ => contDiffAt_id.clm_comp contDiffAt_const) fun _ => mapsTo_univ _ _)
    · have h1 : y ∉ Ωi ∨ y = 0 := by
        rcases not_and_or.1 hy with h | h
        · exact Or.inl h
        · exact Or.inr (not_not.1 h)
      refine ⟨fun _ _ => 0, univ, SmoothFamily.of_contDiff contDiff_const, Filter.univ_mem, ?_,
        mem_univ _⟩
      filter_upwards [hβz y h1] with w hw t
      ext1 u
      change β w • fderiv ℝ (h t) (ι w) (N u) = 0
      rw [show β w = 0 from hw]
      exact zero_smul ℝ _
  have hγN : ∀ t y x, γ t y (N x) = γ t y x := by
    intro t y x
    change β y • fderiv ℝ (h t) (ι y) (N (N x)) = β y • fderiv ℝ (h t) (ι y) (N x)
    rw [hNN]
  set v : C(I × Disk i, 𝔼 n →L[ℝ] 𝔼 n) := ⟨fun w => φ w ∘L N - γ w.1 w.2,
    (φ.continuous.clm_comp continuous_const).sub (hγs.continuousOn_eval.comp_continuous
      (f := fun w : I × Disk i => (w.1, (w.2 : 𝔼 i)))
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      fun _ => ⟨mem_univ _, mem_univ _⟩)⟩ with hv
  have hvS : ∀ t (y : Disk i), (y : 𝔼 i) ∈ sphere (0 : 𝔼 i) 1 → v (t, y) = 0 := by
    intro t y hy
    have h1 := mem_sphere_zero_iff_norm.1 hy
    have h2 : φ (t, y) = fderiv ℝ (h t) (ι y) := hzψ t ⟨y, hy⟩
    change φ (t, y) ∘L N - β y • (fderiv ℝ (h t) (ι y) ∘L N) = 0
    rw [h2, hβ1 _ (by linarith) h1.le, one_smul, sub_self]
  have hend : ∀ (g : 𝔼 n → 𝔼 n), ContDiff ℝ ∞ g → ∀ e : I,
      (∀ x ∈ U, b e x = g x ∧ L e x = fderiv ℝ g x) → (∀ y : Disk i, φ (e, y) = L e (ι y)) →
      ∃ w₀ : 𝔼 i → 𝔼 n →L[ℝ] 𝔼 n, ContDiff ℝ ∞ w₀ ∧ (∀ y : Disk i, w₀ y = v (e, y)) ∧
        ∀ y, 1 - r₀ / 16 ≤ ‖y‖ → w₀ y = 0 := by
    intro g hg e he hφe
    set χ : 𝔼 i → ℝ := fun y => 1 - rimCutoff (r₀ / 8) y with hχ
    have hχs : ContDiff ℝ ∞ χ := contDiff_const.sub (contDiff_rimCutoff _)
    have hγc : ContDiff ℝ ∞ (γ e) :=
      contDiff_iff_contDiffAt.2 fun y => hγs.contDiffAt e y (mem_univ _)
    have hDg : ContDiff ℝ ∞ fun y => fderiv ℝ g (ι y) :=
      (hg.fderiv_right (m := ∞) (mod_cast le_rfl)).comp ι.contDiff
    refine ⟨fun y => χ y • (fderiv ℝ g (ι y) ∘L N - γ e y),
      hχs.smul ((hDg.clm_comp contDiff_const).sub hγc), fun y => ?_, fun y hy => ?_⟩
    · have hy1 : ‖(y : 𝔼 i)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
      have hyU := hcoreU _ hy1
      have h1 : φ (e, y) = fderiv ℝ g (ι y) := (hφe y).trans (he _ hyU).2
      change χ y • (fderiv ℝ g (ι y) ∘L N - γ e y) = φ (e, y) ∘L N - γ e y
      rw [h1]
      rcases le_or_gt ‖(y : 𝔼 i)‖ (1 - r₀ / 3) with h2 | h2
      · have h3 : χ y = 1 := by
          have h4 : rimCutoff (r₀ / 8) (y : 𝔼 i) = 0 :=
            rimCutoff_of_le (by linarith) (by linarith [hsqle _ hy1])
          simp only [hχ, h4, sub_zero]
        rw [h3, one_smul]
      · have h3 : ι y ∈ A := (hr₀ y (by linarith) (by linarith)).1
        have h4 : fderiv ℝ g (ι y) = fderiv ℝ (h e) (ι y) :=
          (he _ hyU).2.symm.trans (hbh e _ ⟨h3, hyU⟩).2
        have h5 : fderiv ℝ g (ι y) ∘L N - γ e y = 0 := by
          change fderiv ℝ g (ι y) ∘L N - β y • (fderiv ℝ (h e) (ι y) ∘L N) = 0
          rw [h4, hβ1 _ h2.le hy1, one_smul, sub_self]
        ext1 u
        rw [h5]
        change χ y • (0 : 𝔼 n) = 0
        exact smul_zero _
    · have h1 : rimCutoff (r₀ / 8) y = 1 := by
        refine rimCutoff_of_ge (by linarith) ?_
        have h2 : (1 - r₀ / 16) ^ 2 ≤ ‖y‖ ^ 2 := pow_le_pow_left₀ (by linarith) hy 2
        nlinarith
      have h3 : χ y = 0 := by simp only [hχ, h1, sub_self]
      ext1 u
      change χ y • (fderiv ℝ g (ι y) (N u) - γ e y u) = 0
      rw [h3]
      exact zero_smul ℝ _
  obtain ⟨w₀, hw₀s, hw₀v, hw₀z⟩ := hend g₀ hg₀ 0 h0 fun y => by
    change (Z 0).1.2.1 y = _
    rw [hZ0, hz₀L]
  obtain ⟨w₁, hw₁s, hw₁v, hw₁z⟩ := hend g₁ hg₁ 1 h1 fun y => by
    change (Z 1).1.2.1 y = _
    rw [hZ1, hz₁L]
  obtain ⟨ηw, w, hηw0, hηw1, hws, hwz, hwv, hwv0, hwv1⟩ := exists_smooth_vanishing_rel v hvS hw₀s
    hw₁s hw₀v hw₁v (show 0 < r₀ / 16 by linarith) hw₀z hw₁z (show 0 < ε / 4 by linarith)
  set Θ : I → 𝔼 i → 𝔼 n →L[ℝ] 𝔼 n := fun t y => γ t y + w t y ∘L N with hΘ
  have hΘs : SmoothFamily Θ univ :=
    hγs.add (hws.map (t := univ) (φ := fun M : 𝔼 n →L[ℝ] 𝔼 n => M ∘L N)
      (fun _ _ => contDiffAt_id.clm_comp contDiffAt_const) fun _ => mapsTo_univ _ _)
  have hΘN : ∀ t y x, Θ t y (N x) = Θ t y x := by
    intro t y x
    change γ t y (N x) + w t y (N (N x)) = γ t y x + w t y (N x)
    rw [hγN, hNN]
  have hΘι : ∀ t y u, Θ t y (ι u) = 0 := fun t y u => by
    rw [← hΘN, hNι, map_zero]
  set Ωg : Set (𝔼 n) := π ⁻¹' Ωz with hΩg
  have hΩgo : IsOpen Ωg := hΩzo.preimage π.continuous
  set G₀ : I → 𝔼 n → 𝔼 n := fun t x => zf t (π x) + Θ t (π x) x with hG₀
  have hG₀s : SmoothFamily G₀ Ωg :=
    (hzfs.comp (SmoothFamily.of_contDiff π.contDiff) fun _ _ hx => hx).add
      (((hΘs.comp (SmoothFamily.of_contDiff π.contDiff) fun _ => mapsTo_univ _ _).clm_apply
        (SmoothFamily.of_contDiff contDiff_id)))
  have hDG₀ : ∀ t, ∀ y : Disk i,
      HasFDerivAt (G₀ t) (fderiv ℝ (zf t) y ∘L π + Θ t y) (ι y) := by
    intro t y
    have hy1 : ‖(y : 𝔼 i)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
    have hΘt : ContDiff ℝ ∞ (Θ t) :=
      contDiff_iff_contDiffAt.2 fun y => hΘs.contDiffAt t y (mem_univ _)
    have h1 : HasFDerivAt (zf t ∘ π) (fderiv ℝ (zf t) y ∘L π) (ι y) := by
      have h2 : HasFDerivAt (zf t) (fderiv ℝ (zf t) y) (π (ι y)) := by
        rw [hπι]
        exact (hzfD t y (hdiskz _ hy1)).hasFDerivAt
      exact h2.comp (ι y) π.hasFDerivAt
    have h2 := ((hΘt.differentiable (by simp) (π (ι y))).hasFDerivAt.comp (ι y)
      π.hasFDerivAt).clm_apply (hasFDerivAt_id (ι (y : 𝔼 i)))
    have h3 := h1.add h2
    refine h3.congr_fderiv ?_
    ext1 u
    change fderiv ℝ (zf t) y (π u) +
      (Θ t (π (ι y)) u + fderiv ℝ (Θ t) (π (ι y)) (π u) (ι y)) =
        fderiv ℝ (zf t) y (π u) + Θ t y u
    have h4 : fderiv ℝ (Θ t) y (π u) (ι y) = 0 := by
      have h5 : (fun y' => Θ t y' (ι y)) = fun _ => 0 := funext fun y' => hΘι t y' y
      have h6 := (hΘt.differentiable (by simp) (y : 𝔼 i)).hasFDerivAt.clm_apply
        (hasFDerivAt_const (ι (y : 𝔼 i)) (y : 𝔼 i))
      rw [h5] at h6
      have h7 := DFunLike.congr_fun ((hasFDerivAt_const (0 : 𝔼 n) (y : 𝔼 i)).unique h6) (π u)
      simpa using h7.symm
    rw [hπι, h4, add_zero]
  have hG₀core : ∀ t (y : 𝔼 i), G₀ t (ι y) = zf t y := fun t y => by
    simp only [hG₀, hπι, hΘι, add_zero]
  have hend' : ∀ (g : 𝔼 n → 𝔼 n), ContDiff ℝ ∞ g → ∀ e : I,
      (∀ x ∈ U, b e x = g x ∧ L e x = fderiv ℝ g x) → (∀ y : Disk i, zd e y = g (ι y)) →
      (∀ y : Disk i, φ (e, y) = L e (ι y)) → (∀ y : Disk i, w e y = v (e, y)) →
      ∀ y : Disk i, fderiv ℝ (zf e) y = (zd e).deriv y ∧ g (ι y) = G₀ e (ι y) ∧
        fderiv ℝ g (ι y) = fderiv ℝ (G₀ e) (ι y) := by
    intro g hg e he hzde hφe hwe y
    have hy1 : ‖(y : 𝔼 i)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
    have hext : ∀ z : 𝔼 i, ‖z‖ ≤ 1 → (zd e).ext z = g (ι z) := fun z hz =>
      ((zd e).ext_apply ⟨z, mem_closedBall_zero_iff.2 hz⟩).trans (hzde _)
    have hFg : ∀ z ∈ Ωi, F e z = g (ι z) := fun z hz =>
      (hbh e _ hz).1.symm.trans (he _ hz.2).1
    have heq : EqOn (zf e) (g ∘ ι) Ωz := by
      intro z hz
      change (zd e).ext z + κ z • (F e z - (zd e).ext z) = g (ι z)
      rcases hz with hz | hz
      · have hz1 := (mem_ball_zero_iff.1 hz).le
        by_cases h2 : ‖z‖ ^ 2 < 1 - 2 * η
        · have h3 : κ z = 0 := rimCutoff_of_le hη0 h2.le
          rw [h3, zero_smul, add_zero, hext z hz1]
        · have h3 := hηd e z hz1 (by linarith [hsqle z hz1, not_lt.1 h2])
          rw [hFg z h3.1, hext z hz1, sub_self, smul_zero, add_zero]
      · have h3 : κ z = 1 := by
          refine rimCutoff_of_ge hη0 ?_
          have h4 : 1 - η / 2 < ‖z‖ := hz.2
          have h5 : (1 - η / 2) ^ 2 ≤ ‖z‖ ^ 2 := pow_le_pow_left₀ (by linarith) h4.le 2
          nlinarith
        rw [h3, one_smul, add_sub_cancel, hFg z hz.1]
    have hDgι : ∀ z, fderiv ℝ (g ∘ ι) z = fderiv ℝ g (ι z) ∘L ι := fun z => by
      rw [fderiv_comp z (hg.differentiable (by simp) _) ι.differentiableAt, ι.fderiv]
    have hDzf : fderiv ℝ (zf e) y = fderiv ℝ g (ι y) ∘L ι := by
      rw [← hDgι]
      exact (heq.eventuallyEq_of_mem (hΩzo.mem_nhds (hdiskz _ hy1))).fderiv_eq
    have hDz : (zd e).deriv y = fderiv ℝ g (ι y) ∘L ι := by
      have h2 : ContDiff ℝ ∞ (g ∘ ι) := hg.comp ι.contDiff
      rw [(zd e).deriv_eq_fderiv h2 (fun z => (hzde z).symm) y, hDgι]
    refine ⟨hDzf.trans hDz.symm, ?_, ?_⟩
    · rw [hG₀core]
      exact (heq (hdiskz _ hy1)).symm
    · rw [(hDG₀ e y).fderiv, hDzf]
      ext1 u
      have h2 : w e y = fderiv ℝ g (ι y) ∘L N - γ e y := by
        rw [hwe]
        change φ (e, y) ∘L N - γ e y = _
        rw [hφe, (he _ (hcoreU _ hy1)).2]
      change fderiv ℝ g (ι y) u = fderiv ℝ g (ι y) (ι (π u)) + (γ e y u + w e y (N u))
      rw [h2]
      change fderiv ℝ g (ι y) u = fderiv ℝ g (ι y) (ι (π u)) +
        (γ e y u + (fderiv ℝ g (ι y) (N (N u)) - γ e y (N u)))
      rw [hNN, hγN, add_sub_cancel, ← map_add, hsplit]
  have hE0 := hend' g₀ hg₀ 0 h0
    (fun y => by
      change (Z 0).1.1 y = _
      rw [hZ0, hz₀g])
    (fun y => by
      change (Z 0).1.2.1 y = _
      rw [hZ0, hz₀L]) hwv0
  have hE1 := hend' g₁ hg₁ 1 h1
    (fun y => by
      change (Z 1).1.1 y = _
      rw [hZ1, hz₁g])
    (fun y => by
      change (Z 1).1.2.1 y = _
      rw [hZ1, hz₁L]) hwv1
  set G : I → 𝔼 n → 𝔼 n := fun t x =>
    G₀ t x + (1 - (t : ℝ)) • (g₀ x - G₀ 0 x) + (t : ℝ) • (g₁ x - G₀ 1 x) with hG
  have hG₀c : ∀ e : I, SmoothFamily (fun _ : I => G₀ e) Ωg := fun e =>
    hG₀s.reindex (continuous_const (y := e))
  have hGs : SmoothFamily G Ωg :=
    (hG₀s.add ((SmoothFamily.param (by fun_prop)).smul
      ((SmoothFamily.of_contDiff hg₀).sub (hG₀c 0)))).add
      ((SmoothFamily.param (by fun_prop)).smul ((SmoothFamily.of_contDiff hg₁).sub (hG₀c 1)))
  have hGz0 : G 0 = g₀ := funext fun x => by
    simp only [hG, Set.Icc.coe_zero]
    module
  have hGz1 : G 1 = g₁ := funext fun x => by
    simp only [hG, Set.Icc.coe_one]
    module
  have hcoreg : ∀ y : 𝔼 i, ‖y‖ ≤ 1 → ι y ∈ Ωg := fun y hy => by
    change π (ι y) ∈ Ωz
    rw [hπι]
    exact hdiskz y hy
  have hGcore : ∀ t (y : Disk i), G t (ι y) = zf t y := by
    intro t y
    change G₀ t (ι y) + (1 - (t : ℝ)) • (g₀ (ι y) - G₀ 0 (ι y)) +
      (t : ℝ) • (g₁ (ι y) - G₀ 1 (ι y)) = zf t y
    rw [(hE0 y).2.1, (hE1 y).2.1, sub_self, sub_self, smul_zero, smul_zero, add_zero, add_zero,
      hG₀core]
  set Q : I → Disk i → 𝔼 n →L[ℝ] 𝔼 n := fun t y => fderiv ℝ (zf t) y ∘L π + Θ t y with hQ
  have hDG : ∀ t, ∀ y : Disk i, fderiv ℝ (G t) (ι y) = Q t y := by
    intro t y
    have hy1 : ‖(y : 𝔼 i)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
    have h2 : ∀ (g : 𝔼 n → 𝔼 n), ContDiff ℝ ∞ g → ∀ e : I, g (ι y) = G₀ e (ι y) →
        fderiv ℝ g (ι y) = fderiv ℝ (G₀ e) (ι y) →
        HasFDerivAt (fun x => g x - G₀ e x) (0 : 𝔼 n →L[ℝ] 𝔼 n) (ι y) := by
      intro g hg e _ hd
      have h3 := ((hG₀s.contDiffAt e _ (hcoreg y hy1)).differentiableAt (by simp)).hasFDerivAt
      have h4 := (hg.differentiable (by simp) (ι y)).hasFDerivAt.sub h3
      rwa [hd, sub_self] at h4
    have h3 := ((hDG₀ t y).add ((h2 g₀ hg₀ 0 (hE0 y).2.1 (hE0 y).2.2).const_smul
      (1 - (t : ℝ)))).add ((h2 g₁ hg₁ 1 (hE1 y).2.1 (hE1 y).2.2).const_smul (t : ℝ))
    rw [smul_zero, smul_zero, add_zero, add_zero] at h3
    exact h3.fderiv
  have hQeq : ∀ t (y : Disk i), Q t y = φ (t, y) + (δz (t, y) ∘L π + (w t y - v (t, y)) ∘L N) := by
    intro t y
    ext1 u
    have h1 : φ (t, y) (ι (π u)) = (zd t).deriv y (π u) := DFunLike.congr_fun (hφι t y) (π u)
    have h2 : φ (t, y) u = φ (t, y) (ι (π u)) + φ (t, y) (N u) := by rw [← map_add, hsplit]
    have h3 : v (t, y) (N u) = φ (t, y) (N u) - γ t y u := by
      change φ (t, y) (N (N u)) - γ t y (N u) = _
      rw [hNN, hγN]
    change fderiv ℝ (zf t) y (π u) + (γ t y u + w t y (N u)) = φ (t, y) u +
      ((fderiv ℝ (zf t) y (π u) - (zd t).deriv y (π u)) + (w t y (N u) - v (t, y) (N u)))
    rw [h3, h2, h1]
    abel
  have hsmall : ∀ t (y : Disk i), ‖δz (t, y) ∘L π + (w t y - v (t, y)) ∘L N‖ < ε := by
    intro t y
    refine (norm_add_le _ _).trans_lt ?_
    have h1 : ‖δz (t, y) ∘L π‖ ≤ ε / 4 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hπn1).trans (hδε _))
    have h2 : ‖(w t y - v (t, y)) ∘L N‖ ≤ ε / 4 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hNn).trans (hwv t y).le)
    linarith
  have hQi : ∀ t y, Injective (Q t y) := fun t y => by
    rw [hQeq]
    exact hεi (t, y) _ (hsmall t y)
  have hδS : ∀ t (y : Disk i), (y : 𝔼 i) ∈ sphere (0 : 𝔼 i) 1 → δz (t, y) = 0 := by
    intro t y hy
    have h1 := mem_sphere_zero_iff_norm.1 hy
    change fderiv ℝ (zf t) y - (zd t).deriv y = 0
    rw [(hκ1 y (by rw [h1]; linarith) t).fderiv_eq]
    have h2 : (zd t).deriv y = φ (t, y) ∘L ι := (hφι t y).symm
    have h3 : φ (t, y) = fderiv ℝ (h t) (ι y) := hzψ t ⟨y, hy⟩
    rw [h2, h3, sub_eq_zero]
    ext1 u
    exact hDF t y (hSΩi hy) u
  have hwS : ∀ t (y : Disk i), (y : 𝔼 i) ∈ sphere (0 : 𝔼 i) 1 → w t y = 0 := fun t y hy =>
    hwz _ _ (by rw [mem_sphere_zero_iff_norm.1 hy]; linarith)
  have hQS : ∀ t (x : Sphere i), Q t (sphereToDisk x) = fderiv ℝ (h t) (ι x) := by
    intro t x
    have h1 : w t x = 0 := hwS t (sphereToDisk x) x.2
    have h2 : v (t, sphereToDisk x) = 0 := hvS t _ x.2
    have h3 : δz (t, sphereToDisk x) = 0 := hδS t _ x.2
    rw [hQeq]
    change φ (t, sphereToDisk x) + (δz (t, sphereToDisk x) ∘L π +
      (w t x - v (t, sphereToDisk x)) ∘L N) = _
    rw [h1, h2, h3, sub_self, ContinuousLinearMap.zero_comp, ContinuousLinearMap.zero_comp,
      add_zero, add_zero, hzψ]
  have hGS : ∀ t (x : Sphere i), G t (ι x) = h t (ι x) ∧
      fderiv ℝ (G t) (ι x) = fderiv ℝ (h t) (ι x) := by
    intro t x
    refine ⟨?_, (hDG t (sphereToDisk x)).trans (hQS t x)⟩
    have h1 : κ x = 1 := rimCutoff_of_ge hη0 (by
      rw [mem_sphere_zero_iff_norm.1 x.2]
      linarith)
    refine (hGcore t (sphereToDisk x)).trans ?_
    change (zd t).ext x + κ x • (F t x - (zd t).ext x) = h t (ι x)
    rw [h1, one_smul, add_sub_cancel]
  clear_value G Q
  have hφS : ∀ w : I × Disk i, (w.2 : 𝔼 i) ∈ sphere (0 : 𝔼 i) 1 → φ w = Ψ w := fun w hw =>
    (hzψ w.1 ⟨w.2, hw⟩).trans (hΨS w.1 w.2 hw).symm
  have hφe : ∀ w : I × Disk i, w.1 = 0 ∨ w.1 = 1 → φ w = Ψ w := by
    rintro ⟨t, y⟩ (rfl | rfl)
    · change (Z 0).1.2.1 y = L 0 (ι y)
      rw [hZ0, hz₀L]
    · change (Z 1).1.2.1 y = L 1 (ι y)
      rw [hZ1, hz₁L]
  have hwe : ∀ w' : I × Disk i, w'.1 = 0 ∨ w'.1 = 1 → w w'.1 w'.2 = v w' := by
    rintro ⟨t, y⟩ (ht | ht)
    · change t = 0 at ht
      subst ht
      exact hwv0 y
    · change t = 1 at ht
      subst ht
      exact hwv1 y
  have hDGc : ContinuousOn (fun w : I × 𝔼 n => fderiv ℝ (G w.1) w.2) (univ ×ˢ Ωg) :=
    hGs.fderiv.continuousOn_eval
  have hQc : Continuous fun w : I × Disk i => Q w.1 w.2 := by
    have h1 : (fun w : I × Disk i => Q w.1 w.2) = fun w => fderiv ℝ (G w.1) (ι w.2) :=
      funext fun w => (hDG w.1 w.2).symm
    rw [h1]
    exact hDGc.comp_continuous (f := fun w : I × Disk i => (w.1, ι w.2))
      (continuous_fst.prodMk (ι.continuous.comp (continuous_subtype_val.comp continuous_snd)))
      fun w => ⟨mem_univ _, hcoreg _ (mem_closedBall_zero_iff.1 w.2.2)⟩
  set Qm : C(I × Disk i, 𝔼 n →L[ℝ] 𝔼 n) := ⟨fun w => Q w.1 w.2, hQc⟩ with hQm
  have j1 : JoinedIn (relativeFrames Ψ) Ψ φ := by
    refine joinedIn_relativeFrames Ψ φ (Φ.comp ⟨fun w => (unitInterval.symm w.1, w.2),
      (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩)
      (fun w' => ?_) (fun w' => ?_) (fun _ _ => hΦi _) (fun s w' hw' => ?_) fun s w' hw' => ?_
    · change Φ (unitInterval.symm 0, w') = Ψ w'
      rw [unitInterval.symm_zero]
      exact hΦ1 w'.1 w'.2
    · change Φ (unitInterval.symm 1, w') = φ w'
      rw [unitInterval.symm_one]
      exact hΦ0 w'.1 w'.2
    · change Φ (unitInterval.symm s, w'.1, w'.2) = Ψ w'
      exact (hΦS (unitInterval.symm s) w'.1 ⟨w'.2, hw'⟩).trans
        (((hY w'.1).2 ⟨w'.2, hw'⟩).trans (hΨS w'.1 w'.2 hw').symm)
    · obtain ⟨t, y⟩ := w'
      rcases hw' with ht | ht
      · change t = 0 at ht
        subst ht
        exact (hΦl (unitInterval.symm s) y).trans (hz₀L y)
      · change t = 1 at ht
        subst ht
        exact (hΦr (unitInterval.symm s) y).trans (hz₁L y)
  have hDc : Continuous fun w' : I × Disk i =>
      δz w' ∘L π + (w w'.1 w'.2 - v w') ∘L N :=
    (δz.continuous.clm_comp continuous_const).add
      (((hws.continuousOn_eval.comp_continuous (f := fun w' : I × Disk i => (w'.1, (w'.2 : 𝔼 i)))
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        fun _ => ⟨mem_univ _, mem_univ _⟩).sub v.continuous).clm_comp continuous_const)
  have j2 : JoinedIn (relativeFrames Ψ) φ Qm := by
    have hc : Continuous fun q : I × (I × Disk i) =>
        φ q.2 + (q.1 : ℝ) • (δz q.2 ∘L π + (w q.2.1 q.2.2 - v q.2) ∘L N) :=
      (φ.continuous.comp continuous_snd).add
        ((continuous_subtype_val.comp continuous_fst).smul (hDc.comp continuous_snd))
    have hzero : ∀ w' : I × Disk i, δz w' = 0 → w w'.1 w'.2 = v w' →
        ∀ s : I, φ w' + (s : ℝ) • (δz w' ∘L π + (w w'.1 w'.2 - v w') ∘L N) = φ w' := by
      intro w' h1 h2 s
      ext1 u
      simp only [h1, h2, sub_self, ContinuousLinearMap.zero_comp, add_zero]
      change φ w' u + (s : ℝ) • (0 : 𝔼 n) = φ w' u
      rw [smul_zero, add_zero]
    refine joinedIn_relativeFrames φ Qm ⟨_, hc⟩ (fun w' => ?_) (fun w' => ?_) (fun s w' => ?_) (fun s w' hw' => ?_)
      fun s w' hw' => ?_
    · change φ w' + ((0 : I) : ℝ) • (δz w' ∘L π + (w w'.1 w'.2 - v w') ∘L N) = φ w'
      rw [Set.Icc.coe_zero]
      module
    · change φ w' + ((1 : I) : ℝ) • (δz w' ∘L π + (w w'.1 w'.2 - v w') ∘L N) = Q w'.1 w'.2
      rw [Set.Icc.coe_one, one_smul, hQeq]
    · refine hεi w' _ ?_
      rw [norm_smul, Real.norm_of_nonneg s.2.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) s.2.2).trans_lt (hsmall w'.1 w'.2)
    · have h1 : δz w' = 0 := hδS w'.1 w'.2 hw'
      have h2 : w w'.1 w'.2 = v w' :=
        (hwS w'.1 w'.2 hw').trans (hvS w'.1 w'.2 hw').symm
      exact (hzero w' h1 h2 s).trans (hφS w' hw')
    · have h1 : δz w' = 0 := by
        obtain ⟨t, y⟩ := w'
        rcases hw' with ht | ht
        · change t = 0 at ht
          subst ht
          exact sub_eq_zero.2 (hE0 y).1
        · change t = 1 at ht
          subst ht
          exact sub_eq_zero.2 (hE1 y).1
      exact (hzero w' h1 (hwe w' hw') s).trans (hφe w' hw')
  exact ⟨Ωg, G, Ψ, Qm, hΩgo, hcoreg, hGs, hGz0, hGz1, fun _ => rfl,
    fun w => (hDG w.1 w.2).symm, hGS, j1.trans j2⟩

theorem exists_cellExtensionFamily_of_contDiff (hin : i < n)
    {h b : I → 𝔼 n → 𝔼 n} {L : I → 𝔼 n → 𝔼 n →L[ℝ] 𝔼 n} {g₀ g₁ : 𝔼 n → 𝔼 n} {A U : Set (𝔼 n)}
    (hA : IsOpen A) (hrim : roundRim i n ⊆ A) (hU : IsOpen U) (hcore : roundCore i n ⊆ U)
    (hh : SmoothFamily h A) (hhi : ∀ t, ∀ x ∈ A, Injective (fderiv ℝ (h t) x))
    (hb : ContinuousOn (fun w : I × 𝔼 n => b w.1 w.2) (univ ×ˢ U))
    (hL : ContinuousOn (fun w : I × 𝔼 n => L w.1 w.2) (univ ×ˢ U))
    (hLi : ∀ t, ∀ x ∈ U, Injective (L t x))
    (hbh : ∀ t, ∀ x ∈ A ∩ U, b t x = h t x ∧ L t x = fderiv ℝ (h t) x)
    (hg₀ : ContDiff ℝ ∞ g₀) (hg₁ : ContDiff ℝ ∞ g₁)
    (h0 : ∀ x ∈ U, b 0 x = g₀ x ∧ L 0 x = fderiv ℝ g₀ x)
    (h1 : ∀ x ∈ U, b 1 x = g₁ x ∧ L 1 x = fderiv ℝ g₁ x) :
    Nonempty (CellExtensionFamily i n hin.le h b L g₀ g₁ A U) := by
  classical
  obtain ⟨Ωg, G, Ψ, Qm, hΩgo, hcoreg, hGs, hGz0, hGz1, hΨv, hQv, hGS, j12⟩ :=
    exists_familyThickening hin hA hrim hU hcore hh hhi hL hLi hbh hg₀ hg₁ h0 h1
  set ι := coordinateInclusion i n with hι
  set π := prCoords hin.le with hπ
  set N := cellNormal i n hin.le with hN
  have hπι : ∀ u, π (ι u) = u := prCoords_coordinateInclusion hin.le
  have hNι : ∀ u, N (ι u) = 0 := cellNormal_coordinateInclusion hin.le
  have hsplit : ∀ x, ι (π x) + N x = x := add_cellNormal hin.le
  have hcoreU : ∀ y : 𝔼 i, ‖y‖ ≤ 1 → ι y ∈ U := fun y hy =>
    hcore ⟨y, mem_closedBall_zero_iff.2 hy, rfl⟩
  have hrimA : ∀ y : 𝔼 i, ‖y‖ = 1 → ι y ∈ A := fun y hy =>
    hrim ⟨y, mem_sphere_zero_iff_norm.2 hy, rfl⟩
  have hΨS : ∀ t (y : Disk i), (y : 𝔼 i) ∈ sphere (0 : 𝔼 i) 1 →
      Ψ (t, y) = fderiv ℝ (h t) (ι y) := fun t y hy => by
    have h2 := mem_sphere_zero_iff_norm.1 hy
    rw [hΨv]
    exact (hbh t _ ⟨hrimA _ h2, hcoreU _ h2.le⟩).2
  set Q : I → Disk i → 𝔼 n →L[ℝ] 𝔼 n := fun t y => Qm (t, y) with hQ
  have hDG : ∀ t, ∀ y : Disk i, fderiv ℝ (G t) (ι y) = Q t y := fun t y => (hQv (t, y)).symm
  have hQi : ∀ t y, Injective (Q t y) := fun t y => j12.target_mem.1 (t, y)
  have hQc : Continuous fun w : I × Disk i => Q w.1 w.2 := Qm.continuous
  have hQe : ∀ w : I × Disk i, w.1 = 0 ∨ w.1 = 1 → Q w.1 w.2 = Ψ w := j12.target_mem.2.2
  set box : ℝ → Set (𝔼 n) := fun η => {x | |‖π x‖ - 1| ≤ η ∧ ‖N x‖ ≤ η} with hbox
  have hboxK : ∀ (O : Set (𝔼 n)), IsOpen O → roundRim i n ⊆ O →
      ∃ η : ℝ, 0 < η ∧ η < 1 / 4 ∧ box η ⊆ O := by
    intro O hO hKO
    have hK : IsCompact (roundRim i n) := (isCompact_sphere _ _).image ι.continuous
    obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hO hKO
    refine ⟨min (δ / 2) (1 / 8), lt_min (by linarith) (by norm_num),
      (min_le_right _ _).trans_lt (by norm_num), fun x hx => hsub ?_⟩
    have h1 := min_le_left (δ / 2) (1 / 8)
    have h2 := min_le_right (δ / 2) (1 / 8)
    have h3 := abs_le.1 hx.1
    have h4 : π x ≠ 0 := by
      intro h
      rw [h, norm_zero] at h3
      linarith [h3.1]
    set u : 𝔼 i := ‖π x‖⁻¹ • π x with hu
    have hu1 : ‖u‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) h4
    refine mem_cthickening_of_dist_le x (ι u) δ _ ⟨u, mem_sphere_zero_iff_norm.2 hu1, rfl⟩ ?_
    have h5 : x - ι u = ι (π x - u) + N x := by
      rw [map_sub]
      conv_lhs => rw [← hsplit x]
      abel
    have h6 : ‖ι (π x - u)‖ = |‖π x‖ - 1| := by
      have hn : 0 < ‖π x‖ := norm_pos_iff.2 h4
      have h7 : π x - u = (‖π x‖ - 1) • u := by
        rw [sub_smul, one_smul, hu, smul_inv_smul₀ hn.ne']
      have h8 : ∀ a : 𝔼 i, ‖ι a‖ = ‖a‖ := by
        intro a
        have h9 := norm_sq_coordinateInclusion hin.le a
        exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h9
      rw [h8, h7, norm_smul, hu1, mul_one, Real.norm_eq_abs]
    rw [dist_eq_norm, h5]
    refine (norm_add_le _ _).trans ?_
    rw [h6]
    linarith [hx.1, hx.2]
  have hboxC : ∀ (O : Set (𝔼 n)), IsOpen O → roundCore i n ⊆ O →
      ∃ η : ℝ, 0 < η ∧ {x : 𝔼 n | ‖π x‖ ≤ 1 + η ∧ ‖N x‖ ≤ η} ⊆ O := by
    intro O hO hKO
    have hK : IsCompact (roundCore i n) := (isCompact_closedBall _ _).image ι.continuous
    obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open hO hKO
    refine ⟨δ / 2, by linarith, fun x hx => hsub ?_⟩
    set u : 𝔼 i := (max 1 ‖π x‖)⁻¹ • π x with hu
    have hm : 0 < max 1 ‖π x‖ := lt_of_lt_of_le one_pos (le_max_left _ _)
    have hu1 : ‖u‖ ≤ 1 := by
      rw [hu, norm_smul, norm_inv, Real.norm_of_nonneg hm.le, inv_mul_le_iff₀ hm, mul_one]
      exact le_max_right _ _
    refine mem_cthickening_of_dist_le x (ι u) δ _ ⟨u, mem_closedBall_zero_iff.2 hu1, rfl⟩ ?_
    have h5 : x - ι u = ι (π x - u) + N x := by
      rw [map_sub]
      conv_lhs => rw [← hsplit x]
      abel
    have h6 : ‖ι (π x - u)‖ ≤ δ / 2 := by
      have h8 : ∀ a : 𝔼 i, ‖ι a‖ = ‖a‖ := fun a =>
        (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
          (norm_sq_coordinateInclusion hin.le a)
      rw [h8]
      rcases le_or_gt ‖π x‖ 1 with h | h
      · have h9 : u = π x := by rw [hu, max_eq_left h, inv_one, one_smul]
        rw [h9, sub_self, norm_zero]
        linarith
      have h9 : π x - u = (‖π x‖ - 1) • u := by
        rw [sub_smul, one_smul, hu, max_eq_right h.le,
          smul_inv_smul₀ (lt_trans one_pos h).ne']
      rw [h9, norm_smul, Real.norm_of_nonneg (by linarith)]
      exact (mul_le_of_le_one_right (by linarith) hu1).trans (by linarith [hx.1])
    rw [dist_eq_norm, h5]
    refine (norm_add_le _ _).trans ?_
    linarith [hx.2]
  have hDGc : ContinuousOn (fun w : I × 𝔼 n => fderiv ℝ (G w.1) w.2) (univ ×ˢ Ωg) :=
    hGs.fderiv.continuousOn_eval
  set Ωi' : Set (𝔼 n) := {x | x ∈ Ωg ∧ ∀ t, Injective (fderiv ℝ (G t) x)} with hΩi'
  have hΩi'o : IsOpen Ωi' := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    have h1 : ∀ᶠ z in 𝓝 x, ∀ t ∈ (univ : Set I), Injective ⇑(fderiv ℝ (G t) z) := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
      have h2 : ContinuousAt (fun q : 𝔼 n × I => fderiv ℝ (G q.2) q.1) (x, t) :=
        ContinuousAt.comp_of_eq (g := fun w : I × 𝔼 n => fderiv ℝ (G w.1) w.2)
          (f := fun q : 𝔼 n × I => (q.2, q.1)) (y := (t, x))
          (hDGc.continuousAt ((isOpen_univ.prod hΩgo).mem_nhds ⟨mem_univ _, hx.1⟩))
          (continuous_snd.prodMk continuous_fst).continuousAt rfl
      exact h2.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds (hx.2 t))
    filter_upwards [hΩgo.mem_nhds hx.1, h1] with z hz h2
    exact ⟨hz, fun t => h2 t (mem_univ _)⟩
  have hrimi : ∀ u : 𝔼 i, ‖u‖ ≤ 1 → ι u ∈ Ωi' := by
    intro u hu
    refine ⟨hcoreg u hu, fun t => ?_⟩
    rw [hDG t ⟨u, mem_closedBall_zero_iff.2 hu⟩]
    exact hQi _ _
  set Ω : Set (𝔼 n) := A ∩ Ωi' with hΩ
  have hΩo : IsOpen Ω := hA.inter hΩi'o
  have hKΩ : roundRim i n ⊆ Ω := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨hrim ⟨u, hu, rfl⟩, hrimi u (mem_sphere_zero_iff_norm.1 hu).le⟩
  obtain ⟨η₁, hη₁0, hη₁4, hη₁⟩ := hboxK Ω hΩo hKΩ
  set W₀ : Set (𝔼 n) := {x | 1 - η₁ / 2 < ‖π x‖ ∧ ‖π x‖ < 1 + η₁ / 2 ∧ ‖N x‖ < η₁} ∩ Ω with hW₀
  have hπn : Continuous fun x : 𝔼 n => ‖π x‖ := continuous_norm.comp π.continuous
  have hNc : Continuous fun x : 𝔼 n => ‖N x‖ := continuous_norm.comp N.continuous
  have hW₀o : IsOpen W₀ := ((isOpen_lt continuous_const hπn).inter
    ((isOpen_lt hπn continuous_const).inter (isOpen_lt hNc continuous_const))).inter hΩo
  have hKW₀ : roundRim i n ⊆ W₀ := by
    rintro _ ⟨u, hu, rfl⟩
    have h1 := mem_sphere_zero_iff_norm.1 hu
    refine ⟨?_, hKΩ ⟨u, hu, rfl⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hπι, h1]
      linarith
    · rw [hπι, h1]
      linarith
    · rw [hNι, norm_zero]
      exact hη₁0
  set χ : 𝔼 i → ℝ := radialCutoff 0 (1 / 2) with hχ
  set ν : 𝔼 n → 𝔼 n := fun x => x - (χ (π x) / ‖π x‖) • ι (π x) with hν
  have hχ0 : ∀ y : 𝔼 i, ‖y‖ ≤ 1 / 6 → χ y = 0 := fun y hy =>
    radialCutoff_eq_zero (by norm_num) (by rw [sub_zero]; linarith)
  have hχ1 : ∀ y : 𝔼 i, 1 / 2 ≤ ‖y‖ → χ y = 1 := fun y hy =>
    radialCutoff_eq_one (by norm_num) (by rwa [sub_zero])
  have hsc : ContDiff ℝ ∞ fun y : 𝔼 i => χ y / ‖y‖ := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : y = 0
    · subst hy
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : 𝔼 i) (show (0 : ℝ) < 1 / 6 by norm_num)] with w hw
      rw [hχ0 w (mem_ball_zero_iff.1 hw).le, zero_div]
    · exact (contDiff_radialCutoff (p := (0 : 𝔼 i)) (by norm_num : (0 : ℝ) < 1 / 2)
        (n := ⊤)).contDiffAt.div (contDiffAt_id.norm ℝ hy) (norm_ne_zero_iff.2 hy)
  have hνs : ContDiff ℝ ∞ ν := contDiff_id.sub
    ((hsc.comp π.contDiff).smul (ι.contDiff.comp π.contDiff))
  have hνn : ∀ x : 𝔼 n, 1 / 2 ≤ ‖π x‖ → x - ν x = ι (‖π x‖⁻¹ • π x) := fun x hx => by
    simp only [hν, sub_sub_cancel, hχ1 _ hx, one_div, map_smul]
  have hνK : ∀ x ∈ roundRim i n, ν x = 0 := by
    rintro _ ⟨u, hu, rfl⟩
    have h1 := mem_sphere_zero_iff_norm.1 hu
    have h2 := hνn (ι u) (by rw [hπι, h1]; norm_num)
    rw [hπι, h1, inv_one, one_smul] at h2
    exact sub_eq_self.1 h2
  have hbig : ∀ x : 𝔼 n, x - ν x ∈ roundRim i n → ‖ν x‖ < 1 / 4 → 3 / 4 ≤ ‖π x‖ ∧ ‖x‖ ≤ 2 := by
    intro x h1 h2
    obtain ⟨u, hu, he⟩ := h1
    have h3 := mem_sphere_zero_iff_norm.1 hu
    have h4 : π x - π (ν x) = u := by rw [← map_sub, ← he, hπι]
    have h5 : ‖π (ν x)‖ < 1 / 4 := (norm_prCoords_le hin.le _).trans_lt h2
    have h6 := norm_sub_norm_le u (π x)
    have h7 : ‖u - π x‖ = ‖π (ν x)‖ := by
      rw [← h4, show π x - π (ν x) - π x = -π (ν x) by abel, norm_neg]
    have h8 : ‖x‖ ≤ ‖x - ν x‖ + ‖ν x‖ := by
      have := norm_add_le (x - ν x) (ν x)
      rwa [sub_add_cancel] at this
    have h9 : ‖x - ν x‖ = 1 := by
      rw [← he, ← h3]
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
        (norm_sq_coordinateInclusion hin.le u)
    exact ⟨by linarith, by linarith⟩
  obtain ⟨Cν, hCν⟩ := (isCompact_closedBall (0 : 𝔼 n) 2).exists_bound_of_continuousOn
    (hνs.continuous_fderiv (by simp)).continuousOn
  have hΩg : Ω ⊆ Ωg := fun x hx => hx.2.1
  have hhΩ : SmoothFamily h Ω := hh.mono inter_subset_left
  have hGΩ : SmoothFamily G Ω := hGs.mono hΩg
  have hFfam : ImmersionFamily ⊤ h Ω :=
    ⟨fun t x hx => (hhΩ.contDiffAt t x hx).contDiffWithinAt, fun t x hx => hhi t x hx.1,
      hhΩ.continuousOn_eval, hhΩ.fderiv.continuousOn_eval⟩
  have hGfam : ImmersionFamily ⊤ G Ω :=
    ⟨fun t x hx => (hGΩ.contDiffAt t x hx).contDiffWithinAt, fun t x hx => hx.2.2 t,
      hGΩ.continuousOn_eval, hGΩ.fderiv.continuousOn_eval⟩
  have heqK : ∀ t, ∀ x ∈ roundRim i n, h t x = G t x ∧ fderiv ℝ (h t) x = fderiv ℝ (G t) x := by
    rintro t _ ⟨u, hu, rfl⟩
    exact ⟨(hGS t ⟨u, hu⟩).1.symm, (hGS t ⟨u, hu⟩).2.symm⟩
  obtain ⟨H, hH⟩ := exists_pinch hFfam hGfam le_top hΩo hνs (Cν := max Cν 1) (δZ := 1 / 4)
    (lt_max_of_lt_right one_pos) (by norm_num) (Z := roundRim i n) (K := roundRim i n) (W := W₀)
    (U := ∅) ((isCompact_sphere _ _).image ι.continuous) hνK
    (fun x h1 h2 => by
      have h3 := (hbig x h1 h2).1
      filter_upwards [(isOpen_lt continuous_const hπn).mem_nhds
        (show 1 / 2 < ‖π x‖ by linarith)] with w hw
      rw [hνn w (le_of_lt hw)]
      exact ⟨_, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.1
        (lt_trans (by norm_num) hw))), rfl⟩)
    (fun x h1 h2 => (hCν x (mem_closedBall_zero_iff.2 (hbig x h1 h2).2)).trans (le_max_left _ _))
    hKΩ hW₀o hKW₀ isOpen_empty (fun _ => eqOn_empty _ _)
    (fun x _ h1 => by
      rw [Set.sdiff_self] at h1
      change x ∈ closure (∅ : Set (𝔼 n)) at h1
      rw [closure_empty] at h1
      exact h1.elim)
    (fun t x hx => (heqK t x hx).1) (fun t x hx => (heqK t x hx).2)
  obtain ⟨O, hO, hKO, -, hOΩ, hOh⟩ := hH.near
  obtain ⟨η₂', hη₂'0, -, hη₂'⟩ := hboxK O hO hKO
  set η₂ : ℝ := min η₂' (η₁ / 4) with hη₂
  have hη₂0 : 0 < η₂ := lt_min hη₂'0 (by linarith)
  have hη₂1 : η₂ ≤ η₁ / 4 := min_le_right _ _
  have hbox₂ : box η₂ ⊆ O := fun x hx =>
    hη₂' ⟨hx.1.trans (min_le_left _ _), hx.2.trans (min_le_left _ _)⟩
  set g : I → 𝔼 n → 𝔼 n := fun t x =>
    if ‖π x‖ < 1 - 3 * η₁ / 4 then G t x else if ‖π x‖ < 1 then H 1 t x else h t x with hg
  have hPnG : ∀ s t : I, ∀ x : 𝔼 n, x ∈ Ω → x ∉ W₀ →
      H s t x = G t x ∧ fderiv ℝ (H s t) x = fderiv ℝ (G t) x := fun s t x hx hx' =>
    hH.outside s t x ⟨hx, hx'⟩
  have hmid : ∀ x : 𝔼 n, ‖N x‖ < η₂ → 1 - η₁ ≤ ‖π x‖ → ‖π x‖ ≤ 1 → x ∈ Ω := by
    intro x h1 h2 h3
    exact hη₁ ⟨abs_le.2 ⟨by linarith, by linarith⟩, by linarith⟩
  have hgG : ∀ t, ∀ x : 𝔼 n, ‖N x‖ < η₂ → ‖π x‖ < 1 - η₁ / 2 → g t x = G t x := by
    intro t x h1 h2
    change (if ‖π x‖ < 1 - 3 * η₁ / 4 then G t x
      else if ‖π x‖ < 1 then H 1 t x else h t x) = G t x
    split_ifs with h3 h4
    · rfl
    · have h5 := not_lt.1 h3
      exact (hPnG 1 t x (hmid x h1 (by linarith) h4.le) fun h => by
        have := h.1.1
        linarith).1
    · exact absurd (show ‖π x‖ < 1 by linarith) h4
  have hgP : ∀ t, ∀ x : 𝔼 n, ‖N x‖ < η₂ → 1 - η₁ < ‖π x‖ → ‖π x‖ < 1 → g t x = H 1 t x := by
    intro t x h1 h2 h3
    change (if ‖π x‖ < 1 - 3 * η₁ / 4 then G t x
      else if ‖π x‖ < 1 then H 1 t x else h t x) = H 1 t x
    split_ifs with h4
    · exact (hPnG 1 t x (hmid x h1 h2.le h3.le) fun h => by
        have := h.1.1
        linarith).1.symm
    · rfl
  have hgh : ∀ t, ∀ x : 𝔼 n, ‖N x‖ < η₂ → 1 - η₂ < ‖π x‖ → g t x = h t x := by
    intro t x h1 h2
    change (if ‖π x‖ < 1 - 3 * η₁ / 4 then G t x
      else if ‖π x‖ < 1 then H 1 t x else h t x) = h t x
    rw [ite_eq_right (not_lt.2 (by linarith))]
    split_ifs with h3
    · exact hOh t (hbox₂ ⟨abs_le.2 ⟨by linarith, by linarith⟩, h1.le⟩)
    · rfl
  obtain ⟨ηU, hηU0, hηU⟩ := hboxC (U ∩ Ωi') (hU.inter hΩi'o) (by
    rintro _ ⟨u, hu, rfl⟩
    have h1 := mem_closedBall_zero_iff.1 hu
    exact ⟨hcoreU u h1, hrimi u h1⟩)
  set η₄ : ℝ := min η₂ ηU with hη₄
  have hη₄0 : 0 < η₄ := lt_min hη₂0 hηU0
  have hη₄2 : η₄ ≤ η₂ := min_le_left _ _
  have hη₄U : η₄ ≤ ηU := min_le_right _ _
  set T : ℝ → Set (𝔼 n) := fun η => {x | ‖π x‖ < 1 + η ∧ ‖N x‖ < η} with hT
  have hTo : ∀ η, IsOpen (T η) := fun η =>
    (isOpen_lt hπn continuous_const).inter (isOpen_lt hNc continuous_const)
  have hTUi : ∀ x ∈ T η₄, x ∈ U ∩ Ωi' := fun x hx =>
    hηU ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hTU : T η₄ ⊆ U := fun x hx => (hTUi x hx).1
  have hrimT : ∀ x ∈ T η₄, 1 - η₄ < ‖π x‖ → x ∈ A := by
    intro x hx h1
    rcases le_or_gt ‖π x‖ 1 with h | h
    · exact (hmid x (hx.2.trans_le hη₄2) (by linarith) h).1
    · exact (hη₁ ⟨abs_le.2 ⟨by linarith, by linarith [hx.1]⟩, by linarith [hx.2]⟩).1
  have hcase : ∀ x ∈ T η₄, (∀ᶠ w in 𝓝 x, ∀ t, g t w = G t w) ∨
      (x ∈ Ω ∧ ∀ᶠ w in 𝓝 x, ∀ t, g t w = H 1 t w) ∨
      (x ∈ A ∧ ∀ᶠ w in 𝓝 x, ∀ t, g t w = h t w) := by
    intro x hx
    have hN2 : ∀ᶠ w in 𝓝 x, ‖N w‖ < η₂ :=
      (isOpen_lt hNc continuous_const).mem_nhds (hx.2.trans_le hη₄2)
    rcases lt_or_ge ‖π x‖ (1 - η₁ / 2) with h1 | h1
    · refine Or.inl ?_
      filter_upwards [hN2, (isOpen_lt hπn continuous_const).mem_nhds h1] with w hw1 hw2 t
      exact hgG t w hw1 hw2
    rcases lt_or_ge ‖π x‖ (1 - η₄ / 2) with h2 | h2
    · have h3 : 1 - η₁ < ‖π x‖ := by linarith
      have h4 : ‖π x‖ < 1 := by linarith
      refine Or.inr (Or.inl ⟨hmid x (hx.2.trans_le hη₄2) h3.le h4.le, ?_⟩)
      filter_upwards [hN2, (isOpen_lt continuous_const hπn).mem_nhds h3,
        (isOpen_lt hπn continuous_const).mem_nhds h4] with w hw1 hw2 hw3 t
      exact hgP t w hw1 hw2 hw3
    · have h3 : 1 - η₄ < ‖π x‖ := by linarith
      refine Or.inr (Or.inr ⟨hrimT x hx h3, ?_⟩)
      filter_upwards [hN2, (isOpen_lt continuous_const hπn).mem_nhds
        (show 1 - η₂ < ‖π x‖ by linarith)] with w hw1 hw2 t
      exact hgh t w hw1 hw2
  have hP1 : SmoothFamily (fun t => H 1 t) Ω :=
    (hH.smoothFamily hhΩ hGΩ).reindex (φ := fun t : I => ((1 : I), t))
      (continuous_const.prodMk continuous_id)
  have hgs : SmoothFamily g (T η₄) := by
    refine smoothFamily_of_local fun x hx => ?_
    have hm : T η₄ ∈ 𝓝[T η₄] x := self_mem_nhdsWithin
    rcases hcase x hx with he | ⟨hxΩ, he⟩ | ⟨hxA, he⟩
    · refine ⟨G, T η₄ ∩ Ωg, hGs.mono inter_subset_right, ?_, he, hx, (hTUi x hx).2.1⟩
      exact Filter.inter_mem hm (mem_nhdsWithin_of_mem_nhds (hΩgo.mem_nhds (hTUi x hx).2.1))
    · exact ⟨fun t => H 1 t, T η₄ ∩ Ω, hP1.mono inter_subset_right,
        Filter.inter_mem hm (mem_nhdsWithin_of_mem_nhds (hΩo.mem_nhds hxΩ)), he, hx, hxΩ⟩
    · exact ⟨h, T η₄ ∩ A, hh.mono inter_subset_right,
        Filter.inter_mem hm (mem_nhdsWithin_of_mem_nhds (hA.mem_nhds hxA)), he, hx, hxA⟩
  have hgi : ∀ t, ∀ x ∈ T η₄, Injective (fderiv ℝ (g t) x) := by
    intro t x hx
    rcases hcase x hx with he | ⟨hxΩ, he⟩ | ⟨hxA, he⟩
    · have he' : g t =ᶠ[𝓝 x] G t := he.mono fun w hw => hw t
      rw [he'.fderiv_eq]
      exact (hTUi x hx).2.2 t
    · have he' : g t =ᶠ[𝓝 x] H 1 t := he.mono fun w hw => hw t
      rw [he'.fderiv_eq]
      exact hH.family.injective_fderiv (1, t) x hxΩ
    · have he' : g t =ᶠ[𝓝 x] h t := he.mono fun w hw => hw t
      rw [he'.fderiv_eq]
      exact hhi t x hxA
  have hDgc : ContinuousOn (fun w : I × 𝔼 n => fderiv ℝ (g w.1) w.2) (univ ×ˢ T η₄) :=
    hgs.fderiv.continuousOn_eval
  have hcoreT : ∀ y : 𝔼 i, ‖y‖ ≤ 1 → ι y ∈ T η₄ := fun y hy =>
    ⟨by rw [hπι]; linarith, by rw [hNι, norm_zero]; exact hη₄0⟩
  have hgrim : ∀ t, ∀ x ∈ T η₄, 1 - η₄ < ‖π x‖ →
      g t x = h t x ∧ fderiv ℝ (g t) x = fderiv ℝ (h t) x := by
    intro t x hx h1
    have he : g t =ᶠ[𝓝 x] h t := by
      filter_upwards [(isOpen_lt hNc continuous_const).mem_nhds (hx.2.trans_le hη₄2),
        (isOpen_lt continuous_const hπn).mem_nhds (show 1 - η₂ < ‖π x‖ by linarith)]
        with w hw1 hw2
      exact hgh t w hw1 hw2
    exact ⟨he.eq_of_nhds, he.fderiv_eq⟩
  have hLg : ∀ t, ∀ x ∈ T η₄, 1 - η₄ < ‖π x‖ → L t x = fderiv ℝ (g t) x := fun t x hx h1 => by
    rw [(hgrim t x hx h1).2]
    exact (hbh t x ⟨hrimT x hx h1, hTU hx⟩).2
  have hagree : ∀ (g' : 𝔼 n → 𝔼 n) (e : I), (∀ x ∈ U, b e x = g' x ∧ L e x = fderiv ℝ g' x) →
      G e = g' → ∀ s, ∀ x ∈ Ω, x ∈ U → H s e x = g' x ∧ fderiv ℝ (H s e) x = fderiv ℝ g' x := by
    intro g' e he hGe s x hx hxU
    have h1 : G e x = h e x := by
      rw [hGe, ← (he x hxU).1]
      exact (hbh e x ⟨hx.1, hxU⟩).1
    have h2 : fderiv ℝ (G e) x = fderiv ℝ (h e) x := by
      rw [hGe, ← (he x hxU).2]
      exact (hbh e x ⟨hx.1, hxU⟩).2
    have h3 := hH.agree s e x hx h1 h2
    rwa [hGe] at h3
  have hgend : ∀ (g' : 𝔼 n → 𝔼 n) (e : I), (∀ x ∈ U, b e x = g' x ∧ L e x = fderiv ℝ g' x) →
      G e = g' → EqOn (g e) g' (T η₄) := by
    intro g' e he hGe x hx
    have hxU := hTU hx
    change (if ‖π x‖ < 1 - 3 * η₁ / 4 then G e x
      else if ‖π x‖ < 1 then H 1 e x else h e x) = g' x
    split_ifs with h1 h2
    · rw [hGe]
    · exact (hagree g' e he hGe 1 x (hmid x (hx.2.trans_le hη₄2)
        (by linarith [not_lt.1 h1]) h2.le) hxU).1
    · have h3 : x ∈ A := hrimT x hx (by linarith [not_lt.1 h2])
      exact (hbh e x ⟨h3, hxU⟩).1.symm.trans (he x hxU).1
  have hRc : Continuous fun w : I × Disk i => fderiv ℝ (g w.1) (ι w.2) :=
    hDgc.comp_continuous (f := fun w : I × Disk i => (w.1, ι w.2))
      (continuous_fst.prodMk (ι.continuous.comp (continuous_subtype_val.comp continuous_snd)))
      fun w => ⟨mem_univ _, hcoreT _ (mem_closedBall_zero_iff.1 w.2.2)⟩
  set Rm : C(I × Disk i, 𝔼 n →L[ℝ] 𝔼 n) := ⟨fun w => fderiv ℝ (g w.1) (ι w.2), hRc⟩ with hRm
  have j3 : JoinedIn (relativeFrames Ψ) Qm Rm := by
    set M : I × (I × Disk i) → 𝔼 n →L[ℝ] 𝔼 n := fun q =>
      if ‖(q.2.2 : 𝔼 i)‖ < 1 - 3 * η₁ / 4 then Q q.2.1 q.2.2
      else fderiv ℝ (H q.1 q.2.1) (ι q.2.2) with hM
    have hιΩ : ∀ y : Disk i, 1 - η₁ ≤ ‖(y : 𝔼 i)‖ → ι y ∈ Ω := fun y hy =>
      hmid _ (by rw [hNι, norm_zero]; exact hη₂0) (by rwa [hπι])
        (by rw [hπι]; exact mem_closedBall_zero_iff.1 y.2)
    have hMQ : ∀ (s t : I) (y : Disk i), ‖(y : 𝔼 i)‖ < 1 - η₁ / 2 → M (s, t, y) = Q t y := by
      intro s t y hy
      change (if ‖(y : 𝔼 i)‖ < 1 - 3 * η₁ / 4 then Q t y else fderiv ℝ (H s t) (ι y)) = Q t y
      split_ifs with h1
      · rfl
      have h2 := not_lt.1 h1
      rw [(hPnG s t _ (hιΩ y (by linarith)) fun h => by
        have := h.1.1
        rw [hπι] at this
        linarith).2, hDG]
    have hMH : ∀ (s t : I) (y : Disk i), 1 - η₁ < ‖(y : 𝔼 i)‖ →
        M (s, t, y) = fderiv ℝ (H s t) (ι y) := by
      intro s t y hy
      change (if ‖(y : 𝔼 i)‖ < 1 - 3 * η₁ / 4 then Q t y else fderiv ℝ (H s t) (ι y)) = _
      split_ifs with h1
      · rw [(hPnG s t _ (hιΩ y hy.le) fun h => by
          have := h.1.1
          rw [hπι] at this
          linarith).2, hDG]
      · rfl
    have hyn : Continuous fun q : I × (I × Disk i) => ‖(q.2.2 : 𝔼 i)‖ :=
      continuous_norm.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    have hMc : Continuous M := by
      refine continuous_iff_continuousAt.2 fun q => ?_
      rcases lt_or_ge ‖(q.2.2 : 𝔼 i)‖ (1 - η₁ / 2) with h1 | h1
      · refine (hQc.comp continuous_snd).continuousAt.congr ?_
        filter_upwards [(isOpen_lt hyn continuous_const).mem_nhds h1] with p hp
        exact (hMQ p.1 p.2.1 p.2.2 hp).symm
      · have h2 : 1 - η₁ < ‖(q.2.2 : 𝔼 i)‖ := by linarith
        have hc : ContinuousOn (fun p : I × (I × Disk i) => fderiv ℝ (H p.1 p.2.1) (ι p.2.2))
            {p | 1 - η₁ < ‖(p.2.2 : 𝔼 i)‖} :=
          hH.family.continuousOn_fderiv.comp
            (f := fun p : I × (I × Disk i) => ((p.1, p.2.1), ι p.2.2))
            (Continuous.continuousOn (by fun_prop))
            fun p hp => ⟨mem_univ _, hιΩ p.2.2 (le_of_lt hp)⟩
        have ho : IsOpen {p : I × (I × Disk i) | 1 - η₁ < ‖(p.2.2 : 𝔼 i)‖} :=
          isOpen_lt continuous_const hyn
        refine (hc.continuousAt (ho.mem_nhds h2)).congr ?_
        filter_upwards [ho.mem_nhds h2] with p hp
        exact (hMH p.1 p.2.1 p.2.2 hp).symm
    refine joinedIn_relativeFrames Qm Rm ⟨M, hMc⟩ (fun w' => ?_) (fun w' => ?_) (fun s w' => ?_) (fun s w' hw' => ?_)
      fun s w' hw' => ?_
    · obtain ⟨t, y⟩ := w'
      change M (0, t, y) = Q t y
      by_cases h1 : ‖(y : 𝔼 i)‖ < 1 - η₁ / 2
      · exact hMQ 0 t y h1
      rw [hMH 0 t y (by linarith [not_lt.1 h1]), hH.zero t, hDG]
    · obtain ⟨t, y⟩ := w'
      change M (1, t, y) = fderiv ℝ (g t) (ι y)
      have hy1 : ‖(y : 𝔼 i)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
      have hN0 : ∀ᶠ x in 𝓝 (ι (y : 𝔼 i)), ‖N x‖ < η₂ :=
        (isOpen_lt hNc continuous_const).mem_nhds (by
          change ‖N (ι y)‖ < η₂
          rw [hNι, norm_zero]
          exact hη₂0)
      by_cases h1 : ‖(y : 𝔼 i)‖ < 1 - η₁ / 2
      · rw [hMQ 1 t y h1, ← hDG]
        refine (Filter.EventuallyEq.fderiv_eq ?_).symm
        filter_upwards [hN0, (isOpen_lt hπn continuous_const).mem_nhds (show ‖π (ι (y : 𝔼 i))‖ <
          1 - η₁ / 2 by rwa [hπι])] with x h2 h3
        exact hgG t x h2 h3
      have h1' := not_lt.1 h1
      rw [hMH 1 t y (by linarith)]
      rcases lt_or_ge ‖(y : 𝔼 i)‖ (1 - η₄ / 2) with h2 | h2
      · refine (Filter.EventuallyEq.fderiv_eq ?_).symm
        filter_upwards [hN0, (isOpen_lt continuous_const hπn).mem_nhds
          (show 1 - η₁ < ‖π (ι (y : 𝔼 i))‖ by rw [hπι]; linarith),
          (isOpen_lt hπn continuous_const).mem_nhds
          (show ‖π (ι (y : 𝔼 i))‖ < 1 by rw [hπι]; linarith)] with x h3 h4 h5
        exact hgP t x h3 h4 h5
      · have h3 : ι y ∈ O := hbox₂ ⟨by
          rw [hπι]
          exact abs_le.2 ⟨by linarith, by linarith⟩, by
          rw [hNι, norm_zero]
          exact hη₂0.le⟩
        have h4 : H 1 t =ᶠ[𝓝 (ι (y : 𝔼 i))] h t :=
          (hOh t).eventuallyEq_of_mem (hO.mem_nhds h3)
        rw [h4.fderiv_eq]
        exact ((hgrim t _ (hcoreT y hy1) (by rw [hπι]; linarith)).2).symm
    · refine (show Injective ⇑(M (s, w')) from ?_)
      obtain ⟨t, y⟩ := w'
      by_cases h1 : ‖(y : 𝔼 i)‖ < 1 - η₁ / 2
      · rw [hMQ s t y h1]
        exact hQi _ _
      have h2 : 1 - η₁ < ‖(y : 𝔼 i)‖ := by linarith [not_lt.1 h1]
      rw [hMH s t y h2]
      exact hH.family.injective_fderiv (s, t) _ (hιΩ y h2.le)
    · obtain ⟨t, y⟩ := w'
      have h1 := mem_sphere_zero_iff_norm.1 hw'
      change M (s, t, y) = Ψ (t, y)
      have hx : ι y ∈ roundRim i n := ⟨y, hw', rfl⟩
      have h2 := (hH.agree s t (ι y) (hKΩ hx) (heqK t _ hx).1.symm (heqK t _ hx).2.symm).2
      rw [hMH s t y (by linarith), h2, ← (heqK t _ hx).2, hΨS t y hw']
    · obtain ⟨t, y⟩ := w'
      change M (s, t, y) = Ψ (t, y)
      by_cases hin' : ‖(y : 𝔼 i)‖ < 1 - η₁ / 2
      · rw [hMQ s t y hin']
        exact hQe (t, y) hw'
      have h2 : 1 - η₁ < ‖(y : 𝔼 i)‖ := by linarith [not_lt.1 hin']
      have hyU := hcoreU _ (mem_closedBall_zero_iff.1 y.2)
      rw [hMH s t y h2]
      rcases hw' with ht | ht
      · change t = 0 at ht
        subst ht
        rw [(hagree g₀ 0 h0 hGz0 s _ (hιΩ y h2.le) hyU).2]
        exact ((h0 _ hyU).2).symm.trans (hΨv (0, y)).symm
      · change t = 1 at ht
        subst ht
        rw [(hagree g₁ 1 h1 hGz1 s _ (hιΩ y h2.le) hyU).2]
        exact ((h1 _ hyU).2).symm.trans (hΨv (1, y)).symm
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : Path Ψ Rm, ∀ s, Γ s ∈ relativeFrames Ψ :=
    ⟨(j12.trans j3).somePath, (j12.trans j3).somePath_mem⟩
  set η₅ : ℝ := η₄ / 4 with hη₅
  have hη₅0 : 0 < η₅ := by positivity
  have hη₅h : η₅ < 1 / 2 := by
    have h1 : η₄ ≤ η₂ := hη₄2
    have h2 : η₂ ≤ η₁ / 4 := hη₂1
    rw [hη₅]
    linarith
  set cl : 𝔼 n → Disk i := fun x => ⟨cellClip η₅ (π x),
    mem_closedBall_zero_iff.2 (cellClip_mem hη₅h _)⟩ with hcl
  have hclc : Continuous cl :=
    ((continuous_cellClip hη₅h).comp π.continuous).subtype_mk _
  have hιcl : ∀ x, ι (cl x) ∈ U := fun x => hcoreU _ (mem_closedBall_zero_iff.1 (cl x).2)
  have hLu : ∀ t, ∀ x ∈ U, IsUnit (L t x) := fun t x hx =>
    ContinuousLinearMap.isUnit_iff_bijective.2 ⟨hLi t x hx,
      (LinearMap.injective_iff_surjective (f := (L t x : 𝔼 n →ₗ[ℝ] 𝔼 n))).1 (hLi t x hx)⟩
  set Li : I → 𝔼 n → 𝔼 n →L[ℝ] 𝔼 n := fun t x => Ring.inverse (L t (ι (cl x))) with hLid
  have hLcl : Continuous fun w : I × 𝔼 n => L w.1 (ι (cl w.2)) :=
    hL.comp_continuous (f := fun w : I × 𝔼 n => (w.1, ι (cl w.2)))
      (continuous_fst.prodMk (ι.continuous.comp
        (continuous_subtype_val.comp (hclc.comp continuous_snd))))
      fun w => ⟨mem_univ _, hιcl w.2⟩
  have hLic : Continuous fun w : I × 𝔼 n => Li w.1 w.2 := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    obtain ⟨u, hu⟩ := hLu w.1 _ (hιcl w.2)
    have h1 := NormedRing.inverse_continuousAt u
    rw [hu] at h1
    exact ContinuousAt.comp_of_eq (f := fun w : I × 𝔼 n => L w.1 (ι (cl w.2))) h1
      hLcl.continuousAt rfl
  have hLinv : ∀ t x u, L t (ι (cl x)) (Li t x u) = u := fun t x u =>
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hLu t _ (hιcl x))) u
  have hLinv' : ∀ t x u, Li t x (L t (ι (cl x)) u) = u := fun t x u =>
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hLu t _ (hιcl x))) u
  set Lt : I → I → 𝔼 n → 𝔼 n →L[ℝ] 𝔼 n := fun s t x => Γ s (t, cl x) ∘L Li t x ∘L L t x with hLt
  have hLtΨ : ∀ s t x, Γ s (t, cl x) = Ψ (t, cl x) → Lt s t x = L t x := by
    intro s t x h1
    ext1 u
    change Γ s (t, cl x) (Li t x (L t x u)) = L t x u
    rw [h1, hΨv]
    exact hLinv t x _
  have hLt0 : ∀ t x, Lt 0 t x = L t x := fun t x => hLtΨ 0 t x (by rw [Γ.source])
  have hLtS : ∀ s t x, 1 - η₅ ≤ ‖π x‖ → Lt s t x = L t x := by
    intro s t x hx
    have h1 : (cl x : 𝔼 i) ∈ sphere (0 : 𝔼 i) 1 :=
      mem_sphere_zero_iff_norm.2 (norm_cellClip hη₅h hη₅0.le hx)
    exact hLtΨ s t x ((hΓ s).2.1 (t, cl x) h1)
  have hLte : ∀ s t x, t = 0 ∨ t = 1 → Lt s t x = L t x := fun s t x ht =>
    hLtΨ s t x ((hΓ s).2.2 (t, cl x) ht)
  set Λ : I → 𝔼 n → 𝔼 n →L[ℝ] 𝔼 n := fun t x => Lt 1 t x with hΛ
  have hΛv : ∀ t x, Λ t x = fderiv ℝ (g t) (ι (cl x)) ∘L Li t x ∘L L t x := by
    intro t x
    change Γ 1 (t, cl x) ∘L Li t x ∘L L t x = _
    rw [Γ.target]
    rfl
  have hLtc : ContinuousOn (fun w : (I × I) × 𝔼 n => Lt w.1.1 w.1.2 w.2) (univ ×ˢ U) := by
    have h1 : Continuous fun w : (I × I) × 𝔼 n => Γ w.1.1 (w.1.2, cl w.2) :=
      (Γ.continuous.comp (continuous_fst.comp continuous_fst)).eval
        ((continuous_snd.comp continuous_fst).prodMk (hclc.comp continuous_snd))
    have h2 : Continuous fun w : (I × I) × 𝔼 n => Li w.1.2 w.2 :=
      hLic.comp (f := fun w : (I × I) × 𝔼 n => (w.1.2, w.2)) (by fun_prop)
    exact h1.continuousOn.clm_comp (h2.continuousOn.clm_comp
      (hL.comp (f := fun w : (I × I) × 𝔼 n => (w.1.2, w.2)) (by fun_prop)
        fun w hw => ⟨mem_univ _, hw.2⟩))
  have hΛc : ContinuousOn (fun w : I × 𝔼 n => Λ w.1 w.2) (univ ×ˢ U) :=
    hLtc.comp (f := fun w : I × 𝔼 n => (((1 : I), w.1), w.2)) (by fun_prop)
      fun w hw => ⟨mem_univ _, hw.2⟩
  have hΛi : ∀ t, ∀ x ∈ U, Injective (Λ t x) := by
    intro t x hx a b' hab
    have h1 := (hΓ 1).1 (t, cl x) hab
    have h2 := congrArg (L t (ι (cl x))) h1
    change L t (ι (cl x)) (Li t x (L t x a)) = L t (ι (cl x)) (Li t x (L t x b')) at h2
    rw [hLinv, hLinv] at h2
    exact hLi t x hx h2
  have hδ0 : ∀ t, ∀ y : 𝔼 i, ‖y‖ ≤ 1 → Λ t (ι y) = fderiv ℝ (g t) (ι y) := by
    intro t y hy
    rcases le_or_gt ‖y‖ (1 - 2 * η₅) with h1 | h1
    · have h2 : (cl (ι y) : 𝔼 i) = y := by
        change cellClip η₅ (π (ι y)) = y
        rw [hπι, cellClip_of_le hη₅0.le hη₅h h1]
      rw [hΛv, h2]
      have h3 : Li t (ι y) ∘L L t (ι y) = ContinuousLinearMap.id ℝ (𝔼 n) := by
        ext1 u
        change Li t (ι y) (L t (ι y) u) = u
        have h4 := hLinv' t (ι y) u
        rwa [h2] at h4
      rw [h3, ContinuousLinearMap.comp_id]
    · have h2 : 1 - η₄ < ‖π (ι y)‖ := by
        rw [hπι]
        rw [hη₅] at h1
        linarith
      have h3 : 1 - η₄ < ‖π (ι (cl (ι y)))‖ := by
        rw [hπι]
        have h4 := dist_cellClip_le hη₅0.le hη₅h hy
        have h5 := norm_sub_norm_le y (cellClip η₅ y)
        rw [← dist_eq_norm, dist_comm] at h5
        change 1 - η₄ < ‖cellClip η₅ (π (ι y))‖
        rw [hπι]
        rw [hη₅] at h1 h4 h5 ⊢
        linarith
      have h6 := hLg t _ (hcoreT _ (mem_closedBall_zero_iff.1 (cl (ι y)).2)) h3
      rw [hΛv, ← h6]
      have h7 : L t (ι (cl (ι y))) ∘L Li t (ι y) ∘L L t (ι y) = L t (ι y) := by
        ext1 u
        exact hLinv t (ι y) _
      rw [h7]
      exact hLg t _ (hcoreT y hy) h2
  have hΛrim : ∀ t, ∀ x ∈ T η₄, 1 - 2 * η₅ < ‖π x‖ → Λ t x = fderiv ℝ (g t) x := by
    intro t x hx h1
    have h2 : 1 - η₄ < ‖π x‖ := by
      rw [hη₅] at h1
      linarith
    have h3 : 1 - η₄ < ‖π (ι (cl x))‖ := by
      rw [hπι]
      change 1 - η₄ < ‖cellClip η₅ (π x)‖
      rcases le_or_gt (1 - η₅) ‖π x‖ with h4 | h4
      · rw [norm_cellClip hη₅h hη₅0.le h4]
        linarith
      have h5 := dist_cellClip_le hη₅0.le hη₅h (y := π x) (by linarith)
      have h6 := norm_sub_norm_le (π x) (cellClip η₅ (π x))
      rw [← dist_eq_norm, dist_comm] at h6
      rw [hη₅] at h1 h5 h6 ⊢
      linarith
    have h7 := hLg t _ (hcoreT _ (mem_closedBall_zero_iff.1 (cl x).2)) h3
    rw [hΛv, ← h7]
    have h8 : L t (ι (cl x)) ∘L Li t x ∘L L t x = L t x := by
      ext1 u
      exact hLinv t x _
    rw [h8]
    exact hLg t x hx h2
  obtain ⟨η₇, hη₇0, hη₇⟩ := hboxC (interior {x | x ∈ T η₄ ∧ x ∈ U ∧ ∀ w : I × I,
      Injective ⇑((1 - (w.1 : ℝ)) • Λ w.2 x + (w.1 : ℝ) • fderiv ℝ (g w.2) x : 𝔼 n →L[ℝ] 𝔼 n)})
    isOpen_interior (by
      rintro _ ⟨y, hy, rfl⟩
      have hy1 := mem_closedBall_zero_iff.1 hy
      rw [mem_interior_iff_mem_nhds]
      have hyT := hcoreT y hy1
      have hyU := hTU hyT
      have h1 : ∀ᶠ x in 𝓝 (ι y), ∀ w ∈ (univ : Set (I × I)),
          Injective ⇑((1 - (w.1 : ℝ)) • Λ w.2 x +
            (w.1 : ℝ) • fderiv ℝ (g w.2) x : 𝔼 n →L[ℝ] 𝔼 n) := by
        refine isCompact_univ.eventually_forall_of_forall_eventually fun w _ => ?_
        have hc : ContinuousAt (fun q : 𝔼 n × (I × I) => ((1 - (q.2.1 : ℝ)) • Λ q.2.2 q.1 +
            (q.2.1 : ℝ) • fderiv ℝ (g q.2.2) q.1 : 𝔼 n →L[ℝ] 𝔼 n)) (ι y, w) := by
          have h2 : ContinuousAt (fun q : 𝔼 n × (I × I) => Λ q.2.2 q.1) (ι y, w) :=
            ContinuousAt.comp_of_eq (g := fun z : I × 𝔼 n => Λ z.1 z.2)
              (f := fun q : 𝔼 n × (I × I) => (q.2.2, q.1)) (y := (w.2, ι y))
              (hΛc.continuousAt ((isOpen_univ.prod hU).mem_nhds ⟨mem_univ _, hyU⟩))
              (by fun_prop) rfl
          have h3 : ContinuousAt (fun q : 𝔼 n × (I × I) => fderiv ℝ (g q.2.2) q.1) (ι y, w) :=
            ContinuousAt.comp_of_eq (g := fun z : I × 𝔼 n => fderiv ℝ (g z.1) z.2)
              (f := fun q : 𝔼 n × (I × I) => (q.2.2, q.1)) (y := (w.2, ι y))
              (hDgc.continuousAt ((isOpen_univ.prod (hTo _)).mem_nhds ⟨mem_univ _, hyT⟩))
              (by fun_prop) rfl
          have h4 : ContinuousAt (fun q : 𝔼 n × (I × I) => (q.2.1 : ℝ)) (ι y, w) :=
            (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).continuousAt
          exact ((continuousAt_const.sub h4).smul h2).add (h4.smul h3)
        refine hc.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
        have h5 : ((1 - (w.1 : ℝ)) • Λ w.2 (ι y) + (w.1 : ℝ) • fderiv ℝ (g w.2) (ι y) :
            𝔼 n →L[ℝ] 𝔼 n) = fderiv ℝ (g w.2) (ι y) := by
          rw [hδ0 w.2 y hy1]
          module
        change Injective ⇑((1 - (w.1 : ℝ)) • Λ w.2 (ι y) + (w.1 : ℝ) • fderiv ℝ (g w.2) (ι y) :
          𝔼 n →L[ℝ] 𝔼 n)
        rw [h5]
        exact hgi w.2 _ hyT
      filter_upwards [(hTo _).mem_nhds hyT, hU.mem_nhds hyU, h1] with x h2 h3 h4
      exact ⟨h2, h3, fun w => h4 w (mem_univ _)⟩)
  set η₈ : ℝ := min η₄ η₇ with hη₈
  have hη₈0 : 0 < η₈ := lt_min hη₄0 hη₇0
  have hW4 : T η₈ ⊆ T η₄ := fun x hx =>
    ⟨hx.1.trans_le (add_le_add_right (min_le_left _ _) _), hx.2.trans_le (min_le_left _ _)⟩
  have hW7 : ∀ x ∈ T η₈, ∀ s t : I, Injective
      ⇑((1 - (s : ℝ)) • Λ t x + (s : ℝ) • fderiv ℝ (g t) x : 𝔼 n →L[ℝ] 𝔼 n) := fun x hx s t =>
    (interior_subset (hη₇ ⟨le_of_lt (hx.1.trans_le (add_le_add_right (min_le_right _ _) _)),
      le_of_lt (hx.2.trans_le (min_le_right _ _))⟩)).2.2 (s, t)
  set η₉ : ℝ := min η₈ η₅ with hη₉
  have hη₉0 : 0 < η₉ := lt_min hη₈0 hη₅0
  set Bs : Set (𝔼 n) := T η₈ ∩ {x | 1 - η₉ < ‖π x‖} with hBs
  have hBh : ∀ x ∈ Bs, x ∈ A ∧ (∀ t, g t x = h t x) ∧ 1 - η₄ < ‖π x‖ ∧ 1 - η₅ ≤ ‖π x‖ := by
    intro x hx
    have h1 : 1 - η₉ < ‖π x‖ := hx.2
    have h2 : η₉ ≤ η₅ := min_le_right _ _
    have h3 : η₅ ≤ η₄ := by
      rw [hη₅]
      linarith
    have h4 : 1 - η₄ < ‖π x‖ := by linarith
    exact ⟨hrimT x (hW4 hx.1) h4, fun t => (hgrim t x (hW4 hx.1) h4).1, h4, by linarith⟩
  have hWU : T η₈ ⊆ U := hW4.trans hTU
  set base : I → I → 𝔼 n → 𝔼 n := fun s t x => (1 - (s : ℝ)) • b t x + (s : ℝ) • g t x with hbase
  set frame : I → I → 𝔼 n → 𝔼 n →L[ℝ] 𝔼 n := fun s t x =>
    if (s : ℝ) ≤ 1 / 2 then Lt (projIcc 0 1 zero_le_one (2 * s)) t x
    else (1 - (2 * (s : ℝ) - 1)) • Λ t x + (2 * (s : ℝ) - 1) • fderiv ℝ (g t) x with hframe
  have hsub : ∀ s : I, ¬(s : ℝ) ≤ 1 / 2 → (2 * (s : ℝ) - 1) ∈ Icc (0 : ℝ) 1 := fun s hs =>
    ⟨by linarith [not_le.1 hs], by linarith [s.2.2]⟩
  have hsc : Continuous fun w : (I × I) × 𝔼 n => (w.1.1 : ℝ) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hbasec : ContinuousOn (fun w : (I × I) × 𝔼 n => base w.1.1 w.1.2 w.2) (univ ×ˢ T η₈) := by
    have h1 : ContinuousOn (fun w : (I × I) × 𝔼 n => b w.1.2 w.2) (univ ×ˢ T η₈) :=
      hb.comp (f := fun w : (I × I) × 𝔼 n => (w.1.2, w.2)) (by fun_prop)
        fun w hw => ⟨mem_univ _, hWU hw.2⟩
    have h2 : ContinuousOn (fun w : (I × I) × 𝔼 n => g w.1.2 w.2) (univ ×ˢ T η₈) :=
      (hgs.continuousOn_eval.mono (prod_mono_right hW4)).comp
        (f := fun w : (I × I) × 𝔼 n => (w.1.2, w.2)) (by fun_prop)
        fun w hw => ⟨mem_univ _, hw.2⟩
    exact ((continuous_const.sub hsc).continuousOn.smul h1).add (hsc.continuousOn.smul h2)
  have hframec : ContinuousOn (fun w : (I × I) × 𝔼 n => frame w.1.1 w.1.2 w.2)
      (univ ×ˢ T η₈) := by
    have h1 : ContinuousOn (fun w : (I × I) × 𝔼 n =>
        Lt (projIcc 0 1 zero_le_one (2 * (w.1.1 : ℝ))) w.1.2 w.2) (univ ×ˢ T η₈) :=
      hLtc.comp (f := fun w : (I × I) × 𝔼 n =>
          ((projIcc 0 1 zero_le_one (2 * (w.1.1 : ℝ)), w.1.2), w.2))
        (Continuous.continuousOn (((continuous_projIcc.comp (continuous_const.mul hsc)).prodMk
          (continuous_snd.comp continuous_fst)).prodMk continuous_snd))
        fun w hw => ⟨mem_univ _, hWU hw.2⟩
    have h2 : ContinuousOn (fun w : (I × I) × 𝔼 n => (1 - (2 * (w.1.1 : ℝ) - 1)) • Λ w.1.2 w.2 +
        (2 * (w.1.1 : ℝ) - 1) • fderiv ℝ (g w.1.2) w.2) (univ ×ˢ T η₈) := by
      have h3 : ContinuousOn (fun w : (I × I) × 𝔼 n => Λ w.1.2 w.2) (univ ×ˢ T η₈) :=
        hΛc.comp (f := fun w : (I × I) × 𝔼 n => (w.1.2, w.2)) (by fun_prop)
          fun w hw => ⟨mem_univ _, hWU hw.2⟩
      have h4 : ContinuousOn (fun w : (I × I) × 𝔼 n => fderiv ℝ (g w.1.2) w.2)
          (univ ×ˢ T η₈) :=
        (hDgc.mono (prod_mono_right hW4)).comp (f := fun w : (I × I) × 𝔼 n => (w.1.2, w.2))
          (by fun_prop) fun w hw => ⟨mem_univ _, hw.2⟩
      have h5 : Continuous fun w : (I × I) × 𝔼 n => 2 * (w.1.1 : ℝ) - 1 :=
        (continuous_const.mul hsc).sub continuous_const
      exact ((continuous_const.sub h5).continuousOn.smul h3).add (h5.continuousOn.smul h4)
    refine ContinuousOn.if (fun w hw => ?_) (h1.mono inter_subset_left) (h2.mono inter_subset_left)
    have h3 : (w.1.1 : ℝ) = 1 / 2 := frontier_le_subset_eq hsc continuous_const hw.2
    have h4 : projIcc (0 : ℝ) 1 zero_le_one (2 * (w.1.1 : ℝ)) = 1 := by
      rw [h3, show (2 : ℝ) * (1 / 2) = 1 by norm_num]
      exact projIcc_right _
    rw [h4, h3, show (2 : ℝ) * (1 / 2) - 1 = 0 by norm_num]
    change Λ w.1.2 w.2 = _
    module
  have hgT : ∀ (g' : 𝔼 n → 𝔼 n) (e : I), (∀ x ∈ U, b e x = g' x ∧ L e x = fderiv ℝ g' x) →
      G e = g' → (e = 0 ∨ e = 1) → ∀ s, ∀ x ∈ T η₈,
      g e x = b e x ∧ base s e x = b e x ∧ frame s e x = L e x := by
    intro g' e he hGe he01 s x hx
    have hxU := hWU hx
    have h1 : g e x = b e x := (hgend g' e he hGe (hW4 hx)).trans (he x hxU).1.symm
    have h2 : fderiv ℝ (g e) x = L e x := by
      have h3 : g e =ᶠ[𝓝 x] g' :=
        ((hgend g' e he hGe).mono hW4).eventuallyEq_of_mem ((hTo _).mem_nhds hx)
      rw [h3.fderiv_eq, (he x hxU).2]
    refine ⟨h1, ?_, ?_⟩
    · change (1 - (s : ℝ)) • b e x + (s : ℝ) • g e x = b e x
      rw [h1]
      module
    · by_cases hs : (s : ℝ) ≤ 1 / 2
      · simp only [hframe, ite_eq_left hs]
        exact hLte _ e x he01
      · simp only [hframe, ite_eq_right hs]
        have h3 : Λ e x = L e x := hLte 1 e x he01
        rw [h3, h2]
        module
  refine ⟨⟨T η₈, Bs, g, base, frame, hTo _, ?_, hWU, (hTo _).inter (isOpen_lt continuous_const hπn),
    ?_, fun x hx => ⟨(hBh x hx).1, hx.1⟩, fun x hx h1 => ⟨hx, lt_of_lt_of_le
      (show 1 - η₉ < 1 by linarith) h1⟩, hgs.mono hW4, fun t x hx => hgi t x (hW4 hx),
    fun t x hx => (hBh x hx).2.1 t,
    fun x hx => (hgend g₀ 0 h0 hGz0 (hW4 hx)), fun x hx => (hgend g₁ 1 h1 hGz1 (hW4 hx)),
    hbasec, hframec, fun s t x hx => ?_, fun t x _ => ?_, fun t x _ => ?_,
    fun t x _ => ?_, fun t x _ => ?_, fun s t x hx => ?_, fun s t x hx => ?_,
    fun s x hx => (hgT g₀ 0 h0 hGz0 (Or.inl rfl) s x hx).2.1,
    fun s x hx => (hgT g₁ 1 h1 hGz1 (Or.inr rfl) s x hx).2.1,
    fun s x hx => (hgT g₀ 0 h0 hGz0 (Or.inl rfl) s x hx).2.2,
    fun s x hx => (hgT g₁ 1 h1 hGz1 (Or.inr rfl) s x hx).2.2⟩⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hy1 := mem_closedBall_zero_iff.1 hy
    exact ⟨by rw [hπι]; linarith, by rw [hNι, norm_zero]; exact hη₈0⟩
  · rintro _ ⟨y, hy, rfl⟩
    have hy1 := mem_sphere_zero_iff_norm.1 hy
    refine ⟨⟨by rw [hπι]; linarith, by rw [hNι, norm_zero]; exact hη₈0⟩, ?_⟩
    change 1 - η₉ < ‖π (ι y)‖
    rw [hπι, hy1]
    linarith
  · by_cases hs : (s : ℝ) ≤ 1 / 2
    · simp only [hframe, ite_eq_left hs]
      intro a b' hab
      have h1 := (hΓ (projIcc 0 1 zero_le_one (2 * s))).1 (t, cl x) hab
      have h2 := congrArg (L t (ι (cl x))) h1
      change L t (ι (cl x)) (Li t x (L t x a)) = L t (ι (cl x)) (Li t x (L t x b')) at h2
      rw [hLinv, hLinv] at h2
      exact hLi t x (hWU hx) h2
    · simp only [hframe, ite_eq_right hs]
      exact hW7 x hx ⟨_, hsub s hs⟩ t
  · change (1 - ((0 : I) : ℝ)) • b t x + ((0 : I) : ℝ) • g t x = b t x
    rw [Set.Icc.coe_zero]
    module
  · change (1 - ((1 : I) : ℝ)) • b t x + ((1 : I) : ℝ) • g t x = g t x
    rw [Set.Icc.coe_one]
    module
  · have h1 : ((0 : I) : ℝ) ≤ 1 / 2 := by norm_num
    have h2 : projIcc (0 : ℝ) 1 zero_le_one (2 * ((0 : I) : ℝ)) = 0 := by
      rw [Set.Icc.coe_zero, mul_zero]
      exact projIcc_left _
    simp only [hframe, ite_eq_left h1, h2, hLt0]
  · have h1 : ¬((1 : I) : ℝ) ≤ 1 / 2 := by norm_num
    simp only [hframe, ite_eq_right h1, Set.Icc.coe_one]
    rw [show (2 : ℝ) * 1 - 1 = 1 by norm_num]
    module
  · have h1 := hBh x hx
    change (1 - (s : ℝ)) • b t x + (s : ℝ) • g t x = b t x
    rw [h1.2.1 t, (hbh t x ⟨h1.1, hWU hx.1⟩).1]
    module
  · have h1 := hBh x hx
    by_cases hs : (s : ℝ) ≤ 1 / 2
    · simp only [hframe, ite_eq_left hs]
      exact hLtS _ t x h1.2.2.2
    · simp only [hframe, ite_eq_right hs]
      have h2 : Λ t x = L t x := hLtS 1 t x h1.2.2.2
      rw [h2, ← hLg t x (hW4 hx.1) h1.2.2.1]
      module

theorem exists_cellExtensionFamily (hin : i < n)
    {h b : I → 𝔼 n → 𝔼 n} {L : I → 𝔼 n → 𝔼 n →L[ℝ] 𝔼 n} {g₀ g₁ : 𝔼 n → 𝔼 n} {A U : Set (𝔼 n)}
    (hA : IsOpen A) (hrim : roundRim i n ⊆ A) (hU : IsOpen U) (hcore : roundCore i n ⊆ U)
    (hh : SmoothFamily h A) (hhi : ∀ t, ∀ x ∈ A, Injective (fderiv ℝ (h t) x))
    (hb : ContinuousOn (fun w : I × 𝔼 n => b w.1 w.2) (univ ×ˢ U))
    (hL : ContinuousOn (fun w : I × 𝔼 n => L w.1 w.2) (univ ×ˢ U))
    (hLi : ∀ t, ∀ x ∈ U, Injective (L t x))
    (hbh : ∀ t, ∀ x ∈ A ∩ U, b t x = h t x ∧ L t x = fderiv ℝ (h t) x)
    (hg₀ : ContDiffOn ℝ ∞ g₀ U) (hg₁ : ContDiffOn ℝ ∞ g₁ U)
    (h0 : ∀ x ∈ U, b 0 x = g₀ x ∧ L 0 x = fderiv ℝ g₀ x)
    (h1 : ∀ x ∈ U, b 1 x = g₁ x ∧ L 1 x = fderiv ℝ g₁ x) :
    Nonempty (CellExtensionFamily i n hin.le h b L g₀ g₁ A U) := by
  have hcc : IsCompact (roundCore i n) :=
    (isCompact_closedBall _ _).image (coordinateInclusion i n).continuous
  obtain ⟨δ, hδ, hsub⟩ := hcc.exists_cthickening_subset_open hU hcore
  set U' : Set (𝔼 n) := thickening (δ / 2) (roundCore i n) with hU'
  have hU'U : U' ⊆ U := (thickening_subset_cthickening _ _).trans
    ((cthickening_mono (by linarith) _).trans hsub)
  have hdis : Disjoint (thickening δ (roundCore i n))ᶜ (cthickening (δ / 2) (roundCore i n)) :=
    Set.disjoint_left.2 fun x h2 h3 =>
      h2 (cthickening_subset_thickening' hδ (by linarith) _ h3)
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, 𝔼 n) (n := ⊤)
    isOpen_thickening.isClosed_compl isClosed_cthickening hdis
  have hχs : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  have hext : ∀ g : 𝔼 n → 𝔼 n, ContDiffOn ℝ ∞ g U →
      ∃ g' : 𝔼 n → 𝔼 n, ContDiff ℝ ∞ g' ∧ EqOn g' g U' := by
    intro g hg
    refine ⟨fun x => χ x • g x, contDiff_iff_contDiffAt.2 fun x => ?_, fun x hx => ?_⟩
    · by_cases hx : x ∈ U
      · exact hχs.contDiffAt.smul (hg.contDiffAt (hU.mem_nhds hx))
      · have h2 : x ∈ (thickening δ (roundCore i n))ᶜ := fun h3 =>
          hx (hsub (thickening_subset_cthickening _ _ h3))
        refine (contDiffAt_const (c := (0 : 𝔼 n))).congr_of_eventuallyEq ?_
        filter_upwards [hχ0.filter_mono (nhds_le_nhdsSet h2)] with y hy
        rw [hy, zero_smul]
    · have h2 : χ x = 1 :=
        (hχ1.filter_mono (nhds_le_nhdsSet (thickening_subset_cthickening _ _ hx))).self_of_nhds
      change χ x • g x = g x
      rw [h2, one_smul]
  obtain ⟨g₀', hg₀', he₀⟩ := hext g₀ hg₀
  obtain ⟨g₁', hg₁', he₁⟩ := hext g₁ hg₁
  have hU'o : IsOpen U' := isOpen_thickening
  have hcore' : roundCore i n ⊆ U' := self_subset_thickening (by linarith) _
  have hend : ∀ (g g' : 𝔼 n → 𝔼 n) (e : I), EqOn g' g U' →
      (∀ x ∈ U, b e x = g x ∧ L e x = fderiv ℝ g x) →
      ∀ x ∈ U', b e x = g' x ∧ L e x = fderiv ℝ g' x := by
    intro g g' e heq he x hx
    have h2 : g' =ᶠ[𝓝 x] g := heq.eventuallyEq_of_mem (hU'o.mem_nhds hx)
    rw [heq hx, h2.fderiv_eq]
    exact he x (hU'U hx)
  have hmono : (univ : Set I) ×ˢ U' ⊆ univ ×ˢ U := prod_mono_right hU'U
  obtain ⟨E⟩ : Nonempty (CellExtensionFamily i n hin.le h b L g₀' g₁' A U') := by
    exact exists_cellExtensionFamily_of_contDiff hin hA hrim hU'o hcore' hh hhi
      (hb.mono hmono) (hL.mono hmono) (fun t x hx => hLi t x (hU'U hx))
      (fun t x hx => hbh t x ⟨hx.1, hU'U hx.2⟩) hg₀' hg₁' (hend g₀ g₀' 0 he₀ h0)
      (hend g₁ g₁' 1 he₁ h1)
  exact ⟨⟨E.domain, E.rimDomain, E.toFun, E.base, E.frame, E.isOpen_domain, E.core_subset,
    E.domain_subset.trans hU'U, E.isOpen_rimDomain, E.rim_subset, E.rimDomain_subset,
    E.outer_subset, E.smooth, E.injective_fderiv, E.eqOn, E.eqOn_zero.trans
    (he₀.mono E.domain_subset), E.eqOn_one.trans (he₁.mono E.domain_subset), E.continuousOn_base,
    E.continuousOn_frame, E.injective_frame, E.base_zero, E.base_one, E.frame_zero, E.frame_one,
    E.base_rim, E.frame_rim, E.base_left, E.base_right, E.frame_left, E.frame_right⟩⟩

end Novikov.WallSurgery
