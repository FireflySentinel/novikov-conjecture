module

public import Novikov.WallSurgery.Immersion.Smale.Spaces

@[expose] public section

noncomputable section

open Set Function Metric Topology
open scoped ContDiff

namespace Novikov.WallSurgery.Smale

variable {Z Z' X W V U : Type*} [TopologicalSpace Z] [TopologicalSpace Z']
  [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup U] [NormedSpace ℝ U]

structure SmoothFamily (F : Z → X → V) (s : Set X) : Prop where
  contDiffAt : ∀ z, ∀ x ∈ s, ContDiffAt ℝ ∞ (F z) x
  continuousOn : ∀ m, ContinuousOn (fun q : Z × X => iteratedFDeriv ℝ m (F q.1) q.2) (univ ×ˢ s)

namespace SmoothFamily

variable {F G : Z → X → V} {s t : Set X}

theorem mono (hF : SmoothFamily F s) (h : t ⊆ s) : SmoothFamily F t :=
  ⟨fun z x hx => hF.contDiffAt z x (h hx),
    fun m => (hF.continuousOn m).mono (prod_mono_right h)⟩

theorem reindex (hF : SmoothFamily F s) {φ : Z' → Z} (hφ : Continuous φ) :
    SmoothFamily (fun z => F (φ z)) s :=
  ⟨fun z => hF.contDiffAt (φ z), fun m => (hF.continuousOn m).comp
    (hφ.prodMap continuous_id).continuousOn fun _ hq => ⟨mem_univ _, hq.2⟩⟩

theorem continuousOn_eval (hF : SmoothFamily F s) :
    ContinuousOn (fun q : Z × X => F q.1 q.2) (univ ×ˢ s) := by
  have h := (continuousMultilinearCurryFin0 ℝ X V).continuous.comp_continuousOn (hF.continuousOn 0)
  exact h.congr fun q _ => rfl

theorem comp {G : Z → W → V} {f : Z → X → W} {t : Set W} (hG : SmoothFamily G t)
    (hf : SmoothFamily f s) (hm : ∀ z, MapsTo (f z) s t) :
    SmoothFamily (fun z => G z ∘ f z) s := by
  refine ⟨fun z x hx => (hG.contDiffAt z _ (hm z hx)).comp x (hf.contDiffAt z x hx), fun m => ?_⟩
  rw [continuousOn_iff_continuous_domRestrict]
  have hmem : ∀ q : ↥((univ : Set Z) ×ˢ s), q.1.2 ∈ s := fun q => q.2.2
  have cf : ∀ j, Continuous fun q : ↥((univ : Set Z) ×ˢ s) =>
      iteratedFDeriv ℝ j (f q.1.1) q.1.2 := fun j => (hf.continuousOn j).domRestrict
  have cv : Continuous fun q : ↥((univ : Set Z) ×ˢ s) => (q.1.1, f q.1.1 q.1.2) :=
    (continuous_fst.comp continuous_subtype_val).prodMk hf.continuousOn_eval.domRestrict
  refine continuous_iteratedFDeriv_comp (G := fun q : ↥((univ : Set Z) ×ˢ s) => G q.1.1)
    (f := fun q => f q.1.1) (x := fun q => q.1.2) (fun q => hG.contDiffAt _ _ (hm _ (hmem q)))
    (fun q => hf.contDiffAt _ _ (hmem q)) (fun j => ?_) cf m
  exact (hG.continuousOn j).comp_continuous cv fun q => ⟨mem_univ _, hm _ (hmem q)⟩

theorem of_contDiffAt {φ : X → V} (hφ : ∀ x ∈ s, ContDiffAt ℝ ∞ φ x) :
    SmoothFamily (fun _ : Z => φ) s := by
  refine ⟨fun _ => hφ, fun m q hq => ?_⟩
  have h : ContinuousAt (iteratedFDeriv ℝ m φ) q.2 :=
    ((hφ q.2 hq.2).iteratedFDeriv_right (m := 0) (i := m) (mod_cast le_top)).continuousAt
  exact (h.comp_of_eq continuous_snd.continuousAt rfl).continuousWithinAt

theorem of_contDiff {φ : X → V} (hφ : ContDiff ℝ ∞ φ) : SmoothFamily (fun _ : Z => φ) s :=
  of_contDiffAt fun _ _ => hφ.contDiffAt

theorem param {c : Z → V} (hc : Continuous c) : SmoothFamily (fun z (_ : X) => c z) s := by
  refine ⟨fun _ _ _ => contDiffAt_const, fun m => ?_⟩
  rcases m with _ | m
  · have h : (fun q : Z × X => iteratedFDeriv ℝ 0 (fun _ : X => c q.1) q.2) =
        fun q => (continuousMultilinearCurryFin0 ℝ X V).symm (c q.1) := rfl
    rw [h]
    exact ((continuousMultilinearCurryFin0 ℝ X V).symm.continuous.comp
      (hc.comp continuous_fst)).continuousOn
  · have h : (fun q : Z × X => iteratedFDeriv ℝ (m + 1) (fun _ : X => c q.1) q.2) = fun _ => 0 := by
      funext q
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
      rfl
    rw [h]
    exact continuousOn_const

theorem prodMk {G : Z → X → W} (hF : SmoothFamily F s) (hG : SmoothFamily G s) :
    SmoothFamily (fun z x => (F z x, G z x)) s := by
  refine ⟨fun z x hx => (hF.contDiffAt z x hx).prodMk (hG.contDiffAt z x hx), fun m => ?_⟩
  refine ((ContinuousMultilinearMap.prodL ℝ (fun _ : Fin m => X) V W).continuous.comp_continuousOn
    ((hF.continuousOn m).prodMk (hG.continuousOn m))).congr fun q hq => ?_
  exact iteratedFDeriv_prodMk (hF.contDiffAt _ _ hq.2) (hG.contDiffAt _ _ hq.2) (mod_cast le_top)

theorem map (hF : SmoothFamily F s) {φ : V → W} {t : Set V}
    (hφ : ∀ y ∈ t, ContDiffAt ℝ ∞ φ y) (hm : ∀ z, MapsTo (F z) s t) :
    SmoothFamily (fun z x => φ (F z x)) s :=
  comp (of_contDiffAt hφ) hF hm

theorem map₂ {G : Z → X → W} (hF : SmoothFamily F s) (hG : SmoothFamily G s) {φ : V × W → U}
    (hφ : ContDiff ℝ ∞ φ) : SmoothFamily (fun z x => φ (F z x, G z x)) s :=
  (hF.prodMk hG).map (t := univ) (fun _ _ => hφ.contDiffAt) fun _ => mapsTo_univ _ _

theorem add (hF : SmoothFamily F s) (hG : SmoothFamily G s) :
    SmoothFamily (fun z x => F z x + G z x) s :=
  hF.map₂ hG (φ := fun q => q.1 + q.2) (contDiff_fst.add contDiff_snd)

theorem sub (hF : SmoothFamily F s) (hG : SmoothFamily G s) :
    SmoothFamily (fun z x => F z x - G z x) s :=
  hF.map₂ hG (φ := fun q => q.1 - q.2) (contDiff_fst.sub contDiff_snd)

theorem smul {c : Z → X → ℝ} (hc : SmoothFamily c s) (hF : SmoothFamily F s) :
    SmoothFamily (fun z x => c z x • F z x) s :=
  hc.map₂ hF (φ := fun q => q.1 • q.2) (contDiff_fst.smul contDiff_snd)

theorem mul {c d : Z → X → ℝ} (hc : SmoothFamily c s) (hd : SmoothFamily d s) :
    SmoothFamily (fun z x => c z x * d z x) s :=
  hc.smul hd

theorem inv {c : Z → X → ℝ} (hc : SmoothFamily c s) (h : ∀ z, ∀ x ∈ s, c z x ≠ 0) :
    SmoothFamily (fun z x => (c z x)⁻¹) s :=
  hc.map (t := {0}ᶜ) (fun _ hy => contDiffAt_inv ℝ hy) fun z x hx => h z x hx

theorem clm_apply {L : Z → X → V →L[ℝ] W} (hL : SmoothFamily L s) (hF : SmoothFamily F s) :
    SmoothFamily (fun z x => L z x (F z x)) s :=
  hL.map₂ hF (φ := fun q => q.1 q.2) (contDiff_fst.clm_apply contDiff_snd)

theorem norm {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {F : Z → X → V}
    (hF : SmoothFamily F s) (h : ∀ z, ∀ x ∈ s, F z x ≠ 0) :
    SmoothFamily (fun z x => ‖F z x‖) s :=
  hF.map (t := {0}ᶜ) (fun _ hy => contDiffAt_norm ℝ hy) fun z x hx => h z x hx

theorem fderiv (hF : SmoothFamily F s) : SmoothFamily (fun z => _root_.fderiv ℝ (F z)) s := by
  refine ⟨fun z x hx => (hF.contDiffAt z x hx).fderiv_right (mod_cast le_rfl), fun m => ?_⟩
  refine ((continuousMultilinearCurryRightEquiv' ℝ m X V).continuous.comp_continuousOn
    (hF.continuousOn (m + 1))).congr fun q _ => ?_
  simp only [comp_apply]
  rw [iteratedFDeriv_succ_eq_comp_right]
  exact (LinearIsometryEquiv.apply_symm_apply _ _).symm

theorem congr (hF : SmoothFamily F s)
    (h : ∀ z, ∀ x ∈ s, G z =ᶠ[𝓝 x] F z) : SmoothFamily G s := by
  refine ⟨fun z x hx => (hF.contDiffAt z x hx).congr_of_eventuallyEq (h z x hx), fun m => ?_⟩
  exact (hF.continuousOn m).congr fun q hq => ((h q.1 q.2 hq.2).iteratedFDeriv ℝ m).eq_of_nhds

theorem union (hF : SmoothFamily F s) (hG : SmoothFamily F t) (hs : IsClosed s)
    (ht : IsClosed t) : SmoothFamily F (s ∪ t) := by
  refine ⟨fun z x hx => hx.elim (hF.contDiffAt z x) (hG.contDiffAt z x), fun m => ?_⟩
  rw [prod_union]
  exact (hF.continuousOn m).union_of_isClosed (hG.continuousOn m) (isClosed_univ.prod hs)
    (isClosed_univ.prod ht)

theorem ite_le (hF : SmoothFamily F s) (hG : SmoothFamily G s) {φ : Z → ℝ}
    (hφ : Continuous φ) {a : ℝ} (h : ∀ z, φ z = a → ∀ x ∈ s, F z =ᶠ[𝓝 x] G z) :
    SmoothFamily (fun z => if φ z ≤ a then F z else G z) s := by
  refine ⟨fun z x hx => ?_, fun m => ?_⟩
  · split_ifs
    exacts [hF.contDiffAt z x hx, hG.contDiffAt z x hx]
  · rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun q : ↥((univ : Set Z) ×ˢ s) =>
        if φ q.1.1 ≤ a then iteratedFDeriv ℝ m (F q.1.1) q.1.2
          else iteratedFDeriv ℝ m (G q.1.1) q.1.2 :=
      Continuous.if_le (hF.continuousOn m).domRestrict (hG.continuousOn m).domRestrict
        (hφ.comp (continuous_fst.comp continuous_subtype_val)) continuous_const
        fun q hq => ((h q.1.1 hq q.1.2 q.2.2).iteratedFDeriv ℝ m).eq_of_nhds
    refine hc.congr fun q => ?_
    change _ = iteratedFDeriv ℝ m (if φ q.1.1 ≤ a then F q.1.1 else G q.1.1) q.1.2
    split_ifs <;> rfl

theorem of_cover {A B : Set Z} (hA : IsClosed A) (hB : IsClosed B) (h : ∀ z, z ∈ A ∨ z ∈ B)
    (h1 : SmoothFamily (fun z : A => F z) s) (h2 : SmoothFamily (fun z : B => F z) s)
    (hs : IsClosed s) : SmoothFamily F s := by
  refine ⟨fun z x hx => ?_, fun m => ?_⟩
  · rcases h z with hz | hz
    exacts [h1.contDiffAt ⟨z, hz⟩ x hx, h2.contDiffAt ⟨z, hz⟩ x hx]
  have key : ∀ C : Set Z, SmoothFamily (fun z : C => F z) s →
      ContinuousOn (fun q : Z × X => iteratedFDeriv ℝ m (F q.1) q.2) (C ×ˢ s) := by
    intro C hC
    rw [continuousOn_iff_continuous_domRestrict]
    have hm : Continuous fun q : ↥(C ×ˢ s) => ((⟨q.1.1, q.2.1⟩ : C), q.1.2) :=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
        (continuous_snd.comp continuous_subtype_val)
    exact (hC.continuousOn m).comp_continuous hm fun q => ⟨mem_univ _, q.2.2⟩
  refine ((key A h1).union_of_isClosed (key B h2) (hA.prod hs) (hB.prod hs)).mono fun q hq => ?_
  rcases h q.1 with hz | hz
  exacts [Or.inl ⟨hz, hq.2⟩, Or.inr ⟨hz, hq.2⟩]

end SmoothFamily

variable {k n : ℕ}

theorem uniqueDiffOn_disk : UniqueDiffOn ℝ (closedBall (0 : 𝔼 k) 1) :=
  uniqueDiffOn_convex (convex_closedBall 0 1)
    ⟨0, ball_subset_interior_closedBall (mem_ball_self one_pos)⟩

theorem iteratedFDeriv_eqOn_disk {F G : 𝔼 k → 𝔼 n} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G)
    (h : EqOn F G (closedBall 0 1)) (m : ℕ) :
    EqOn (iteratedFDeriv ℝ m F) (iteratedFDeriv ℝ m G) (closedBall 0 1) := by
  intro x hx
  rw [← iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_disk
      (hF.contDiffAt.of_le (mod_cast le_top)) hx,
    ← iteratedFDerivWithin_eq_iteratedFDeriv uniqueDiffOn_disk
      (hG.contDiffAt.of_le (mod_cast le_top)) hx]
  exact iteratedFDerivWithin_congr h hx m

theorem smoothFamily_ext {g : Z → DiskImm k n} (hg : Continuous g) :
    SmoothFamily (fun z => (g z).ext) (closedBall (0 : 𝔼 k) 1) := by
  refine ⟨fun z x _ => (g z).contDiff_ext.contDiffAt, fun m => ?_⟩
  rw [continuousOn_iff_continuous_domRestrict]
  have h : Continuous fun q : ↥((univ : Set Z) ×ˢ closedBall (0 : 𝔼 k) 1) =>
      (g q.1.1, (⟨q.1.2, q.2.2⟩ : Disk k)) :=
    (hg.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
  exact (DiskImm.continuous_jet_eval m).comp h

theorem continuous_diskImm {g : Z → DiskImm k n} {F : Z → 𝔼 k → 𝔼 n}
    (hF : SmoothFamily F (closedBall (0 : 𝔼 k) 1)) (hs : ∀ z, ContDiff ℝ ∞ (F z))
    (he : ∀ z, ∀ x : Disk k, F z x = g z x) : Continuous g := by
  refine continuous_induced_rng.2 (continuous_pi fun m => ?_)
  refine ContinuousMap.continuous_of_continuous_uncurry (fun z => (g z).jet m) ?_
  have h : Continuous fun q : Z × Disk k => iteratedFDeriv ℝ m (F q.1) q.2 :=
    (hF.continuousOn m).comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      fun q => ⟨mem_univ _, q.2.2⟩
  refine h.congr fun q => ?_
  refine iteratedFDeriv_eqOn_disk (hs q.1) (g q.1).contDiff_ext (fun x hx => ?_) m q.2.2
  exact (he q.1 ⟨x, hx⟩).trans ((g q.1).ext_apply ⟨x, hx⟩).symm

theorem DiskImm.deriv_eq_fderiv (h : DiskImm k n) {F : 𝔼 k → 𝔼 n} (hF : ContDiff ℝ ∞ F)
    (he : ∀ x : Disk k, F x = h x) (x : Disk k) : h.deriv x = _root_.fderiv ℝ F x := by
  have h1 := iteratedFDeriv_eqOn_disk h.contDiff_ext hF
    (fun y hy => (h.ext_apply ⟨y, hy⟩).trans (he ⟨y, hy⟩).symm) 1 x.2
  ext1 v
  have h2 := DFunLike.congr_fun h1 (fun _ => v)
  rw [iteratedFDeriv_one_apply, iteratedFDeriv_one_apply] at h2
  exact h2

theorem DiskImm.eq_of_apply {h h' : DiskImm k n} (he : ∀ x : Disk k, h x = h' x) : h = h' := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨f', hf'⟩ := h'
  obtain rfl : f = f' := funext he
  rfl

theorem BoundaryData.eq_of_eq {b b' : BoundaryData k n} (hg : b.g = b'.g) (hg' : b.g' = b'.g') :
    b = b' := by
  cases b
  cases b'
  subst hg hg'
  rfl

theorem radial_retraction (g : Sphere k → 𝔼 n) {x : 𝔼 k} (hx : x ≠ 0) :
    radial g (retraction x) = radial g x := by
  have h : retraction x ∈ sphere (0 : 𝔼 k) 1 := mem_sphere_zero_iff_norm.2 (norm_retraction hx)
  change extend Subtype.val g 0 (retraction (retraction x)) = extend Subtype.val g 0 (retraction x)
  rw [retraction_of_mem h]

theorem smoothFamily_retraction : SmoothFamily (fun _ : Z => (retraction : 𝔼 k → 𝔼 k)) {0}ᶜ :=
  SmoothFamily.of_contDiffAt fun _ hx => contDiffAt_retraction hx

theorem smoothFamily_radial {g : Z → Sphere k → 𝔼 n}
    (hg : ∀ z, ContDiffOn ℝ ∞ (radial (g z)) {0}ᶜ)
    (hc : ∀ m, Continuous fun q : Z × Sphere k => iteratedFDeriv ℝ m (radial (g q.1)) q.2) :
    SmoothFamily (fun z => radial (g z)) ({0}ᶜ : Set (𝔼 k)) := by
  have hsphere : SmoothFamily (fun z => radial (g z)) (sphere (0 : 𝔼 k) 1) := by
    refine ⟨fun z x hx => (hg z).contDiffAt (isOpen_compl_singleton.mem_nhds
      (Sphere.ne_zero ⟨x, hx⟩)), fun m => ?_⟩
    rw [continuousOn_iff_continuous_domRestrict]
    have h : Continuous fun q : ↥((univ : Set Z) ×ˢ sphere (0 : 𝔼 k) 1) =>
        (q.1.1, (⟨q.1.2, q.2.2⟩ : Sphere k)) :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk _)
    exact (hc m).comp h
  refine (hsphere.comp smoothFamily_retraction fun _ x hx =>
    mem_sphere_zero_iff_norm.2 (norm_retraction hx)).congr fun z x hx => ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
  exact (radial_retraction (g z) hy).symm

theorem smoothFamily_boundary {H : Z → BoundaryData k n} (hH : Continuous H) :
    SmoothFamily (fun z => radial (H z).g) ({0}ᶜ : Set (𝔼 k)) ∧
      SmoothFamily (fun z => radial (H z).g') ({0}ᶜ : Set (𝔼 k)) := by
  have h := continuous_induced_dom.comp hH
  refine ⟨smoothFamily_radial (fun z => (H z).contDiffOn_g) fun m => ?_,
    smoothFamily_radial (fun z => (H z).contDiffOn_g') fun m => ?_⟩
  · exact (((continuous_apply m).comp (continuous_fst.comp h)).comp continuous_fst).eval
      continuous_snd
  · exact (((continuous_apply m).comp (continuous_snd.comp h)).comp continuous_fst).eval
      continuous_snd

end Novikov.WallSurgery.Smale
