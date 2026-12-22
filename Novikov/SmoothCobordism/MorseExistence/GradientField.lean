module

public import Novikov.SmoothCobordism.MorseExistence.Existence
public import OAI.DifferentialTopology.MorseLemma
public import OAI.DifferentialTopology.Handles.QuadraticForm

@[expose] public section

noncomputable section

open Set Function Filter Topology Module Bundle Metric TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.MorseExistence

universe u

theorem exists_quadratic_coordinates {n : ℕ} {g : (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) → ℝ}
    (hg : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ g y) (hd : fderiv ℝ g 0 = 0)
    (hdd : Injective (fderiv ℝ (fderiv ℝ g) 0)) :
    ∃ (a b : ℕ) (q s : _), q 0 = (0 : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) ∧
      s 0 = 0 ∧ (∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ q y) ∧ (∀ᶠ w in 𝓝 0, ContDiffAt ℝ ∞ s w) ∧
      (∀ᶠ y in 𝓝 0, s (q y) = y) ∧ (∀ᶠ w in 𝓝 0, q (s w) = w) ∧
      (∀ᶠ y in 𝓝 0, g y = g 0 + (‖(q y).2‖ ^ 2 - ‖(q y).1‖ ^ 2)) ∧ a + b = n + 2 := by
  open OAI OAI.DifferentialTopology OAI.GeometricTopology.SmoothEmbedding in
  have hdg : differential g = fderiv ℝ g := funext (differential_eq_fderiv g)
  have hsm : OAI.DifferentialTopology.SmoothAt g 0 := OAI.DifferentialTopology.smoothAt_iff.mpr hg
  have h0 : OAI.DifferentialTopology.differential g 0 = 0 :=
    (OAI.DifferentialTopology.differential_eq_fderiv g 0).trans hd
  have hsm' : OAI.DifferentialTopology.SmoothAt (fderiv ℝ g) 0 := by
    rw [← hdg]
    exact hsm.differential_smooth
  have hbij : Bijective (fderiv ℝ (fderiv ℝ g) 0) := by
    refine ⟨hdd, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (fderiv ℝ g) 0).toLinearMap) ?_).mp hdd⟩
    rw [← (LinearMap.toContinuousLinearMap (𝕜 := ℝ)
      (E := (Fin (n + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) (F' := ℝ)).finrank_eq]
    exact (Module.finrank_linearMap_self ℝ ℝ _).symm
  have hloc : OAI.DifferentialTopology.LocalDiffeoAt
      (OAI.DifferentialTopology.differential g) 0 := by
    rw [hdg]
    refine OAI.DifferentialTopology.LocalDiffeoAt.of_iso hsm' ?_
    rw [OAI.DifferentialTopology.differential_eq_fderiv]
    exact OAI.DifferentialTopology.make_iso hbij
  obtain ⟨H, p, hH, hsymm, hp, hp0, heq⟩ := hsm.morse_lemma h0 hloc
  obtain ⟨a, b, v, hv⟩ := OAI.DifferentialTopology.Handles.normalize_quadratic_form hH hsymm
  set q := v ∘ p with hq
  have hqd : OAI.DifferentialTopology.LocalDiffeoAt q 0 :=
    hp.join (OAI.DifferentialTopology.LocalDiffeoAt.lin v _)
  have hq0 : q 0 = 0 := by simp [hq, hp0]
  obtain ⟨s, hs⟩ := hqd.inverseGerms
  have hs0 : s 0 = 0 := by
    rw [← hq0]
    exact hs.toLeftInverseGerm.leftInverse_apply
  have hdim : a + b = n + 2 := by
    have := v.toLinearEquiv.finrank_eq
    simp only [finrank_prod, finrank_pi, finrank_euclideanSpace_fin, Fintype.card_fin] at this
    omega
  refine ⟨a, b, q, s, hq0, hs0,
    OAI.DifferentialTopology.smoothAt_iff.mp hqd.smoothAt, ?_, hs.leftInverseNear, ?_, ?_, hdim⟩
  · have h := hs.inverseSmoothAt
    rw [hq0] at h
    exact OAI.DifferentialTopology.smoothAt_iff.mp h
  · have h := hs.rightInverseNear
    rw [hq0] at h
    exact h
  · filter_upwards [heq] with y hy
    rw [hy, hv]
    rfl

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

theorem exists_morseParametrization (f : c.MorseFunction) {p : c.total}
    (hp : IsCriticalPoint (cobordismModel (k + 1)) f p) :
    ∃ (a b : ℕ) (D : Set (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))) (N : Set c.total)
      (H : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → c.total)
      (G : c.total → EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)),
      a + b = k + 2 ∧ IsOpen D ∧ 0 ∈ D ∧ IsOpen N ∧ H 0 = p ∧
      (∀ w ∈ D, H w ∈ N ∧ G (H w) = w) ∧ (∀ x ∈ N, G x ∈ D ∧ H (G x) = x) ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))
        (cobordismModel (k + 1)) ∞ H D ∧
      ContMDiffOn (cobordismModel (k + 1))
        𝓘(ℝ, EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) ∞ G N ∧
      (∀ w ∈ D, f (H w) = f p - ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) ∧
      ∀ x ∈ N, (cobordismModel (k + 1)).IsInteriorPoint x := by
  set I := cobordismModel (k + 1) with hI
  have hint : I.IsInteriorPoint p := f.isInteriorPoint_of_isCriticalPoint p hp
  set e := chartAt (ModelProd (ManifoldHalfSpace (k + 1)) (EuclideanHalfSpace 1)) p with he
  have hem : e ∈ IsManifold.maximalAtlas I ∞ c.total := IsManifold.chart_mem_maximalAtlas p
  have hps : p ∈ e.source := mem_chart_source _ p
  set z0 := e.extend I p with hz0
  have hz0i : z0 ∈ interior (range I) := (isInteriorPoint_iff_of_maximalAtlas hem hps).mp hint
  set Φ := (e.extend I).symm with hΦ
  set g : Model k → ℝ := fun y => f (Φ (z0 + y)) with hg
  have hfz : ContDiffAt ℝ ∞ (f ∘ Φ) z0 :=
    contDiffAt_comp_extend_symm hem hps hz0i f.contMDiff
  have htr : Tendsto (fun y : Model k => z0 + y) (𝓝 0) (𝓝 z0) := by
    have : Continuous fun y : Model k => z0 + y := by fun_prop
    exact this.tendsto' 0 z0 (add_zero _)
  have hgs : ∀ᶠ y in 𝓝 0, ContDiffAt ℝ ∞ g y := by
    have h2 : ∀ᶠ z in 𝓝 z0, z ∈ (e.extend I).target ∧ z ∈ interior (range I) := by
      refine Filter.Eventually.and ?_ (isOpen_interior.mem_nhds hz0i)
      have h := e.extend_target_mem_nhdsWithin (I := I) hps
      rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hz0i)] at h
    filter_upwards [htr.eventually h2] with y hy
    have h3 : Φ (z0 + y) ∈ e.source := by
      rw [← e.extend_source (I := I)]
      exact (e.extend I).map_target hy.1
    have h4 : e.extend I (Φ (z0 + y)) = z0 + y := (e.extend I).right_inv hy.1
    have h5 := contDiffAt_comp_extend_symm hem h3 (h4.symm ▸ hy.2) f.contMDiff
    rw [h4] at h5
    exact h5.comp y (contDiffAt_const.add contDiffAt_id)
  have hD : fderiv ℝ g = fun y => fderiv ℝ (f ∘ Φ) (z0 + y) :=
    funext fun y => fderiv_comp_add_left (f := f ∘ Φ) z0
  have hgood : Good (f ∘ Φ) z0 := (chart_good_iff hint f.contMDiff).mpr fun h => f.isNondegenerate p h
  have hfd : fderiv ℝ (f ∘ Φ) z0 = 0 := (isCriticalPoint_iff_fderiv hint f.contMDiff).mp hp
  have hd0 : fderiv ℝ g 0 = 0 := by
    rw [hD]
    simpa using hfd
  have hdd : Injective (fderiv ℝ (fderiv ℝ g) 0) := by
    rw [hD, fderiv_comp_add_left (f := fderiv ℝ (f ∘ Φ)) z0, add_zero]
    exact hgood hfd
  obtain ⟨a, b, q, s, hq0, hs0, hqs, hss, hsq, hqsw, hval, hdim⟩ :=
    exists_quadratic_coordinates hgs hd0 hdd
  have htarget : ∀ᶠ y in 𝓝 (0 : Model k), z0 + y ∈ (e.extend I).target ∧
      z0 + y ∈ interior (range I) := by
    refine htr.eventually (Filter.Eventually.and ?_ (isOpen_interior.mem_nhds hz0i))
    have h := e.extend_target_mem_nhdsWithin (I := I) hps
    rwa [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hz0i)] at h
  obtain ⟨O, hO, hOo, hO0⟩ := _root_.eventually_nhds_iff.mp
    (htarget.and (hqs.and (hsq.and hval)))
  have hst : Tendsto s (𝓝 0) (𝓝 0) := by
    have h := hss.self_of_nhds.continuousAt.tendsto
    rwa [hs0] at h
  obtain ⟨D, hDsub, hDo, hD0⟩ := _root_.eventually_nhds_iff.mp
    (hss.and (hqsw.and (hst.eventually (hOo.mem_nhds hO0))))
  have hqc : ContinuousOn q O := fun y hy => (hO y hy).2.1.continuousAt.continuousWithinAt
  set N : Set c.total := (e.source ∩ e.extend I ⁻¹' interior (range I)) ∩
    (fun x => e.extend I x - z0) ⁻¹' (O ∩ q ⁻¹' D) with hN
  set H := fun w => Φ (z0 + s w) with hH
  set G := fun x => q (e.extend I x - z0) with hG
  have hsO : ∀ w ∈ D, s w ∈ O := fun w hw => (hDsub w hw).2.2
  have hright : ∀ w ∈ D, e.extend I (H w) = z0 + s w := fun w hw =>
    (e.extend I).right_inv (hO _ (hsO w hw)).1.1
  have hsrc : ∀ w ∈ D, H w ∈ e.source := fun w hw => by
    rw [← e.extend_source (I := I)]
    exact (e.extend I).map_target (hO _ (hsO w hw)).1.1
  have hDN : ∀ w ∈ D, H w ∈ N ∧ G (H w) = w := by
    intro w hw
    have h1 : e.extend I (H w) - z0 = s w := by rw [hright w hw, add_sub_cancel_left]
    have h2 : q (s w) = w := (hDsub w hw).2.1
    refine ⟨⟨⟨hsrc w hw, ?_⟩, ?_⟩, ?_⟩
    · rw [mem_preimage, hright w hw]
      exact (hO _ (hsO w hw)).1.2
    · rw [mem_preimage, h1]
      exact ⟨hsO w hw, by rw [mem_preimage, h2]; exact hw⟩
    · change q (e.extend I (H w) - z0) = w
      rw [h1, h2]
  have hND : ∀ x ∈ N, G x ∈ D ∧ H (G x) = x := by
    intro x hx
    refine ⟨hx.2.2, ?_⟩
    change Φ (z0 + s (q (e.extend I x - z0))) = x
    rw [(hO _ hx.2.1).2.2.1, add_sub_cancel]
    exact (e.extend I).left_inv (by rw [e.extend_source]; exact hx.1.1)
  have hNo : IsOpen N := by
    have h1 : IsOpen (e.source ∩ e.extend I ⁻¹' interior (range I)) :=
      ((e.continuousOn_extend (I := I)).mono (by rw [e.extend_source])).isOpen_inter_preimage
        e.open_source isOpen_interior
    have h2 : ContinuousOn (fun x => e.extend I x - z0)
        (e.source ∩ e.extend I ⁻¹' interior (range I)) :=
      ((e.continuousOn_extend (I := I)).mono (by rw [e.extend_source]; exact inter_subset_left)).sub
        continuousOn_const
    exact h2.isOpen_inter_preimage h1 (hqc.isOpen_inter_preimage hOo hDo)
  have hH0 : H 0 = p := by
    change Φ (z0 + s 0) = p
    rw [hs0, add_zero]
    exact (e.extend I).left_inv (by rwa [e.extend_source])
  have h0D : (0 : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) ∈ D := hD0
  refine ⟨a, b, D, N, H, G, hdim, hDo, h0D, hNo, hH0, hDN, hND, ?_, ?_, ?_,
    fun x hx => (isInteriorPoint_iff_of_maximalAtlas hem hx.1.1).mpr hx.1.2⟩
  · have h1 : ContMDiffOn 𝓘(ℝ, Model k) I ∞ Φ (e.extend I).target := by
      rw [e.extend_target']
      exact contMDiffOn_extend_symm hem
    have h2 : ContDiffOn ℝ ∞ (fun w => z0 + s w) D := fun w hw =>
      (contDiffAt_const.add (hDsub w hw).1).contDiffWithinAt
    exact h1.comp h2.contMDiffOn fun w hw => (hO _ (hsO w hw)).1.1
  · have h1 : ContMDiffOn I 𝓘(ℝ, Model k) ∞ (fun x => e.extend I x - z0) N := by
      have h2 : ContDiff ℝ ∞ fun z : Model k => z - z0 := by fun_prop
      exact h2.contMDiff.comp_contMDiffOn ((e.contMDiffOn_extend hem).mono fun x hx => hx.1.1)
    have h3 : ContDiffOn ℝ ∞ q O := fun y hy => (hO y hy).2.1.contDiffWithinAt
    exact h3.contMDiffOn.comp h1 fun x hx => hx.2.1
  · intro w hw
    have h1 := (hO _ (hsO w hw)).2.2.2
    rw [(hDsub w hw).2.1] at h1
    change g (s w) = _
    rw [h1]
    have h2 : g 0 = f p := by
      change f (Φ (z0 + 0)) = f p
      rw [add_zero, (e.extend I).left_inv (by rwa [e.extend_source])]
    rw [h2]
    ring

theorem exists_field_of_map {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : E → c.total} {G : c.total → E} {D : Set E} {N : Set c.total} {F : E → E}
    (hD : IsOpen D) (hGH : ∀ x ∈ N, G x ∈ D ∧ H (G x) = x)
    (hH : ContMDiffOn 𝓘(ℝ, E) (cobordismModel (k + 1)) ∞ H D)
    (hG : ContMDiffOn (cobordismModel (k + 1)) 𝓘(ℝ, E) ∞ G N) (hF : ContDiff ℝ ∞ F) :
    ∃ X : (x : c.total) → TangentSpace (cobordismModel (k + 1)) x,
      ContMDiffOn (cobordismModel (k + 1)) (cobordismModel (k + 1)).tangent ∞
        (fun x => (⟨x, X x⟩ : TangentBundle (cobordismModel (k + 1)) c.total)) N ∧
      ∀ x ∈ N, X x = mfderivWithin 𝓘(ℝ, E) (cobordismModel (k + 1)) H D (G x) (F (G x)) := by
  set I := cobordismModel (k + 1) with hI
  refine ⟨fun x => mfderivWithin 𝓘(ℝ, E) I H D (G x) (F (G x)), ?_, fun _ _ => rfl⟩
  have hT := hH.contMDiffOn_tangentMapWithin (m := ∞) (by simp) hD.uniqueMDiffOn
  have h1 : ContMDiffOn I 𝓘(ℝ, E).tangent ∞
      (fun x => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm (G x, F (G x))) N := by
    have h2 : ContMDiffOn I (𝓘(ℝ, E).prod 𝓘(ℝ, E)) ∞ (fun x => (G x, F (G x))) N :=
      hG.prodMk (hF.contMDiff.comp_contMDiffOn hG)
    rw [chartedSpaceSelf_prod] at h2
    exact (contMDiff_tangentBundleModelSpaceHomeomorph_symm (n := ∞)
      (I := 𝓘(ℝ, E))).comp_contMDiffOn h2
  refine (hT.comp h1 fun x hx => (hGH x hx).1).congr fun x hx => ?_
  exact TotalSpace.ext (hGH x hx).2.symm (by
    change HEq (mfderivWithin 𝓘(ℝ, E) I H D (G x) (F (G x)))
      (mfderivWithin 𝓘(ℝ, E) I H D (G x) (F (G x)))
    rfl)

theorem exists_criticalModel (f : c.MorseFunction) {p : c.total}
    (hp : IsCriticalPoint (cobordismModel (k + 1)) f p) :
    ∃ (a b : ℕ) (D : Set (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))) (N : Set c.total)
      (H : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → c.total)
      (X : (x : c.total) → TangentSpace (cobordismModel (k + 1)) x),
      a + b = k + 2 ∧ IsOpen D ∧ 0 ∈ D ∧ IsOpen N ∧ p ∈ N ∧ H 0 = p ∧
      (∀ w ∈ D, H w ∈ N) ∧ InjOn H D ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))
        (cobordismModel (k + 1)) ∞ H D ∧
      (∃ G : c.total → EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b),
        (∀ x ∈ N, G x ∈ D ∧ H (G x) = x) ∧ (∀ w ∈ D, G (H w) = w) ∧
        ContMDiffOn (cobordismModel (k + 1))
          𝓘(ℝ, EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) ∞ G N) ∧
      (∀ w ∈ D, f (H w) = f p - ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2) ∧
      ContMDiffOn (cobordismModel (k + 1)) (cobordismModel (k + 1)).tangent ∞
        (fun x => (⟨x, X x⟩ : TangentBundle (cobordismModel (k + 1)) c.total)) N ∧
      (∀ w ∈ D, X (H w) =
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))
          (cobordismModel (k + 1)) H w (-w.1, w.2)) ∧
      (∀ x ∈ N, x ≠ p →
        (0 : ℝ) < mfderiv (cobordismModel (k + 1)) 𝓘(ℝ) f x (X x)) ∧
      ∀ x ∈ N, (cobordismModel (k + 1)).IsInteriorPoint x := by
  set I := cobordismModel (k + 1) with hI
  obtain ⟨a, b, D, N, H, G, hdim, hDo, h0D, hNo, hH0, hDN, hND, hH, hG, hval, hint⟩ :=
    exists_morseParametrization f hp
  set F : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) →
      EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) := fun w => (-w.1, w.2) with hF
  have hFs : ContDiff ℝ ∞ F := contDiff_fst.neg.prodMk contDiff_snd
  obtain ⟨X, hX, hXeq⟩ := exists_field_of_map hDo hND hH hG hFs
  have hXH : ∀ w ∈ D, X (H w) = mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin a) ×
      EuclideanSpace ℝ (Fin b)) I H w (-w.1, w.2) := by
    intro w hw
    have h := hXeq (H w) (hDN w hw).1
    rw [(hDN w hw).2, mfderivWithin_of_isOpen hDo hw] at h
    exact h
  have hpN : p ∈ N := hH0 ▸ (hDN 0 h0D).1
  refine ⟨a, b, D, N, H, X, hdim, hDo, h0D, hNo, hpN, hH0, fun w hw => (hDN w hw).1, ?_, hH,
    ⟨G, hND, fun w hw => (hDN w hw).2, hG⟩, hval, hX, hXH, ?_, hint⟩
  · intro w hw w' hw' h
    rw [← (hDN w hw).2, ← (hDN w' hw').2, h]
  · intro x hx hxp
    obtain ⟨hw, hHw⟩ := hND x hx
    set w := G x with hwx
    have hw0 : w ≠ 0 := fun h => hxp (by rw [← hHw, h, hH0])
    have hHd : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) I
        H w := ((hH w hw).contMDiffAt (hDo.mem_nhds hw)).mdifferentiableAt (by simp)
    have hfd : MDifferentiableAt I 𝓘(ℝ) f (H w) := f.contMDiff.mdifferentiable (by simp) _
    have h1 := mfderiv_comp_apply w (I'' := 𝓘(ℝ)) (g := f) hfd hHd (-w.1, w.2)
    have h2 : (f ∘ H) =ᶠ[𝓝 w] fun v => f p - ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2 := by
      filter_upwards [hDo.mem_nhds hw] with v hv using hval v hv
    have h3 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) =>
        f p - ‖v.1‖ ^ 2 + ‖v.2‖ ^ 2)
        (-((2 • innerSL ℝ w.1).comp
            (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin a)) (EuclideanSpace ℝ (Fin b)))) +
          (2 • innerSL ℝ w.2).comp
            (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin a)) (EuclideanSpace ℝ (Fin b)))) w := by
      have h4 := (hasFDerivAt_fst (𝕜 := ℝ) (p := w)).norm_sq
      have h5 := (hasFDerivAt_snd (𝕜 := ℝ) (p := w)).norm_sq
      exact ((h4.const_sub (f p)).add h5).congr_fderiv (by ext <;> simp)
    have h6 : (show ℝ from mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))
        𝓘(ℝ) (f ∘ H) w (-w.1, w.2)) = 2 * ‖w.1‖ ^ 2 + 2 * ‖w.2‖ ^ 2 := by
      rw [h2.mfderiv_eq, mfderiv_eq_fderiv, h3.fderiv]
      change -((2 : ℕ) • innerSL ℝ w.1 (-w.1)) + (2 : ℕ) • innerSL ℝ w.2 w.2 = _
      simp only [innerSL_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq, smul_neg,
        neg_neg, nsmul_eq_mul, Nat.cast_ofNat]
    have h7 : 0 < 2 * ‖w.1‖ ^ 2 + 2 * ‖w.2‖ ^ 2 := by
      rcases eq_or_ne w.1 0 with h | h
      · have : w.2 ≠ 0 := fun h' => hw0 (Prod.ext h h')
        have := norm_pos_iff.mpr this
        positivity
      · have := norm_pos_iff.mpr h
        positivity
    rw [← h6] at h7
    have h8 := hXH w hw
    rw [hHw] at h8
    rw [h8]
    have h9 : (show ℝ from mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))
        𝓘(ℝ) (f ∘ H) w (-w.1, w.2)) = mfderiv I 𝓘(ℝ) f (H w)
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) I H w
            (-w.1, w.2)) := h1
    rw [h9, hHw] at h7
    exact h7

theorem hasMFDerivAt_opens_val {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : Opens E) (z : D) :
    HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, E) (Subtype.val : D → E) z (ContinuousLinearMap.id ℝ E) := by
  refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  have h1 : ∀ y ∈ (D : Set E), ((chartAt E z).symm y : E) = y := fun y hy =>
    (D.openPartialHomeomorphSubtypeCoe ⟨z⟩).right_inv (by simpa using hy)
  refine (hasFDerivWithinAt_id (𝕜 := ℝ) (z : E) _).congr_of_eventuallyEq ?_ (h1 _ z.2)
  have h : ∀ᶠ y in 𝓝[range 𝓘(ℝ, E)] (z : E), y ∈ (D : Set E) :=
    mem_nhdsWithin_of_mem_nhds (D.isOpen.mem_nhds z.2)
  filter_upwards [h] with y hy
  exact h1 y hy

def criticalChartOfParametrization (f : c.MorseFunction) {p : c.total}
    {ξ : (x : c.total) → TangentSpace (cobordismModel (k + 1)) x} {a b : ℕ} (hdim : a + b = k + 2)
    (D : Set (EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))) (hDo : IsOpen D) (h0 : 0 ∈ D)
    (H : EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b) → c.total)
    (G : c.total → EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) (N : Set c.total)
    (hNo : IsOpen N) (hH0 : H 0 = p) (hHN : ∀ w ∈ D, H w ∈ N)
    (hGN : ∀ x ∈ N, G x ∈ D ∧ H (G x) = x) (hGH : ∀ w ∈ D, G (H w) = w)
    (hH : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))
      (cobordismModel (k + 1)) ∞ H D)
    (hG : ContMDiffOn (cobordismModel (k + 1))
      𝓘(ℝ, EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b)) ∞ G N)
    (hval : ∀ w ∈ D, f (H w) = f p - ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)
    (hfield : ∀ w ∈ D, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin b))
      (cobordismModel (k + 1)) H w (-w.1, w.2) = ξ (H w)) :
    f.CriticalChart ξ p := by
  obtain rfl : b = k + 2 - a := by omega
  have hsmooth : ∀ z : (⟨D, hDo⟩ : Opens _), ContMDiffAt
      𝓘(ℝ, EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin (k + 2 - a)))
      (cobordismModel (k + 1)) ∞ H (z : EuclideanSpace ℝ (Fin a) ×
        EuclideanSpace ℝ (Fin (k + 2 - a))) := fun z =>
    (hH z z.2).contMDiffAt (hDo.mem_nhds z.2)
  have hlocal : IsLocalDiffeomorph
      𝓘(ℝ, EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin (k + 2 - a)))
      (cobordismModel (k + 1)) ∞ (fun z : (⟨D, hDo⟩ : Opens _) => H z) := by
    intro z
    classical
    let inv : c.total → (⟨D, hDo⟩ : Opens _) := fun x =>
      if hx : x ∈ N then ⟨G x, (hGN x hx).1⟩ else z
    have hinv : ∀ x ∈ N, (inv x : EuclideanSpace ℝ (Fin a) ×
        EuclideanSpace ℝ (Fin (k + 2 - a))) = G x := fun x hx =>
      congrArg Subtype.val (dite_eq_left hx)
    let Ψ : PartialDiffeomorph
        𝓘(ℝ, EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin (k + 2 - a)))
        (cobordismModel (k + 1)) (⟨D, hDo⟩ : Opens _) c.total ∞ :=
      { toFun := fun z => H z
        invFun := inv
        source := univ
        target := N
        map_source' := fun w _ => hHN _ w.2
        map_target' := fun _ _ => mem_univ _
        left_inv' := fun w _ => Subtype.ext ((hinv _ (hHN _ w.2)).trans (hGH _ w.2))
        right_inv' := fun x hx => by rw [hinv x hx]; exact (hGN x hx).2
        open_source := isOpen_univ
        open_target := hNo
        contMDiffOn_toFun := fun w _ =>
          ((hsmooth w).comp w contMDiff_subtype_val.contMDiffAt).contMDiffWithinAt
        contMDiffOn_invFun := fun x hx => by
          rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
          exact (hG x hx).congr (fun y hy => hinv y hy) (hinv x hx) }
    exact Ψ.isLocalDiffeomorphAt _ _ _ (mem_univ z)
  have hinj : Injective fun z : (⟨D, hDo⟩ : Opens _) => H z := fun z w h =>
    Subtype.ext (by rw [← hGH _ z.2, ← hGH _ w.2]; exact congrArg G h)
  exact
    { index := a
      index_le := by omega
      domain := ⟨D, hDo⟩
      zero_mem := h0
      toFun := fun z => H z
      isSmoothOpenEmbedding :=
        ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap hlocal.contMDiff.continuous hinj
          hlocal.isOpenMap, hlocal⟩
      apply_zero := hH0
      value := fun z => hval _ z.2
      field := fun z => by
        have h1 := (((hsmooth z).mdifferentiableAt (by simp)).hasMFDerivAt).comp z
          (hasMFDerivAt_opens_val _ z)
        have h2 := DFunLike.congr_fun h1.mfderiv
          (show EuclideanSpace ℝ (Fin a) × EuclideanSpace ℝ (Fin (k + 2 - a)) from
            (-z.1.1, z.1.2))
        exact h2.trans (hfield _ z.2) }

theorem _root_.Novikov.SmoothCobordism.RelativeCobordism.MorseFunction.nonempty_gradientLikeField
    (f : c.MorseFunction) : Nonempty f.GradientLikeField := by
  classical
  set I := cobordismModel (k + 1) with hI
  set K : Set c.total := {x | mfderiv I 𝓘(ℝ) f x = 0} with hK
  have hKc : IsClosed K := isClosed_criticalPoints f.contMDiff
  choose a b D N H X hdim hDo h0D hNo hpN hH0 hHN hinj hH hG hval hX hXH hpos hint using
    fun p : K => exists_criticalModel f (p := p.1) p.2
  have hKfin : K.Finite := by
    refine hKc.isCompact.finite (IsDiscrete.of_nhdsWithin fun p hp => ?_)
    have h : N ⟨p, hp⟩ ∈ 𝓝[K] p :=
      mem_nhdsWithin_of_mem_nhds ((hNo _).mem_nhds (hpN ⟨p, hp⟩))
    refine le_pure_iff.mpr (mem_of_superset (inter_mem h self_mem_nhdsWithin) fun x hx => ?_)
    by_contra hne
    have h1 := hpos ⟨p, hp⟩ x hx.1 hne
    have h2 : mfderiv I 𝓘(ℝ) f x = 0 := hx.2
    rw [h2] at h1
    exact lt_irrefl (0 : ℝ) h1
  obtain ⟨U, hU, hUd⟩ := hKfin.t2_separation
  set M : K → Set c.total := fun p => N p ∩ U p with hM
  have hMo : ∀ p, IsOpen (M p) := fun p => (hNo p).inter (hU p).2
  have hpM : ∀ p : K, p.1 ∈ M p := fun p => ⟨hpN p, (hU p).1⟩
  have hMd : ∀ p q : K, ∀ y, y ∈ M p → y ∈ M q → p = q := by
    intro p q y hp hq
    by_contra h
    exact (hUd p.2 q.2 fun h' => h (Subtype.ext h')).le_bot ⟨hp.2, hq.2⟩
  choose Z hZn hZc hZM using fun p : K =>
    exists_mem_nhds_isClosed_subset ((hMo p).mem_nhds (hpM p))
  have hZall : IsClosed (⋃ p : K, Z p) := by
    have : Finite K := hKfin.to_subtype
    exact isClosed_iUnion_of_finite hZc
  set sideValue : (q : B × unitInterval) → TangentSpace I (c.side q) := fun q =>
    mfderiv (sideModel k) I c.side q (unitField q) with hsv
  set t : (y : c.total) → Set (TangentSpace I y) := fun y =>
    {v | (y ∉ K → (0 : ℝ) < mfderiv I 𝓘(ℝ) f y v) ∧
      (∀ p : K, y ∈ Z p → v = X p y) ∧
      ∀ q, c.side q = y → HEq v (sideValue q)} with ht
  have hconv : ∀ y, Convex ℝ (t y) := by
    intro y v hv w hw r s hr hs hrs
    refine ⟨fun hy => ?_, fun p hp => ?_, fun q hq => ?_⟩
    · have h1 := hv.1 hy
      have h2 := hw.1 hy
      change 0 < (show TangentSpace I y →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) f y) (r • v + s • w)
      rw [map_add, map_smul, map_smul]
      exact convex_Ioi (0 : ℝ) h1 h2 hr hs hrs
    · rw [hv.2.1 p hp, hw.2.1 p hp]
      exact Convex.combo_self hrs _
    · have h1 := hv.2.2 q hq
      have h2 := hw.2.2 q hq
      subst hq
      rw [eq_of_heq h1, eq_of_heq h2]
      exact heq_of_eq (Convex.combo_self hrs _)
  have hdfside : ∀ q, (show ℝ from mfderiv I 𝓘(ℝ) f (c.side q) (sideValue q)) = 1 := by
    intro q
    have h1 := mfderiv_comp_apply q (I'' := 𝓘(ℝ)) (g := f)
      (f.contMDiff.mdifferentiable (by simp) _)
      (c.side_isSmoothEmbedding.contMDiff.mdifferentiable (by simp) q) (unitField q)
    have h2 : (f : c.total → ℝ) ∘ c.side = fun y : B × unitInterval => (y.2 : ℝ) :=
      funext fun y => f.apply_side y.1 y.2
    rw [h2] at h1
    exact h1.symm.trans (mfderiv_time_unitField q)
  have hsideb : ∀ q, ¬I.IsInteriorPoint (c.side q) := fun q h =>
    (I.isInteriorPoint_iff_not_isBoundaryPoint _).mp h
      ((mem_boundary_total_iff c _).mpr (Or.inl (mem_range_self q)))
  have hposnear : ∀ (x₀ : c.total) (O : Set c.total) (Y : (x : c.total) → TangentSpace I x),
      O ∈ 𝓝 x₀ → ContMDiffOn I I.tangent ∞
        (fun x => (⟨x, Y x⟩ : TangentBundle I c.total)) O →
      (0 : ℝ) < mfderiv I 𝓘(ℝ) f x₀ (Y x₀) →
      ∀ᶠ y in 𝓝 x₀, (0 : ℝ) < mfderiv I 𝓘(ℝ) f y (Y y) := by
    intro x₀ O Y hO hY h
    exact ((continuousOn_mfderiv_apply f.contMDiff hY).continuousAt hO).eventually
      (lt_mem_nhds h)
  have hloc : ∀ x₀ : c.total, ∃ O ∈ 𝓝 x₀, ∃ s : (x : c.total) → TangentSpace I x,
      ContMDiffOn I I.tangent ∞ (fun x => (⟨x, s x⟩ : TangentBundle I c.total)) O ∧
        ∀ y ∈ O, s y ∈ t y := by
    intro x₀
    by_cases hx : ∃ p, x₀ ∈ M p
    · obtain ⟨p, hxp⟩ := hx
      refine ⟨M p, (hMo p).mem_nhds hxp, X p, (hX p).mono inter_subset_left, fun y hy => ?_⟩
      refine ⟨fun hyK => hpos p y hy.1 fun h => hyK (h ▸ p.2), fun p' hp' => ?_, fun q hq => ?_⟩
      · rw [hMd p' p y (hZM p' hp') hy]
      · exact (hsideb q (hq ▸ hint p y hy.1)).elim
    push Not at hx
    have hxZ : x₀ ∉ ⋃ p, Z p := fun h => by
      obtain ⟨p, hp⟩ := mem_iUnion.mp h
      exact hx p (hZM p hp)
    have hxK : x₀ ∉ K := fun h => hx ⟨x₀, h⟩ (hpM _)
    have hZev : ∀ᶠ y in 𝓝 x₀, y ∉ ⋃ p, Z p := hZall.isOpen_compl.mem_nhds hxZ
    have hKev : ∀ᶠ y in 𝓝 x₀, y ∉ K := hKc.isOpen_compl.mem_nhds hxK
    by_cases hs : x₀ ∈ range c.side
    · obtain ⟨q₀, rfl⟩ := hs
      obtain ⟨O, hOo, hqO, r, Y, -, hY, -, -, -, hYside⟩ := exists_sideCollar c q₀
      have h0 : (0 : ℝ) < mfderiv I 𝓘(ℝ) f (c.side q₀) (Y (c.side q₀)) := by
        have h1 : (show ℝ from mfderiv I 𝓘(ℝ) f (c.side q₀) (Y (c.side q₀))) = 1 := by
          rw [hYside q₀ hqO]
          exact hdfside q₀
        exact lt_of_lt_of_eq zero_lt_one h1.symm
      obtain ⟨O', hO', hO'o, hxO'⟩ := _root_.eventually_nhds_iff.mp
        (hZev.and (hposnear _ O Y (hOo.mem_nhds hqO) hY h0))
      refine ⟨O ∩ O', (hOo.inter hO'o).mem_nhds ⟨hqO, hxO'⟩, Y, hY.mono inter_subset_left,
        fun y hy => ?_⟩
      refine ⟨fun _ => (hO' y hy.2).2,
        fun p hp => ((hO' y hy.2).1 (mem_iUnion.mpr ⟨p, hp⟩)).elim, fun q hq => ?_⟩
      subst hq
      exact heq_of_eq (hYside q hy.1)
    · obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x₀, (0 : ℝ) < mfderiv I 𝓘(ℝ) f x₀ v := by
        obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x₀,
            (show ℝ from mfderiv I 𝓘(ℝ) f x₀ v) ≠ 0 := by
          by_contra h
          push Not at h
          exact hxK (ContinuousLinearMap.ext fun v => h v)
        rcases hv.lt_or_gt with h | h
        · refine ⟨-v, ?_⟩
          change 0 < (show TangentSpace I x₀ →L[ℝ] ℝ from mfderiv I 𝓘(ℝ) f x₀) (-v)
          rw [map_neg]
          exact neg_pos.mpr h
        · exact ⟨v, h⟩
      obtain ⟨O, hO, hY⟩ := FiberBundle.exists_contMDiffOn_extend I (Model k) (k := ∞)
        (V := (TangentSpace I : c.total → Type _)) v
      have h0 : (0 : ℝ) < mfderiv I 𝓘(ℝ) f x₀ (FiberBundle.extend (Model k) v x₀) := by
        rwa [FiberBundle.extend_apply_self]
      have hsev : ∀ᶠ y in 𝓝 x₀, y ∉ range c.side :=
        (isClosed_range_side c).isOpen_compl.mem_nhds hs
      refine ⟨_, inter_mem hO (hZev.and (hsev.and (hposnear _ O _ hO hY h0))),
        FiberBundle.extend (Model k) v, hY.mono inter_subset_left, fun y hy => ?_⟩
      refine ⟨fun _ => hy.2.2.2, fun p hp => (hy.2.1 (mem_iUnion.mpr ⟨p, hp⟩)).elim,
        fun q hq => (hy.2.2.1 ⟨q, hq⟩).elim⟩
  obtain ⟨ξ, hξ⟩ := exists_contMDiffSection_forall_mem_convex_of_local I (n := (⊤ : ℕ∞))
    (F_fiber := Model k) (V := (TangentSpace I : c.total → Type _)) t hconv hloc
  refine ⟨{ toFun := ξ
            contMDiff := ξ.contMDiff
            pos := fun x hx => (hξ x).1 hx
            criticalChart := fun p hp => ?_
            side := fun b' τ => ?_ }⟩
  · set pK : K := ⟨p, hp⟩ with hpK
    obtain ⟨G, hGN, hGH, hGs⟩ := hG pK
    set D' := D pK ∩ H pK ⁻¹' interior (Z pK) with hD'
    set N' := N pK ∩ interior (Z pK) with hN'
    have hD'o : IsOpen D' :=
      (hH pK).continuousOn.isOpen_inter_preimage (hDo pK) isOpen_interior
    have h0D' : (0 : EuclideanSpace ℝ (Fin (a pK)) × EuclideanSpace ℝ (Fin (b pK))) ∈ D' := by
      refine ⟨h0D pK, ?_⟩
      rw [mem_preimage, hH0 pK]
      exact mem_interior_iff_mem_nhds.mpr (hZn pK)
    refine ⟨criticalChartOfParametrization f (p := p) (ξ := fun x => ξ x) (hdim pK) D' hD'o h0D'
      (H pK) G N' ((hNo pK).inter isOpen_interior) (hH0 pK) (fun w hw => ⟨hHN pK w hw.1, hw.2⟩)
      (fun x hx => ⟨⟨(hGN x hx.1).1, ?_⟩, (hGN x hx.1).2⟩) (fun w hw => hGH w hw.1)
      ((hH pK).mono inter_subset_left) (hGs.mono inter_subset_left) (fun w hw => hval pK w hw.1)
      fun w hw => ?_⟩
    · rw [mem_preimage, (hGN x hx.1).2]
      exact hx.2
    · rw [← hXH pK w hw.1]
      exact ((hξ _).2.1 pK (interior_subset hw.2)).symm
  · refine ⟨(1 : TangentSpace (𝓡∂ 1) τ), mfderiv_subtypeVal_Icc_one τ, ?_⟩
    exact eq_of_heq ((hξ _).2.2 (b', τ) rfl)

end Novikov.SmoothCobordism.MorseExistence
