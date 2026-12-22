module

public import Novikov.WallSurgery.Tori.InteriorPasteSpace

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Bundle
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel SurgeryTube
  Surgery RelativeCobordism)
open _root_.Novikov.WallSurgery.Normal

universe u v

theorem exists_traceFrame {N q r : ℕ} {V V' : CompactManifold.{u} (manifoldModel (N + 1))}
    {B : CompactManifold.{u} (closedModel N)} {T : SurgeryTube V q r} {s : Surgery T V'}
    {c : RelativeCobordism V V' B} (τ : SurgeryTrace T s c) (good : Set c.total)
    (good_cases : ∀ w ∈ good, w ∈ range τ.handle.disc ∨ w ∈ range τ.handle.rim ∨
      ∃ a : τ.tube.complement, a.1.1 ∉ (manifoldModel (N + 1)).boundary V ∧ τ.handle.old a = w)
    (hdis : Disjoint (closure (range T.toFun)) ((manifoldModel (N + 1)).boundary V))
    (frame : unitInterval × V → (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ))
    (frame_cont : ContinuousOn frame {p | p.2 ∉ (manifoldModel (N + 1)).boundary V})
    (frame_zero : ∀ w ∉ (manifoldModel (N + 1)).boundary V,
      frame (0, w) = ContinuousLinearMap.id ℝ _)
    (det_frame : ∀ t, ∀ w ∉ (manifoldModel (N + 1)).boundary V, (frame (t, w)).det ≠ 0)
    (cut : C(V, unitInterval)) (cut_zero : ∀ p v, ‖v‖ ≤ 1 → cut (T.toFun (p, v)) = 0) :
    ∃ Fr : c.total → (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ),
      (∀ a : τ.tube.complement, Fr (τ.handle.old a) = frame (cut a.1.1, a.1.1)) ∧
      (∀ d, Fr (τ.handle.disc d) = ContinuousLinearMap.id ℝ _) ∧
      (∀ d, Fr (τ.handle.rim d) = ContinuousLinearMap.id ℝ _) ∧
      (∀ w ∈ good, ContinuousAt Fr w) ∧ ∀ w ∈ good, Bijective (Fr w) := by
  classical
  have so := τ.handle.old_isSmoothOpenEmbedding
  have sd := τ.handle.disc_isSmoothOpenEmbedding
  have sr := τ.handle.rim_isSmoothOpenEmbedding
  set Fr : c.total → (Fin (N + 1) → ℝ) →L[ℝ] (Fin (N + 1) → ℝ) := fun w =>
    if h : w ∈ range τ.handle.old then
      frame (cut h.choose.1.1, h.choose.1.1) else ContinuousLinearMap.id ℝ _ with hFr
  have Fro : ∀ a : τ.tube.complement, Fr (τ.handle.old a) = frame (cut a.1.1, a.1.1) := by
    intro a
    have h : τ.handle.old a ∈ range τ.handle.old := mem_range_self a
    have e : h.choose = a := so.isOpenEmbedding.injective h.choose_spec
    simp only [hFr, dite_eq_left h, e]
  have Frh : ∀ w, (∀ a : τ.tube.complement, τ.handle.old a = w →
      ∃ p v, ‖v‖ ≤ 1 ∧ a.1.1 = T.toFun (p, v)) → Fr w = ContinuousLinearMap.id ℝ _ := by
    intro w hw
    by_cases h : w ∈ range τ.handle.old
    · obtain ⟨a, rfl⟩ := h
      obtain ⟨p, v, hv, e⟩ := hw a rfl
      have int : a.1.1 ∉ (manifoldModel (N + 1)).boundary V := fun hb =>
        Set.disjoint_left.1 hdis (subset_closure ⟨_, e.symm⟩) hb
      have c0 : cut a.1.1 = 0 := by
        rw [e]
        exact cut_zero p v hv
      rw [Fro, c0]
      exact frame_zero _ int
    · simp only [hFr, dite_eq_right h]
  have Frd : ∀ d, Fr (τ.handle.disc d) = ContinuousLinearMap.id ℝ _ := fun d =>
    Frh _ fun a h => trace_small_of_old_eq_disc τ a d h
  have Frr : ∀ d, Fr (τ.handle.rim d) = ContinuousLinearMap.id ℝ _ := fun d =>
    Frh _ fun a h => trace_small_of_old_eq_rim τ a d h
  have pc : Continuous fun a : τ.tube.complement =>
      (show V.carrier × unitInterval from a.1).1 :=
    continuous_fst.comp (show Continuous fun a : τ.tube.complement =>
      (show V.carrier × unitInterval from a.1) from continuous_subtype_val)
  have bdo : IsOpen {p : unitInterval × V.carrier |
      p.2 ∉ (manifoldModel (N + 1)).boundary V} :=
    (ModelWithCorners.isClosed_boundary (I := manifoldModel (N + 1)) (M := V) (n := ∞)
      (by simp)).isOpen_compl.preimage continuous_snd
  refine ⟨Fr, Fro, Frd, Frr, fun w hw => ?_, fun w hw => ?_⟩
  · rcases good_cases w hw with ⟨d, rfl⟩ | ⟨d, rfl⟩ | ⟨a, ha, rfl⟩
    · refine (continuousAt_const (y := ContinuousLinearMap.id ℝ (Fin (N + 1) → ℝ))).congr ?_
      filter_upwards [sd.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self d)] with z hz
      obtain ⟨d', rfl⟩ := hz
      exact (Frd d').symm
    · refine (continuousAt_const (y := ContinuousLinearMap.id ℝ (Fin (N + 1) → ℝ))).congr ?_
      filter_upwards [sr.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self d)] with z hz
      obtain ⟨d', rfl⟩ := hz
      exact (Frr d').symm
    · refine so.isOpenEmbedding.continuousAt_iff.1 ?_
      have e : Fr ∘ τ.handle.old = fun a : τ.tube.complement =>
          frame (cut (show V.carrier × unitInterval from a.1).1,
            (show V.carrier × unitInterval from a.1).1) := funext Fro
      rw [e]
      exact (frame_cont.continuousAt (bdo.mem_nhds ha)).comp
        (((cut.continuous.comp pc).prodMk pc).continuousAt)
  · have idb : Bijective (ContinuousLinearMap.id ℝ (Fin (N + 1) → ℝ)) := bijective_id
    rcases good_cases w hw with ⟨d, rfl⟩ | ⟨d, rfl⟩ | ⟨a, ha, rfl⟩
    · rw [Frd]
      exact idb
    · rw [Frr]
      exact idb
    · rw [Fro]
      exact ((frame (cut a.1.1, a.1.1)).toLinearMap.equivOfDetNeZero
        (det_frame (cut a.1.1) a.1.1 ha)).bijective

theorem TracePaste.mfderiv_map {N q r : ℕ} {V V' W V₁ : CompactManifold.{u} (manifoldModel (N + 1))}
    {B : CompactManifold.{u} (closedModel N)} {T : SurgeryTube V q r} {s : Surgery T V'}
    {c : RelativeCobordism V V' B} {τ : SurgeryTrace T s c} {ι : V → W} {TR : SurgeryTube W q r}
    {sR : Surgery TR V₁} (tp : TracePaste τ ι sR)
    (hl : ∀ w ∉ (manifoldModel (N + 1)).boundary V,
      IsLocalDiffeomorphAt (manifoldModel (N + 1)) (manifoldModel (N + 1)) ∞ ι w)
    (a : τ.tube.complement) (ha : a.1.1 ∉ (manifoldModel (N + 1)).boundary V)
    (b : tp.trace.tube.complement)
    (hb : (b.1 : (cylinder W).carrier) = (ι a.1.1, a.1.2))
    (η : (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) :
    (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.map (τ.handle.old a)
        (mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) τ.handle.old a η)) =
      mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.trace.handle.old b
        (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) ι a.1.1 η.1, η.2) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let _ : ChartedSpace (ModelProd (ManifoldHalfSpace (N + 1)) (EuclideanHalfSpace 1))
      (cylinder W).carrier := (cylinder W).charts
  set qo : τ.tube.complement → tp.trace.tube.complement := fun a =>
    ⟨(show (cylinder W).carrier from (ι a.1.1, a.1.2)), (tp.map_old a).choose⟩ with hqo
  have Φqo : tp.map ∘ τ.handle.old = tp.trace.handle.old ∘ qo :=
    funext fun a => (tp.map_old a).choose_spec
  have eb : qo a = b := Subtype.ext hb.symm
  have h₁ := isLocalDiffeomorphAt_val (J := cobordismModel (N + 1)) τ.tube.complement a
  have h₂ := isLocalDiffeomorphAt_prod_id (J := 𝓡∂ 1) (hl _ ha) a.1.2
  have h₃ := IsLocalDiffeomorphAt.comp (hf := h₁) (hg := h₂)
  set Q : τ.tube.complement → (cylinder W).carrier := fun a => (ι a.1.1, a.1.2) with hQ
  have h₃' : IsLocalDiffeomorphAt (cobordismModel (N + 1)) (cobordismModel (N + 1)) ∞ Q a := h₃
  have qol : IsLocalDiffeomorphAt (cobordismModel (N + 1)) (cobordismModel (N + 1)) ∞ qo a :=
    isLocalDiffeomorphAt_opens_codRestrict h₃' tp.trace.tube.complement
      fun a => (tp.map_old a).choose
  have dq := qol.mdifferentiableAt hn
  have dv := h₁.mdifferentiableAt hn
  have dv' := (isLocalDiffeomorphAt_val (J := cobordismModel (N + 1)) tp.trace.tube.complement
    (qo a)).mdifferentiableAt hn
  have dι := (hl _ ha).mdifferentiableAt hn
  have dm : MDifferentiableAt (cobordismModel (N + 1)) (cobordismModel (N + 1))
      (Prod.map ι (id : unitInterval → unitInterval))
      (show V.carrier × unitInterval from a.1) := dι.prodMap mdifferentiableAt_id
  have dqo : (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
      mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) qo a η) =
      (mfderiv (manifoldModel (N + 1)) (manifoldModel (N + 1)) ι a.1.1 η.1, η.2) := by
    have c₁ := mfderiv_comp a dv' dq
    have c₂ := mfderiv_comp a dm dv
    have e : (Subtype.val : tp.trace.tube.complement → (cylinder W).carrier) ∘ qo =
        (show (cylinder V).carrier → (cylinder W).carrier from Prod.map ι id) ∘
          (Subtype.val : τ.tube.complement → (cylinder V).carrier) := rfl
    rw [e] at c₁
    have k := DFunLike.congr_fun (c₁.symm.trans c₂) η
    have l := DFunLike.congr_fun (mfderiv_opens_val (I := cobordismModel (N + 1))
      tp.trace.tube.complement (qo a)) (mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1))
        qo a η)
    have r := DFunLike.congr_fun (mfderiv_opens_val (I := cobordismModel (N + 1))
      τ.tube.complement a) η
    have p := DFunLike.congr_fun (mfderiv_prodMap dι (mdifferentiableAt_id (I := 𝓡∂ 1)
      (x := a.1.2))) η
    refine (l.symm.trans k).trans ((congrArg _ r).trans (p.trans ?_))
    refine Prod.ext rfl ?_
    change mfderiv (𝓡∂ 1) (𝓡∂ 1) (id : unitInterval → unitInterval) a.1.2 η.2 = η.2
    rw [mfderiv_id]
    rfl
  have c₁ := mfderiv_comp a ((tp.isLocalDiffeomorphAt_map _ (tp.old_good a ha)).mdifferentiableAt
    hn) ((τ.handle.old_isSmoothOpenEmbedding.isLocalDiffeomorph a).mdifferentiableAt hn)
  have c₂ := mfderiv_comp a
    ((tp.trace.handle.old_isSmoothOpenEmbedding.isLocalDiffeomorph (qo a)).mdifferentiableAt hn) dq
  rw [Φqo] at c₁
  have k := DFunLike.congr_fun (c₁.symm.trans c₂) η
  have gen : ∀ b' : tp.trace.tube.complement, qo a = b' → ∀ ζ,
      (show (Fin (N + 1) → ℝ) × EuclideanSpace ℝ (Fin 1) from
        mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.trace.handle.old (qo a) ζ) =
        mfderiv (cobordismModel (N + 1)) (cobordismModel (N + 1)) tp.trace.handle.old b' ζ := by
    rintro b' rfl ζ
    rfl
  exact k.trans ((congrArg _ dqo).trans (gen b eb _))

end Novikov.WallSurgery.Tori
