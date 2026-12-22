module

public import Novikov.WallSurgery.Tori.InteriorSurgery
public import Novikov.WallSurgery.Tori.Signature.SurgeryPull
public import Novikov.WallSurgery.Tori.Signature.TraceLocal

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Normal

open SmoothCobordism (CompactManifold closedModel cobordismModel SurgeryTube Surgery
  RelativeCobordism AttachingTube HandleAttachment openUnitBall)

universe u

theorem isLocalDiffeomorphAt_prod_id {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {V W T : Type*}
    [TopologicalSpace V] [ChartedSpace H V] [TopologicalSpace W] [ChartedSpace H W]
    [TopologicalSpace T] [ChartedSpace H' T] [IsManifold J ∞ T] {f : V → W} {v : V}
    (h : IsLocalDiffeomorphAt I I ∞ f v) (t : T) :
    IsLocalDiffeomorphAt (I.prod J) (I.prod J) ∞ (Prod.map f id) (v, t) :=
  isLocalDiffeomorphAt_prodMap h
    (show IsLocalDiffeomorphAt J J ∞ (id : T → T) t from
      (Diffeomorph.refl J T ∞).isLocalDiffeomorph t)

theorem exists_traceEmbedding {N q m : ℕ} {V V' W W' : CompactManifold.{u} (manifoldModel (N + 1))}
    {B B' : CompactManifold.{u} (closedModel N)} {T : SurgeryTube V q m} {s : Surgery T V'}
    {c : RelativeCobordism V V' B} (τ : SurgeryTrace T s c) {T' : SurgeryTube W q m}
    {s' : Surgery T' W'} {c' : RelativeCobordism W W' B'} (τ' : SurgeryTrace T' s' c')
    (ι : V → W) (hι : Continuous ι) (hinj : Injective ι) (hT : ∀ p, T'.toFun p = ι (T.toFun p))
    (hl : ∀ v ∉ (manifoldModel (N + 1)).boundary V,
      IsLocalDiffeomorphAt (manifoldModel (N + 1)) (manifoldModel (N + 1)) ∞ ι v) :
    ∃ Φ : c.total → c'.total, Continuous Φ ∧ Injective Φ ∧
      (∀ a : τ.tube.complement, ∃ h : (show (cylinder W).carrier from (ι a.1.1, a.1.2)) ∈
        τ'.tube.complement, Φ (τ.handle.old a) = τ'.handle.old ⟨_, h⟩) ∧
      (∀ d, Φ (τ.handle.disc d) = τ'.handle.disc d) ∧
      (∀ d, Φ (τ.handle.rim d) = τ'.handle.rim d) ∧
      (∀ a : τ.tube.complement, a.1.1 ∉ (manifoldModel (N + 1)).boundary V →
        IsLocalDiffeomorphAt (cobordismModel (N + 1)) (cobordismModel (N + 1)) ∞ Φ
          (τ.handle.old a)) ∧
      (∀ d, IsLocalDiffeomorphAt (cobordismModel (N + 1)) (cobordismModel (N + 1)) ∞ Φ
        (τ.handle.disc d)) ∧
      (∀ d, IsLocalDiffeomorphAt (cobordismModel (N + 1)) (cobordismModel (N + 1)) ∞ Φ
        (τ.handle.rim d)) ∧
      ∀ (z : c'.total) (a : τ'.tube.complement), z = τ'.handle.old a → z ∉ range Φ →
        a.1.1 ∉ range ι ∨ ∃ v ∈ (manifoldModel (N + 1)).boundary V, ι v = a.1.1 := by
  classical
  have tube' : ∀ a z, τ'.tube.toFun (a, z) =
      (ι (τ.tube.toFun (a, z)).1, (τ.tube.toFun (a, z)).2) := by
    intro a z
    rw [τ'.tube_apply, τ.tube_apply]
    exact Prod.ext (hT _) rfl
  have mem (a : τ.tube.complement) : (show (cylinder W).carrier from (ι a.1.1, a.1.2)) ∈
      τ'.tube.complement := by
    rintro ⟨p, hp⟩
    refine a.2 ⟨p, ?_⟩
    change τ.tube.toFun (p, SmoothCobordism.halfSpaceOrigin (m + 1 + 1)) = a.1
    have h : τ'.tube.toFun (p, SmoothCobordism.halfSpaceOrigin (m + 1 + 1)) =
        (ι a.1.1, a.1.2) := hp
    rw [tube'] at h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    exact Prod.ext (hinj h₁) h₂
  set G : τ.tube.complement → c'.total := fun a => τ'.handle.old ⟨_, mem a⟩ with hG
  have back (a : τ.tube.complement) (p : SmoothCobordism.HandleSphere q)
      (z : ManifoldHalfSpace (m + 1 + 1)) (h : (show (cylinder W).carrier from (ι a.1.1, a.1.2)) =
        τ'.tube.toFun (p, z)) : (a.1 : (cylinder V).carrier) = τ.tube.toFun (p, z) := by
    rw [tube'] at h
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    exact Prod.ext (hinj h₁) h₂
  have od : ∀ a d, τ.handle.old a = τ.handle.disc d → G a = τ'.handle.disc d := by
    intro a d h
    obtain ⟨hx, p, hp, e⟩ := (τ.handle.old_eq_disc a d.1 d.2).1 h
    refine (τ'.handle.old_eq_disc _ d.1 d.2).2 ⟨hx, p, hp, ?_⟩
    change (ι a.1.1, a.1.2) = τ'.tube.toFun _
    rw [e, tube']
  have or : ∀ a d, τ.handle.old a = τ.handle.rim d → G a = τ'.handle.rim d := by
    intro a d h
    obtain ⟨hx, p, hp, e⟩ := (τ.handle.old_eq_rim a d.1 d.2).1 h
    refine (τ'.handle.old_eq_rim _ d.1 d.2).2 ⟨hx, p, hp, ?_⟩
    change (ι a.1.1, a.1.2) = τ'.tube.toFun _
    rw [e, tube']
  have dr : ∀ d d', τ.handle.disc d = τ.handle.rim d' → τ'.handle.disc d = τ'.handle.rim d' :=
    fun d d' h => (τ'.handle.disc_eq_rim _ _ _ _).2 ((τ.handle.disc_eq_rim _ _ _ _).1 h)
  have so := τ.handle.old_isSmoothOpenEmbedding
  have sd := τ.handle.disc_isSmoothOpenEmbedding
  have sr := τ.handle.rim_isSmoothOpenEmbedding
  have cov (z : c.total) : z ∈ range τ.handle.old ∨ z ∈ range τ.handle.disc ∨
      z ∈ range τ.handle.rim := by
    have h : z ∈ range τ.handle.old ∪ range τ.handle.disc ∪ range τ.handle.rim :=
      τ.handle.covers ▸ mem_univ z
    rcases h with (h | h) | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  set Φ : c.total → c'.total := fun z =>
    if h : z ∈ range τ.handle.old then G h.choose
    else if h' : z ∈ range τ.handle.disc then τ'.handle.disc h'.choose
    else τ'.handle.rim (((cov z).resolve_left h).resolve_left h').choose with hΦ
  have Φo (a) : Φ (τ.handle.old a) = G a := by
    have h : τ.handle.old a ∈ range τ.handle.old := mem_range_self a
    have e : h.choose = a := so.isOpenEmbedding.injective h.choose_spec
    simp only [hΦ, dite_eq_left h, e]
  have Φd (d) : Φ (τ.handle.disc d) = τ'.handle.disc d := by
    by_cases h : τ.handle.disc d ∈ range τ.handle.old
    · obtain ⟨a, ha⟩ := h
      rw [← ha, Φo]
      exact od a d ha
    · have h' : τ.handle.disc d ∈ range τ.handle.disc := mem_range_self d
      have e : h'.choose = d := sd.isOpenEmbedding.injective h'.choose_spec
      simp only [hΦ, dite_eq_right h, dite_eq_left h', e]
  have Φr (d) : Φ (τ.handle.rim d) = τ'.handle.rim d := by
    by_cases h : τ.handle.rim d ∈ range τ.handle.old
    · obtain ⟨a, ha⟩ := h
      rw [← ha, Φo]
      exact or a d ha
    by_cases h' : τ.handle.rim d ∈ range τ.handle.disc
    · obtain ⟨d', hd'⟩ := h'
      rw [← hd', Φd]
      exact dr d' d hd'
    have h'' := ((cov (τ.handle.rim d)).resolve_left h).resolve_left h'
    have e : h''.choose = d := sr.isOpenEmbedding.injective h''.choose_spec
    simp only [hΦ, dite_eq_right h, dite_eq_right h', e]
  have Gc : Continuous G := by
    refine τ'.handle.old_isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
      (Continuous.subtype_mk ?_ _)
    have cv : Continuous fun a : τ.tube.complement => (show V.carrier × unitInterval from a.1) :=
      continuous_subtype_val
    exact (hι.comp (continuous_fst.comp cv)).prodMk (continuous_snd.comp cv)
  have Gl (a : τ.tube.complement) (ha : a.1.1 ∉ (manifoldModel (N + 1)).boundary V) :
      IsLocalDiffeomorphAt (cobordismModel (N + 1)) (cobordismModel (N + 1)) ∞ G a := by
    have h₁ := isLocalDiffeomorphAt_val (J := cobordismModel (N + 1)) τ.tube.complement a
    have h₂ := isLocalDiffeomorphAt_prod_id (J := 𝓡∂ 1) (hl _ ha) a.1.2
    have h₃ := IsLocalDiffeomorphAt.comp (hf := h₁) (hg := h₂)
    set F : τ.tube.complement → (cylinder W).carrier := fun a => (ι a.1.1, a.1.2) with hF
    have h₃' : IsLocalDiffeomorphAt (cobordismModel (N + 1)) (cobordismModel (N + 1)) ∞ F a := h₃
    have h₄ := Tori.isLocalDiffeomorphAt_opens_codRestrict h₃' τ'.tube.complement mem
    exact IsLocalDiffeomorphAt.comp (hf := h₄)
      (hg := τ'.handle.old_isSmoothOpenEmbedding.isLocalDiffeomorph _)
  have Lo (a : τ.tube.complement) (ha : a.1.1 ∉ (manifoldModel (N + 1)).boundary V) :
      IsLocalDiffeomorphAt (cobordismModel (N + 1)) (cobordismModel (N + 1)) ∞ Φ
        (τ.handle.old a) := by
    refine Tori.SurgeryTrace.isLocalDiffeomorphAt_of_comp (so.isLocalDiffeomorph a) ?_
    rw [show Φ ∘ τ.handle.old = G from funext Φo]
    exact Gl a ha
  have Ld (d) : IsLocalDiffeomorphAt (cobordismModel (N + 1)) (cobordismModel (N + 1)) ∞ Φ
      (τ.handle.disc d) := by
    refine Tori.SurgeryTrace.isLocalDiffeomorphAt_of_comp (sd.isLocalDiffeomorph d) ?_
    rw [show Φ ∘ τ.handle.disc = τ'.handle.disc from funext Φd]
    exact τ'.handle.disc_isSmoothOpenEmbedding.isLocalDiffeomorph d
  have Lr (d) : IsLocalDiffeomorphAt (cobordismModel (N + 1)) (cobordismModel (N + 1)) ∞ Φ
      (τ.handle.rim d) := by
    refine Tori.SurgeryTrace.isLocalDiffeomorphAt_of_comp (sr.isLocalDiffeomorph d) ?_
    rw [show Φ ∘ τ.handle.rim = τ'.handle.rim from funext Φr]
    exact τ'.handle.rim_isSmoothOpenEmbedding.isLocalDiffeomorph d
  have Φc : Continuous Φ := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    rcases cov z with ⟨a, rfl⟩ | ⟨d, rfl⟩ | ⟨d, rfl⟩
    · refine so.isOpenEmbedding.continuousAt_iff.1 ?_
      rw [show Φ ∘ τ.handle.old = G from funext Φo]
      exact Gc.continuousAt
    · exact (Ld d).contMDiffAt.continuousAt
    · exact (Lr d).contMDiffAt.continuousAt
  have Gi : Injective G := fun a a' h => by
    have e := Subtype.ext_iff.1 (τ'.handle.old_isSmoothOpenEmbedding.isOpenEmbedding.injective h)
    obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact Subtype.ext (Prod.ext (hinj e₁) e₂)
  have od' : ∀ a d, G a = τ'.handle.disc d → τ.handle.old a = τ.handle.disc d := by
    intro a d h
    obtain ⟨hx, p, hp, e⟩ := (τ'.handle.old_eq_disc _ d.1 d.2).1 h
    exact (τ.handle.old_eq_disc a d.1 d.2).2 ⟨hx, p, hp, back a p _ e⟩
  have or' : ∀ a d, G a = τ'.handle.rim d → τ.handle.old a = τ.handle.rim d := by
    intro a d h
    obtain ⟨hx, p, hp, e⟩ := (τ'.handle.old_eq_rim _ d.1 d.2).1 h
    exact (τ.handle.old_eq_rim a d.1 d.2).2 ⟨hx, p, hp, back a p _ e⟩
  have dr' : ∀ d d', τ'.handle.disc d = τ'.handle.rim d' → τ.handle.disc d = τ.handle.rim d' :=
    fun d d' h => (τ.handle.disc_eq_rim _ _ _ _).2 ((τ'.handle.disc_eq_rim _ _ _ _).1 h)
  have Φi : Injective Φ := by
    intro z z' h
    rcases cov z with ⟨a, rfl⟩ | ⟨d, rfl⟩ | ⟨d, rfl⟩ <;>
      rcases cov z' with ⟨a', rfl⟩ | ⟨d', rfl⟩ | ⟨d', rfl⟩
    · rw [Φo, Φo] at h
      rw [Gi h]
    · rw [Φo, Φd] at h
      exact od' a d' h
    · rw [Φo, Φr] at h
      exact or' a d' h
    · rw [Φd, Φo] at h
      exact (od' a' d h.symm).symm
    · rw [Φd, Φd] at h
      rw [τ'.handle.disc_isSmoothOpenEmbedding.isOpenEmbedding.injective h]
    · rw [Φd, Φr] at h
      exact dr' d d' h
    · rw [Φr, Φo] at h
      exact (or' a' d h.symm).symm
    · rw [Φr, Φd] at h
      exact (dr' d' d h.symm).symm
    · rw [Φr, Φr] at h
      rw [τ'.handle.rim_isSmoothOpenEmbedding.isOpenEmbedding.injective h]
  refine ⟨Φ, Φc, Φi, fun a => ⟨mem a, Φo a⟩, Φd, Φr, Lo, Ld, Lr, fun z a hz hn => ?_⟩
  by_cases hr : a.1.1 ∈ range ι
  swap
  · exact Or.inl hr
  obtain ⟨v, hv⟩ := hr
  refine Or.inr ⟨v, ?_, hv⟩
  by_contra hb
  have mv : (show (cylinder V).carrier from (v, a.1.2)) ∈ τ.tube.complement := by
    rintro ⟨p, hp⟩
    refine a.2 ⟨p, ?_⟩
    have h : τ.tube.toFun (p, SmoothCobordism.halfSpaceOrigin (m + 1 + 1)) = (v, a.1.2) := hp
    change τ'.tube.toFun (p, SmoothCobordism.halfSpaceOrigin (m + 1 + 1)) = a.1
    rw [tube', h]
    exact Prod.ext hv rfl
  refine hn ⟨τ.handle.old ⟨_, mv⟩, (Φo _).trans (hz ▸ ?_)⟩
  exact congrArg τ'.handle.old (Subtype.ext (Prod.ext hv rfl))

end Novikov.WallSurgery.Normal
