module

public import Novikov.WallSurgery.Tori.Signature.ClosureDef
public import Novikov.WallSurgery.Tori.Signature.ClosureBand
public import Novikov.WallSurgery.Tori.Signature.SurgeryCobordism
public import Novikov.WallSurgery.Tori.Signature.ClosureSpace
public import Novikov.WallSurgery.Tori.Signature.ClosureFold
public import Novikov.WallSurgery.Tori.Signature.BoxSum

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

attribute [local instance] ClosedOrientedManifold.charts

variable {k n : ℕ} {y : StructureRep k n}

theorem isLocalDiffeomorphAt_of_val_eventuallyEq {E H E' H' Q X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Q]
    [ChartedSpace H Q] [TopologicalSpace X] [ChartedSpace H' X] [IsManifold J ∞ X]
    {f : Q → X} {a : Q} (hf : IsLocalDiffeomorphAt I J ∞ f a) (S : Opens X) (h : Q → S)
    (e : ∀ᶠ q in 𝓝 a, (h q).1 = f q) : IsLocalDiffeomorphAt I J ∞ h a := by
  set Φ := hf.localInverse with hΦ
  have am : a ∈ Φ.target := hf.localInverse_mem_target
  have inv (q : Q) (hq : q ∈ Φ.target) : f q ∈ Φ.source ∧ Φ (f q) = q := by
    have m : Φ.symm q ∈ Φ.source := Φ.map_target' hq
    have r : Φ (Φ.symm q) = q := Φ.right_inv' hq
    have e : f q = Φ.symm q := by
      conv_lhs => rw [← r]
      exact hf.localInverse_right_inv m
    exact ⟨e.symm ▸ m, (congrArg Φ e).trans r⟩
  have smooth (q : Q) (hq : q ∈ Φ.target) : ContMDiffAt I J ∞ f q := by
    have e : f =ᶠ[𝓝 q] Φ.symm := by
      filter_upwards [Φ.open_target.mem_nhds hq] with p hp
      have m : Φ.symm p ∈ Φ.source := Φ.map_target' hp
      have r : Φ (Φ.symm p) = p := Φ.right_inv' hp
      conv_lhs => rw [← r]
      exact hf.localInverse_right_inv m
    exact (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hq)).congr_of_eventuallyEq e
  obtain ⟨W, hW, Wo, aW⟩ := mem_nhds_iff.1 (inter_mem (Φ.open_target.mem_nhds am) e)
  have val (q : Q) (hq : q ∈ W) : (h q).1 = f q := (hW hq).2
  have To : IsOpen (Φ.source ∩ Φ ⁻¹' W) :=
    Φ.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage Φ.open_source Wo
  refine isLocalDiffeomorphAt_of_inverse (f := h) (g := fun s => Φ s.1)
    (T := Subtype.val ⁻¹' (Φ.source ∩ Φ ⁻¹' W)) Wo (To.preimage continuous_subtype_val) aW
    (fun q hq => ?_) (fun s hs => ?_) (fun q hq => ?_) ?_
  · have m := inv q (hW hq).1
    refine ⟨?_, ?_⟩
    · change (h q).1 ∈ Φ.source ∩ Φ ⁻¹' W
      rw [val q hq]
      exact ⟨m.1, by rw [mem_preimage, m.2]; exact hq⟩
    · rw [val q hq]
      exact m.2
  · refine ⟨hs.2, Subtype.ext ?_⟩
    rw [val _ hs.2]
    exact hf.localInverse_right_inv hs.1
  · refine (HomotopySphere.contMDiffAt_opens ((smooth q (hW hq).1).congr_of_eventuallyEq
      ?_)).contMDiffWithinAt
    filter_upwards [Wo.mem_nhds hq] with p hp
    exact val p hp
  · exact Φ.contMDiffOn_toFun.comp contMDiff_subtype_val.contMDiffOn fun s hs => hs.1

theorem isLocalDiffeomorphAt_opens_codRestrict {E H E' H' Q X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace Q]
    [ChartedSpace H Q] [TopologicalSpace X] [ChartedSpace H' X] [IsManifold J ∞ X]
    {f : Q → X} {a : Q} (hf : IsLocalDiffeomorphAt I J ∞ f a) (S : Opens X) (hS : ∀ q, f q ∈ S) :
    IsLocalDiffeomorphAt I J ∞ (fun q => (⟨f q, hS q⟩ : S)) a := by
  set Φ := hf.localInverse with hΦ
  have am : a ∈ Φ.target := hf.localInverse_mem_target
  have inv (q : Q) (hq : q ∈ Φ.target) : f q ∈ Φ.source ∧ Φ (f q) = q := by
    have m : Φ.symm q ∈ Φ.source := Φ.map_target' hq
    have r : Φ (Φ.symm q) = q := Φ.right_inv' hq
    have e : f q = Φ.symm q := by
      conv_lhs => rw [← r]
      exact hf.localInverse_right_inv m
    exact ⟨e.symm ▸ m, (congrArg Φ e).trans r⟩
  refine isLocalDiffeomorphAt_of_inverse (f := fun q => (⟨f q, hS q⟩ : S))
    (g := fun s => Φ s.1) (T := Subtype.val ⁻¹' Φ.source) Φ.open_target
    (Φ.open_source.preimage continuous_subtype_val) am (fun q hq => inv q hq)
    (fun s hs => ?_) (fun q hq => ?_) ?_
  · refine ⟨Φ.map_source' hs, Subtype.ext ?_⟩
    exact hf.localInverse_right_inv hs
  · have fq : f q ∈ Φ.source := (inv q hq).1
    have s : ContMDiffAt I J ∞ f q := by
      have e : f =ᶠ[𝓝 q] Φ.symm := by
        filter_upwards [Φ.open_target.mem_nhds hq] with p hp
        have m : Φ.symm p ∈ Φ.source := Φ.map_target' hp
        have r : Φ (Φ.symm p) = p := Φ.right_inv' hp
        conv_lhs => rw [← r]
        exact hf.localInverse_right_inv m
      exact (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hq)).congr_of_eventuallyEq e
    exact (HomotopySphere.contMDiffAt_opens (f := fun q => (⟨f q, hS q⟩ : S)) s).contMDiffWithinAt
  · exact Φ.contMDiffOn_toFun.comp contMDiff_subtype_val.contMDiffOn fun s hs => hs

theorem exists_manifold_two {E H A A' X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace A] [ChartedSpace H A]
    [IsManifold I ∞ A] [TopologicalSpace A'] [ChartedSpace H A'] [IsManifold I ∞ A']
    [TopologicalSpace X] [Nonempty H] (π : A ⊕ A' → X) (hπ : IsLocalHomeomorph π)
    (hs : Surjective π) (hg : ∀ a b, π a = π b → ∃ g : A ⊕ A' → A ⊕ A',
      ContMDiffAt I I ∞ g a ∧ g a = b ∧ ∀ᶠ v in 𝓝 a, π (g v) = π v) :
    ∃ (_ : ChartedSpace H X) (_ : IsManifold I ∞ X),
      IsLocalDiffeomorph I I ∞ (π ∘ Sum.inl) ∧ IsLocalDiffeomorph I I ∞ (π ∘ Sum.inr) ∧
        ∀ {E' H' Q : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
          (I' : ModelWithCorners ℝ E' H') [TopologicalSpace Q] [ChartedSpace H' Q] (j : Q → A')
          (a : Q), IsLocalDiffeomorphAt I' I ∞ j a →
            IsLocalDiffeomorphAt I' I ∞ (fun q => π (Sum.inr (j q))) a := by
  obtain ⟨cs, sm, hs', hσ⟩ := HomotopySphere.exists_manifold_of_surjective (I := I) π hπ hs hg
  have right : IsLocalDiffeomorph I I ∞ (π ∘ Sum.inr) := fun a' =>
    BoxDatum.isLocalDiffeomorph_comp_of_retraction π hs' hσ (Sum.inr : A' → A ⊕ A')
      ContMDiff.inr IsOpenEmbedding.inr (Sum.elim (fun _ => a') id)
      (contMDiff_const.sumElim contMDiff_id) (fun _ => rfl) a'
  refine ⟨cs, sm, fun a => ?_, right, fun I' _ _ j a hj => ?_⟩
  · exact BoxDatum.isLocalDiffeomorph_comp_of_retraction π hs' hσ (Sum.inl : A → A ⊕ A')
      ContMDiff.inl IsOpenEmbedding.inl (Sum.elim id fun _ => a)
      (contMDiff_id.sumElim contMDiff_const) (fun _ => rfl) a
  · exact IsLocalDiffeomorphAt.comp (hf := hj) (hg := right (j a))

theorem exists_pulled_closure {c₀ c : Cobordism y y} {m₀ : c₀.Marking}
    (C₀ : Cobordism.Closure m₀) {mc : c.Marking} (C : Cobordism.Closure mc)
    (L : c₀.data.2.manifold → c.data.2.manifold) (U : Set c₀.data.2.manifold) (hU : IsOpen U)
    (hL : ∀ p ∈ U, IsLocalDiffeomorphAt (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) ∞
      L p)
    (hinj : InjOn L U)
    {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (hrank : Module.finrank ℝ E = k + n + 1)
    {Q : Type} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    (box : Q → c₀.data.2.manifold)
    (hbox : IsLocalDiffeomorph I (manifoldModel (k + 1 + n)) ∞ box)
    (hint : ∀ a, (manifoldModel (k + 1 + n)).IsInteriorPoint (box a))
    (cover : ∀ p, p ∈ U ∨ p ∈ range box)
    (hlower : ∀ q, mc.lower q = L (m₀.lower q)) (hupper : ∀ q, mc.upper q = L (m₀.upper q))
    (hlowerU : ∀ q, m₀.lower q ∈ U) (hupperU : ∀ q, m₀.upper q ∈ U)
    (hcollar : ∀ a : collarDomain (k + 1) n (equatorBand k), (a.1.2.2 : ℝ) ≤ 1 / 8 →
      c₀.data.2.collar.toFun a ∈ U ∧
        c.data.2.collar.toFun a = L (c₀.data.2.collar.toFun a)) :
    ∃ (C₀' : Cobordism.Closure m₀) (eX : C(C₀'.glue '' U, C.manifold.space)),
      IsOpenEmbedding eX ∧ IsOpen (C₀'.glue '' U) ∧
      (∀ p (hp : p ∈ U), eX ⟨C₀'.glue p, mem_image_of_mem _ hp⟩ = C.glue (L p)) ∧
      (∀ f : C₀'.manifold.space → C.manifold.space,
        (∀ u : C₀'.glue '' U, f u.1 = eX u) → ∀ u ∈ C₀'.glue '' U,
          IsLocalDiffeomorphAt 𝓘(ℝ, Fin (k + n + 1) → ℝ) 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ f u) ∧
      IsLocalDiffeomorph I 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ (fun a => C₀'.glue (box a)) ∧
      ∀ p, C₀'.torus (C₀'.glue p) = (c₀.data.2.map p).2 := by
  classical
  have dim : k + n + 1 = k + 1 + n := by omega
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let X : Type := C₀.manifold.space
  let Y : Type := C.manifold.space
  have : CompactSpace X := C₀.manifold.compact
  have : T2Space X := C₀.manifold.hausdorff
  have : CompactSpace Y := C.manifold.compact
  have : T2Space Y := C.manifold.hausdorff
  have Xsm : IsManifold 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ X := C₀.smooth
  have Ysm : IsManifold 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ Y := C.smooth
  let g₀ : C(c₀.data.2.manifold, X) := C₀.glue
  let g₁ : C(c.data.2.manifold, Y) := C.glue
  have g0s : Surjective g₀ := C₀.surjective
  have g1s : Surjective g₁ := C.surjective
  have g0closed : IsClosedMap g₀ := g₀.continuous.isClosedMap
  have g1closed : IsClosedMap g₁ := g₁.continuous.isClosedMap
  have lowerU (q) : m₀.lower q ∈ U := hlowerU q
  have sat₀ (p p') (e : g₀ p = g₀ p') (hp : p ∈ U) : p' ∈ U := by
    rcases (C₀.glue_eq_iff p p').1 e with rfl | ⟨q, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    exacts [hp, hupperU q, hlowerU q]
  have pre₀ : g₀ ⁻¹' (g₀ '' U) = U := by
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro p ⟨p', hp', e⟩
    exact sat₀ p' p e hp'
  have Vopen : IsOpen (g₀ '' U) := by
    have e : g₀ '' U = (g₀ '' Uᶜ)ᶜ := by
      refine Subset.antisymm ?_ fun x hx => ?_
      · rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', e'⟩
        exact hp' (sat₀ p p' e'.symm hp)
      · obtain ⟨p, rfl⟩ := g0s x
        exact ⟨p, by_contra fun hp => hx ⟨p, hp, rfl⟩, rfl⟩
    rw [e]
    exact (g0closed _ hU.isClosed_compl).isOpen_compl
  have compat (p p' : c₀.data.2.manifold) (hp : p ∈ U) (hp' : p' ∈ U) :
      g₀ p = g₀ p' ↔ g₁ (L p) = g₁ (L p') := by
    rw [show g₀ p = g₀ p' ↔ Cobordism.FoldRel m₀ p p' from C₀.glue_eq_iff p p',
      show g₁ (L p) = g₁ (L p') ↔ Cobordism.FoldRel mc (L p) (L p') from C.glue_eq_iff _ _]
    constructor
    · rintro (rfl | ⟨q, ⟨a, b⟩ | ⟨a, b⟩⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨q, Or.inl ⟨by rw [a, hlower], by rw [b, hupper]⟩⟩
      · exact Or.inr ⟨q, Or.inr ⟨by rw [a, hupper], by rw [b, hlower]⟩⟩
    · rintro (e | ⟨q, ⟨a, b⟩ | ⟨a, b⟩⟩)
      · exact Or.inl (hinj hp hp' e)
      · rw [hlower] at a
        rw [hupper] at b
        exact Or.inr ⟨q, Or.inl ⟨hinj hp (hlowerU q) a, hinj hp' (hupperU q) b⟩⟩
      · rw [hupper] at a
        rw [hlower] at b
        exact Or.inr ⟨q, Or.inr ⟨hinj hp (hupperU q) a, hinj hp' (hlowerU q) b⟩⟩
  choose s hs using fun u : g₀ '' U => u.2
  let e₀ : g₀ '' U → Y := fun u => g₁ (L (s u))
  have e₀v (p) (hp : p ∈ U) : e₀ ⟨g₀ p, mem_image_of_mem _ hp⟩ = g₁ (L p) :=
    (compat _ _ (hs _).1 hp).1 (hs ⟨g₀ p, mem_image_of_mem _ hp⟩).2
  have Lmap (p) (hp : p ∈ U) : map L (𝓝 p) = 𝓝 (L p) := by
    have h : IsLocalDiffeomorphOn (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) ∞ L U :=
      fun q => hL q.1 q.2
    exact h.isLocalHomeomorphOn.map_nhds_eq hp
  have LU : IsOpen (L '' U) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨p, hp, rfl⟩
    rw [← Lmap p hp]
    exact image_mem_map (hU.mem_nhds hp)
  have gmap (p) (hp : p ∈ U) : ContinuousAt (fun v => g₁ (L v)) p :=
    g₁.continuous.continuousAt.comp (hL p hp).contMDiffAt.continuousAt
  have q0 : IsQuotientMap ((g₀ '' U).restrictPreimage g₀) :=
    (g0closed.restrictPreimage _).isQuotientMap (g₀.continuous.restrictPreimage)
      (fun u => by
        obtain ⟨p, hp⟩ := g0s u.1
        exact ⟨⟨p, show g₀ p ∈ g₀ '' U from hp.symm ▸ u.2⟩, Subtype.ext hp⟩)
  have e₀c : Continuous e₀ := by
    refine q0.continuous_iff.2 ?_
    have e : e₀ ∘ (g₀ '' U).restrictPreimage g₀ = fun p => g₁ (L p.1) := by
      funext p
      have pU : p.1 ∈ U := pre₀.subset p.2
      exact e₀v p.1 pU
    rw [e]
    refine continuous_iff_continuousAt.2 fun p => ?_
    have pU : p.1 ∈ U := pre₀.subset p.2
    exact (gmap p.1 pU).comp continuous_subtype_val.continuousAt
  have e₀inj : Injective e₀ := by
    intro u v huv
    have a := hs u
    have b := hs v
    refine Subtype.ext ?_
    rw [← a.2, ← b.2]
    exact (compat _ _ a.1 b.1).2 huv
  have sat₁ (z z') (e : g₁ z = g₁ z') (hz : z ∈ L '' U) : z' ∈ L '' U := by
    rcases (C.glue_eq_iff z z').1 e with rfl | ⟨q, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
    · exact hz
    · rw [hupper]
      exact mem_image_of_mem _ (hupperU q)
    · rw [hlower]
      exact mem_image_of_mem _ (hlowerU q)
  have range_e : range e₀ = g₁ '' (L '' U) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨u, rfl⟩
      exact ⟨_, mem_image_of_mem _ (hs u).1, rfl⟩
    · rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨_, e₀v p hp⟩
  have Wopen : IsOpen (g₁ '' (L '' U)) := by
    have e : g₁ '' (L '' U) = (g₁ '' (L '' U)ᶜ)ᶜ := by
      refine Subset.antisymm ?_ fun x hx => ?_
      · rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', e'⟩
        exact hz' (sat₁ z z' e'.symm hz)
      · obtain ⟨z, rfl⟩ := g1s x
        exact ⟨z, by_contra fun hz => hx ⟨z, hz, rfl⟩, rfl⟩
    rw [e]
    exact (g1closed _ LU.isClosed_compl).isOpen_compl
  have e₀open : IsOpenMap e₀ := by
    intro O hO
    obtain ⟨O', hO', eO⟩ := isOpen_induced_iff.1 hO
    set S : Set c₀.data.2.manifold := U ∩ g₀ ⁻¹' O' with hS
    have So : IsOpen S := hU.inter (hO'.preimage g₀.continuous)
    have img : e₀ '' O = g₁ '' (L '' S) := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨u, hu, rfl⟩
        refine ⟨_, mem_image_of_mem _ ⟨(hs u).1, ?_⟩, rfl⟩
        change g₀ (s u) ∈ O'
        rw [(hs u).2]
        rw [← eO] at hu
        exact hu
      · rintro _ ⟨_, ⟨p, ⟨hp, hpO⟩, rfl⟩, rfl⟩
        refine ⟨⟨g₀ p, mem_image_of_mem _ hp⟩, ?_, e₀v p hp⟩
        rw [← eO]
        exact hpO
    have LS : IsOpen (L '' S) := by
      refine isOpen_iff_mem_nhds.2 ?_
      rintro _ ⟨p, hp, rfl⟩
      rw [← Lmap p hp.1]
      exact image_mem_map (So.mem_nhds hp)
    have sat (z z') (e : g₁ z = g₁ z') (hz : z ∈ L '' S) : z' ∈ L '' S := by
      obtain ⟨p, hp, rfl⟩ := hz
      obtain ⟨p', hp', rfl⟩ := sat₁ _ _ e (mem_image_of_mem _ hp.1)
      refine mem_image_of_mem _ ⟨hp', ?_⟩
      have := (compat p p' hp.1 hp').2 e
      change g₀ p' ∈ O'
      rw [← this]
      exact hp.2
    have e : g₁ '' (L '' S) = (g₁ '' (L '' S)ᶜ)ᶜ := by
      refine Subset.antisymm ?_ fun x hx => ?_
      · rintro _ ⟨z, hz, rfl⟩ ⟨z', hz', e'⟩
        exact hz' (sat z z' e'.symm hz)
      · obtain ⟨z, rfl⟩ := g1s x
        exact ⟨z, by_contra fun hz => hx ⟨z, hz, rfl⟩, rfl⟩
    rw [img, e]
    exact (g1closed _ LS.isClosed_compl).isOpen_compl
  have e₀emb : IsOpenEmbedding e₀ :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap e₀c e₀inj e₀open
  have boxglue (a : Q) : IsLocalDiffeomorphAt I 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞
      (fun b => g₀ (box b)) a := by
    refine isLocalDiffeomorphAt_of_injective_mfderiv (by simpa using hrank) isOpen_univ
      (C₀.glue_smooth.comp hbox.contMDiff).contMDiffOn (mem_univ a) ?_
    have d : MDifferentiableAt (manifoldModel (k + 1 + n)) 𝓘(ℝ, Fin (k + n + 1) → ℝ) g₀ (box a) :=
      (C₀.glue_smooth (box a)).mdifferentiableAt h1
    have chain := mfderiv_comp a d ((hbox a).contMDiffAt.mdifferentiableAt h1)
    change Injective (mfderiv I 𝓘(ℝ, Fin (k + n + 1) → ℝ) (g₀ ∘ box) a)
    rw [chain]
    refine (C₀.glue_immersion (box a) fun ⟨q, e, _⟩ => ?_).comp
      (injective_mfderiv_of_localDiffeo (hbox a))
    have b : (manifoldModel (k + 1 + n)).IsBoundaryPoint (box a) := by
      have m : m₀.lower q ∈ lowerFace c₀.data.2 := m₀.range_lower ▸ mem_range_self q
      exact e ▸ m.1
    exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 b (hint a)
  have boxglue' (a : Q) (ha : box a ∈ U) : IsLocalDiffeomorphAt I 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞
      (fun b => g₁ (L (box b))) a := by
    set O : Set Q := box ⁻¹' U with hO
    have Oo : IsOpen O := hU.preimage hbox.contMDiff.continuous
    have s : ContMDiffOn I 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ (fun b => g₁ (L (box b))) O :=
      fun b hb => (C.glue_smooth.contMDiffAt.comp b
        ((hL _ hb).contMDiffAt.comp b (hbox b).contMDiffAt)).contMDiffWithinAt
    refine isLocalDiffeomorphAt_of_injective_mfderiv (by simpa using hrank) Oo s ha ?_
    have dL : IsLocalDiffeomorphAt I (manifoldModel (k + 1 + n)) ∞ (L ∘ box) a :=
      IsLocalDiffeomorphAt.comp (hf := hbox a) (hg := hL _ ha)
    have dg : MDifferentiableAt (manifoldModel (k + 1 + n)) 𝓘(ℝ, Fin (k + n + 1) → ℝ) g₁
        (L (box a)) := (C.glue_smooth _).mdifferentiableAt h1
    have chain := mfderiv_comp a (f := L ∘ box) dg (dL.contMDiffAt.mdifferentiableAt h1)
    change Injective (mfderiv I 𝓘(ℝ, Fin (k + n + 1) → ℝ) (g₁ ∘ (L ∘ box)) a)
    rw [chain]
    refine (C.glue_immersion (L (box a)) fun ⟨q, e, _⟩ => ?_).comp
      (injective_mfderiv_of_localDiffeo dL)
    have bz : (manifoldModel (k + 1 + n)).IsBoundaryPoint (L (box a)) := by
      have m : mc.lower q ∈ lowerFace c.data.2 := mc.range_lower ▸ mem_range_self q
      exact e ▸ m.1
    have nint := (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 bz
    exact nint (((hL _ ha).isInteriorPoint_iff h1).1 (hint a))
  let Ω : Opens Y := ⟨g₁ '' (L '' U), Wopen⟩
  let B : Opens X := ⟨range fun a => g₀ (box a), by
    have h : IsLocalDiffeomorph I 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ (fun a => g₀ (box a)) := boxglue
    exact h.isOpenMap.isOpen_range⟩
  have eΩ : range e₀ = (Ω : Set Y) := range_e
  let φ : g₀ '' U ≃ₜ Ω :=
    (e₀emb.isEmbedding.toHomeomorph).trans (Homeomorph.setCongr eΩ)
  have φv (u : g₀ '' U) : (φ u).1 = e₀ u := rfl
  let π₁ : Ω → X := fun z => (φ.symm z).1
  have π₁e (z : Ω) : e₀ (φ.symm z) = z.1 := by
    rw [← φv, φ.apply_symm_apply]
  have π₁v (p) (hp : p ∈ U) (z : Ω) (hz : z.1 = g₁ (L p)) : π₁ z = g₀ p := by
    have : φ.symm z = ⟨g₀ p, mem_image_of_mem _ hp⟩ := by
      refine e₀inj ?_
      rw [π₁e, hz, e₀v p hp]
    exact congrArg Subtype.val this
  have π₁open : IsOpenEmbedding π₁ :=
    Vopen.isOpenEmbedding_subtypeVal.comp φ.symm.isOpenEmbedding
  let π : Ω ⊕ B → X := Sum.elim π₁ Subtype.val
  have πlocal : IsLocalHomeomorph π := by
    refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun a => ?_
    rcases a with z | w
    · refine ⟨range Sum.inl, isOpen_range_inl.mem_nhds (mem_range_self z), ?_⟩
      have h : IsOpenEmbedding (π ∘ Sum.inl) := π₁open
      have c := h.comp (IsOpenEmbedding.inl (X := Ω) (Y := B)).isEmbedding.toHomeomorph.symm.isOpenEmbedding
      convert c using 1
      funext v
      obtain ⟨u, hu⟩ := v.2
      have e : v = (IsOpenEmbedding.inl (X := Ω) (Y := B)).isEmbedding.toHomeomorph u :=
        Subtype.ext hu.symm
      change π v.1 = π (Sum.inl ((IsOpenEmbedding.inl (X := Ω) (Y := B)).isEmbedding.toHomeomorph.symm v))
      rw [e, Homeomorph.symm_apply_apply]
      rfl
    · refine ⟨range Sum.inr, isOpen_range_inr.mem_nhds (mem_range_self w), ?_⟩
      have h : IsOpenEmbedding (π ∘ Sum.inr) := B.isOpen.isOpenEmbedding_subtypeVal
      have c := h.comp (IsOpenEmbedding.inr (X := Ω) (Y := B)).isEmbedding.toHomeomorph.symm.isOpenEmbedding
      convert c using 1
      funext v
      obtain ⟨u, hu⟩ := v.2
      have e : v = (IsOpenEmbedding.inr (X := Ω) (Y := B)).isEmbedding.toHomeomorph u :=
        Subtype.ext hu.symm
      change π v.1 = π (Sum.inr ((IsOpenEmbedding.inr (X := Ω) (Y := B)).isEmbedding.toHomeomorph.symm v))
      rw [e, Homeomorph.symm_apply_apply]
      rfl
  have πsurj : Surjective π := fun x => by
    obtain ⟨p, rfl⟩ := g0s x
    rcases cover p with hp | ⟨a, rfl⟩
    · exact ⟨Sum.inl ⟨g₁ (L p), mem_image_of_mem _ (mem_image_of_mem _ hp)⟩,
        π₁v p hp _ rfl⟩
    · exact ⟨Sum.inr ⟨_, a, rfl⟩, rfl⟩
  have overlapS (z : Ω) (w : B) (e : π₁ z = w.1) :
      (∃ g : Ω → B, ContMDiffAt 𝓘(ℝ, Fin (k + n + 1) → ℝ) 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ g z ∧
        g z = w ∧ ∀ᶠ v in 𝓝 z, (g v).1 = π₁ v) ∧
      ∃ g : B → Ω, ContMDiffAt 𝓘(ℝ, Fin (k + n + 1) → ℝ) 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ g w ∧
        g w = z ∧ ∀ᶠ v in 𝓝 w, π₁ (g v) = v.1 := by
    obtain ⟨a, ha⟩ := w.2
    have wV : w.1 ∈ g₀ '' U := e ▸ (φ.symm z).2
    have aU : box a ∈ U := by
      have : box a ∈ g₀ ⁻¹' (g₀ '' U) := by
        change g₀ (box a) ∈ g₀ '' U
        rw [show g₀ (box a) = w.1 from ha]
        exact wV
      rwa [pre₀] at this
    have zv : z.1 = g₁ (L (box a)) := by
      rw [← π₁e z]
      have : φ.symm z = ⟨g₀ (box a), mem_image_of_mem _ aU⟩ :=
        Subtype.ext (e.trans ha.symm)
      rw [this, e₀v _ aU]
    set h₀ := boxglue a with hh₀
    set h₁ := boxglue' a aU with hh₁
    let f₀ : X → Q := h₀.localInverse
    let f₁ : Y → Q := h₁.localInverse
    have o₀ : IsOpen h₀.localInverse.source := h₀.localInverse_open_source
    have o₁ : IsOpen h₁.localInverse.source := h₁.localInverse_open_source
    have w0 : w.1 = g₀ (box a) := ha.symm
    have s₀ : g₀ (box a) ∈ h₀.localInverse.source := h₀.localInverse_mem_source
    have s₁ : g₁ (L (box a)) ∈ h₁.localInverse.source := h₁.localInverse_mem_source
    have v₀ : f₀ (g₀ (box a)) = a := h₀.localInverse_left_inv h₀.localInverse_mem_target
    have v₁ : f₁ (g₁ (L (box a))) = a := h₁.localInverse_left_inv h₁.localInverse_mem_target
    have UQ : IsOpen (box ⁻¹' U) := hU.preimage hbox.contMDiff.continuous
    have fc₀ : ContMDiffAt 𝓘(ℝ, Fin (k + n + 1) → ℝ) I ∞ f₀ (g₀ (box a)) :=
      h₀.contMDiffAt_localInverse
    have fc₁ : ContMDiffAt 𝓘(ℝ, Fin (k + n + 1) → ℝ) I ∞ f₁ (g₁ (L (box a))) :=
      h₁.contMDiffAt_localInverse
    constructor
    · let g : Ω → B := fun v => ⟨g₀ (box (f₁ v.1)), _, rfl⟩
      have vz : ContinuousAt (Subtype.val : Ω → Y) z := continuous_subtype_val.continuousAt
      have valz : f₁ z.1 = a := by rw [zv, v₁]
      refine ⟨g, ?_, ?_, ?_⟩
      · refine HomotopySphere.contMDiffAt_opens ?_
        have c1 : ContMDiffAt 𝓘(ℝ, Fin (k + n + 1) → ℝ) I ∞ (fun v : Ω => f₁ v.1) z :=
          ContMDiffAt.comp (g := f₁) (f := Subtype.val) z (zv.symm ▸ fc₁)
            contMDiff_subtype_val.contMDiffAt
        exact ContMDiffAt.comp (g := fun b => g₀ (box b)) (f := fun v : Ω => f₁ v.1) z
          (boxglue (f₁ z.1)).contMDiffAt c1
      · exact Subtype.ext (show g₀ (box (f₁ z.1)) = w.1 by rw [valz, w0])
      · have n1 : ∀ᶠ v : Ω in 𝓝 z, v.1 ∈ h₁.localInverse.source :=
          vz.preimage_mem_nhds (o₁.mem_nhds (zv ▸ s₁))
        have n2 : ∀ᶠ v : Ω in 𝓝 z, box (f₁ v.1) ∈ U := by
          have c : ContinuousAt (fun v : Ω => f₁ v.1) z :=
            ContinuousAt.comp (g := f₁) (f := Subtype.val) (x := z) (zv.symm ▸ fc₁.continuousAt) vz
          refine c.preimage_mem_nhds (UQ.mem_nhds ?_)
          change box (f₁ z.1) ∈ U
          rw [valz]
          exact aU
        filter_upwards [n1, n2] with v h1' h2'
        have r : g₁ (L (box (f₁ v.1))) = v.1 := h₁.localInverse_right_inv h1'
        exact (π₁v _ h2' v r.symm).symm
    · have vw : ContinuousAt (Subtype.val : B → X) w := continuous_subtype_val.continuousAt
      have valw : f₀ w.1 = a := by rw [w0, v₀]
      have zΩ : z.1 ∈ Ω := z.2
      classical
      let g : B → Ω := fun v =>
        if m : g₁ (L (box (f₀ v.1))) ∈ Ω then ⟨_, m⟩ else z
      have n0 : ∀ᶠ v : B in 𝓝 w, v.1 ∈ h₀.localInverse.source :=
        vw.preimage_mem_nhds (o₀.mem_nhds (w0 ▸ s₀))
      have n2 : ∀ᶠ v : B in 𝓝 w, box (f₀ v.1) ∈ U := by
        have c : ContinuousAt (fun v : B => f₀ v.1) w :=
          ContinuousAt.comp (g := f₀) (f := Subtype.val) (x := w) (w0.symm ▸ fc₀.continuousAt) vw
        refine c.preimage_mem_nhds (UQ.mem_nhds ?_)
        change box (f₀ w.1) ∈ U
        rw [valw]
        exact aU
      have gv : ∀ᶠ v : B in 𝓝 w, (g v).1 = g₁ (L (box (f₀ v.1))) := by
        filter_upwards [n2] with v hv
        simp only [g, dite_eq_left (show g₁ (L (box (f₀ v.1))) ∈ Ω from
          mem_image_of_mem _ (mem_image_of_mem _ hv))]
      refine ⟨g, ?_, ?_, ?_⟩
      · refine HomotopySphere.contMDiffAt_opens (ContMDiffAt.congr_of_eventuallyEq ?_ gv)
        have c0 : ContMDiffAt 𝓘(ℝ, Fin (k + n + 1) → ℝ) I ∞ (fun v : B => f₀ v.1) w :=
          ContMDiffAt.comp (g := f₀) (f := Subtype.val) w (w0.symm ▸ fc₀)
            contMDiff_subtype_val.contMDiffAt
        exact ContMDiffAt.comp (g := fun b => g₁ (L (box b))) (f := fun v : B => f₀ v.1) w
          (boxglue' (f₀ w.1) (valw.symm ▸ aU)).contMDiffAt c0
      · have m : g₁ (L (box (f₀ w.1))) ∈ Ω := by
          rw [valw]
          exact mem_image_of_mem _ (mem_image_of_mem _ aU)
        refine Subtype.ext ?_
        simp only [g, dite_eq_left m]
        rw [valw, zv]
      · filter_upwards [n0, n2, gv] with v h0' h2' h3
        have r : g₀ (box (f₀ v.1)) = v.1 := h₀.localInverse_right_inv h0'
        rw [π₁v _ h2' (g v) h3, r]
  have transitions (a b : Ω ⊕ B) (hab : π a = π b) :
      ∃ g : Ω ⊕ B → Ω ⊕ B, ContMDiffAt 𝓘(ℝ, Fin (k + n + 1) → ℝ) 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ g a ∧
        g a = b ∧ ∀ᶠ v in 𝓝 a, π (g v) = π v := by
    have inlm (z : Ω) : map (Sum.inl : Ω → Ω ⊕ B) (𝓝 z) = 𝓝 (Sum.inl z) :=
      (IsOpenEmbedding.inl).map_nhds_eq z
    have inrm (w : B) : map (Sum.inr : B → Ω ⊕ B) (𝓝 w) = 𝓝 (Sum.inr w) :=
      (IsOpenEmbedding.inr).map_nhds_eq w
    rcases a with z | w <;> rcases b with z' | w'
    · have e : z = z' := π₁open.injective hab
      exact ⟨id, contMDiffAt_id, congrArg Sum.inl e, Eventually.of_forall fun _ => rfl⟩
    · obtain ⟨g, gs, gz, ge⟩ := (overlapS z w' hab).1
      refine ⟨Sum.elim (fun v => Sum.inr (g v)) (fun _ => Sum.inr w'), ?_, congrArg Sum.inr gz, ?_⟩
      · have back : ContMDiff 𝓘(ℝ, Fin (k + n + 1) → ℝ) 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞
            (Sum.elim (id : Ω → Ω) fun _ : B => z) := contMDiff_id.sumElim contMDiff_const
        have c : ContMDiffAt 𝓘(ℝ, Fin (k + n + 1) → ℝ) 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞
            (fun v => (Sum.inr (g v) : Ω ⊕ B)) (Sum.elim (id : Ω → Ω) (fun _ : B => z)
              (Sum.inl z)) := ContMDiff.inr.contMDiffAt.comp z gs
        refine (c.comp (Sum.inl z : Ω ⊕ B) back.contMDiffAt).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_range_inl.mem_nhds (mem_range_self z)] with v hv
        obtain ⟨u, rfl⟩ := hv
        rfl
      · rw [← inlm, eventually_map]
        filter_upwards [ge] with v hv
        exact hv
    · obtain ⟨g, gs, gw, ge⟩ := (overlapS z' w hab.symm).2
      refine ⟨Sum.elim (fun _ => Sum.inl z') (fun v => Sum.inl (g v)), ?_, congrArg Sum.inl gw, ?_⟩
      · have back : ContMDiff 𝓘(ℝ, Fin (k + n + 1) → ℝ) 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞
            (Sum.elim (fun _ : Ω => w) (id : B → B)) := contMDiff_const.sumElim contMDiff_id
        have c : ContMDiffAt 𝓘(ℝ, Fin (k + n + 1) → ℝ) 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞
            (fun v => (Sum.inl (g v) : Ω ⊕ B)) (Sum.elim (fun _ : Ω => w) (id : B → B)
              (Sum.inr w)) := ContMDiff.inl.contMDiffAt.comp w gs
        refine (c.comp (Sum.inr w : Ω ⊕ B) back.contMDiffAt).congr_of_eventuallyEq ?_
        filter_upwards [isOpen_range_inr.mem_nhds (mem_range_self w)] with v hv
        obtain ⟨u, rfl⟩ := hv
        rfl
      · rw [← inrm, eventually_map]
        filter_upwards [ge] with v hv
        exact hv
    · have e : w = w' := Subtype.ext hab
      exact ⟨id, contMDiffAt_id, congrArg Sum.inr e, Eventually.of_forall fun _ => rfl⟩
  have : Nonempty (Fin (k + n + 1) → ℝ) := ⟨0⟩
  have jloc (a : Q) : IsLocalDiffeomorphAt I 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞
      (fun b => (⟨g₀ (box b), b, rfl⟩ : B)) a :=
    isLocalDiffeomorphAt_opens_codRestrict (boxglue a) B fun b => ⟨b, rfl⟩
  obtain ⟨cs, sm, π₁diff, inrdiff, jcomp⟩ := exists_manifold_two (I := 𝓘(ℝ, Fin (k + n + 1) → ℝ))
    π πlocal πsurj transitions
  let M' : ClosedOrientedManifold.{0} (k + n + 1) :=
    { space := C₀.manifold.space
      hausdorff := C₀.manifold.hausdorff
      compact := C₀.manifold.compact
      secondCountable := C₀.manifold.secondCountable
      charts := cs
      fundamentalClass := C₀.manifold.fundamentalClass
      localOrientation := C₀.manifold.localOrientation }
  have M'sm : PontryaginDef.IsSmoothAtlas M' := sm
  have d₁ : IsLocalDiffeomorph 𝓘(ℝ, Fin (k + n + 1) → ℝ) 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞
      (show Ω → M'.space from π₁) := π₁diff
  have interiorBox (p : c₀.data.2.manifold) (hp : p ∈ range box) :
      ContMDiffAt (manifoldModel (k + 1 + n)) 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞
        (show c₀.data.2.manifold → M'.space from g₀) p ∧
      Injective (mfderiv (manifoldModel (k + 1 + n)) 𝓘(ℝ, Fin (k + n + 1) → ℝ)
        (show c₀.data.2.manifold → M'.space from g₀) p) := by
    obtain ⟨a, rfl⟩ := hp
    have jd : IsLocalDiffeomorphAt I 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞
        (show Q → M'.space from fun b => g₀ (box b)) a :=
      jcomp I _ a (jloc a)
    have b := hbox a
    have li : ContMDiffAt (manifoldModel (k + 1 + n)) I ∞ b.localInverse (box a) :=
      b.contMDiffAt_localInverse
    have ev : (show c₀.data.2.manifold → M'.space from g₀) =ᶠ[𝓝 (box a)]
        (show Q → M'.space from fun b => g₀ (box b)) ∘ b.localInverse := by
      filter_upwards [b.localInverse_eventuallyEq_right] with p hp
      change g₀ p = g₀ (box (b.localInverse p))
      rw [show box (b.localInverse p) = p from hp]
    have v : b.localInverse (box a) = a := b.localInverse_left_inv b.localInverse_mem_target
    have jd' : IsLocalDiffeomorphAt I 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞
        (show Q → M'.space from fun b => g₀ (box b)) (b.localInverse (box a)) := v.symm ▸ jd
    have c := jd'.contMDiffAt.comp (box a) li
    refine ⟨c.congr_of_eventuallyEq ev, ?_⟩
    rw [ev.mfderiv_eq, mfderiv_comp (box a) (jd'.contMDiffAt.mdifferentiableAt h1)
      (li.mdifferentiableAt h1)]
    refine (injective_mfderiv_of_localDiffeo jd').comp ?_
    exact injective_mfderiv_of_localDiffeo b.localInverse_isLocalDiffeomorphAt
  have outer (p : c₀.data.2.manifold) (hp : p ∈ U) :
      (show c₀.data.2.manifold → M'.space from g₀) =ᶠ[𝓝 p]
        (show Ω → M'.space from π₁) ∘ (fun v => if m : g₁ (L v) ∈ Ω then ⟨_, m⟩ else
          ⟨g₁ (L p), mem_image_of_mem _ (mem_image_of_mem _ hp)⟩) := by
    filter_upwards [hU.mem_nhds hp] with v hv
    have m : g₁ (L v) ∈ Ω := mem_image_of_mem _ (mem_image_of_mem _ hv)
    change g₀ v = π₁ (dite _ _ _)
    rw [dite_eq_left m]
    exact (π₁v v hv _ rfl).symm
  have outerSmooth (p : c₀.data.2.manifold) (hp : p ∈ U) :
      ContMDiffAt (manifoldModel (k + 1 + n)) 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞
        (fun v => if m : g₁ (L v) ∈ Ω then (⟨_, m⟩ : Ω) else
          ⟨g₁ (L p), mem_image_of_mem _ (mem_image_of_mem _ hp)⟩) p ∧
      ∀ᶠ v in 𝓝 p, ((if m : g₁ (L v) ∈ Ω then (⟨_, m⟩ : Ω) else
          ⟨g₁ (L p), mem_image_of_mem _ (mem_image_of_mem _ hp)⟩).1 : Y) = g₁ (L v) := by
    have val : ∀ᶠ v in 𝓝 p, ((if m : g₁ (L v) ∈ Ω then (⟨_, m⟩ : Ω) else
          ⟨g₁ (L p), mem_image_of_mem _ (mem_image_of_mem _ hp)⟩).1 : Y) = g₁ (L v) := by
      filter_upwards [hU.mem_nhds hp] with v hv
      rw [dite_eq_left (show g₁ (L v) ∈ Ω from
        mem_image_of_mem _ (mem_image_of_mem _ hv))]
    refine ⟨HomotopySphere.contMDiffAt_opens (ContMDiffAt.congr_of_eventuallyEq ?_ val), val⟩
    exact C.glue_smooth.contMDiffAt.comp p (hL p hp).contMDiffAt
  have smooth' : ContMDiff (manifoldModel (k + 1 + n)) 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞
      (show c₀.data.2.manifold → M'.space from g₀) := fun p => by
    rcases cover p with hp | hp
    · have c := (d₁ _).contMDiffAt.comp p (outerSmooth p hp).1
      exact c.congr_of_eventuallyEq (outer p hp)
    · exact (interiorBox p hp).1
  have immersion' (p : c₀.data.2.manifold) (hp : ¬∃ q, m₀.lower q = p ∧ m₀.upper q = p) :
      Injective (mfderiv (manifoldModel (k + 1 + n)) 𝓘(ℝ, Fin (k + n + 1) → ℝ)
        (show c₀.data.2.manifold → M'.space from g₀) p) := by
    rcases cover p with hpU | hpB
    swap
    · exact (interiorBox p hpB).2
    set s : c₀.data.2.manifold → Ω := fun v => if m : g₁ (L v) ∈ Ω then ⟨_, m⟩ else
      ⟨g₁ (L p), mem_image_of_mem _ (mem_image_of_mem _ hpU)⟩ with hs
    have sm' : MDifferentiableAt (manifoldModel (k + 1 + n)) 𝓘(ℝ, Fin (k + n + 1) → ℝ) s p :=
      (outerSmooth p hpU).1.mdifferentiableAt h1
    rw [(outer p hpU).mfderiv_eq,
      mfderiv_comp p ((d₁ _).contMDiffAt.mdifferentiableAt h1) sm']
    refine (injective_mfderiv_of_localDiffeo (d₁ _)).comp ?_
    have valsmooth : MDifferentiableAt 𝓘(ℝ, Fin (k + n + 1) → ℝ) 𝓘(ℝ, Fin (k + n + 1) → ℝ)
        (Subtype.val : Ω → Y) (s p) := (contMDiff_subtype_val (n := ∞)).mdifferentiableAt h1
    have ev : (Subtype.val ∘ s) =ᶠ[𝓝 p] (g₁ ∘ L) := (outerSmooth p hpU).2
    have dL : MDifferentiableAt (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) L p :=
      (hL p hpU).contMDiffAt.mdifferentiableAt h1
    have dg : MDifferentiableAt (manifoldModel (k + 1 + n)) 𝓘(ℝ, Fin (k + n + 1) → ℝ) g₁ (L p) :=
      (C.glue_smooth _).mdifferentiableAt h1
    have inj : Injective (mfderiv (manifoldModel (k + 1 + n)) 𝓘(ℝ, Fin (k + n + 1) → ℝ)
        (g₁ ∘ L) p) := by
      rw [mfderiv_comp p dg dL]
      refine (C.glue_immersion (L p) fun ⟨q, a, b⟩ => hp ⟨q, ?_, ?_⟩).comp
        (injective_mfderiv_of_localDiffeo (hL p hpU))
      · rw [hlower] at a
        exact hinj (hlowerU q) hpU a
      · rw [hupper] at b
        exact hinj (hupperU q) hpU b
    have chain := mfderiv_comp p valsmooth sm'
    rw [ev.mfderiv_eq] at chain
    intro a b e
    have c2 := fun v => DFunLike.congr_fun chain v
    exact inj ((c2 a).trans ((congrArg (mfderiv 𝓘(ℝ, Fin (k + n + 1) → ℝ)
      𝓘(ℝ, Fin (k + n + 1) → ℝ) (Subtype.val : Ω → Y) (s p)) e).trans (c2 b).symm))
  have gs : Surjective (show c₀.data.2.manifold → M'.space from g₀) := g0s
  have corner' : ∃ (Ψ : HandleSphere k × (Fin n → ℝ) × ℂ → M'.space) (δ : ℝ), 0 < δ ∧
      (∀ z : HandleSphere k × (Fin n → ℝ) × ℂ, ‖z.2.2‖ < δ ^ 2 →
        IsLocalDiffeomorphAt ((𝓡 (k - 1)).prod ((𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, ℂ)))
          𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ Ψ z) ∧
      ∀ (v : HandleSphere k) (t : Fin n → ℝ) (α : ℝ)
        (a : collarDomain (k + 1) n (equatorBand k)),
        a.1.1 = cornerPoint v α → a.1.2.1 = t → α ^ 2 + (a.1.2.2 : ℝ) ^ 2 < δ ^ 2 →
          Ψ (v, t, ((α : ℂ) + (a.1.2.2 : ℝ) * Complex.I) ^ 2) = g₀ (c₀.data.2.collar.toFun a) := by
    obtain ⟨Ψ, δ, δpos, Ψlocal, Ψval⟩ := C.corner
    set δ₀ := min δ (1 / 8) with hδ₀
    have δ₀pos : 0 < δ₀ := lt_min δpos (by norm_num)
    have δ₀δ : δ₀ ≤ δ := min_le_left _ _
    have δ₀8 : δ₀ ≤ 1 / 8 := min_le_right _ _
    have point (v : HandleSphere k) (t : Fin n → ℝ) (α : ℝ)
        (a : collarDomain (k + 1) n (equatorBand k)) (h1' : a.1.1 = cornerPoint v α)
        (h2' : a.1.2.1 = t) (h3 : α ^ 2 + (a.1.2.2 : ℝ) ^ 2 < δ₀ ^ 2) :
        Ψ (v, t, ((α : ℂ) + (a.1.2.2 : ℝ) * Complex.I) ^ 2) = g₁ (L (c₀.data.2.collar.toFun a)) ∧
          c₀.data.2.collar.toFun a ∈ U := by
      have s0 : (0 : ℝ) ≤ a.1.2.2 := a.1.2.2.2.1
      have small : (a.1.2.2 : ℝ) ≤ 1 / 8 := by
        have : (a.1.2.2 : ℝ) ^ 2 < δ₀ ^ 2 := lt_of_le_of_lt (le_add_of_nonneg_left (sq_nonneg _)) h3
        have := abs_lt_of_sq_lt_sq this δ₀pos.le
        rw [abs_of_nonneg s0] at this
        exact this.le.trans δ₀8
      have big : α ^ 2 + (a.1.2.2 : ℝ) ^ 2 < δ ^ 2 :=
        lt_of_lt_of_le h3 (pow_le_pow_left₀ δ₀pos.le δ₀δ 2)
      obtain ⟨mem, eq⟩ := hcollar a small
      refine ⟨?_, mem⟩
      rw [Ψval v t α a h1' h2' big, eq]
    have inside (z : HandleSphere k × (Fin n → ℝ) × ℂ) (hz : ‖z.2.2‖ < δ₀ ^ 2) : Ψ z ∈ Ω := by
      obtain ⟨v, t, ζ⟩ := z
      set w := upperRoot ζ with hw
      have sq : w ^ 2 = ζ := upperRoot_sq ζ
      have im : 0 ≤ w.im := upperRoot_im ζ
      have nw : ‖w‖ ^ 2 = ‖ζ‖ := by rw [← norm_pow, sq]
      have small : ‖w‖ < δ₀ := by
        have : ‖w‖ ^ 2 < δ₀ ^ 2 := by rw [nw]; exact hz
        have := abs_lt_of_sq_lt_sq this δ₀pos.le
        rwa [abs_norm] at this
      have re : |w.re| < δ₀ := lt_of_le_of_lt (Complex.abs_re_le_norm w) small
      have im' : w.im < δ₀ :=
        lt_of_le_of_lt (le_trans (le_abs_self _) (Complex.abs_im_le_norm w)) small
      have band : cornerPoint v w.re ∈ equatorBand k :=
        cornerPoint_mem_band v (le_trans re.le (le_trans δ₀8 (by norm_num)))
      let a : collarDomain (k + 1) n (equatorBand k) :=
        ⟨(cornerPoint v w.re, t, ⟨w.im, im, by linarith⟩), band, by
          change w.im < 1
          linarith⟩
      have eq : ((w.re : ℂ) + (w.im : ℝ) * Complex.I) ^ 2 = ζ := by rw [Complex.re_add_im, sq]
      have bound : w.re ^ 2 + w.im ^ 2 < δ₀ ^ 2 := by
        have : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          ring
        rw [this, nw]
        exact hz
      obtain ⟨val, mem⟩ := point v t w.re a rfl rfl bound
      change Ψ (v, t, ((w.re : ℂ) + (w.im : ℝ) * Complex.I) ^ 2) = _ at val
      rw [eq] at val
      rw [val]
      exact mem_image_of_mem _ (mem_image_of_mem _ mem)
    by_cases emp : IsEmpty (HandleSphere k × (Fin n → ℝ) × ℂ)
    · exact ⟨fun z => (emp.false z).elim, 1, one_pos, fun z => (emp.false z).elim,
        fun v t _ _ _ _ _ => (emp.false (v, t, 0)).elim⟩
    obtain ⟨z₀⟩ := not_isEmpty_iff.1 emp
    have z₁ : ‖((0 : ℂ))‖ < δ₀ ^ 2 := by
      rw [norm_zero]
      positivity
    let w₀ : Ω := ⟨Ψ (z₀.1, z₀.2.1, 0), inside _ z₁⟩
    let Ψ' : HandleSphere k × (Fin n → ℝ) × ℂ → Ω := fun z =>
      if m : Ψ z ∈ Ω then ⟨_, m⟩ else w₀
    have Ψ'v (z) (hz : ‖z.2.2‖ < δ₀ ^ 2) : (Ψ' z).1 = Ψ z := by
      simp only [Ψ', dite_eq_left (inside z hz)]
    refine ⟨fun z => π₁ (Ψ' z), δ₀, δ₀pos, fun z hz => ?_, fun v t α a h1' h2' h3 => ?_⟩
    · have o : IsOpen {z : HandleSphere k × (Fin n → ℝ) × ℂ | ‖z.2.2‖ < δ₀ ^ 2} :=
        isOpen_lt (continuous_snd.comp continuous_snd).norm continuous_const
      have l : IsLocalDiffeomorphAt ((𝓡 (k - 1)).prod ((𝓘(ℝ, Fin n → ℝ)).prod 𝓘(ℝ, ℂ)))
          𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ Ψ' z := by
        refine isLocalDiffeomorphAt_of_val_eventuallyEq (Ψlocal z ?_) Ω Ψ' ?_
        · exact lt_of_lt_of_le hz (pow_le_pow_left₀ δ₀pos.le δ₀δ 2)
        · filter_upwards [o.mem_nhds hz] with u hu
          exact Ψ'v u hu
      exact IsLocalDiffeomorphAt.comp (hf := l) (hg := d₁ (Ψ' z))
    · obtain ⟨val, mem⟩ := point v t α a h1' h2' h3
      have bound : ‖((α : ℂ) + (a.1.2.2 : ℝ) * Complex.I) ^ 2‖ < δ₀ ^ 2 := by
        rw [norm_pow, Complex.sq_norm, Complex.normSq_add_mul_I]
        exact h3
      exact π₁v _ mem _ ((Ψ'v _ bound).trans val)
  let C₀' : Cobordism.Closure m₀ :=
    { manifold := M'
      smooth := M'sm
      glue := ⟨show c₀.data.2.manifold → M'.space from g₀, g₀.continuous⟩
      surjective := C₀.surjective
      glue_eq_iff := C₀.glue_eq_iff
      glue_smooth := smooth'
      glue_immersion := immersion'
      corner := corner'
      torus := C₀.torus
      torus_glue := C₀.torus_glue
      fundamental := C₀.fundamental }
  let eX : C(g₀ '' U, Y) := ⟨e₀, e₀c⟩
  have inverseAt (u : X) (hu : u ∈ g₀ '' U) (f : M'.space → Y)
      (hf : ∀ v : g₀ '' U, f v.1 = e₀ v) :
      IsLocalDiffeomorphAt 𝓘(ℝ, Fin (k + n + 1) → ℝ) 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ f u := by
    have val (z : Ω) : f (π₁ z) = z.1 := by
      have m : π₁ z ∈ g₀ '' U := (φ.symm z).2
      exact (hf ⟨π₁ z, m⟩).trans (π₁e z)
    have range_π₁ (x : X) (hx : x ∈ g₀ '' U) : x = π₁ (φ ⟨x, hx⟩) :=
      (congrArg Subtype.val (φ.symm_apply_apply ⟨x, hx⟩)).symm
    have smooth (x : X) (hx : x ∈ g₀ '' U) : ContMDiffAt 𝓘(ℝ, Fin (k + n + 1) → ℝ)
        𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ (show M'.space → Y from f) x := by
      set z := φ ⟨x, hx⟩ with hz
      have xz : x = π₁ z := range_π₁ x hx
      have d := d₁ z
      have li := d.contMDiffAt_localInverse
      have ev : (show M'.space → Y from f) =ᶠ[𝓝 (show M'.space from π₁ z)]
          (Subtype.val : Ω → Y) ∘ d.localInverse := by
        filter_upwards [d.localInverse_eventuallyEq_right] with v hv
        have e : π₁ (d.localInverse v) = v := hv
        calc f v = f (π₁ (d.localInverse v)) := by rw [e]
          _ = (d.localInverse v).1 := val _
      rw [xz]
      exact (contMDiff_subtype_val.contMDiffAt.comp _ li).congr_of_eventuallyEq ev
    have um : u = π₁ (φ ⟨u, hu⟩) := range_π₁ u hu
    let g : Y → M'.space := fun w => if m : w ∈ Ω then π₁ ⟨w, m⟩ else u
    have gv (z : Ω) : g z.1 = π₁ z := by
      simp only [g, dite_eq_left z.2]
    refine isLocalDiffeomorphAt_of_inverse (f := f) (g := g) (S := g₀ '' U)
      (T := (Ω : Set Y)) Vopen Ω.isOpen hu (fun x hx => ?_) (fun w hw => ?_)
      (fun x hx => (smooth x hx).contMDiffWithinAt) (fun w hw => ?_)
    · have e : f x = (φ ⟨x, hx⟩).1 := by
        conv_lhs => rw [range_π₁ x hx]
        exact val _
      refine ⟨e.symm ▸ (φ ⟨x, hx⟩).2, ?_⟩
      rw [e, gv]
      exact (range_π₁ x hx).symm
    · have e := gv ⟨w, hw⟩
      change g w = _ at e
      refine ⟨e.symm ▸ (φ.symm ⟨w, hw⟩).2, ?_⟩
      rw [e]
      exact val ⟨w, hw⟩
    · refine ContMDiffAt.contMDiffWithinAt ?_
      have c : ContMDiffAt 𝓘(ℝ, Fin (k + n + 1) → ℝ) 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞
          (fun v : Ω => π₁ v) (⟨w, hw⟩ : Ω) := (d₁ _).contMDiffAt
      let r : Y → Ω := fun v => if m : v ∈ Ω then ⟨v, m⟩ else ⟨w, hw⟩
      have rv : ∀ᶠ v in 𝓝 w, (r v).1 = v := by
        filter_upwards [Ω.isOpen.mem_nhds hw] with v hv
        simp only [r, dite_eq_left (show v ∈ Ω from hv)]
      have rs : ContMDiffAt 𝓘(ℝ, Fin (k + n + 1) → ℝ) 𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ r w :=
        HomotopySphere.contMDiffAt_opens (contMDiffAt_id.congr_of_eventuallyEq rv)
      have rw' : r w = ⟨w, hw⟩ := by simp only [r, dite_eq_left (show w ∈ Ω from hw)]
      refine ((rw'.symm ▸ c : ContMDiffAt 𝓘(ℝ, Fin (k + n + 1) → ℝ)
        𝓘(ℝ, Fin (k + n + 1) → ℝ) ∞ (fun v : Ω => π₁ v) (r w)).comp w rs).congr_of_eventuallyEq ?_
      filter_upwards [Ω.isOpen.mem_nhds hw] with v hv
      simp only [g, r, comp_apply, dite_eq_left (show v ∈ Ω from hv)]
  refine ⟨C₀', eX, e₀emb, Vopen, e₀v, fun f hf u hu => inverseAt u hu f hf, fun a => ?_,
    C₀.torus_glue⟩
  exact jcomp I _ a (jloc a)

end Novikov.WallSurgery.Tori
