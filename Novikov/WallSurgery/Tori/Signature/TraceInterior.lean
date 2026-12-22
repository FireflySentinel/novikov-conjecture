module

public import Novikov.WallSurgery.Tori.Signature.TraceSpace
public import Novikov.HomotopySphere.EvenSurgery.Spheres

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori.SurgeryTrace

open SmoothCobordism (closedModel)

attribute [local instance] ClosedOrientedManifold.charts instHausdorffSheet instCompactSheet
  instSecondCountableSheet

section Sum

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {A B C : Type*} [TopologicalSpace A] [ChartedSpace H A]
  [TopologicalSpace B] [ChartedSpace H B] [TopologicalSpace C] [ChartedSpace H C] [Nonempty H]

omit [Nonempty H] in
theorem isLocalDiffeomorphAt_inl (a : A) :
    IsLocalDiffeomorphAt I I ∞ (Sum.inl : A → A ⊕ B) a := by
  refine isLocalDiffeomorphAt_of_inverse (g := Sum.elim id fun _ => a) (S := univ)
    (T := range (Sum.inl : A → A ⊕ B)) isOpen_univ isOpen_range_inl (mem_univ a)
    (fun x _ => ⟨mem_range_self x, rfl⟩) ?_ ContMDiff.inl.contMDiffOn
    (contMDiff_id.sumElim contMDiff_const).contMDiffOn
  rintro _ ⟨x, rfl⟩
  exact ⟨mem_univ _, rfl⟩

omit [Nonempty H] in
theorem isLocalDiffeomorphAt_inr (b : B) :
    IsLocalDiffeomorphAt I I ∞ (Sum.inr : B → A ⊕ B) b := by
  refine isLocalDiffeomorphAt_of_inverse (g := Sum.elim (fun _ => b) id) (S := univ)
    (T := range (Sum.inr : B → A ⊕ B)) isOpen_univ isOpen_range_inr (mem_univ b)
    (fun x _ => ⟨mem_range_self x, rfl⟩) ?_ ContMDiff.inr.contMDiffOn
    (contMDiff_const.sumElim contMDiff_id).contMDiffOn
  rintro _ ⟨x, rfl⟩
  exact ⟨mem_univ _, rfl⟩

omit [Nonempty H] in
theorem contMDiffAt_sum_inl {g : A ⊕ B → C} {a : A}
    (h : ContMDiffAt I I ∞ (g ∘ Sum.inl) a) : ContMDiffAt I I ∞ g (Sum.inl a) := by
  have back : ContMDiff I I ∞ (Sum.elim (id : A → A) fun _ : B => a) :=
    contMDiff_id.sumElim contMDiff_const
  have h' : ContMDiffAt I I ∞ (g ∘ Sum.inl)
      (Sum.elim (id : A → A) (fun _ : B => a) (Sum.inl a)) := h
  refine (h'.comp (Sum.inl a : A ⊕ B) back.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_range_inl (X := A) (Y := B)).mem_nhds (mem_range_self a)] with v hv
  obtain ⟨w, rfl⟩ := hv
  rfl

omit [Nonempty H] in
theorem contMDiffAt_sum_inr {g : A ⊕ B → C} {b : B}
    (h : ContMDiffAt I I ∞ (g ∘ Sum.inr) b) : ContMDiffAt I I ∞ g (Sum.inr b) := by
  have back : ContMDiff I I ∞ (Sum.elim (fun _ : A => b) (id : B → B)) :=
    contMDiff_const.sumElim contMDiff_id
  have h' : ContMDiffAt I I ∞ (g ∘ Sum.inr)
      (Sum.elim (fun _ : A => b) (id : B → B) (Sum.inr b)) := h
  refine (h'.comp (Sum.inr b : A ⊕ B) back.contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_range_inr (X := A) (Y := B)).mem_nhds (mem_range_self b)] with v hv
  obtain ⟨w, rfl⟩ := hv
  rfl

end Sum

namespace Trace

variable {m r q : ℕ} (T : Trace m r q)

instance instManifoldSheet (b : Bool) :
    IsManifold (closedModel (m + 1)) ∞ (T.sheet b).space := T.smooth b

def inclusion (b : Bool) (p : T.piece b) : ↥(T.boundaryᶜ) :=
  ⟨T.collapse b p.1, T.collapse_notMem_boundary p.2⟩

theorem continuous_inclusion (b : Bool) : Continuous (T.inclusion b) :=
  ((T.continuousOn_collapse b).comp_continuous continuous_subtype_val fun p => p.2).subtype_mk _

theorem injective_inclusion (b : Bool) : Injective (T.inclusion b) := fun p p' e =>
  Subtype.ext (T.collapse_eq_same p.2 p'.2 (congrArg Subtype.val e))

theorem isOpenMap_inclusion (b : Bool) : IsOpenMap (T.inclusion b) := fun O hO => by
  have e : T.inclusion b '' O =
      Subtype.val ⁻¹' (T.collapse b '' (Subtype.val '' O)) := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, mem_image_of_mem _ hp, rfl⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, e⟩
      exact ⟨p, hp, Subtype.ext e⟩
  rw [e]
  exact (T.isOpen_image_collapse b ((T.piece b).isOpen.isOpenMap_subtype_val _ hO)
    (Subtype.coe_image_subset _ _)).preimage continuous_subtype_val

abbrev Cover := T.piece true ⊕ T.piece false

def projection : T.Cover → ↥(T.boundaryᶜ) := Sum.elim (T.inclusion true) (T.inclusion false)

theorem continuous_projection : Continuous T.projection :=
  (T.continuous_inclusion true).sumElim (T.continuous_inclusion false)

theorem surjective_projection : Surjective T.projection := by
  rintro ⟨z, hz⟩
  obtain ⟨b, p, hp, e⟩ := T.exists_collapse_eq hz
  cases b
  · exact ⟨Sum.inr ⟨p, hp⟩, Subtype.ext e⟩
  · exact ⟨Sum.inl ⟨p, hp⟩, Subtype.ext e⟩

theorem isLocalHomeomorph_projection : IsLocalHomeomorph T.projection := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun a => ?_
  have key (U : Set T.Cover) (hU : IsOpen U) (ha : a ∈ U) (inj : InjOn T.projection U)
      (op : IsOpenMap (U.domRestrict T.projection)) :
      ∃ V ∈ 𝓝 a, IsOpenEmbedding (V.domRestrict T.projection) :=
    ⟨U, hU.mem_nhds ha, IsOpenEmbedding.of_continuous_injective_isOpenMap
      (T.continuous_projection.comp continuous_subtype_val) (injOn_iff_injective.1 inj) op⟩
  have opl : IsOpenMap T.projection := by
    intro O hO
    have e : T.projection '' O = T.inclusion true '' (Sum.inl ⁻¹' O) ∪
        T.inclusion false '' (Sum.inr ⁻¹' O) := by
      ext z
      constructor
      · rintro ⟨x | x, hx, rfl⟩
        · exact Or.inl ⟨x, hx, rfl⟩
        · exact Or.inr ⟨x, hx, rfl⟩
      · rintro (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
        · exact ⟨_, hx, rfl⟩
        · exact ⟨_, hx, rfl⟩
    rw [e]
    exact (T.isOpenMap_inclusion true _ (hO.preimage continuous_inl)).union
      (T.isOpenMap_inclusion false _ (hO.preimage continuous_inr))
  rcases a with p | p
  · refine key (range Sum.inl) isOpen_range_inl (mem_range_self p) ?_
      (opl.domRestrict isOpen_range_inl)
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ h
    exact congrArg Sum.inl (T.injective_inclusion true h)
  · refine key (range Sum.inr) isOpen_range_inr (mem_range_self p) ?_
      (opl.domRestrict isOpen_range_inr)
    rintro _ ⟨v, rfl⟩ _ ⟨w, rfl⟩ h
    exact congrArg Sum.inr (T.injective_inclusion false h)

theorem exists_cross (b c : Bool) (hc : c = !b) (p : T.piece b) (p' : T.piece c)
    (e : T.collapse b p.1 = T.collapse c p'.1) :
    ∃ g : T.piece b → T.piece c,
      ContMDiffAt (closedModel (m + 1 + 1)) (closedModel (m + 1 + 1)) ∞ g p ∧ g p = p' ∧
        ∀ᶠ v in 𝓝 p, T.collapse c (g v).1 = T.collapse b v.1 := by
  classical
  obtain ⟨mem, eq⟩ := T.eq_swap_of_collapse_eq hc p.2 p'.2 e
  let g : T.piece b → T.piece c := fun v =>
    if h : T.swap b c v.1 ∈ T.piece c then ⟨_, h⟩ else p'
  have near : ∀ᶠ v : T.piece b in 𝓝 p, cylBase v.1 ∈ T.core b :=
    ((T.isOpen_core b).preimage
      (continuous_cylBase.comp continuous_subtype_val)).mem_nhds mem
  have value : ∀ᶠ v in 𝓝 p, (g v).1 = T.swap b c v.1 := by
    filter_upwards [near] with v hv
    exact congrArg Subtype.val (dite_eq_left (T.swap_mem_piece v.2 hv))
  have smooth : ContMDiffAt (closedModel (m + 1 + 1)) (closedModel (m + 1 + 1)) ∞
      (fun v : T.piece b => T.swap b c v.1) p := by
    have height : ContMDiffAt (closedModel (m + 1 + 1)) 𝓘(ℝ, ℝ) ∞
        (fun v : T.piece b => 2 - cylHeight v.1) p := by
      have l : ContDiff ℝ ∞ fun t : ℝ => 2 - t := contDiff_const.sub contDiff_id
      exact l.contMDiff.contMDiffAt.comp p
        (contMDiff_cylHeight.contMDiffAt.comp p contMDiff_subtype_val.contMDiffAt)
    have base : ContMDiffAt (closedModel (m + 1 + 1)) (closedModel (m + 1)) ∞
        (fun v : T.piece b => cylBase v.1) p :=
      contMDiff_cylBase.contMDiffAt.comp p contMDiff_subtype_val.contMDiffAt
    have moved : ContMDiffAt (closedModel (m + 1 + 1)) (closedModel (m + 1)) ∞
        (fun v : T.piece b => T.transfer b c (cylBase v.1)) p :=
      ContMDiffAt.comp (g := T.transfer b c) p
        (T.isLocalDiffeomorphAt_transfer b c (T.core_subset_range b mem)).contMDiffAt base
    exact contMDiffAt_cylMk height moved
  refine ⟨g, HomotopySphere.contMDiffAt_opens (smooth.congr_of_eventuallyEq value), ?_, ?_⟩
  · refine Subtype.ext ?_
    exact (congrArg Subtype.val (dite_eq_left (T.swap_mem_piece p.2 mem))).trans eq.symm
  · filter_upwards [near, value] with v hv hval
    rw [hval]
    exact T.collapse_swap hc v.2 hv

theorem exists_transition (a a' : T.Cover) (e : T.projection a = T.projection a') :
    ∃ g : T.Cover → T.Cover,
      ContMDiffAt (closedModel (m + 1 + 1)) (closedModel (m + 1 + 1)) ∞ g a ∧ g a = a' ∧
        ∀ᶠ v in 𝓝 a, T.projection (g v) = T.projection v := by
  rcases a with p | p <;> rcases a' with p' | p'
  · obtain rfl := T.injective_inclusion true e
    exact ⟨id, contMDiffAt_id, rfl, Eventually.of_forall fun _ => rfl⟩
  · obtain ⟨g, hg, hgp, hgπ⟩ := T.exists_cross true false rfl p p' (congrArg Subtype.val e)
    refine ⟨Sum.elim (fun v => Sum.inr (g v)) fun _ => Sum.inr p',
      contMDiffAt_sum_inl ((ContMDiff.inr :
        ContMDiff (closedModel (m + 1 + 1)) _ ∞
          (Sum.inr : T.piece false → T.Cover)).contMDiffAt.comp p hg),
      congrArg Sum.inr hgp, ?_⟩
    rw [← (IsOpenEmbedding.inl).map_nhds_eq p, eventually_map]
    filter_upwards [hgπ] with v hv
    exact Subtype.ext hv
  · obtain ⟨g, hg, hgp, hgπ⟩ := T.exists_cross false true rfl p p' (congrArg Subtype.val e)
    refine ⟨Sum.elim (fun _ => Sum.inl p') fun v => Sum.inl (g v),
      contMDiffAt_sum_inr ((ContMDiff.inl :
        ContMDiff (closedModel (m + 1 + 1)) _ ∞
          (Sum.inl : T.piece true → T.Cover)).contMDiffAt.comp p hg),
      congrArg Sum.inl hgp, ?_⟩
    rw [← (IsOpenEmbedding.inr).map_nhds_eq p, eventually_map]
    filter_upwards [hgπ] with v hv
    exact Subtype.ext hv
  · obtain rfl := T.injective_inclusion false e
    exact ⟨id, contMDiffAt_id, rfl, Eventually.of_forall fun _ => rfl⟩

theorem exists_interior :
    ∃ (_ : ChartedSpace (Fin (m + 1 + 1) → ℝ) (↥(T.boundaryᶜ)))
      (_ : IsManifold (closedModel (m + 1 + 1)) ∞ (↥(T.boundaryᶜ))),
      ∀ (b : Bool) (f : Cyl (T.sheet b).space → ↥(T.boundaryᶜ)),
        (∀ v ∈ T.piece b, (f v).1 = T.collapse b v) → ∀ p ∈ T.piece b,
          IsLocalDiffeomorphAt (closedModel (m + 1 + 1)) (closedModel (m + 1 + 1)) ∞ f p := by
  obtain ⟨cs, sm, hs, hσ⟩ := HomotopySphere.exists_manifold_of_surjective
    (I := closedModel (m + 1 + 1)) T.projection T.isLocalHomeomorph_projection
    T.surjective_projection T.exists_transition
  refine ⟨cs, sm, fun b f hf p hp => ?_⟩
  have total (a : T.Cover) : IsLocalDiffeomorphAt (closedModel (m + 1 + 1))
      (closedModel (m + 1 + 1)) ∞ T.projection a := by
    obtain ⟨σ, ha, e, smooth⟩ := hσ a
    let F : PartialDiffeomorph (closedModel (m + 1 + 1)) (closedModel (m + 1 + 1)) T.Cover
        (↥(T.boundaryᶜ)) ∞ :=
      { toPartialEquiv := σ.toPartialEquiv
        open_source := σ.open_source
        open_target := σ.open_target
        contMDiffOn_toFun := by
          change ContMDiffOn _ _ ∞ σ σ.source
          rw [e]
          exact fun a _ => (hs a).contMDiffWithinAt
        contMDiffOn_invFun := smooth }
    have h := F.isLocalDiffeomorphAt _ _ _ ha
    change IsLocalDiffeomorphAt _ _ ∞ σ a at h
    rwa [e] at h
  refine HomotopySphere.EvenSurgery.isLocalDiffeomorphAt_of_comp_val (T.piece b) f ⟨p, hp⟩ ?_
  have e : (fun x : T.piece b => f x.1) = T.inclusion b :=
    funext fun x => Subtype.ext (hf x.1 x.2)
  rw [e]
  cases b
  · exact IsLocalDiffeomorphAt.comp (K := closedModel (m + 1 + 1)) (P := ↥(T.boundaryᶜ))
      (isLocalDiffeomorphAt_inr (A := T.piece true) (⟨p, hp⟩ : T.piece false)) (total _)
  · exact IsLocalDiffeomorphAt.comp (K := closedModel (m + 1 + 1)) (P := ↥(T.boundaryᶜ))
      (isLocalDiffeomorphAt_inl (B := T.piece false) (⟨p, hp⟩ : T.piece true)) (total _)

end Trace

end Novikov.WallSurgery.Tori.SurgeryTrace
