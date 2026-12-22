module

public import Novikov.WallSurgery.Even.HomotopyEquivalence
public import Novikov.WallSurgery.Even.CoverEquivalence
public import Novikov.LefschetzDuality.Interior
public import Novikov.LefschetzDuality.Relative
public import Novikov.LefschetzDuality.Basic
public import Novikov.SmoothCobordism.Slide.Interior

@[expose] public section

noncomputable section

open Set Function Metric Topology
open Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover)
open Novikov.SmoothCobordism Novikov.SmoothCobordism.Slide
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

universe u v

section Covering

variable {G : Type*} [Group G] {E X : Type*} [TopologicalSpace E] [MulAction G E]
  [TopologicalSpace X] {p : E → X}

theorem t2Space_of_isQuotientCoveringMap [ContinuousConstSMul G E] [T2Space X]
    (hp : IsQuotientCoveringMap p G) : T2Space E := by
  refine ⟨fun x y hxy => ?_⟩
  by_cases hxy' : p x = p y
  · obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.mp hxy'.symm
    have hg' : g • x = y := hg
    obtain ⟨U, hU, hd⟩ := hp.disjoint x
    obtain ⟨V, hVU, hVo, hxV⟩ := mem_nhds_iff.mp hU
    refine ⟨V, (g • ·) '' V, hVo, (Homeomorph.smul g).isOpenMap V hVo, hxV,
      ⟨x, hxV, hg'⟩, ?_⟩
    rw [Set.disjoint_left]
    rintro z hz ⟨w, hw, rfl⟩
    have h1 := hd g ⟨g • w, ⟨w, hVU hw, rfl⟩, hVU hz⟩
    rw [h1, one_smul] at hg'
    exact hxy hg'
  · obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hxy'
    have hc : Continuous p := hp.isCoveringMap.continuous
    exact ⟨p ⁻¹' U, p ⁻¹' V, hU.preimage hc, hV.preimage hc, hxU, hyV, hUV.preimage p⟩

theorem secondCountableTopology_of_isCoveringMap [SecondCountableTopology X] [CompactSpace X]
    [PreconnectedSpace E] (hp : IsCoveringMap p) (hs : Surjective p) :
    SecondCountableTopology E := by
  rcases isEmpty_or_nonempty E with h | ⟨⟨e₀⟩⟩
  · infer_instance
  have key : ∀ x : X, ∃ (F : Type _) (_ : TopologicalSpace F) (_ : DiscreteTopology F)
      (t : Bundle.Trivialization F p), x ∈ t.baseSet := fun x => by
    obtain ⟨e, he⟩ := hs x
    have h := hp x
    have : Nonempty (p ⁻¹' {x}) := ⟨⟨e, he⟩⟩
    exact ⟨_, _, h.1, h.toTrivialization, h.mem_toTrivialization_baseSet⟩
  choose Fb tF dF t ht using key
  have (x : X) : DiscreteTopology (Fb x) := dF x
  obtain ⟨J, hJ⟩ := isCompact_univ.elim_finite_subcover (fun x => (t x).baseSet)
    (fun x => (t x).open_baseSet) fun x _ => mem_iUnion.2 ⟨x, ht x⟩
  let S := Σ j : J, Fb j.1
  let sheet : S → Set E := fun a => (t a.1.1).source ∩ (fun e => (t a.1.1 e).2) ⁻¹' {a.2}
  have hopen (a : S) : IsOpen (sheet a) :=
    (t a.1.1).continuousOn_toFun.isOpen_inter_preimage (t a.1.1).open_source
      ((isOpen_discrete ({a.2} : Set (Fb a.1.1))).preimage continuous_snd)
  have hcover (e : E) : ∃ a : S, e ∈ sheet a := by
    obtain ⟨x, hx, he⟩ := mem_iUnion₂.1 (hJ (mem_univ (p e)))
    exact ⟨⟨⟨x, hx⟩, (t x e).2⟩, (t x).mem_source.2 he, rfl⟩
  have hsecond (a : S) : SecondCountableTopology (sheet a) := by
    let f : sheet a → X := fun e => p e.1
    refine IsInducing.secondCountableTopology (f := f) ?_
    refine isInducing_iff_nhds.2 fun e => ?_
    have hc : Continuous f := hp.continuous.comp continuous_subtype_val
    refine le_antisymm (hc.tendsto e).le_comap fun W hW => ?_
    obtain ⟨u, hu, huW⟩ := (mem_nhds_subtype _ e W).1 hW
    obtain ⟨O, hOu, hO, heO⟩ := mem_nhds_iff.1 hu
    have himg : IsOpen (p '' (sheet a ∩ O)) :=
      hp.isLocalHomeomorph.isOpenMap _ ((hopen a).inter hO)
    refine Filter.mem_comap.2 ⟨p '' (sheet a ∩ O), himg.mem_nhds ⟨e.1, ⟨e.2, heO⟩, rfl⟩, ?_⟩
    rintro d ⟨d', ⟨hd', hdO⟩, he⟩
    have : d' = d.1 := by
      refine (t a.1.1).injOn hd'.1 d.2.1 (Prod.ext ?_ ?_)
      · exact ((t a.1.1).coe_fst hd'.1).trans (he.trans ((t a.1.1).coe_fst d.2.1).symm)
      · exact hd'.2.trans d.2.2.symm
    exact huW (show d.1 ∈ u from hOu (this ▸ hdO))
  have huniq (j : J) (e : E) (i i' : Fb j.1) (h : e ∈ sheet ⟨j, i⟩) (h' : e ∈ sheet ⟨j, i'⟩) :
      i = i' := h.2.symm.trans h'.2
  let adj : S → Set S := fun a => {b | (sheet a ∩ sheet b).Nonempty}
  have hadj (a : S) : (adj a).Countable := by
    have := hsecond a
    obtain ⟨Q, hQc, hQd⟩ := TopologicalSpace.exists_countable_dense (sheet a)
    have : adj a ⊆ ⋃ q ∈ Q, ⋃ j : J, {b | ∃ i : Fb j.1, b = ⟨j, i⟩ ∧ q.1 ∈ sheet ⟨j, i⟩} := by
      rintro ⟨j, i⟩ ⟨e, hea, heb⟩
      obtain ⟨q, hqQ, hq⟩ := hQd.exists_mem_open
        ((hopen ⟨j, i⟩).preimage continuous_subtype_val) ⟨⟨e, hea⟩, heb⟩
      exact mem_iUnion₂.2 ⟨q, hqQ, mem_iUnion.2 ⟨j, i, rfl, hq⟩⟩
    refine Countable.mono this (hQc.biUnion fun q _ => countable_iUnion fun j => ?_)
    refine Set.Subsingleton.countable ?_
    rintro _ ⟨i, rfl, hi⟩ _ ⟨i', rfl, hi'⟩
    rw [huniq j q.1 i i' hi hi']
  obtain ⟨a₀, ha₀⟩ := hcover e₀
  let level : ℕ → Set S := fun n => Nat.rec {a₀} (fun _ s => ⋃ a ∈ s, adj a) n
  have hlevel (n : ℕ) : (level n).Countable := by
    induction n with
    | zero => exact countable_singleton a₀
    | succ n ih => exact ih.biUnion fun a _ => hadj a
  set R : Set S := ⋃ n, level n with hR
  have hRc : R.Countable := countable_iUnion hlevel
  have hstep (a b : S) (ha : a ∈ R) (h : (sheet a ∩ sheet b).Nonempty) : b ∈ R := by
    obtain ⟨n, hn⟩ := mem_iUnion.1 ha
    exact mem_iUnion.2 ⟨n + 1, mem_iUnion₂.2 ⟨a, hn, h⟩⟩
  have hU : (⋃ a ∈ R, sheet a) = univ := by
    refine IsClopen.eq_univ ⟨?_, isOpen_biUnion fun a _ => hopen a⟩
      ⟨e₀, mem_iUnion₂.2 ⟨a₀, mem_iUnion.2 ⟨0, rfl⟩, ha₀⟩⟩
    refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun e he => ?_)
    obtain ⟨b, hb⟩ := hcover e
    refine ⟨sheet b, fun d hd h => ?_, hopen b, hb⟩
    obtain ⟨a, ha, had⟩ := mem_iUnion₂.1 h
    exact he (mem_iUnion₂.2 ⟨b, hstep a b ha ⟨d, had, hd⟩, hb⟩)
  have : Countable R := hRc.to_subtype
  have (a : R) : SecondCountableTopology (sheet a.1) := hsecond a.1
  refine TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := fun a : R => sheet a.1) (fun a => hopen a.1) ?_
  rw [← hU]
  exact (biUnion_eq_iUnion R fun a _ => sheet a).symm

end Covering

section Connected

variable {π : Type} [Group π] {M : Type u} {Y : Type v} [TopologicalSpace M] [TopologicalSpace Y]

theorem simplyConnectedSpace_cover_of_isConnectedMap (U : UniversalCover π Y) (φ : C(M, Y))
    {k : ℕ} (hk : 2 ≤ k) (hφ : IsConnectedMap k φ) : SimplyConnectedSpace (Cover U φ) := by
  have : ContinuousConstSMul π (ULift.{u} U.space) := ⟨fun g =>
    continuous_uliftUp.comp ((continuous_const_smul g).comp continuous_uliftDown)⟩
  let U' : UniversalCover π (ULift.{u} Y) :=
    { space := ULift.{u} U.space
      simplyConnected := (Homeomorph.ulift.toHomotopyEquiv).simplyConnectedSpace
      proj := ⟨fun x => ULift.up (U.proj x.down),
        continuous_uliftUp.comp (U.proj.continuous.comp continuous_uliftDown)⟩
      isQuotientCoveringMap :=
        { toIsQuotientMap := (Homeomorph.ulift.symm.isQuotientMap.comp
            U.isQuotientCoveringMap.toIsQuotientMap).comp Homeomorph.ulift.isQuotientMap
          continuous_const_smul := fun g => continuous_const_smul g
          apply_eq_iff_mem_orbit := fun {a b} => by
            constructor
            · intro h
              obtain ⟨g, hg⟩ := U.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1
                (congrArg ULift.down h)
              exact ⟨g, ULift.down_injective hg⟩
            · rintro ⟨g, rfl⟩
              exact congrArg ULift.up (U.isQuotientCoveringMap.apply_eq_iff_mem_orbit.2
                (MulAction.mem_orbit b.down g))
          disjoint := fun x => by
            obtain ⟨V, hV, h⟩ := U.isQuotientCoveringMap.disjoint x.down
            refine ⟨ULift.down ⁻¹' V, continuous_uliftDown.continuousAt.preimage_mem_nhds hV,
              fun g ⟨z, ⟨y, hy, e⟩, hz⟩ => h g ⟨z.down, ⟨y.down, hy, congrArg ULift.down e⟩, hz⟩⟩ } }
  let φ' : C(ULift.{v} M, ULift.{u} Y) := ⟨fun m => ULift.up (φ m.down),
    continuous_uliftUp.comp (φ.continuous.comp continuous_uliftDown)⟩
  have h2 : IsConnectedMap 2 φ' := fun q hq α => by
    let down : C(ULift.{v} M, M) := ⟨ULift.down, continuous_uliftDown⟩
    let downY : C(ULift.{u} Y, Y) := ⟨ULift.down, continuous_uliftDown⟩
    let β : SphereDatum φ q :=
      { sphere := down.comp α.sphere
        disc := downY.comp α.disc
        disc_sphere := fun z => congrArg ULift.down (α.disc_sphere z) }
    obtain ⟨h, hs, ⟨H⟩⟩ := hφ q (hq.trans hk) β
    let up : C(M, ULift.{v} M) := ⟨ULift.up, continuous_uliftUp⟩
    refine ⟨up.comp h, fun z => congrArg ULift.up (hs z), ⟨⟨⟨⟨fun x => ULift.up (H x),
      continuous_uliftUp.comp H.continuous⟩, fun x => congrArg ULift.up (H.apply_zero x),
      fun x => congrArg ULift.up (H.apply_one x)⟩,
      fun t x hx => congrArg ULift.up (H.eq_fst t hx)⟩⟩⟩
  have := Novikov.WallSurgery.Even.simplyConnectedSpace_cover U' φ' h2
  let e : Cover U φ ≃ₜ Cover U' φ' :=
    { toFun := fun x => ⟨(ULift.up x.1.1, (ULift.up.{u} x.1.2 : ULift.{u} U.space)),
        congrArg ULift.up x.2⟩
      invFun := fun x => ⟨(x.1.1.down, (x.1.2 : ULift.{u} U.space).down),
        congrArg ULift.down x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by
        refine Continuous.subtype_mk ?_ _
        exact (continuous_uliftUp.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_uliftUp.comp (continuous_snd.comp continuous_subtype_val))
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        refine (continuous_uliftDown.comp (continuous_fst.comp continuous_subtype_val)).prodMk ?_
        exact continuous_uliftDown.comp
          (show Continuous fun x : Cover U' φ' => (x.1.2 : ULift.{u} U.space) from
            continuous_snd.comp continuous_subtype_val) }
  exact e.toHomotopyEquiv.simplyConnectedSpace

end Connected

end Novikov.WallSurgery.Odd
