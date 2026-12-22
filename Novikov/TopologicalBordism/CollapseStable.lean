module

public import Novikov.TopologicalBordism.ManifoldCollapse
public import Novikov.TopologicalBordism.Thom.Suspension

@[expose] public section

noncomputable section

open Set Topology Filter Metric Function
open OAI.Topology.SingularHomology

namespace Novikov

open MicrobundleThomSpace TopologicalMicrobundle

def orientedBaseStabilizeIter (k : ℕ) : (s : ℕ) → C(OrientedBase k, OrientedBase (k + s))
  | 0 => ContinuousMap.id _
  | s + 1 => (orientedBaseStabilize (k + s)).comp (orientedBaseStabilizeIter k s)

theorem germDegree_snocStabilize {n : ℕ} {g : (Fin n → ℝ) → (Fin n → ℝ)} (hg : IsPunctureGerm g) :
    IsPunctureGerm (fun z : Fin (n + 1) → ℝ =>
        Fin.snoc (α := fun _ => ℝ) (g (Fin.init z)) (z (Fin.last n))) ∧
      germDegree (fun z : Fin (n + 1) → ℝ =>
        Fin.snoc (α := fun _ => ℝ) (g (Fin.init z)) (z (Fin.last n))) = germDegree g := by
  obtain ⟨r, hr⟩ := hg
  set G : C(Fin n → ℝ, Fin n → ℝ) := germMap hr with hG
  have hGp : PunctureMap G := punctureMap_germMap hr
  set S : C(Fin (n + 1) → ℝ, Fin (n + 1) → ℝ) :=
    ⟨fun z => Fin.snoc (α := fun _ => ℝ) (G (Fin.init z)) (z (Fin.last n)),
      Continuous.finSnoc (G.continuous.comp (continuous_pi fun i => continuous_apply _))
        (continuous_apply _)⟩ with hS
  have hSp : PunctureMap S := by
    intro v hv e
    have e' : (Fin.snoc (α := fun _ => ℝ) (G (Fin.init v)) (v (Fin.last n))) = 0 := e
    have h0 : v (Fin.last n) = 0 := by
      have := congrFun e' (Fin.last n)
      rwa [Fin.snoc_last] at this
    have h1 : G (Fin.init v) = 0 := by
      funext i
      have := congrFun e' i.castSucc
      rwa [Fin.snoc_castSucc] at this
    have h2 : Fin.init v = 0 := by
      by_contra h
      exact hGp h h1
    refine hv (funext fun i => ?_)
    induction i using Fin.lastCases with
    | last => exact h0
    | cast i => exact congrFun h2 i
  have hev : (fun z : Fin (n + 1) → ℝ =>
      Fin.snoc (α := fun _ => ℝ) (g (Fin.init z)) (z (Fin.last n))) =ᶠ[𝓝 0] S := by
    have hinit : Tendsto (fun z : Fin (n + 1) → ℝ => Fin.init z) (𝓝 0) (𝓝 0) :=
      (continuous_pi fun i => continuous_apply _ : Continuous fun z : Fin (n + 1) → ℝ =>
        Fin.init z).tendsto' 0 0 rfl
    filter_upwards [hinit.eventually (germMap_eventuallyEq hr)] with z hz
    change Fin.snoc (α := fun _ => ℝ) (g (Fin.init z)) _ = Fin.snoc (G (Fin.init z)) _
    rw [hz]
  have hgerm : IsPunctureGerm (fun z : Fin (n + 1) → ℝ =>
      Fin.snoc (α := fun _ => ℝ) (g (Fin.init z)) (z (Fin.last n))) := by
    have hSg : IsPunctureGerm (S : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ)) :=
      ⟨1, one_pos, S.continuous.continuousOn, fun v _ =>
        ⟨fun h => by_contra fun c => hSp c h, fun h => by
          subst h
          change Fin.snoc (α := fun _ => ℝ) (G (Fin.init (α := fun _ => ℝ) (0 : Fin (n + 1) → ℝ)))
            ((0 : Fin (n + 1) → ℝ) (Fin.last n)) = 0
          have h0 : G (Fin.init (α := fun _ => ℝ) (0 : Fin (n + 1) → ℝ)) = 0 := by
            change germMap hr 0 = 0
            rw [germMap_apply_of_le hr (by rw [norm_zero]; exact hr.pos.le)]
            exact IsPunctureGerm.apply_zero ⟨r, hr⟩
          rw [h0]
          funext i
          induction i using Fin.lastCases with
          | last => rw [Fin.snoc_last]
          | cast i => rw [Fin.snoc_castSucc]; rfl⟩⟩
    exact hSg.congr hev.symm
  refine ⟨hgerm, ?_⟩
  rw [germDegree_eq_localDegree S hSp hev hgerm, germDegree_eq_localDegree_germMap hr]
  have hrot (u : Fin (n + 1) → ℝ) : S u = coordinatePerm (finRotate (n + 1))
      (consMap G (coordinatePerm (finRotate (n + 1)).symm u)) := by
    let v := coordinatePerm (finRotate (n + 1)).symm u
    have h0v : v 0 = u (Fin.last n) := by
      refine congrArg u ((finRotate (n + 1)).symm_apply_eq.mpr ?_)
      rw [finRotate_apply, Fin.last_add_one]
    have htail : Fin.tail v = Fin.init u := by
      funext i
      refine congrArg u ((finRotate (n + 1)).symm_apply_eq.mpr ?_)
      rw [finRotate_apply, Fin.coeSucc_eq_succ]
    funext i
    change Fin.snoc (α := fun _ => ℝ) (G (Fin.init u)) (u (Fin.last n)) i =
      Fin.cons (α := fun _ => ℝ) (v 0) (G (Fin.tail v)) (finRotate (n + 1) i)
    rw [h0v, htail, finRotate_apply]
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last, Fin.last_add_one, Fin.cons_zero]
    | cast i =>
      rw [Fin.snoc_castSucc, Fin.coeSucc_eq_succ, Fin.cons_succ]
  exact (localDegree_conj (finRotate (n + 1)) (consMap G) S (punctureMap_consMap hGp) hSp
    hrot).trans (localDegree_consMap G hGp)

theorem orientedTotalStabilize_zeroSection (k : ℕ) (b : OrientedBase k) :
    orientedTotalStabilize k ((orientedUniversalTwist k).zeroSection b, 0) =
      (orientedUniversalTwist (k + 1)).zeroSection (orientedBaseStabilize k b) := by
  obtain ⟨⟨n, x, t⟩, rfl⟩ := Quot.mk_surjective b
  have h : (Fin.snoc (α := fun _ => ℝ) (0 : Fin k → ℝ) (0 : ℝ) : Fin (k + 1) → ℝ) = 0 := by
    funext i
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; rfl
    | cast i => rw [Fin.snoc_castSucc]; rfl
  exact congrArg ((orientedUniversalTwist (k + 1)).point n
    ((orientedClassifyingStabilize k).app (.op n) x) t) h

def suspensionFiberHomeomorph (k : ℕ) (b : OrientedBase k) :
    {w : (orientedUniversalTwist k).Total //
        (orientedUniversalTwist k).universalMicrobundle.projection w = b} × ℝ ≃ₜ
      {w : (orientedUniversalTwist (k + 1)).Total //
        (orientedUniversalTwist (k + 1)).universalMicrobundle.projection w =
          orientedBaseStabilize k b} := by
  let T := orientedSuspensionMap k
  have hmem (p : {w : (orientedUniversalTwist k).Total //
      (orientedUniversalTwist k).universalMicrobundle.projection w = b} × ℝ) :
      (orientedUniversalTwist (k + 1)).universalMicrobundle.projection (T.total (p.1.1, p.2)) =
        orientedBaseStabilize k b :=
    (T.projection_total (p.1.1, p.2)).trans (congrArg _ p.1.2)
  let F : {w : (orientedUniversalTwist k).Total //
        (orientedUniversalTwist k).universalMicrobundle.projection w = b} × ℝ →
      {w : (orientedUniversalTwist (k + 1)).Total //
        (orientedUniversalTwist (k + 1)).universalMicrobundle.projection w =
          orientedBaseStabilize k b} := fun p => ⟨T.total (p.1.1, p.2), hmem p⟩
  have hF : IsEmbedding F := by
    have h1 : IsEmbedding fun p : {w : (orientedUniversalTwist k).Total //
        (orientedUniversalTwist k).universalMicrobundle.projection w = b} × ℝ =>
        (T.total (p.1.1, p.2), b) := by
      have h2 := T.isEmbedding.comp (IsEmbedding.subtypeVal.prodMap (IsEmbedding.id (X := ℝ)) :
        IsEmbedding (Prod.map (Subtype.val : {w : (orientedUniversalTwist k).Total //
          (orientedUniversalTwist k).universalMicrobundle.projection w = b} → _) (id : ℝ → ℝ)))
      have e : (fun p : {w : (orientedUniversalTwist k).Total //
          (orientedUniversalTwist k).universalMicrobundle.projection w = b} × ℝ =>
          (T.total (p.1.1, p.2), b)) =
          (fun p => (T.total p, (orientedUniversalTwist k).universalMicrobundle.projection p.1)) ∘
            Prod.map Subtype.val id :=
        funext fun p => Prod.ext rfl p.1.2.symm
      rw [e]
      exact h2
    have h3 : Continuous F :=
      (continuous_fst.comp h1.continuous).subtype_mk _
    exact IsEmbedding.of_comp h3 (g := fun w => (w.1, b))
      (continuous_subtype_val.prodMk continuous_const) h1
  have hs : Surjective F := by
    rintro ⟨w, hw⟩
    have h : (w, b) ∈ range fun p : (orientedUniversalTwist k).Total × ℝ =>
        (T.total p, (orientedUniversalTwist k).universalMicrobundle.projection p.1) := by
      rw [T.range_eq]
      exact hw
    obtain ⟨p, hp⟩ := h
    obtain ⟨h1, h2⟩ := Prod.mk.inj hp
    exact ⟨(⟨p.1, h2⟩, p.2), Subtype.ext h1⟩
  exact hF.toHomeomorphOfSurjective hs

theorem ClassifiedNormalBundle.exists_stabilize {d : ℕ} {M : Type} [TopologicalSpace M]
    [T2Space M] [CompactSpace M] [ChartedSpace (Fin d → ℝ) M]
    {μ : ∀ x : M, Relative.Homology ℤ ({x}ᶜ : Set M) d} {k : ℕ}
    (N₀ : ClassifiedNormalBundle d M μ k) :
    ∃ N₁ : ClassifiedNormalBundle d M μ (k + 1),
      N₁.base.comp ⟨N₁.homeo, N₁.homeo.continuous⟩ =
        (orientedBaseStabilize k).comp (N₀.base.comp ⟨N₀.homeo, N₀.homeo.continuous⟩) := by
  have hk : 0 < k := N₀.rank_pos
  set L : Set (Fin (d + k) → ℝ) := N₀.carrier with hL
  set e : M ≃ₜ L := N₀.homeo with he
  have : CompactSpace L := e.compactSpace
  have : LocallyCompactSpace L := ChartedSpace.locallyCompactSpace (Fin d → ℝ) L
  set ν := N₀.normal with hν
  set h : (Fin (d + k) → ℝ) × ℝ ≃ₜ (Fin (d + (k + 1)) → ℝ) := finSnocHomeomorph (d + k) with hh
  set ι₀ : (Fin (d + k) → ℝ) → Fin (d + (k + 1)) → ℝ := fun z => h (z, 0) with hι₀
  have hι : IsEmbedding ι₀ := by
    have h1 : IsEmbedding fun z : Fin (d + k) → ℝ => (z, (0 : ℝ)) := isEmbedding_prodMkLeft 0
    exact h.isEmbedding.comp h1
  set L' : Set (Fin (d + (k + 1)) → ℝ) := ι₀ '' L with hL'
  set jL : L ≃ₜ L' := hι.homeomorphImage L with hjL
  have hjLv (x : L) : (jL x).1 = h (x.1, 0) := rfl
  set e' : M ≃ₜ L' := e.trans jL with he'
  let _ : ChartedSpace (Fin d → ℝ) L' :=
    { atlas := (fun c => e'.symm.transOpenPartialHomeomorph c) '' atlas (Fin d → ℝ) M
      chartAt := fun y => e'.symm.transOpenPartialHomeomorph (chartAt (Fin d → ℝ) (e'.symm y))
      mem_chart_source := fun y => mem_chart_source (Fin d → ℝ) (e'.symm y)
      chart_mem_atlas := fun y => mem_image_of_mem _ (chart_mem_atlas _ _) }
  have : CompactSpace L' := e'.compactSpace
  have : LocallyCompactSpace L' := ChartedSpace.locallyCompactSpace (Fin d → ℝ) L'
  set jLc : C(L, L') := ⟨jL, jL.continuous⟩ with hjLc
  have hjm (z : L) : MapsTo jLc ({z}ᶜ : Set L) ({jL z}ᶜ : Set L') := fun w hw c =>
    hw (jL.injective c)
  obtain ⟨o', ho', hog', hpush'⟩ := exists_orientation_homeomorph (d := d) jL N₀.o
    N₀.compatible N₀.generator
  have pushes (x : M) : (Relative.inducedMap ℤ ({x}ᶜ : Set M) ({e' x}ᶜ : Set L')
      ⟨e', e'.continuous⟩ (fun _ hy (c : e' _ = e' x) => hy (e'.injective c))).homologyMap d
        (μ x) = o' (e' x) := by
    have h1 := relativeInducedMap_comp (⟨e, e.continuous⟩ : C(M, L)) jLc
      (show MapsTo (⟨e, e.continuous⟩ : C(M, L)) ({x}ᶜ : Set M) ({e x}ᶜ : Set L) from
        fun _ hy c => hy (e.injective c)) (hjm (e x)) d (μ x)
    change _ = o' (jL (e x))
    rw [← hpush' (e x), ← N₀.pushes x]
    exact h1.symm
  have htot : IsOpen {w : Fin (d + (k + 1)) → ℝ | (h.symm w).1 ∈ ν.total} :=
    ν.isOpen_total.preimage (continuous_fst.comp h.symm.continuous)
  set total' : Set (Fin (d + (k + 1)) → ℝ) := {w | (h.symm w).1 ∈ ν.total} with htotal'
  set A : total' ≃ₜ ν.total × ℝ :=
    { toFun := fun w => (⟨(h.symm w.1).1, w.2⟩, (h.symm w.1).2)
      invFun := fun z => ⟨h (z.1.1, z.2), by
        change (h.symm (h (z.1.1, z.2))).1 ∈ ν.total
        rw [h.symm_apply_apply]
        exact z.1.2⟩
      left_inv := fun w => Subtype.ext (h.apply_symm_apply w.1)
      right_inv := fun z => by
        refine Prod.ext (Subtype.ext ?_) ?_
        · change (h.symm (h (z.1.1, z.2))).1 = z.1.1
          rw [h.symm_apply_apply]
        · change (h.symm (h (z.1.1, z.2))).2 = z.2
          rw [h.symm_apply_apply]
      continuous_toFun := by
        refine ((continuous_fst.comp (h.symm.continuous.comp
          continuous_subtype_val)).subtype_mk _).prodMk
          (continuous_snd.comp (h.symm.continuous.comp continuous_subtype_val))
      continuous_invFun := (h.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)).subtype_mk
          (fun z => by
            change (h.symm (h (z.1.1, z.2))).1 ∈ ν.total
            rw [h.symm_apply_apply]
            exact z.1.2) }
    with hA
  have hsnoc0 : finSnocHomeomorph k 0 = 0 := by
    change Fin.snoc (α := fun _ => ℝ) (0 : Fin k → ℝ) (0 : ℝ) = 0
    funext i
    induction i using Fin.lastCases with
    | last => rw [Fin.snoc_last]; rfl
    | cast i => rw [Fin.snoc_castSucc]; rfl
  set β : TopologicalMicrobundle L' total' (Fin (k + 1) → ℝ) :=
    (ν.bundle.stabilize ℝ).congr jL A.symm (finSnocHomeomorph k) hsnoc0 with hβ
  have hβs (y : L') : β.sectionMap y = A.symm (ν.bundle.sectionMap (jL.symm y), 0) := rfl
  have hβp (z : total') : β.projection z = jL (ν.bundle.projection (A z).1) := rfl
  have hsec (y : L') : (β.sectionMap y : Fin (d + (k + 1)) → ℝ) = y := by
    rw [hβs]
    change h ((ν.bundle.sectionMap (jL.symm y)).1, 0) = y.1
    rw [ν.section_eq, ← hjLv, jL.apply_symm_apply]
  set ν' : NormalMicrobundle L' (k + 1) :=
    { total := total'
      isOpen_total := htot
      bundle := β
      section_eq := hsec } with hν'
  set φ' : C(L', OrientedBase (k + 1)) :=
    ⟨fun y => orientedBaseStabilize k (N₀.base (jL.symm y)),
      (orientedBaseStabilize k).continuous.comp (N₀.base.continuous.comp jL.symm.continuous)⟩
    with hφ'
  set ξ := (orientedUniversalTwist k).universalMicrobundle with hξ
  set ξ' := (orientedUniversalTwist (k + 1)).universalMicrobundle with hξ'
  set T := orientedSuspensionMap k with hT
  set D' : Set total' := {z | (A z).1 ∈ N₀.classify.domain} with hD'
  have hD'o : IsOpen D' := N₀.classify.isOpen_domain.preimage (continuous_fst.comp A.continuous)
  set F' : total' → (orientedUniversalTwist (k + 1)).Total :=
    fun z => orientedTotalStabilize k (N₀.classify.toFun (A z).1, (A z).2) with hF'
  have hF'c : ContinuousOn F' D' :=
    (orientedTotalStabilize k).continuous.comp_continuousOn
      ((N₀.classify.continuousOn.comp (continuous_fst.comp A.continuous).continuousOn
        fun z hz => hz).prodMk (continuous_snd.comp A.continuous).continuousOn)
  have hAs (y : L') : A (β.sectionMap y) = (ν.bundle.sectionMap (jL.symm y), 0) := by
    rw [hβs, A.apply_symm_apply]
  have hsm (y : L') : β.sectionMap y ∈ D' := by
    change (A (β.sectionMap y)).1 ∈ N₀.classify.domain
    rw [hAs]
    exact N₀.classify.section_mem _
  have hseq (y : L') : F' (β.sectionMap y) = ξ'.sectionMap (φ' y) := by
    change orientedTotalStabilize k (N₀.classify.toFun (A (β.sectionMap y)).1, (A (β.sectionMap y)).2) = _
    rw [hAs, N₀.classify.section_eq]
    exact orientedTotalStabilize_zeroSection k _
  have hpeq : ∀ z ∈ D', ξ'.projection (F' z) = φ' (β.projection z) := by
    intro z hz
    have h1 := T.projection_total (N₀.classify.toFun (A z).1, (A z).2)
    have h2 := N₀.classify.projection_eq (A z).1 hz
    refine h1.trans ?_
    change orientedBaseStabilize k (ξ.projection (N₀.classify.toFun (A z).1)) =
      orientedBaseStabilize k (N₀.base (jL.symm (β.projection z)))
    rw [h2, hβp, jL.symm_apply_apply]
  have hfib (y : L') : IsOpenEmbedding
      (fun z : {z : D' // β.projection z = y} =>
        (⟨F' z.1, (hpeq _ z.1.2).trans (congrArg φ' z.2)⟩ :
          {w : (orientedUniversalTwist (k + 1)).Total // ξ'.projection w = φ' y})) := by
    set x := jL.symm y with hx
    have hpA (z : total') : β.projection z = y ↔ ν.bundle.projection (A z).1 = x := by
      rw [hβp]
      constructor
      · intro h1
        rw [hx, ← h1, jL.symm_apply_apply]
      · intro h1
        rw [h1, hx, jL.apply_symm_apply]
    let a : {z : D' // β.projection z = y} ≃ₜ
        {z : N₀.classify.domain // ν.bundle.projection z = x} × ℝ :=
      { toFun := fun z => (⟨⟨(A z.1.1).1, z.1.2⟩, (hpA _).1 z.2⟩, (A z.1.1).2)
        invFun := fun w => ⟨⟨A.symm (w.1.1.1, w.2), by
          change (A (A.symm (w.1.1.1, w.2))).1 ∈ N₀.classify.domain
          rw [A.apply_symm_apply]
          exact w.1.1.2⟩, (hpA _).2 (by
            change ν.bundle.projection (A (A.symm (w.1.1.1, w.2))).1 = x
            rw [A.apply_symm_apply]
            exact w.1.2)⟩
        left_inv := fun z => Subtype.ext (Subtype.ext (A.symm_apply_apply z.1.1))
        right_inv := fun w => by
          refine Prod.ext (Subtype.ext (Subtype.ext ?_)) ?_
          · change (A (A.symm (w.1.1.1, w.2))).1 = w.1.1.1
            rw [A.apply_symm_apply]
          · change (A (A.symm (w.1.1.1, w.2))).2 = w.2
            rw [A.apply_symm_apply]
        continuous_toFun := by
          have hc : Continuous fun z : {z : D' // β.projection z = y} => A z.1.1 :=
            A.continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
          exact (((continuous_fst.comp hc).subtype_mk _).subtype_mk _).prodMk
            (continuous_snd.comp hc)
        continuous_invFun := by
          refine ((A.symm.continuous.comp (Continuous.prodMk ?_ continuous_snd)).subtype_mk
            _).subtype_mk _
          exact continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst) }
    have h1 := (N₀.classify.isOpenEmbedding_fiber x).prodMap (IsOpenEmbedding.id (X := ℝ))
    have h2 := ((suspensionFiberHomeomorph k (N₀.base x)).isOpenEmbedding.comp h1).comp
      a.isOpenEmbedding
    have hb : orientedBaseStabilize k (N₀.base x) = φ' y := rfl
    exact h2
  set F1 : MicrobundleMap β ξ' φ' :=
    { domain := D'
      isOpen_domain := hD'o
      section_mem := hsm
      toFun := F'
      continuousOn := hF'c
      section_eq := hseq
      projection_eq := hpeq
      isOpenEmbedding_fiber := hfib } with hF1
  refine ⟨{
    rank_pos := Nat.succ_pos k
    carrier := L'
    homeo := e'
    normal := ν'
    o := o'
    compatible := ho'
    generator := hog'
    pushes := pushes
    base := φ'
    classify := F1
    positive := ?_ }, ?_⟩
  swap
  · refine ContinuousMap.ext fun x => ?_
    change orientedBaseStabilize k (N₀.base (jL.symm (jL (e x)))) =
      orientedBaseStabilize k (N₀.base (e x))
    rw [jL.symm_apply_apply]
  intro y s hsD hsf hpos
  set x := jL.symm y with hx
  have hxy : jL x = y := jL.apply_symm_apply y
  set a : (Fin (k + 1) → ℝ) → ν.total := fun v => (A (s v)).1 with ha
  set c₂ : (Fin (k + 1) → ℝ) → ℝ := fun v => (A (s v)).2 with hc₂
  have hac : Continuous a := continuous_fst.comp (A.continuous.comp hsf.continuous)
  have hax (v) : ν.bundle.projection (a v) = x := by
    have h1 := hsf.projection v
    change β.projection (s v) = y at h1
    rw [hβp] at h1
    rw [hx, ← h1, jL.symm_apply_apply]
  have hs0 : s 0 = β.sectionMap y := hsf.zero
  have ha0 : a 0 = ν.bundle.sectionMap x := by
    change (A (s 0)).1 = _
    rw [hs0, hAs]
  have hc0 : c₂ 0 = 0 := by
    change (A (s 0)).2 = _
    rw [hs0, hAs]
  obtain ⟨q, hq⟩ := exists_orientedFrame hk ν N₀.o N₀.compatible N₀.generator x
  have hqt (z) : ∃ h : q.frame.total z ∈ ν.total,
      ν.bundle.projection ⟨q.frame.total z, h⟩ = q.frame.base z.1 := q.fibered z
  set s₀ : (Fin k → ℝ) → ν.total := fun w => ⟨q.frame.total (0, w), (hqt _).choose⟩ with hs₀
  have hs₀c : Continuous s₀ := (q.frame.isOpenEmbedding_total.continuous.comp
    (continuous_const.prodMk continuous_id)).subtype_mk _
  have hs₀p (w) : ν.bundle.projection (s₀ w) = x := by
    rw [← hq]
    exact (hqt (0, w)).choose_spec
  have hs₀0 : s₀ 0 = ν.bundle.sectionMap x := by
    refine Subtype.ext ?_
    change q.frame.total (0, 0) = (ν.bundle.sectionMap x).1
    rw [q.frame.total_zero, hq, ν.section_eq]
  have hs₀f : IsFiberFrame ν.bundle x s₀ := ⟨hs₀c, hs₀p, hs₀0, fun w w' h =>
    congrArg Prod.snd (q.frame.isOpenEmbedding_total.injective (congrArg Subtype.val h))⟩
  set O := frameOrientation hk ν N₀.o N₀.compatible N₀.generator with hO
  have hqx : ν.bundle.sectionMap x ∈ (O.chart q).source := by
    refine ⟨(0, 0), ⟨Metric.mem_ball_self q.radius_pos, mem_univ _⟩, ?_⟩
    rw [q.frame.total_zero, hq, ν.section_eq]
  have hs₀pos : O.Positive x s₀ := by
    intro j hj
    have h1 := O.compatible q j x hqx hj
    have h2 : (fun w => (O.chart j ((O.chart q).symm (x, w))).2) =
        fun w => (O.chart j (s₀ w)).2 := by
      funext w
      have h3 : (O.chart q).symm (x, w) = s₀ w := by
        refine Subtype.ext ?_
        change q.frame.total
          ((q.frame.isOpenEmbedding_base.toOpenPartialHomeomorph q.frame.base).symm x, w) =
            q.frame.total (0, w)
        have h4 : (q.frame.isOpenEmbedding_base.toOpenPartialHomeomorph q.frame.base).symm x =
            0 := by
          rw [← hq]
          exact q.frame.isOpenEmbedding_base.toOpenPartialHomeomorph_left_inv q.frame.base
        rw [h4]
      rw [h3]
    rwa [h2] at h1
  obtain ⟨r, hr, hrF⟩ : ∃ r : ℝ, 0 < r ∧ ∀ w : Fin k → ℝ, ‖w‖ ≤ r → s₀ w ∈ N₀.classify.domain := by
    have h1 : s₀ ⁻¹' N₀.classify.domain ∈ 𝓝 0 :=
      (N₀.classify.isOpen_domain.preimage hs₀c).mem_nhds (by
        rw [mem_preimage, hs₀0]
        exact N₀.classify.section_mem x)
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp h1
    exact ⟨r, hr, fun w hw => hsub (by rwa [Metric.mem_closedBall, dist_zero_right])⟩
  set σ : (Fin k → ℝ) → (Fin k → ℝ) := squash k r with hσ
  have hσc : Continuous σ := continuous_squash k r
  have hσi : Injective σ := (isOpenEmbedding_squash k hr).injective
  have hσ0 : σ 0 = 0 := squash_zero k r
  set s₁ : (Fin k → ℝ) → ν.total := s₀ ∘ σ with hs₁
  have hs₁D (w) : s₁ w ∈ N₀.classify.domain := hrF _ (norm_squash_le k hr w)
  have hs₁f : IsFiberFrame ν.bundle x s₁ :=
    ⟨hs₀c.comp hσc, fun w => hs₀p _, by
      change s₀ (σ 0) = _
      rw [hσ0, hs₀0], hs₀f.injective.comp hσi⟩
  have gσ : IsEmbeddingGerm σ := .of_injective hσc hσi hσ0
  have hs₁pos : O.Positive x s₁ := by
    intro j hj
    have gj := O.germ j hs₀f hj
    change germDegree ((fun w => (O.chart j (s₀ w)).2) ∘ σ) = 1
    rw [gj.degree_comp gσ, hs₀pos j hj, one_mul]
    exact germDegree_squash k hr
  set b₀ : OrientedBase k := N₀.base x with hb₀
  have hpos1 : FiberPositive b₀ (fun w => N₀.classify.toFun (s₁ w)) := by
    exact N₀.positive x s₁ hs₁D hs₁f hs₁pos
  obtain ⟨c, hcb, hco⟩ := exists_orientedChart b₀
  have hZ1 : IsZeroFrame b₀ (fun w => N₀.classify.toFun (s₁ w)) := by
    refine ⟨N₀.classify.continuousOn.comp_continuous (hs₀c.comp hσc) hs₁D, fun w => ?_, ?_,
      fun w w' h => ?_⟩
    · change ξ.projection (N₀.classify.toFun (s₁ w)) = _
      rw [N₀.classify.projection_eq _ (hs₁D w), hs₁f.projection]
    · change N₀.classify.toFun (s₁ 0) = _
      rw [hs₁f.zero, N₀.classify.section_eq]
      rfl
    · have h1 := (N₀.classify.isOpenEmbedding_fiber x).injective
        (a₁ := ⟨⟨s₁ w, hs₁D w⟩, hs₁f.projection w⟩)
        (a₂ := ⟨⟨s₁ w', hs₁D w'⟩, hs₁f.projection w'⟩) (Subtype.ext h)
      exact hs₁f.injective (congrArg (fun z => z.1.1) h1)
  have hG1g : IsEmbeddingGerm (fun w => (c.coord (N₀.classify.toFun (s₁ w))).2) := hZ1.coordinate_germ c hcb
  have hG1d : germDegree (fun w => (c.coord (N₀.classify.toFun (s₁ w))).2) = 1 :=
    (fiberPositive_iff c hco hcb hZ1).mp hpos1
  obtain ⟨⟨m, ys, t⟩, hrep0⟩ := Quot.mk_surjective b₀
  have hrep : realizationModelMk (orientedBundleClassifyingSimplicialSet k) m ys t = b₀ := hrep0
  have hW : c.W m ys t := by
    change realizationModelMk (orientedBundleClassifyingSimplicialSet k) m ys t ∈ c.baseSet
    rw [hrep]
    exact hcb
  have hFp : IsPositiveFrameMap (c.F m ys t) := ⟨c.F_zero _ _ _, hco m ys t hW⟩
  have hFs₀ (w : Fin k → ℝ) (hw : ‖w‖ ≤ r) :
      (orientedUniversalTwist k).projection (N₀.classify.toFun (s₀ w)) = b₀ := by
    change ξ.projection (N₀.classify.toFun (s₀ w)) = _
    rw [N₀.classify.projection_eq _ (hrF w hw), hs₀p]
  set G : (Fin k → ℝ) → (Fin k → ℝ) := fun w => (c.coord (N₀.classify.toFun (s₀ w))).2 with hG
  have hGg : IsPunctureGerm G := by
    have htot (w : Fin k → ℝ) (hw : ‖w‖ ≤ r) : N₀.classify.toFun (s₀ w) ∈ c.totalSet := by
      change (orientedUniversalTwist k).projection (N₀.classify.toFun (s₀ w)) ∈ c.baseSet
      rw [hFs₀ w hw]
      exact hcb
    have hball (w : Fin k → ℝ) (hw : w ∈ Metric.closedBall (0 : Fin k → ℝ) r) : ‖w‖ ≤ r := by
      rwa [Metric.mem_closedBall, dist_zero_right] at hw
    have h00 : G 0 = 0 := by
      change (c.coord (N₀.classify.toFun (s₀ 0))).2 = 0
      rw [hs₀0, N₀.classify.section_eq]
      exact congrArg Prod.snd (c.coord_zeroSection b₀ hcb)
    refine ⟨r, hr, ?_, fun w hw => ⟨fun h => ?_, fun h => h ▸ h00⟩⟩
    · exact continuous_snd.comp_continuousOn (c.continuousOn_coord.comp
        (N₀.classify.continuousOn.comp hs₀c.continuousOn fun w hw => hrF w (hball w hw))
        fun w hw => htot w (hball w hw))
    · have h1 : c.coord (N₀.classify.toFun (s₀ w)) = c.coord (N₀.classify.toFun (s₀ 0)) := by
        refine Prod.ext ?_ ?_
        · rw [c.coord_fst, c.coord_fst, hFs₀ w hw, hFs₀ 0 (by rw [norm_zero]; exact hr.le)]
        · change G w = G 0
          rw [h, h00]
      have h2 : N₀.classify.toFun (s₀ w) = N₀.classify.toFun (s₀ 0) := by
        rw [← c.inverse_coord _ (htot w hw),
          ← c.inverse_coord _ (htot 0 (by rw [norm_zero]; exact hr.le)), h1]
      have h3 := (N₀.classify.isOpenEmbedding_fiber x).injective
        (a₁ := ⟨⟨s₀ w, hrF w hw⟩, hs₀p w⟩)
        (a₂ := ⟨⟨s₀ 0, hrF 0 (by rw [norm_zero]; exact hr.le)⟩, hs₀p 0⟩) (Subtype.ext h2)
      exact hs₀f.injective (congrArg (fun z => z.1.1) h3)
  have hGd : germDegree G = 1 := by
    have h1 := isPunctureGerm_comp hGg gσ.isPunctureGerm
    have h2 := h1.2
    rw [germDegree_squash k hr, mul_one] at h2
    exact h2.symm.trans hG1d
  set g₁ : (Fin k → ℝ) → (Fin k → ℝ) := (c.F m ys t).symm ∘ G with hg₁
  have hg₁p := isPunctureGerm_comp hFp.symm.germ.isPunctureGerm hGg
  have hg₁d : germDegree g₁ = 1 := by
    rw [hg₁, hg₁p.2, hFp.symm.degree, hGd, one_mul]
  have hpt (w : Fin k → ℝ) (hw : ‖w‖ ≤ r) :
      (orientedUniversalTwist k).point m ys t (g₁ w) = N₀.classify.toFun (s₀ w) := by
    obtain ⟨u, hu⟩ := exists_point_eq (orientedUniversalTwist k) m ys t (N₀.classify.toFun (s₀ w))
      ((hFs₀ w hw).trans hrep.symm)
    have h1 : G w = c.F m ys t u := by
      change (c.coord (N₀.classify.toFun (s₀ w))).2 = _
      rw [← hu, c.coord_point m ys t u hW]
    rw [← hu]
    change (orientedUniversalTwist k).point m ys t ((c.F m ys t).symm (G w)) = _
    rw [h1, Homeomorph.symm_apply_apply]
  set τ := (q.frame.isOpenEmbedding_total.toOpenPartialHomeomorph q.frame.total) with hτ
  set wq : (Fin (k + 1) → ℝ) → (Fin k → ℝ) := fun v => (τ.symm (a v).1).2 with hwq
  have ha00 : (a 0).1 = q.frame.total (0, 0) := by
    rw [ha0, ν.section_eq, q.frame.total_zero, hq]
  have hτ0 : τ.symm (q.frame.total (0, 0)) = (0, 0) :=
    q.frame.isOpenEmbedding_total.toOpenPartialHomeomorph_left_inv q.frame.total
  have hwq0 : Tendsto wq (𝓝 0) (𝓝 0) := by
    have h1 : ContinuousAt τ.symm ((a 0).1) := by
      refine τ.continuousAt_symm ?_
      rw [hτ, q.frame.isOpenEmbedding_total.toOpenPartialHomeomorph_target, ha00]
      exact mem_range_self _
    have h2 : ContinuousAt wq 0 := continuousAt_snd.comp
      (h1.comp (f := fun v => (a v).1) (continuous_subtype_val.comp hac).continuousAt)
    have h3 : wq 0 = 0 := by
      change (τ.symm (a 0).1).2 = 0
      rw [ha00, hτ0]
    exact h3 ▸ h2.tendsto
  have hav : ∀ᶠ v in 𝓝 (0 : Fin (k + 1) → ℝ), a v = s₀ (wq v) ∧ ‖wq v‖ ≤ r := by
    have ho : IsOpen (q.frame.total '' (Metric.ball 0 q.radius ×ˢ univ)) :=
      q.frame.isOpenEmbedding_total.isOpenMap _ (Metric.isOpen_ball.prod isOpen_univ)
    have h1 : ∀ᶠ v in 𝓝 (0 : Fin (k + 1) → ℝ),
        (a v).1 ∈ q.frame.total '' (Metric.ball 0 q.radius ×ˢ univ) := by
      refine (continuous_subtype_val.comp hac).continuousAt.preimage_mem_nhds (ho.mem_nhds ?_)
      change (a 0).1 ∈ _
      rw [ha00]
      exact ⟨(0, 0), ⟨Metric.mem_ball_self q.radius_pos, mem_univ _⟩, rfl⟩
    filter_upwards [h1, hwq0.eventually (Metric.closedBall_mem_nhds 0 hr)] with v hv hvr
    refine ⟨?_, by rwa [dist_zero_right] at hvr⟩
    obtain ⟨⟨u, w⟩, -, huw⟩ := hv
    have h2 : τ.symm (a v).1 = (u, w) := by
      rw [← huw]
      exact q.frame.isOpenEmbedding_total.toOpenPartialHomeomorph_left_inv q.frame.total
    have h3 : q.frame.base u = x := by
      obtain ⟨hm, hπ⟩ := hqt (u, w)
      have e1 : a v = ⟨q.frame.total (u, w), hm⟩ := Subtype.ext huw.symm
      rw [← hax v, e1, hπ]
    have hu : u = 0 := q.frame.isOpenEmbedding_base.injective (h3.trans hq.symm)
    refine Subtype.ext ?_
    change (a v).1 = q.frame.total (0, wq v)
    have h4 : wq v = w := by
      change (τ.symm (a v).1).2 = w
      rw [h2]
    rw [h4, ← hu, huw]
  set Q : (Fin (k + 1) → ℝ) → (Fin (k + 1) → ℝ) :=
    fun v => Fin.snoc (α := fun _ => ℝ) (wq v) (c₂ v) with hQ
  set htot' : (Fin d → ℝ) × (Fin (k + 1) → ℝ) → Fin (d + (k + 1)) → ℝ :=
    fun z => h (q.frame.total (z.1, Fin.init (α := fun _ => ℝ) z.2), z.2 (Fin.last k)) with hhtot'
  have htoto : IsOpenEmbedding htot' := by
    have h1 : IsOpenEmbedding (Prod.map q.frame.total (id : ℝ → ℝ)) :=
      q.frame.isOpenEmbedding_total.prodMap IsOpenEmbedding.id
    let a2 : (Fin d → ℝ) × (Fin (k + 1) → ℝ) ≃ₜ ((Fin d → ℝ) × (Fin k → ℝ)) × ℝ :=
      ((Homeomorph.refl _).prodCongr (finSnocHomeomorph k).symm).trans
        (Homeomorph.prodAssoc _ _ _).symm
    exact h.isOpenEmbedding.comp (h1.comp a2.isOpenEmbedding)
  set p' : ProductFrame (Subtype.val : L' → Fin (d + (k + 1)) → ℝ) :=
    { base := fun u => jL (q.frame.base u)
      isOpenEmbedding_base := jL.isOpenEmbedding.comp q.frame.isOpenEmbedding_base
      total := htot'
      isOpenEmbedding_total := htoto
      total_zero := fun u => by
        change h (q.frame.total (u, Fin.init (α := fun _ => ℝ) (0 : Fin (k + 1) → ℝ)),
          (0 : Fin (k + 1) → ℝ) (Fin.last k)) = h ((q.frame.base u).1, 0)
        have h0 : Fin.init (α := fun _ => ℝ) (0 : Fin (k + 1) → ℝ) = (0 : Fin k → ℝ) := rfl
        rw [h0, q.frame.total_zero]
        rfl } with hp'
  have hfib' : FiberedFrame ν' p' := by
    intro z
    obtain ⟨hm, hπ⟩ := hqt (z.1, Fin.init (α := fun _ => ℝ) z.2)
    have hmem : p'.total z ∈ ν'.total := by
      change (h.symm (h (q.frame.total (z.1, Fin.init (α := fun _ => ℝ) z.2),
        z.2 (Fin.last k)))).1 ∈ ν.total
      rw [h.symm_apply_apply]
      exact hm
    refine ⟨hmem, ?_⟩
    change β.projection ⟨p'.total z, hmem⟩ = jL (q.frame.base z.1)
    rw [hβp, ← hπ]
    refine congrArg jL (congrArg ν.bundle.projection (Subtype.ext ?_))
    change (h.symm (h (q.frame.total (z.1, Fin.init (α := fun _ => ℝ) z.2),
      z.2 (Fin.last k)))).1 = _
    rw [h.symm_apply_apply]
  have hsign (u : Fin d → ℝ) : p'.sign u = q.frame.sign u := by
    have h1 := germDegree_snocStabilize (q.frame.isPunctureGerm_germ u)
    have h2 : p'.germ u = fun z : Fin (d + k + 1) → ℝ => Fin.snoc (α := fun _ => ℝ)
        (q.frame.germ u (Fin.init (α := fun _ => ℝ) z)) (z (Fin.last (d + k))) := by
      funext z
      change Fin.snoc (α := fun _ => ℝ)
          (q.frame.total (u + leftCoordinates d k (Fin.init (α := fun _ => ℝ) z),
            rightCoordinates d k (Fin.init (α := fun _ => ℝ) z))) (z (Fin.last (d + k))) -
        Fin.snoc (α := fun _ => ℝ) (q.frame.total (u, 0)) (0 : ℝ) = _
      funext i
      induction i using Fin.lastCases with
      | last => simp only [Pi.sub_apply, Fin.snoc_last, sub_zero]
      | cast i =>
        simp only [Pi.sub_apply, Fin.snoc_castSucc]
        rfl
    change germDegree (p'.germ u) = germDegree (q.frame.germ u)
    rw [h2]
    exact h1.2
  have hcls (u : Fin d → ℝ) (z : L) (hz : q.frame.base u = z) (hz' : p'.base u = jL z) :
      p'.classAt u (jL z) hz' =
        (Relative.inducedMap ℤ ({z}ᶜ : Set L) ({jL z}ᶜ : Set L') jLc (hjm z)).homologyMap d
          (q.frame.classAt u z hz) := by
    exact (relativeInducedMap_comp (q.frame.shiftedBase u) jLc
      (hz ▸ q.frame.mapsTo_shiftedBase u) (hjm z) d (localStandardClass d)).symm
  set q' : OrientedFrame ν' o' :=
    { frame := p'
      fibered := hfib'
      radius := q.radius
      radius_pos := q.radius_pos
      agrees := fun u hu => by
        have h1 := q.agrees u hu
        change o' (jL (q.frame.base u)) = p'.sign u • p'.classAt u (jL (q.frame.base u)) rfl
        rw [← hpush' (q.frame.base u), h1, map_zsmul, hsign,
          hcls u (q.frame.base u) rfl rfl] } with hq'
  set O' := frameOrientation (Nat.succ_pos k) ν' o' ho' hog' with hO'
  have hq'x : β.sectionMap y ∈ (O'.chart q').source := by
    refine ⟨(0, 0), ⟨Metric.mem_ball_self q.radius_pos, mem_univ _⟩, ?_⟩
    change p'.total (0, 0) = (β.sectionMap y).1
    rw [p'.total_zero, hsec]
    change (jL (q.frame.base 0)).1 = y.1
    rw [hq, hxy]
  have hdeg' := hpos q' hq'x
  set τ' := (q'.frame.isOpenEmbedding_total.toOpenPartialHomeomorph q'.frame.total) with hτ'
  have hsv (v : Fin (k + 1) → ℝ) : (s v).1 = h ((a v).1, c₂ v) :=
    (congrArg Subtype.val (A.symm_apply_apply (s v))).symm
  have hQev : (fun v => (O'.chart q' (s v)).2) =ᶠ[𝓝 0] Q := by
    filter_upwards [hav] with v hv
    change (τ'.symm (s v).1).2 = Q v
    have h1 : (s v).1 = q'.frame.total (0, Q v) := by
      rw [hsv, hv.1]
      change h (q.frame.total (0, wq v), c₂ v) =
        h (q.frame.total (0, Fin.init (α := fun _ => ℝ) (Q v)), Q v (Fin.last k))
      rw [hQ]
      simp only [Fin.init_snoc, Fin.snoc_last]
    rw [h1]
    exact congrArg Prod.snd
      (q'.frame.isOpenEmbedding_total.toOpenPartialHomeomorph_left_inv q'.frame.total)
  have gQ' : IsEmbeddingGerm (fun v => (O'.chart q' (s v)).2) := O'.germ q' hsf hq'x
  have hQg : IsPunctureGerm Q := gQ'.isPunctureGerm.congr hQev
  have hQd : germDegree Q = 1 := (germDegree_congr gQ'.isPunctureGerm hQev).symm.trans hdeg'
  have hZ2 : IsZeroFrame (orientedBaseStabilize k b₀) (fun v => F' (s v)) := by
    refine ⟨hF'c.comp_continuous hsf.continuous hsD, fun v => ?_, ?_, fun v v' hv => ?_⟩
    · change ξ'.projection (F' (s v)) = _
      rw [hpeq _ (hsD v), hsf.projection]
      rfl
    · change F' (s 0) = _
      rw [hs0, hseq]
      rfl
    · have h1 := (hfib y).injective
        (a₁ := ⟨⟨s v, hsD v⟩, hsf.projection v⟩) (a₂ := ⟨⟨s v', hsD v'⟩, hsf.projection v'⟩)
        (Subtype.ext hv)
      exact hsf.injective (congrArg (fun z => z.1.1) h1)
  obtain ⟨c', hc'b, hc'o⟩ := exists_orientedChart (orientedBaseStabilize k b₀)
  change FiberPositive (orientedBaseStabilize k b₀) (fun v => F' (s v))
  refine (fiberPositive_iff c' hc'o hc'b hZ2).mpr ?_
  set y' := (orientedClassifyingStabilize k).app (.op m) ys with hy'
  have hrep' : realizationModelMk (orientedBundleClassifyingSimplicialSet (k + 1)) m y' t =
      orientedBaseStabilize k b₀ := by
    rw [← hrep]
    rfl
  have hW' : c'.W m y' t := by
    change realizationModelMk (orientedBundleClassifyingSimplicialSet (k + 1)) m y' t ∈ c'.baseSet
    rw [hrep']
    exact hc'b
  have hF'p : IsPositiveFrameMap (c'.F m y' t) := ⟨c'.F_zero _ _ _, hc'o m y' t hW'⟩
  have hgs := germDegree_snocStabilize hg₁p.1
  have h1 := isPunctureGerm_comp hgs.1 hQg
  have h2 := isPunctureGerm_comp hF'p.germ.isPunctureGerm h1.1
  have hev : (fun v => (c'.coord (F' (s v))).2) =ᶠ[𝓝 0]
      (c'.F m y' t) ∘ ((fun z : Fin (k + 1) → ℝ => Fin.snoc (α := fun _ => ℝ)
        (g₁ (Fin.init (α := fun _ => ℝ) z)) (z (Fin.last k))) ∘ Q) := by
    filter_upwards [hav] with v hv
    have e1 : F' (s v) = (orientedUniversalTwist (k + 1)).point m y' t
        (Fin.snoc (α := fun _ => ℝ) (g₁ (wq v)) (c₂ v)) := by
      change orientedTotalStabilize k (N₀.classify.toFun (a v), c₂ v) = _
      rw [hv.1, ← hpt (wq v) hv.2]
      rfl
    change (c'.coord (F' (s v))).2 = c'.F m y' t (Fin.snoc (α := fun _ => ℝ)
      (g₁ (Fin.init (α := fun _ => ℝ) (Q v))) (Q v (Fin.last k)))
    rw [e1, c'.coord_point m y' t _ hW', hQ]
    simp only [Fin.init_snoc, Fin.snoc_last]
  rw [germDegree_congr (h2.1.congr hev.symm) hev, h2.2, h1.2, hgs.2, hF'p.degree, hg₁d, hQd]
  rfl

theorem exists_oriented_collapse_stable (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (Fin d → ℝ) M]
    (μ : ∀ x : M, Relative.Homology ℤ ({x}ᶜ : Set M) d) (hμ : CompatibleLocalClasses d μ)
    (hμg : ∀ x, ∃ e : Relative.Homology ℤ ({x}ᶜ : Set M) d ≃ₗ[ℤ] ℤ, e (μ x) = 1) :
    ∃ (k : ℕ) (φ₀ : C(M, OrientedBase k)), ∀ (s : ℕ) {X : Type} [TopologicalSpace X] (f : C(M, X)),
      ∃ (g : C(Fin (d + (k + s)) → ℝ, MicrobundleThomSpace (orientedThomBundle (k + s) X))) (R : ℝ)
        (_ : ChartedSpace (Fin d → ℝ) (g ⁻¹' zeroSection (orientedThomBundle (k + s) X)))
        (ν : NormalMicrobundle (g ⁻¹' zeroSection (orientedThomBundle (k + s) X)) (k + s))
        (h : ThomTransverse g ν) (e : M ≃ₜ g ⁻¹' zeroSection (orientedThomBundle (k + s) X))
        (o : ∀ y : g ⁻¹' zeroSection (orientedThomBundle (k + s) X),
          Relative.Homology ℤ ({y}ᶜ : Set (g ⁻¹' zeroSection (orientedThomBundle (k + s) X))) d),
        (∀ y, R ≤ ‖y‖ → g y = infinity (orientedThomBundle (k + s) X)) ∧
        CompatibleLocalClasses d o ∧
        (∀ x, (Relative.inducedMap ℤ ({x}ᶜ : Set M)
          ({e x}ᶜ : Set (g ⁻¹' zeroSection (orientedThomBundle (k + s) X))) ⟨e, e.continuous⟩
          (fun _ hy (c : e _ = e x) => hy (e.injective c))).homologyMap d (μ x) = o (e x)) ∧
        (∀ (p : ProductFrame (Subtype.val : g ⁻¹' zeroSection (orientedThomBundle (k + s) X) →
            Fin (d + (k + s)) → ℝ)) (hp : FiberedFrame ν p), h.Positive p hp →
          ∀ u x (c : p.base u = x), o x = p.sign u • p.classAt u x c) ∧
        (∀ x, (h.value (ν.bundle.sectionMap (e x))).2 = f x) ∧
        ∃ γ : C(Fin (d + (k + s)) → ℝ, MicrobundleThomSpace
            (((orientedUniversalTwist (k + s)).universalMicrobundle.comap
              ((orientedBaseStabilizeIter k s).comp φ₀)).prodSpace M)),
          (∀ y, R ≤ ‖y‖ → γ y = MicrobundleThomSpace.infinity _) ∧
            ∀ y, g y = Option.map (fun q => (q.1.1.2, f q.2)) (γ y) := by
  obtain ⟨k, ⟨N₀⟩⟩ := exists_classifiedNormalBundle d M μ hμ hμg
  set φ₀ := N₀.base.comp ⟨N₀.homeo, N₀.homeo.continuous⟩ with hφ₀
  have hs (s : ℕ) : ∃ N : ClassifiedNormalBundle d M μ (k + s),
      N.base.comp ⟨N.homeo, N.homeo.continuous⟩ = (orientedBaseStabilizeIter k s).comp φ₀ := by
    induction s with
    | zero => exact ⟨N₀, (ContinuousMap.id_comp _).symm⟩
    | succ s ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨N₁, h1⟩ := N.exists_stabilize
      exact ⟨N₁, h1.trans (by rw [hN]; rfl)⟩
  refine ⟨k, φ₀, fun s X _ f => ?_⟩
  obtain ⟨N, hN⟩ := hs s
  have h := N.exists_collapse f
  rw [hN] at h
  exact h

end Novikov
