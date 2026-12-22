module

public import Novikov.SmoothStructure.Majorant
public import Novikov.SmoothStructure.Product.Chart

@[expose] public section

noncomputable section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff ENNReal

namespace Novikov

open DiffStructure

theorem fullyNormal_of_metric (Z : Type*) [MetricSpace Z] : FullyNormal Z := by
  intro 𝒰 h𝒰 cov
  let T : Z → Set ℝ := fun x => {r | r ≤ 1 ∧ ∃ U ∈ 𝒰, ball x r ⊆ U}
  have bdd : ∀ x, BddAbove (T x) := fun x => ⟨1, fun r hr => hr.1⟩
  have pos : ∀ x, ∃ r ∈ T x, 0 < r := by
    intro x
    obtain ⟨U, hU, hx⟩ := mem_sUnion.1 (cov ▸ mem_univ x : x ∈ ⋃₀ 𝒰)
    obtain ⟨ε, hε, sub⟩ := Metric.isOpen_iff.1 (h𝒰 U hU) x hx
    exact ⟨min ε 1, ⟨min_le_right _ _, U, hU, (ball_subset_ball (min_le_left _ _)).trans sub⟩,
      lt_min hε one_pos⟩
  let r : Z → ℝ := fun x => sSup (T x)
  have rpos : ∀ x, 0 < r x := by
    intro x
    obtain ⟨s, hs, s0⟩ := pos x
    exact s0.trans_le (le_csSup (bdd x) hs)
  have lip : ∀ x y, r y ≤ r x + dist x y := by
    intro x y
    refine csSup_le ⟨_, (pos y).choose_spec.1⟩ fun s hs => ?_
    obtain ⟨hs1, U, hU, sub⟩ := hs
    rcases le_total s (dist x y) with h | h
    · linarith [(rpos x).le]
    have : s - dist x y ∈ T x := by
      refine ⟨by linarith [dist_nonneg (x := x) (y := y)], U, hU, fun z hz => sub ?_⟩
      rw [mem_ball] at hz ⊢
      linarith [dist_triangle z x y]
    linarith [le_csSup (bdd x) this]
  refine ⟨range fun x => ball x (r x / 8), ?_, ?_, ?_⟩
  · rintro _ ⟨x, rfl⟩
    exact isOpen_ball
  · refine eq_univ_of_forall fun x => ?_
    exact ⟨_, ⟨x, rfl⟩, mem_ball_self (by linarith [rpos x])⟩
  · rintro _ ⟨x, rfl⟩
    have h : r x * (1 / 2) < sSup (T x) := by
      have := rpos x
      change r x * (1 / 2) < r x
      linarith
    obtain ⟨s, ⟨-, U, hU, sub⟩, hs⟩ := exists_lt_of_lt_csSup ⟨_, (pos x).choose_spec.1⟩ h
    refine ⟨U, hU, sUnion_subset ?_⟩
    rintro _ ⟨⟨y, rfl⟩, w, hw, hw'⟩ z hz
    refine sub ?_
    rw [mem_ball] at hw hw' hz ⊢
    have d : dist x y < r x / 8 + r y / 8 := by
      have := dist_triangle x w y
      rw [dist_comm x w] at this
      linarith
    have := lip x y
    linarith [dist_triangle z y x, dist_comm y x]

section Sheaf

variable {M : Type*} [TopologicalSpace M]

abbrev Cyl (M : Type*) := unitInterval × (M × unitInterval)

def cylProj : C(Cyl M, M) :=
  ⟨fun z => z.2.1, continuous_fst.comp continuous_snd⟩

structure IsGoodOver (f : C(Cyl M, Cyl M)) (N : Set M) : Prop where
  level : ∀ z, (f z).2.1 ∈ N → (f z).1 = z.1
  inj : InjOn f (f ⁻¹' (cylProj ⁻¹' N))
  surj : cylProj ⁻¹' N ⊆ range f
  isOpenMap : ∀ O : Set (Cyl M), IsOpen O → O ⊆ f ⁻¹' (cylProj ⁻¹' N) → IsOpen (f '' O)
  zero : ∀ z, (f z).2.1 ∈ N → z.1 = 0 → f z = z
  top : ∀ z, (f z).2.1 ∈ N → ((f z).2.2 = 1 ↔ z.2.2 = 1)
  bot : ∀ y : Cyl M, y.2.1 ∈ N → y.2.2 = 0 →
    ∃ O : Set (Cyl M), IsOpen O ∧ y ∈ O ∧ ∀ z ∈ O, z.2.1 ∈ N → f z = z

def goodSheaf : MapSheaf (Cyl M) (cylProj (M := M)) where
  mem f N := IsOpen N ∧ IsGoodOver f N
  mono f N P hP sub h := by
    obtain ⟨_, h⟩ := h
    have pre : f ⁻¹' (cylProj ⁻¹' P) ⊆ f ⁻¹' (cylProj ⁻¹' N) := preimage_mono (preimage_mono sub)
    exact ⟨hP, ⟨fun z hz => h.level z (sub hz), h.inj.mono pre,
      (preimage_mono sub).trans h.surj, fun O hO s => h.isOpenMap O hO (s.trans pre),
      fun z hz => h.zero z (sub hz), fun z hz => h.top z (sub hz), fun y hy h0 => by
        obtain ⟨O, hO, hy', k⟩ := h.bot y (sub hy) h0
        exact ⟨O ∩ cylProj ⁻¹' P, hO.inter (hP.preimage cylProj.continuous), ⟨hy', hy⟩,
          fun z hz _ => k z hz.1 (sub hz.2)⟩⟩⟩
  congr f g N hN' e h := by
    obtain ⟨_, h⟩ := h
    have inE : ∀ z, (g z).2.1 ∈ N → (f z).2.1 ∈ N := fun z hz => (e z).1.2 hz
    have eq : ∀ z, (f z).2.1 ∈ N → f z = g z := fun z hz => (e z).2 hz
    have pre : g ⁻¹' (cylProj ⁻¹' N) = f ⁻¹' (cylProj ⁻¹' N) := by
      ext z
      exact (e z).1.symm
    refine ⟨hN', ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro z hz
      rw [← eq z (inE z hz)]
      exact h.level z (inE z hz)
    · rw [pre]
      intro a ha b hb ab
      refine h.inj ha hb ?_
      rw [eq a ha, eq b hb]
      exact ab
    · intro y hy
      obtain ⟨z, rfl⟩ := h.surj hy
      exact ⟨z, (eq z hy).symm⟩
    · intro O hO s
      rw [pre] at s
      have : g '' O = f '' O := image_congr fun z hz => (eq z (s hz)).symm
      rw [this]
      exact h.isOpenMap O hO s
    · intro z hz h0
      rw [← eq z (inE z hz)]
      exact h.zero z (inE z hz) h0
    · intro z hz
      rw [← eq z (inE z hz)]
      exact h.top z (inE z hz)
    · intro y hy h0
      obtain ⟨O, hO, hy', k⟩ := h.bot y hy h0
      refine ⟨O ∩ cylProj ⁻¹' N, hO.inter (hN'.preimage cylProj.continuous), ⟨hy', hy⟩,
        fun z hz _ => ?_⟩
      have fz : f z = z := k z hz.1 hz.2
      have m : (f z).2.1 ∈ N := by
        rw [fz]
        exact hz.2
      rw [← eq z m, fz]
  paste f A hA h := by
    have mem : ∀ z : Cyl M, z.2.1 ∈ ⋃₀ A → ∃ N ∈ A, z.2.1 ∈ N := fun z hz => hz
    refine ⟨isOpen_sUnion hA, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro z hz
      obtain ⟨N, hN', m⟩ := mem _ hz
      exact (h N hN').2.level z m
    · intro a ha b hb ab
      obtain ⟨N, hN', m⟩ := mem _ ha
      exact (h N hN').2.inj m (show (f b).2.1 ∈ N by rw [← ab]; exact m) ab
    · intro y hy
      obtain ⟨N, hN', m⟩ := mem _ hy
      exact (h N hN').2.surj m
    · intro O hO s
      have e : f '' O = ⋃ N ∈ A, f '' (O ∩ f ⁻¹' (cylProj ⁻¹' N)) := by
        refine Subset.antisymm ?_ (iUnion₂_subset fun N _ => image_mono inter_subset_left)
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨N, hN', m⟩ := mem _ (s hz)
        exact mem_biUnion hN' ⟨z, ⟨hz, m⟩, rfl⟩
      rw [e]
      refine isOpen_biUnion fun N hN' => (h N hN').2.isOpenMap _ ?_ inter_subset_right
      exact hO.inter (((hA N hN').preimage cylProj.continuous).preimage f.continuous)
    · intro z hz h0
      obtain ⟨N, hN', m⟩ := mem _ hz
      exact (h N hN').2.zero z m h0
    · intro z hz
      obtain ⟨N, hN', m⟩ := mem _ hz
      exact (h N hN').2.top z m
    · intro y hy h0
      obtain ⟨N, hN', m⟩ := mem _ hy
      obtain ⟨O, hO, hy', k⟩ := (h N hN').2.bot y m h0
      exact ⟨O ∩ cylProj ⁻¹' N, hO.inter ((hA N hN').preimage cylProj.continuous), ⟨hy', m⟩,
        fun z hz _ => k z hz.1 hz.2⟩

end Sheaf

def cylIsotopy {M : Type*} [TopologicalSpace M] (H : Cyl M ≃ₜ Cyl M) (h : ∀ z, (H z).1 = z.1) :
    Isotopy (M × unitInterval) (M × unitInterval) :=
  ⟨H, h⟩

theorem exists_isotopy_of_goodOver {M : Type*} [TopologicalSpace M] {f : C(Cyl M, Cyl M)}
    (hf : IsGoodOver f univ) :
    ∃ H : Cyl M ≃ₜ Cyl M, (∀ z, H (f z) = z) ∧ (∀ z, f (H z) = z) ∧ ∀ z, (H z).1 = z.1 := by
  have pre : f ⁻¹' (cylProj ⁻¹' (univ : Set M)) = univ := by simp
  have bij : Bijective f := by
    refine ⟨fun a b h => hf.inj (by rw [pre]; trivial) (by rw [pre]; trivial) h, fun y => ?_⟩
    exact hf.surj (show cylProj y ∈ univ from mem_univ _)
  have om : IsOpenMap f := fun O hO => hf.isOpenMap O hO (by rw [pre]; exact subset_univ _)
  let F : Cyl M ≃ₜ Cyl M :=
    (Equiv.ofBijective f bij).toHomeomorphOfContinuousOpen f.continuous om
  refine ⟨F.symm, fun z => F.symm_apply_apply z, fun z => F.apply_symm_apply z, fun z => ?_⟩
  have h := hf.level (F.symm z) (mem_univ _)
  have e : f (F.symm z) = z := F.apply_symm_apply z
  rw [e] at h
  exact h.symm

theorem concordance_implies_isotopy_majorant {m : ℕ} (hm : 5 ≤ m) {M : Type*} [MetricSpace M]
    [ChartedSpace (ManifoldHalfSpace m) M] (hb : (manifoldModel m).boundary M = ∅)
    {σ σ₁ : DiffStructure (manifoldModel m) M} (Γc : σ.Concordance σ₁)
    (hΓ0 : Γc.total.AgreeNear (σ.prod interval) (univ ×ˢ {0}))
    {C U D V : Set M} (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U)
    (hΓU : Γc.total.restrict ⟨U ×ˢ univ, hU.prod isOpen_univ⟩
      = (σ.prod interval).restrict ⟨U ×ˢ univ, hU.prod isOpen_univ⟩)
    (hD : IsClosed D) (hV : IsOpen V) (hDV : D \ C ⊆ V)
    (ε : C(M, ℝ)) (hε : ∀ x, 0 < ε x) :
    ∃ h : Isotopy (M × unitInterval) (M × unitInterval),
      h.slice 0 = Homeomorph.refl _ ∧
      (σ.prod interval).IsImbeddingNear Γc.total (h.slice 1) ((C ∪ D) ×ˢ univ) ∧
      h.IsRel (Vᶜ ×ˢ univ ∪ univ ×ˢ {0} ∪ C ×ˢ univ) ∧
      h.Respects (univ ×ˢ {1}) ∧
      (∀ t, SurjOn (h.slice t) (univ ×ˢ {1}) (univ ×ˢ {1})) ∧
      ∀ t w, dist (h.slice t w).1 w.1 < ε w.1 := by
  classical
  obtain ⟨n₀, rfl⟩ : ∃ n₀, m = n₀ + 1 := ⟨m - 1, by omega⟩
  set Γ := Γc.total with hΓdef
  have : LocallyCompactSpace (ManifoldHalfSpace (n₀ + 1)) := (manifoldModel (n₀ + 1)).locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (ManifoldHalfSpace (n₀ + 1)) M
  set Θ := σ.prod interval with hΘ
  let Sp : MapSheaf (Cyl M) (cylProj (M := M)) :=
    { mem := fun f N => IsOpen N ∧ ∀ y : M × unitInterval, y.1 ∈ N →
        ∃ (O : Opens (M × unitInterval)) (g : M × unitInterval → M × unitInterval),
          y ∈ O ∧ (∀ w ∈ O, w.1 ∈ N) ∧ (∀ w ∈ O, f (1, g w) = (1, w)) ∧
          Θ.SmoothOn Γ g O ∧ IsOpen (g '' O) ∧ Γ.SmoothOn Θ (fun v => (f (1, v)).2) (g '' O)
      mono := fun f N P hP sub h => ⟨hP, fun y hy => by
        obtain ⟨O, g, hyO, hON, hfg, sg, go, sf⟩ := h.2 y (sub hy)
        let O' : Opens (M × unitInterval) :=
          ⟨O ∩ Prod.fst ⁻¹' P, O.isOpen.inter (hP.preimage continuous_fst)⟩
        have le : (O' : Set (M × unitInterval)) ⊆ O := inter_subset_left
        have img : g '' O' = g '' O ∩ (fun v => (f (1, v)).2) ⁻¹' O' := by
          refine Subset.antisymm ?_ fun v hv => ?_
          · rintro _ ⟨w, hw, rfl⟩
            refine ⟨⟨w, le hw, rfl⟩, ?_⟩
            change (f (1, g w)).2 ∈ O'
            rw [hfg w (le hw)]
            exact hw
          · obtain ⟨⟨w, hw, rfl⟩, h2⟩ := hv
            change (f (1, g w)).2 ∈ O' at h2
            rw [hfg w hw] at h2
            exact ⟨w, h2, rfl⟩
        have o' : IsOpen (g '' O') := by
          rw [img]
          have c : ContinuousOn (fun v => (f (1, v)).2) (g '' O) :=
            (continuous_snd.comp
              (f.continuous.comp (continuous_const.prodMk continuous_id))).continuousOn
          exact c.isOpen_inter_preimage go O'.isOpen
        exact ⟨O', g, ⟨hyO, hy⟩, fun w hw => hw.2, fun w hw => hfg w (le hw),
          sg.restrictSet le, o', sf.restrictSet (image_mono le)⟩⟩
      congr := fun f f' N _ e h => ⟨h.1, fun y hy => by
        obtain ⟨O, g, hyO, hON, hfg, sg, go, sf⟩ := h.2 y hy
        have m1 : ∀ w ∈ O, (f (1, g w)).2.1 ∈ N := fun w hw => by
          rw [hfg w hw]
          exact hON w hw
        have eq : ∀ w ∈ O, f' (1, g w) = (1, w) := fun w hw => by
          rw [← (e _).2 (m1 w hw)]
          exact hfg w hw
        refine ⟨O, g, hyO, hON, eq, sg, go, sf.of_eqOn fun v hv => ?_⟩
        obtain ⟨w, hw, rfl⟩ := hv
        exact congrArg Prod.snd ((e _).2 (m1 w hw)).symm⟩
      paste := fun f A hA h => ⟨isOpen_sUnion hA, fun y hy => by
        obtain ⟨N, hN, hyN⟩ := hy
        obtain ⟨O, g, hyO, hON, rest⟩ := (h N hN).2 y hyN
        exact ⟨O, g, hyO, fun w hw => ⟨N, hN, hON w hw⟩, rest⟩⟩ }
  have local_eq : ∀ (f : C(Cyl M, Cyl M)) (N : Set M), Sp.mem f N →
      ∀ h1 : (M × unitInterval) ≃ₜ (M × unitInterval), (∀ w, f (1, h1 w) = (1, w)) →
      (∀ v, h1 (f (1, v)).2 = v) → ∀ y : M × unitInterval, y.1 ∈ N →
      ∃ O : Opens (M × unitInterval), y ∈ O ∧
        (Γ.comap h1 h1.isOpenEmbedding).restrict O = Θ.restrict O := by
    intro f N mN h1 f1 f1' y hy
    obtain ⟨O, g, hyO, -, hfg, sg, -, sf⟩ := mN.2 y hy
    have gh : ∀ w ∈ O, g w = h1 w := fun w hw => by
      have := f1' (g w)
      rw [hfg w hw] at this
      exact this.symm
    have img : g '' O = h1 '' O := image_congr gh
    refine ⟨O, hyO, restrict_comap_homeomorph h1 (sg.of_eqOn fun w hw => (gh w hw).symm) ?_⟩
    rw [← img]
    refine sf.of_eqOn fun v _ => ?_
    refine h1.injective ?_
    rw [h1.apply_symm_apply, f1']
  let 𝒰 : Set (Set M) := {W | IsOpen W ∧ ∃ e ∈ σ.atlas, closure W ⊆ e.source ∧
    IsCompact (closure W)}
  have 𝒰c : ⋃₀ 𝒰 = univ := by
    refine eq_univ_of_forall fun x => ?_
    obtain ⟨e, he, hx⟩ := σ.cover x
    obtain ⟨K, hK, Ks, Kc⟩ := local_compact_nhds (e.open_source.mem_nhds hx)
    obtain ⟨W, WK, Wo, xW⟩ := _root_.mem_nhds_iff.1 hK
    have cl : closure W ⊆ K := closure_minimal WK Kc.isClosed
    exact ⟨W, ⟨Wo, e, he, cl.trans Ks, Kc.of_isClosed_subset isClosed_closure cl⟩, xW⟩
  have inverse : ∀ (f : C(Cyl M, Cyl M)), IsGoodOver f univ →
      ∃ (h : Isotopy (M × unitInterval) (M × unitInterval)),
        (∀ t w, f (t, h.slice t w) = (t, w)) ∧ (∀ z, h.toHomeomorph (f z) = z) ∧
        (∀ w, f (1, h.slice 1 w) = (1, w)) ∧ ∀ v, h.slice 1 (f (1, v)).2 = v := by
    intro f hf
    obtain ⟨H, Hf, fH, Hlvl⟩ := exists_isotopy_of_goodOver hf
    let h : Isotopy (M × unitInterval) (M × unitInterval) := ⟨H, Hlvl⟩
    have Hs : ∀ t w, H (t, w) = (t, h.slice t w) := fun t w => Prod.ext (Hlvl (t, w)) rfl
    have f1 : ∀ t w, f (t, h.slice t w) = (t, w) := fun t w => by
      rw [← Hs]
      exact fH _
    refine ⟨h, f1, Hf, f1 1, fun v => ?_⟩
    have l : (f (1, v)).1 = 1 := hf.level (1, v) (mem_univ _)
    have e' : (1, (f (1, v)).2) = f (1, v) := Prod.ext l.symm rfl
    have := Hf (1, v)
    rw [← e', Hs] at this
    exact congrArg Prod.snd this
  have crit : (goodSheaf (M := M)).LocalCriterion Sp 𝒰 := by
    intro C₁ D₁ V₁ hC₁ hD₁ hW hV₁ hDV₁ f hf hfC₁
    obtain ⟨W, ⟨Wo, e, he, We, Wc⟩, DW⟩ := hW
    obtain ⟨N, hN, CN, mN⟩ := hfC₁
    obtain ⟨h, ft, Hf, f1, f1'⟩ := inverse f hf.2
    set h1 := h.slice 1 with hh1
    set Γ' := Γ.comap h1 h1.isOpenEmbedding with hΓ'
    have Γ'N : Γ'.restrict ⟨N ×ˢ univ, hN.prod isOpen_univ⟩
        = Θ.restrict ⟨N ×ˢ univ, hN.prod isOpen_univ⟩ :=
      restrict_eq_of_forall fun y hy => local_eq f N mN h1 f1 f1' y hy.1
    have h1near : ∃ Z : Set (M × unitInterval), IsOpen Z ∧ univ ×ˢ {0} ⊆ Z ∧
        ∀ z ∈ Z, h1 z = z := by
      refine ⟨interior {w | f (1, w) = (1, w)}, isOpen_interior, fun y hy => ?_, fun w hw => ?_⟩
      · obtain ⟨Z, hZ, yZ, fZ⟩ := hf.2.bot (1, y) (mem_univ _) hy.2
        have cz : Continuous fun w : M × unitInterval => ((1 : unitInterval), w) :=
          continuous_const.prodMk continuous_id
        have sub : (fun w : M × unitInterval => ((1 : unitInterval), w)) ⁻¹' Z
            ⊆ {w | f (1, w) = (1, w)} := fun w hw => fZ (1, w) hw (mem_univ _)
        exact interior_maximal sub (hZ.preimage cz) yZ
      · have m : w ∈ {w | f (1, w) = (1, w)} := interior_subset hw
        have a : f (1, w) = (1, w) := m
        have b := Hf (1, w)
        rw [a] at b
        exact congrArg Prod.snd b
    have top1 : ∀ w : M × unitInterval, (h1 w).2 = 1 ↔ w.2 = 1 := by
      intro w
      have k := hf.2.top (1, h1 w) (mem_univ _)
      rw [f1] at k
      exact k.symm
    have g1 : ∀ x : M, (h1 (x, 1)).2 = 1 := fun x => (top1 _).2 rfl
    have g1' : ∀ x : M, (h1.symm (x, 1)).2 = 1 := fun x => by
      refine (top1 _).1 ?_
      rw [h1.apply_symm_apply]
    obtain ⟨σ₂, Γ'c, eΓ'c, Γ'0⟩ := exists_concordance_pull hb Γc hΓ0 h1 h1near g1 g1'
    have eΓ' : Γ'c.total = Γ' := eΓ'c
    have clW : closure (V₁ ∩ W) ⊆ closure W := closure_mono inter_subset_right
    obtain ⟨h', h'0, imb, rel, resp, surj⟩ := concordance_implies_isotopy_chart hm hb Γ'c Γ'0
      (C := C₁) (U := N) (D := D₁) (V := V₁ ∩ W) hC₁ hN CN (eΓ' ▸ Γ'N) hD₁ (hV₁.inter Wo)
      (fun x hx => ⟨hDV₁ hx, DW hx.1⟩)
      ⟨e, he, clW.trans We, Wc.of_isClosed_subset isClosed_closure clW⟩
    rw [eΓ'] at imb
    set H' := h'.toHomeomorph with hH'
    have H's : ∀ t w, H' (t, w) = (t, h'.slice t w) := fun t w => Prod.ext (h'.fst_apply _) rfl
    have H'fst : ∀ z, (H'.symm z).1 = z.1 := fun z => by
      have := h'.fst_apply (H'.symm z)
      rw [H'.apply_symm_apply] at this
      exact this.symm
    let g : C(Cyl M, Cyl M) := ⟨fun z => H'.symm (f z), H'.symm.continuous.comp f.continuous⟩
    have id0 : ∀ z : Cyl M, z.1 = 0 → H' z = z := by
      rintro ⟨t, w⟩ rfl
      rw [H's, h'0]
      rfl
    have top : ∀ z : Cyl M, ((H' z).2.2 = 1 ↔ z.2.2 = 1) := by
      rintro ⟨t, w⟩
      rw [H's]
      constructor
      · intro k
        obtain ⟨u, hu, ue⟩ := surj t (show h'.slice t w ∈ univ ×ˢ {1} from ⟨mem_univ _, k⟩)
        rw [← (h'.slice t).injective ue]
        exact hu.2
      · exact fun k => (resp t ⟨mem_univ _, k⟩).2
    obtain ⟨Z, hZ, subZ, fixZ⟩ := rel
    have fixH : ∀ z : Cyl M, z.2 ∈ Z → H' z = z := by
      rintro ⟨t, w⟩ hw
      rw [H's, fixZ t hw, h'0]
      rfl
    have gsymm : ∀ z, H' (g z) = f z := fun z => H'.apply_symm_apply _
    have gopen : IsOpenMap g := fun O hO => by
      have om : IsOpenMap f := fun O hO => hf.2.isOpenMap O hO (by simp)
      have e : g '' O = H'.symm '' (f '' O) := by
        rw [image_image]
        rfl
      rw [e]
      exact H'.symm.isOpenMap _ (om O hO)
    have gg : IsGoodOver g univ := by
      have bf : Function.Bijective f := by
        refine ⟨fun a b k => hf.2.inj (mem_univ _) (mem_univ _) k, fun y => ?_⟩
        exact hf.2.surj (show cylProj y ∈ univ from mem_univ _)
      refine ⟨fun z _ => ?_, ?_, fun y _ => ?_, fun O hO _ => gopen O hO, fun z _ h0 => ?_,
        fun z _ => ?_, fun y _ h0 => ?_⟩
      · exact (H'fst _).trans (hf.2.level z (mem_univ _))
      · exact (H'.symm.injective.comp bf.injective).injOn
      · exact (H'.symm.surjective.comp bf.surjective) y
      · change H'.symm (f z) = z
        rw [hf.2.zero z (mem_univ _) h0, H'.symm_apply_eq, id0 z h0]
      · have k := top (g z)
        rw [gsymm z] at k
        exact k.symm.trans (hf.2.top z (mem_univ _))
      · obtain ⟨Y, hY, yY, fY⟩ := hf.2.bot y (mem_univ _) h0
        refine ⟨Y ∩ Prod.snd ⁻¹' Z, hY.inter (hZ.preimage continuous_snd),
          ⟨yY, subZ (Or.inl (Or.inr ⟨mem_univ _, h0⟩))⟩, fun z hz _ => ?_⟩
        change H'.symm (f z) = z
        rw [fY z hz.1 (mem_univ _), H'.symm_apply_eq, fixH z hz.2]
    refine ⟨g, ⟨isOpen_univ, gg⟩, ?_, ?_⟩
    · have S : (C₁ ∪ V₁ᶜ) ×ˢ univ ⊆ Z := by
        rintro w ⟨hw | hw, -⟩
        · exact subZ (Or.inr ⟨hw, mem_univ _⟩)
        · exact subZ (Or.inl (Or.inl ⟨fun k => hw k.1, mem_univ _⟩))
      obtain ⟨N₀, N₀o, sN, tube⟩ := exists_fixed_tube hZ S
      refine ⟨N₀, N₀o, sN, fun z => ?_⟩
      have a : (f z).2.1 ∈ N₀ → g z = f z := fun k => by
        change H'.symm (f z) = f z
        rw [H'.symm_apply_eq, fixH (f z) (tube ⟨k, mem_univ _⟩)]
      have b : (g z).2.1 ∈ N₀ → g z = f z := fun k => by
        have q := fixH (g z) (tube ⟨k, mem_univ _⟩)
        rw [gsymm z] at q
        exact q.symm
      refine ⟨⟨fun k => ?_, fun k => ?_⟩, b⟩
      · change (f z).2.1 ∈ N₀
        rwa [← b k]
      · change (g z).2.1 ∈ N₀
        rwa [a k]
    · obtain ⟨Q, hQ, hfQ, eQ⟩ := imb
      obtain ⟨N₂, N₂o, sN, tube⟩ := exists_fixed_tube (S := C₁ ∪ D₁) Q.isOpen
        (fun w hw => hQ hw)
      refine ⟨N₂, N₂o, sN, N₂o, fun y hy => ?_⟩
      let O : Opens (M × unitInterval) := ⟨N₂ ×ˢ univ, N₂o.prod isOpen_univ⟩
      have OQ : (O : Set (M × unitInterval)) ⊆ Q := tube
      set h'1 := h'.slice 1 with hh'1
      let G : (M × unitInterval) ≃ₜ (M × unitInterval) := h'1.trans h1
      have gG : ∀ w, g (1, G w) = (1, w) := fun w => by
        change H'.symm (f (1, h1 (h'1 w))) = (1, w)
        rw [f1, H'.symm_apply_eq, H's]
      have a : Θ.SmoothOn Γ' h'1 Q := by
        rw [smoothOn_iff_restrict]
        have c := Γ'.smooth_comap hfQ
        rw [eQ] at c
        exact c
      have b : Γ'.SmoothOn Γ h1 univ := Γ.smoothOn_comap h1.isOpenEmbedding
      have c : Γ.SmoothOn Γ' h1.symm univ := by
        have : Nonempty (M × unitInterval) := ⟨y⟩
        have k := Γ.smoothOn_invFun_comap h1.isOpenEmbedding
        have e : invFun h1 = h1.symm := by
          funext z
          refine h1.injective ?_
          rw [h1.apply_symm_apply]
          exact invFun_eq (h1.surjective z)
        rw [e, h1.surjective.range_eq] at k
        exact k
      have d : Γ'.SmoothOn Θ h'1.symm (h'1 '' O) := by
        have eO : (Γ'.comap h'1 h'1.isOpenEmbedding).restrict O = Θ.restrict O := by
          have v : IsOpenEmbedding (Subtype.val : O → M × unitInterval) :=
            O.isOpen.isOpenEmbedding_subtypeVal
          change (Γ'.comap h'1 h'1.isOpenEmbedding).comap _ v = Θ.restrict O
          rw [comap_comp]
          have vq : IsOpenEmbedding (Set.inclusion OQ) :=
            Opens.isOpenEmbedding_of_le (U := O) (V := Q) OQ
          have := congrArg (fun τ : DiffStructure _ Q => τ.comap (Set.inclusion OQ) vq) eQ
          simp only [DiffStructure.restrict, comap_comp] at this
          exact this
        have k := smoothOn_id_of_restrict_eq eO.symm
        have l : (Γ'.comap h'1 h'1.isOpenEmbedding).SmoothOn Γ' h'1 univ :=
          Γ'.smoothOn_comap h'1.isOpenEmbedding
        have r : Θ.SmoothOn Γ' h'1 O := a.restrictSet OQ
        have l' : Γ'.SmoothOn (Γ'.comap h'1 h'1.isOpenEmbedding) h'1.symm univ := by
          have : Nonempty (M × unitInterval) := ⟨y⟩
          have q := Γ'.smoothOn_invFun_comap h'1.isOpenEmbedding
          have e : invFun h'1 = h'1.symm := by
            funext z
            refine h'1.injective ?_
            rw [h'1.apply_symm_apply]
            exact invFun_eq (h'1.surjective z)
          rw [e, h'1.surjective.range_eq] at q
          exact q
        have k' := smoothOn_id_of_restrict_eq eO
        have m1 : Γ'.SmoothOn (Γ'.comap h'1 h'1.isOpenEmbedding) h'1.symm (h'1 '' O) :=
          l'.restrictSet (subset_univ _)
        have m2 := SmoothOn.trans m1 k' (s := h'1 '' O) (by
          rintro _ ⟨w, hw, rfl⟩
          rwa [h'1.symm_apply_apply])
        exact m2
      refine ⟨O, G, ⟨hy, mem_univ _⟩, fun w hw => hw.1, fun w _ => gG w, ?_, ?_, ?_⟩
      · exact (SmoothOn.trans (a.restrictSet OQ) b (mapsTo_univ _ _) : Θ.SmoothOn Γ (h1 ∘ h'1) O)
      · exact G.isOpenMap _ O.isOpen
      · have q := SmoothOn.trans (c.restrictSet (subset_univ (G '' O))) d (by
          rintro _ ⟨w, hw, rfl⟩
          refine ⟨w, hw, ?_⟩
          change h'1 w = h1.symm (h1 (h'1 w))
          rw [h1.symm_apply_apply])
        refine q.of_eqOn fun v _ => ?_
        have e : f (1, v) = (1, h1.symm v) := by
          have := f1 (h1.symm v)
          rwa [h1.apply_symm_apply] at this
        change (H'.symm (f (1, v))).2 = h'1.symm (h1.symm v)
        rw [e]
        refine h'1.injective ?_
        rw [h'1.apply_symm_apply]
        have k := H'.apply_symm_apply (1, h1.symm v)
        have l : (H'.symm (1, h1.symm v)).1 = 1 := H'fst _
        have m : (1, (H'.symm (1, h1.symm v)).2) = H'.symm (1, h1.symm v) := Prod.ext l.symm rfl
        rw [← m, H's] at k
        exact (Prod.ext_iff.1 k).2
  let 𝒱 : Set (Set M) := {Y | IsOpen Y ∧ ∀ a ∈ Y, ∀ b ∈ Y, dist a b < ε b}
  have 𝒱c : ⋃₀ 𝒱 = univ := by
    refine eq_univ_of_forall fun x => ?_
    have h2 : 0 < ε x / 2 := half_pos (hε x)
    have near : ∀ᶠ y in 𝓝 x, ε x / 2 < ε y :=
      ε.continuous.continuousAt.eventually_const_lt (by linarith [hε x])
    obtain ⟨δ, hδ, sub⟩ := Metric.eventually_nhds_iff.1 near
    refine ⟨ball x (min δ (ε x / 4)), ⟨isOpen_ball, fun a ha b hb' => ?_⟩,
      mem_ball_self (lt_min hδ (by linarith [hε x]))⟩
    rw [mem_ball] at ha hb'
    have e1 := sub (hb'.trans_le (min_le_left _ _))
    have e2 := ha.trans_le (min_le_right _ _)
    have e3 := hb'.trans_le (min_le_right _ _)
    linarith [dist_triangle_right a b x]
  have idgood : IsGoodOver (ContinuousMap.id (Cyl M)) (univ : Set M) := by
    refine ⟨fun _ _ => rfl, Function.injective_id.injOn, fun y _ => ⟨y, rfl⟩,
      fun O hO _ => ?_, fun _ _ _ => rfl, fun _ _ => Iff.rfl,
      fun y _ _ => ⟨univ, isOpen_univ, mem_univ _, fun _ _ _ => rfl⟩⟩
    change IsOpen (id '' O)
    rwa [image_id]
  have idC : Sp.MemNear (ContinuousMap.id (Cyl M)) C := by
    refine ⟨U, hU, hCU, hU, fun y hy => ?_⟩
    let O : Opens (M × unitInterval) := ⟨U ×ˢ univ, hU.prod isOpen_univ⟩
    refine ⟨O, id, ⟨hy, mem_univ _⟩, fun w hw => hw.1, fun w _ => rfl,
      smoothOn_id_of_restrict_eq hΓU.symm, ?_, ?_⟩
    · rw [image_id]
      exact O.isOpen
    · rw [image_id]
      exact smoothOn_id_of_restrict_eq hΓU
  obtain ⟨g, hg, near, ⟨N', N'o, CDN, mN⟩, N₀, N₀o, CN₀, eqg⟩ :=
    MapSheaf.approximation (fullyNormal_of_metric M) goodSheaf Sp (𝒰 := 𝒰)
      (fun W hW => hW.1) 𝒰c crit (ContinuousMap.id _) ⟨isOpen_univ, idgood⟩ hC hD hV hDV idC
      (𝒱 := 𝒱) (fun Y hY => hY.1) 𝒱c
  obtain ⟨h, ft, Hf, f1, f1'⟩ := inverse g hg.2
  have h0 : h.slice 0 = Homeomorph.refl _ := by
    refine Homeomorph.ext fun w => ?_
    have z : g (0, w) = (0, w) := hg.2.zero (0, w) (mem_univ _) rfl
    have k := Hf (0, w)
    rw [z] at k
    exact congrArg Prod.snd k
  refine ⟨h, h0, ?_, ?_, ?_, ?_, ?_⟩
  · let A : Opens (M × unitInterval) := ⟨N' ×ˢ univ, N'o.prod isOpen_univ⟩
    have eA : (Γ.comap (h.slice 1) (h.slice 1).isOpenEmbedding).restrict A = Θ.restrict A :=
      restrict_eq_of_forall fun y hy => local_eq g N' mN (h.slice 1) f1 f1' y hy.1
    refine ⟨A, prod_mono CDN subset_rfl,
      (h.slice 1).isOpenEmbedding.comp A.isOpen.isOpenEmbedding_subtypeVal, ?_⟩
    rw [← eA]
    exact (comap_comp Γ A.isOpen.isOpenEmbedding_subtypeVal (h.slice 1).isOpenEmbedding).symm
  · have fixg : ∀ (t : unitInterval) (w : M × unitInterval), g (t, w) = (t, w) →
        h.slice t w = w := by
      intro t w k
      have q := Hf (t, w)
      rw [k] at q
      exact congrArg Prod.snd q
    let B : Set (M × unitInterval) := interior {w | ∀ t, g (t, w) = (t, w)}
    refine ⟨N₀ ×ˢ univ ∪ B, (N₀o.prod isOpen_univ).union isOpen_interior, ?_, fun t w hw => ?_⟩
    · rintro w ((hw | hw) | hw)
      · exact Or.inl ⟨CN₀ (Or.inr hw.1), mem_univ _⟩
      · refine Or.inr (mem_interior_iff_mem_nhds.2 ?_)
        have near0 : ∀ t : unitInterval, ∀ᶠ z : (M × unitInterval) × unitInterval in 𝓝 (w, t),
            g (z.2, z.1) = (z.2, z.1) := by
          intro t
          obtain ⟨Y, hY, yY, fY⟩ := hg.2.bot (t, w) (mem_univ _) hw.2
          have c : Continuous fun z : (M × unitInterval) × unitInterval => (z.2, z.1) :=
            continuous_snd.prodMk continuous_fst
          exact mem_of_superset ((hY.preimage c).mem_nhds yY) fun z hz => fY _ hz (mem_univ _)
        have k := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := w)
          (P := fun w t => g (t, w) = (t, w)) fun t _ => near0 t
        exact k.mono fun v hv t => hv t (mem_univ _)
      · exact Or.inl ⟨CN₀ (Or.inl hw.1), mem_univ _⟩
    · have k : h.slice t w = w := by
        rcases hw with hw | hw
        · refine fixg t w ((eqg (t, w)).2 ?_)
          exact ((eqg (t, w)).1.2 hw.1)
        · exact fixg t w (interior_subset hw t)
      rw [k, h0]
      rfl
  · intro t w hw
    refine ⟨mem_univ _, ?_⟩
    have k := hg.2.top (t, h.slice t w) (mem_univ _)
    rw [ft] at k
    exact k.1 hw.2
  · intro t w hw
    have q : (g (t, w)).1 = t := hg.2.level (t, w) (mem_univ _)
    have e : (t, (g (t, w)).2) = g (t, w) := Prod.ext q.symm rfl
    have inv : h.slice t (g (t, w)).2 = w := by
      have k := Hf (t, w)
      have l : h.toHomeomorph (t, (g (t, w)).2) = (t, h.slice t (g (t, w)).2) :=
        Prod.ext (h.fst_apply _) rfl
      rw [← e, l] at k
      exact congrArg Prod.snd k
    exact ⟨(g (t, w)).2, ⟨mem_univ _, (hg.2.top (t, w) (mem_univ _)).2 hw.2⟩, inv⟩
  · intro t w
    obtain ⟨Y, hY, m1, m2⟩ := near (t, h.slice t w)
    have e : g (t, h.slice t w) = (t, w) := ft t w
    change (g (t, h.slice t w)).2.1 ∈ Y at m2
    rw [e] at m2
    exact hY.2 _ m1 _ m2

end Novikov
