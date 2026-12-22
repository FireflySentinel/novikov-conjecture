module

public import Novikov.SmoothStructure.Basic
public import Novikov.SmoothStructure.Product.Extension
public import Novikov.SmoothStructure.Product.Tube
public import Novikov.SmoothStructure.Product.Isotopy
public import Novikov.SmoothStructure.ProductTheorem.Unique

@[expose] public section

open Set Function Topology TopologicalSpace Filter Metric
open scoped Manifold ContDiff ENNReal

namespace Novikov

open DiffStructure

def DiffStructure.IsProductAlongNearOn {E H E' H' : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
    {M P : Type*} [TopologicalSpace M] [TopologicalSpace P] {W : Opens (M × P)}
    (Θ : DiffStructure (I.prod J) W) (τ : DiffStructure J P) (A : Set (M × P)) : Prop :=
  ∀ z ∈ A, ∃ (U : Opens M) (V : Opens P) (ρ : DiffStructure I U)
    (h : ∀ (u : U) (v : V), ((u : M), (v : P)) ∈ W), z.1 ∈ U ∧ z.2 ∈ V ∧
      Θ.comap (fun w : U × V => (⟨((w.1 : M), (w.2 : P)), h w.1 w.2⟩ : W))
        (IsOpenEmbedding.of_comp _ W.isOpen.isOpenEmbedding_subtypeVal
          (U.isOpen.isOpenEmbedding_subtypeVal.prodMap V.isOpen.isOpenEmbedding_subtypeVal))
        = ρ.prod (τ.restrict V)

theorem concordance_implies_isotopy {m : ℕ} {M : Type*} [MetricSpace M]
    [ChartedSpace (ManifoldHalfSpace m) M] {σ σ' : DiffStructure (manifoldModel m) M}
    (Γ : σ.Concordance σ')
    (hΓ : Γ.total.AgreeNear (σ.prod interval) (univ ×ˢ {0}))
    {C U D V : Set M} (hC : IsClosed C) (hU : IsOpen U) (hCU : C ⊆ U)
    (hΓU : Γ.total.restrict ⟨U ×ˢ univ, hU.prod isOpen_univ⟩
      = (σ.prod interval).restrict ⟨U ×ˢ univ, hU.prod isOpen_univ⟩)
    (hD : IsClosed D) (hV : IsOpen V) (hDV : D \ C ⊆ V)
    (ε : C(M × unitInterval, ℝ≥0∞)) (hε : ∀ x, 0 < ε x)
    (hm : 6 ≤ m ∨ m = 5 ∧ (manifoldModel m).boundary M ⊆ U) :
    ∃ h : Isotopy (M × unitInterval) (M × unitInterval),
      h.slice 0 = Homeomorph.refl _ ∧
      (σ.prod interval).IsImbeddingNear Γ.total (h.slice 1) ((C ∪ D) ×ˢ univ) ∧
      h.IsRel (Vᶜ ×ˢ univ ∪ univ ×ˢ {0} ∪ C ×ˢ univ) ∧
      h.Respects (univ ×ˢ {1}) ∧
      (∀ t, SurjOn (h.slice t) (univ ×ˢ {1}) (univ ×ˢ {1})) ∧
      ∀ t x, edist (h.slice t x) x < ε x :=
  concordance_implies_isotopy_of_product_bottom Γ hΓ hC hU hCU hΓU hD hV hDV ε hε hm

theorem local_product_structure {m s : ℕ} (hs : 1 ≤ s) {M : Type*} [TopologicalSpace M]
    [MetrizableSpace M] [ChartedSpace (ManifoldHalfSpace m) M]
    (W : Opens (M × (Fin s → ℝ)))
    (σs : DiffStructure ((manifoldModel m).prod 𝓘(ℝ, Fin s → ℝ)) W)
    {C D : Set M} (hC : IsClosed C) (hσC : σs.IsProductAlongNearOn (euclidean s) (C ×ˢ {0}))
    (hD : IsClosed D) (V : Opens (M × (Fin s → ℝ))) (hVW : V ≤ W)
    (hDV : (D \ C) ×ˢ {0} ⊆ (V : Set (M × (Fin s → ℝ))))
    (hm : 6 ≤ m ∨ 5 ≤ m ∧ (manifoldModel m).boundary M ⊆ C) :
    ∃ σs' : DiffStructure ((manifoldModel m).prod 𝓘(ℝ, Fin s → ℝ)) W,
      σs'.IsProductAlongNearOn (euclidean s) (D ×ˢ {0}) ∧
      ∃ Γ : σs.Concordance σs', Γ.IsConditioned ∧
        Γ.IsRel {w : W | w.1 ∉ V ∨ w.1 ∈ C ×ˢ {0}} := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have m5 : 5 ≤ n + 1 := by omega
  let _ := TopologicalSpace.metrizableSpaceMetric M
  set std := euclidean s with hstd
  let O : Set M := {x | ∃ (U : Opens M) (V : Opens (Fin s → ℝ))
    (ρ : DiffStructure (manifoldModel (n + 1)) U) (h : ∀ (u : U) (v : V), ((u : M), (v : Fin s → ℝ)) ∈ W),
    x ∈ U ∧ (0 : Fin s → ℝ) ∈ V ∧
      σs.comap (fun w : U × V => (⟨((w.1 : M), (w.2 : Fin s → ℝ)), h w.1 w.2⟩ : W))
        (IsOpenEmbedding.of_comp _ W.isOpen.isOpenEmbedding_subtypeVal
          (U.isOpen.isOpenEmbedding_subtypeVal.prodMap V.isOpen.isOpenEmbedding_subtypeVal))
        = ρ.prod (std.restrict V)}
  have Oo : IsOpen O := by
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    obtain ⟨U, V', ρ, h, hxU, h0, e⟩ := hx
    exact mem_of_superset (U.isOpen.mem_nhds hxU) fun y hy => ⟨U, V', ρ, h, hy, h0, e⟩
  have CO : C ⊆ O := fun x hx => hσC (x, 0) ⟨hx, rfl⟩
  choose U₀ V₀ ρ₀ h₀ xU₀ z₀ e₀ using fun x : O => x.2
  have ball₀ : ∀ x : O, ∃ r > 0, ball (0 : Fin s → ℝ) r ⊆ V₀ x := fun x =>
    Metric.isOpen_iff.1 (V₀ x).isOpen 0 (z₀ x)
  choose rad radpos radsub using ball₀
  have U₀O : ∀ x : O, (U₀ x : Set M) ⊆ O := fun x y hy =>
    ⟨U₀ x, V₀ x, ρ₀ x, h₀ x, hy, z₀ x, e₀ x⟩
  let B : O → Opens (Fin s → ℝ) := fun x => ⟨ball 0 (rad x), isOpen_ball⟩
  have BV : ∀ x, B x ≤ V₀ x := fun x => radsub x
  have inW : ∀ (x : O) (A : Opens M), A ≤ U₀ x → ∀ (B' : Opens (Fin s → ℝ)), B' ≤ V₀ x →
      ∀ (a : A) (b : B'), ((a : M), (b : Fin s → ℝ)) ∈ W := fun x A hA B' hB a b =>
    h₀ x ⟨a, hA a.2⟩ ⟨b, hB b.2⟩
  have loc : ∀ (x : O) (A : Opens M) (hA : A ≤ U₀ x) (B' : Opens (Fin s → ℝ)) (hB : B' ≤ V₀ x)
      (f : A × B' → W) (hf : IsOpenEmbedding f)
      (_ : ∀ w, (f w : M × (Fin s → ℝ)) = ((w.1 : M), (w.2 : Fin s → ℝ))),
      σs.comap f hf = ((ρ₀ x).comap (Opens.inclusion hA)
        (Opens.isOpenEmbedding_of_le hA)).prod (std.restrict B') := by
    intro x A hA B' hB f hf ef
    have iA : IsOpenEmbedding (Opens.inclusion hA) := Opens.isOpenEmbedding_of_le hA
    have iB : IsOpenEmbedding (Opens.inclusion hB) := Opens.isOpenEmbedding_of_le hB
    have r : std.restrict B' = (std.restrict (V₀ x)).comap (Opens.inclusion hB) iB := by
      simp only [DiffStructure.restrict, comap_comp]
      rfl
    rw [r, ← comap_prod (ρ₀ x) (std.restrict (V₀ x)) iA iB, ← e₀ x, comap_comp]
    congr 1
    funext w
    exact Subtype.ext (ef w)
  let Ω : Opens M := ⟨O, Oo⟩
  let Wx : O → Opens Ω := fun x =>
    ⟨Subtype.val ⁻¹' (U₀ x : Set M), (U₀ x).isOpen.preimage continuous_subtype_val⟩
  let k : ∀ x, Wx x → U₀ x := fun x w => ⟨w.1.1, w.2⟩
  have ko : ∀ x, IsOpenEmbedding (k x) := fun x => by
    refine IsOpenEmbedding.of_comp (k x) (U₀ x).isOpen.isOpenEmbedding_subtypeVal ?_
    exact Ω.isOpen.isOpenEmbedding_subtypeVal.comp (Wx x).isOpen.isOpenEmbedding_subtypeVal
  obtain ⟨ρO, hρO⟩ : ∃ ρO : DiffStructure (manifoldModel (n + 1)) Ω,
      ∀ x, ρO.restrict (Wx x) = (ρ₀ x).comap (k x) (ko x) := by
    refine exists_glue Wx (fun y => ⟨⟨y.1, y.2⟩, xU₀ ⟨y.1, y.2⟩⟩) _ fun x y => ?_
    set Z : Opens Ω := Wx x ⊓ Wx y with hZ
    let A : Opens M := U₀ x ⊓ U₀ y
    let B' : Opens (Fin s → ℝ) := B x ⊓ B y
    have Bne : Nonempty B' :=
      ⟨⟨0, mem_ball_self (radpos x), mem_ball_self (radpos y)⟩⟩
    have Ax : A ≤ U₀ x := inf_le_left
    have Ay : A ≤ U₀ y := inf_le_right
    have Bx : B' ≤ V₀ x := inf_le_left.trans (BV x)
    have By : B' ≤ V₀ y := inf_le_right.trans (BV y)
    let f : A × B' → W := fun w => ⟨((w.1 : M), (w.2 : Fin s → ℝ)), inW x A Ax B' Bx w.1 w.2⟩
    have fo : IsOpenEmbedding f :=
      IsOpenEmbedding.of_comp _ W.isOpen.isOpenEmbedding_subtypeVal
        (A.isOpen.isOpenEmbedding_subtypeVal.prodMap B'.isOpen.isOpenEmbedding_subtypeVal)
    have same := (loc x A Ax B' Bx f fo fun _ => rfl).symm.trans
      (loc y A Ay B' By f fo fun _ => rfl)
    have cancel := prod_right_cancel same
    let l : Z → A := fun w => ⟨w.1.1, w.2.1, w.2.2⟩
    have lo : IsOpenEmbedding l := by
      refine IsOpenEmbedding.of_comp l A.isOpen.isOpenEmbedding_subtypeVal ?_
      exact Ω.isOpen.isOpenEmbedding_subtypeVal.comp Z.isOpen.isOpenEmbedding_subtypeVal
    have := congrArg (fun τ : DiffStructure _ A => τ.comap l lo) cancel
    simp only [comap_comp] at this ⊢
    exact this
  have ρOx : ∀ (x : O) (A : Opens M) (hA : A ≤ U₀ x) (g : A → Ω) (hg : IsOpenEmbedding g)
      (_ : ∀ a, (g a : M) = a), ρO.comap g hg
      = (ρ₀ x).comap (Opens.inclusion hA) (Opens.isOpenEmbedding_of_le hA) := by
    intro x A hA g hg eg
    let g' : A → Wx x := fun a => ⟨g a, show (g a : M) ∈ U₀ x by rw [eg]; exact hA a.2⟩
    have go' : IsOpenEmbedding g' :=
      IsOpenEmbedding.of_comp g' (Wx x).isOpen.isOpenEmbedding_subtypeVal hg
    have := congrArg (fun τ : DiffStructure _ (Wx x) => τ.comap g' go') (hρO x)
    simp only [DiffStructure.restrict, comap_comp] at this
    have e1 : Subtype.val ∘ g' = g := rfl
    have e2 : k x ∘ g' = Opens.inclusion hA := funext fun a => Subtype.ext (eg a)
    simp only [e1, e2] at this
    exact this
  let T : Opens (M × (Fin s → ℝ)) :=
    ⟨⋃ x : O, (U₀ x : Set M) ×ˢ (B x : Set (Fin s → ℝ)),
      isOpen_iUnion fun x => (U₀ x).isOpen.prod (B x).isOpen⟩
  have TW : T ≤ W := by
    intro z hz
    obtain ⟨x, hx⟩ := mem_iUnion.1 hz
    exact h₀ x ⟨z.1, hx.1⟩ ⟨z.2, BV x hx.2⟩
  have TO : ∀ z ∈ T, z.1 ∈ O := by
    intro z hz
    obtain ⟨x, hx⟩ := mem_iUnion.1 hz
    exact U₀O x hx.1
  have OT : ∀ x ∈ O, (x, (0 : Fin s → ℝ)) ∈ T := fun x hx =>
    mem_iUnion.2 ⟨⟨x, hx⟩, xU₀ ⟨x, hx⟩, mem_ball_self (radpos _)⟩
  let iT : T → W := fun z => ⟨z.1, TW z.2⟩
  have iTo : IsOpenEmbedding iT :=
    IsOpenEmbedding.of_comp iT W.isOpen.isOpenEmbedding_subtypeVal
      T.isOpen.isOpenEmbedding_subtypeVal
  let kT : T → Ω × (Fin s → ℝ) := fun z => (⟨z.1.1, TO z.1 z.2⟩, z.1.2)
  have kTo : IsOpenEmbedding kT := by
    refine IsOpenEmbedding.of_comp kT
      (Ω.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id) ?_
    exact T.isOpen.isOpenEmbedding_subtypeVal
  have ET : σs.comap iT iTo = (ρO.prod std).comap kT kTo := by
    let Q : O → Opens T := fun x =>
      ⟨Subtype.val ⁻¹' ((U₀ x : Set M) ×ˢ (B x : Set (Fin s → ℝ))),
        ((U₀ x).isOpen.prod (B x).isOpen).preimage continuous_subtype_val⟩
    refine eq_of_restrict_cover Q (fun z => ?_) fun x => ?_
    · obtain ⟨x, hx⟩ := mem_iUnion.1 z.2
      exact ⟨x, hx⟩
    have qT : ∀ w : U₀ x × B x, ((w.1 : M), (w.2 : Fin s → ℝ)) ∈ T := fun w =>
      mem_iUnion.2 ⟨x, w.1.2, w.2.2⟩
    let q : U₀ x × B x → T := fun w => ⟨_, qT w⟩
    have qo : IsOpenEmbedding q :=
      IsOpenEmbedding.of_comp q T.isOpen.isOpenEmbedding_subtypeVal
        ((U₀ x).isOpen.isOpenEmbedding_subtypeVal.prodMap (B x).isOpen.isOpenEmbedding_subtypeVal)
    have eq : (σs.comap iT iTo).comap q qo = ((ρO.prod std).comap kT kTo).comap q qo := by
      rw [comap_comp, comap_comp]
      have l := loc x (U₀ x) le_rfl (B x) (BV x) (iT ∘ q) (iTo.comp qo) fun _ => rfl
      rw [l]
      let g : U₀ x → Ω := fun a => ⟨a.1, U₀O x a.2⟩
      have go : IsOpenEmbedding g :=
        IsOpenEmbedding.of_comp g Ω.isOpen.isOpenEmbedding_subtypeVal
          (U₀ x).isOpen.isOpenEmbedding_subtypeVal
      rw [← ρOx x (U₀ x) le_rfl g go fun _ => rfl]
      exact (comap_prod ρO std go (B x).isOpen.isOpenEmbedding_subtypeVal).symm
    let u : Q x → U₀ x × B x := fun z => (⟨z.1.1.1, z.2.1⟩, ⟨z.1.1.2, z.2.2⟩)
    have uo : IsOpenEmbedding u := by
      refine IsOpenEmbedding.of_comp u qo ?_
      exact (Q x).isOpen.isOpenEmbedding_subtypeVal
    have := congrArg (fun τ : DiffStructure _ (U₀ x × B x) => τ.comap u uo) eq
    simp only [comap_comp] at this
    change (σs.comap iT iTo).comap Subtype.val (Q x).isOpen.isOpenEmbedding_subtypeVal
      = ((ρO.prod std).comap kT kTo).comap Subtype.val (Q x).isOpen.isOpenEmbedding_subtypeVal
    simp only [comap_comp]
    exact this
  obtain ⟨O₁, O₁o, CO₁, c₁⟩ := normal_exists_closure_subset hC Oo CO
  obtain ⟨O₁', O₁'o, c₁O₁', c₁'⟩ := normal_exists_closure_subset isClosed_closure Oo c₁
  have O₁'' := c₁O₁'
  obtain ⟨P₁, P₁o, c₁P, cP⟩ := normal_exists_closure_subset (isClosed_closure (s := O₁))
    O₁'o c₁O₁'
  obtain ⟨O₂, O₂o, c₁'O₂, c₂⟩ := normal_exists_closure_subset (isClosed_closure (s := O₁'))
    Oo c₁'
  obtain ⟨O₃, O₃o, c₂O₃, c₃⟩ := normal_exists_closure_subset (isClosed_closure (s := O₂)) Oo c₂
  let G : Set M := {x | (x, (0 : Fin s → ℝ)) ∈ (V : Set (M × (Fin s → ℝ)))} ∩ Cᶜ
  have Go : IsOpen G :=
    (V.isOpen.preimage (continuous_id.prodMk continuous_const)).inter hC.isOpen_compl
  have D'G : D \ O₁ ⊆ G := by
    intro x hx
    have nC : x ∉ C := fun h => hx.2 (CO₁ h)
    exact ⟨hDV ⟨⟨hx.1, nC⟩, rfl⟩, nC⟩
  obtain ⟨M₀, M₀o, D'M, cM⟩ := normal_exists_closure_subset (hD.sdiff O₁o) Go D'G
  let M' : Opens M := ⟨M₀, M₀o⟩
  let β : M → ℝ := fun x => min (gauge M₀ x) (gauge (V : Set (M × (Fin s → ℝ))) (x, 0)) / 2
  have βc : Continuous β :=
    (continuous_gauge.min (continuous_gauge.comp
      (continuous_id.prodMk continuous_const))).div_const 2
  have β0 : ∀ x, 0 ≤ β x := fun x =>
    div_nonneg (le_min (gauge_nonneg _) (gauge_nonneg _)) zero_le_two
  have βpos : ∀ x ∈ M₀, 0 < β x := fun x hx =>
    half_pos (lt_min (gauge_pos M₀o hx)
      (gauge_pos V.isOpen (cM (subset_closure hx)).1))
  have βz : ∀ x ∉ M₀, β x = 0 := fun x hx => by
    change min (gauge M₀ x) _ / 2 = 0
    rw [gauge_eq_zero hx, min_eq_left (gauge_nonneg _), zero_div]
  have βV : ∀ x ∈ M₀, ∀ z : Fin s → ℝ, ‖z‖ ≤ β x → (x, z) ∈ (V : Set (M × (Fin s → ℝ))) := by
    intro x hx z hz
    refine mem_of_dist_lt_gauge (x := (x, (0 : Fin s → ℝ))) ?_
    rw [Prod.dist_eq, dist_self, dist_zero_left, max_eq_right (norm_nonneg _)]
    have h1 := βpos x hx
    have h2 : min (gauge M₀ x) (gauge (V : Set (M × (Fin s → ℝ))) (x, 0))
        ≤ gauge (V : Set (M × (Fin s → ℝ))) (x, 0) := min_le_right _ _
    change ‖z‖ ≤ min (gauge M₀ x) (gauge (V : Set (M × (Fin s → ℝ))) (x, 0)) / 2 at hz
    change 0 < min (gauge M₀ x) (gauge (V : Set (M × (Fin s → ℝ))) (x, 0)) / 2 at h1
    linarith
  let U₁ : Opens Ω := ⟨Subtype.val ⁻¹' M₀, M₀o.preimage continuous_subtype_val⟩
  have : MetrizableSpace Ω := Topology.IsEmbedding.subtypeVal.metrizableSpace
  have : MetrizableSpace U₁ := Topology.IsEmbedding.subtypeVal.metrizableSpace
  obtain ⟨sf, sfs, sft⟩ : ∃ g : U₁ → ℝ, (ρO.restrict U₁).Smooth Windowblind.lineStructure g ∧
      ∀ x, g x ∈ Ioc 0 (min (β x.1.1) (gauge (T : Set (M × (Fin s → ℝ))) (x.1.1, 0) / 2)) := by
    have c : Continuous fun x : U₁ =>
        min (β x.1.1) (gauge (T : Set (M × (Fin s → ℝ))) (x.1.1, 0) / 2) := by
      have v : Continuous fun x : U₁ => x.1.1 :=
        continuous_subtype_val.comp continuous_subtype_val
      exact (βc.comp v).min ((continuous_gauge.comp (v.prodMk continuous_const)).div_const 2)
    have pos : ∀ x : U₁, 0 < min (β x.1.1)
        (gauge (T : Set (M × (Fin s → ℝ))) (x.1.1, 0) / 2) := fun x =>
      lt_min (βpos _ x.2) (half_pos (gauge_pos T.isOpen (OT _ x.1.2)))
    refine exists_smooth_forall_mem_convex (ρO.restrict U₁) (fun x => convex_Ioc _ _) fun x => ?_
    refine ⟨min (β x.1.1) (gauge (T : Set (M × (Fin s → ℝ))) (x.1.1, 0) / 2) / 2, ?_⟩
    have h := pos x
    filter_upwards [c.continuousAt.eventually_const_lt (half_lt_self h)] with y hy
    exact ⟨half_pos h, hy.le⟩
  have : MetrizableSpace M' := Topology.IsEmbedding.subtypeVal.metrizableSpace
  obtain ⟨χ, χs, χt⟩ : ∃ g : Ω → ℝ, ρO.Smooth Windowblind.lineStructure g ∧
      ∀ x, g x ∈ (if x.1 ∈ closure O₂ then {1} else if x.1 ∈ O₃ then Icc 0 1 else {0}) := by
    refine exists_smooth_forall_mem_convex ρO (fun x => ?_) fun x => ?_
    · split_ifs
      exacts [convex_singleton _, convex_Icc _ _, convex_singleton _]
    by_cases h : x.1 ∈ closure O₂
    · refine ⟨1, ?_⟩
      filter_upwards [(O₃o.preimage continuous_subtype_val).mem_nhds
        (show x.1 ∈ O₃ from c₂O₃ h)] with y hy
      split_ifs with h1 h2
      exacts [rfl, ⟨zero_le_one, le_rfl⟩, absurd hy h2]
    · refine ⟨0, ?_⟩
      filter_upwards [(isClosed_closure.isOpen_compl.preimage continuous_subtype_val).mem_nhds
        (show x.1 ∈ (closure O₂)ᶜ from h)] with y hy
      split_ifs with h1 h2
      exacts [absurd h1 hy, ⟨le_rfl, zero_le_one⟩, rfl]
  have χ01 : ∀ x : Ω, χ x ∈ Icc (0 : ℝ) 1 := by
    intro x
    have h := χt x
    split_ifs at h
    · rw [mem_singleton_iff] at h
      rw [h]
      exact ⟨zero_le_one, le_rfl⟩
    · exact h
    · rw [mem_singleton_iff] at h
      rw [h]
      exact ⟨le_rfl, zero_le_one⟩
  let r : M → ℝ := fun x => if h : x ∈ O ∧ x ∈ M₀ then
    χ ⟨x, h.1⟩ * sf ⟨⟨x, h.1⟩, h.2⟩ + (1 - χ ⟨x, h.1⟩) * β x else β x
  have rin : ∀ x (hO : x ∈ O) (hM : x ∈ M₀),
      r x = χ ⟨x, hO⟩ * sf ⟨⟨x, hO⟩, hM⟩ + (1 - χ ⟨x, hO⟩) * β x := fun x hO hM =>
    dite_eq_left (show x ∈ O ∧ x ∈ M₀ from ⟨hO, hM⟩)
  have rbd : ∀ x ∈ M₀, 0 < r x ∧ r x ≤ β x := by
    intro x hx
    by_cases hO : x ∈ O
    · rw [rin x hO hx]
      have h1 := sft ⟨⟨x, hO⟩, hx⟩
      have h2 := χ01 ⟨x, hO⟩
      have s0 : 0 < sf ⟨⟨x, hO⟩, hx⟩ := h1.1
      have s1 : sf ⟨⟨x, hO⟩, hx⟩ ≤ β x := h1.2.trans (min_le_left _ _)
      have b0 := βpos x hx
      have m := (convex_Ioc (0 : ℝ) (β x)) (x := β x) ⟨b0, le_rfl⟩
        (y := sf ⟨⟨x, hO⟩, hx⟩) ⟨s0, s1⟩ (a := 1 - χ ⟨x, hO⟩) (b := χ ⟨x, hO⟩)
        (sub_nonneg.2 h2.2) h2.1 (by ring)
      rw [smul_eq_mul, smul_eq_mul, add_comm] at m
      exact m
    · have e : r x = β x := dite_eq_right fun h => hO h.1
      rw [e]
      exact ⟨βpos x hx, le_rfl⟩
  have r0 : ∀ x, 0 ≤ r x := by
    intro x
    by_cases hx : x ∈ M₀
    · exact (rbd x hx).1.le
    · have e : r x = β x := dite_eq_right fun h => hx h.2
      rw [e]
      exact β0 x
  have rβ : ∀ x, r x ≤ β x := by
    intro x
    by_cases hx : x ∈ M₀
    · exact (rbd x hx).2
    · exact (dite_eq_right fun h => hx h.2 : r x = β x).le
  have rsf : ∀ x (hO : x ∈ O) (hM : x ∈ M₀), x ∈ O₂ → r x = sf ⟨⟨x, hO⟩, hM⟩ := by
    intro x hO hM h2
    have h := χt ⟨x, hO⟩
    rw [ite_eq_left (show x ∈ closure O₂ from subset_closure h2), mem_singleton_iff] at h
    rw [rin x hO hM, h, one_mul, sub_self, zero_mul, add_zero]
  have rc : ContinuousOn r M₀ := by
    intro x hx
    refine ContinuousAt.continuousWithinAt ?_
    by_cases h3 : x ∈ closure O₃
    · have hO : x ∈ O := c₃ h3
      have rcU : ContinuousOn r (O ∩ M₀) := by
        refine continuousOn_iff_continuous_domRestrict.2 ?_
        have v : Continuous fun y : (O ∩ M₀ : Set M) => (⟨y.1, y.2.1⟩ : Ω) :=
          continuous_subtype_val.subtype_mk _
        have w : Continuous fun y : (O ∩ M₀ : Set M) => (⟨⟨y.1, y.2.1⟩, y.2.2⟩ : U₁) :=
          v.subtype_mk _
        have e : (O ∩ M₀ : Set M).domRestrict r = fun y =>
            χ ⟨y.1, y.2.1⟩ * sf ⟨⟨y.1, y.2.1⟩, y.2.2⟩ + (1 - χ ⟨y.1, y.2.1⟩) * β y.1 :=
          funext fun y => rin y.1 y.2.1 y.2.2
        rw [e]
        have a := χs.continuous.comp v
        have b := sfs.continuous.comp w
        exact (a.mul b).add ((continuous_const.sub a).mul (βc.comp continuous_subtype_val))
      exact rcU.continuousAt ((Oo.inter M₀o).mem_nhds ⟨hO, hx⟩)
    · have e : r =ᶠ[𝓝 x] β := by
        filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h3] with y hy
        by_cases h : y ∈ O ∧ y ∈ M₀
        · have t := χt ⟨y, h.1⟩
          have n2 : y ∉ closure O₂ := fun c => hy (subset_closure (c₂O₃ c))
          have n3 : y ∉ O₃ := fun c => hy (subset_closure c)
          rw [ite_eq_right n2, ite_eq_right n3, mem_singleton_iff] at t
          rw [rin y h.1 h.2, t, zero_mul, zero_add, sub_zero, one_mul]
        · exact dite_eq_right h
      exact βc.continuousAt.congr e.symm
  let N := M' × (Fin s → ℝ)
  have rM : Continuous fun x : M' => r x.1 :=
    rc.comp_continuous continuous_subtype_val fun x => x.2
  have rMpos : ∀ x : M', 0 < r x.1 := fun x => (rbd _ x.2).1
  let Tu : Set N := {z | ‖z.2‖ < r z.1.1}
  have Tuo : IsOpen Tu := isOpen_lt (continuous_snd.norm) (rM.comp continuous_fst)
  have nrc : ∀ (x : M') (y : Fin s → ℝ), ‖r x.1 • cube y‖ < r x.1 := by
    intro x y
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (rMpos x)]
    exact mul_lt_of_lt_one_right (rMpos x) (norm_cube_lt y)
  have unit : ∀ z : Tu, ‖(r z.1.1.1)⁻¹ • z.1.2‖ < 1 := by
    intro z
    have p := rMpos z.1.1
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos p, inv_mul_lt_iff₀ p, mul_one]
    exact z.2
  let tube : N ≃ₜ Tu :=
    { toFun := fun w => ⟨(w.1, r w.1.1 • cube w.2), nrc w.1 w.2⟩
      invFun := fun z => (z.1.1, uncube ((r z.1.1.1)⁻¹ • z.1.2))
      left_inv := fun w => by
        refine Prod.ext rfl ?_
        change uncube ((r w.1.1)⁻¹ • r w.1.1 • cube w.2) = w.2
        rw [inv_smul_smul₀ (rMpos w.1).ne', uncube_cube]
      right_inv := fun z => by
        refine Subtype.ext (Prod.ext rfl ?_)
        change r z.1.1.1 • cube (uncube ((r z.1.1.1)⁻¹ • z.1.2)) = z.1.2
        rw [cube_uncube (unit z), smul_inv_smul₀ (rMpos z.1.1).ne']
      continuous_toFun := by
        refine Continuous.subtype_mk (continuous_fst.prodMk ?_) _
        exact (rM.comp continuous_fst).smul (continuous_cube.comp continuous_snd)
      continuous_invFun := by
        have v : Continuous fun z : Tu => z.1.1 := continuous_fst.comp continuous_subtype_val
        refine v.prodMk (continuous_pi fun i => ?_)
        have q : Continuous fun z : Tu => (r z.1.1.1)⁻¹ • z.1.2 :=
          ((rM.comp v).inv₀ fun z => (rMpos z.1.1).ne').smul
            (continuous_snd.comp continuous_subtype_val)
        have qi : Continuous fun z : Tu => ((r z.1.1.1)⁻¹ • z.1.2) i :=
          (continuous_apply i).comp q
        refine qi.div (Real.continuous_sqrt.comp (continuous_const.sub (qi.pow 2))) fun z => ?_
        exact (Real.sqrt_pos.2 (one_sub_sq_pos (unit z) i)).ne' }
  let φ : N → M × (Fin s → ℝ) := fun w => (w.1.1, r w.1.1 • cube w.2)
  have φo : IsOpenEmbedding φ :=
    (M'.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id).comp
      (Tuo.isOpenEmbedding_subtypeVal.comp tube.isOpenEmbedding)
  have φV : ∀ w, φ w ∈ (V : Set (M × (Fin s → ℝ))) := fun w =>
    βV _ w.1.2 _ ((nrc w.1 w.2).le.trans (rβ _))
  let φW : N → W := fun w => ⟨φ w, hVW (φV w)⟩
  have φWo : IsOpenEmbedding φW :=
    IsOpenEmbedding.of_comp φW W.isOpen.isOpenEmbedding_subtypeVal φo
  set σN₀ := σs.comap φW φWo with hσN₀
  let U : Opens M' := ⟨Subtype.val ⁻¹' O₂, O₂o.preimage continuous_subtype_val⟩
  have UO : ∀ u : U, u.1.1 ∈ O := fun u => c₂ (subset_closure u.2)
  let g : U → Ω := fun u => ⟨u.1.1, UO u⟩
  have go : IsOpenEmbedding g :=
    IsOpenEmbedding.of_comp g Ω.isOpen.isOpenEmbedding_subtypeVal
      (M'.isOpen.isOpenEmbedding_subtypeVal.comp U.isOpen.isOpenEmbedding_subtypeVal)
  set ρU := ρO.comap g go with hρU
  let g₁ : U → U₁ := fun u => ⟨g u, u.1.2⟩
  have g₁o : IsOpenEmbedding g₁ :=
    IsOpenEmbedding.of_comp g₁ U₁.isOpen.isOpenEmbedding_subtypeVal go
  have rU : ρU.Smooth Windowblind.lineStructure fun u => r u.1.1 := by
    have a : ρU.Smooth (ρO.restrict U₁) g₁ := by
      have e : (ρO.restrict U₁).comap g₁ g₁o = ρU := by
        simp only [DiffStructure.restrict, comap_comp]
        rfl
      exact e ▸ (ρO.restrict U₁).smooth_comap g₁o
    have e : (fun u : U => r u.1.1) = sf ∘ g₁ :=
      funext fun u => rsf _ (UO u) u.1.2 u.2
    rw [e]
    exact sfs.comp a
  have tubeSmooth : ∀ (X : Type _) [TopologicalSpace X]
      (α : DiffStructure (manifoldModel (n + 1)) X) (a : X → ℝ) (_ : ∀ x, 0 < a x)
      (_ : α.Smooth Windowblind.lineStructure a)
      (κ : X × (Fin s → ℝ) → X × (Fin s → ℝ)) (_ : ∀ w, κ w = (w.1, a w.1 • cube w.2))
      (κo : IsOpenEmbedding κ), (α.prod std).comap κ κo = α.prod std := by
    intro X _ α a apos as κ eκ κo
    set Θ := α.prod std with hΘ
    have x : Θ.Smooth α Prod.fst := smooth_fst α std
    have y : Θ.Smooth std Prod.snd := smooth_snd α std
    have ax : Θ.Smooth Windowblind.lineStructure fun w => a w.1 := as.comp x
    have sm : Θ.Smooth Θ κ := by
      have e : κ = fun w => (w.1, a w.1 • cube w.2) := funext eκ
      rw [e]
      refine x.prodMk ((smooth_vector_iff Θ _).2 ?_)
      have h1 := (smooth_vector_iff Θ _).1 ax
      have h2 := (smooth_vector_iff Θ _).1 y
      let _ := Θ.chartedSpace
      exact h1.smul ((contDiff_cube (s := s)).contMDiff.comp h2)
    let back : X × (Fin s → ℝ) → X × (Fin s → ℝ) := fun w => (w.1, uncube ((a w.1)⁻¹ • w.2))
    have left : LeftInverse back κ := by
      intro w
      rw [eκ]
      refine Prod.ext rfl ?_
      change uncube ((a w.1)⁻¹ • a w.1 • cube w.2) = w.2
      rw [inv_smul_smul₀ (apos w.1).ne', uncube_cube]
    refine comap_eq_of_smooth κo sm left ?_
    have so := κo.isOpen_range
    let R : Opens (X × (Fin s → ℝ)) := ⟨range κ, so⟩
    change Θ.SmoothOn Θ back R
    rw [smoothOn_iff_restrict]
    set τ := Θ.restrict R with hτ
    have v : τ.Smooth Θ Subtype.val := Θ.smooth_comap R.isOpen.isOpenEmbedding_subtypeVal
    have unit : ∀ w : R, ‖(a w.1.1)⁻¹ • w.1.2‖ < 1 := by
      rintro ⟨w, z, rfl⟩
      change ‖(a (κ z).1)⁻¹ • (κ z).2‖ < 1
      rw [eκ]
      change ‖(a z.1)⁻¹ • a z.1 • cube z.2‖ < 1
      rw [inv_smul_smul₀ (apos z.1).ne']
      exact norm_cube_lt _
    refine (x.comp v).prodMk ((smooth_vector_iff τ _).2 ?_)
    have h1 := (smooth_vector_iff τ _).1 (ax.comp v)
    have h2 := (smooth_vector_iff τ _).1 (y.comp v)
    let _ := τ.chartedSpace
    have q : ContMDiff (manifoldModel (n + 1) |>.prod 𝓘(ℝ, Fin s → ℝ)) 𝓘(ℝ, Fin s → ℝ) ∞
        fun w : R => (a w.1.1)⁻¹ • w.1.2 := (h1.inv₀ fun w => (apos _).ne').smul h2
    exact contDiffOn_uncube.contMDiffOn.comp_contMDiff q fun w => mem_ball_zero_iff.2 (unit w)
  have inT : ∀ (u : U) (y : Fin s → ℝ), (u.1.1, r u.1.1 • cube y) ∈ T := by
    intro u y
    refine mem_of_dist_lt_gauge (x := (u.1.1, (0 : Fin s → ℝ))) ?_
    rw [Prod.dist_eq, dist_self, dist_zero_left, max_eq_right (norm_nonneg _)]
    have h1 := sft (g₁ u)
    have h2 : r u.1.1 = sf (g₁ u) := rsf _ (UO u) u.1.2 u.2
    have h3 : sf (g₁ u) ≤ gauge (T : Set (M × (Fin s → ℝ))) (u.1.1, 0) / 2 :=
      h1.2.trans (min_le_right _ _)
    have h4 : 0 < sf (g₁ u) := h1.1
    refine (nrc u.1 y).trans_le ?_
    rw [h2]
    linarith
  let κU : U × (Fin s → ℝ) → U × (Fin s → ℝ) := fun w => (w.1, r w.1.1.1 • cube w.2)
  have inU : IsOpenEmbedding (Prod.map (Subtype.val : U → M') (id : (Fin s → ℝ) → _)) :=
    U.isOpen.isOpenEmbedding_subtypeVal.prodMap IsOpenEmbedding.id
  have κUo : IsOpenEmbedding κU := by
    let jj : U × (Fin s → ℝ) → T := fun w => ⟨φ (w.1.1, w.2), inT w.1 w.2⟩
    have jjo : IsOpenEmbedding jj :=
      IsOpenEmbedding.of_comp jj T.isOpen.isOpenEmbedding_subtypeVal (φo.comp inU)
    refine IsOpenEmbedding.of_comp κU (g := Prod.map g id) (go.prodMap IsOpenEmbedding.id) ?_
    exact kTo.comp jjo
  have hρ5 : σN₀.comap (Prod.map Subtype.val id) inU = ρU.prod std := by
    let jj : U × (Fin s → ℝ) → T := fun w => ⟨φ (w.1.1, w.2), inT w.1 w.2⟩
    have jjo : IsOpenEmbedding jj :=
      IsOpenEmbedding.of_comp jj T.isOpen.isOpenEmbedding_subtypeVal (φo.comp inU)
    have gid : IsOpenEmbedding (Prod.map g (id : (Fin s → ℝ) → _)) :=
      go.prodMap IsOpenEmbedding.id
    have a : σN₀.comap (Prod.map Subtype.val id) inU = (σs.comap iT iTo).comap jj jjo := by
      rw [hσN₀, comap_comp, comap_comp]
      rfl
    have b : (ρO.prod std).comap (Prod.map g id) gid = ρU.prod std := by
      rw [comap_prod ρO std go IsOpenEmbedding.id, DiffStructure.comap_id]
    rw [a, ET, comap_comp]
    have c : (ρO.prod std).comap (kT ∘ jj) (kTo.comp jjo)
        = ((ρO.prod std).comap (Prod.map g id) gid).comap κU κUo := by
      rw [comap_comp]
      congr 1
    rw [c, b]
    exact tubeSmooth U ρU (fun u => r u.1.1) (fun u => rMpos u.1) rU κU (fun _ => rfl) κUo
  have Mb : n + 1 = 5 → (manifoldModel (n + 1)).boundary M' = ∅ := by
    intro h5
    have hb : (manifoldModel (n + 1)).boundary M ⊆ C := by
      rcases hm with h | h
      · omega
      · exact h.2
    rw [ModelWithCorners.boundary_open]
    exact eq_empty_of_forall_notMem fun x hx => (cM (subset_closure x.2)).2 (hb hx)
  have hm5 : 6 ≤ n + 1 ∨ n + 1 = 5 ∧ (manifoldModel (n + 1)).boundary M' ⊆ U := by
    rcases Nat.lt_or_ge (n + 1) 6 with h | h
    · have h5 : n + 1 = 5 := by omega
      exact Or.inr ⟨h5, by rw [Mb h5]; exact empty_subset _⟩
    · exact Or.inl h
  obtain ⟨σ5, hσ5, Γ5, cond, rel⟩ := product_structure hs σN₀ U ρU hρ5 hm5
  let F₁ : Set M' := Subtype.val ⁻¹' O₁
  have cF₁ : closure F₁ ⊆ Subtype.val ⁻¹' closure O₁ :=
    continuous_subtype_val.closure_preimage_subset _
  obtain ⟨χ5, χ5s, χ5t⟩ : ∃ g : M' → ℝ, σ5.Smooth Windowblind.lineStructure g ∧
      ∀ x, g x ∈ (if x.1 ∈ closure O₁ then {1} else if x.1 ∈ P₁ then Icc 0 1 else {0}) := by
    refine exists_smooth_forall_mem_convex σ5 (fun x => ?_) fun x => ?_
    · split_ifs
      exacts [convex_singleton _, convex_Icc _ _, convex_singleton _]
    by_cases h : x.1 ∈ closure O₁
    · refine ⟨1, ?_⟩
      filter_upwards [(P₁o.preimage continuous_subtype_val).mem_nhds
        (show x.1 ∈ P₁ from c₁P h)] with y hy
      split_ifs with h1 h2
      exacts [rfl, ⟨zero_le_one, le_rfl⟩, absurd hy h2]
    · refine ⟨0, ?_⟩
      filter_upwards [(isClosed_closure.isOpen_compl.preimage continuous_subtype_val).mem_nhds
        (show x.1 ∈ (closure O₁)ᶜ from h)] with y hy
      split_ifs with h1 h2
      exacts [absurd h1 hy, ⟨le_rfl, zero_le_one⟩, rfl]
  obtain ⟨bf, bfs, bft⟩ : ∃ g : M' → ℝ, σ5.Smooth Windowblind.lineStructure g ∧
      ∀ x, g x ∈ Ioc 0 (r x.1) := by
    refine exists_smooth_forall_mem_convex σ5 (fun x => convex_Ioc _ _) fun x => ?_
    refine ⟨r x.1 / 2, ?_⟩
    have h := rMpos x
    filter_upwards [rM.continuousAt.eventually_const_lt (half_lt_self h)] with y hy
    exact ⟨half_pos h, hy.le⟩
  let a : M' → ℝ := fun x => χ5 x * r x.1 + (1 - χ5 x) * bf x
  have χ501 : ∀ x, χ5 x ∈ Icc (0 : ℝ) 1 := by
    intro x
    have h := χ5t x
    split_ifs at h
    · rw [mem_singleton_iff] at h
      rw [h]
      exact ⟨zero_le_one, le_rfl⟩
    · exact h
    · rw [mem_singleton_iff] at h
      rw [h]
      exact ⟨le_rfl, zero_le_one⟩
  have abd : ∀ x, 0 < a x ∧ a x ≤ r x.1 := by
    intro x
    have h := χ501 x
    have m := (convex_Ioc (0 : ℝ) (r x.1)) (x := r x.1) ⟨rMpos x, le_rfl⟩
      (y := bf x) (bft x) (a := χ5 x) (b := 1 - χ5 x) h.1 (sub_nonneg.2 h.2) (by ring)
    exact m
  have a1 : ∀ x : M', x.1 ∈ closure O₁ → a x = r x.1 := by
    intro x hx
    have h := χ5t x
    rw [ite_eq_left hx, mem_singleton_iff] at h
    change χ5 x * r x.1 + (1 - χ5 x) * bf x = r x.1
    rw [h, one_mul, sub_self, zero_mul, add_zero]
  have as : σ5.Smooth Windowblind.lineStructure a := by
    refine smooth_of_smoothOn_nhds fun x => ?_
    by_cases h : x.1 ∈ closure P₁
    · refine ⟨U, U.isOpen, c₁'O₂ (subset_closure (cP h)), ?_⟩
      rw [smoothOn_iff_restrict]
      have rs : (σ5.restrict U).Smooth Windowblind.lineStructure fun u => r u.1.1 := by
        rw [hσ5]
        exact rU
      have v : (σ5.restrict U).Smooth σ5 Subtype.val :=
        σ5.smooth_comap U.isOpen.isOpenEmbedding_subtypeVal
      have c := (smooth_vector_iff _ _).1 (χ5s.comp v)
      have b := (smooth_vector_iff _ _).1 (bfs.comp v)
      have q := (smooth_vector_iff _ _).1 rs
      refine (smooth_vector_iff _ _).2 ?_
      let _ := (σ5.restrict U).chartedSpace
      exact (c.smul q).add ((contMDiff_const.sub c).smul b)
    · let R : Opens M' := ⟨(Subtype.val ⁻¹' closure P₁)ᶜ,
        (isClosed_closure.preimage continuous_subtype_val).isOpen_compl⟩
      refine ⟨R, R.isOpen, h, ?_⟩
      rw [smoothOn_iff_restrict]
      have v : (σ5.restrict R).Smooth σ5 Subtype.val :=
        σ5.smooth_comap R.isOpen.isOpenEmbedding_subtypeVal
      have e : a ∘ (Subtype.val : R → M') = bf ∘ Subtype.val := by
        funext y
        have t := χ5t y.1
        have n1 : y.1.1 ∉ closure O₁ := fun c => y.2 (subset_closure (c₁P c))
        have n2 : y.1.1 ∉ P₁ := fun c => y.2 (subset_closure c)
        rw [ite_eq_right n1, ite_eq_right n2, mem_singleton_iff] at t
        change χ5 y.1 * r y.1.1 + (1 - χ5 y.1) * bf y.1 = bf y.1
        rw [t, zero_mul, zero_add, sub_zero, one_mul]
      rw [e]
      exact bfs.comp v
  let e := finSumFinEquiv (m := n + 1) (n := s) |>.trans (finCongr (show n + 1 + s = n + s + 1
    by omega))
  let lin : ((Fin (n + 1) → ℝ) × (Fin s → ℝ)) ≃L[ℝ] (Fin (n + s + 1) → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      ((LinearEquiv.sumArrowLequivProdArrow (Fin (n + 1)) (Fin s) ℝ ℝ).symm.trans
        (LinearEquiv.funCongrLeft ℝ ℝ e.symm))
  have e0 : e (Sum.inl 0) = 0 := Fin.ext (by simp [e])
  have linl : ∀ p i, lin p (e (Sum.inl i)) = p.1 i := by
    intro p i
    change Sum.elim p.1 p.2 (e.symm (e (Sum.inl i))) = p.1 i
    rw [e.symm_apply_apply]
    rfl
  have linr : ∀ p j, lin p (e (Sum.inr j)) = p.2 j := by
    intro p j
    change Sum.elim p.1 p.2 (e.symm (e (Sum.inr j))) = p.2 j
    rw [e.symm_apply_apply]
    rfl
  have zero_iff : ∀ i : Fin (n + s + 1), i.val = 0 → i = e (Sum.inl 0) := fun i h => by
    rw [e0]
    exact Fin.ext h
  let half : ModelProd (ManifoldHalfSpace (n + 1)) (Fin s → ℝ)
      ≃ₜ ManifoldHalfSpace (n + s + 1) :=
    { toFun := fun p => ⟨lin (p.1.1, p.2), fun i h => by
        rw [zero_iff i h, linl]
        exact p.1.2 0 rfl⟩
      invFun := fun w => (⟨(lin.symm w.1).1, fun i h => by
        have hi : i = 0 := Fin.ext h
        have k : (lin.symm w.1).1 0 = w.1 (e (Sum.inl 0)) := by
          rw [← linl (lin.symm w.1), lin.apply_symm_apply]
        rw [hi, k, e0]
        exact w.2 0 rfl⟩, (lin.symm w.1).2)
      left_inv := fun p => by
        have h := lin.symm_apply_apply (p.1.1, p.2)
        refine Prod.ext (Subtype.ext ?_) ?_
        · change (lin.symm (lin (p.1.1, p.2))).1 = p.1.1
          rw [h]
        · change (lin.symm (lin (p.1.1, p.2))).2 = p.2
          rw [h]
      right_inv := fun w => Subtype.ext (lin.apply_symm_apply w.1)
      continuous_toFun := by
        refine Continuous.subtype_mk (lin.continuous.comp ?_) _
        exact (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
      continuous_invFun := by
        have c : Continuous fun w : ManifoldHalfSpace (n + s + 1) => lin.symm w.1 :=
          lin.symm.continuous.comp continuous_subtype_val
        exact ((continuous_fst.comp c).subtype_mk _).prodMk (continuous_snd.comp c) }
  let μI : ModelEquiv ((manifoldModel (n + 1)).prod 𝓘(ℝ, Fin s → ℝ))
      (manifoldModel (n + s + 1)) := ⟨half, lin, fun _ => rfl⟩
  set σN := σN₀.changeModel μI with hσN
  set Ψ := μI.prodRight (𝓡∂ 1) with hΨ
  set Γ := Γ5.total.changeModel Ψ with hΓ
  let _ : ChartedSpace (ManifoldHalfSpace (n + s + 1)) N := σN.chartedSpace
  let _ : MetricSpace N := φo.isEmbedding.comapMetricSpace φ
  have Γc : Γ.HasProductCorners ((manifoldModel (n + s + 1)).boundary N) interval.boundary := by
    have b : (manifoldModel (n + s + 1)).boundary N = σN₀.boundary :=
      boundary_changeModel σN₀ μI
    rw [b]
    exact hasProductCorners_changeModel Γ5.corners μI Ψ fun _ => rfl
  have Γ0 : σN.IsSliceOf Γ 0 := Γ5.slice_zero.changeModel μI Ψ
  let U4 : Set N := Prod.fst ⁻¹' (U : Set M')
  have U4o : IsOpen U4 := U.isOpen.preimage continuous_fst
  let C4 : Set N := closure (Prod.fst ⁻¹' F₁)
  have C4U : C4 ⊆ U4 := by
    refine (continuous_fst.closure_preimage_subset _).trans fun w hw => ?_
    exact c₁'O₂ (subset_closure (c₁O₁' (cF₁ hw)))
  have ΓU : Γ.restrict ⟨U4 ×ˢ univ, U4o.prod isOpen_univ⟩
      = (σN.prod interval).restrict ⟨U4 ×ˢ univ, U4o.prod isOpen_univ⟩ := by
    obtain ⟨P, hP, eP⟩ := rel
    let R : Opens (N × unitInterval) := ⟨U4 ×ˢ univ, U4o.prod isOpen_univ⟩
    have Ro : IsOpenEmbedding (Subtype.val : R → N × unitInterval) :=
      R.isOpen.isOpenEmbedding_subtypeVal
    have h : Γ5.total.comap Subtype.val Ro = (σN₀.prod interval).comap Subtype.val Ro :=
      comap_eq_of_eq_restrict eP Ro fun w => hP ⟨⟨w.2.1, mem_univ _⟩, mem_univ _⟩
    have c : σN.prod interval = (σN₀.prod interval).changeModel Ψ :=
      (changeModel_prod σN₀ interval μI Ψ fun _ => rfl).symm
    change Γ.comap Subtype.val Ro = (σN.prod interval).comap Subtype.val Ro
    rw [hΓ, c, ← changeModel_comap, ← changeModel_comap, h]
  have jo : IsOpenEmbedding (Prod.map (id : unitInterval → _) φW) :=
    IsOpenEmbedding.id.prodMap φWo
  let ε : C(N × unitInterval, ℝ≥0∞) :=
    ⟨fun w => infEDist (φW w.1) (range φW)ᶜ / 2,
      (ENNReal.continuous_div_const 2 two_ne_zero).comp
        (continuous_infEDist.comp (φWo.continuous.comp continuous_fst))⟩
  have hε : ∀ w, 0 < ε w := by
    intro w
    refine ENNReal.div_pos (fun h => ?_) ENNReal.ofNat_ne_top
    have : φW w.1 ∈ closure (range φW)ᶜ := mem_closure_iff_infEDist_zero.2 h
    rw [φWo.isOpen_range.isClosed_compl.closure_eq] at this
    exact this (mem_range_self _)
  have hm4 : 6 ≤ n + s + 1 ∨ n + s + 1 = 5 ∧ (manifoldModel (n + s + 1)).boundary N ⊆ U4 :=
    Or.inl (by omega)
  have : MetrizableSpace N := inferInstance
  obtain ⟨h, h0, himb, -, hrel, -, hresp, hsurj, hsmall⟩ :=
    concordance_implies_isotopy_complement (σ := σN) (Γ := Γ) Γc Γ0 (C := C4) (U := U4)
      (D := univ) (V := univ) isClosed_closure U4o C4U ΓU isClosed_univ isOpen_univ
      (subset_univ _) ε hε hm4
  have imb : (σN.prod interval).IsImbedding Γ (h.slice 1) := by
    refine isImbedding_of_near_univ ?_
    rwa [union_univ, univ_prod_univ] at himb
  obtain ⟨h1o, h1e⟩ := imb
  have h1e' : Γ5.total.comap (h.slice 1) h1o = σN₀.prod interval := by
    have c : σN.prod interval = (σN₀.prod interval).changeModel Ψ :=
      (changeModel_prod σN₀ interval μI Ψ fun _ => rfl).symm
    rw [hΓ, ← changeModel_comap, c] at h1e
    have := congrArg (fun τ => τ.changeModel Ψ.symm) h1e
    simp only [changeModel_symm] at this
    exact this
  have at1 : ∀ (t : unitInterval) (x : N), (h.slice t (x, 1)).2 = 1 := by
    intro t x
    exact (hresp t ⟨mem_univ x, mem_singleton _⟩).2
  have at1' : ∀ (t : unitInterval) (x : N), ((h.slice t).symm (x, 1)).2 = 1 := by
    intro t x
    obtain ⟨z, hz, e⟩ := hsurj t (show (x, (1 : unitInterval)) ∈ univ ×ˢ {1} from
      ⟨mem_univ _, mem_singleton _⟩)
    rw [← e, (h.slice t).symm_apply_apply]
    exact hz.2
  let κ : unitInterval → N ≃ₜ N := fun t =>
    { toFun := fun x => (h.slice t (x, 1)).1
      invFun := fun x => ((h.slice t).symm (x, 1)).1
      left_inv := fun x => by
        have e : ((h.slice t (x, 1)).1, (1 : unitInterval)) = h.slice t (x, 1) :=
          Prod.ext rfl (at1 t x).symm
        change ((h.slice t).symm ((h.slice t (x, 1)).1, 1)).1 = x
        rw [e, (h.slice t).symm_apply_apply]
      right_inv := fun x => by
        have e : (((h.slice t).symm (x, 1)).1, (1 : unitInterval)) = (h.slice t).symm (x, 1) :=
          Prod.ext rfl (at1' t x).symm
        change (h.slice t (((h.slice t).symm (x, 1)).1, 1)).1 = x
        rw [e, (h.slice t).apply_symm_apply]
      continuous_toFun := continuous_fst.comp ((h.slice t).continuous.comp
        (continuous_id.prodMk continuous_const))
      continuous_invFun := continuous_fst.comp ((h.slice t).symm.continuous.comp
        (continuous_id.prodMk continuous_const)) }
  have κc : Continuous fun p : unitInterval × N => κ p.1 p.2 :=
    continuous_fst.comp (continuous_snd.comp (h.toHomeomorph.continuous.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))))
  have κc' : Continuous fun p : unitInterval × N => (κ p.1).symm p.2 :=
    continuous_fst.comp (continuous_snd.comp (h.toHomeomorph.symm.continuous.comp
      (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))))
  let κI : unitInterval × N ≃ₜ unitInterval × N :=
    { toFun := fun p => (p.1, κ p.1 p.2)
      invFun := fun p => (p.1, (κ p.1).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp
      continuous_toFun := continuous_fst.prodMk κc
      continuous_invFun := continuous_fst.prodMk κc' }
  obtain ⟨Hx, Hxj, Hxc⟩ := exists_homeomorph_extend (X := unitInterval × W) jo κI fun p => by
    have small := hsmall p.1 (p.2, 1)
    have l : edist (φW (κ p.1 p.2)) (φW p.2) < infEDist (φW p.2) (range φW)ᶜ / 2 := by
      refine lt_of_le_of_lt ?_ small
      exact le_max_left _ _
    have u : edist (Prod.map id φW (κI p)) (Prod.map id φW p)
        = edist (φW (κ p.1 p.2)) (φW p.2) := by
      rw [Prod.edist_eq]
      change max (edist p.1 p.1) _ = _
      rw [edist_self]
      exact max_eq_right zero_le
    have v : infEDist (φW p.2) (range φW)ᶜ
        ≤ infEDist (Prod.map id φW p) (range (Prod.map id φW))ᶜ := by
      refine le_infEDist.2 fun q hq => ?_
      have nq : q.2 ∉ range φW := fun ⟨w, hw⟩ => hq ⟨(q.1, w), Prod.ext rfl hw⟩
      refine (infEDist_le_edist_of_mem nq).trans ?_
      rw [Prod.edist_eq]
      exact le_max_right _ _
    rw [u]
    exact l.trans_le (ENNReal.div_le_div_right v 2)
  have Hx1 : ∀ p, (Hx p).1 = p.1 := by
    intro p
    by_cases hp : p ∈ range (Prod.map id φW)
    · obtain ⟨q, rfl⟩ := hp
      rw [Hxj]
      rfl
    · rw [Hxc p hp]
  let K : Isotopy W W := ⟨Hx, Hx1⟩
  have Kin : ∀ t w, K.slice t (φW w) = φW (κ t w) := fun t w =>
    congrArg Prod.snd (Hxj (t, w))
  have Kout : ∀ t w, w ∉ range φW → K.slice t w = w := by
    intro t w hw
    have n : (t, w) ∉ range (Prod.map id φW) := fun ⟨q, hq⟩ => hw ⟨q.2, congrArg Prod.snd hq⟩
    exact congrArg Prod.snd (Hxc _ n)
  have κ0 : ∀ x, κ 0 x = x := by
    intro x
    change (h.slice 0 (x, 1)).1 = x
    rw [h0]
    rfl
  let c : M → ℝ := fun x => if hx : x ∈ M₀ then a ⟨x, hx⟩ / r x else 1
  have cin : ∀ x (hx : x ∈ M₀), c x = a ⟨x, hx⟩ / r x := fun x hx => dite_eq_left hx
  have c01 : ∀ x, 0 < c x ∧ c x ≤ 1 := by
    intro x
    by_cases hx : x ∈ M₀
    · rw [cin x hx]
      have p := rMpos ⟨x, hx⟩
      refine ⟨div_pos (abd _).1 p, ?_⟩
      rw [div_le_one p]
      exact (abd ⟨x, hx⟩).2
    · have e : c x = 1 := dite_eq_right hx
      rw [e]
      exact ⟨one_pos, le_rfl⟩
  have cc : ContinuousOn c M₀ := by
    refine continuousOn_iff_continuous_domRestrict.2 ?_
    have e : M₀.domRestrict c = fun x : M' => a x / r x.1 := funext fun x => cin x.1 x.2
    rw [e]
    have ac : Continuous a :=
      (χ5s.continuous.mul rM).add ((continuous_const.sub χ5s.continuous).mul bfs.continuous)
    exact ac.div rM fun x => (rMpos x).ne'
  let ct : unitInterval → M → ℝ := fun t x => 1 - (t : ℝ) * (1 - c x)
  have ct01 : ∀ t x, 0 < ct t x ∧ ct t x ≤ 1 := by
    intro t x
    have h1 := c01 x
    have t0 := t.2.1
    have t1 := t.2.2
    have q : 0 ≤ (t : ℝ) * (1 - c x) := mul_nonneg t0 (sub_nonneg.2 h1.2)
    have q' : (t : ℝ) * (1 - c x) ≤ 1 - c x := mul_le_of_le_one_left (sub_nonneg.2 h1.2) t1
    constructor
    · change 0 < 1 - (t : ℝ) * (1 - c x)
      linarith [h1.1]
    · change 1 - (t : ℝ) * (1 - c x) ≤ 1
      linarith
  let amb : unitInterval × (M × (Fin s → ℝ)) → M × (Fin s → ℝ) := fun p =>
    if p.2.1 ∈ M₀ then
      (p.2.1, r p.2.1 • radial (ct p.1 p.2.1) ((r p.2.1)⁻¹ • p.2.2)) else p.2
  let amb' : unitInterval × (M × (Fin s → ℝ)) → M × (Fin s → ℝ) := fun p =>
    if p.2.1 ∈ M₀ then
      (p.2.1, r p.2.1 • unradial (ct p.1 p.2.1) ((r p.2.1)⁻¹ • p.2.2)) else p.2
  have ambin : ∀ t x (hx : x ∈ M₀) z,
      amb (t, (x, z)) = (x, r x • radial (ct t x) ((r x)⁻¹ • z)) := fun t x hx z => ite_eq_left hx
  have ambin' : ∀ t x (hx : x ∈ M₀) z,
      amb' (t, (x, z)) = (x, r x • unradial (ct t x) ((r x)⁻¹ • z)) :=
    fun t x hx z => ite_eq_left hx
  have ambout : ∀ t (w : M × (Fin s → ℝ)), w.1 ∉ M₀ → amb (t, w) = w := fun t w hw =>
    ite_eq_right hw
  have ambout' : ∀ t (w : M × (Fin s → ℝ)), w.1 ∉ M₀ → amb' (t, w) = w := fun t w hw =>
    ite_eq_right hw
  have scaled : ∀ x (hx : x ∈ M₀) (z : Fin s → ℝ), ‖(r x)⁻¹ • z‖ = ‖z‖ / r x := by
    intro x hx z
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos (rbd x hx).1, inv_mul_eq_div]
  have big : ∀ (t : unitInterval) x (hx : x ∈ M₀) (z : Fin s → ℝ), r x ≤ ‖z‖ →
      amb (t, (x, z)) = (x, z) ∧ amb' (t, (x, z)) = (x, z) := by
    intro t x hx z hz
    have p := (rbd x hx).1
    have one : 1 ≤ ‖(r x)⁻¹ • z‖ := by
      rw [scaled x hx, one_le_div p]
      exact hz
    have e : radial (ct t x) ((r x)⁻¹ • z) = (r x)⁻¹ • z := by
      rw [radial, stretch_of_ge (ct01 t x).2 one, one_smul]
    have e' : unradial (ct t x) ((r x)⁻¹ • z) = (r x)⁻¹ • z := by
      conv_lhs => rw [← e]
      exact unradial_radial (ct01 t x).1 (ct01 t x).2 _
    refine ⟨?_, ?_⟩
    · rw [ambin t x hx, e, smul_inv_smul₀ p.ne']
    · rw [ambin' t x hx, e', smul_inv_smul₀ p.ne']
  have inv1 : ∀ t w, amb' (t, amb (t, w)) = w := by
    rintro t ⟨x, z⟩
    by_cases hx : x ∈ M₀
    · rw [ambin t x hx, ambin' t x hx, inv_smul_smul₀ (rbd x hx).1.ne',
        unradial_radial (ct01 t x).1 (ct01 t x).2, smul_inv_smul₀ (rbd x hx).1.ne']
    · rw [ambout t _ hx, ambout' t _ hx]
  have inv2 : ∀ t w, amb (t, amb' (t, w)) = w := by
    rintro t ⟨x, z⟩
    by_cases hx : x ∈ M₀
    · rw [ambin' t x hx, ambin t x hx, inv_smul_smul₀ (rbd x hx).1.ne',
        radial_unradial (ct01 t x).1 (ct01 t x).2, smul_inv_smul₀ (rbd x hx).1.ne']
    · rw [ambout' t _ hx, ambout t _ hx]
  have contAmb : ∀ (f : unitInterval × (M × (Fin s → ℝ)) → M × (Fin s → ℝ))
      (_ : ContinuousOn f {p | p.2.1 ∈ M₀})
      (_ : ∀ t (w : M × (Fin s → ℝ)), w.1 ∉ M₀ → f (t, w) = w)
      (_ : ∀ t x (_ : x ∈ M₀) (z : Fin s → ℝ), r x ≤ ‖z‖ → f (t, (x, z)) = (x, z))
      (_ : ∀ t x (_ : x ∈ M₀) (z : Fin s → ℝ), ‖z‖ < r x →
        (f (t, (x, z))).1 = x ∧ ‖(f (t, (x, z))).2‖ < r x), Continuous f := by
    intro f fc fo fb fi
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : p.2.1 ∈ M₀
    · exact fc.continuousAt ((M₀o.preimage (continuous_fst.comp continuous_snd)).mem_nhds hp)
    have fp : f p = p.2 := fo p.1 p.2 hp
    refine Metric.tendsto_nhds.2 fun δ hδ => ?_
    have d2 : 0 < δ / 3 := by linarith
    have β0' : β p.2.1 = 0 := βz _ hp
    have e1 : ∀ᶠ q : unitInterval × (M × (Fin s → ℝ)) in 𝓝 p, β q.2.1 < δ / 3 := by
      have c1 : ContinuousAt (fun q : unitInterval × (M × (Fin s → ℝ)) => β q.2.1) p :=
        (βc.comp (continuous_fst.comp continuous_snd)).continuousAt
      exact c1.eventually_lt continuousAt_const (by rw [β0']; exact d2)
    have e2 : ∀ᶠ q : unitInterval × (M × (Fin s → ℝ)) in 𝓝 p, dist q.2 p.2 < δ / 3 :=
      continuousAt_snd.eventually (ball_mem_nhds p.2 d2)
    filter_upwards [e1, e2] with q q1 q2
    have key : dist (f q) q.2 ≤ 2 * β q.2.1 := by
      obtain ⟨t, x, z⟩ := q
      change dist (f (t, (x, z))) (x, z) ≤ 2 * β x
      by_cases hx : x ∈ M₀
      · rcases lt_or_ge ‖z‖ (r x) with hz | hz
        · obtain ⟨g1, g2⟩ := fi t x hx z hz
          rw [Prod.dist_eq, g1, dist_self]
          refine max_le (mul_nonneg zero_le_two (β0 x)) ?_
          rw [dist_eq_norm]
          refine (norm_sub_le _ _).trans ?_
          linarith [rβ x]
        · rw [fb t x hx z hz, dist_self]
          exact mul_nonneg zero_le_two (β0 x)
      · rw [fo t (x, z) hx, dist_self]
        exact mul_nonneg zero_le_two (β0 x)
    rw [fp]
    have tri := dist_triangle (f q) q.2 p.2
    linarith
  have ctc : ContinuousOn (fun p : unitInterval × (M × (Fin s → ℝ)) => ct p.1 p.2.1)
      {p | p.2.1 ∈ M₀} := by
    have a1' : ContinuousOn (fun p : unitInterval × (M × (Fin s → ℝ)) => c p.2.1)
        {p | p.2.1 ∈ M₀} := cc.comp (continuous_fst.comp continuous_snd).continuousOn fun p hp => hp
    exact continuousOn_const.sub ((continuous_subtype_val.comp continuous_fst).continuousOn.mul
      (continuousOn_const.sub a1'))
  have rc' : ContinuousOn (fun p : unitInterval × (M × (Fin s → ℝ)) => r p.2.1)
      {p | p.2.1 ∈ M₀} := rc.comp (continuous_fst.comp continuous_snd).continuousOn fun p hp => hp
  have argc : ContinuousOn (fun p : unitInterval × (M × (Fin s → ℝ)) => (r p.2.1)⁻¹ • p.2.2)
      {p | p.2.1 ∈ M₀} :=
    (rc'.inv₀ fun p hp => (rbd _ hp).1.ne').smul
      (continuous_snd.comp continuous_snd).continuousOn
  have ambc : Continuous amb := by
    refine contAmb amb ?_ ambout (fun t x hx z hz => (big t x hx z hz).1) fun t x hx z hz => ?_
    · have f1 : ContinuousOn (fun p : unitInterval × (M × (Fin s → ℝ)) =>
          (p.2.1, r p.2.1 • radial (ct p.1 p.2.1) ((r p.2.1)⁻¹ • p.2.2))) {p | p.2.1 ∈ M₀} := by
        refine (continuous_fst.comp continuous_snd).continuousOn.prodMk (rc'.smul ?_)
        have st : ContinuousOn (fun p : unitInterval × (M × (Fin s → ℝ)) =>
            stretch (ct p.1 p.2.1) ‖(r p.2.1)⁻¹ • p.2.2‖) {p | p.2.1 ∈ M₀} := by
          refine continuousOn_iff_continuous_domRestrict.2 (continuous_stretch ?_ ?_)
          · exact ctc.domRestrict
          · exact argc.norm.domRestrict
        exact st.smul argc
      exact f1.congr fun p hp => ite_eq_left hp
    · have p := (rbd x hx).1
      rw [ambin t x hx]
      refine ⟨rfl, ?_⟩
      have u : ‖(r x)⁻¹ • z‖ < 1 := by
        rw [scaled x hx, div_lt_one p]
        exact hz
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos p]
      exact mul_lt_of_lt_one_right p (norm_radial_lt_one (ct01 t x).1 u)
  have ambc' : Continuous amb' := by
    refine contAmb amb' ?_ ambout' (fun t x hx z hz => (big t x hx z hz).2) fun t x hx z hz => ?_
    · have f1 : ContinuousOn (fun p : unitInterval × (M × (Fin s → ℝ)) =>
          (p.2.1, r p.2.1 • unradial (ct p.1 p.2.1) ((r p.2.1)⁻¹ • p.2.2)))
          {p | p.2.1 ∈ M₀} := by
        refine (continuous_fst.comp continuous_snd).continuousOn.prodMk (rc'.smul ?_)
        have st : ContinuousOn (fun p : unitInterval × (M × (Fin s → ℝ)) =>
            shrink (ct p.1 p.2.1) ‖(r p.2.1)⁻¹ • p.2.2‖) {p | p.2.1 ∈ M₀} := by
          refine continuousOn_iff_continuous_domRestrict.2 (continuous_shrink ?_ ?_ ?_ ?_)
          · exact ctc.domRestrict
          · exact argc.norm.domRestrict
          · exact fun p => (ct01 _ _).1
          · exact fun p => (ct01 _ _).2
        exact st.smul argc
      exact f1.congr fun p hp => ite_eq_left hp
    · have p := (rbd x hx).1
      rw [ambin' t x hx]
      refine ⟨rfl, ?_⟩
      have u : ‖(r x)⁻¹ • z‖ < 1 := by
        rw [scaled x hx, div_lt_one p]
        exact hz
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos p]
      exact mul_lt_of_lt_one_right p (norm_unradial_lt_one (ct01 t x).1 (ct01 t x).2 u)
  have tubeV : ∀ (x : M) (z : Fin s → ℝ), x ∈ M₀ → ‖z‖ < r x →
      (x, z) ∈ (V : Set (M × (Fin s → ℝ))) := fun x z hx hz => βV x hx z (hz.le.trans (rβ x))
  have keepW : ∀ (f : unitInterval × (M × (Fin s → ℝ)) → M × (Fin s → ℝ))
      (_ : ∀ t (w : M × (Fin s → ℝ)), w.1 ∉ M₀ → f (t, w) = w)
      (_ : ∀ t x (_ : x ∈ M₀) (z : Fin s → ℝ), r x ≤ ‖z‖ → f (t, (x, z)) = (x, z))
      (_ : ∀ t x (_ : x ∈ M₀) (z : Fin s → ℝ), ‖z‖ < r x →
        (f (t, (x, z))).1 = x ∧ ‖(f (t, (x, z))).2‖ < r x)
      (t : unitInterval) (w : M × (Fin s → ℝ)), w ∈ W → f (t, w) ∈ W := by
    intro f fo fb fi t ⟨x, z⟩ hw
    by_cases hx : x ∈ M₀
    · rcases lt_or_ge ‖z‖ (r x) with hz | hz
      · obtain ⟨g1, g2⟩ := fi t x hx z hz
        have := tubeV x (f (t, (x, z))).2 hx g2
        have e : (x, (f (t, (x, z))).2) = f (t, (x, z)) := Prod.ext g1.symm rfl
        rw [e] at this
        exact hVW this
      · rw [fb t x hx z hz]
        exact hw
    · rw [fo t (x, z) hx]
      exact hw
  have inner : ∀ t x (_ : x ∈ M₀) (z : Fin s → ℝ), ‖z‖ < r x →
      (amb (t, (x, z))).1 = x ∧ ‖(amb (t, (x, z))).2‖ < r x := by
    intro t x hx z hz
    have p := (rbd x hx).1
    rw [ambin t x hx]
    refine ⟨rfl, ?_⟩
    have u : ‖(r x)⁻¹ • z‖ < 1 := by
      rw [scaled x hx, div_lt_one p]
      exact hz
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos p]
    exact mul_lt_of_lt_one_right p (norm_radial_lt_one (ct01 t x).1 u)
  have inner' : ∀ t x (_ : x ∈ M₀) (z : Fin s → ℝ), ‖z‖ < r x →
      (amb' (t, (x, z))).1 = x ∧ ‖(amb' (t, (x, z))).2‖ < r x := by
    intro t x hx z hz
    have p := (rbd x hx).1
    rw [ambin' t x hx]
    refine ⟨rfl, ?_⟩
    have u : ‖(r x)⁻¹ • z‖ < 1 := by
      rw [scaled x hx, div_lt_one p]
      exact hz
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos p]
    exact mul_lt_of_lt_one_right p (norm_unradial_lt_one (ct01 t x).1 (ct01 t x).2 u)
  have mapsW := keepW amb ambout (fun t x hx z hz => (big t x hx z hz).1) inner
  have mapsW' := keepW amb' ambout' (fun t x hx z hz => (big t x hx z hz).2) inner'
  let AW : unitInterval × W ≃ₜ unitInterval × W :=
    { toFun := fun p => (p.1, ⟨amb (p.1, p.2.1), mapsW p.1 p.2.1 p.2.2⟩)
      invFun := fun p => (p.1, ⟨amb' (p.1, p.2.1), mapsW' p.1 p.2.1 p.2.2⟩)
      left_inv := fun p => Prod.ext rfl (Subtype.ext (inv1 _ _))
      right_inv := fun p => Prod.ext rfl (Subtype.ext (inv2 _ _))
      continuous_toFun := by
        refine continuous_fst.prodMk (Continuous.subtype_mk (ambc.comp ?_) _)
        exact continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
      continuous_invFun := by
        refine continuous_fst.prodMk (Continuous.subtype_mk (ambc'.comp ?_) _)
        exact continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd) }
  let A : Isotopy W W := ⟨AW, fun _ => rfl⟩
  have Kfst : ∀ z, (Hx.trans AW z).1 = z.1 := fun z => Hx1 z
  let L : Isotopy W W := ⟨Hx.trans AW, Kfst⟩
  have Lap : ∀ t w, L.slice t w = A.slice t (K.slice t w) := by
    intro t w
    have e : Hx (t, w) = (t, K.slice t w) := Prod.ext (Hx1 (t, w)) rfl
    change (AW (Hx (t, w))).2 = (AW (t, K.slice t w)).2
    rw [e]
  have Av : ∀ t (w : W), (A.slice t w : M × (Fin s → ℝ)) = amb (t, w.1) := fun _ _ => rfl
  have c1 : ∀ x (hx : x ∈ M₀), x ∈ closure O₁ → c x = 1 := by
    intro x hx h1
    rw [cin x hx, a1 ⟨x, hx⟩ h1, div_self (rbd x hx).1.ne']
  have Aid : ∀ t (w : W), (∀ hx : w.1.1 ∈ M₀, ‖w.1.2‖ < r w.1.1 → ct t w.1.1 = 1) →
      A.slice t w = w := by
    intro t w hw
    refine Subtype.ext ?_
    rw [Av]
    obtain ⟨⟨x, z⟩, hw'⟩ := w
    change amb (t, (x, z)) = (x, z)
    by_cases hx : x ∈ M₀
    · rcases lt_or_ge ‖z‖ (r x) with hz | hz
      · have e : ct t x = 1 := hw hx hz
        rw [ambin t x hx, e, radial, stretch_one, one_smul, smul_inv_smul₀ (rbd x hx).1.ne']
      · exact (big t x hx z hz).1
    · exact ambout t _ hx
  have L0 : L.slice 0 = Homeomorph.refl W := by
    refine Homeomorph.ext fun w => ?_
    rw [Lap]
    have k : K.slice 0 w = w := by
      by_cases hw : w ∈ range φW
      · obtain ⟨y, rfl⟩ := hw
        rw [Kin, κ0]
      · exact Kout 0 w hw
    rw [k]
    refine Aid 0 w fun _ _ => ?_
    change 1 - ((0 : unitInterval) : ℝ) * (1 - c w.1.1) = 1
    rw [Set.Icc.coe_zero, zero_mul, sub_zero]
  let S : Set (M × (Fin s → ℝ)) := {w | w.1 ∈ closure M₀ ∧ w.1 ∉ O₁ ∧ ‖w.2‖ ≤ β w.1}
  have Sc : IsClosed S :=
    (isClosed_closure.preimage continuous_fst).inter
      ((O₁o.isClosed_compl.preimage continuous_fst).inter
        (isClosed_le continuous_snd.norm (βc.comp continuous_fst)))
  have Lfix : ∀ t (w : W), w.1 ∉ S → L.slice t w = w := by
    intro t w hw
    have key : (∀ hx : w.1.1 ∈ M₀, ‖w.1.2‖ < r w.1.1 → w.1.1 ∈ O₁) := by
      intro hx hz
      by_contra n
      exact hw ⟨subset_closure hx, n, hz.le.trans (rβ _)⟩
    have k : K.slice t w = w := by
      by_cases hr : w ∈ range φW
      · obtain ⟨y, rfl⟩ := hr
        have h1 : y.1.1 ∈ O₁ := key y.1.2 (nrc y.1 y.2)
        have inC : (y, (1 : unitInterval)).1 ∈ C4 := subset_closure h1
        obtain ⟨Q, hQ, hCQ, hfix⟩ := hrel
        have m : (y, (1 : unitInterval)) ∈ Q :=
          hCQ (Or.inr ⟨inC, mem_univ _⟩)
        have e : h.slice t (y, 1) = (y, 1) := by
          rw [hfix t m, h0]
          rfl
        rw [Kin]
        exact congrArg φW (congrArg Prod.fst e)
      · exact Kout t w hr
    rw [Lap, k]
    refine Aid t w fun hx hz => ?_
    change 1 - (t : ℝ) * (1 - c w.1.1) = 1
    rw [c1 _ hx (subset_closure (key hx hz)), sub_self, mul_zero, sub_zero]
  have SE : ∀ w : W, (w.1 ∉ V ∨ w.1 ∈ C ×ˢ {(0 : Fin s → ℝ)}) → w.1 ∉ S := by
    intro w hw hS
    obtain ⟨hcl, hn, hz⟩ := hS
    rcases hw with hw | hw
    · refine hw ?_
      by_cases hx : w.1.1 ∈ M₀
      · exact βV _ hx _ hz
      · rw [βz _ hx] at hz
        have z0 : w.1.2 = 0 := norm_le_zero_iff.1 hz
        have := (cM hcl).1
        have e : (w.1.1, (0 : Fin s → ℝ)) = w.1 := Prod.ext rfl z0.symm
        rwa [mem_ofPred_eq, e] at this
    · exact hn (CO₁ hw.1)
  have Lrel : L.IsRel {w : W | w.1 ∉ V ∨ w.1 ∈ C ×ˢ {0}} := by
    refine ⟨{w : W | w.1 ∉ S}, Sc.isOpen_compl.preimage continuous_subtype_val,
      fun w hw => SE w hw, fun t w hw => ?_⟩
    rw [Lfix t w hw, L0]
    rfl
  obtain ⟨Γf, condf, relf⟩ := exists_concordance_of_isotopy μI σs L L0
  refine ⟨_, ?_, Γf, condf, relf _ Lrel⟩
  set σ' := σs.comap (L.slice 1).symm (L.slice 1).symm.isOpenEmbedding with hσ'
  have κ1 : (σ5.prod std).comap (κ 1) (κ 1).isOpenEmbedding = σN₀ := by
    have i1 : σN₀.Smooth (σN₀.prod interval) fun x => (x, 1) :=
      (isSliceOf_prod σN₀ interval 1).1
    have j1 : (σN₀.prod interval).Smooth Γ5.total (h.slice 1) :=
      h1e' ▸ Γ5.total.smooth_comap h1o
    have near : ∀ x0 : N, ∃ (Uc : Opens N) (Vc : Opens unitInterval), x0 ∈ Uc ∧
        (1 : unitInterval) ∈ Vc ∧ Γ5.total.comap (Prod.map Subtype.val Subtype.val)
          (Uc.isOpen.isOpenEmbedding_subtypeVal.prodMap Vc.isOpen.isOpenEmbedding_subtypeVal)
          = ((σ5.prod std).restrict Uc).prod (interval.restrict Vc) := by
      intro x0
      obtain ⟨Uc, Vc, ρc, hU, hV, ec⟩ := cond (x0, 1) ⟨mem_univ _, Or.inr rfl⟩
      have es : (σ5.prod std).restrict Uc = ρc := eq_restrict_of_slice Γ5.slice_one hV ec
      exact ⟨Uc, Vc, hU, hV, es ▸ ec⟩
    have fwd : σN₀.Smooth (σ5.prod std) (κ 1) := by
      refine smooth_of_smoothOn_nhds fun x => ?_
      obtain ⟨Uc, Vc, hU, hV, ec⟩ := near (κ 1 x)
      refine ⟨κ 1 ⁻¹' Uc, Uc.isOpen.preimage (κ 1).continuous, hU, ?_⟩
      let R : Opens N := ⟨κ 1 ⁻¹' Uc, Uc.isOpen.preimage (κ 1).continuous⟩
      change σN₀.SmoothOn (σ5.prod std) (κ 1) R
      rw [smoothOn_iff_restrict]
      have v : (σN₀.restrict R).Smooth σN₀ Subtype.val :=
        σN₀.smooth_comap R.isOpen.isOpenEmbedding_subtypeVal
      have w := (j1.comp i1).comp v
      have PV : IsOpenEmbedding (Prod.map (Subtype.val : Uc → N) (Subtype.val : Vc → _)) :=
        Uc.isOpen.isOpenEmbedding_subtypeVal.prodMap Vc.isOpen.isOpenEmbedding_subtypeVal
      have : Nonempty (Uc × Vc) := ⟨(⟨_, hU⟩, ⟨1, hV⟩)⟩
      have inv := Γ5.total.smoothOn_invFun_comap PV
      have m : ∀ y : R, (h.slice 1 (y.1, 1)) ∈ range (Prod.map (Subtype.val : Uc → N)
          (Subtype.val : Vc → unitInterval)) := by
        intro y
        refine ⟨(⟨κ 1 y.1, y.2⟩, ⟨1, hV⟩), Prod.ext rfl ?_⟩
        exact (at1 1 y.1).symm
      have q := Smooth.compOn inv PV.isOpen_range w m
      have q' : (σN₀.restrict R).Smooth (((σ5.prod std).restrict Uc).prod (interval.restrict Vc))
          (invFun (Prod.map (Subtype.val : Uc → N) (Subtype.val : Vc → unitInterval)) ∘
            (h.slice 1 ∘ fun x => (x, 1)) ∘ Subtype.val) := ec ▸ q
      have q2 := (smooth_fst _ _).comp q'
      have q3 := ((σ5.prod std).smooth_comap Uc.isOpen.isOpenEmbedding_subtypeVal).comp q2
      have e : (κ 1 : N → N) ∘ (Subtype.val : R → N) = Subtype.val ∘ Prod.fst ∘
          (invFun (Prod.map (Subtype.val : Uc → N) (Subtype.val : Vc → unitInterval)) ∘
            ((h.slice 1) ∘ fun x => (x, 1)) ∘ Subtype.val) := by
        funext y
        have k := congrArg Prod.fst (invFun_eq (m y))
        exact k.symm
      rw [e]
      exact q3
    have bwd : (σ5.prod std).SmoothOn σN₀ (κ 1).symm univ := by
      refine Smooth.smoothOn (smooth_of_smoothOn_nhds fun y => ?_) _
      obtain ⟨Uc, Vc, hU, hV, ec⟩ := near y
      refine ⟨Uc, Uc.isOpen, hU, ?_⟩
      rw [smoothOn_iff_restrict]
      have PV : IsOpenEmbedding (Prod.map (Subtype.val : Uc → N) (Subtype.val : Vc → _)) :=
        Uc.isOpen.isOpenEmbedding_subtypeVal.prodMap Vc.isOpen.isOpenEmbedding_subtypeVal
      have s1 : ((σ5.prod std).restrict Uc).Smooth
          (((σ5.prod std).restrict Uc).prod (interval.restrict Vc)) fun x => (x, ⟨1, hV⟩) :=
        (isSliceOf_prod _ _ _).1
      have s2 : (((σ5.prod std).restrict Uc).prod (interval.restrict Vc)).Smooth Γ5.total
          (Prod.map Subtype.val Subtype.val) :=
        ec ▸ Γ5.total.smooth_comap PV
      have back : Γ5.total.SmoothOn (σN₀.prod interval) (h.slice 1).symm univ := by
        have : Nonempty (N × unitInterval) := ⟨((⟨y, hU⟩ : Uc).1, 1)⟩
        have k := Γ5.total.smoothOn_invFun_comap h1o
        rw [h1e'] at k
        have e : invFun (h.slice 1) = (h.slice 1).symm := by
          funext z
          refine (h.slice 1).injective ?_
          rw [(h.slice 1).apply_symm_apply]
          exact invFun_eq ((h.slice 1).surjective z)
        rw [e, (h.slice 1).surjective.range_eq] at k
        exact k
      have w := Smooth.compOn back isOpen_univ (s2.comp s1) fun _ => mem_univ _
      have q := (smooth_fst σN₀ interval).comp w
      have e : ((κ 1).symm : N → N) ∘ (Subtype.val : Uc → N) = Prod.fst ∘ (h.slice 1).symm ∘
          (Prod.map Subtype.val Subtype.val) ∘ fun x : Uc => (x, (⟨1, hV⟩ : Vc)) := rfl
      rw [e]
      exact q
    exact comap_eq_of_smooth (κ 1).isOpenEmbedding fwd (κ 1).symm_apply_apply
      (by
        rw [(κ 1).surjective.range_eq]
        exact bwd)
  have κ1' : σN₀.comap (κ 1).symm (κ 1).symm.isOpenEmbedding = σ5.prod std := by
    rw [← κ1, comap_comp]
    have e : (κ 1 : N → N) ∘ (κ 1).symm = id := funext (κ 1).apply_symm_apply
    simp only [e, DiffStructure.comap_id]
  have Kinv : ∀ w : N, (K.slice 1).symm (φW w) = φW ((κ 1).symm w) := by
    intro w
    rw [Homeomorph.symm_apply_eq, Kin, (κ 1).apply_symm_apply]
  have Linv : ∀ w : W, (L.slice 1).symm w = (K.slice 1).symm ((A.slice 1).symm w) := by
    intro w
    refine (L.slice 1).injective ?_
    rw [(L.slice 1).apply_symm_apply, Lap, (K.slice 1).apply_symm_apply,
      (A.slice 1).apply_symm_apply]
  rintro ⟨x, z⟩ ⟨hxD, hz⟩
  rw [mem_singleton_iff] at hz
  change z = 0 at hz
  subst hz
  by_cases hx : x ∈ M₀
  swap
  · have h1 : x ∈ O₁ := by
      by_contra n
      exact hx (D'M ⟨hxD, n⟩)
    have hO : x ∈ O := c₁ (subset_closure h1)
    obtain ⟨U0, V0, ρ, hW0, xU, zV, eρ⟩ : x ∈ O := hO
    have nS : (x, (0 : Fin s → ℝ)) ∉ S := fun c => c.2.1 h1
    obtain ⟨Ua, Va, Uao, Vao, xa, za, sub⟩ := isOpen_prod_iff.1 Sc.isOpen_compl x 0 nS
    let U' : Opens M := ⟨U0 ∩ Ua, U0.isOpen.inter Uao⟩
    let V' : Opens (Fin s → ℝ) := ⟨V0 ∩ Va, V0.isOpen.inter Vao⟩
    have iU : U' ≤ U0 := inter_subset_left
    have iV : V' ≤ V0 := inter_subset_left
    refine ⟨U', V', ρ.comap (Opens.inclusion iU) (Opens.isOpenEmbedding_of_le iU),
      fun u v => hW0 ⟨u, iU u.2⟩ ⟨v, iV v.2⟩, ⟨xU, xa⟩, ⟨zV, za⟩, ?_⟩
    have iUo : IsOpenEmbedding (Opens.inclusion iU) := Opens.isOpenEmbedding_of_le iU
    have iVo : IsOpenEmbedding (Opens.inclusion iV) := Opens.isOpenEmbedding_of_le iV
    have rr : std.restrict V' = (std.restrict V0).comap (Opens.inclusion iV) iVo := by
      simp only [DiffStructure.restrict, comap_comp]
      rfl
    rw [rr, ← comap_prod ρ (std.restrict V0) iUo iVo, ← eρ, hσ', comap_comp, comap_comp]
    congr 1
    funext w
    change (L.slice 1).symm _ = _
    rw [Homeomorph.symm_apply_eq]
    exact (Lfix 1 _ (sub ⟨w.1.2.2, w.2.2.2⟩)).symm
  let x' : M' := ⟨x, hx⟩
  have ax : 0 < a x' := (abd x').1
  have ac : Continuous a :=
    (χ5s.continuous.mul rM).add ((continuous_const.sub χ5s.continuous).mul bfs.continuous)
  let Uq : Opens M' := ⟨{y | a x' / 2 < a y}, isOpen_lt continuous_const ac⟩
  let U' : Opens M := ⟨Subtype.val '' (Uq : Set M'),
    M'.isOpen.isOpenEmbedding_subtypeVal.isOpenMap _ Uq.isOpen⟩
  let V' : Opens (Fin s → ℝ) := ⟨ball 0 (a x' / 8), isOpen_ball⟩
  have U'M : ∀ u : U', (u : M) ∈ M₀ := by
    rintro ⟨_, y, -, rfl⟩
    exact y.2
  let p : U' → M' := fun u => ⟨u.1, U'M u⟩
  have po : IsOpenEmbedding p :=
    IsOpenEmbedding.of_comp p M'.isOpen.isOpenEmbedding_subtypeVal
      U'.isOpen.isOpenEmbedding_subtypeVal
  have pa : ∀ u : U', a x' / 2 < a (p u) := by
    rintro ⟨_, y, hy, rfl⟩
    exact hy
  have small : ∀ (u : U') (v : V'), ‖(a (p u))⁻¹ • (v : Fin s → ℝ)‖ < 1 / 4 := by
    intro u v
    have h1 := (abd (p u)).1
    have h2 : ‖(v : Fin s → ℝ)‖ < a x' / 8 := mem_ball_zero_iff.1 v.2
    have h3 := pa u
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos h1, inv_mul_lt_iff₀ h1]
    linarith
  have vr : ∀ (u : U') (v : V'), ‖(v : Fin s → ℝ)‖ < r u := by
    intro u v
    have h2 : ‖(v : Fin s → ℝ)‖ < a x' / 8 := mem_ball_zero_iff.1 v.2
    have h3 := pa u
    have h4 : a (p u) ≤ r u := (abd (p u)).2
    linarith
  have inW' : ∀ (u : U') (v : V'), ((u : M), (v : Fin s → ℝ)) ∈ W := fun u v =>
    hVW (tubeV _ _ (U'M u) (vr u v))
  refine ⟨U', V', σ5.comap p po, inW', ⟨x', show a x' / 2 < a x' by linarith, rfl⟩,
    mem_ball_self (by linarith), ?_⟩
  let ψ : U' × V' → N := fun w => (p w.1, uncube ((a (p w.1))⁻¹ • (w.2 : Fin s → ℝ)))
  have unit : ∀ (u : U') (v : V'), ‖(a (p u))⁻¹ • (v : Fin s → ℝ)‖ < 1 := fun u v =>
    (small u v).trans (by norm_num)
  have cψ : ∀ (u : U') (v : V'), cube (ψ (u, v)).2 = (a (p u))⁻¹ • (v : Fin s → ℝ) :=
    fun u v => cube_uncube (unit u v)
  have half : ∀ (u : U') (v : V'),
      (A.slice 1) (φW ((ψ (u, v)))) = ⟨((u : M), (v : Fin s → ℝ)), inW' u v⟩ := by
    intro u v
    have ux := U'M u
    have rp := (rbd _ ux).1
    have ap := (abd (p u)).1
    refine Subtype.ext ?_
    rw [Av]
    change amb (1, ((u : M), r u • cube (ψ (u, v)).2)) = _
    rw [ambin 1 _ ux, inv_smul_smul₀ rp.ne', cψ]
    have c' : ct 1 u = a (p u) / r u := by
      change 1 - ((1 : unitInterval) : ℝ) * (1 - c u) = _
      rw [Set.Icc.coe_one, one_mul, sub_sub_cancel]
      exact cin _ ux
    have q : ‖(a (p u))⁻¹ • (v : Fin s → ℝ)‖ ≤ 1 / 2 := (small u v).le.trans (by norm_num)
    rw [radial, stretch_of_le (ct01 1 _).2 q, c', smul_smul, smul_smul]
    have one : r u * (a (p u) / r u) * (a (p u))⁻¹ = 1 := by
      field_simp
    rw [one, one_smul]
  have ψin : IsOpenEmbedding ψ := by
    have emb : IsOpenEmbedding (fun w : U' × V' =>
        (⟨((w.1 : M), (w.2 : Fin s → ℝ)), inW' w.1 w.2⟩ : W)) :=
      IsOpenEmbedding.of_comp _ W.isOpen.isOpenEmbedding_subtypeVal
        (U'.isOpen.isOpenEmbedding_subtypeVal.prodMap V'.isOpen.isOpenEmbedding_subtypeVal)
    have e : (fun w => (A.slice 1) (φW (ψ w))) = fun w : U' × V' =>
        (⟨((w.1 : M), (w.2 : Fin s → ℝ)), inW' w.1 w.2⟩ : W) :=
      funext fun w => half w.1 w.2
    have c : Continuous ψ := by
      have ap : Continuous fun w : U' × V' => a (p w.1) :=
        ac.comp (po.continuous.comp continuous_fst)
      refine (po.continuous.comp continuous_fst).prodMk (continuous_pi fun i => ?_)
      have q : Continuous fun w : U' × V' => (a (p w.1))⁻¹ • (w.2 : Fin s → ℝ) :=
        (ap.inv₀ fun w => (abd _).1.ne').smul (continuous_subtype_val.comp continuous_snd)
      have qi : Continuous fun w : U' × V' => ((a (p w.1))⁻¹ • (w.2 : Fin s → ℝ)) i :=
        (continuous_apply i).comp q
      refine qi.div (Real.continuous_sqrt.comp (continuous_const.sub (qi.pow 2))) fun w => ?_
      exact (Real.sqrt_pos.2 (one_sub_sq_pos (unit w.1 w.2) i)).ne'
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap c ?_ fun R hR => ?_
    · intro w w' h
      refine emb.injective ?_
      rw [← half w.1 w.2, ← half w'.1 w'.2]
      exact congrArg (fun y => (A.slice 1) (φW y)) h
    · have o : IsOpen ((fun w => (A.slice 1) (φW (ψ w))) '' R) := by
        rw [e]
        exact emb.isOpenMap R hR
      have eq : ψ '' R = (fun y => (A.slice 1) (φW y)) ⁻¹'
          ((fun w => (A.slice 1) (φW (ψ w))) '' R) := by
        have inj : Injective fun y => (A.slice 1) (φW y) :=
          (A.slice 1).injective.comp φWo.injective
        rw [show (fun w => (A.slice 1) (φW (ψ w))) = (fun y => (A.slice 1) (φW y)) ∘ ψ
          from rfl, image_comp, inj.preimage_image]
      rw [eq]
      exact o.preimage ((A.slice 1).continuous.comp φWo.continuous)
  have key : σ'.comap (fun w : U' × V' =>
      (⟨((w.1 : M), (w.2 : Fin s → ℝ)), inW' w.1 w.2⟩ : W))
      (IsOpenEmbedding.of_comp _ W.isOpen.isOpenEmbedding_subtypeVal
        (U'.isOpen.isOpenEmbedding_subtypeVal.prodMap V'.isOpen.isOpenEmbedding_subtypeVal))
      = (σ5.prod std).comap ψ ψin := by
    rw [← κ1', hσ', hσN₀]
    simp only [comap_comp]
    congr 1
    funext w
    change (L.slice 1).symm _ = φW ((κ 1).symm (ψ w))
    rw [Linv]
    change (K.slice 1).symm ((A.slice 1).symm
      ⟨((w.1 : M), (w.2 : Fin s → ℝ)), inW' w.1 w.2⟩) = _
    rw [← half w.1 w.2, (A.slice 1).symm_apply_apply, Kinv]
  rw [key]
  have vo : IsOpenEmbedding (Subtype.val : V' → Fin s → ℝ) :=
    V'.isOpen.isOpenEmbedding_subtypeVal
  change (σ5.prod std).comap ψ ψin = (σ5.comap p po).prod (std.comap Subtype.val vo)
  rw [← comap_prod σ5 std po vo]
  set Θ := (σ5.prod std).comap (Prod.map p Subtype.val) (po.prodMap vo) with hΘ
  have Θe : Θ = (σ5.comap p po).prod (std.restrict V') := comap_prod σ5 std po vo
  have x1 : Θ.Smooth (σ5.comap p po) Prod.fst := by
    rw [Θe]
    exact smooth_fst _ _
  have y1 : Θ.Smooth (std.restrict V') Prod.snd := by
    rw [Θe]
    exact smooth_snd _ _
  have pv : (σ5.comap p po).Smooth σ5 p := σ5.smooth_comap po
  have vv : (std.restrict V').Smooth std Subtype.val := std.smooth_comap vo
  have aσ : Θ.Smooth Windowblind.lineStructure fun w => a (p w.1) := (as.comp pv).comp x1
  have ψs : Θ.Smooth (σ5.prod std) ψ := by
    refine (pv.comp x1).prodMk ((smooth_vector_iff Θ _).2 ?_)
    have h1 := (smooth_vector_iff Θ _).1 aσ
    have h2 := (smooth_vector_iff Θ _).1 (vv.comp y1)
    let _ := Θ.chartedSpace
    have q : ContMDiff ((manifoldModel (n + 1)).prod 𝓘(ℝ, Fin s → ℝ)) 𝓘(ℝ, Fin s → ℝ) ∞
        fun w : U' × V' => (a (p w.1))⁻¹ • (w.2 : Fin s → ℝ) :=
      (h1.inv₀ fun w => (abd _).1.ne').smul h2
    exact contDiffOn_uncube.contMDiffOn.comp_contMDiff q fun w =>
      mem_ball_zero_iff.2 (unit w.1 w.2)
  let back : N → U' × V' := fun y =>
    if h : y.1.1 ∈ (U' : Set M) ∧ a y.1 • cube y.2 ∈ (V' : Set (Fin s → ℝ)) then
      (⟨y.1.1, h.1⟩, ⟨a y.1 • cube y.2, h.2⟩)
    else (⟨x, ⟨x', show a x' / 2 < a x' by linarith, rfl⟩⟩, ⟨0, mem_ball_self (by linarith)⟩)
  have back_eq : ∀ w : U' × V', back (ψ w) = w := by
    intro w
    have e : a (ψ w).1 • cube (ψ w).2 = (w.2 : Fin s → ℝ) := by
      rw [cψ w.1 w.2]
      exact smul_inv_smul₀ (abd _).1.ne' _
    have m : (ψ w).1.1 ∈ (U' : Set M) ∧ a (ψ w).1 • cube (ψ w).2 ∈ (V' : Set (Fin s → ℝ)) := by
      refine ⟨w.1.2, ?_⟩
      rw [e]
      exact w.2.2
    change dite _ _ _ = w
    rw [dite_eq_left m]
    exact Prod.ext rfl (Subtype.ext e)
  have backs : (σ5.prod std).SmoothOn Θ back (range ψ) := by
    let R : Opens N := ⟨range ψ, ψin.isOpen_range⟩
    change (σ5.prod std).SmoothOn Θ back R
    rw [smoothOn_iff_restrict]
    set τ := (σ5.prod std).restrict R with hτ
    have v : τ.Smooth (σ5.prod std) Subtype.val :=
      (σ5.prod std).smooth_comap R.isOpen.isOpenEmbedding_subtypeVal
    have mem : ∀ y : R, y.1.1.1 ∈ (U' : Set M) ∧ a y.1.1 • cube y.1.2 ∈
        (V' : Set (Fin s → ℝ)) := by
      rintro ⟨_, w, rfl⟩
      refine ⟨w.1.2, ?_⟩
      have e : a (ψ w).1 • cube (ψ w).2 = (w.2 : Fin s → ℝ) := by
        rw [cψ w.1 w.2]
        exact smul_inv_smul₀ (abd _).1.ne' _
      rw [e]
      exact w.2.2
    have x2 : τ.Smooth σ5 fun y => y.1.1 := (smooth_fst σ5 std).comp v
    have y2 : τ.Smooth std fun y => y.1.2 := (smooth_snd σ5 std).comp v
    have first : τ.Smooth (σ5.comap p po) fun y => (⟨y.1.1.1, (mem y).1⟩ : U') := by
      let P : Opens M' := ⟨range p, po.isOpen_range⟩
      have : Nonempty U' := ⟨⟨x, ⟨x', show a x' / 2 < a x' by linarith, rfl⟩⟩⟩
      have inv := σ5.smoothOn_invFun_comap po
      have q := Smooth.compOn inv po.isOpen_range x2 fun y =>
        ⟨⟨y.1.1.1, (mem y).1⟩, Subtype.ext rfl⟩
      have e : (fun y : R => (⟨y.1.1.1, (mem y).1⟩ : U'))
          = invFun p ∘ fun y => y.1.1 := by
        funext y
        have m : ∃ u, p u = y.1.1 := ⟨⟨y.1.1.1, (mem y).1⟩, Subtype.ext rfl⟩
        refine po.injective ?_
        change p _ = p (invFun p y.1.1)
        rw [invFun_eq m]
      rw [e]
      exact q
    have cubeS : τ.Smooth std fun y => a y.1.1 • cube y.1.2 := by
      refine (smooth_vector_iff τ _).2 ?_
      have h1 := (smooth_vector_iff τ _).1 (as.comp x2)
      have h2 := (smooth_vector_iff τ _).1 y2
      let _ := τ.chartedSpace
      exact h1.smul ((contDiff_cube (s := s)).contMDiff.comp h2)
    have second : τ.Smooth (std.restrict V')
        fun y => (⟨a y.1.1 • cube y.1.2, (mem y).2⟩ : V') := by
      have : Nonempty V' := ⟨⟨0, mem_ball_self (by linarith)⟩⟩
      have inv := std.smoothOn_invFun_comap vo
      have q := Smooth.compOn inv vo.isOpen_range cubeS fun y => ⟨⟨_, (mem y).2⟩, rfl⟩
      have e : (fun y : R => (⟨a y.1.1 • cube y.1.2, (mem y).2⟩ : V'))
          = invFun Subtype.val ∘ fun y => a y.1.1 • cube y.1.2 := by
        funext y
        have m : ∃ u : V', (u : Fin s → ℝ) = a y.1.1 • cube y.1.2 := ⟨⟨_, (mem y).2⟩, rfl⟩
        exact Subtype.ext (invFun_eq m).symm
      rw [e]
      exact q
    have e : back ∘ (Subtype.val : R → N) = fun y =>
        ((⟨y.1.1.1, (mem y).1⟩ : U'), (⟨a y.1.1 • cube y.1.2, (mem y).2⟩ : V')) := by
      funext y
      exact dite_eq_left (mem y)
    rw [e, Θe]
    exact first.prodMk second
  exact comap_eq_of_smooth ψin (by
    have := ψs
    exact this) back_eq backs |> fun h => by
    exact (show (σ5.prod std).comap ψ ψin = Θ from h)

end Novikov
