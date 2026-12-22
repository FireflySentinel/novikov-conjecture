module

public import Novikov.Transversality.Smooth
public import Novikov.Transversality.Pinching
public import Mathlib.Analysis.Normed.Module.Ball.Pointwise
public import Mathlib.Analysis.Convex.PathConnected

@[expose] public section

noncomputable section

open Set Function Topology Filter Metric

namespace Novikov.Transversality

variable {M : Type} [TopologicalSpace M] {m n : ℕ}

theorem isOpenMap_fiberwise {A : Type*} [TopologicalSpace A] {Ω : Set (A × (Fin n → ℝ))}
    (hΩ : IsOpen Ω) (ψ : A × (Fin n → ℝ) → Fin n → ℝ) (hψ : ContinuousOn ψ Ω)
    (hinj : ∀ a v w, (a, v) ∈ Ω → (a, w) ∈ Ω → ψ (a, v) = ψ (a, w) → v = w)
    (hopen : ∀ a (S : Set (Fin n → ℝ)), IsOpen S → (∀ v ∈ S, (a, v) ∈ Ω) →
      IsOpen ((fun v => ψ (a, v)) '' S))
    {p : A × (Fin n → ℝ)} (hp : p ∈ Ω) {S : Set (A × (Fin n → ℝ))} (hS : S ∈ 𝓝 p) :
    (fun q => (q.1, ψ q)) '' S ∈ 𝓝 (p.1, ψ p) := by
  obtain ⟨a₀, v₀⟩ := p
  obtain ⟨A₁, B₁, hA₁, ha₁, hB₁, hv₁, hsub⟩ :=
    mem_nhds_prod_iff'.mp (inter_mem (hΩ.mem_nhds hp) hS)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hB₁ v₀ hv₁
  let K := closedBall v₀ (δ / 2)
  have hKB : K ⊆ B₁ := (closedBall_subset_ball (half_lt_self hδ)).trans hball
  have hmem (a) (ha : a ∈ A₁) (v) (hv : v ∈ K) : (a, v) ∈ Ω ∧ (a, v) ∈ S :=
    hsub ⟨ha, hKB hv⟩
  let w₀ := ψ (a₀, v₀)
  have hcψ (a) (ha : a ∈ A₁) (v) (hv : v ∈ K) : ContinuousAt ψ (a, v) :=
    hψ.continuousAt (hΩ.mem_nhds (hmem a ha v hv).1)
  have hsph : IsCompact (sphere v₀ (δ / 2)) := isCompact_sphere _ _
  obtain ⟨ε, hε, hfar⟩ : ∃ ε > 0, ∀ v ∈ sphere v₀ (δ / 2), 2 * ε < dist (ψ (a₀, v)) w₀ := by
    rcases (sphere v₀ (δ / 2)).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, by simp [h]⟩
    have hc : ContinuousOn (fun v => dist (ψ (a₀, v)) w₀) (sphere v₀ (δ / 2)) := fun v hv =>
      ContinuousAt.continuousWithinAt (Filter.Tendsto.dist ((hcψ a₀ ha₁ v
        (sphere_subset_closedBall hv)).comp (f := fun v => (a₀, v))
        (continuous_const.prodMk continuous_id).continuousAt) continuousAt_const)
    obtain ⟨u, hu, hmin⟩ := hsph.exists_isMinOn h hc
    have hpos : 0 < dist (ψ (a₀, u)) w₀ := by
      refine dist_pos.mpr fun he => ?_
      have h₁ := hinj a₀ u v₀ (hmem a₀ ha₁ u (sphere_subset_closedBall hu)).1 hp he
      rw [mem_sphere, h₁, dist_self] at hu
      linarith
    refine ⟨dist (ψ (a₀, u)) w₀ / 3, by positivity, fun v hv => ?_⟩
    have := isMinOn_iff.mp hmin v hv
    linarith
  have h₁ : ∀ᶠ a in 𝓝 a₀, ∀ v ∈ sphere v₀ (δ / 2), ε < dist (ψ (a, v)) w₀ := by
    refine hsph.eventually_forall_of_forall_eventually fun v hv => ?_
    have hc : ContinuousAt (fun q : A × (Fin n → ℝ) => dist (ψ q) w₀) (a₀, v) :=
      (hcψ a₀ ha₁ v (sphere_subset_closedBall hv)).dist continuousAt_const
    exact hc.eventually_const_lt (by linarith [hfar v hv])
  have h₂ : ∀ᶠ a in 𝓝 a₀, dist (ψ (a, v₀)) w₀ < ε := by
    have hc : ContinuousAt (fun a => dist (ψ (a, v₀)) w₀) a₀ :=
      ((hcψ a₀ ha₁ v₀ (mem_closedBall_self (by positivity))).comp
        (f := fun a => (a, v₀)) (continuous_id.prodMk continuous_const).continuousAt).dist
        continuousAt_const
    refine hc.eventually_lt_const ?_
    change dist w₀ w₀ < ε
    rw [dist_self]
    exact hε
  have hn : ∀ᶠ a in 𝓝 a₀, ball w₀ ε ⊆ (fun v => ψ (a, v)) '' ball v₀ (δ / 2) := by
    filter_upwards [hA₁.mem_nhds ha₁, h₁, h₂] with a ha hsphere hcenter
    have hcont : ContinuousOn (fun v => ψ (a, v)) K := fun v hv =>
      ((hcψ a ha v hv).comp (f := fun v => (a, v))
        (continuous_const.prodMk continuous_id).continuousAt).continuousWithinAt
    have ho : IsOpen ((fun v => ψ (a, v)) '' ball v₀ (δ / 2)) :=
      hopen a _ isOpen_ball fun v hv => (hmem a ha v (ball_subset_closedBall hv)).1
    have hc : IsClosed ((fun v => ψ (a, v)) '' K) :=
      ((isCompact_closedBall _ _).image_of_continuousOn hcont).isClosed
    refine (convex_ball w₀ ε).isPreconnected.subset_left_of_subset_union ho
      hc.isOpen_compl ?_ ?_ ?_
    · exact disjoint_compl_right_iff_subset.mpr (image_mono ball_subset_closedBall)
    · intro w hw
      by_cases h : w ∈ (fun v => ψ (a, v)) '' K
      · obtain ⟨v, hv, rfl⟩ := h
        refine Or.inl ⟨v, ?_, rfl⟩
        refine lt_of_le_of_ne (mem_closedBall.mp hv) fun he => ?_
        exact (hsphere v he).not_gt (mem_ball.mp hw)
      · exact Or.inr h
    · exact ⟨ψ (a, v₀), hcenter, v₀, mem_ball_self (by positivity), rfl⟩
  obtain ⟨A₂, hA₂sub, hA₂, ha₂⟩ := mem_nhds_iff.mp (inter_mem (hA₁.mem_nhds ha₁) hn)
  refine mem_nhds_iff.mpr ⟨A₂ ×ˢ ball w₀ ε, ?_, hA₂.prod isOpen_ball, ha₂, mem_ball_self hε⟩
  rintro ⟨a, w⟩ ⟨ha, hw⟩
  obtain ⟨v, hv, hvw⟩ := (hA₂sub ha).2 hw
  exact ⟨(a, v), (hmem a (hA₂sub ha).1 v (ball_subset_closedBall hv)).2,
    Prod.ext rfl hvw⟩

theorem exists_isOpenEmbedding_total {L : Set M} (d : NormalData n L) (g : M → Fin n → ℝ)
    (hg : ContinuousOn g d.total)
    (hfib : ∀ x ∈ L, IsOpenEmbedding (fun z : {z : d.total // d.retr z = x} => g z.1.1)) :
    ∃ (E : Set M) (h : MapsTo d.retr E L), IsOpen E ∧ L ⊆ E ∧ E ⊆ d.total ∧
      IsOpenEmbedding (fun z : E => ((⟨d.retr z, h z.2⟩ : L), g z)) := by
  choose O c hm hO hxO hOt hc he using d.chart
  let E : Set M := ⋃ x : L, O x.1 x.2
  have hE : IsOpen E := isOpen_iUnion fun x => hO _ _
  have hEt : E ⊆ d.total := iUnion_subset fun x => hOt _ _
  have hmE : MapsTo d.retr E L := d.mapsTo_retr.mono_left hEt
  have hinj : Injective (fun z : E => ((⟨d.retr z, hmE z.2⟩ : L), g z)) := by
    intro a b hab
    have h₁ : d.retr a = d.retr b := congrArg (fun q : L × (Fin n → ℝ) => q.1.1) hab
    have h₂ := (hfib _ (hmE a.2)).injective (a₁ := ⟨⟨a, hEt a.2⟩, rfl⟩)
      (a₂ := ⟨⟨b, hEt b.2⟩, h₁.symm⟩) (congrArg Prod.snd hab)
    exact Subtype.ext (congrArg (fun w : {z : d.total // d.retr z = d.retr a} => w.1.1) h₂)
  have hcont : Continuous (fun z : E => ((⟨d.retr z, hmE z.2⟩ : L), g z)) :=
    ((continuousOn_iff_continuous_domRestrict.mp (d.continuousOn_retr.mono hEt)).subtype_mk
      _).prodMk (continuousOn_iff_continuous_domRestrict.mp (hg.mono hEt))
  refine ⟨E, hmE, hE, fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, hxO x hx⟩, hEt,
    IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj fun S hS => ?_⟩
  refine isOpen_iff_mem_nhds.mpr ?_
  rintro _ ⟨z, hzS, rfl⟩
  obtain ⟨x, hzx⟩ := mem_iUnion.mp z.2
  let e := he x.1 x.2
  let h := e.isEmbedding.toHomeomorph
  let Ω : Set (L × (Fin n → ℝ)) :=
    range (fun w : O x.1 x.2 => ((⟨d.retr w, hm x.1 x.2 w.2⟩ : L), c x.1 x.2 w))
  have hΩ : IsOpen Ω := e.isOpen_range
  classical
  let inv (q : L × (Fin n → ℝ)) : M :=
    if hq : q ∈ Ω then (h.symm ⟨q, hq⟩).1 else z.1
  have hinvmem (q) (hq : q ∈ Ω) : inv q ∈ O x.1 x.2 := by
    simp only [inv, dite_eq_left hq]
    exact (h.symm ⟨q, hq⟩).2
  have hinvr (q) (hq : q ∈ Ω) : d.retr (inv q) = q.1.1 ∧ c x.1 x.2 (inv q) = q.2 := by
    have h₁ : ((⟨d.retr (h.symm ⟨q, hq⟩).1, hm x.1 x.2 (h.symm ⟨q, hq⟩).2⟩ : L),
        c x.1 x.2 (h.symm ⟨q, hq⟩).1) = q :=
      congrArg Subtype.val (h.apply_symm_apply ⟨q, hq⟩)
    simp only [inv, dite_eq_left hq]
    exact ⟨congrArg (fun p : L × (Fin n → ℝ) => p.1.1) h₁, congrArg Prod.snd h₁⟩
  have hinvc : ContinuousOn inv Ω := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e₁ : Ω.domRestrict inv = fun q => (h.symm q).1 := funext fun q => dite_eq_left q.2
    rw [e₁]
    exact continuous_subtype_val.comp h.symm.continuous
  have hinvO (w : M) (hw : w ∈ O x.1 x.2) :
      ∃ hq : ((⟨d.retr w, hm x.1 x.2 hw⟩ : L), c x.1 x.2 w) ∈ Ω,
        inv (⟨d.retr w, hm x.1 x.2 hw⟩, c x.1 x.2 w) = w := by
    refine ⟨⟨⟨w, hw⟩, rfl⟩, ?_⟩
    simp only [inv, dite_eq_left (show _ ∈ Ω from ⟨⟨w, hw⟩, rfl⟩)]
    exact congrArg Subtype.val (h.symm_apply_apply ⟨w, hw⟩)
  let ψ : L × (Fin n → ℝ) → Fin n → ℝ := fun q => g (inv q)
  have hψ : ContinuousOn ψ Ω :=
    hg.comp hinvc fun q hq => hOt _ _ (hinvmem q hq)
  have hψinj : ∀ a v w, (a, v) ∈ Ω → (a, w) ∈ Ω → ψ (a, v) = ψ (a, w) → v = w := by
    intro a v w hv hw hvw
    have h₁ := (hfib a.1 a.2).injective
      (a₁ := ⟨⟨inv (a, v), hOt _ _ (hinvmem _ hv)⟩, (hinvr _ hv).1⟩)
      (a₂ := ⟨⟨inv (a, w), hOt _ _ (hinvmem _ hw)⟩, (hinvr _ hw).1⟩) hvw
    have h₂ : inv (a, v) = inv (a, w) :=
      congrArg (fun u : {z : d.total // d.retr z = a.1} => u.1.1) h₁
    exact (hinvr _ hv).2.symm.trans ((congrArg (c x.1 x.2) h₂).trans (hinvr _ hw).2)
  have hψopen : ∀ a (T : Set (Fin n → ℝ)), IsOpen T → (∀ v ∈ T, (a, v) ∈ Ω) →
      IsOpen ((fun v => ψ (a, v)) '' T) := by
    intro a T hT hTΩ
    let F := {z : d.total // d.retr z = a.1}
    let U : Set F := {w | ∃ hw : w.1.1 ∈ O x.1 x.2, c x.1 x.2 w.1.1 ∈ T}
    have hU : IsOpen U := by
      have h₁ : Continuous fun w : F => w.1.1 :=
        continuous_subtype_val.comp continuous_subtype_val
      have h₂ : ContinuousOn (c x.1 x.2) (O x.1 x.2) := by
        rw [continuousOn_iff_continuous_domRestrict]
        exact continuous_snd.comp e.continuous
      have h₃ := (h₂.comp h₁.continuousOn (s := (fun w : F => w.1.1) ⁻¹' O x.1 x.2)
        fun w hw => hw).isOpen_inter_preimage ((hO _ _).preimage h₁) hT
      have h₄ : U = (fun w : F => w.1.1) ⁻¹' O x.1 x.2 ∩
          (c x.1 x.2 ∘ fun w : F => w.1.1) ⁻¹' T := by
        ext w
        exact ⟨fun ⟨a, b⟩ => ⟨a, b⟩, fun ⟨a, b⟩ => ⟨a, b⟩⟩
      rw [h₄]
      exact h₃
    have h₅ : (fun v => ψ (a, v)) '' T = (fun w : F => g w.1.1) '' U := by
      ext y
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hq := hTΩ v hv
        refine ⟨⟨⟨inv (a, v), hOt _ _ (hinvmem _ hq)⟩, (hinvr _ hq).1⟩,
          ⟨hinvmem _ hq, ?_⟩, rfl⟩
        change c x.1 x.2 (inv (a, v)) ∈ T
        rw [(hinvr _ hq).2]
        exact hv
      · rintro ⟨w, ⟨hw, hwT⟩, rfl⟩
        refine ⟨c x.1 x.2 w.1.1, hwT, ?_⟩
        obtain ⟨-, h₆⟩ := hinvO w.1.1 hw
        have h₇ : (⟨d.retr w.1.1, hm x.1 x.2 hw⟩ : L) = a := Subtype.ext w.2
        rw [h₇] at h₆
        exact congrArg g h₆
    rw [h₅]
    exact (hfib a.1 a.2).isOpenMap _ hU
  obtain ⟨S', hS', hSe⟩ := isOpen_induced_iff.mp hS
  have hzS' : z.1 ∈ S' := by
    rw [← hSe] at hzS
    exact hzS
  obtain ⟨hq, hqz⟩ := hinvO z.1 hzx
  let p : L × (Fin n → ℝ) := (⟨d.retr z.1, hm x.1 x.2 hzx⟩, c x.1 x.2 z.1)
  have hT : Ω ∩ inv ⁻¹' S' ∈ 𝓝 p := by
    refine inter_mem (hΩ.mem_nhds hq) ((hinvc.continuousAt (hΩ.mem_nhds hq)).preimage_mem_nhds
      (hS'.mem_nhds ?_))
    rw [hqz]
    exact hzS'
  have h₈ := isOpenMap_fiberwise hΩ ψ hψ hψinj hψopen hq hT
  have h₉ : (p.1, ψ p) = ((⟨d.retr z, hmE z.2⟩ : L), g z) :=
    Prod.ext rfl (congrArg g hqz)
  rw [h₉] at h₈
  refine mem_of_superset h₈ ?_
  rintro _ ⟨q, ⟨hqΩ, hqS⟩, rfl⟩
  have hqE : inv q ∈ E := mem_iUnion.mpr ⟨x, hinvmem q hqΩ⟩
  refine ⟨⟨inv q, hqE⟩, ?_, ?_⟩
  · rw [← hSe]
    exact hqS
  · exact Prod.ext (Subtype.ext (hinvr q hqΩ).1) rfl

theorem nonempty_chartedSpace_inter {H : Type*} [TopologicalSpace H] {L N : Set M}
    (h : Nonempty (ChartedSpace H L)) (hN : IsOpen N) : Nonempty (ChartedSpace H ↥(L ∩ N)) := by
  obtain ⟨cs⟩ := h
  let U : TopologicalSpace.Opens L := ⟨Subtype.val ⁻¹' N, hN.preimage continuous_subtype_val⟩
  let e : ↥(L ∩ N) ≃ₜ U :=
    { toFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      invFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let ch (x : ↥(L ∩ N)) : OpenPartialHomeomorph ↥(L ∩ N) H :=
    e.transOpenPartialHomeomorph (chartAt H (e x))
  exact ⟨{ atlas := range ch, chartAt := ch
           mem_chart_source := fun x => mem_chart_source H (e x)
           chart_mem_atlas := fun x => mem_range_self x }⟩

theorem IsZeroTransverse.restrict {g : M → Fin n → ℝ} {W : Set M}
    {ν : NormalData n (W ∩ g ⁻¹' {0})} (h : IsZeroTransverse m g W ν) {O E : Set M}
    (hO : IsOpen O) (hE : IsOpen E) (hgE : (W ∩ O) ∩ g ⁻¹' {0} ⊆ E)
 :
    ∃ ν' : NormalData n ((W ∩ O) ∩ g ⁻¹' {0}), IsZeroTransverse m g (W ∩ O) ν' ∧
      ν'.retr = ν.retr ∧ ν'.total = ν.total ∩ O ∩ ν.retr ⁻¹' O ∩ E := by
  have hL : (W ∩ O) ∩ g ⁻¹' {0} = (W ∩ g ⁻¹' {0}) ∩ O := by
    ext x
    exact ⟨fun hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩, fun hx => ⟨⟨hx.1.1, hx.2⟩, hx.1.2⟩⟩
  let ν' := (ν.restrict O hO hL).shrink E hE hgE
  refine ⟨ν', ⟨h.isOpen.inter hO, ?_, ?_, fun x hx => ?_⟩, rfl, rfl⟩
  · exact fun z hz => ⟨h.total_subset hz.1.1.1, hz.1.1.2⟩
  · rw [hL]
    exact nonempty_chartedSpace_inter h.manifold hO
  · have hx' : x ∈ W ∩ g ⁻¹' {0} := ⟨hx.1.1, hx.2⟩
    have hsub : ν'.total ⊆ ν.total := fun z hz => hz.1.1.1
    let j : {z : ν'.total // ν'.retr z = x} → {z : ν.total // ν.retr z = x} :=
      fun z => ⟨⟨z.1.1, hsub z.1.2⟩, z.2⟩
    have hj : IsOpenEmbedding j := by
      refine ⟨IsEmbedding.of_comp (g := fun w : {z : ν.total // ν.retr z = x} => w.1.1)
        (((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _)
        (continuous_subtype_val.comp continuous_subtype_val)
        (show IsEmbedding (fun z : {z : ν'.total // ν'.retr z = x} => z.1.1) from
          IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal), ?_⟩
      have hr : range j = (fun w : {z : ν.total // ν.retr z = x} => w.1.1) ⁻¹' (O ∩ E) := by
        ext w
        constructor
        · rintro ⟨z, rfl⟩
          exact ⟨z.1.2.1.1.2, z.1.2.2⟩
        · rintro ⟨hwO, hwE⟩
          have hrw : ν.retr w.1.1 ∈ O := by
            rw [w.2]
            exact hx.1.2
          exact ⟨⟨⟨w.1.1, ⟨⟨w.1.2, hwO⟩, hrw⟩, hwE⟩, w.2⟩, rfl⟩
      rw [hr]
      exact (hO.inter hE).preimage (continuous_subtype_val.comp continuous_subtype_val)
    exact (h.fiber x hx').comp hj

def HasZeroTransversality (m : ℕ) {n : ℕ} {M : Type} [TopologicalSpace M]
    (f : C(M, Fin n → ℝ)) (C D V : Set M) {L₀ : Set M} (ν₀ : NormalData n L₀) (δ : M → ℝ) :
    Prop :=
  ∃ (g : C(M, Fin n → ℝ)) (F : f.Homotopy g),
    (∀ t x, ‖F (t, x) - f x‖ ≤ δ x) ∧
    (∃ W : Set M, IsOpen W ∧ C ∪ Vᶜ ⊆ W ∧ ∀ t : unitInterval, ∀ x ∈ W, F (t, x) = f x) ∧
    ∃ W : Set M, C ∪ D ⊆ W ∧ ∃ ν : NormalData n (W ∩ g ⁻¹' {0}), IsZeroTransverse m g W ν ∧
      ∃ G : Set M, IsOpen G ∧ C ∩ g ⁻¹' {0} ⊆ G ∧ G ⊆ ν.total ∧ G ⊆ ν₀.total ∧
        EqOn ν.retr ν₀.retr G

def HasTrivialTransversality (m : ℕ) {n : ℕ} {M B : Type} [TopologicalSpace M]
    [TopologicalSpace B] (f₁ : C(M, B)) (f₂ : C(M, Fin n → ℝ)) (C D V : Set M) {L₀ : Set M}
    (ν₀ : NormalData n L₀) (Ω : Set (M × B × (Fin n → ℝ))) : Prop :=
  ∃ (g₁ : C(M, B)) (g₂ : C(M, Fin n → ℝ)) (F₁ : f₁.Homotopy g₁) (F₂ : f₂.Homotopy g₂),
    (∀ t x, (x, F₁ (t, x), F₂ (t, x)) ∈ Ω) ∧
    (∃ W : Set M, IsOpen W ∧ C ∪ Vᶜ ⊆ W ∧
      ∀ t : unitInterval, ∀ x ∈ W, F₁ (t, x) = f₁ x ∧ F₂ (t, x) = f₂ x) ∧
    ∃ W : Set M, C ∪ D ⊆ W ∧ ∃ ν : NormalData n (W ∩ g₂ ⁻¹' {0}), IsZeroTransverse m g₂ W ν ∧
      (∀ z ∈ ν.total, g₁ z = g₁ (ν.retr z)) ∧
      ∃ G : Set M, IsOpen G ∧ C ∩ g₂ ⁻¹' {0} ⊆ G ∧ G ⊆ ν.total ∧ G ⊆ ν₀.total ∧
        EqOn ν.retr ν₀.retr G

theorem step_two [TopologicalSpace.MetrizableSpace M] {B : Type} [TopologicalSpace B]
    (f₁ : C(M, B)) (f₂ : C(M, Fin n → ℝ)) {C D V L₀ : Set M} (hC : IsClosed C)
    (hD : IsClosed D) (hV : IsOpen V) (hDV : D ⊆ V) (ν₀ : NormalData n L₀)
    (hf₁ : ∀ z ∈ ν₀.total, f₁ z = f₁ (ν₀.retr z))
    (h1 : ∀ δ : M → ℝ, Continuous δ → (∀ x, 0 < δ x) → HasZeroTransversality m f₂ C D V ν₀ δ)
    {Ω : Set (M × B × (Fin n → ℝ))} (hΩ : IsOpen Ω) (hfΩ : ∀ x, (x, f₁ x, f₂ x) ∈ Ω) :
    HasTrivialTransversality m f₁ f₂ C D V ν₀ Ω := by
  let := TopologicalSpace.metrizableSpaceMetric M
  let Ω' : Set (M × (Fin n → ℝ)) := (fun p => (p.1, f₁ p.1, p.2)) ⁻¹' Ω
  have hΩ' : IsOpen Ω' := hΩ.preimage
    (continuous_fst.prodMk ((f₁.continuous.comp continuous_fst).prodMk continuous_snd))
  let δ : M → ℝ := fun x => cutoffDist Ω'ᶜ (x, f₂ x) / 2
  have hδc : Continuous δ := by
    refine ((ENNReal.continuousOn_toReal.comp_continuous
      (continuous_const.min (continuous_infEDist.comp (continuous_id.prodMk f₂.continuous)))
      fun x => ?_)).div_const _
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  have hδ0 (x : M) : 0 < δ x := by
    refine half_pos (ENNReal.toReal_pos (lt_min one_pos ?_).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)))
    refine pos_iff_ne_zero.mpr fun h => ?_
    have h₁ := mem_closure_iff_infEDist_zero.mpr h
    rw [hΩ'.isClosed_compl.closure_eq] at h₁
    exact h₁ (hfΩ x)
  have hδΩ (x : M) (w : Fin n → ℝ) (hw : ‖w - f₂ x‖ ≤ δ x) : (x, f₁ x, w) ∈ Ω := by
    by_contra h
    have h₁ : min 1 (infEDist (x, f₂ x) Ω'ᶜ) ≤ edist (x, f₂ x) (x, w) :=
      (min_le_right _ _).trans (infEDist_le_edist_of_mem h)
    have h₂ := ENNReal.toReal_mono (edist_ne_top _ _) h₁
    rw [← dist_edist, dist_prod_same_left, dist_comm, dist_eq_norm] at h₂
    have h₃ : cutoffDist Ω'ᶜ (x, f₂ x) ≤ δ x := h₂.trans hw
    have h₄ := hδ0 x
    dsimp only [δ] at h₃ h₄
    linarith
  obtain ⟨g₂, F₂, hF₂δ, ⟨W₁, hW₁, hCW₁, hF₂⟩, W, hCDW, ν, hν, G, hG, hCG, hGν, hGν₀, hGr⟩ :=
    h1 δ hδc hδ0
  let Ω'' : Set (M × B) := {p | ∀ t : unitInterval, (p.1, p.2, F₂ (t, p.1)) ∈ Ω}
  have hΩ'' : IsOpen Ω'' := by
    refine isOpen_iff_mem_nhds.mpr fun p hp => ?_
    have h₁ : ∀ᶠ q in 𝓝 p, ∀ t ∈ (univ : Set unitInterval), (q.1, q.2, F₂ (t, q.1)) ∈ Ω := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun t _ => ?_
      have hc : Continuous fun z : (M × B) × unitInterval => (z.1.1, z.1.2, F₂ (z.2, z.1.1)) :=
        (continuous_fst.comp continuous_fst).prodMk
          ((continuous_snd.comp continuous_fst).prodMk
            (F₂.continuous.comp (continuous_snd.prodMk (continuous_fst.comp continuous_fst))))
      exact hc.continuousAt.preimage_mem_nhds (hΩ.mem_nhds (hp t))
    filter_upwards [h₁] with q hq t
    exact hq t (mem_univ _)
  have hfΩ'' (x : M) : (x, f₁ x) ∈ Ω'' := fun t => hδΩ x _ (hF₂δ t x)
  let L : Set M := W ∩ g₂ ⁻¹' {0}
  have hg0 : IsClosed (g₂ ⁻¹' {0}) := isClosed_singleton.preimage g₂.continuous
  obtain ⟨E, hrm, hE, hLE, hEν, hemb⟩ :=
    exists_isOpenEmbedding_total ν g₂ g₂.continuous.continuousOn hν.fiber
  have hre : ∀ x ∈ L, ν.retr x = x := ν.retr_eq
  have hg00 : ∀ x ∈ L, g₂ x = 0 := fun x hx => hx.2
  let Dp : Set M := (C ∪ D) ∩ g₂ ⁻¹' {0}
  have hDp : IsClosed Dp := (hC.union hD).inter hg0
  have hDpL : Dp ⊆ L := fun x hx => ⟨hCDW hx.1, hx.2⟩
  have hCG₁ : C ⊆ W₁ ∩ (G ∪ (g₂ ⁻¹' {0})ᶜ) := by
    intro x hx
    refine ⟨hCW₁ (Or.inl hx), ?_⟩
    by_cases h : g₂ x = 0
    · exact Or.inl (hCG ⟨hx, h⟩)
    · exact Or.inr h
  obtain ⟨C₁, hC₁, hCC₁, hC₁W⟩ := normal_exists_closure_subset hC
    (hW₁.inter (hG.union hg0.isOpen_compl)) hCG₁
  obtain ⟨C₂, hC₂, hCC₂, hC₂C₁⟩ := normal_exists_closure_subset hC hC₁ hCC₁
  obtain ⟨V₁, hV₁, hDV₁, hV₁V⟩ := normal_exists_closure_subset hD hV hDV
  have hDpO : Dp ⊆ E ∩ (C₂ ∪ V₁) := by
    intro x hx
    exact ⟨hLE (hDpL hx), hx.1.imp (fun h => hCC₂ h) (fun h => hDV₁ h)⟩
  obtain ⟨Z₁, hZ₁, hDZ, hZE⟩ := normal_exists_closure_subset hDp (hE.inter (hC₂.union hV₁)) hDpO
  let Z : Set M := closure Z₁
  let Φ : E → L × (Fin n → ℝ) := fun z => (⟨ν.retr z, hrm z.2⟩, g₂ z)
  have hΦ : IsOpenEmbedding Φ := hemb
  let O : Set (L × (Fin n → ℝ)) := Φ '' (Subtype.val ⁻¹' Z₁)
  have hO : IsOpen O := hΦ.isOpenMap _ (hZ₁.preimage continuous_subtype_val)
  let OG : Set (L × (Fin n → ℝ)) := Φ '' (Subtype.val ⁻¹' G)
  have hOG : IsOpen OG := hΦ.isOpenMap _ (hG.preimage continuous_subtype_val)
  let OC : Set (L × (Fin n → ℝ)) := Φ '' (Subtype.val ⁻¹' closure C₁)
  have hd (s : Set (L × (Fin n → ℝ))) : Continuous (cutoffDist s) := by
    refine ENNReal.continuousOn_toReal.comp_continuous (continuous_const.min continuous_infEDist)
      fun x => ?_
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  have hd0 (s : Set (L × (Fin n → ℝ))) (x) : 0 ≤ cutoffDist s x := ENNReal.toReal_nonneg
  have hdpos (s : Set (L × (Fin n → ℝ))) (x) (hx : x ∉ closure s) : 0 < cutoffDist s x := by
    refine ENNReal.toReal_pos (lt_min one_pos ?_).ne'
      (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))
    exact pos_iff_ne_zero.mpr fun h => hx (mem_closure_iff_infEDist_zero.mpr h)
  have hdlt (s : Set (L × (Fin n → ℝ))) (x y) (h : dist y x < cutoffDist s x) : y ∉ s := by
    intro hy
    have h₁ : min 1 (infEDist x s) ≤ edist x y := (min_le_right _ _).trans (infEDist_le_edist_of_mem hy)
    have h₂ := ENNReal.toReal_mono (edist_ne_top x y) h₁
    rw [← dist_edist, dist_comm] at h₂
    exact h.not_ge h₂
  let S₂ : Set (E × E) := {q | (q.1.1, f₁ q.2.1) ∈ Ω''}
  have hS₂ : IsOpen S₂ := hΩ''.preimage ((continuous_subtype_val.comp continuous_fst).prodMk
    (f₁.continuous.comp (continuous_subtype_val.comp continuous_snd)))
  let T₂ : Set ((L × (Fin n → ℝ)) × (L × (Fin n → ℝ))) := Prod.map Φ Φ '' S₂
  have hT₂ : IsOpen T₂ := (hΦ.isOpenMap.prodMap hΦ.isOpenMap) _ hS₂
  have hd₂ : Continuous fun p : L × (Fin n → ℝ) => cutoffDist T₂ᶜ (p, p) := by
    refine ENNReal.continuousOn_toReal.comp_continuous
      (continuous_const.min (continuous_infEDist.comp (continuous_id.prodMk continuous_id)))
      fun x => ?_
    exact ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
  let ζ : L → ℝ := fun x =>
    min (min (cutoffDist Oᶜ (x, 0)) (max (cutoffDist OGᶜ (x, 0)) (cutoffDist OC (x, 0))))
      (cutoffDist T₂ᶜ ((x, 0), (x, 0))) / 2
  have hx0 : Continuous fun x : L => (x, (0 : Fin n → ℝ)) := continuous_id.prodMk continuous_const
  have hζc : Continuous ζ :=
    ((((hd _).comp hx0).min (((hd _).comp hx0).max ((hd _).comp hx0))).min
      (hd₂.comp hx0)).div_const _
  have hζ0 (x : L) : 0 ≤ ζ x :=
    div_nonneg (le_min (le_min (hd0 _ _) (le_max_of_le_left (hd0 _ _))) ENNReal.toReal_nonneg)
      zero_le_two
  have hΦ0 (x : M) (hx : x ∈ L) : Φ ⟨x, hLE hx⟩ = (⟨x, hx⟩, 0) :=
    Prod.ext (Subtype.ext (hre x hx)) (hg00 x hx)
  have hζD (x : L) (hx : x.1 ∈ Dp) : 0 < ζ x := by
    have hOx : (x, (0 : Fin n → ℝ)) ∈ O := ⟨⟨x.1, hLE x.2⟩, hDZ hx, hΦ0 x.1 x.2⟩
    have hTx : ((x, (0 : Fin n → ℝ)), (x, (0 : Fin n → ℝ))) ∈ T₂ :=
      ⟨(⟨x.1, hLE x.2⟩, ⟨x.1, hLE x.2⟩), hfΩ'' x.1,
        Prod.ext (hΦ0 x.1 x.2) (hΦ0 x.1 x.2)⟩
    have hTpos : 0 < cutoffDist T₂ᶜ ((x, (0 : Fin n → ℝ)), (x, (0 : Fin n → ℝ))) := by
      refine ENNReal.toReal_pos (lt_min one_pos ?_).ne'
        (ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _))
      refine pos_iff_ne_zero.mpr fun h => ?_
      have h₁ := mem_closure_iff_infEDist_zero.mpr h
      rw [hT₂.isClosed_compl.closure_eq] at h₁
      exact h₁ hTx
    refine half_pos (lt_min (lt_min (hdpos _ _ ?_) ?_) hTpos)
    · rw [hO.isClosed_compl.closure_eq]
      exact not_not.mpr hOx
    by_cases h : x.1 ∈ closure C₁
    · refine lt_max_of_lt_left (hdpos _ _ ?_)
      have hxG : x.1 ∈ G := (hC₁W h).2.resolve_right (not_not.mpr x.2.2)
      rw [hOG.isClosed_compl.closure_eq]
      exact not_not.mpr ⟨⟨x.1, hLE x.2⟩, hxG, hΦ0 x.1 x.2⟩
    · refine lt_max_of_lt_right (hdpos _ _ fun hc => ?_)
      let T : Set (L × (Fin n → ℝ)) := Φ '' (Subtype.val ⁻¹' (closure C₁)ᶜ)
      have hT : IsOpen T := hΦ.isOpenMap _
        (isClosed_closure.isOpen_compl.preimage continuous_subtype_val)
      have hxT : (x, (0 : Fin n → ℝ)) ∈ T := ⟨⟨x.1, hLE x.2⟩, h, hΦ0 x.1 x.2⟩
      obtain ⟨p, hpT, a, haC, hap⟩ := mem_closure_iff.mp hc T hT hxT
      obtain ⟨b, hb, hbp⟩ := hpT
      have : b = a := hΦ.injective (hbp.trans hap.symm)
      exact hb (this ▸ haC)
  have hdist (x : L) (y : Fin n → ℝ) : dist (x, y) (x, (0 : Fin n → ℝ)) = ‖y‖ := by
    rw [dist_prod_same_left, dist_zero_right]
  have hhalf (x : L) (y : Fin n → ℝ) (hy : ‖y‖ < ζ x) :
      ‖y‖ < cutoffDist Oᶜ (x, 0) ∧ (‖y‖ < cutoffDist OGᶜ (x, 0) ∨ ‖y‖ < cutoffDist OC (x, 0)) := by
    have h₀ := norm_nonneg y
    have h₁ : ‖y‖ < min (cutoffDist Oᶜ (x, 0))
        (max (cutoffDist OGᶜ (x, 0)) (cutoffDist OC (x, 0))) := by
      dsimp only [ζ] at hy
      linarith [min_le_left (min (cutoffDist Oᶜ (x, 0))
        (max (cutoffDist OGᶜ (x, 0)) (cutoffDist OC (x, 0)))) (cutoffDist T₂ᶜ ((x, 0), (x, 0)))]
    exact ⟨(lt_min_iff.mp h₁).1, lt_max_iff.mp (lt_min_iff.mp h₁).2⟩
  have hζZ (x : L) (y : Fin n → ℝ) (hy : ‖y‖ < ζ x) : ∃ z ∈ Z, ν.retr z = x ∧ g₂ z = y := by
    have h₁ : (x, y) ∈ O := by
      have h₂ := hdlt Oᶜ (x, 0) (x, y) (by rw [hdist]; exact (hhalf x y hy).1)
      exact not_not.mp h₂
    obtain ⟨z, hz, hzΦ⟩ := h₁
    exact ⟨z.1, subset_closure hz, congrArg (fun q : L × (Fin n → ℝ) => q.1.1) hzΦ,
      congrArg Prod.snd hzΦ⟩
  obtain ⟨P, hP0, hPL, hPZ, hPE, hPm, N, hN, hDN, hNE, hPN⟩ :=
    pinching (L := L) (E := E) (Z := Z) (D := Dp) hE isClosed_closure
      (hZE.trans inter_subset_left) hDp hDpL ν.retr g₂ (ν.continuousOn_retr.mono hEν)
      g₂.continuous.continuousOn hrm hre hLE hg00 hemb ζ hζc hζ0 hζD hζZ
  have hPfix (t : unitInterval) (z : M) (hz : z ∈ C₁) : f₁ (P (t, z)) = f₁ z := by
    by_cases hmove : P (t, z) = z
    · rw [hmove]
    have hzE : z ∈ E := (hZE (hPZ t z hmove)).1
    obtain ⟨hzL, hsmall⟩ := hPm t z hzE hmove
    obtain ⟨hPzE, hPr, c, hc, hPg⟩ := hPE t z hzE
    have hsmall' : ‖c • g₂ z‖ < ζ ⟨ν.retr z, hzL⟩ := by
      refine lt_of_le_of_lt ?_ hsmall
      rw [norm_smul, Real.norm_of_nonneg hc.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hc.2
    rcases (hhalf _ _ hsmall).2 with hG' | hC'
    · have key (w : M) (hw : w ∈ E) (hwr : ν.retr w = ν.retr z)
          (hwg : ‖g₂ w‖ < cutoffDist OGᶜ (⟨ν.retr z, hzL⟩, 0)) : f₁ w = f₁ (ν.retr z) := by
        have h₁ : Φ ⟨w, hw⟩ = (⟨ν.retr z, hzL⟩, g₂ w) := Prod.ext (Subtype.ext hwr) rfl
        have h₂ : (⟨ν.retr z, hzL⟩, g₂ w) ∈ OG :=
          not_not.mp (hdlt OGᶜ (⟨ν.retr z, hzL⟩, 0) _ (by rw [hdist]; exact hwg))
        obtain ⟨u, hu, huΦ⟩ := h₂
        have huw : u = ⟨w, hw⟩ := hΦ.injective (huΦ.trans h₁.symm)
        have hwG : w ∈ G := by
          subst huw
          exact hu
        rw [hf₁ w (hGν₀ hwG), ← hGr hwG, hwr]
      have h₃ : ‖g₂ (P (t, z))‖ < cutoffDist OGᶜ (⟨ν.retr z, hzL⟩, 0) := by
        rw [hPg]
        refine lt_of_le_of_lt ?_ hG'
        rw [norm_smul, Real.norm_of_nonneg hc.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hc.2
      rw [key _ hPzE hPr h₃, key z hzE rfl hG']
    · have h₁ := hdlt OC (⟨ν.retr z, hzL⟩, 0) (⟨ν.retr z, hzL⟩, g₂ z) (by rw [hdist]; exact hC')
      exact (h₁ ⟨⟨z, hzE⟩, subset_closure hz, rfl⟩).elim
  have hPΩ (t : unitInterval) (z : M) : (z, f₁ (P (t, z))) ∈ Ω'' := by
    by_cases hmove : P (t, z) = z
    · rw [hmove]
      exact hfΩ'' z
    have hzE : z ∈ E := (hZE (hPZ t z hmove)).1
    obtain ⟨hzL, hsmall⟩ := hPm t z hzE hmove
    obtain ⟨hPzE, hPr, c, hc, hPg⟩ := hPE t z hzE
    let x : L := ⟨ν.retr z, hzL⟩
    have h₁ : ‖g₂ z‖ < cutoffDist T₂ᶜ ((x, 0), (x, 0)) := by
      have h₂ : ‖g₂ z‖ < ζ x := hsmall
      dsimp only [ζ] at h₂
      linarith [min_le_right (min (cutoffDist Oᶜ (x, 0))
        (max (cutoffDist OGᶜ (x, 0)) (cutoffDist OC (x, 0)))) (cutoffDist T₂ᶜ ((x, 0), (x, 0))),
        norm_nonneg (g₂ z)]
    have h₃ : (Φ ⟨z, hzE⟩, Φ ⟨P (t, z), hPzE⟩) ∈ T₂ := by
      by_contra h
      have h₄ : min 1 (infEDist ((x, (0 : Fin n → ℝ)), (x, (0 : Fin n → ℝ))) T₂ᶜ) ≤
          edist ((x, (0 : Fin n → ℝ)), (x, (0 : Fin n → ℝ)))
            (Φ ⟨z, hzE⟩, Φ ⟨P (t, z), hPzE⟩) :=
        (min_le_right _ _).trans (infEDist_le_edist_of_mem h)
      have h₅ := ENNReal.toReal_mono (edist_ne_top _ _) h₄
      rw [← dist_edist] at h₅
      have h₆ : dist ((x, (0 : Fin n → ℝ)), (x, (0 : Fin n → ℝ)))
          (Φ ⟨z, hzE⟩, Φ ⟨P (t, z), hPzE⟩) ≤ ‖g₂ z‖ := by
        have h₇ : Φ ⟨z, hzE⟩ = (x, g₂ z) := rfl
        have h₈ : Φ ⟨P (t, z), hPzE⟩ = (x, c • g₂ z) := Prod.ext (Subtype.ext hPr) hPg
        rw [h₇, h₈, Prod.dist_eq, dist_comm (x, (0 : Fin n → ℝ)),
          dist_comm (x, (0 : Fin n → ℝ)), hdist, hdist, norm_smul, Real.norm_of_nonneg hc.1]
        exact max_le le_rfl (mul_le_of_le_one_left (norm_nonneg _) hc.2)
      exact h₁.not_ge (h₅.trans h₆)
    obtain ⟨⟨a, b⟩, hab, h₉⟩ := h₃
    have ha : a = ⟨z, hzE⟩ := hΦ.injective (congrArg Prod.fst h₉)
    have hb : b = ⟨P (t, z), hPzE⟩ := hΦ.injective (congrArg Prod.snd h₉)
    rw [ha, hb] at hab
    exact hab
  let g₁ : C(M, B) := ⟨fun z => f₁ (P (1, z)), f₁.continuous.comp
    (P.continuous.comp (continuous_const.prodMk continuous_id))⟩
  let F₁ : f₁.Homotopy g₁ :=
    { toFun := fun p => f₁ (P p)
      continuous_toFun := f₁.continuous.comp P.continuous
      map_zero_left := fun x => congrArg f₁ (hP0 x)
      map_one_left := fun _ => rfl }
  have hfix : ∀ t : unitInterval, ∀ x ∈ W₁ ∩ (C₁ ∪ Zᶜ), F₁ (t, x) = f₁ x ∧ F₂ (t, x) = f₂ x := by
    refine fun t x hx => ⟨?_, hF₂ t x hx.1⟩
    change f₁ (P (t, x)) = f₁ x
    rcases hx.2 with h | h
    · exact hPfix t x h
    · exact congrArg f₁ (by
        by_contra hne
        exact h (hPZ t x hne))
  have hfixsub : C ∪ Vᶜ ⊆ W₁ ∩ (C₁ ∪ Zᶜ) := by
    intro x hx
    refine ⟨hCW₁ hx, ?_⟩
    rcases hx with hx | hx
    · exact Or.inl (hCC₁ hx)
    by_cases h : x ∈ Z
    · have h₁ : x ∈ closure (C₂ ∪ V₁) := closure_mono (subset_closure.trans (hZE.trans
        inter_subset_right)) h
      rw [closure_union] at h₁
      rcases h₁ with h₁ | h₁
      · exact Or.inl (hC₂C₁ h₁)
      · exact (hx (hV₁V h₁)).elim
    · exact Or.inr h
  let O' : Set M := N ∪ (g₂ ⁻¹' {0})ᶜ
  have hO' : IsOpen O' := hN.union hg0.isOpen_compl
  have hsub : (W ∩ O') ∩ g₂ ⁻¹' {0} ⊆ N := fun x hx =>
    hx.1.2.resolve_right (not_not.mpr hx.2)
  obtain ⟨ν', hν', hr', ht'⟩ := hν.restrict hO' hN hsub
  have hCDW' : C ∪ D ⊆ W ∩ O' := by
    intro x hx
    refine ⟨hCDW hx, ?_⟩
    by_cases h : g₂ x = 0
    · exact Or.inl (hDN ⟨hx, h⟩)
    · exact Or.inr h
  refine ⟨g₁, g₂, F₁, F₂, fun t x => hPΩ t x t, ⟨W₁ ∩ (interior (C₁ ∪ Zᶜ)), hW₁.inter isOpen_interior, ?_,
    fun t x hx => hfix t x ⟨hx.1, interior_subset hx.2⟩⟩, W ∩ O', hCDW', ν', hν', ?_,
    G ∩ ν'.total, hG.inter ν'.isOpen_total, ?_, inter_subset_right,
    inter_subset_left.trans hGν₀, fun x hx => ?_⟩
  · intro x hx
    refine ⟨hCW₁ hx, ?_⟩
    rcases hx with hx | hx
    · exact mem_interior.mpr ⟨C₁, subset_union_left, hC₁, hCC₁ hx⟩
    by_cases h : x ∈ Z
    · have h₁ : x ∈ closure (C₂ ∪ V₁) := closure_mono (subset_closure.trans (hZE.trans
        inter_subset_right)) h
      rw [closure_union] at h₁
      rcases h₁ with h₁ | h₁
      · exact mem_interior.mpr ⟨C₁, subset_union_left, hC₁, hC₂C₁ h₁⟩
      · exact (hx (hV₁V h₁)).elim
    · exact mem_interior.mpr ⟨Zᶜ, subset_union_right, isClosed_closure.isOpen_compl, h⟩
  · intro z hz
    have hzN : z ∈ N := by
      rw [ht'] at hz
      exact hz.2
    have hrz : ν'.retr z ∈ (W ∩ O') ∩ g₂ ⁻¹' {0} := ν'.mapsTo_retr hz
    have hrzN : ν'.retr z ∈ N := hsub hrz
    have hrzL : ν.retr z ∈ L := by
      rw [hr'] at hrz
      exact ⟨hrz.1.1, hrz.2⟩
    change f₁ (P (1, z)) = f₁ (P (1, ν'.retr z))
    rw [hPN z hzN, hPN _ hrzN, hr', hre _ hrzL]
  · intro x hx
    have hxDp : x ∈ Dp := ⟨Or.inl hx.1, hx.2⟩
    exact ⟨hCG hx, ν'.subset_total ⟨hCDW' (Or.inl hx.1), hx.2⟩⟩
  · rw [hr']
    exact hGr hx.1

end Novikov.Transversality
