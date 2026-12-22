module

public import Novikov.SmoothStructure.Handle.EngulfingCharts
public import Novikov.SmoothCobordism.Whitney.AmbientIsotopy

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology Module TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.Engulfing

variable {q : ℕ} {M : Type*} [TopologicalSpace M] {X : Type*} [TopologicalSpace X]
  [ChartedSpace (TotalH q) X] [IsManifold (totalModel q) ∞ X] [T2Space X]
  {p : X ≃ₜ (M × ℝ) × unitInterval}

variable (q p) in
def goodPart : Set X := {z | (p z).1.1 ∈ euclideanPart q M ∧ 0 < ((p z).2 : ℝ)}

omit [IsManifold (totalModel q) ∞ X] [T2Space X] in
theorem Motion.support_mapsTo {H E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace H Y] (F : Motion I Y) {x : Y} (hx : x ∈ F.support) (t : ℝ) :
    F.toFun t x ∈ F.support := by
  by_contra h
  have e := F.toFun_of_notMem t _ h
  have := congrArg (F.invFun t) e
  rw [F.left_inv, F.left_inv] at this
  rw [this] at h
  exact h hx

variable {c : euclideanPart q M × ℝ → FaceChart q p} (hc : ∀ w, topPoint p w ∈ (c w).dom)

omit [IsManifold (totalModel q) ∞ X] in
theorem exists_extension_chart (w0 : euclideanPart q M × ℝ) {ρ : TopSpace q → ℝ}
    {w : TopSpace q} (Φ : DirectionalFlow ρ w) (hρ : HasCompactSupport ρ)
    (hsub : tsupport ρ ⊆ (c w0).base) (T : ℝ) :
    letI := topCharted hc
    ∃ Y : Motion (totalModel q) X, Y.support ⊆ goodPart q p ∧
      ∀ t u, Y.toFun t (topPoint p u)
        = topPoint p (chartLift w0 (fun y => Φ.map y (t * T)) u) := by
  let := topCharted hc
  classical
  set d := c w0 with hd
  set β : ContDiffBump (0 : ℝ) := ⟨d.height / 4, d.height / 2, by
    have := d.height_pos
    positivity, by linarith [d.height_pos]⟩ with hβ
  set G : ℝ → InSpace q → InSpace q := fun s v => (Φ.map v.1 (s * β v.2), v.2) with hG
  have maps : ∀ s, MapsTo (G s) (d.base ×ˢ Ico 0 d.height) (d.base ×ˢ Ico 0 d.height) :=
    fun s v hv => ⟨Φ.map_mem hsub hv.1 _, hv.2⟩
  have comp : ∀ s s' : ℝ, s' + s = 0 → ∀ v, G s (G s' v) = v := by
    intro s s' h v
    refine Prod.ext ?_ rfl
    change Φ.map (Φ.map v.1 (s' * β v.2)) (s * β v.2) = v.1
    rw [Φ.map_add, ← add_mul, h, zero_mul, Φ.zero]
  set f : ℝ → X → X := fun s z => if z ∈ d.dom then d.inc (G s (d.proj z)) else z with hf
  have fmem : ∀ s z, z ∈ d.dom → f s z = d.inc (G s (d.proj z)) := fun s z hz => ite_eq_left hz
  have fnot : ∀ s z, z ∉ d.dom → f s z = z := fun s z hz => ite_eq_right hz
  set K := d.inc '' (tsupport ρ ×ˢ Icc 0 (d.height / 2)) with hK
  have half : d.height / 2 < d.height := half_lt_self d.height_pos
  have subP : tsupport ρ ×ˢ Icc 0 (d.height / 2) ⊆ d.base ×ˢ Ico 0 d.height :=
    fun v hv => ⟨hsub hv.1, hv.2.1, hv.2.2.trans_lt half⟩
  have Kc : IsCompact K := (hρ.prod isCompact_Icc).image_of_continuousOn
    (d.smooth_inc.continuousOn.mono subP)
  have Kd : K ⊆ d.dom := by
    rintro _ ⟨v, hv, rfl⟩
    exact d.mapsTo_inc (subP hv)
  have off : ∀ s z, z ∉ K → f s z = z := by
    intro s z hz
    by_cases h : z ∈ d.dom
    swap
    · exact fnot s z h
    rw [fmem s z h]
    have hv := d.mapsTo_proj h
    have e : G s (d.proj z) = d.proj z := by
      refine Prod.ext ?_ rfl
      change Φ.map (d.proj z).1 (s * β (d.proj z).2) = (d.proj z).1
      by_cases h1 : (d.proj z).1 ∈ tsupport ρ
      · have h2 : d.height / 2 < (d.proj z).2 := by
          by_contra h2
          refine hz ⟨d.proj z, ⟨h1, hv.2.1, not_lt.1 h2⟩, d.inc_proj z h⟩
        have b0 : β (d.proj z).2 = 0 := by
          refine β.zero_of_le_dist ?_
          rw [Real.dist_0_eq_abs, abs_of_nonneg hv.2.1]
          exact h2.le
        rw [b0, mul_zero, Φ.zero]
      · exact Φ.map_of_zero (image_eq_zero_of_notMem_tsupport h1) _
    rw [e, d.inc_proj z h]
  have fcomp : ∀ s s' : ℝ, s' + s = 0 → ∀ z, f s (f s' z) = z := by
    intro s s' h z
    by_cases hz : z ∈ d.dom
    · have m := maps s' (d.mapsTo_proj hz)
      rw [fmem s' z hz, fmem s _ (d.mapsTo_inc m), d.proj_inc _ m, comp s s' h, d.inc_proj z hz]
    · rw [fnot s' z hz, fnot s z hz]
  have smooth : ∀ a : ℝ, ContMDiff (𝓘(ℝ, ℝ).prod (totalModel q)) (totalModel q) ∞
      (uncurry fun t z => f (t * a) z) := by
    intro a x
    by_cases h : x.2 ∈ d.dom
    · have o : IsOpen (univ ×ˢ d.dom : Set (ℝ × X)) := isOpen_univ.prod d.isOpen_dom
      have s1 : ContMDiffOn (𝓘(ℝ, ℝ).prod (totalModel q)) 𝓘(ℝ, InSpace q) ∞
          (fun y : ℝ × X => d.proj y.2) (univ ×ˢ d.dom) :=
        d.smooth_proj.comp contMDiff_snd.contMDiffOn fun y hy => hy.2
      have s2 : ContMDiffOn (𝓘(ℝ, ℝ).prod (totalModel q)) 𝓘(ℝ, ℝ) ∞
          (fun y : ℝ × X => y.1 * a) (univ ×ˢ d.dom) :=
        ((contDiff_id.mul contDiff_const).contMDiff.comp contMDiff_fst).contMDiffOn
      have gs : ContDiff ℝ ∞ fun r : ℝ × InSpace q => G r.1 r.2 := by
        have c1 : ContDiff ℝ ∞ fun r : ℝ × InSpace q => (r.2.1, r.1 * β r.2.2) :=
          (contDiff_fst.comp contDiff_snd).prodMk
            (contDiff_fst.mul (β.contDiff.comp (contDiff_snd.comp contDiff_snd)))
        exact (Φ.smooth.comp c1).prodMk (contDiff_snd.comp contDiff_snd)
      have m : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, InSpace q)) 𝓘(ℝ, InSpace q) ∞
          (fun r : ℝ × InSpace q => G r.1 r.2) := by
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
        exact gs.contMDiff
      have s3 := m.comp_contMDiffOn (s2.prodMk s1)
      have s4 := d.smooth_inc.comp s3 fun y hy => maps _ (d.mapsTo_proj hy.2)
      refine (s4.contMDiffAt (o.mem_nhds ⟨mem_univ _, h⟩)).congr_of_eventuallyEq ?_
      filter_upwards [o.mem_nhds ⟨mem_univ _, h⟩] with y hy
      exact fmem _ _ hy.2
    · have hK' : x.2 ∉ K := fun hk => h (Kd hk)
      have o : IsOpen (univ ×ˢ Kᶜ : Set (ℝ × X)) := isOpen_univ.prod Kc.isClosed.isOpen_compl
      refine (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := totalModel q) (n := ∞) x).congr_of_eventuallyEq ?_
      filter_upwards [o.mem_nhds ⟨mem_univ _, hK'⟩] with y hy
      exact off _ _ hy.2
  have s1 := smooth T
  have s2 := smooth (-T)
  refine ⟨⟨fun t z => f (t * T) z, fun t z => f (t * -T) z, s1, s2,
    fun t z => fcomp _ _ (by ring) z, fun t z => fcomp _ _ (by ring) z, fun z => ?_, K, Kc,
    fun t z hz => off _ _ hz⟩, fun z hz => ⟨(d.face z (Kd hz)).1, (d.face z (Kd hz)).2.1⟩,
    fun t u => ?_⟩
  · by_cases h : z ∈ d.dom
    · have e : G 0 (d.proj z) = d.proj z := by
        refine Prod.ext ?_ rfl
        change Φ.map (d.proj z).1 (0 * β (d.proj z).2) = (d.proj z).1
        rw [zero_mul, Φ.zero]
      rw [zero_mul, fmem _ z h, e, d.inc_proj z h]
    · exact fnot _ z h
  · change f (t * T) (topPoint p u) = _
    by_cases h : topPoint p u ∈ d.dom
    swap
    · have n : u ∉ (chartAt (TopSpace q) w0).source := h
      rw [fnot _ _ h]
      exact congrArg (topPoint p) (ite_eq_right n).symm
    have src : u ∈ (chartAt (TopSpace q) w0).source := h
    have z0 : (d.proj (topPoint p u)).2 = 0 :=
      (d.face _ h).2.2.1 (by rw [apply_topPoint]; rfl)
    have mt : (d.proj (topPoint p u)).1 ∈ d.base := (d.mapsTo_proj h).1
    have b1 : β (0 : ℝ) = 1 := β.one_of_mem_closedBall (mem_closedBall_self β.rIn_pos.le)
    have e : G (t * T) (d.proj (topPoint p u))
        = (Φ.map (d.proj (topPoint p u)).1 (t * T), 0) := by
      refine Prod.ext ?_ z0
      change Φ.map _ (t * T * β (d.proj (topPoint p u)).2) = _
      rw [z0, b1, mul_one]
    have mt' : Φ.map (d.proj (topPoint p u)).1 (t * T) ∈ d.base := Φ.map_mem hsub mt _
    rw [fmem _ _ h, e, chartLift_of_mem src]
    exact (d.topPoint_chart_symm w0 mt').symm

variable (p) in
def Extendable (m : (ℝ → (euclideanPart q M × ℝ) → (euclideanPart q M × ℝ))) : Prop :=
  ∃ Y : Motion (totalModel q) X, Y.support ⊆ goodPart q p ∧
    ∀ t u, Y.toFun t (topPoint p u) = topPoint p (m t u)

omit [IsManifold (totalModel q) ∞ X] in
theorem isMotionClass_extendable :
    letI := topCharted hc
    haveI := topManifold hc
    ∀ [T2Space (euclideanPart q M × ℝ)],
      IsMotionClass (E := TopSpace q) (M := euclideanPart q M × ℝ)
        fun m => Extendable (q := q) p m.toFun := by
  let := topCharted hc
  have := topManifold hc
  intro _
  refine ⟨⟨Motion.refl, empty_subset _, fun _ _ => rfl⟩, ?_, ?_⟩
  · rintro F G ⟨Y, Ys, Ye⟩ ⟨Z, Zs, Ze⟩
    refine ⟨Y.trans Z, union_subset Ys Zs, fun t u => ?_⟩
    change Z.toFun t (Y.toFun t (topPoint p u)) = topPoint p (G.toFun t (F.toFun t u))
    rw [Ye, Ze]
  · intro x0 ρ w Φ hρ hsub T F hF
    obtain ⟨Y, Ys, Ye⟩ := exists_extension_chart hc x0 Φ hρ hsub T
    refine ⟨Y, Ys, fun t u => ?_⟩
    rw [Ye, hF]

theorem exists_inner_extension :
    ∀ n : Motion 𝓘(ℝ, InSpace q) (innerPart q p),
      ∃ Y : Motion (totalModel q) X, Y.support ⊆ innerPart q p ∧
        (∀ t (z : innerPart q p), Y.toFun t z = (n.toFun t z : X)) ∧
        ∀ t z, z ∉ innerPart q p → Y.toFun t z = z := by
  intro n
  classical
  set F0 := innerPart q p with hF0
  set S : Set X := Subtype.val '' n.support with hS
  have Sc : IsCompact S := n.isCompact_support.image continuous_subtype_val
  have SF : S ⊆ F0 := by
    rintro _ ⟨z, -, rfl⟩
    exact z.2
  have key : ∀ g : ℝ → F0 → F0,
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, InSpace q)) 𝓘(ℝ, InSpace q) ∞ (uncurry g) →
      (∀ t z, z ∉ n.support → g t z = z) →
      ContMDiff (𝓘(ℝ, ℝ).prod (totalModel q)) (totalModel q) ∞
        (uncurry fun t z => if h : z ∈ F0 then (g t ⟨z, h⟩ : X) else z) := by
    intro g hg hoff x
    by_cases h : x.2 ∈ F0
    swap
    · have hK : x.2 ∉ S := fun hk => h (SF hk)
      have o : IsOpen (univ ×ˢ Sᶜ : Set (ℝ × X)) := isOpen_univ.prod Sc.isClosed.isOpen_compl
      refine (contMDiff_snd (I := 𝓘(ℝ, ℝ)) (J := totalModel q) (n := ∞) x).congr_of_eventuallyEq ?_
      filter_upwards [o.mem_nhds ⟨mem_univ _, hK⟩] with y hy
      change (if h : y.2 ∈ F0 then (g y.1 ⟨y.2, h⟩ : X) else y.2) = y.2
      split
      · rename_i h'
        rw [hoff y.1 ⟨y.2, h'⟩ fun hn => hy.2 ⟨_, hn, rfl⟩]
      · rfl
    set z0 : F0 := ⟨x.2, h⟩ with hz0
    set a := innerAmbient (q := q) x.2 with ha
    set b := innerChart z0 with hb
    set W : Set X := F0 ∩ a.source with hW
    have Wo : IsOpen W := F0.isOpen.inter a.open_source
    have mt : ∀ z ∈ W, a z ∈ b.target := by
      intro z hz
      refine ⟨a.map_source hz.2, ?_⟩
      rw [mem_preimage, a.left_inv hz.2, Opens.openPartialHomeomorphSubtypeCoe_target]
      exact hz.1
    have val : ∀ z (hz : z ∈ W), b.symm (a z) = ⟨z, hz.1⟩ := by
      intro z hz
      refine Subtype.ext ?_
      rw [innerChart_symm_val z0 (mt z hz)]
      exact a.left_inv hz.2
    have o : IsOpen (univ ×ˢ W : Set (ℝ × X)) := isOpen_univ.prod Wo
    have r1 : ContMDiffOn (totalModel q) 𝓘(ℝ, InSpace q) ∞ (fun z => b.symm (a z)) W := by
      have h1 : ContMDiffOn 𝓘(ℝ, InSpace q) 𝓘(ℝ, InSpace q) ∞ b.symm b.target :=
        contMDiffOn_chart_symm (I := 𝓘(ℝ, InSpace q)) (x := z0)
      exact h1.comp ((smooth_innerAmbient x.2).mono fun z hz => hz.2) mt
    have r2 : ContMDiffOn (𝓘(ℝ, ℝ).prod (totalModel q)) 𝓘(ℝ, InSpace q) ∞
        (fun y : ℝ × X => g y.1 (b.symm (a y.2))) (univ ×ˢ W) :=
      hg.comp_contMDiffOn (contMDiff_fst.contMDiffOn.prodMk
        (r1.comp contMDiff_snd.contMDiffOn fun y hy => hy.2))
    have inc : ContMDiff 𝓘(ℝ, InSpace q) (totalModel q) ∞ (Subtype.val : F0 → X) := by
      intro u
      have src := mem_innerAmbient (q := q) (p := p) u
      have h1 := (smooth_innerAmbient_symm (q := q) (u : X)).contMDiffAt
        ((innerAmbient (u : X)).open_target.mem_nhds ((innerAmbient (u : X)).map_source src))
      have h2 : ContMDiffAt 𝓘(ℝ, InSpace q) 𝓘(ℝ, InSpace q) ∞ (innerChart u) u :=
        (contMDiffOn_chart (I := 𝓘(ℝ, InSpace q)) (x := u)).contMDiffAt
          ((innerChart u).open_source.mem_nhds (mem_chart_source (InSpace q) u))
      refine (h1.comp u h2).congr_of_eventuallyEq ?_
      filter_upwards [(innerChart u).open_source.mem_nhds (mem_chart_source (InSpace q) u)]
        with v hv
      exact ((innerAmbient (u : X)).left_inv hv.2).symm
    have r3 := inc.comp_contMDiffOn r2
    refine (r3.contMDiffAt (o.mem_nhds ⟨mem_univ _, h, mem_innerAmbient z0⟩)).congr_of_eventuallyEq
      ?_
    filter_upwards [o.mem_nhds ⟨mem_univ _, h, mem_innerAmbient z0⟩] with y hy
    change (if h : y.2 ∈ F0 then (g y.1 ⟨y.2, h⟩ : X) else y.2)
      = (g y.1 (b.symm (a y.2)) : X)
    rw [dite_eq_left (show y.2 ∈ F0 from hy.2.1), val y.2 hy.2]
  have s1 := key n.toFun n.smooth_toFun n.toFun_of_notMem
  have s2 := key n.invFun n.smooth_invFun n.symm.toFun_of_notMem
  have comp : ∀ (g g' : F0 → F0), (∀ z, g (g' z) = z) → ∀ z : X,
      (if h : (if h : z ∈ F0 then (g' ⟨z, h⟩ : X) else z) ∈ F0 then
        (g ⟨_, h⟩ : X) else (if h : z ∈ F0 then (g' ⟨z, h⟩ : X) else z)) = z := by
    intro g g' hgg z
    by_cases h : z ∈ F0
    · have e : (if h : z ∈ F0 then (g' ⟨z, h⟩ : X) else z) = g' ⟨z, h⟩ := dite_eq_left h
      simp only [e]
      rw [dite_eq_left (g' ⟨z, h⟩).2]
      exact congrArg Subtype.val (hgg ⟨z, h⟩)
    · have e : (if h : z ∈ F0 then (g' ⟨z, h⟩ : X) else z) = z := dite_eq_right h
      simp only [e]
      exact dite_eq_right h
  refine ⟨⟨fun t z => if h : z ∈ F0 then (n.toFun t ⟨z, h⟩ : X) else z,
    fun t z => if h : z ∈ F0 then (n.invFun t ⟨z, h⟩ : X) else z, s1, s2,
    fun t z => comp _ _ (n.left_inv t) z, fun t z => comp _ _ (n.right_inv t) z, fun z => ?_,
    S, Sc, fun t z hz => ?_⟩, SF, fun t z => dite_eq_left z.2, fun t z hz => dite_eq_right hz⟩
  · split
    · rw [n.toFun_zero]
    · rfl
  · split
    · rename_i h'
      rw [n.toFun_of_notMem t ⟨z, h'⟩ fun hn => hz ⟨_, hn, rfl⟩]
    · rfl

omit [ChartedSpace (TotalH q) X] [IsManifold (totalModel q) ∞ X] [T2Space X] in
theorem _root_.Novikov.Engulfing.Exhaustion.shift {Y : Type*} [MetricSpace Y] {W : Set Y}
    {K O : ℕ → Set Y} (E : Exhaustion W K O) (j : ℕ) :
    Exhaustion W (fun k => K (k + j)) fun k => O (k + j) where
  closed k := E.closed _
  isOpen k := E.isOpen _
  sub k := E.sub _
  next k := by
    rw [Nat.add_right_comm k 1 j]
    exact E.next _
  inside k := E.inside _
  cover := E.cover.trans (iUnion_subset fun k =>
    subset_iUnion_of_subset k (E.mono (Nat.le_add_right k j)))
  sink k := E.sink _

theorem exists_motion_engulfing_total [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (ManifoldHalfSpace q) M] (hq : 4 ≤ q)
    (hcorner : CornerFree (show 0 < q by omega) p) (U V : Set X) (a b : ℝ)
    (hUa : ∀ z, (p z).1.2 < a → z ∈ U) (hVb : ∀ z, b < (p z).1.2 → z ∈ V) (N : Set X)
    (hN : IsOpen N)
    (hCN : ∀ z, (p z).1.1 ∈ (manifoldModel q).boundary M ∨ ((p z).2 : ℝ) = 0 → z ∈ N)
    (c0 : ℝ) (hc0 : b < c0) (hNU : ∀ z ∈ N, (p z).1.2 < c0 → z ∈ U) :
    ∃ Y : Motion (totalModel q) X, Y.support ⊆ goodPart q p ∧ Y.homeomorph '' U ∪ V = univ := by
  classical
  have q0 : 0 < q := by omega
  let : MetricSpace M := metrizableSpaceMetric M
  set O := euclideanPart q M with hO
  set a' := min a b with ha'
  set c' := (b + c0) / 2 with hc'
  have a'b : a' ≤ b := min_le_right _ _
  have bc' : b < c' := by simp only [hc']; linarith
  have c'c : c' < c0 := by simp only [hc']; linarith
  set C' : Set (M × unitInterval) := (O : Set M)ᶜ ×ˢ univ ∪ univ ×ˢ {0} with hC'
  have C'c : IsCompact C' :=
    ((O.isOpen.isClosed_compl.isCompact).prod isCompact_univ).union
      (isCompact_univ.prod isCompact_singleton)
  have memC' : ∀ y : M × unitInterval, y ∈ C' ↔ y.1 ∉ O ∨ y.2 = 0 := fun y => by
    simp [hC']
  set d : M × unitInterval → ℝ := fun y => infDist y C' with hd
  have dc : Continuous d := continuous_infDist_pt _
  have notO : ∀ x, x ∉ O → x ∈ (manifoldModel q).boundary M := fun x hx => by
    by_contra h
    exact hx ((mem_euclideanPart_iff x).2 h)
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ > (0 : ℝ), ∀ z : X, d ((p z).1.1, (p z).2) < δ →
      (p z).1.2 ∈ Icc (a' - 1) c0 → z ∈ N := by
    rcases C'.eq_empty_or_nonempty with he | hne
    · refine ⟨1, one_pos, fun z _ _ => hCN z ?_⟩
      have h0 : ((p z).1.1, (0 : unitInterval)) ∈ C' := (memC' _).2 (Or.inr rfl)
      rw [he] at h0
      exact h0.elim
    set f : (M × unitInterval) × ℝ → X := fun y => p.symm ((y.1.1, y.2), y.1.2) with hf
    have fc : Continuous f := p.symm.continuous.comp
      (((continuous_fst.comp continuous_fst).prodMk continuous_snd).prodMk
        (continuous_snd.comp continuous_fst))
    set Kc := C' ×ˢ Icc (a' - 1) c0 with hKc
    have KN : Kc ⊆ f ⁻¹' N := by
      rintro ⟨y, r⟩ ⟨hy, -⟩
      refine hCN _ ?_
      have e : p (f (y, r)) = ((y.1, r), y.2) := p.apply_symm_apply _
      rw [e]
      rcases (memC' y).1 hy with h | h
      · exact Or.inl (notO _ h)
      · exact Or.inr (by rw [h]; rfl)
    obtain ⟨δ, δ0, h⟩ := (C'c.prod isCompact_Icc).exists_thickening_subset_open
      (hN.preimage fc) KN
    refine ⟨δ, δ0, fun z hz hr => ?_⟩
    obtain ⟨y, hy, hdy⟩ := (infDist_lt_iff hne).1 hz
    have m : (((p z).1.1, (p z).2), (p z).1.2) ∈ thickening δ Kc := by
      refine mem_thickening_iff.2 ⟨(y, (p z).1.2), ⟨hy, hr⟩, ?_⟩
      rw [Prod.dist_eq]
      exact max_lt hdy (by rw [dist_self]; exact δ0)
    have e : f (((p z).1.1, (p z).2), (p z).1.2) = z := p.symm_apply_apply z
    exact e ▸ h m
  set τ : M × unitInterval → ℝ := fun y => a' + (c' - a') * max 0 (min 1 (2 - 2 * d y / δ))
    with hτ
  have τc : Continuous τ := continuous_const.add (continuous_const.mul (continuous_const.max
    (continuous_const.min (continuous_const.sub ((continuous_const.mul dc).div_const δ)))))
  have a'c' : a' ≤ c' := a'b.trans bc'.le
  have τge : ∀ y, a' ≤ τ y := fun y => by
    have := mul_nonneg (sub_nonneg.2 a'c') (le_max_left 0 (min 1 (2 - 2 * d y / δ)))
    simp only [hτ]
    linarith
  have τle : ∀ y, τ y ≤ c' := fun y => by
    have h1 : max 0 (min 1 (2 - 2 * d y / δ)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have := mul_le_mul_of_nonneg_left h1 (sub_nonneg.2 a'c')
    simp only [hτ]
    linarith
  have τnear : ∀ y, d y ≤ δ / 2 → τ y = c' := fun y hy => by
    have h1 : 1 ≤ 2 - 2 * d y / δ := by
      have : 2 * d y / δ ≤ 1 := (div_le_one δ0).2 (by linarith)
      linarith
    simp only [hτ]
    rw [min_eq_left h1, max_eq_right zero_le_one]
    ring
  have τfar : ∀ y, δ ≤ d y → τ y = a' := fun y hy => by
    have h1 : 2 - 2 * d y / δ ≤ 0 := by
      have : 2 ≤ 2 * d y / δ := (le_div_iff₀ δ0).2 (by linarith)
      linarith
    simp only [hτ]
    rw [max_eq_left ((min_le_right _ _).trans h1), mul_zero, add_zero]
  have d0 : ∀ y ∈ C', d y = 0 := fun y hy => infDist_zero_of_mem hy
  set ε := (c' - b) / 4 with hε
  have ε0 : 0 < ε := by simp only [hε]; linarith
  have U0U : ∀ z : X, (p z).1.2 < τ ((p z).1.1, (p z).2) → z ∈ U := by
    intro z hz
    by_cases h : (p z).1.2 < a
    · exact hUa z h
    push Not at h
    have ha'a : a' ≤ a := min_le_left _ _
    have hd' : d ((p z).1.1, (p z).2) < δ := by
      by_contra hn
      rw [τfar _ (not_lt.1 hn)] at hz
      linarith
    have r1 : (p z).1.2 < c0 := hz.trans_le ((τle _).trans c'c.le)
    exact hNU z (hδ z hd' ⟨by linarith, r1.le⟩) r1
  have dtop : ∀ x : M, 0 < d (x, 1) → x ∈ O := fun x hx => by
    by_contra h
    rw [d0 _ ((memC' _).2 (Or.inl h))] at hx
    exact lt_irrefl _ hx
  have N1f : finrank ℝ (TopSpace q) = q + 1 := finrank_topSpace q
  have c1ex : ∀ w : O × ℝ, ∃ c : FaceChart q p, topPoint p w ∈ c.dom := fun w => by
    refine exists_faceChart q0 p hcorner _ ?_ ?_
    · rw [apply_topPoint]
      exact w.1.2
    · rw [apply_topPoint]
      rfl
  choose ch hch using c1ex
  let := topCharted hch
  have := topManifold hch
  have : SecondCountableTopology (O × ℝ) := inferInstance
  let : MetricSpace (O × ℝ) := metrizableSpaceMetric (O × ℝ)
  have class1 := isMotionClass_extendable hch
  set α : O → ℝ := fun x => τ ((x : M), 1) with hα
  have αc : Continuous α := τc.comp (continuous_subtype_val.prodMk continuous_const)
  have Y1a := exhaustion_below (M := O × ℝ) (Homeomorph.refl (O × ℝ)) αc ε0
  have Y1b := exhaustion_below (M := O × ℝ)
    ((Homeomorph.refl O).prodCongr (Homeomorph.neg ℝ)) (continuous_const (y := -b)) ε0
  set R1 : Set (O × ℝ) := {u | δ / 4 ≤ d ((u.1 : M), 1) ∧ u.2 ∈ Icc (a' - 1 - ε) (b + 1 + ε)}
    with hR1
  have R1c : IsCompact R1 := by
    have h : IsInducing (Prod.map (Subtype.val : O → M) (id : ℝ → ℝ)) :=
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.id).isInducing
    rw [h.isCompact_iff]
    set R' : Set (M × ℝ) := {y | δ / 4 ≤ d (y.1, 1)} ∩ univ ×ˢ Icc (a' - 1 - ε) (b + 1 + ε)
      with hR'
    have R'c : IsCompact R' := (isCompact_univ.prod isCompact_Icc).inter_left
      (isClosed_le continuous_const (dc.comp (continuous_fst.prodMk continuous_const)))
    have e : Prod.map (Subtype.val : O → M) (id : ℝ → ℝ) '' R1 = R' := by
      ext y
      constructor
      · rintro ⟨u, hu, rfl⟩
        exact ⟨hu.1, mem_univ _, hu.2⟩
      · rintro ⟨h1, -, h2⟩
        have h1' : δ / 4 ≤ d (y.1, 1) := h1
        have hy : y.1 ∈ O := dtop _ (lt_of_lt_of_le (by positivity) h1')
        exact ⟨(⟨y.1, hy⟩, y.2), ⟨h1, h2⟩, rfl⟩
    rw [e]
    exact R'c
  have cov1 : (interior R1)ᶜ ⊆
      {u : O × ℝ | u.2 ≤ α u.1 - ε / ((0 : ℕ) + 1)} ∪
      {u : O × ℝ | -u.2 ≤ -b - ε / ((0 : ℕ) + 1)} := by
    intro u hu
    by_contra hn
    rw [mem_union, not_or] at hn
    obtain ⟨n1, n2⟩ := hn
    have e0 : ε / ((0 : ℕ) + 1) = ε := by simp
    rw [mem_ofPred_eq, e0, not_le] at n1 n2
    have r2 : u.2 < b + ε := by linarith
    have αlt : α u.1 < c' := by
      have : α u.1 < b + 2 * ε := by linarith
      have e : b + 2 * ε < c' := by simp only [hε]; linarith
      exact this.trans e
    have dbig : δ / 2 < d ((u.1 : M), 1) := by
      by_contra h
      exact αlt.ne (τnear _ (not_lt.1 h))
    have αa : a' ≤ α u.1 := τge _
    set Ω : Set (O × ℝ) := {u | δ / 4 < d ((u.1 : M), 1)} ∩
      Prod.snd ⁻¹' Ioo (a' - 1 - ε) (b + 1 + ε) with hΩ
    have Ωo : IsOpen Ω := (isOpen_lt continuous_const (dc.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const))).inter
      (isOpen_Ioo.preimage continuous_snd)
    have ΩR : Ω ⊆ R1 := fun v hv => ⟨hv.1.le, Ioo_subset_Icc_self hv.2⟩
    refine hu (interior_maximal ΩR Ωo ⟨?_, ?_, ?_⟩)
    · exact lt_trans (by linarith) dbig
    · linarith
    · linarith
  obtain ⟨g1, g2, g1m, g2m, hg⟩ := exists_motions_engulfing (E := TopSpace q) (M := O × ℝ)
    class1 (by omega) Y1a Y1b R1c cov1
  set m := g1.trans g2.symm with hm
  obtain ⟨Z1, Z1s, Z1e⟩ := g1m
  obtain ⟨Z2, Z2s, Z2e⟩ := g2m
  set H1 := Z1.trans Z2.symm with hH1
  have Z2e' : ∀ t u, Z2.invFun t (topPoint p u) = topPoint p (g2.invFun t u) := by
    intro t u
    have h := Z2e t (g2.invFun t u)
    rw [g2.right_inv] at h
    rw [← h, Z2.left_inv]
  have H1e : ∀ t u, H1.toFun t (topPoint p u) = topPoint p (m.toFun t u) := by
    intro t u
    change Z2.invFun t (Z1.toFun t (topPoint p u)) = topPoint p (g2.invFun t (g1.toFun t u))
    rw [Z1e, Z2e']
  have H1s : H1.support ⊆ goodPart q p := union_subset Z1s Z2s
  have top : ∀ u : O × ℝ, (topPoint p u : X) ∈
      H1.homeomorph '' {z | (p z).1.2 < τ ((p z).1.1, (p z).2)} ∪ {z | b < (p z).1.2} := by
    intro u
    have mU : u ∈ m.homeomorph '' {u : O × ℝ | u.2 < α u.1} ∨ b < u.2 := by
      have hu : g2.homeomorph u ∈ g1.homeomorph '' {u : O × ℝ | u.2 < α u.1} ∪
          g2.homeomorph '' {u : O × ℝ | -u.2 < -b} := by
        have : g2.homeomorph u ∈ (univ : Set (O × ℝ)) := mem_univ _
        rw [← hg] at this
        exact this
      rcases hu with ⟨v, hv, e⟩ | ⟨v, hv, e⟩
      · refine Or.inl ⟨v, hv, ?_⟩
        change g2.homeomorph.symm (g1.homeomorph v) = u
        rw [e, Homeomorph.symm_apply_apply]
      · have : v = u := g2.homeomorph.injective e
        subst this
        exact Or.inr (neg_lt_neg_iff.1 hv)
    rcases mU with ⟨v, hv, e⟩ | h
    · left
      refine ⟨topPoint p v, ?_, ?_⟩
      · change (p (topPoint p v)).1.2 < τ ((p (topPoint p v)).1.1, (p (topPoint p v)).2)
        rw [apply_topPoint]
        exact hv
      · change H1.toFun 1 (topPoint p v) = topPoint p u
        rw [H1e]
        exact congrArg (topPoint p) e
    · right
      change b < (p (topPoint p u)).1.2
      rw [apply_topPoint]
      exact h
  set F0 := innerPart q p with hF0
  have H1pres : ∀ (Y : Motion (totalModel q) X), Y.support ⊆ goodPart q p →
      (∀ t (u : O × ℝ), ∃ u' : O × ℝ, Y.invFun t (topPoint p u) = topPoint p u') →
      ∀ z ∈ F0, Y.homeomorph z ∈ F0 := by
    intro Y Ys Yt z hz
    by_cases h : z ∈ Y.support
    swap
    · rwa [Y.apply_of_notMem h]
    have h' : Y.homeomorph z ∈ Y.support := Y.support_mapsTo h 1
    obtain ⟨gx, gt⟩ := Ys h'
    refine ⟨gx, gt, lt_of_le_of_ne (p _).2.2.2 fun e => ?_⟩
    have e1 := eq_topPoint p (Y.homeomorph z) gx e
    obtain ⟨u', hu'⟩ := Yt 1 (⟨_, gx⟩, (p (Y.homeomorph z)).1.2)
    rw [e1] at hu'
    have e2 : z = topPoint p u' := by
      rw [← hu']
      exact (Y.left_inv 1 z).symm
    have := hz.2.2
    rw [e2, apply_topPoint] at this
    exact lt_irrefl (1 : ℝ) this
  have t1 : ∀ t (u : O × ℝ), ∃ u' : O × ℝ, H1.invFun t (topPoint p u) = topPoint p u' := by
    intro t u
    refine ⟨m.invFun t u, ?_⟩
    have h := H1e t (m.invFun t u)
    rw [m.right_inv] at h
    rw [← h, H1.left_inv]
  have fwd := H1pres H1 H1s t1
  have bwd := H1pres H1.symm H1s fun t u => ⟨m.toFun t u, H1e t u⟩
  have F0iff : ∀ z, z ∈ F0 ↔ H1.homeomorph z ∈ F0 := fun z => by
    refine ⟨fwd z, fun h => ?_⟩
    have := bwd _ h
    have e : H1.symm.homeomorph (H1.homeomorph z) = z := H1.left_inv 1 z
    rwa [e] at this
  set hF : F0 ≃ₜ F0 := H1.homeomorph.subtype F0iff with hhF
  have : LocallyCompactSpace X := p.isOpenEmbedding.locallyCompactSpace
  have : SecondCountableTopology X := p.secondCountableTopology
  have : MetrizableSpace X := p.isEmbedding.metrizableSpace
  let : MetricSpace F0 := metrizableSpaceMetric F0
  have : LocallyCompactSpace F0 := F0.isOpen.locallyCompactSpace
  set Q := O × Ioo (0 : ℝ) 1 with hQ
  have half : ∀ s : Ioo (0 : ℝ) 1, (s : ℝ) ∈ Icc (0 : ℝ) 1 := fun s => Ioo_subset_Icc_self s.2
  set e2 : F0 ≃ₜ Q × ℝ :=
    { toFun := fun z => ((⟨(p z.1).1.1, z.2.1⟩, ⟨((p z.1).2 : ℝ), z.2.2⟩), (p z.1).1.2)
      invFun := fun y => ⟨p.symm ((((y.1.1 : O) : M), y.2), ⟨(y.1.2 : ℝ), half y.1.2⟩), by
        change (p (p.symm _)).1.1 ∈ O ∧ ((p (p.symm _)).2 : ℝ) ∈ Ioo (0 : ℝ) 1
        rw [p.apply_symm_apply]
        exact ⟨y.1.1.2, y.1.2.2⟩⟩
      left_inv := fun z => Subtype.ext (p.symm_apply_apply z.1)
      right_inv := fun y => by
        have e : p (p.symm ((((y.1.1 : O) : M), y.2), ⟨(y.1.2 : ℝ), half y.1.2⟩))
            = ((((y.1.1 : O) : M), y.2), ⟨(y.1.2 : ℝ), half y.1.2⟩) := p.apply_symm_apply _
        refine Prod.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)) ?_
        · exact congrArg (fun w => w.1.1) e
        · exact congrArg (fun w => (w.2 : ℝ)) e
        · exact congrArg (fun w => w.1.2) e
      continuous_toFun := by
        have c : Continuous fun z : F0 => p z.1 := p.continuous.comp continuous_subtype_val
        exact (((continuous_fst.comp (continuous_fst.comp c)).subtype_mk _).prodMk
          ((continuous_subtype_val.comp (continuous_snd.comp c)).subtype_mk _)).prodMk
          (continuous_snd.comp (continuous_fst.comp c))
      continuous_invFun := by
        refine Continuous.subtype_mk (p.symm.continuous.comp (Continuous.prodMk (Continuous.prodMk
          (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)) continuous_snd) ?_)) _
        exact (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).subtype_mk _ }
    with he2
  set β : Q → ℝ := fun y => τ (((y.1 : O) : M), ⟨(y.2 : ℝ), half y.2⟩) with hβ
  have βc : Continuous β := τc.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
  have Xa := (exhaustion_below (M := F0) e2 βc ε0).conj hF
  have Xb := exhaustion_below (M := F0)
    (e2.trans ((Homeomorph.refl Q).prodCongr (Homeomorph.neg ℝ))) (continuous_const (y := -b)) ε0
  set A : ℕ → Set X := fun k => {z | (p z).1.2 < τ ((p z).1.1, (p z).2) - ε / (k + 2)} with hA
  set B : ℕ → Set X := fun k => {z | b + ε / (k + 2) < (p z).1.2} with hB
  set Gk : ℕ → Set X := fun k => H1.homeomorph '' A k ∪ B k with hGk
  have rc : Continuous fun z : X => (p z).1.2 :=
    continuous_snd.comp (continuous_fst.comp p.continuous)
  have yc : Continuous fun z : X => ((p z).1.1, (p z).2) :=
    (continuous_fst.comp (continuous_fst.comp p.continuous)).prodMk
      (continuous_snd.comp p.continuous)
  have Go : ∀ k, IsOpen (Gk k) := fun k => (H1.homeomorph.isOpenMap _
    (isOpen_lt rc ((τc.comp yc).sub continuous_const))).union (isOpen_lt continuous_const rc)
  have εk : ∀ i j : ℕ, i ≤ j → ε / (j + 2) ≤ ε / (i + 2) := fun i j h =>
    div_le_div_of_nonneg_left ε0.le (by positivity) (by exact_mod_cast Nat.add_le_add_right h 2)
  have εpos : ∀ k : ℕ, 0 < ε / (k + 2) := fun k => div_pos ε0 (by positivity)
  have Amono : Monotone A := fun i j h z hz => by
    have h1 : (p z).1.2 < τ ((p z).1.1, (p z).2) - ε / (i + 2) := hz
    have := εk i j h
    change (p z).1.2 < τ ((p z).1.1, (p z).2) - ε / (j + 2)
    linarith
  have Bmono : Monotone B := fun i j h z hz => by
    have h1 : b + ε / (i + 2) < (p z).1.2 := hz
    have := εk i j h
    change b + ε / (j + 2) < (p z).1.2
    linarith
  have Gmono : Monotone Gk := fun i j h =>
    union_subset_union (image_mono (Amono h)) (Bmono h)
  have lim : Tendsto (fun k : ℕ => ε / (k + 2)) atTop (𝓝 0) := by
    have h1 := (tendsto_add_atTop_iff_nat 2).2 (tendsto_const_div_atTop_nhds_zero_nat ε)
    simpa using h1
  have Acov : ∀ z : X, (p z).1.2 < τ ((p z).1.1, (p z).2) → ∃ k, z ∈ A k := by
    intro z hz
    obtain ⟨k, hk⟩ := (lim.eventually_lt_const (sub_pos.2 hz)).exists
    refine ⟨k, ?_⟩
    change (p z).1.2 < τ ((p z).1.1, (p z).2) - ε / (k + 2)
    linarith
  have Bcov : ∀ z : X, b < (p z).1.2 → ∃ k, z ∈ B k := by
    intro z hz
    obtain ⟨k, hk⟩ := (lim.eventually_lt_const (sub_pos.2 hz)).exists
    refine ⟨k, ?_⟩
    change b + ε / (k + 2) < (p z).1.2
    linarith
  set Rc : Set X := {z | δ / 2 ≤ d ((p z).1.1, (p z).2) ∧ (p z).1.2 ∈ Icc (a' - ε) (b + ε)}
    with hRc
  have Rcc : IsCompact Rc := by
    have h : IsCompact ((univ ×ˢ Icc (a' - ε) (b + ε)) ×ˢ univ :
        Set ((M × ℝ) × unitInterval)) :=
      (isCompact_univ.prod isCompact_Icc).prod isCompact_univ
    refine (p.isCompact_preimage.2 h).of_isClosed_subset ?_ fun z hz =>
      ⟨⟨mem_univ _, hz.2⟩, mem_univ _⟩
    exact (isClosed_le continuous_const (dc.comp yc)).inter (isClosed_Icc.preimage rc)
  set Z0 := H1.support ∪ Rc with hZ0
  have Z0c : IsCompact Z0 := H1.isCompact_support.union Rcc
  have outside : Z0ᶜ ⊆ Gk 0 := by
    intro z hz
    rw [mem_compl_iff, hZ0, mem_union, not_or] at hz
    obtain ⟨z1, z2⟩ := hz
    have fixz : H1.homeomorph z = z := H1.apply_of_notMem z1
    have e2' : ε / ((0 : ℕ) + 2) = ε / 2 := by simp
    have inA : (p z).1.2 < τ ((p z).1.1, (p z).2) - ε / 2 → z ∈ Gk 0 := fun h => by
      refine Or.inl ⟨z, ?_, fixz⟩
      change (p z).1.2 < τ ((p z).1.1, (p z).2) - ε / ((0 : ℕ) + 2)
      rw [e2']
      exact h
    have inB : b + ε / 2 < (p z).1.2 → z ∈ Gk 0 := fun h => by
      refine Or.inr ?_
      change b + ε / ((0 : ℕ) + 2) < (p z).1.2
      rw [e2']
      exact h
    have c4 : c' = b + 4 * ε := by simp only [hε]; ring
    by_cases hd2 : δ / 2 ≤ d ((p z).1.1, (p z).2)
    · have : (p z).1.2 ∉ Icc (a' - ε) (b + ε) := fun h => z2 ⟨hd2, h⟩
      rw [mem_Icc, not_and_or, not_le, not_le] at this
      rcases this with h | h
      · have := τge ((p z).1.1, (p z).2)
        exact inA (by linarith)
      · exact inB (by linarith)
    · have τc' := τnear _ (not_le.1 hd2).le
      by_cases h : (p z).1.2 < b + 3 * ε
      · exact inA (by rw [τc', c4]; linarith)
      · exact inB (by linarith)
  have topG : ∀ z ∈ Z0, z ∉ F0 → ∃ k, z ∈ Gk k := by
    intro z hz hzF
    have both : z ∈ H1.homeomorph '' {z | (p z).1.2 < τ ((p z).1.1, (p z).2)} ∪
        {z | b < (p z).1.2} := by
      have good : (p z).1.1 ∈ O ∧ 0 < ((p z).2 : ℝ) := by
        rcases hz with h | h
        · exact H1s h
        have hd2 : δ / 2 ≤ d ((p z).1.1, (p z).2) := h.1
        have pos : 0 < d ((p z).1.1, (p z).2) := lt_of_lt_of_le (by positivity) hd2
        refine ⟨?_, lt_of_le_of_ne (p z).2.2.1 fun e => ?_⟩
        · by_contra hn
          rw [d0 _ ((memC' _).2 (Or.inl hn))] at pos
          exact lt_irrefl _ pos
        · rw [d0 _ ((memC' _).2 (Or.inr (Subtype.ext e.symm)))] at pos
          exact lt_irrefl _ pos
      have t : ((p z).2 : ℝ) = 1 := by
        by_contra hn
        exact hzF ⟨good.1, good.2, lt_of_le_of_ne (p z).2.2.2 hn⟩
      have := top (⟨_, good.1⟩, (p z).1.2)
      rwa [eq_topPoint p z good.1 t] at this
    rcases both with ⟨w, hw, e⟩ | h
    · obtain ⟨k, hk⟩ := Acov w hw
      exact ⟨k, Or.inl ⟨w, hk, e⟩⟩
    · obtain ⟨k, hk⟩ := Bcov z h
      exact ⟨k, Or.inr hk⟩
  have diffc : IsCompact (Z0 \ (F0 : Set X)) := Z0c.diff F0.isOpen
  obtain ⟨k, hk⟩ := diffc.elim_directed_cover Gk Go
    (fun z hz => mem_iUnion.2 (topG z hz.1 hz.2))
    (fun i j => ⟨max i j, Gmono (le_max_left _ _), Gmono (le_max_right _ _)⟩)
  have ZZ0 : (Gk k)ᶜ ⊆ Z0 := fun z hz => by
    by_contra h
    exact hz (Gmono (Nat.zero_le k) (outside h))
  have Zc : IsCompact (Gk k)ᶜ := Z0c.of_isClosed_subset (Go k).isClosed_compl ZZ0
  have ZF : (Gk k)ᶜ ⊆ F0 := fun z hz => by
    by_contra h
    exact hz (hk ⟨ZZ0 hz, h⟩)
  have Zc' : IsCompact (Subtype.val ⁻¹' (Gk k)ᶜ : Set F0) := by
    have e : Subtype.val '' (Subtype.val ⁻¹' (Gk k)ᶜ : Set F0) = (Gk k)ᶜ :=
      Subset.antisymm (image_preimage_subset _ _) fun z hz => ⟨⟨z, ZF hz⟩, hz, rfl⟩
    refine Subtype.isCompact_iff.2 ?_
    convert Zc using 1
  obtain ⟨R, Rcpt, hR⟩ := exists_compact_superset Zc'
  have W1 := Xa.shift (k + 1)
  have W2 := Xb.shift (k + 1)
  have cov2 : (interior R)ᶜ ⊆
      hF '' {z : F0 | (e2 z).2 ≤ β (e2 z).1 - ε / ((0 + (k + 1) : ℕ) + 1)} ∪
      {z : F0 | -(e2 z).2 ≤ -b - ε / ((0 + (k + 1) : ℕ) + 1)} := by
    intro z hz
    have zG : (z : X) ∈ Gk k := by
      by_contra h
      exact hz (hR h)
    have ek : ((0 + (k + 1) : ℕ) : ℝ) + 1 = k + 2 := by push_cast; ring
    rw [ek]
    rcases zG with ⟨w, hw, e⟩ | h
    · have wF : w ∈ F0 := (F0iff w).2 (e ▸ z.2)
      refine Or.inl ⟨⟨w, wF⟩, ?_, Subtype.ext e⟩
      have hw' : (p w).1.2 < τ ((p w).1.1, (p w).2) - ε / (k + 2) := hw
      exact le_of_lt hw'
    · have h' : b + ε / (k + 2) < (p z.1).1.2 := h
      refine Or.inr ?_
      change -(p z.1).1.2 ≤ -b - ε / (k + 2)
      linarith
  obtain ⟨k1, k2, -, -, hk12⟩ := exists_motions_engulfing (E := InSpace q) (M := F0)
    (𝔐 := fun _ => True) ⟨trivial, fun _ _ _ _ => trivial, fun _ _ _ _ _ _ _ _ _ => trivial⟩
    (by rw [finrank_inSpace]; omega) W1 W2 Rcpt cov2
  set n := k1.trans k2.symm with hn
  obtain ⟨H2, H2s, H2in, H2out⟩ := exists_inner_extension (q := q) (p := p) n
  refine ⟨H1.trans H2, union_subset H1s (H2s.trans fun z hz => ⟨hz.1, hz.2.1⟩),
    eq_univ_of_forall fun z => ?_⟩
  rw [Motion.image_trans]
  have U0sub : {z : X | (p z).1.2 < τ ((p z).1.1, (p z).2)} ⊆ U := fun z hz => U0U z hz
  have V0sub : {z : X | b < (p z).1.2} ⊆ V := fun z hz => hVb z hz
  by_cases hzF : z ∈ F0
  · set z' : F0 := ⟨z, hzF⟩ with hz'
    have hu : k2.homeomorph z' ∈ k1.homeomorph '' (hF '' {z : F0 | (e2 z).2 < β (e2 z).1}) ∪
        k2.homeomorph '' {z : F0 | -(e2 z).2 < -b} := by
      have : k2.homeomorph z' ∈ (univ : Set F0) := mem_univ _
      rw [← hk12] at this
      exact this
    rcases hu with ⟨v, ⟨w, hw, ev⟩, e⟩ | ⟨v, hv, e⟩
    · left
      have hw' : (p w.1).1.2 < τ ((p w.1).1.1, (p w.1).2) := hw
      refine ⟨H1.homeomorph w.1, ⟨w.1, U0sub hw', rfl⟩, ?_⟩
      have e3 : n.homeomorph (hF w) = z' := by
        change k2.homeomorph.symm (k1.homeomorph (hF w)) = z'
        rw [ev, e, Homeomorph.symm_apply_apply]
      change H2.toFun 1 ((hF w : F0) : X) = z
      rw [H2in]
      exact congrArg Subtype.val e3
    · right
      have : v = z' := k2.homeomorph.injective e
      subst this
      have hv' : -(p z).1.2 < -b := hv
      exact V0sub (neg_lt_neg_iff.1 hv')
  have H2z : H2.homeomorph z = z := H2out 1 z hzF
  have base : z ∈ H1.homeomorph '' {z | (p z).1.2 < τ ((p z).1.1, (p z).2)} ∪
      {z | b < (p z).1.2} := by
    by_cases hg' : (p z).1.1 ∈ O ∧ 0 < ((p z).2 : ℝ)
    · have t : ((p z).2 : ℝ) = 1 := by
        by_contra hn'
        exact hzF ⟨hg'.1, hg'.2, lt_of_le_of_ne (p z).2.2.2 hn'⟩
      have := top (⟨_, hg'.1⟩, (p z).1.2)
      rwa [eq_topPoint p z hg'.1 t] at this
    have zC : ((p z).1.1, (p z).2) ∈ C' := by
      refine (memC' _).2 ?_
      by_cases h : (p z).1.1 ∈ O
      · refine Or.inr (Subtype.ext ?_)
        exact le_antisymm (not_lt.1 fun h0 => hg' ⟨h, h0⟩) (p z).2.2.1
      · exact Or.inl h
    have τz : τ ((p z).1.1, (p z).2) = c' := τnear _ (by rw [d0 _ zC]; positivity)
    by_cases h : (p z).1.2 < c'
    · refine Or.inl ⟨z, ?_, H1.apply_of_notMem fun hs => hg' (H1s hs)⟩
      change (p z).1.2 < τ ((p z).1.1, (p z).2)
      rwa [τz]
    · exact Or.inr (bc'.trans_le (not_lt.1 h))
  rcases base with ⟨w, hw, e⟩ | h
  · exact Or.inl ⟨H1.homeomorph w, ⟨w, U0sub hw, rfl⟩, by rw [e, H2z]⟩
  · exact Or.inr (V0sub h)

end Novikov.Engulfing

namespace Novikov

open DiffStructure Engulfing

theorem exists_engulfing_isotopy {q : ℕ} (hq : 4 ≤ q) {M : Type*} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [CompactSpace M]
    [ChartedSpace (ManifoldHalfSpace q) M] [IsManifold (manifoldModel q) ∞ M]
    (σ : DiffStructure ((manifoldModel q).prod 𝓘(ℝ, ℝ)) (M × ℝ))
    (Γ : (ofChartedSpace ((manifoldModel q).prod 𝓘(ℝ, ℝ)) (M × ℝ)).Concordance σ)
    {U V : Set ((M × ℝ) × unitInterval)} {a b : ℝ}
    (hUa : {z | z.1.2 < a} ⊆ U) (hVb : {z | b < z.1.2} ⊆ V)
    (hC : ∃ N, IsOpen N ∧
      ((manifoldModel q).boundary M ×ˢ univ) ×ˢ univ ∪ univ ×ˢ {0} ⊆ N ∧
      ∃ c, b < c ∧ {z | z ∈ N ∧ z.1.2 < c} ⊆ U) :
    ∃ h : Isotopy ((M × ℝ) × unitInterval) ((M × ℝ) × unitInterval),
      h.slice 0 = Homeomorph.refl _ ∧ h.IsSmooth Γ.total Γ.total ∧ IsCompact h.support ∧
      h.IsRel (((manifoldModel q).boundary M ×ˢ univ) ×ˢ univ ∪ univ ×ˢ {0}) ∧
      h.slice 1 '' U ∪ V = univ := by
  obtain ⟨N, hN, hCN, c, hbc, hNU⟩ := hC
  have q0 : 0 < q := by omega
  let σ0 := ofChartedSpace ((manifoldModel q).prod 𝓘(ℝ, ℝ)) (M × ℝ)
  let cs : ChartedSpace (TotalH q) ((M × ℝ) × unitInterval) := Γ.total.chartedSpace
  have : IsManifold (totalModel q) ∞ ((M × ℝ) × unitInterval) := Γ.total.isManifold
  have corner : CornerFree (X := (M × ℝ) × unitInterval) q0 (Homeomorph.refl _) := by
    intro z hz e he hze ⟨h1, h2⟩
    have hb : z.1 ∈ σ0.boundary := by
      have e1 : (e z).1.1.1 (zeroIndex q0) = 0 := h1
      have e2' : (e z).2.1 0 = 0 := h2
      have f1 : ((manifoldModel q).prod 𝓘(ℝ, ℝ)) (e z).1 ∈
          frontier (range ((manifoldModel q).prod 𝓘(ℝ, ℝ))) := by
        rw [((manifoldModel q).prod 𝓘(ℝ, ℝ)).isClosed_range.frontier_eq]
        refine ⟨mem_range_self _, fun h => ?_⟩
        have r : range ((manifoldModel q).prod 𝓘(ℝ, ℝ)) = range (manifoldModel q) ×ˢ univ := by
          have c : ⇑((manifoldModel q).prod 𝓘(ℝ, ℝ)) = Prod.map (manifoldModel q) id := rfl
          rw [c, range_prodMap, range_id]
        rw [r, interior_prod_eq, interior_univ] at h
        have h' := (mem_interior_range_manifoldModel q0 _).1 h.1
        change 0 < (e z).1.1.1 (zeroIndex q0) at h'
        rw [e1] at h'
        exact lt_irrefl _ h'
      have f2 : (𝓡∂ 1) (e z).2 ∈ frontier (range (𝓡∂ 1)) := by
        rw [(𝓡∂ 1).isClosed_range.frontier_eq]
        refine ⟨mem_range_self _, fun h => ?_⟩
        rw [range_modelWithCornersEuclideanHalfSpace, interior_halfSpace] at h
        have h' : (0 : ℝ) < (e z).2.1 0 := h
        rw [e2'] at h'
        exact lt_irrefl _ h'
      exact ((Γ.corners e he z hze).1 ⟨f1, f2⟩).1
    let := σ0.chartedSpace
    have := σ0.isManifold
    have hz' : z.1.1 ∈ euclideanPart q M := hz
    obtain ⟨g, hg⟩ := hz'
    set ch := chartAt (ModelProd (ManifoldHalfSpace q) ℝ) z.1 with hch
    have i := extend_mem_interior ((manifoldModel q).prod 𝓘(ℝ, ℝ)) ch
      (g.prod (OpenPartialHomeomorph.refl ℝ))
      rfl (z := z.1) ⟨hg, mem_univ _⟩ (mem_chart_source _ _)
    have f : ch.extend ((manifoldModel q).prod 𝓘(ℝ, ℝ)) z.1 ∈
        frontier (range ((manifoldModel q).prod 𝓘(ℝ, ℝ))) := hb
    rw [((manifoldModel q).prod 𝓘(ℝ, ℝ)).isClosed_range.frontier_eq] at f
    exact f.2 i
  obtain ⟨Y, Ys, Yc⟩ := exists_motion_engulfing_total (X := (M × ℝ) × unitInterval)
    (p := Homeomorph.refl _) hq corner U V a b (fun z hz => hUa hz) (fun z hz => hVb hz) N hN
    (fun z hz => hCN (by
      rcases hz with h | h
      · exact Or.inl ⟨⟨h, mem_univ _⟩, mem_univ _⟩
      · exact Or.inr ⟨mem_univ _, Subtype.ext h⟩)) c hbc (fun z hz h => hNU ⟨hz, h⟩)
  obtain ⟨F, Fs, F0, Fc, -, Frel, F1⟩ := Isotopy.exists_of_inverse
    (I := totalModel q) (V := (M × ℝ) × unitInterval) (Φ := Y.toFun) (Ψ := Y.invFun)
    Y.smooth_toFun Y.smooth_invFun Y.left_inv Y.right_inv Y.toFun_zero Y.isCompact_support
    Y.toFun_of_notMem
  have same : ofChartedSpace (totalModel q) ((M × ℝ) × unitInterval) = Γ.total := by
    refine DiffStructure.eq_of_forall_mem_common _ _ fun x => ?_
    exact ⟨chartAt (TotalH q) x, IsManifold.chart_mem_maximalAtlas x,
      (Γ.total.cover x).choose_spec.1, mem_chart_source _ x⟩
  rw [same] at Fs
  refine ⟨F, F0, Fs, Fc, Frel _ (Set.disjoint_left.2 fun z hz hs => ?_), ?_⟩
  · obtain ⟨gx, gt⟩ := Ys hs
    have gx' : z.1.1 ∈ euclideanPart q M := gx
    have gt' : (0 : ℝ) < (z.2 : ℝ) := gt
    rcases hz with h | h
    · exact (mem_euclideanPart_iff _).1 gx' h.1.1
    · have : z.2 = 0 := h.2
      rw [this] at gt'
      exact lt_irrefl (0 : ℝ) gt'
  · have e : ⇑(F.slice 1) = Y.homeomorph := funext F1
    rw [e]
    exact Yc

end Novikov
