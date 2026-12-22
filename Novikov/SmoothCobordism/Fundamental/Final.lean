module

public import Novikov.SmoothCobordism.Fundamental.Vanish
public import Novikov.SmoothCobordism.Slide.Orbit
public import Novikov.SmoothCobordism.HandleHomology.Level

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.Slide

universe u

open Novikov.Fibering HandleHomology Whitney Inverse RelativeCobordism
  RelativeCobordism.MorseFunction RelativeCobordism.MorseFunction.GradientLikeField Rearrange

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

theorem exists_level_push {g : c.MorseFunction} (η : g.GradientLikeField) {t : ℝ}
    (hreg : ∀ z ∈ g.criticalPoints, g z ≠ t) {X : Type*} [TopologicalSpace X] (P : C(X, c.total))
    (hdom : ∀ w, g (P w) ≤ t → P w ∈ levelDomain η t) :
    ∃ H : C(I × X, c.total), (∀ w, H (0, w) = P w) ∧
      (∀ u w, ∃ a : ℝ, 0 ≤ a ∧ H (u, w) = flow η a (P w)) ∧
      (∀ u w, g (P w) ≤ t → g (H (u, w)) ≤ t) ∧
      (∀ w, t ≤ g (H (1, w))) ∧ (∀ w, g (P w) ≤ t → g (H (1, w)) = t) ∧
      ∀ u w, t ≤ g (P w) → H (u, w) = P w := by
  set τ : X → ℝ := fun w => if t ≤ g (P w) then 0 else levelTime η t (P w) with hτ
  have hτc : Continuous τ := by
    refine continuous_if_le continuous_const (g.contMDiff.continuous.comp P.continuous)
      continuousOn_const ?_ fun w hw => ?_
    · exact (continuousOn_levelTime hreg).comp P.continuous.continuousOn fun w hw => hdom w hw
    · have h := hdom w hw.symm.le
      exact (levelTime_eq hreg h.1 (by rw [flow_zero]; exact hw.symm)).symm
  have hτv : ∀ w, ¬t ≤ g (P w) → g (flow η (τ w) (P w)) = t := by
    intro w h
    have e : τ w = levelTime η t (P w) := ite_eq_right h
    rw [e]
    exact apply_levelPush (hdom w (not_le.1 h).le)
  have hτ0 : ∀ w, 0 ≤ τ w := by
    intro w
    by_cases h : t ≤ g (P w)
    · exact (ite_eq_left h).ge
    by_contra hn
    have h1 := monotone_value_flow η (P w) (not_le.1 hn).le
    simp only [flow_zero] at h1
    rw [hτv w h] at h1
    exact h h1
  refine ⟨⟨fun z => flow η ((z.1 : ℝ) * τ z.2) (P z.2),
    (continuous_flow η).comp (((continuous_subtype_val.comp continuous_fst).mul
      (hτc.comp continuous_snd)).prodMk (P.continuous.comp continuous_snd))⟩, fun w => ?_,
    fun u w => ⟨_, mul_nonneg u.2.1 (hτ0 w), rfl⟩, fun u w hw => ?_, fun w => ?_,
    fun w hw => ?_, fun u w hw => ?_⟩
  · change flow η (((0 : I) : ℝ) * τ w) (P w) = P w
    rw [Set.Icc.coe_zero, zero_mul, flow_zero]
  · change g (flow η ((u : ℝ) * τ w) (P w)) ≤ t
    refine (monotone_value_flow η (P w) (mul_le_of_le_one_left (hτ0 w) u.2.2)).trans ?_
    by_cases h : t ≤ g (P w)
    · have e : τ w = 0 := ite_eq_left h
      simp only [e, flow_zero]
      exact hw
    · exact (hτv w h).le
  · change t ≤ g (flow η (((1 : I) : ℝ) * τ w) (P w))
    rw [Set.Icc.coe_one, one_mul]
    by_cases h : t ≤ g (P w)
    · have e : τ w = 0 := ite_eq_left h
      rw [e, flow_zero]
      exact h
    · exact (hτv w h).ge
  · change g (flow η (((1 : I) : ℝ) * τ w) (P w)) = t
    rw [Set.Icc.coe_one, one_mul]
    by_cases h : t ≤ g (P w)
    · have e : τ w = 0 := ite_eq_left h
      rw [e, flow_zero]
      exact le_antisymm hw h
    · exact hτv w h
  · change flow η ((u : ℝ) * τ w) (P w) = P w
    have e : τ w = 0 := ite_eq_left hw
    rw [e, mul_zero, flow_zero]

theorem exists_disc_homotopy {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    (G P : C(Disc n, X)) (hG : Injective G) (hP : ∀ w, P w ∈ range G)
    (hS : ∀ w ∈ discSphere n, P w = G w) :
    ∃ H : C(I × Disc n, X), (∀ w, H (0, w) = P w) ∧ (∀ w, H (1, w) = G w) ∧
      ∀ u, ∀ w ∈ discSphere n, H (u, w) = G w := by
  set emb := (G.continuous.isClosedEmbedding hG).isEmbedding.toHomeomorph with hemb
  set h : C(Disc n, Disc n) := ⟨fun w => emb.symm ⟨P w, hP w⟩,
    emb.symm.continuous.comp (P.continuous.subtype_mk _)⟩ with hh
  have hGh : ∀ w, G (h w) = P w := fun w =>
    congrArg Subtype.val (emb.apply_symm_apply ⟨P w, hP w⟩)
  have hconv : ∀ (u : I) (w : Disc n), (1 - (u : ℝ)) • (h w).1 + (u : ℝ) • w.1 ∈
      closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := fun u w =>
    convex_closedBall _ _ (h w).2 w.2 (sub_nonneg.2 u.2.2) u.2.1 (by ring)
  refine ⟨G.comp ⟨fun z => ⟨_, hconv z.1 z.2⟩, Continuous.subtype_mk
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp (h.continuous.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_subtype_val.comp continuous_snd))) _⟩, fun w => ?_, fun w => ?_,
    fun u w hw => ?_⟩
  · change G ⟨_, hconv 0 w⟩ = P w
    rw [← hGh]
    refine congrArg G (Subtype.ext ?_)
    change (1 - ((0 : I) : ℝ)) • (h w).1 + ((0 : I) : ℝ) • w.1 = (h w).1
    rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
  · change G ⟨_, hconv 1 w⟩ = G w
    refine congrArg G (Subtype.ext ?_)
    change (1 - ((1 : I) : ℝ)) • (h w).1 + ((1 : I) : ℝ) • w.1 = w.1
    rw [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add]
  · have e : h w = w := hG ((hGh w).trans (hS w hw))
    change G ⟨_, hconv u w⟩ = G w
    refine congrArg G (Subtype.ext ?_)
    change (1 - (u : ℝ)) • (h w).1 + (u : ℝ) • w.1 = w.1
    rw [e, ← add_smul, sub_add_cancel, one_smul]

theorem mem_leftHandSet_of_eqOn_above {g : c.MorseFunction} {ζ η : g.GradientLikeField} {t : ℝ}
    (h : ∀ y, t ≤ g y → ζ.toFun y = η.toFun y) {p y : c.total} (hy : t ≤ g y)
    (hm : y ∈ ζ.leftHandSet p) : y ∈ η.leftHandSet p := by
  obtain ⟨γ, h0, hγ, hlim⟩ := hm
  refine ⟨γ, h0, fun u hu => ?_, hlim⟩
  have hmono := ζ.monotoneOn_comp_integralCurve (convex_Ici 0) hγ
  have h2 : g (γ 0) ≤ g (γ u) := hmono self_mem_Ici hu hu
  rw [h0] at h2
  rw [← h _ (hy.trans h2)]
  exact hγ u hu

theorem coverAct_one {x : c.total} (A : Set c.total) (n : ℕ)
    (e : Relative.Homology ℤ (coverProj c x ⁻¹' A) n) : coverAct A n 1 e = e := by
  have h : coverDeck (x := x) 1 = ContinuousMap.id (PathCover x) :=
    ContinuousMap.ext fun a => one_smul _ a
  exact (LinearMap.congr_fun (relative_congr h (mapsTo_coverDeck A 1) (by
    rw [← h]
    exact mapsTo_coverDeck A 1) n) e).trans (LinearMap.congr_fun (relative_self _ n) e)

theorem coverCombination_single_one {x : c.total} (A : Set c.total) (n : ℕ) {ι : Type*}
    [Fintype ι] [DecidableEq ι] (i : ι)
    (e : ι → Relative.Homology ℤ (coverProj c x ⁻¹' A) n) :
    coverCombination A n (Pi.single i 1) e = e i := by
  change ∑ j, coverTerm A n ((Pi.single i 1 : ι → MonoidAlgebra ℤ _) j) (e j) = e i
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, MonoidAlgebra.one_def, coverTerm_single, one_smul, coverAct_one]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj]
    change (MonoidAlgebra.coeff (0 : MonoidAlgebra ℤ (FundamentalGroup c.total x))).sum _ = 0
    rw [MonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem tripleIn_eq_of_core {x : c.total} {E : Type u} [TopologicalSpace E] (P : C(E, c.total)) {A L Le T : Set c.total}
    (hALe : A ⊆ Le) (hLeT : Le ⊆ T) (hAT : A ⊆ T) (h : C(PathCover x, E))
    (hh : ∀ a, P (h a) = coverProj c x a)
    (hm' : MapsTo (fun a => (⟨h a, mem_univ _⟩ : P ⁻¹' (univ : Set c.total)))
      (coverProj c x ⁻¹' A) (sublevelPair P A univ)) {l : ℕ} (n : ℕ)
    (hvan : Subsingleton (Relative.Homology ℤ (sublevelPair P A T) n))
    (F3 : C(Disc l, P ⁻¹' L)) (hF3 : MapsTo F3 (discSphere l) (sublevelPair P Le L))
    (Fe : C(Disc l, PathCover x))
    (hFe : MapsTo Fe (discSphere l) (coverProj c x ⁻¹' T)) (hFF : ∀ w, (F3 w).1 = h (Fe w))
    (κ : Relative.Homology ℤ (discSphere l) n)
    (b0 : Relative.Homology ℤ (sublevelPair P A L) n)
    (hb0 : (tripleOut P (Y := L) hALe).homologyMap n b0 =
      (Relative.inducedMap ℤ (discSphere l) (sublevelPair P Le L) F3 hF3).homologyMap n κ)
    (z : Relative.Homology ℤ (coverProj c x ⁻¹' A) n) (ε : ℤˣ)
    (hz : (Relative.inducedMap ℤ (coverProj c x ⁻¹' A) (coverProj c x ⁻¹' T)
        (ContinuousMap.id (PathCover x)) (fun _ ha => hAT ha)).homologyMap n z =
      (ε : ℤ) • (Relative.inducedMap ℤ (discSphere l) (coverProj c x ⁻¹' T) Fe hFe).homologyMap
        n κ) :
    (tripleIn P (A := A) (subset_univ L)).homologyMap n ((ε : ℤ) • b0) =
      (Relative.inducedMap ℤ _ _ (⟨fun a => ⟨h a, mem_univ _⟩, h.continuous.subtype_mk _⟩ :
        C(PathCover x, P ⁻¹' (univ : Set c.total))) hm').homologyMap n z := by
  have hinj := injective_tripleOut P (Y := univ) hAT (subset_univ T) hvan
  refine hinj ?_
  set hu : C(PathCover x, P ⁻¹' (univ : Set c.total)) :=
    ⟨fun a => ⟨h a, mem_univ _⟩, h.continuous.subtype_mk _⟩ with hhu
  have hum : MapsTo hu (coverProj c x ⁻¹' T) (sublevelPair P T univ) := fun a ha => by
    change P (h a) ∈ T
    rw [hh]
    exact ha
  have hR : (tripleOut P (Y := univ) hAT).homologyMap n
      ((Relative.inducedMap ℤ _ _ hu hm').homologyMap n z) =
      (ε : ℤ) • (Relative.inducedMap ℤ _ _ hu hum).homologyMap n
        ((Relative.inducedMap ℤ (discSphere l) (coverProj c x ⁻¹' T) Fe hFe).homologyMap n κ) := by
    have hm2 : MapsTo hu (coverProj c x ⁻¹' A) (sublevelPair P T univ) := fun a ha =>
      mapsTo_enlarge P hAT (hm' ha)
    have a1 : (tripleOut P (Y := univ) hAT).homologyMap n
        ((Relative.inducedMap ℤ _ _ hu hm').homologyMap n z) =
        (Relative.inducedMap ℤ _ _ hu hm2).homologyMap n z :=
      relative_apply_comp hu (ContinuousMap.id _) hu (ContinuousMap.ext fun _ => rfl) hm'
        (mapsTo_enlarge P hAT) hm2 n z
    have a2 : (Relative.inducedMap ℤ _ _ hu hum).homologyMap n
        ((Relative.inducedMap ℤ (coverProj c x ⁻¹' A) (coverProj c x ⁻¹' T) (ContinuousMap.id (PathCover x))
          (fun _ ha => hAT ha)).homologyMap n z) =
        (Relative.inducedMap ℤ _ _ hu hm2).homologyMap n z :=
      relative_apply_comp (ContinuousMap.id _) hu hu (ContinuousMap.ext fun _ => rfl)
        (fun _ ha => hAT ha) hum hm2 n z
    rw [a1, ← a2, hz, map_zsmul]
  have hL : (tripleOut P (Y := univ) hAT).homologyMap n
      ((tripleIn P (A := A) (subset_univ L)).homologyMap n b0) =
      (Relative.inducedMap ℤ _ _ hu hum).homologyMap n
        ((Relative.inducedMap ℤ (discSphere l) (coverProj c x ⁻¹' T) Fe hFe).homologyMap n κ) := by
    set st := stepMap P (subset_univ L) with hst
    have hst1 : MapsTo st (sublevelPair P Le L) (sublevelPair P T univ) := fun a ha => hLeT ha
    have hst0 : MapsTo st (sublevelPair P A L) (sublevelPair P T univ) := fun a ha => hAT ha
    have a1 : (tripleOut P (Y := univ) hAT).homologyMap n
        ((tripleIn P (A := A) (subset_univ L)).homologyMap n b0) =
        (Relative.inducedMap ℤ _ _ st hst0).homologyMap n b0 :=
      relative_apply_comp st (ContinuousMap.id _) st (ContinuousMap.ext fun _ => rfl)
        (mapsTo_stepMap P _) (mapsTo_enlarge P hAT) hst0 n b0
    have a2 : (Relative.inducedMap ℤ _ _ st hst1).homologyMap n
        ((tripleOut P (Y := L) hALe).homologyMap n b0) =
        (Relative.inducedMap ℤ _ _ st hst0).homologyMap n b0 :=
      relative_apply_comp (ContinuousMap.id _) st st (ContinuousMap.ext fun _ => rfl)
        (mapsTo_enlarge P hALe) hst1 hst0 n b0
    rw [a1, ← a2, hb0]
    have hstF : MapsTo (st.comp F3) (discSphere l) (sublevelPair P T univ) := hst1.comp hF3
    refine (relative_apply_comp F3 st (st.comp F3) rfl hF3 hst1 hstF n κ).trans ?_
    exact (relative_apply_comp Fe hu (st.comp F3)
      (ContinuousMap.ext fun w => Subtype.ext (hFF w).symm) hFe hum hstF n κ).symm
  rw [map_zsmul, map_zsmul, hL, hR]

theorem exists_level_disc [ConnectedSpace c.total] {f : c.MorseFunction}
    {ζ : f.GradientLikeField} {q s α β : ℕ} {x : c.total} (hζ : ζ.IsNice)
    (hlow : ∀ l < q + 2, ζ.criticalOfIndex l = ∅) (m : Marking ζ q s α β x)
    (hm : m.value = niceLevel k (q + 3)) (i : Fin α) (F : C(Disc (q + 3), PathCover x))
    (hF : m.IsCoreMap i F) {t : ℝ} (hvt : m.value < t) (htv : t < niceValue k (q + 3)) :
    ∃ (St : HandleSphere (q + 3) → c.total) (Gt : C(Disc (q + 3), c.total))
      (Ft : C(Disc (q + 3), PathCover x)), Continuous St ∧ Injective St ∧ (∀ y, f (St y) = t) ∧
      (∀ y, St y ∈ ζ.leftHandSet (m.high i)) ∧
      (∀ y, f y = t → y ∈ ζ.leftHandSet (m.high i) → y ∈ range St) ∧
      (∀ y, Gt (sphereIncl _ y) = St y) ∧
      (∀ w, Gt w ∈ ζ.leftHandSet (m.high i) ∧ t ≤ f (Gt w)) ∧ Injective Gt ∧
      (∀ y ∈ ζ.leftHandSet (m.high i), t ≤ f y → y ∈ range Gt) ∧
      (∀ w, coverProj c x (Ft w) = Gt w) ∧
      ∃ (hFt : MapsTo F (discSphere (q + 3)) (coverProj c x ⁻¹' {y | f y ≤ t}))
        (hFm : MapsTo Ft (discSphere (q + 3)) (coverProj c x ⁻¹' {y | f y ≤ t})),
        (Relative.inducedMap ℤ (discSphere (q + 3)) (coverProj c x ⁻¹' {y | f y ≤ t}) F
          hFt).homologyMap (q + 3) = (Relative.inducedMap ℤ (discSphere (q + 3))
            (coverProj c x ⁻¹' {y | f y ≤ t}) Ft hFm).homologyMap (q + 3) := by
  classical
  have hdim := m.dim_eq
  have := stronglyLocallyContractibleSpace_total c
  have : PathConnectedSpace c.total := RelativeCobordism.pathConnectedSpace_total
  have : SimplyConnectedSpace (HandleSphere (q + 3)) :=
    simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)
  have hcov : IsCoveringMap (coverProj c x) :=
    (isQuotientCoveringMap_pathCover (x₀ := x)).isCoveringMap
  set Q := m.high i with hQdef
  have hQm : Q ∈ ζ.criticalOfIndex (q + 3) := m.range_high ▸ mem_range_self i
  have hQ : Q ∈ f.criticalPoints := hQm.1
  have hfQ : f Q = niceValue k (q + 3) := hζ _ _ hQm
  have hv0 := m.value_pos
  have hQI := Rearrange.mem_Ioo_of_mem_criticalPoints hQ
  have htQ : t < f Q := hfQ.symm ▸ htv
  have hregt : ∀ y ∈ f.criticalPoints, f y ≠ t := by
    intro y hy h
    rw [hζ.value_eq hy] at h
    have h1 : niceLevel k (q + 3) < niceValue k (ζ.index y hy) := by
      rw [h, ← hm]
      exact hvt
    have h2 : niceValue k (ζ.index y hy) < niceValue k (q + 3) := h ▸ htv
    have h3 : ζ.index y hy < q + 3 := niceValue_strictMono.lt_iff_lt.1 h2
    exact lt_irrefl _ (h1.trans ((niceValue_lt_niceLevel _).trans_le
      (niceLevel_strictMono.monotone (by omega))))
  have hbelow : ∀ y ∈ f.criticalPoints, Rearrange.Link ζ y Q → f y < m.value := by
    intro y hy h
    have h1 := value_lt_of_link ζ h
    rw [hfQ, hζ.value_eq hy] at h1
    have h2 : ζ.index y hy < q + 3 := niceValue_strictMono.lt_iff_lt.1 h1
    have h3 : ¬ ζ.index y hy < q + 2 := fun h' =>
      (hlow _ h').le (show y ∈ ζ.criticalOfIndex (ζ.index y hy) from ⟨hy, rfl⟩)
    have h4 : ζ.index y hy = q + 2 := by omega
    rw [hm, hζ.value_eq hy, h4]
    exact niceValue_lt_niceLevel (q + 2)
  set p := coverProj c x with hpdef
  have hsph : ∀ y : HandleSphere (q + 3), p (F (sphereIncl _ y)) = m.level.incl (m.sphere i y) :=
    fun y => by
      rw [hF.1 y (PathConnectedSpace.somePath m.spherePoint y)]
      rfl
  have hSv : ∀ y, f (m.level.incl (m.sphere i y)) = m.value := fun y =>
    (show m.level.incl _ ∈ f.toFun ⁻¹' {m.value} from m.level.range_eq ▸ mem_range_self _)
  set P0 : C(Disc (q + 3), c.total) := ⟨fun w => p (F w), p.continuous.comp F.continuous⟩
    with hP0
  have hP0l : ∀ w, P0 w ∈ ζ.leftHandSet Q := fun w => (hF.2 w).1
  have hP0v : ∀ w, m.value ≤ f (P0 w) := fun w => (hF.2 w).2
  have hP0I : ∀ w, f (P0 w) ∈ Ioo (0 : ℝ) 1 := fun w => ⟨hv0.trans_le (hP0v w),
    (apply_le_of_mem_leftHandSet' ζ (hP0l w)).trans_lt hQI.2⟩
  have hup : ∀ y, y ∈ ζ.leftHandSet Q → f y ∈ Ioo (0 : ℝ) 1 → f y ≤ t → y ∈ levelDomain ζ t := by
    intro y hy hyI hyt
    have htop := (Rearrange.mem_leftHandSet_iff ζ hyI hQ).1 hy
    have h1 := (f.contMDiff.continuous.tendsto Q).comp htop
    obtain ⟨u, hu, hu0⟩ := ((h1.eventually (lt_mem_nhds htQ)).and
      (eventually_ge_atTop (0 : ℝ))).exists
    obtain ⟨u', -, hu'⟩ := intermediate_value_Icc hu0
      (f.contMDiff.continuous.comp (continuous_flow_time ζ y)).continuousOn
      (show t ∈ Icc (f (flow ζ 0 y)) (f (flow ζ u y)) from
        ⟨by rw [flow_zero]; exact hyt, le_of_lt hu⟩)
    exact ⟨hyI, u', hu'⟩
  obtain ⟨H1, H10, H1f, H1le, H1ge, H1eq, -⟩ :=
    exists_level_push ζ hregt P0 fun w hw => hup _ (hP0l w) (hP0I w) hw
  have hSiS : ∀ w ∈ discSphere (q + 3), f (P0 w) ≤ t := fun w hw => by
    have e : w = sphereIncl (q + 3) ⟨w.1, mem_sphere_zero_iff_norm.2 hw⟩ := rfl
    change f (p (F w)) ≤ t
    rw [e, hsph, hSv]
    exact hvt.le
  have hFt : MapsTo F (discSphere (q + 3)) (p ⁻¹' {y | f y ≤ t}) := fun w hw => hSiS w hw
  obtain ⟨F1, hF1p, hF1m, hF1⟩ := exists_lift_homotopy p hcov F H1 H10
    (B := {y | f y ≤ t}) (fun u w hw => H1le u w (hSiS w hw)) hFt
  set St : HandleSphere (q + 3) → c.total := fun y =>
    levelPush ζ t (m.level.incl (m.sphere i y)) with hSt
  have hSl : ∀ y, m.level.incl (m.sphere i y) ∈ ζ.leftHandSet Q := fun y =>
    (m.range_sphere i ▸ mem_range_self y :
      m.sphere i y ∈ m.level.incl ⁻¹' ζ.leftHandSet (m.high i))
  have hSI : ∀ y, f (m.level.incl (m.sphere i y)) ∈ Ioo (0 : ℝ) 1 := fun y => by
    rw [hSv]
    exact ⟨hv0, m.value_lt_one⟩
  have hSd : ∀ y, m.level.incl (m.sphere i y) ∈ levelDomain ζ t := fun y =>
    hup _ (hSl y) (hSI y) (by rw [hSv]; exact hvt.le)
  have hStv : ∀ y, f (St y) = t := fun y => apply_levelPush (hSd y)
  have hStl : ∀ y, St y ∈ ζ.leftHandSet Q := fun y =>
    (flow_mem_leftHandSet_iff (ξ := ζ) (hSI y) hQ _).2 (hSl y)
  have hStc : Continuous St := (continuousOn_levelPush hregt).comp_continuous
    (m.continuous_incl_sphere i) hSd
  have hSn : ∀ y, m.level.incl (m.sphere i y) ∉ f.criticalPoints := fun y =>
    notMem_criticalPoints_of_mem_levelDomain hregt (hSd y)
  have hSti : Injective St := by
    intro y y' h
    have h1 : m.level.incl (m.sphere i y') = flow ζ (-levelTime ζ t (m.level.incl (m.sphere i y')) +
        levelTime ζ t (m.level.incl (m.sphere i y))) (m.level.incl (m.sphere i y)) := by
      have h2 : flow ζ (levelTime ζ t (m.level.incl (m.sphere i y)))
          (m.level.incl (m.sphere i y)) = flow ζ (levelTime ζ t (m.level.incl (m.sphere i y')))
          (m.level.incl (m.sphere i y')) := h
      rw [← flow_flow, h2, flow_flow, neg_add_cancel, flow_zero]
    have h3 : -levelTime ζ t (m.level.incl (m.sphere i y')) +
        levelTime ζ t (m.level.incl (m.sphere i y)) = 0 := by
      refine (strictMono_value_flow ζ (hSI y) (hSn y)).injective ?_
      rw [← h1, flow_zero, hSv, hSv]
    rw [h3, flow_zero] at h1
    exact ((m.isSmoothEmbedding_sphere i).isEmbedding.injective
      (m.level.isSmoothEmbedding.isEmbedding.injective h1)).symm
  have hStr : ∀ y, f y = t → y ∈ ζ.leftHandSet Q → y ∈ range St := by
    intro y hy hyl
    have hyI : f y ∈ Ioo (0 : ℝ) 1 := by
      rw [hy]
      exact ⟨hv0.trans hvt, htQ.trans hQI.2⟩
    have hyn : y ∉ f.criticalPoints := fun h => hregt y h hy
    have hback : ∃ u ≤ (0 : ℝ), f (flow ζ u y) ≤ m.value := by
      rcases Rearrange.tendsto_criticalPoint_or_tendsto_zero ζ hyI with ⟨w, hw, hl⟩ | hl
      · have hwy : f w < f y := Rearrange.value_lt_of_tendsto_atBot hyI hyn hl
        have hwQ : w ≠ Q := fun h => by
          rw [h, hy] at hwy
          linarith
        have htop := (Rearrange.mem_leftHandSet_iff ζ hyI hQ).1 hyl
        have h1 := hbelow w hw ⟨hw, hQ, hwQ, y, hyI, hl, htop⟩
        have h2 := (f.contMDiff.continuous.tendsto w).comp hl
        obtain ⟨u, hu, hu0⟩ := ((h2.eventually (gt_mem_nhds h1)).and
          (eventually_le_atBot (0 : ℝ))).exists
        exact ⟨u, hu0, le_of_lt hu⟩
      · obtain ⟨u, hu, hu0⟩ := ((hl.eventually (gt_mem_nhds hv0)).and
          (eventually_le_atBot (0 : ℝ))).exists
        exact ⟨u, hu0, le_of_lt hu⟩
    obtain ⟨u, hu0, hu⟩ := hback
    obtain ⟨u', hu', hu'v⟩ := intermediate_value_Icc hu0
      (f.contMDiff.continuous.comp (continuous_flow_time ζ y)).continuousOn
      (show m.value ∈ Icc (f (flow ζ u y)) (f (flow ζ 0 y)) from
        ⟨hu, by rw [flow_zero, hy]; exact hvt.le⟩)
    change f (flow ζ u' y) = m.value at hu'v
    obtain ⟨o, ho⟩ : flow ζ u' y ∈ range m.level.incl := by
      rw [m.level.range_eq]
      exact hu'v
    obtain ⟨y1, hy1⟩ : o ∈ range (m.sphere i) := by
      rw [m.range_sphere]
      change m.level.incl o ∈ ζ.leftHandSet Q
      rw [ho]
      exact (flow_mem_leftHandSet_iff (ξ := ζ) hyI hQ _).2 hyl
    refine ⟨y1, ?_⟩
    have e1 : m.level.incl (m.sphere i y1) = flow ζ u' y := by rw [hy1, ho]
    have e2 : levelTime ζ t (m.level.incl (m.sphere i y1)) = -u' := by
      refine levelTime_eq hregt (hSI y1) ?_
      rw [e1, flow_flow, neg_add_cancel, flow_zero, hy]
    change flow ζ (levelTime ζ t (m.level.incl (m.sphere i y1))) (m.level.incl (m.sphere i y1)) = y
    rw [e2, e1, flow_flow, neg_add_cancel, flow_zero]
  set y₀ := m.spherePoint with hy₀
  obtain ⟨Gt, Gtb, Gtl, Gti, Gts⟩ := exists_coreDisc_of_sphere (ξ := ζ) hQ (hv0.trans hvt) htQ St
    hStc hSti hStv hStl hStr y₀
  have hGts : ∀ y ∈ ζ.leftHandSet Q, t ≤ f y → y ∈ range Gt :=
    Gts fun w hw h => (hbelow w hw h).trans hvt
  set P1 : C(Disc (q + 3), c.total) := ⟨fun w => H1 (1, w),
    H1.continuous.comp (continuous_const.prodMk continuous_id)⟩ with hP1
  have hP1l : ∀ w, P1 w ∈ ζ.leftHandSet Q := fun w => by
    obtain ⟨a, -, ha⟩ := H1f 1 w
    change H1 (1, w) ∈ _
    rw [ha]
    exact (flow_mem_leftHandSet_iff (ξ := ζ) (hP0I w) hQ _).2 (hP0l w)
  have hsphP1 : ∀ w ∈ discSphere (q + 3), P1 w = Gt w := by
    intro w hw
    have e : w = sphereIncl (q + 3) ⟨w.1, mem_sphere_zero_iff_norm.2 hw⟩ := rfl
    rw [e, Gtb]
    set y : HandleSphere (q + 3) := ⟨w.1, mem_sphere_zero_iff_norm.2 hw⟩ with hy
    have hPy : P0 (sphereIncl (q + 3) y) = m.level.incl (m.sphere i y) := hsph y
    obtain ⟨a, -, ha⟩ := H1f 1 (sphereIncl (q + 3) y)
    have hv1 : f (H1 (1, sphereIncl (q + 3) y)) = t :=
      H1eq _ (by rw [hPy, hSv]; exact hvt.le)
    change H1 (1, sphereIncl (q + 3) y) = levelPush ζ t (m.level.incl (m.sphere i y))
    rw [ha, hPy] at hv1 ⊢
    change _ = flow ζ (levelTime ζ t _) _
    rw [levelTime_eq hregt (hSI y) hv1]
  obtain ⟨H2, H20, H21, H2S⟩ := exists_disc_homotopy Gt P1 Gti
    (fun w => hGts _ (hP1l w) (H1ge w)) hsphP1
  have hGtS : ∀ w ∈ discSphere (q + 3), f (Gt w) ≤ t := fun w hw => by
    have e : w = sphereIncl (q + 3) ⟨w.1, mem_sphere_zero_iff_norm.2 hw⟩ := rfl
    rw [e, Gtb, hStv]
  obtain ⟨Ft, hFtp, hFtm, hFt'⟩ := exists_lift_homotopy p hcov F1 H2
    (fun w => (H20 w).trans (hF1p w).symm) (B := {y | f y ≤ t})
    (fun u w hw => by
      change f (H2 (u, w)) ≤ t
      rw [H2S u w hw]
      exact hGtS w hw) hF1m
  exact ⟨St, Gt, Ft, hStc, hSti, hStv, hStl, hStr, Gtb, Gtl, Gti, hGts, fun w => (hFtp w).trans (H21 w),
    hFt, hFtm, (hF1 _).trans (hFt' _)⟩

theorem exists_lower_disc [ConnectedSpace c.total] {f : c.MorseFunction}
    {ζ ζ' : f.GradientLikeField} {q : ℕ} {x : c.total} {Q : c.total} (hQ : Q ∈ f.criticalPoints)
    {v t : ℝ} (hv0 : 0 < v) (hvt : v < t) (htQ : t < f Q)
    (hζ'eq : ∀ y, t ≤ f y → ζ.toFun y = ζ'.toFun y) (hregt : ∀ y ∈ f.criticalPoints, f y ≠ t)
    {g : c.MorseFunction} (η : g.GradientLikeField) (hη : η.toFun = ζ'.toFun)
    (hcrit : g.criticalPoints = f.criticalPoints) (hp : g Q = 1 / 4)
    (hrest : ∀ y ∈ f.criticalPoints, y ≠ Q → g y ∈ Ioo (1 / 2 : ℝ) 1)
    (y₀ : HandleSphere (q + 3)) (St : HandleSphere (q + 3) → c.total) (hStc : Continuous St)
    (hSti : Injective St) (hStv : ∀ y, f (St y) = t)
    (hStr : ∀ y, f y = t → y ∈ ζ.leftHandSet Q → y ∈ range St)
    (Gt : C(Disc (q + 3), c.total)) (Gtb : ∀ y, Gt (sphereIncl _ y) = St y)
    (Gtl : ∀ w, Gt w ∈ ζ.leftHandSet Q ∧ t ≤ f (Gt w)) (Gti : Injective Gt)
    (hGts : ∀ y ∈ ζ.leftHandSet Q, t ≤ f y → y ∈ range Gt)
    (Ft : C(Disc (q + 3), PathCover x)) (hFtp : ∀ w, coverProj c x (Ft w) = Gt w)
    (hFtm : MapsTo Ft (discSphere (q + 3)) (coverProj c x ⁻¹' {y | f y ≤ t})) :
    ∃ (ε : ℝ) (Ge : C(Disc (q + 3), c.total)) (Fe : C(Disc (q + 3), PathCover x)),
      0 < ε ∧ ε < 1 / 4 ∧ (∀ y, g y ≤ ε → f y ≤ v) ∧ Injective Ge ∧
      (∀ w, Ge w ∈ η.leftHandSet Q ∧ ε ≤ g (Ge w)) ∧
      (∀ y ∈ η.leftHandSet Q, ε ≤ g y → y ∈ range Ge) ∧
      (∀ w ∈ discSphere (q + 3), g (Ge w) = ε) ∧ (∀ w, g (Ge w) = ε → w ∈ discSphere (q + 3)) ∧
      (∀ w, coverProj c x (Fe w) = Ge w) ∧
      ∃ hFem : MapsTo Fe (discSphere (q + 3)) (coverProj c x ⁻¹' {y | f y ≤ t}),
        (Relative.inducedMap ℤ (discSphere (q + 3)) (coverProj c x ⁻¹' {y | f y ≤ t}) Ft
          hFtm).homologyMap (q + 3) = (Relative.inducedMap ℤ (discSphere (q + 3))
            (coverProj c x ⁻¹' {y | f y ≤ t}) Fe hFem).homologyMap (q + 3) := by
  classical
  have := stronglyLocallyContractibleSpace_total c
  have : PathConnectedSpace c.total := RelativeCobordism.pathConnectedSpace_total
  have : SimplyConnectedSpace (HandleSphere (q + 3)) :=
    simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)
  have hcov : IsCoveringMap (coverProj c x) :=
    (isQuotientCoveringMap_pathCover (x₀ := x)).isCoveringMap
  have hQg : Q ∈ g.criticalPoints := hcrit ▸ hQ
  have hQI := Rearrange.mem_Ioo_of_mem_criticalPoints hQ
  have hGtS : ∀ w ∈ discSphere (q + 3), f (Gt w) ≤ t := fun w hw => by
    have e : w = sphereIncl (q + 3) ⟨w.1, mem_sphere_zero_iff_norm.2 hw⟩ := rfl
    rw [e, Gtb, hStv]
  set p := coverProj c x with hpdef
  have hGtl' : ∀ w, Gt w ∈ ζ'.leftHandSet Q := fun w =>
    mem_leftHandSet_of_eqOn_above hζ'eq (Gtl w).2 (Gtl w).1
  have hleftη : ∀ y, η.leftHandSet y = ζ'.leftHandSet y := leftHandSet_congr hη
  have hfree : ∀ y ∈ g.criticalPoints, ¬Rearrange.Link η y Q := by
    intro y hy h
    have h1 := value_lt_of_link η h
    obtain ⟨-, -, hne, -⟩ := h
    have h2 := (hrest y (hcrit ▸ hy) hne).1
    rw [hp] at h1
    linarith
  have hGt0 : ∀ w, 0 < g (Gt w) := fun w => by
    refine lt_of_le_of_ne (g.mem_Icc _).1 fun h => ?_
    have h1 : f (Gt w) = 0 := (f.eq_zero_iff _).2 ((g.eq_zero_iff _).1 h.symm)
    have h2 := (Gtl w).2
    linarith
  have hsmall : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < 1 / 4 ∧ (∀ y, g y ≤ ε → f y ≤ v) ∧
      ∀ w, ε < g (Gt w) := by
    have h0 : ∀ a : ℝ, 0 < a → ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < a := fun a ha =>
      nhdsWithin_le_nhds (gt_mem_nhds ha)
    refine (h0 _ (by norm_num)).and (Eventually.and ?_ ?_)
    · set K : Set c.total := {y | v ≤ f y} with hK
      have hKc : IsCompact K := (isClosed_le continuous_const f.contMDiff.continuous).isCompact
      have hKne : K.Nonempty := ⟨Q, (hvt.trans htQ).le⟩
      obtain ⟨w, hw, hw'⟩ := hKc.exists_isMinOn hKne g.contMDiff.continuous.continuousOn
      have hw0 : 0 < g w := by
        refine lt_of_le_of_ne (g.mem_Icc w).1 fun h => ?_
        have h1 : f w = 0 := (f.eq_zero_iff w).2 ((g.eq_zero_iff w).1 h.symm)
        have h2 : v ≤ f w := hw
        linarith
      filter_upwards [h0 _ hw0] with ε hε y hy
      by_contra h
      exact (hε.trans_le (hw' (not_le.1 h).le)).not_ge hy
    · have : Nonempty (Disc (q + 3)) := ⟨⟨0, mem_closedBall_self zero_le_one⟩⟩
      have : CompactSpace (Disc (q + 3)) :=
        isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
      obtain ⟨w, -, hw⟩ := isCompact_univ.exists_isMinOn univ_nonempty
        (g.contMDiff.continuous.comp Gt.continuous).continuousOn
      exact (h0 _ (hGt0 w)).mono fun ε hε w' => hε.trans_le (hw (mem_univ w'))
  obtain ⟨ε, ⟨hε4, hεv, hεG⟩, hε0⟩ := (hsmall.and self_mem_nhdsWithin).exists
  replace hε0 : 0 < ε := hε0
  have hregε : ∀ y ∈ g.criticalPoints, g y ≠ ε := by
    intro y hy h
    by_cases hyQ : y = Q
    · rw [hyQ, hp] at h
      linarith
    · have := (hrest y (hcrit ▸ hy) hyQ).1
      linarith
  have hStη : ∀ y, St y ∈ η.leftHandSet Q := fun y => by
    rw [hleftη, ← Gtb y]
    exact hGtl' _
  have hStg : ∀ y, ε < g (St y) := fun y => Gtb y ▸ hεG _
  have hStgI : ∀ y, g (St y) ∈ Ioo (0 : ℝ) 1 := fun y => by
    refine ⟨hε0.trans (hStg y), ?_⟩
    have h1 := apply_le_of_mem_leftHandSet' η (hStη y)
    rw [hp] at h1
    linarith
  have hdomε : ∀ y, St y ∈ levelDomain η ε := by
    intro y
    have hback : ∃ u ≤ (0 : ℝ), g (flow η u (St y)) < ε := by
      rcases Rearrange.tendsto_criticalPoint_or_tendsto_zero η (hStgI y) with ⟨w, hw, hl⟩ | hl
      · have h1 := apply_le_of_mem_leftHandSet' η (hStη y)
        have hn : St y ∉ g.criticalPoints := fun h => by
          have e := eq_of_mem_leftHandSet_of_mem_criticalPoints hQg h (hStη y)
          have h2 := congrArg f e
          rw [hStv] at h2
          exact htQ.ne h2
        have h2 := Rearrange.value_lt_of_tendsto_atBot (hStgI y) hn hl
        have hwQ : w ≠ Q := fun h => by
          rw [h] at h2
          linarith
        have htop := (Rearrange.mem_leftHandSet_iff η (hStgI y) hQg).1 (hStη y)
        exact absurd ⟨hw, hQg, hwQ, St y, hStgI y, hl, htop⟩ (hfree w hw)
      · obtain ⟨u, hu, hu0⟩ := ((hl.eventually (gt_mem_nhds hε0)).and
          (eventually_le_atBot (0 : ℝ))).exists
        exact ⟨u, hu0, hu⟩
    obtain ⟨u, hu0, hu⟩ := hback
    obtain ⟨u', -, hu'⟩ := intermediate_value_Icc hu0
      (g.contMDiff.continuous.comp (continuous_flow_time η (St y))).continuousOn
      (show ε ∈ Icc (g (flow η u (St y))) (g (flow η 0 (St y))) from
        ⟨le_of_lt hu, by rw [flow_zero]; exact (hStg y).le⟩)
    exact ⟨hStgI y, u', hu'⟩
  set Se : HandleSphere (q + 3) → c.total := fun y => levelPush η ε (St y) with hSe
  have hSev : ∀ y, g (Se y) = ε := fun y => apply_levelPush (hdomε y)
  have hSel : ∀ y, Se y ∈ η.leftHandSet Q := fun y =>
    (flow_mem_leftHandSet_iff (ξ := η) (hStgI y) hQg _).2 (hStη y)
  have hSec : Continuous Se := (continuousOn_levelPush hregε).comp_continuous hStc hdomε
  have hfSt : ∀ y, f (St y) ∈ Ioo (0 : ℝ) 1 := fun y => by
    rw [hStv]
    exact ⟨hv0.trans hvt, htQ.trans hQI.2⟩
  have hSeS : ∀ y, ∃ a, Se y = flow ζ' a (St y) := fun y =>
    exists_flow_eq_flow (ξ := ζ') (η := η) hη (hfSt y) _
  have hSei : Injective Se := by
    intro y y' h
    obtain ⟨a, ha⟩ := hSeS y
    obtain ⟨a', ha'⟩ := hSeS y'
    have h1 : St y' = flow ζ' (-a' + a) (St y) := by
      rw [← flow_flow, ← ha, h, ha', flow_flow, neg_add_cancel, flow_zero]
    have hn : St y ∉ f.criticalPoints := fun h => hregt _ h (hStv y)
    have h2 : -a' + a = 0 := by
      refine (strictMono_value_flow ζ' (hfSt y) hn).injective ?_
      rw [← h1, flow_zero, hStv, hStv]
    rw [h2, flow_zero] at h1
    exact (hSti h1).symm
  have hfSe : ∀ y, f (Se y) ≤ v := fun y => hεv _ (hSev y).le
  have hSer : ∀ y, g y = ε → y ∈ η.leftHandSet Q → y ∈ range Se := by
    intro y hy hyl
    have hyg : g y ∈ Ioo (0 : ℝ) 1 := by
      rw [hy]
      exact ⟨hε0, hε4.trans (by norm_num)⟩
    have hyf : f y ∈ Ioo (0 : ℝ) 1 := (apply_mem_Ioo_iff g f _).1 hyg
    have hyv : f y ≤ v := hεv _ hy.le
    have hyl' : y ∈ ζ'.leftHandSet Q := hleftη Q ▸ hyl
    have htop := (Rearrange.mem_leftHandSet_iff ζ' hyf hQ).1 hyl'
    have h1 := (f.contMDiff.continuous.tendsto Q).comp htop
    obtain ⟨u, hu, hu0⟩ := ((h1.eventually (lt_mem_nhds htQ)).and
      (eventually_ge_atTop (0 : ℝ))).exists
    obtain ⟨u', -, hu'⟩ := intermediate_value_Icc hu0
      (f.contMDiff.continuous.comp (continuous_flow_time ζ' y)).continuousOn
      (show t ∈ Icc (f (flow ζ' 0 y)) (f (flow ζ' u y)) from
        ⟨by rw [flow_zero]; exact hyv.trans hvt.le, le_of_lt hu⟩)
    change f (flow ζ' u' y) = t at hu'
    have hwl : flow ζ' u' y ∈ ζ.leftHandSet Q :=
      mem_leftHandSet_of_eqOn_above (ζ := ζ') (η := ζ) (t := t)
        (fun y hy => (hζ'eq y hy).symm) hu'.ge
        ((flow_mem_leftHandSet_iff (ξ := ζ') hyf hQ _).2 hyl')
    obtain ⟨y1, hy1⟩ := hStr _ hu' hwl
    refine ⟨y1, ?_⟩
    obtain ⟨a, ha⟩ := hSeS y1
    have hyn : y ∉ f.criticalPoints := fun h => by
      have e := eq_of_mem_leftHandSet_of_mem_criticalPoints hQ h hyl'
      rw [e] at hyv
      exact (hvt.trans htQ).not_ge hyv
    have e1 : Se y1 = flow ζ' (a + u') y := by rw [ha, hy1, flow_flow]
    obtain ⟨b1, hb1⟩ := exists_flow_eq_flow (ξ := η) (η := ζ') hη.symm hyg (a + u')
    have e2 : Se y1 = flow η b1 y := e1.trans hb1
    have hgn : y ∉ g.criticalPoints := hcrit ▸ hyn
    have e3 : b1 = 0 := by
      refine (strictMono_value_flow η hyg hgn).injective ?_
      rw [← e2, flow_zero, hSev, hy]
    rw [e2, e3, flow_zero]
  obtain ⟨Ge, Geb, Gel, Gei, Ges⟩ := exists_coreDisc_of_sphere (ξ := η) hQg hε0
    (hε4.trans_eq hp.symm) Se hSec hSei hSev hSel hSer y₀
  have hGes : ∀ y ∈ η.leftHandSet Q, ε ≤ g y → y ∈ range Ge :=
    Ges fun w hw h => absurd h (hfree w hw)
  have hGel' : ∀ w, Ge w ∈ ζ'.leftHandSet Q := fun w => hleftη Q ▸ (Gel w).1
  have hGeI : ∀ w, f (Ge w) ∈ Ioo (0 : ℝ) 1 := fun w => by
    refine (apply_mem_Ioo_iff g f _).1 ⟨hε0.trans_le (Gel w).2, ?_⟩
    have h1 := apply_le_of_mem_leftHandSet' η (Gel w).1
    rw [hp] at h1
    linarith
  have hupe : ∀ w, f (Ge w) ≤ t → Ge w ∈ levelDomain ζ' t := by
    intro w hw
    have htop := (Rearrange.mem_leftHandSet_iff ζ' (hGeI w) hQ).1 (hGel' w)
    have h1 := (f.contMDiff.continuous.tendsto Q).comp htop
    obtain ⟨u, hu, hu0⟩ := ((h1.eventually (lt_mem_nhds htQ)).and
      (eventually_ge_atTop (0 : ℝ))).exists
    obtain ⟨u', -, hu'⟩ := intermediate_value_Icc hu0
      (f.contMDiff.continuous.comp (continuous_flow_time ζ' (Ge w))).continuousOn
      (show t ∈ Icc (f (flow ζ' 0 (Ge w))) (f (flow ζ' u (Ge w))) from
        ⟨by rw [flow_zero]; exact hw, le_of_lt hu⟩)
    exact ⟨hGeI w, u', hu'⟩
  obtain ⟨H3, H30, H3f, H3le, H3ge, H3eq, -⟩ := exists_level_push ζ' hregt Ge hupe
  set P3 : C(Disc (q + 3), c.total) := ⟨fun w => H3 (1, w),
    H3.continuous.comp (continuous_const.prodMk continuous_id)⟩ with hP3
  have hP3l : ∀ w, P3 w ∈ ζ.leftHandSet Q := fun w => by
    obtain ⟨a, -, ha⟩ := H3f 1 w
    refine mem_leftHandSet_of_eqOn_above (ζ := ζ') (η := ζ) (t := t)
      (fun y hy => (hζ'eq y hy).symm) (H3ge w) ?_
    change H3 (1, w) ∈ _
    rw [ha]
    exact (flow_mem_leftHandSet_iff (ξ := ζ') (hGeI w) hQ _).2 (hGel' w)
  have hGeS : ∀ w ∈ discSphere (q + 3), f (Ge w) ≤ t := fun w hw => by
    have e : w = sphereIncl (q + 3) ⟨w.1, mem_sphere_zero_iff_norm.2 hw⟩ := rfl
    rw [e, Geb]
    exact (hfSe _).trans hvt.le
  have hsphP3 : ∀ w ∈ discSphere (q + 3), P3 w = Gt w := by
    intro w hw
    have e : w = sphereIncl (q + 3) ⟨w.1, mem_sphere_zero_iff_norm.2 hw⟩ := rfl
    rw [e, Gtb]
    set y : HandleSphere (q + 3) := ⟨w.1, mem_sphere_zero_iff_norm.2 hw⟩ with hy
    obtain ⟨a, -, ha⟩ := H3f 1 (sphereIncl (q + 3) y)
    have hv1 : f (H3 (1, sphereIncl (q + 3) y)) = t :=
      H3eq _ (by rw [Geb]; exact (hfSe _).trans hvt.le)
    obtain ⟨a', ha'⟩ := hSeS y
    change H3 (1, sphereIncl (q + 3) y) = St y
    rw [ha, Geb, ha', flow_flow] at hv1 ⊢
    have hn : St y ∉ f.criticalPoints := fun h => hregt _ h (hStv y)
    have e0 : a + a' = 0 := by
      refine (strictMono_value_flow ζ' (hfSt y) hn).injective ?_
      rw [hv1, flow_zero, hStv]
    rw [e0, flow_zero]
  obtain ⟨H4, H40, H41, H4S⟩ := exists_disc_homotopy Gt P3 Gti
    (fun w => hGts _ (hP3l w) (H3ge w)) hsphP3
  set H5 : C(I × Disc (q + 3), c.total) := H4.comp
    ⟨fun z => (unitInterval.symm z.1, z.2),
      (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩ with hH5
  obtain ⟨Fr, hFrp, hFrm, hFr'⟩ := exists_lift_homotopy p hcov Ft H5
    (fun w => by
      change H4 (unitInterval.symm 0, w) = p (Ft w)
      rw [unitInterval.symm_zero, H41, hFtp]) (B := {y | f y ≤ t})
    (fun u w hw => by
      change f (H4 (unitInterval.symm u, w)) ≤ t
      rw [H4S _ w hw]
      exact hGtS w hw) hFtm
  set H6 : C(I × Disc (q + 3), c.total) := H3.comp
    ⟨fun z => (unitInterval.symm z.1, z.2),
      (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩ with hH6
  obtain ⟨Fe, hFep, hFem, hFe'⟩ := exists_lift_homotopy p hcov Fr H6
    (fun w => by
      change H3 (unitInterval.symm 0, w) = p (Fr w)
      rw [unitInterval.symm_zero, hFrp]
      change H3 (1, w) = H4 (unitInterval.symm 1, w)
      rw [unitInterval.symm_one, H40]
      rfl) (B := {y | f y ≤ t})
    (fun u w hw => H3le _ w (hGeS w hw)) hFrm
  have hFeG : ∀ w, p (Fe w) = Ge w := fun w => by
    rw [hFep]
    change H3 (unitInterval.symm 1, w) = Ge w
    rw [unitInterval.symm_one, H30]
  have hSeS' : ∀ w ∈ discSphere (q + 3), g (Ge w) = ε := fun w hw => by
    have e : w = sphereIncl (q + 3) ⟨w.1, mem_sphere_zero_iff_norm.2 hw⟩ := rfl
    rw [e, Geb, hSev]
  have hFo : ∀ w, g (Ge w) = ε → w ∈ discSphere (q + 3) := fun w hw => by
    obtain ⟨y1, hy1⟩ := hSer _ hw (Gel w).1
    have e : Ge (sphereIncl _ y1) = Ge w := by rw [Geb, hy1]
    rw [← Gei e]
    exact mem_sphere_zero_iff_norm.1 y1.2
  exact ⟨ε, Ge, Fe, hε0, hε4, hεv, Gei, Gel, hGes, hSeS', hFo, hFeG, hFem, (hFr' _).trans (hFe' _)⟩

theorem exists_single_handle_basis [ConnectedSpace c.total] {f : c.MorseFunction}
    {ζ : f.GradientLikeField} {q s α β : ℕ} {x : c.total} (hζ : ζ.IsNice)
    (hlow : ∀ l < q + 2, ζ.criticalOfIndex l = ∅) (m : Marking ζ q s α β x)
    (hm : m.value = niceLevel k (q + 3)) (i : Fin α)
    {z : Relative.Homology ℤ (coverProj c x ⁻¹' range c.lower) (q + 3)}
    (hz : m.Represents (Pi.single i 1) z) (ζ' : f.GradientLikeField) {t : ℝ}
    (hvt : m.value < t) (htv : t < niceValue k (q + 3))
    (hagree : ∀ y, f y ∉ Ioo m.value t → ζ'.toFun y = ζ.toFun y) {g : c.MorseFunction}
    (η : g.GradientLikeField) (hη : η.toFun = ζ'.toFun)
    (hcrit : g.criticalPoints = f.criticalPoints)
    (hidx : ∀ l, η.criticalOfIndex l = ζ.criticalOfIndex l) (hp : g (m.high i) = 1 / 4)
    (hrest : ∀ y ∈ f.criticalPoints, y ≠ m.high i → g y ∈ Ioo (1 / 2 : ℝ) 1)
    {E π : Type u} [TopologicalSpace E] [Group π] [MulAction π E] [ContinuousConstSMul π E]
    (P : C(E, c.total)) (hP : IsQuotientCoveringMap P π) (h : C(PathCover x, E))
    (hh : ∀ a, P (h a) = coverProj c x a)
    (hm' : MapsTo (fun a => (⟨h a, mem_univ _⟩ : P ⁻¹' (univ : Set c.total)))
      (coverProj c x ⁻¹' range c.lower) (sublevelPair P (range c.lower) univ)) :
    ∃ b : PUnit → Relative.Homology ℤ
        (sublevelPair P (range c.lower) (g ⁻¹' Iic (1 / 2))) (q + 3),
      Bijective (orbitSum P (fun s _ => hP.apply_eq_iff_mem_orbit.2 ⟨s, rfl⟩) (range c.lower)
        (g ⁻¹' Iic (1 / 2)) (q + 3) b) ∧
      (tripleIn P (A := range c.lower) (subset_univ (g ⁻¹' Iic (1 / 2)))).homologyMap (q + 3)
          (b PUnit.unit) =
        (Relative.inducedMap ℤ _ _ (⟨fun a => ⟨h a, mem_univ _⟩, h.continuous.subtype_mk _⟩ :
          C(PathCover x, P ⁻¹' (univ : Set c.total))) hm').homologyMap (q + 3) z := by
  classical
  have hdim := m.dim_eq
  have := stronglyLocallyContractibleSpace_total c
  have : PathConnectedSpace c.total := RelativeCobordism.pathConnectedSpace_total
  have : SimplyConnectedSpace (HandleSphere (q + 3)) :=
    simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)
  have hcov : IsCoveringMap (coverProj c x) :=
    (isQuotientCoveringMap_pathCover (x₀ := x)).isCoveringMap
  have hπ : ∀ (s : π) e, P (s • e) = P e := fun s _ => hP.apply_eq_iff_mem_orbit.2 ⟨s, rfl⟩
  set Q := m.high i with hQdef
  have hQm : Q ∈ ζ.criticalOfIndex (q + 3) := m.range_high ▸ mem_range_self i
  have hQ : Q ∈ f.criticalPoints := hQm.1
  have hQg : Q ∈ g.criticalPoints := hcrit ▸ hQ
  have hfQ : f Q = niceValue k (q + 3) := hζ _ _ hQm
  have hv0 := m.value_pos
  have hQI := Rearrange.mem_Ioo_of_mem_criticalPoints hQ
  have htQ : t < f Q := hfQ.symm ▸ htv
  have hregt : ∀ y ∈ f.criticalPoints, f y ≠ t := by
    intro y hy h
    rw [hζ.value_eq hy] at h
    have h1 : niceLevel k (q + 3) < niceValue k (ζ.index y hy) := by
      rw [h, ← hm]
      exact hvt
    have h2 : niceValue k (ζ.index y hy) < niceValue k (q + 3) := h ▸ htv
    have h3 : ζ.index y hy < q + 3 := niceValue_strictMono.lt_iff_lt.1 h2
    exact lt_irrefl _ (h1.trans ((niceValue_lt_niceLevel _).trans_le
      (niceLevel_strictMono.monotone (by omega))))
  have hbelow : ∀ y ∈ f.criticalPoints, Rearrange.Link ζ y Q → f y < m.value := by
    intro y hy h
    have h1 := value_lt_of_link ζ h
    rw [hfQ, hζ.value_eq hy] at h1
    have h2 : ζ.index y hy < q + 3 := niceValue_strictMono.lt_iff_lt.1 h1
    have h3 : ¬ ζ.index y hy < q + 2 := fun h' =>
      (hlow _ h').le (show y ∈ ζ.criticalOfIndex (ζ.index y hy) from ⟨hy, rfl⟩)
    have h4 : ζ.index y hy = q + 2 := by omega
    rw [hm, hζ.value_eq hy, h4]
    exact niceValue_lt_niceLevel (q + 2)
  obtain ⟨F, hF, -, -, -⟩ := m.exists_coreMap_full i
  obtain ⟨ε₀, hε₀⟩ := m.exists_isCoreClass_of_coreMap i F hF
  obtain ⟨e, he, hze⟩ := hz
  rw [coverCombination_single_one, m.isCoreClass_unique i hbelow (he i) hε₀] at hze
  obtain ⟨St, Gt, Ft, hStc, hSti, hStv, hStl, hStr, Gtb, Gtl, Gti, hGts, hFtp, hFt, hFtm,
    hch1⟩ := exists_level_disc hζ hlow m hm i F hF hvt htv
  have hζ'eq : ∀ y, t ≤ f y → ζ.toFun y = ζ'.toFun y := fun y hy =>
    (hagree y fun h => (h.2.trans_le hy).false).symm
  obtain ⟨ε, Ge, Fe, hε0, hε4, hεv, Gei, Gel, hGes, hGeS', hFo, hFeG, hFem, hch2⟩ :=
    exists_lower_disc (x := x) hQ hv0 hvt htQ hζ'eq hregt η hη hcrit hp hrest m.spherePoint St
      hStc hSti hStv hStr Gt Gtb Gtl Gti hGts Ft hFtp hFtm
  have hchain : (Relative.inducedMap ℤ (discSphere (q + 3)) (coverProj c x ⁻¹' {y | f y ≤ t}) F
      hFt).homologyMap (q + 3) = (Relative.inducedMap ℤ (discSphere (q + 3))
        (coverProj c x ⁻¹' {y | f y ≤ t}) Fe hFem).homologyMap (q + 3) := hch1.trans hch2
  have hregε : ∀ y ∈ g.criticalPoints, g y ≠ ε := by
    intro y hy h
    by_cases hyQ : y = Q
    · rw [hyQ, hp] at h
      linarith
    · have := (hrest y (hcrit ▸ hy) hyQ).1
      linarith
  have hGeb : ∀ w, g (Ge w) ≤ 1 / 4 := fun w => by
    have h1 := apply_le_of_mem_leftHandSet' η (Gel w).1
    rwa [hp] at h1
  have hF3m : ∀ w, P (h (Fe w)) ∈ g ⁻¹' Iic (1 / 2) := fun w => by
    change g (P (h (Fe w))) ≤ 1 / 2
    rw [hh, hFeG]
    exact (hGeb w).trans (by norm_num)
  set ι := {y // y ∈ g.criticalPoints ∧ g y = 1 / 4} with hι
  have huniq : ∀ y : ι, y.1 = Q := fun y => by
    by_contra hne
    have h1 := (hrest y.1 (hcrit ▸ y.2.1) hne).1
    rw [y.2.2] at h1
    linarith
  set F3 : ι → C(Disc (q + 3), P ⁻¹' (g ⁻¹' Iic (1 / 2))) := fun _ =>
    ⟨fun w => ⟨h (Fe w), hF3m w⟩, (h.continuous.comp Fe.continuous).subtype_mk _⟩ with hF3
  have hPF : ∀ (y : ι) w, P (F3 y w).1 = Ge w := fun y w => by
    change P (h (Fe w)) = Ge w
    rw [hh, hFeG]
  have hF3S : ∀ y : ι, MapsTo (F3 y) (discSphere (q + 3))
      (sublevelPair P (g ⁻¹' Iic ε) (g ⁻¹' Iic (1 / 2))) := fun y w hw => by
    change g (P (F3 y w).1) ≤ ε
    rw [hPF y, hGeS' w hw]
  have hK := bijective_orbitSum_coreDisc (g := g) P η (a := ε) (level := 1 / 4) (b := 1 / 2)
    hε0 hε4 (by norm_num) (by norm_num)
    (fun y hy hv => by
      by_cases hyQ : y = Q
      · rw [hyQ, hp]
      · have h1 := (hrest y (hcrit ▸ hy) hyQ).1
        have h2 := hv.2
        linarith) (l := q + 3) (by omega)
    (fun y hy hv => by
      have e : y = Q := huniq ⟨y, hy, hv⟩
      rw [e, hidx]
      exact hQm) hP hπ F3
    (fun y a b hab => Gei (by simpa only [hPF] using hab))
    (fun y w => by
      rw [huniq y]
      simp only [hPF]
      constructor
      · rintro ⟨a, rfl⟩
        exact Gel a
      · rintro ⟨hw, hwv⟩
        exact hGes w hw hwv)
    (fun y w hw => hFo w (by rwa [hPF y] at hw)) hF3S
  set y1 : ι := ⟨Q, hQg, hp⟩ with hy1
  have : Unique ι := ⟨⟨y1⟩, fun y => Subtype.ext (huniq y)⟩
  have hlowε : range c.lower ⊆ g ⁻¹' Iic ε := fun y hy => by
    change g y ≤ ε
    rw [(g.eq_zero_iff y).2 hy]
    exact hε0.le
  have hε2 : g ⁻¹' Iic ε ⊆ g ⁻¹' Iic (1 / 2) :=
    preimage_mono (Iic_subset_Iic.2 (by linarith))
  have hvan : ∀ n, Subsingleton (Relative.Homology ℤ
      (sublevelPair P (range c.lower) (g ⁻¹' Iic ε)) n) := by
    intro n
    have h := vanishing_lower η.speedFlow P hP.isCoveringMap (ε := ε) ⟨hε0, by linarith⟩
      (fun y hy => by
        by_cases hyQ : y = Q
        · rw [hyQ, hp]
          exact hε4
        · have h1 := (hrest y (hcrit ▸ hy) hyQ).1
          linarith) n
    rwa [MorseFunction.GradientLikeField.preimage_Iic_zero] at h
  have hout := bijective_tripleOut P hlowε hε2 hvan (q + 3)
  set cl := (Relative.inducedMap ℤ (discSphere (q + 3))
    (sublevelPair P (g ⁻¹' Iic ε) (g ⁻¹' Iic (1 / 2))) (F3 y1) (hF3S y1)).homologyMap (q + 3)
      (discClass (q + 3) (by omega)) with hcl
  obtain ⟨b0, hb0⟩ := hout.surjective cl
  have htr : ∀ s : π, (tripleOut P (Y := g ⁻¹' Iic (1 / 2)) hlowε).homologyMap (q + 3)
      (translateHomology P hπ (range c.lower) (g ⁻¹' Iic (1 / 2)) s (q + 3) b0) =
      translateHomology P hπ (g ⁻¹' Iic ε) (g ⁻¹' Iic (1 / 2)) s (q + 3) cl := by
    intro s
    rw [← hb0]
    have h₁ := DFunLike.congr_fun (relative_comp (coverTranslate P hπ (g ⁻¹' Iic (1 / 2)) s)
      (ContinuousMap.id _) (mapsTo_coverTranslate P hπ (range c.lower) _ s)
      (mapsTo_enlarge P hlowε)
      (fun _ h => mapsTo_enlarge P hlowε (mapsTo_coverTranslate P hπ _ _ s h)) (q + 3)) b0
    have h₂ := DFunLike.congr_fun (relative_comp (ContinuousMap.id _)
      (coverTranslate P hπ (g ⁻¹' Iic (1 / 2)) s) (mapsTo_enlarge P hlowε)
      (mapsTo_coverTranslate P hπ (g ⁻¹' Iic ε) _ s)
      (fun _ h => mapsTo_coverTranslate P hπ _ _ s (mapsTo_enlarge P hlowε h)) (q + 3)) b0
    exact h₁.symm.trans h₂
  set b : PUnit.{u + 1} → Relative.Homology ℤ
    (sublevelPair P (range c.lower) (g ⁻¹' Iic (1 / 2))) (q + 3) := fun _ => (ε₀ : ℤ) • b0 with hb
  refine ⟨b, ?_, ?_⟩
  · set ec : ι → Relative.Homology ℤ (sublevelPair P (g ⁻¹' Iic ε) (g ⁻¹' Iic (1 / 2)))
        (q + 3) := fun y => (Relative.inducedMap ℤ (discSphere (q + 3))
          (sublevelPair P (g ⁻¹' Iic ε) (g ⁻¹' Iic (1 / 2))) (F3 y) (hF3S y)).homologyMap (q + 3)
          (discClass (q + 3) (by omega)) with hec
    have hecy : ∀ y, ec y = cl := fun y => by rw [show y = y1 from Subtype.ext (huniq y)]
    set reindex : (π × PUnit.{u + 1} →₀ ℤ) ≃ₗ[ℤ] (π × ι →₀ ℤ) :=
      Finsupp.domLCongr (R := ℤ) (Equiv.prodCongr (Equiv.refl π) (Equiv.ofUnique PUnit ι))
      with hre
    have hsq : (tripleOut P (Y := g ⁻¹' Iic (1 / 2)) hlowε).homologyMap (q + 3) ∘ₗ
        orbitSum P hπ (range c.lower) (g ⁻¹' Iic (1 / 2)) (q + 3) b =
        (ε₀ : ℤ) • (orbitSum P hπ (g ⁻¹' Iic ε) (g ⁻¹' Iic (1 / 2)) (q + 3) ec ∘ₗ
          reindex.toLinearMap) := by
      refine Finsupp.lhom_ext fun a n => ?_
      change (tripleOut P (Y := g ⁻¹' Iic (1 / 2)) hlowε).homologyMap (q + 3)
          (orbitSum P hπ (range c.lower) (g ⁻¹' Iic (1 / 2)) (q + 3) b (Finsupp.single a n)) =
        (ε₀ : ℤ) • orbitSum P hπ (g ⁻¹' Iic ε) (g ⁻¹' Iic (1 / 2)) (q + 3) ec
          (reindex (Finsupp.single a n))
      rw [orbitSum_single, hre, Finsupp.domLCongr_single, orbitSum_single, map_zsmul]
      change n • (tripleOut P hlowε).homologyMap (q + 3) (translateHomology P hπ (range c.lower)
          (g ⁻¹' Iic (1 / 2)) a.1 (q + 3) ((ε₀ : ℤ) • b0)) =
        (ε₀ : ℤ) • n • translateHomology P hπ (g ⁻¹' Iic ε) (g ⁻¹' Iic (1 / 2)) a.1 (q + 3)
          (ec (Equiv.ofUnique PUnit ι a.2))
      have h1 : (tripleOut P (Y := g ⁻¹' Iic (1 / 2)) hlowε).homologyMap (q + 3)
          (translateHomology P hπ (range c.lower) (g ⁻¹' Iic (1 / 2)) a.1 (q + 3)
            ((ε₀ : ℤ) • b0)) =
          (ε₀ : ℤ) • translateHomology P hπ (g ⁻¹' Iic ε) (g ⁻¹' Iic (1 / 2)) a.1 (q + 3) cl := by
        refine (congrArg _ (map_zsmul (translateHomology P hπ (range c.lower)
          (g ⁻¹' Iic (1 / 2)) a.1 (q + 3)) (ε₀ : ℤ) b0)).trans ?_
        refine (map_zsmul ((tripleOut P (Y := g ⁻¹' Iic (1 / 2)) hlowε).homologyMap (q + 3))
          (ε₀ : ℤ) _).trans ?_
        exact congrArg ((ε₀ : ℤ) • ·) (htr a.1)
      rw [hecy (Equiv.ofUnique PUnit ι a.2)]
      exact (congrArg (n • ·) h1).trans (smul_comm _ _ _)
    have hsmul : Bijective fun v : Relative.Homology ℤ
        (sublevelPair P (g ⁻¹' Iic ε) (g ⁻¹' Iic (1 / 2))) (q + 3) => (ε₀ : ℤ) • v := by
      have h2 : ∀ v : Relative.Homology ℤ
          (sublevelPair P (g ⁻¹' Iic ε) (g ⁻¹' Iic (1 / 2))) (q + 3),
          (ε₀ : ℤ) • (ε₀ : ℤ) • v = v := fun v => by
        rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
      exact ⟨LeftInverse.injective (g := fun v => (ε₀ : ℤ) • v) h2,
        RightInverse.surjective (g := fun v => (ε₀ : ℤ) • v) h2⟩
    have hcomp : Bijective ((tripleOut P (Y := g ⁻¹' Iic (1 / 2)) hlowε).homologyMap (q + 3) ∘
        orbitSum P hπ (range c.lower) (g ⁻¹' Iic (1 / 2)) (q + 3) b) := by
      have e : ((tripleOut P (Y := g ⁻¹' Iic (1 / 2)) hlowε).homologyMap (q + 3) ∘
          orbitSum P hπ (range c.lower) (g ⁻¹' Iic (1 / 2)) (q + 3) b) =
          (fun v => (ε₀ : ℤ) • v) ∘ orbitSum P hπ (g ⁻¹' Iic ε) (g ⁻¹' Iic (1 / 2)) (q + 3) ec ∘
            reindex := funext fun v => LinearMap.congr_fun hsq v
      rw [e]
      exact hsmul.comp (hK.comp reindex.bijective)
    exact (Bijective.of_comp_iff' hout _).1 hcomp
  · have hft : range c.lower ⊆ {y | f y ≤ t} := fun y hy => by
      change f y ≤ t
      rw [(f.eq_zero_iff y).2 hy]
      exact (hv0.trans hvt).le
    have hvan' : Subsingleton (Relative.Homology ℤ
        (sublevelPair P (range c.lower) {y | f y ≤ t}) (q + 3)) := by
      have hA : f ⁻¹' Iic (niceLevel k 0) = range c.lower :=
        MorseFunction.GradientLikeField.preimage_Iic_zero f
      have h01 : ∀ n < 2, ζ.criticalOfIndex n = ∅ := fun n hn => hlow n (by omega)
      have h1 := hζ.subsingleton_slabs P hP hπ h01 (j := 0) (m := q + 3) (Nat.zero_le _)
        (by omega) (i := q + 3) (Or.inr le_rfl)
      have h2 : Subsingleton (Relative.Homology ℤ
          (sublevelPair P (f ⁻¹' Iic (niceLevel k (q + 3))) (f ⁻¹' Iic t)) (q + 3)) := by
        refine vanishing_interior ζ.speedFlow P hP.isCoveringMap (a := niceLevel k (q + 3))
          (b := t) (hm ▸ hv0) (hm ▸ hvt.le) (htQ.trans hQI.2) (fun y hy hv => ?_)
          (fun y hy u hu => flow_mem_sublevel ζ.speedFlow y hy u hu)
          (fun y hy u hu => flow_mem_sublevel ζ.speedFlow y hy u hu) (fun _ _ h => h)
          (fun y hy => hy) _
        rw [hζ.value_eq hy] at hv
        have h3 : niceValue k (ζ.index y hy) < niceValue k (q + 3) := hv.2.trans_lt htv
        have h4 : ζ.index y hy < q + 3 := niceValue_strictMono.lt_iff_lt.1 h3
        exact lt_irrefl _ (hv.1.trans_lt ((niceValue_lt_niceLevel _).trans_le
          (niceLevel_strictMono.monotone (by omega))))
      rw [hA] at h1
      refine subsingleton_of_triple P (M := f ⁻¹' Iic (niceLevel k (q + 3)))
        (Y := {y | f y ≤ t}) ?_ ?_ h1 h2
      · rw [← hA]
        exact preimage_mono (Iic_subset_Iic.2 (niceLevel_strictMono.monotone (Nat.zero_le _)))
      · exact preimage_mono (Iic_subset_Iic.2 (hm ▸ hvt.le))
    have hvt' : {y | f y ≤ m.value} ⊆ {y | f y ≤ t} := fun y hy => le_trans hy hvt.le
    have hz' : coverIncl (x := x) hvt' (q + 3) (m.toLevel (q + 3) z) =
        (ε₀ : ℤ) • (Relative.inducedMap ℤ (discSphere (q + 3)) (coverProj c x ⁻¹' {y | f y ≤ t}) Fe
          hFem).homologyMap (q + 3) (discClass (q + 3) (by omega)) := by
      rw [hze, map_zsmul, ← hchain]
      refine congrArg _ ?_
      exact relative_apply_comp F (ContinuousMap.id _) F (ContinuousMap.ext fun _ => rfl)
        (m.mapsTo_coreMap i F hF) (mapsTo_coverIncl hvt') hFt (q + 3) _
    exact tripleIn_eq_of_core P hlowε (fun y hy => (hεv y hy).trans hvt.le) hft h hh hm'
      (q + 3) hvan' (F3 y1) (hF3S y1) Fe hFem (fun w => rfl) (discClass (q + 3) (by omega)) b0
      hb0 z ε₀ ((relative_apply_comp (ContinuousMap.id _) (ContinuousMap.id _)
        (ContinuousMap.id _) (ContinuousMap.ext fun _ => rfl) m.mapsTo_lower_level
        (mapsTo_coverIncl hvt') (fun _ ha => hft ha) (q + 3) z).symm.trans hz')


end Novikov.SmoothCobordism.Slide
