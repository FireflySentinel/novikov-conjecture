module

public import Novikov.SmoothCobordism.HandleSlide.SlideHomotopy
public import Novikov.SmoothCobordism.Fundamental.RepresentsMoves
public import Novikov.SmoothCobordism.LevelGroup.Basic
public import Novikov.SmoothCobordism.HandleSlide.Avoid

@[expose] public section

noncomputable section

open Set Function Filter Topology Metric OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff unitInterval

namespace Novikov.SmoothCobordism.HandleSlide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Slide Slide.Inverse Whitney
  HandleHomology Novikov.Fibering

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}
  {ξ : f.GradientLikeField} {q s α β : ℕ} {x : c.total}

theorem value_flow_levelTime_mem {a : ℝ} (hreg : ∀ p ∈ f.criticalPoints, f p ≠ a) {y : c.total}
    (hy : y ∈ levelDomain ξ a) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    f (flow ξ (s * levelTime ξ a y) y) ∈ uIcc (f y) a := by
  have hmono := strictMono_value_flow ξ hy.1 (notMem_criticalPoints_of_mem_levelDomain hreg hy)
  have h1 : f (flow ξ (levelTime ξ a y) y) = a := apply_levelPush hy
  have h0 : f (flow ξ 0 y) = f y := by rw [flow_zero]
  rcases le_total 0 (levelTime ξ a y) with h | h
  · have e1 := hmono.monotone (mul_nonneg hs.1 h)
    have e2 := hmono.monotone (mul_le_of_le_one_left h hs.2)
    exact mem_uIcc_of_le (h0.symm.le.trans e1) (e2.trans_eq h1)
  · have e1 := hmono.monotone (mul_nonpos_of_nonneg_of_nonpos hs.1 h)
    have e2 : levelTime ξ a y ≤ s * levelTime ξ a y := by
      have := mul_le_mul_of_nonpos_right hs.2 h
      rwa [one_mul] at this
    have e3 := hmono.monotone e2
    exact mem_uIcc_of_ge (h1.symm.le.trans e3) (e1.trans_eq h0)

theorem exists_flow_retraction {a : ℝ} (hreg : ∀ p ∈ f.criticalPoints, f p ≠ a) {K : Set c.total}
    (hK : IsCompact K) (hKa : K ⊆ levelDomain ξ a) :
    ∃ H : C(unitInterval × c.total, c.total), (∀ y, H (0, y) = y) ∧
      (∀ t y, f y ≤ a → f (H (t, y)) ≤ a) ∧ ∀ y ∈ K, f (H (1, y)) = a := by
  obtain ⟨U, hUo, hKU, hUa, -⟩ := exists_open_between_and_isCompact_closure hK
    (isOpen_levelDomain (ξ := ξ) hreg) hKa
  obtain ⟨χ, h0, h1, h01⟩ := exists_continuous_zero_one_of_isClosed hUo.isClosed_compl
    hK.isClosed (disjoint_compl_left_iff_subset.2 hKU)
  have hT : Continuous fun y => χ y * levelTime ξ a y := by
    refine continuousOn_univ.1 ?_
    rw [show (univ : Set c.total) = closure U ∪ Uᶜ from
      (eq_univ_of_univ_subset (by
        rw [← union_compl_self U]
        exact union_subset_union_left _ subset_closure)).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_closure hUo.isClosed_compl
    · exact χ.continuous.continuousOn.mul ((continuousOn_levelTime hreg).mono hUa)
    · refine continuousOn_const.congr (f := fun _ => (0 : ℝ)) fun y hy => ?_
      change χ y * _ = 0
      rw [h0 hy, Pi.zero_apply, zero_mul]
  refine ⟨⟨fun p => flow ξ ((p.1 : ℝ) * (χ p.2 * levelTime ξ a p.2)) p.2,
    (continuous_flow ξ).comp (((continuous_subtype_val.comp continuous_fst).mul
      (hT.comp continuous_snd)).prodMk continuous_snd)⟩, fun y => ?_, fun t y hy => ?_,
    fun y hy => ?_⟩
  · change flow ξ (((0 : unitInterval) : ℝ) * _) y = y
    rw [Set.Icc.coe_zero, zero_mul, flow_zero]
  · change f (flow ξ ((t : ℝ) * (χ y * levelTime ξ a y)) y) ≤ a
    by_cases hyd : y ∈ levelDomain ξ a
    · have hs : (t : ℝ) * χ y ∈ Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg t.2.1 (h01 y).1, (mul_le_mul t.2.2 (h01 y).2 (h01 y).1 zero_le_one).trans_eq (one_mul 1)⟩
      have h := value_flow_levelTime_mem hreg hyd hs
      rw [mul_assoc, uIcc_of_le hy] at h
      exact h.2
    · have e : χ y = 0 := h0 fun hU => hyd (hUa (subset_closure hU))
      rw [e, zero_mul, mul_zero, flow_zero]
      exact hy
  · change f (flow ξ (((1 : unitInterval) : ℝ) * (χ y * levelTime ξ a y)) y) = a
    rw [Set.Icc.coe_one, one_mul, h1 hy, Pi.one_apply, one_mul]
    exact apply_levelPush (hKa hy)

theorem exists_slide_coreMap [ConnectedSpace c.total] (m : Marking ξ q s α β x)
    (η : f.GradientLikeField) (i j : Fin α) {w : ℝ} (hvw : m.value < w) (hw1 : w < 1)
    (hwreg : ∀ p ∈ f.criticalPoints, f p ≠ w) (hvreg : ∀ p ∈ f.criticalPoints, f p ≠ m.value)
    (hfi : w < f (m.high i))
    (hbelow : ∀ z ∈ f.criticalPoints, Rearrange.Link ξ z (m.high j) → f z < m.value)
    (S' : C(HandleSphere (q + 3), m.level.manifold))
    (K : C(unitInterval × HandleSphere (q + 3), c.total))
    (hK0 : ∀ θ, K (0, θ) = levelPush ξ w (m.level.incl (m.sphere i θ)))
    (hKsp : ∀ l, K (l, m.spherePoint) = K (0, m.spherePoint))
    (hK1 : ∀ θ, K (1, θ) ∈ levelDomain ξ m.value)
    (hKw : ∀ θ, f (K (1, θ)) = w)
    (hS' : ∀ θ, m.level.incl (S' θ) = levelPush ξ m.value (K (1, θ)))
    (hS'sp : S' m.spherePoint = m.sphere i m.spherePoint)
    (hΛ : ∀ G : C(Disc (q + 3), c.total),
      (∀ z, G z ∈ ξ.leftHandSet (m.high i) ∧ w ≤ f (G z)) →
      (∀ θ, G (sphereIncl _ θ) = K (0, θ)) →
      ∃ Λ : C(unitInterval × Disc (q + 3), c.total), (∀ z, Λ (0, z) = G z) ∧
        (∀ l θ, Λ (l, sphereIncl _ θ) = K (l, θ)) ∧
        ∀ z, Λ (1, z) ∈ η.leftHandSet (m.high i) ∧ w ≤ f (Λ (1, z)))
    (hηflow : ∀ θ, ∀ t : unitInterval,
      flow ξ ((t : ℝ) * levelTime ξ m.value (K (1, θ))) (K (1, θ)) ∈ η.leftHandSet (m.high i))
    (Z : Type u) [TopologicalSpace Z] [ContractibleSpace Z] [LocallyPathConnectedSpace Z]
    (Zo : Set Z) (hZo : IsCompact Zo) (Φ : C(Z, c.total))
    (hΦ : ∀ z ∈ Zo, Φ z ∈ levelDomain ξ m.value)
    (H : C(unitInterval × HandleSphere (q + 3), Z)) (W W₀ : Set (HandleSphere (q + 3)))
    (hW : IsOpen W) (hW₀ : IsClosed W₀) (hWW : W₀ ⊆ W) (hWc : IsPreconnected W)
    (θ₀ θh : HandleSphere (q + 3)) (hθ₀ : θ₀ ∈ W)
    (hKH : ∀ t, ∀ θ ∈ W, K (t, θ) = Φ (H (t, θ)))
    (hKfix : ∀ t, ∀ θ ∉ W₀, K (t, θ) = K (0, θ))
    (hHo : ∀ t, ∀ θ ∉ W₀, H (t, θ) ∈ Zo)
    (Q Q₀ Δs : C(HandleSphere (q + 3), Zo)) (hQ : ∀ θ, (Q θ : Z) = H (1, θ))
    (hQ₀ : ∀ θ, (Q₀ θ : Z) = H (0, θ)) (hθh : Q θ₀ = Δs θh)
    (Δ : C(Disc (q + 3), Z)) (hΔ : ∀ θ, Δ (sphereIncl _ θ) = (Δs θ : Z))
    (h₀ : ∀ z, (Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3))) (∅ : Set Zo) Q₀
      (mapsTo_empty _ _)).homologyMap (q + 2) z = 0)
    (h₁ : ∀ z z' : Relative.Homology ℤ (∅ : Set (HandleSphere (q + 3))) (q + 2),
      (∀ y, pointRestriction q y z = ((m.orient i).sign y : ℤ) • chartClass q y) →
      (∀ y, pointRestriction q y z' = ((m.orient j).sign y : ℤ) • chartClass q y) →
      (Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3))) (∅ : Set Zo) Q
          (mapsTo_empty _ _)).homologyMap (q + 2) z =
        (Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3))) (∅ : Set Zo) Δs
          (mapsTo_empty _ _)).homologyMap (q + 2) z')
    (Mj : C(unitInterval × HandleSphere (q + 3), c.total)) (Dj : C(Disc (q + 3), c.total))
    (hMj0 : ∀ θ, Mj (0, θ) = Dj (sphereIncl _ θ))
    (hMj1 : ∀ θ, Mj (1, θ) = m.level.incl (m.sphere j θ))
    (hMj : ∀ t θ, Mj (t, θ) ∈ ξ.leftHandSet (m.high j) ∧ m.value ≤ f (Mj (t, θ)) ∧
      Mj (t, θ) ∈ levelDomain ξ m.value)
    (hDj : ∀ z, Dj z ∈ ξ.leftHandSet (m.high j) ∧ m.value ≤ f (Dj z))
    (E : C(unitInterval × Disc (q + 3), c.total)) (hE0 : ∀ z, E (0, z) = Dj z)
    (hE1 : ∀ z, E (1, z) = Φ (Δ z))
    (hE : ∀ l θ, E (l, sphereIncl _ θ) ∈ levelDomain ξ m.value)
    (Gp : Path (m.level.incl (m.sphere j θh)) (m.level.incl (S' θ₀)))
    (hpath : ∀ (pM : Path (m.level.incl (m.sphere j θh)) (Dj (sphereIncl _ θh)))
      (pE : Path (Dj (sphereIncl _ θh)) (K (1, θ₀)))
      (up : Path (m.level.incl (S' θ₀)) (K (1, θ₀))),
      (∀ t, pM t = Mj (unitInterval.symm t, θh)) → (∀ t, pE t = E (t, sphereIncl _ θh)) →
      (∀ t : unitInterval, up t = flow ξ ((1 - (t : ℝ)) * levelTime ξ m.value (K (1, θ₀)))
        (K (1, θ₀))) → (pM.trans pE).Homotopic (Gp.trans up))
    (hloop : ∀ (ρi : Path m.spherePoint θ₀) (ρj : Path m.spherePoint θh),
      Path.Homotopic.Quotient.mk (((m.arc i).cast rfl (congrArg m.level.incl hS'sp)).trans
          (ρi.map (m.continuous_incl.comp S'.continuous))) =
        Path.Homotopic.Quotient.mk (((m.arc j).trans
          (ρj.map (m.continuous_incl_sphere j))).trans Gp))
    (ei ej : Relative.Homology ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value}) (q + 3))
    (hei : m.IsCoreClass i ei) (hej : m.IsCoreClass j ej) :
    ∃ (F : C(Disc (q + 3), PathCover x)) (a : Chains ℤ (HandleSphere (q + 3)) (q + 2))
      (d : Chains ℤ (Disc (q + 3)) (q + 3)),
      ((∀ (y : HandleSphere (q + 3)) (ρ : Path m.spherePoint y),
          F (sphereIncl _ y) = ⟨m.level.incl (S' y),
            .mk (((m.arc i).cast rfl (congrArg m.level.incl hS'sp)).trans
              (ρ.map (m.continuous_incl.comp S'.continuous)))⟩) ∧
        ∀ z, (F z).1 ∈ η.leftHandSet (m.high i) ∧ m.value ≤ f (F z).1) ∧
      m.IsSphereCycle i a ∧
      boundary ℤ (q + 2) d = push ℤ (sphereIncl (q + 3)) (q + 2) a ∧
      ∃ h : (Submodule.Quotient.mk (push ℤ F (q + 3) d) :
          (Relative.complex ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value})).M (q + 3)) ∈
            (Relative.complex ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value})).cycles (q + 3),
        ei + ej = (Relative.complex ℤ (coverProj c x ⁻¹' {y | f y ≤ m.value})).cycleClass _ h := by
  have := stronglyLocallyContractibleSpace_total c
  have : PathConnectedSpace c.total := RelativeCobordism.pathConnectedSpace_total
  have hSsc : SimplyConnectedSpace (HandleSphere (q + 3)) :=
    simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)
  have hSpc : PathConnectedSpace (HandleSphere (q + 3)) := pathConnectedSpace_handleSphere (q + 1)
  have hcov : IsCoveringMap (coverProj c x) :=
    (isQuotientCoveringMap_pathCover (x₀ := x)).isCoveringMap
  set sp := m.spherePoint with hsp
  set v := m.value with hv
  have hv0 : 0 < v := m.value_pos
  have hvI : v ∈ Ioo (0 : ℝ) 1 := ⟨hv0, hvw.trans hw1⟩
  obtain ⟨Fi, ai, di, hFi, hai, hdi, hci, rfl⟩ := hei
  obtain ⟨Fj, aj, dj, hFj, haj, hdj, hcj, rfl⟩ := hej
  set S0 : C(HandleSphere (q + 3), c.total) :=
    ⟨fun θ => m.level.incl (m.sphere i θ), m.continuous_incl_sphere i⟩ with hS0
  have hS0v : ∀ θ, f (S0 θ) = v := fun θ => by
    have h : m.level.incl (m.sphere i θ) ∈ f.toFun ⁻¹' {m.value} :=
      m.level.range_eq ▸ mem_range_self _
    exact h
  have hFiS : ∀ θ, (Fi (sphereIncl _ θ)).1 = S0 θ := fun θ => by
    rw [hFi.1 θ (PathConnectedSpace.somePath sp θ)]
    rfl
  have hpi : m.high i ∈ f.criticalPoints :=
    (m.range_high ▸ mem_range_self i : m.high i ∈ ξ.criticalOfIndex (q + 3)).1
  have hlow : ∀ y ∈ ξ.leftHandSet (m.high i), v ≤ f y → f y ≤ w → y ∈ levelDomain ξ w := by
    intro y hy h1 h2
    have h01 : f y ∈ Ioo (0 : ℝ) 1 := ⟨hv0.trans_le h1, h2.trans_lt hw1⟩
    refine ⟨h01, ?_⟩
    have hlim : Tendsto (fun t => f (flow ξ t y)) atTop (𝓝 (f (m.high i))) :=
      (f.contMDiff.continuous.tendsto _).comp ((mem_leftHandSet_iff ξ h01 hpi).1 hy)
    obtain ⟨T, hT, hT0⟩ := ((hlim.eventually (lt_mem_nhds hfi)).and
      (eventually_ge_atTop (0 : ℝ))).exists
    have h0 : f (flow ξ 0 y) ≤ w := by rwa [flow_zero]
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc hT0
      (f.contMDiff.continuous.comp (continuous_flow_time ξ y)).continuousOn ⟨h0, hT.le⟩
    exact ⟨t, ht⟩
  have hFic : Continuous fun z => (Fi z).1 := (coverProj c x).continuous.comp Fi.continuous
  have hfFi : Continuous fun z => f (Fi z).1 := f.contMDiff.continuous.comp hFic
  set T0 : Disc (q + 3) → ℝ := fun z =>
    if f (Fi z).1 ≤ w then levelTime ξ w (Fi z).1 else 0 with hT0def
  have hT0 : Continuous T0 := by
    have htop : ∀ z, f (Fi z).1 = w → levelTime ξ w (Fi z).1 = 0 := fun z h =>
      levelTime_eq hwreg (h.symm ▸ ⟨hv0.trans hvw, hw1⟩) (by rw [flow_zero, h])
    have e : T0 = fun z => if f (Fi z).1 ≤ w then levelTime ξ w (Fi z).1 else 0 := rfl
    rw [e]
    refine continuous_if_le hfFi continuous_const ?_ continuousOn_const fun z h => htop z h
    exact (continuousOn_levelTime hwreg).comp hFic.continuousOn fun z hz =>
      hlow _ (hFi.2 z).1 (hFi.2 z).2 hz
  set GH : C(unitInterval × Disc (q + 3), c.total) :=
    ⟨fun p => flow ξ ((p.1 : ℝ) * T0 p.2) (Fi p.2).1,
      (continuous_flow ξ).comp (((continuous_subtype_val.comp continuous_fst).mul
        (hT0.comp continuous_snd)).prodMk (hFic.comp continuous_snd))⟩ with hGH
  have hGH0 : ∀ z, GH (0, z) = coverProj c x (Fi z) := fun z => by
    change flow ξ (((0 : unitInterval) : ℝ) * T0 z) (Fi z).1 = (Fi z).1
    rw [Set.Icc.coe_zero, zero_mul, flow_zero]
  set G : C(Disc (q + 3), c.total) := GH.comp ⟨fun z => ((1 : unitInterval), z), by fun_prop⟩
    with hGdef
  have hGv : ∀ z, G z = flow ξ (T0 z) (Fi z).1 := fun z => by
    change flow ξ (((1 : unitInterval) : ℝ) * T0 z) (Fi z).1 = _
    rw [Set.Icc.coe_one, one_mul]
  have hGp : ∀ z, G z ∈ ξ.leftHandSet (m.high i) ∧ w ≤ f (G z) := by
    intro z
    have h01 : f (Fi z).1 ∈ Ioo (0 : ℝ) 1 → G z ∈ ξ.leftHandSet (m.high i) := fun h => by
      rw [hGv]
      exact (LevelGroup.flow_mem_leftHandSet_iff ξ h hpi _).2 (hFi.2 z).1
    by_cases h : f (Fi z).1 ≤ w
    · have hd := hlow _ (hFi.2 z).1 (hFi.2 z).2 h
      have e : G z = levelPush ξ w (Fi z).1 := by
        rw [hGv]
        change flow ξ (if _ then _ else _) _ = _
        rw [ite_eq_left h]
        rfl
      refine ⟨h01 hd.1, ?_⟩
      rw [e, apply_levelPush hd]
    · have e : G z = (Fi z).1 := by
        rw [hGv]
        change flow ξ (if _ then _ else _) _ = _
        rw [ite_eq_right h, flow_zero]
      rw [e]
      exact ⟨(hFi.2 z).1, (not_le.1 h).le⟩
  have hS0w : ∀ θ, S0 θ ∈ levelDomain ξ w := fun θ => by
    have h := hlow _ (hFiS θ ▸ (hFi.2 (sphereIncl _ θ)).1) (hS0v θ).ge
      ((hS0v θ).trans_le hvw.le)
    exact h
  have hT0S : ∀ θ, T0 (sphereIncl _ θ) = levelTime ξ w (S0 θ) := fun θ => by
    change (if _ then _ else _) = _
    rw [hFiS, ite_eq_left ((hS0v θ).trans_le hvw.le)]
  have hGHS : ∀ (l : unitInterval) θ, GH (l, sphereIncl _ θ) =
      flow ξ ((l : ℝ) * levelTime ξ w (S0 θ)) (S0 θ) := fun l θ => by
    change flow ξ ((l : ℝ) * T0 (sphereIncl _ θ)) (Fi (sphereIncl _ θ)).1 = _
    rw [hT0S, hFiS]
  have hGS : ∀ θ, G (sphereIncl _ θ) = K (0, θ) := fun θ => by
    change GH (1, sphereIncl _ θ) = _
    rw [hGHS, Set.Icc.coe_one, one_mul, hK0]
    rfl
  obtain ⟨Λ, hΛ0, hΛS, hΛ1⟩ := hΛ G hGp hGS
  have hK1c : Continuous fun θ => K (1, θ) :=
    K.continuous.comp (continuous_const.prodMk continuous_id)
  have hT1 : Continuous fun θ => levelTime ξ v (K (1, θ)) :=
    continuous_levelTime_comp ξ hvreg hK1c hK1
  set M1 : C(unitInterval × HandleSphere (q + 3), c.total) :=
    ⟨fun p => flow ξ ((p.1 : ℝ) * levelTime ξ v (K (1, p.2))) (K (1, p.2)),
      (continuous_flow ξ).comp (((continuous_subtype_val.comp continuous_fst).mul
        (hT1.comp continuous_snd)).prodMk (hK1c.comp continuous_snd))⟩ with hM1
  have hM10 : ∀ θ, M1 (0, θ) = K (1, θ) := fun θ => by
    change flow ξ (((0 : unitInterval) : ℝ) * levelTime ξ v (K (1, θ))) (K (1, θ)) = _
    rw [Set.Icc.coe_zero, zero_mul, flow_zero]
  have hM11 : ∀ θ, M1 (1, θ) = m.level.incl (S' θ) := fun θ => by
    change flow ξ (((1 : unitInterval) : ℝ) * levelTime ξ v (K (1, θ))) (K (1, θ)) = _
    rw [Set.Icc.coe_one, one_mul, hS']
    rfl
  set GT : C(unitInterval × HandleSphere (q + 3), c.total) :=
    ⟨fun p => flow ξ ((p.1 : ℝ) * levelTime ξ w (S0 p.2)) (S0 p.2),
      (continuous_flow ξ).comp (((continuous_subtype_val.comp continuous_fst).mul
        ((continuous_levelTime_comp ξ hwreg S0.continuous hS0w).comp continuous_snd)).prodMk
        (S0.continuous.comp continuous_snd))⟩ with hGT
  have hSIc : Continuous fun p : unitInterval × HandleSphere (q + 3) =>
      (p.1, sphereIncl (q + 3) p.2) :=
    continuous_fst.prodMk ((sphereIncl (q + 3)).continuous.comp continuous_snd)
  set Bs : Set c.total := range GT ∪ range (fun θ => K (1, θ)) ∪ range M1 ∪ range Mj ∪
    range (fun p : unitInterval × HandleSphere (q + 3) => E (p.1, sphereIncl _ p.2)) ∪ Φ '' Zo
    with hBs
  have hBc : IsCompact Bs :=
    ((((isCompact_range GT.continuous).union (isCompact_range hK1c)).union
      (isCompact_range M1.continuous)).union (isCompact_range Mj.continuous)).union
      (isCompact_range (E.continuous.comp hSIc)) |>.union (hZo.image Φ.continuous)
  have hGTd : ∀ p, GT p ∈ levelDomain ξ v := fun p => by
    refine (LevelGroup.flow_mem_levelDomain_iff ξ _ _ _).2 ⟨(hS0v p.2).symm ▸ hvI, 0, ?_⟩
    rw [flow_zero, hS0v]
  have hBd : Bs ⊆ levelDomain ξ v := by
    rintro y (((((⟨p, rfl⟩ | ⟨θ, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨p, rfl⟩) | ⟨z, hz, rfl⟩)
    · exact hGTd p
    · exact hK1 θ
    · exact (LevelGroup.flow_mem_levelDomain_iff ξ _ _ _).2 (hK1 p.2)
    · exact (hMj p.1 p.2).2.2
    · exact hE p.1 p.2
    · exact hΦ z hz
  set A : Set c.total := {y | f y ≤ v} with hA
  set A' : Set c.total := A ∪ Bs with hA'
  set Au : Set (PathCover x) := coverProj c x ⁻¹' A with hAu
  set Au' : Set (PathCover x) := coverProj c x ⁻¹' A' with hAu'
  have hAA : Au ⊆ Au' := preimage_mono subset_union_left
  have hBA : ∀ {a : PathCover x}, a.1 ∈ Bs → a ∈ Au' := fun h => Or.inr h
  obtain ⟨R, hR0, hRA, hR1⟩ := exists_flow_retraction (ξ := ξ) hvreg hBc hBd
  have hinj : Injective ((Relative.inducedMap ℤ Au Au' (ContinuousMap.id (PathCover x))
      fun _ h => hAA h).homologyMap (q + 3)) := by
    set RH : C(unitInterval × PathCover x, c.total) :=
      R.comp ⟨fun p => (p.1, coverProj c x p.2),
        continuous_fst.prodMk ((coverProj c x).continuous.comp continuous_snd)⟩ with hRH
    have h0 : ∀ a, RH (0, a) = coverProj c x (ContinuousMap.id (PathCover x) a) := fun a => hR0 _
    set RL := hcov.liftHomotopy RH (ContinuousMap.id (PathCover x)) h0 with hRL
    have hRLp : ∀ p, coverProj c x (RL p) = RH p := fun p =>
      congrFun (hcov.liftHomotopy_lifts RH (ContinuousMap.id (PathCover x)) h0) p
    refine injective_relative_inclusion hAA RL
      (fun a => hcov.liftHomotopy_zero RH (ContinuousMap.id (PathCover x)) h0 a)
      (fun t a ha => ?_) (fun a ha => ?_) (q + 3)
    · change coverProj c x (RL (t, a)) ∈ A
      rw [hRLp]
      exact hRA t _ ha
    · change coverProj c x (RL (1, a)) ∈ A
      rw [hRLp]
      rcases ha with ha | ha
      · exact hRA 1 _ ha
      · exact (hR1 _ ha).le
  have hGHh0 : ∀ z, GH (0, z) = coverProj c x (Fi z) := hGH0
  set GF := hcov.liftHomotopy GH Fi hGHh0 with hGF
  have hGFp : ∀ p, (GF p).1 = GH p := fun p => congrFun (hcov.liftHomotopy_lifts GH Fi hGHh0) p
  have hGF0 : ∀ z, GF (0, z) = Fi z := fun z => hcov.liftHomotopy_zero GH Fi hGHh0 z
  set Gu : C(Disc (q + 3), PathCover x) := GF.comp ⟨fun z => ((1 : unitInterval), z), by fun_prop⟩
    with hGu
  have hGup : ∀ z, (Gu z).1 = G z := fun z => hGFp (1, z)
  set GuS : C(HandleSphere (q + 3), PathCover x) := Gu.comp (sphereIncl (q + 3)) with hGuS
  have hK0h : ∀ θ, K (0, θ) = coverProj c x (GuS θ) := fun θ => by
    change _ = (Gu (sphereIncl _ θ)).1
    rw [hGup, hGS]
  set KL := hcov.liftHomotopy K GuS hK0h with hKL
  have hKLp : ∀ p, (KL p).1 = K p := fun p => congrFun (hcov.liftHomotopy_lifts K GuS hK0h) p
  have hKL0 : ∀ θ, KL (0, θ) = Gu (sphereIncl _ θ) := fun θ =>
    hcov.liftHomotopy_zero K GuS hK0h θ
  have hΛ0h : ∀ z, Λ (0, z) = coverProj c x (Gu z) := fun z => by
    change _ = (Gu z).1
    rw [hΛ0, hGup]
  set ΛL := hcov.liftHomotopy Λ Gu hΛ0h with hΛL
  have hΛLp : ∀ p, (ΛL p).1 = Λ p := fun p => congrFun (hcov.liftHomotopy_lifts Λ Gu hΛ0h) p
  have hΛL0 : ∀ z, ΛL (0, z) = Gu z := fun z => hcov.liftHomotopy_zero Λ Gu hΛ0h z
  have hΛK : ∀ l θ, ΛL (l, sphereIncl _ θ) = KL (l, θ) := by
    have hc : Continuous fun p : unitInterval × HandleSphere (q + 3) =>
        ΛL (p.1, sphereIncl (q + 3) p.2) := ΛL.continuous.comp hSIc
    have key := hcov.eq_of_comp_eq hc KL.continuous (funext fun p => by
      change (ΛL (p.1, sphereIncl _ p.2)).1 = (KL p).1
      rw [hΛLp, hKLp, hΛS]) (0, sp) (by
        change ΛL (0, sphereIncl _ sp) = KL (0, sp)
        rw [hΛL0, hKL0])
    exact fun l θ => congrFun key (l, θ)
  set F1 : C(Disc (q + 3), PathCover x) := ΛL.comp ⟨fun z => ((1 : unitInterval), z), by fun_prop⟩
    with hF1
  have hF1p : ∀ z, (F1 z).1 = Λ (1, z) := fun z => hΛLp (1, z)
  set F1S : C(HandleSphere (q + 3), PathCover x) := F1.comp (sphereIncl (q + 3)) with hF1S
  have hM1h : ∀ θ, M1 (0, θ) = coverProj c x (F1S θ) := fun θ => by
    change _ = (F1 (sphereIncl _ θ)).1
    rw [hF1p, hΛS, hM10]
  set ML := hcov.liftHomotopy M1 F1S hM1h with hML
  have hMLp : ∀ p, (ML p).1 = M1 p := fun p => congrFun (hcov.liftHomotopy_lifts M1 F1S hM1h) p
  have hML0 : ∀ θ, ML (0, θ) = F1 (sphereIncl _ θ) := fun θ =>
    hcov.liftHomotopy_zero M1 F1S hM1h θ
  have hF1K : ∀ θ, F1 (sphereIncl _ θ) = KL (1, θ) := fun θ => hΛK 1 θ
  have hKLsp : ∀ l, KL (l, sp) = Gu (sphereIncl _ sp) := by
    have hc : Continuous fun l : unitInterval => KL (l, sp) :=
      KL.continuous.comp (continuous_id.prodMk continuous_const)
    have key := hcov.eq_of_comp_eq hc (continuous_const (y := Gu (sphereIncl (q + 3) sp)))
      (funext fun l => by
        change (KL (l, sp)).1 = (Gu (sphereIncl _ sp)).1
        rw [hKLp, hKsp, hGup, hGS]) 0 (hKL0 sp)
    exact congrFun key
  have hMLsp : ML (1, sp) = Fi (sphereIncl _ sp) := by
    have hc : Continuous fun l : unitInterval => ML (l, sp) :=
      ML.continuous.comp (continuous_id.prodMk continuous_const)
    have hc' : Continuous fun l : unitInterval => GF (unitInterval.symm l, sphereIncl (q + 3) sp) :=
      GF.continuous.comp (unitInterval.continuous_symm.prodMk continuous_const)
    have key := hcov.eq_of_comp_eq hc hc' (funext fun l => by
      change (ML (l, sp)).1 = (GF (unitInterval.symm l, sphereIncl _ sp)).1
      rw [hMLp, hGFp, hGHS]
      change flow ξ ((l : ℝ) * levelTime ξ v (K (1, sp))) (K (1, sp)) =
        flow ξ ((1 - (l : ℝ)) * levelTime ξ w (S0 sp)) (S0 sp)
      have e : K (1, sp) = flow ξ (levelTime ξ w (S0 sp)) (S0 sp) := by
        rw [hKsp, hK0]
        rfl
      have et : levelTime ξ v (K (1, sp)) = -levelTime ξ w (S0 sp) :=
        e ▸ levelTime_of_flow (ξ := ξ) hvreg (hS0v sp) _ (e ▸ hK1 sp)
      rw [et, e, flow_flow]
      congr 2
      ring) 0 (by
        rw [hML0, hF1K, hKLsp, unitInterval.symm_zero]
        rfl)
    have h := congrFun key 1
    change ML (1, sp) = GF (unitInterval.symm 1, sphereIncl _ sp) at h
    rw [h, unitInterval.symm_one, hGF0]
  obtain ⟨N, hNG, hNK⟩ := exists_collar_glue Gu KL hKL0
  obtain ⟨F, hFW, hFM⟩ := exists_collar_glue F1 ML hML0
  have htop : ∀ θ : HandleSphere (q + 3), (sphereIncl (q + 3) θ).1 =
      ((1 + ((1 : unitInterval) : ℝ)) / 2) • (θ : EuclideanSpace ℝ (Fin (q + 3))) := fun θ => by
    rw [Set.Icc.coe_one]
    norm_num
    rfl
  have hFS : ∀ θ, F (sphereIncl _ θ) = ML (1, θ) := fun θ => hFM _ 1 θ (htop θ)
  have hNS : ∀ θ, N (sphereIncl _ θ) = KL (1, θ) := fun θ => hNK _ 1 θ (htop θ)
  have hS'c := m.continuous_incl.comp S'.continuous
  have hFb : ∀ (y : HandleSphere (q + 3)) (ρ : Path sp y),
      F (sphereIncl _ y) = ⟨m.level.incl (S' y),
        .mk (((m.arc i).cast rfl (congrArg m.level.incl hS'sp)).trans (ρ.map hS'c))⟩ := by
    intro y ρ
    set Gm : C(HandleSphere (q + 3), PathCover x) :=
      ML.comp ⟨fun θ => ((1 : unitInterval), θ), by fun_prop⟩ with hGm
    have h0 : Gm sp = ⟨m.level.incl (S' sp),
        .mk ((m.arc i).cast rfl (congrArg m.level.incl hS'sp))⟩ := by
      change ML (1, sp) = _
      rw [hMLsp, hFi.1 sp (Path.refl sp)]
      have key : ∀ (z : c.total) (e : z = m.level.incl (m.sphere i sp)),
          (⟨m.level.incl (m.sphere i sp), .mk ((m.arc i).trans
              ((Path.refl sp).map (m.continuous_incl_sphere i)))⟩ : PathCover x) =
            ⟨z, .mk ((m.arc i).cast rfl e)⟩ := by
        intro z e
        subst e
        refine congrArg _ ?_
        exact Path.Homotopic.Quotient.eq.mpr
          ((Path.Homotopic.trans_refl (m.arc i)))
      exact key _ (congrArg m.level.incl hS'sp)
    rw [hFS]
    exact pathCover_lift_apply (x := x) Gm
      ⟨m.level.incl ∘ S', hS'c⟩ (fun θ => (hMLp (1, θ)).trans (hM11 θ)) ρ
      ((m.arc i).cast rfl (congrArg m.level.incl hS'sp)) h0
  have hFz : ∀ z, (F z).1 ∈ η.leftHandSet (m.high i) ∧ v ≤ f (F z).1 := by
    intro z
    by_cases hz : ‖z.1‖ ≤ 1 / 2
    · have h2 : ‖(2 : ℝ) • z.1‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg zero_le_two]
        linarith
      rw [hFW z (discClamp ((2 : ℝ) • z.1)) (discClamp_of_le h2), hF1p]
      exact ⟨(hΛ1 _).1, hvw.le.trans (hΛ1 _).2⟩
    · have hn1 : ‖z.1‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
      have h0 : z.1 ≠ 0 := by
        rw [← norm_pos_iff]
        linarith [not_le.1 hz]
      set t : unitInterval := ⟨2 * ‖z.1‖ - 1, by linarith [not_le.1 hz], by linarith⟩ with ht
      set θ : HandleSphere (q + 3) := collarDirection sp z with hθ
      have e : z.1 = ((1 + (t : ℝ)) / 2) • (θ : EuclideanSpace ℝ (Fin (q + 3))) := by
        rw [show (1 + (t : ℝ)) / 2 = ‖z.1‖ by
          change (1 + (2 * ‖z.1‖ - 1)) / 2 = _
          ring]
        exact (smul_collarDirection sp z h0).symm
      rw [hFM z t θ e, hMLp]
      refine ⟨hηflow θ t, ?_⟩
      have h := value_flow_levelTime_mem hvreg (hK1 θ) t.2
      rw [hKw, uIcc_of_ge hvw.le] at h
      exact h.1
  have hFiA : MapsTo Fi (discSphere (q + 3)) Au := mapsTo_discSphere fun θ => by
    change f (Fi (sphereIncl _ θ)).1 ≤ v
    rw [hFiS, hS0v]
  have hFjA : MapsTo Fj (discSphere (q + 3)) Au := mapsTo_discSphere fun θ => by
    change f (Fj (sphereIncl _ θ)).1 ≤ v
    rw [hFj.1 θ (PathConnectedSpace.somePath sp θ)]
    have h : m.level.incl (m.sphere j θ) ∈ f.toFun ⁻¹' {m.value} :=
      m.level.range_eq ▸ mem_range_self _
    exact h.le
  have hFA : MapsTo F (discSphere (q + 3)) Au := mapsTo_discSphere fun θ => by
    change f (F (sphereIncl _ θ)).1 ≤ v
    rw [hFS, hMLp, hM11]
    have h : m.level.incl (S' θ) ∈ f.toFun ⁻¹' {m.value} := m.level.range_eq ▸ mem_range_self _
    exact h.le
  have hFiA' : MapsTo Fi (discSphere (q + 3)) Au' := fun z hz => hAA (hFiA hz)
  have hFjA' : MapsTo Fj (discSphere (q + 3)) Au' := fun z hz => hAA (hFjA hz)
  have hFA' : MapsTo F (discSphere (q + 3)) Au' := fun z hz => hAA (hFA hz)
  have hGuA : MapsTo Gu (discSphere (q + 3)) Au' := mapsTo_discSphere fun θ => by
    refine hBA ?_
    have e : (Gu (sphereIncl _ θ)).1 = GT (1, θ) := by
      rw [hGup]
      change GH (1, sphereIncl _ θ) = _
      rw [hGHS]
      rfl
    rw [e]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨_, rfl⟩))))
  have hF1A : MapsTo F1 (discSphere (q + 3)) Au' := mapsTo_discSphere fun θ => by
    refine hBA ?_
    rw [hF1p, hΛS]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨θ, rfl⟩))))
  have hNA : MapsTo N (discSphere (q + 3)) Au' := mapsTo_discSphere fun θ => by
    refine hBA ?_
    rw [hNS, hKLp]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨θ, rfl⟩))))
  have hdA := cycle_disc ai di hdi
  have hGi : (Relative.inducedMap ℤ (discSphere (q + 3)) Au' Fi hFiA').homologyMap (q + 3) =
      (Relative.inducedMap ℤ (discSphere (q + 3)) Au' Gu hGuA).homologyMap (q + 3) := by
    refine disc_class_homotopy Fi Gu GF hGF0 (fun z => rfl) (fun l θ => hBA ?_) hFiA' hGuA (q + 3)
    have e : (GF (l, sphereIncl _ θ)).1 = GT (l, θ) := by
      rw [hGFp, hGHS]
      rfl
    rw [e]
    exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨_, rfl⟩))))
  have hmove : (Relative.inducedMap ℤ (discSphere (q + 3)) Au' N hNA).homologyMap (q + 3) =
      (Relative.inducedMap ℤ (discSphere (q + 3)) Au' F1 hF1A).homologyMap (q + 3) := by
    refine disc_class_moving ΛL N F1 KL hΛK (fun z w h => ?_) hNK (fun z => rfl)
      (fun θ => hBA ?_) hNA hF1A (q + 3)
    · rw [hNG z w h, hΛL0]
    · rw [hKLp]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨θ, rfl⟩))))
  have hshr : (Relative.inducedMap ℤ (discSphere (q + 3)) Au' F hFA').homologyMap (q + 3) =
      (Relative.inducedMap ℤ (discSphere (q + 3)) Au' F1 hF1A).homologyMap (q + 3) := by
    refine disc_class_shrink F1 F ML hFW hFM (fun t θ => hBA ?_) hFA' hF1A (q + 3)
    rw [hMLp]
    exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, rfl⟩)))
  have hΦ0 : Φ (H (0, θ₀)) = coverProj c x (KL (0, θ₀)) := by
    change _ = (KL (0, θ₀)).1
    rw [hKLp, hKH 0 θ₀ hθ₀]
  obtain ⟨ΦL, ⟨hΦLb, hΦL⟩, -⟩ := hcov.existsUnique_continuousMap_lifts Φ (H (0, θ₀))
    (KL (0, θ₀)) hΦ0.symm
  have hΦLp : ∀ z, (ΦL z).1 = Φ z := fun z => congrFun hΦL z
  have hKΦ : ∀ t, ∀ θ ∈ W, KL (t, θ) = ΦL (H (t, θ)) := by
    have hc : PreconnectedSpace ((univ : Set unitInterval) ×ˢ W : Set _) :=
      isPreconnected_iff_preconnectedSpace.1 (isPreconnected_univ.prod hWc)
    have h1 : Continuous fun p : ((univ : Set unitInterval) ×ˢ W : Set _) => KL p.1 :=
      KL.continuous.comp continuous_subtype_val
    have h2 : Continuous fun p : ((univ : Set unitInterval) ×ˢ W : Set _) => ΦL (H p.1) :=
      ΦL.continuous.comp (H.continuous.comp continuous_subtype_val)
    have key := hcov.eq_of_comp_eq h1 h2 (funext fun p => by
      change (KL p.1).1 = (ΦL (H p.1)).1
      rw [hKLp, hΦLp]
      exact hKH _ _ p.2.2) ⟨(0, θ₀), mem_univ _, hθ₀⟩ hΦLb.symm
    exact fun t θ hθ => congrFun key ⟨(t, θ), mem_univ _, hθ⟩
  have hKfixL : ∀ t, ∀ θ ∉ W₀, KL (t, θ) = Gu (sphereIncl _ θ) := by
    intro t θ hθ
    have hc : Continuous fun l : unitInterval => KL (l, θ) :=
      KL.continuous.comp (continuous_id.prodMk continuous_const)
    have key := hcov.eq_of_comp_eq hc (continuous_const (y := Gu (sphereIncl (q + 3) θ)))
      (funext fun l => by
        change (KL (l, θ)).1 = (Gu (sphereIncl _ θ)).1
        rw [hKLp, hKfix l θ hθ, hGup, hGS]) 0 (hKL0 θ)
    exact congrFun key t
  have hΦA : MapsTo ΦL Zo Au' := fun z hz => hBA (by
    rw [hΦLp]
    exact Or.inr ⟨z, hz, rfl⟩)
  have hΔA : MapsTo (ΦL.comp Δ) (discSphere (q + 3)) Au' := mapsTo_discSphere fun θ => by
    change ΦL (Δ (sphereIncl _ θ)) ∈ Au'
    rw [hΔ]
    exact hΦA (Δs θ).2
  obtain ⟨hai1, hai2⟩ := hai
  obtain ⟨haj1, haj2⟩ := haj
  have hcoll := collar_class_eq (X := PathCover x) (Z := Z) Au' Zo ai aj hai1 haj1 di dj hdi hdj
    Gu N KL hGuA hNA hKL0 (fun θ => hBA (by
      rw [hKLp]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨θ, rfl⟩)))))) hNG hNK ΦL hΦA H W W₀ hW hW₀ hWW
    hKΦ (fun t θ hθ => hBA (by
      rw [hKfixL t θ hθ]
      have e : (Gu (sphereIncl _ θ)).1 = GT (1, θ) := by
        rw [hGup]
        change GH (1, sphereIncl _ θ) = _
        rw [hGHS]
        rfl
      rw [e]
      exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨_, rfl⟩)))))) hHo Q Q₀ Δs hQ hQ₀ (h₀ _) Δ hΔ
    hΔA (h₁ _ _ hai2 haj2)
  set FjS : C(HandleSphere (q + 3), PathCover x) := Fj.comp (sphereIncl (q + 3)) with hFjS
  set MR : C(unitInterval × HandleSphere (q + 3), c.total) :=
    Mj.comp ⟨fun p => (unitInterval.symm p.1, p.2),
      (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩ with hMR
  have hMRh : ∀ θ, MR (0, θ) = coverProj c x (FjS θ) := fun θ => by
    change Mj (unitInterval.symm 0, θ) = (Fj (sphereIncl _ θ)).1
    rw [unitInterval.symm_zero, hMj1, hFj.1 θ (PathConnectedSpace.somePath sp θ)]
  set RL := hcov.liftHomotopy MR FjS hMRh with hRL
  have hRLp : ∀ p, (RL p).1 = MR p := fun p => congrFun (hcov.liftHomotopy_lifts MR FjS hMRh) p
  have hRL0 : ∀ θ, RL (0, θ) = Fj (sphereIncl _ θ) := fun θ =>
    hcov.liftHomotopy_zero MR FjS hMRh θ
  have hDj1 : Dj (sphereIncl _ sp) = coverProj c x (RL (1, sp)) := by
    change _ = (RL (1, sp)).1
    rw [hRLp]
    change _ = Mj (unitInterval.symm 1, sp)
    rw [unitInterval.symm_one, hMj0]
  obtain ⟨DL, ⟨hDLb, hDL⟩, -⟩ := hcov.existsUnique_continuousMap_lifts Dj
    (sphereIncl (q + 3) sp) (RL (1, sp)) hDj1.symm
  have hDLp : ∀ z, (DL z).1 = Dj z := fun z => congrFun hDL z
  have hDLS : ∀ θ, DL (sphereIncl _ θ) = RL (1, θ) := by
    have h1 : Continuous fun θ => DL (sphereIncl (q + 3) θ) :=
      DL.continuous.comp (sphereIncl (q + 3)).continuous
    have h2 : Continuous fun θ : HandleSphere (q + 3) => RL (1, θ) :=
      RL.continuous.comp (continuous_const.prodMk continuous_id)
    have key := hcov.eq_of_comp_eq h1 h2 (funext fun θ => by
      change (DL (sphereIncl _ θ)).1 = (RL (1, θ)).1
      rw [hDLp, hRLp]
      change _ = Mj (unitInterval.symm 1, θ)
      rw [unitInterval.symm_one, hMj0]) sp hDLb
    exact congrFun key
  set ML' : C(unitInterval × HandleSphere (q + 3), PathCover x) :=
    RL.comp ⟨fun p => (unitInterval.symm p.1, p.2),
      (unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd⟩ with hML'
  have hML'0 : ∀ θ, ML' (0, θ) = DL (sphereIncl _ θ) := fun θ => by
    change RL (unitInterval.symm 0, θ) = _
    rw [unitInterval.symm_zero, hDLS]
  have hML'p : ∀ t θ, (ML' (t, θ)).1 = Mj (t, θ) := fun t θ => by
    change (RL (unitInterval.symm t, θ)).1 = _
    rw [hRLp]
    change Mj (unitInterval.symm (unitInterval.symm t), θ) = _
    rw [unitInterval.symm_symm]
  obtain ⟨Fc, hFcW, hFcM⟩ := exists_collar_glue DL ML' hML'0
  have hFcS : ∀ θ, Fc (sphereIncl _ θ) = Fj (sphereIncl _ θ) := fun θ => by
    rw [hFcM _ 1 θ (htop θ)]
    change RL (unitInterval.symm 1, θ) = _
    rw [unitInterval.symm_one, hRL0]
  have hFcore : m.IsCoreMap j Fc := by
    refine ⟨fun y ρ => (hFcS y).trans (hFj.1 y ρ), fun z => ?_⟩
    by_cases hz : ‖z.1‖ ≤ 1 / 2
    · have h2 : ‖(2 : ℝ) • z.1‖ ≤ 1 := by
        rw [norm_smul, Real.norm_of_nonneg zero_le_two]
        linarith
      rw [hFcW z (discClamp ((2 : ℝ) • z.1)) (discClamp_of_le h2), hDLp]
      exact hDj _
    · have hn1 : ‖z.1‖ ≤ 1 := mem_closedBall_zero_iff.1 z.2
      have h0 : z.1 ≠ 0 := by
        rw [← norm_pos_iff]
        linarith [not_le.1 hz]
      set t : unitInterval := ⟨2 * ‖z.1‖ - 1, by linarith [not_le.1 hz], by linarith⟩ with ht
      have e : z.1 = ((1 + (t : ℝ)) / 2) •
          (collarDirection sp z : EuclideanSpace ℝ (Fin (q + 3))) := by
        rw [show (1 + (t : ℝ)) / 2 = ‖z.1‖ by
          change (1 + (2 * ‖z.1‖ - 1)) / 2 = _
          ring]
        exact (smul_collarDirection sp z h0).symm
      rw [hFcM z t _ e, hML'p]
      exact ⟨(hMj _ _).1, (hMj _ _).2.1⟩
  have hFcA : MapsTo Fc (discSphere (q + 3)) Au := mapsTo_discSphere fun θ => by
    rw [hFcS]
    exact hFjA (by
      change ‖(sphereIncl (q + 3) θ).1‖ = 1
      exact norm_sphere_point θ)
  have hcyc : ∀ (F : C(Disc (q + 3), PathCover x))
      (hF : MapsTo F (discSphere (q + 3)) Au) (a : Chains ℤ (HandleSphere (q + 3)) (q + 2))
      (d : Chains ℤ (Disc (q + 3)) (q + 3))
      (hd : boundary ℤ (q + 2) d = push ℤ (sphereIncl (q + 3)) (q + 2) a),
      ∃ h : (Submodule.Quotient.mk (push ℤ F (q + 3) d) :
          (Relative.complex ℤ Au).M (q + 3)) ∈ (Relative.complex ℤ Au).cycles (q + 3),
        (Relative.complex ℤ Au).cycleClass _ h =
          (Relative.inducedMap ℤ (discSphere (q + 3)) Au F hF).homologyMap (q + 3)
            (discCycleClass a d hd) := by
    intro F hF a d hd
    exact ⟨(Relative.inducedMap ℤ _ _ F hF).maps_cycles (cycle_disc a d hd),
      ((Relative.inducedMap ℤ _ _ F hF).homologyMap_cycleClass (cycle_disc a d hd)).symm⟩
  have hFcA' : MapsTo Fc (discSphere (q + 3)) Au' := fun z hz => hAA (hFcA hz)
  have hDLA : MapsTo DL (discSphere (q + 3)) Au' := mapsTo_discSphere fun θ => by
    refine hBA ?_
    have e : (DL (sphereIncl _ θ)).1 = Mj (0, θ) := by rw [hDLp, hMj0]
    rw [e]
    exact Or.inl (Or.inl (Or.inr ⟨_, rfl⟩))
  have hE0h : ∀ z, E (0, z) = coverProj c x (DL z) := fun z => by
    change _ = (DL z).1
    rw [hE0, hDLp]
  set EL := hcov.liftHomotopy E DL hE0h with hEL
  have hELp : ∀ p, (EL p).1 = E p := fun p => congrFun (hcov.liftHomotopy_lifts E DL hE0h) p
  have hEL0 : ∀ z, EL (0, z) = DL z := fun z => hcov.liftHomotopy_zero E DL hE0h z
  have hEend : ∀ z, EL (1, z) = ΦL (Δ z) := by
    have h1 : Continuous fun z => EL (1, z) :=
      EL.continuous.comp (continuous_const.prodMk continuous_id)
    have hpt : EL (1, sphereIncl _ θh) = ΦL (Δ (sphereIncl _ θh)) := by
      let ρi : Path sp θ₀ := PathConnectedSpace.somePath _ _
      let ρj : Path sp θh := PathConnectedSpace.somePath _ _
      set up : Path (m.level.incl (S' θ₀)) (K (1, θ₀)) :=
        { toFun := fun t => flow ξ ((1 - (t : ℝ)) * levelTime ξ v (K (1, θ₀))) (K (1, θ₀))
          continuous_toFun := (continuous_flow ξ).comp
            (((continuous_const.sub continuous_subtype_val).mul continuous_const).prodMk
              continuous_const)
          source' := by
            rw [Set.Icc.coe_zero, sub_zero, one_mul, hS']
            rfl
          target' := by rw [Set.Icc.coe_one, sub_self, zero_mul, flow_zero] } with hup
      have htop1 : KL (1, θ₀) = ⟨K (1, θ₀), .mk ((((m.arc i).cast rfl
          (congrArg m.level.incl hS'sp)).trans (ρi.map hS'c)).trans up)⟩ := by
        set P : C(unitInterval, PathCover x) :=
          ML.comp ⟨fun t => (unitInterval.symm t, θ₀),
            unitInterval.continuous_symm.prodMk continuous_const⟩ with hP
        have h := pathCover_lift_endpoint
          (((m.arc i).cast rfl (congrArg m.level.incl hS'sp)).trans (ρi.map hS'c)) up P
          (fun t => by
            change (ML (unitInterval.symm t, θ₀)).1 = _
            rw [hMLp]
            change flow ξ (((unitInterval.symm t : unitInterval) : ℝ) *
              levelTime ξ v (K (1, θ₀))) (K (1, θ₀)) = _
            rw [unitInterval.coe_symm_eq]
            rfl)
          (by
            change ML (unitInterval.symm 0, θ₀) = _
            rw [unitInterval.symm_zero, ← hFS]
            exact hFb θ₀ ρi)
        change ML (unitInterval.symm 1, θ₀) = _ at h
        rw [unitInterval.symm_one, hML0, hF1K] at h
        exact h
      set pM : Path (m.level.incl (m.sphere j θh)) (Dj (sphereIncl _ θh)) :=
        { toFun := fun t => Mj (unitInterval.symm t, θh)
          continuous_toFun := Mj.continuous.comp
            (unitInterval.continuous_symm.prodMk continuous_const)
          source' := by rw [unitInterval.symm_zero, hMj1]
          target' := by rw [unitInterval.symm_one, hMj0] } with hpM
      set pE : Path (Dj (sphereIncl _ θh)) (K (1, θ₀)) :=
        { toFun := fun t => E (t, sphereIncl _ θh)
          continuous_toFun := E.continuous.comp (continuous_id.prodMk continuous_const)
          source' := hE0 _
          target' := by
            rw [hE1, hΔ, ← hθh, hQ, ← hKH 1 θ₀ hθ₀] } with hpE
      have hRtop : RL (1, θh) = ⟨Dj (sphereIncl _ θh),
          .mk (((m.arc j).trans (ρj.map (m.continuous_incl_sphere j))).trans pM)⟩ := by
        set P : C(unitInterval, PathCover x) :=
          RL.comp ⟨fun t => (t, θh), continuous_id.prodMk continuous_const⟩ with hP
        exact pathCover_lift_endpoint
          ((m.arc j).trans (ρj.map (m.continuous_incl_sphere j))) pM P
          (fun t => hRLp (t, θh))
          (show RL (0, θh) = _ by
            rw [hRL0]
            exact hFj.1 θh ρj)
      have hEtop : EL (1, sphereIncl _ θh) = ⟨K (1, θ₀),
          .mk ((((m.arc j).trans (ρj.map (m.continuous_incl_sphere j))).trans pM).trans pE)⟩ := by
        set P : C(unitInterval, PathCover x) :=
          EL.comp ⟨fun t => (t, sphereIncl (q + 3) θh), continuous_id.prodMk continuous_const⟩
          with hP
        exact pathCover_lift_endpoint
          (((m.arc j).trans (ρj.map (m.continuous_incl_sphere j))).trans pM) pE P
          (fun t => hELp (t, sphereIncl _ θh))
          (show EL (0, sphereIncl _ θh) = _ by
            rw [hEL0, hDLS]
            exact hRtop)
      have hΦtop : ΦL (Δ (sphereIncl _ θh)) = KL (1, θ₀) := by
        rw [hΔ, ← hθh, hQ, ← hKΦ 1 θ₀ hθ₀]
      rw [hEtop, hΦtop, htop1]
      refine congrArg _ ?_
      have h1 := Path.Homotopic.Quotient.eq.mpr (hpath pM pE up (fun _ => rfl) (fun _ => rfl)
        (fun _ => rfl))
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans] at h1
      rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.trans_assoc, h1,
        Path.Homotopic.Quotient.mk_trans (((m.arc i).cast rfl
          (congrArg m.level.incl hS'sp)).trans (ρi.map hS'c)) up, hloop ρi ρj,
        Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
    have h2 : Continuous fun z => ΦL (Δ z) := ΦL.continuous.comp Δ.continuous
    have key := hcov.eq_of_comp_eq h1 h2 (funext fun z => by
      change (EL (1, z)).1 = (ΦL (Δ z)).1
      rw [hELp, hΦLp, hE1]) (sphereIncl (q + 3) θh) hpt
    exact congrFun key
  have hj1 : (Relative.inducedMap ℤ (discSphere (q + 3)) Au' Fc hFcA').homologyMap (q + 3) =
      (Relative.inducedMap ℤ (discSphere (q + 3)) Au' DL hDLA).homologyMap (q + 3) := by
    refine disc_class_shrink DL Fc ML' hFcW hFcM (fun t θ => hBA ?_) hFcA' hDLA (q + 3)
    rw [hML'p]
    exact Or.inl (Or.inl (Or.inr ⟨_, rfl⟩))
  have hj2 : (Relative.inducedMap ℤ (discSphere (q + 3)) Au' DL hDLA).homologyMap (q + 3) =
      (Relative.inducedMap ℤ (discSphere (q + 3)) Au' (ΦL.comp Δ) hΔA).homologyMap (q + 3) := by
    refine disc_class_homotopy DL (ΦL.comp Δ) EL hEL0 hEend (fun l θ => hBA ?_) hDLA hΔA (q + 3)
    rw [hELp]
    exact Or.inl (Or.inr ⟨(l, θ), rfl⟩)
  obtain ⟨hi1, hi2⟩ := hcyc Fi hFiA ai di hdi
  obtain ⟨hj3, hj4⟩ := hcyc Fj hFjA aj dj hdj
  obtain ⟨hF2, hF3⟩ := hcyc F hFA ai di hdi
  obtain ⟨hc1, hc2⟩ := hcyc Fc hFcA aj dj hdj
  have hjj : (Relative.complex ℤ Au).cycleClass _ hcj =
      (Relative.complex ℤ Au).cycleClass _ hc1 :=
    m.isCoreClass_unique j hbelow ⟨Fj, aj, dj, hFj, ⟨haj1, haj2⟩, hdj, hcj, rfl⟩
      ⟨Fc, aj, dj, hFcore, ⟨haj1, haj2⟩, hdj, hc1, rfl⟩
  refine ⟨F, ai, di, ⟨hFb, hFz⟩, ⟨hai1, hai2⟩, hdi, hF2, ?_⟩
  change (Relative.complex ℤ Au).cycleClass _ hci + (Relative.complex ℤ Au).cycleClass _ hcj =
    (Relative.complex ℤ Au).cycleClass _ hF2
  refine hinj ?_
  have hι : ∀ (F : C(Disc (q + 3), PathCover x)) (hF : MapsTo F (discSphere (q + 3)) Au)
      (hF' : MapsTo F (discSphere (q + 3)) Au') (a) ,
      (Relative.inducedMap ℤ Au Au' (ContinuousMap.id (PathCover x))
          fun _ h => hAA h).homologyMap (q + 3)
        ((Relative.inducedMap ℤ (discSphere (q + 3)) Au F hF).homologyMap (q + 3) a) =
      (Relative.inducedMap ℤ (discSphere (q + 3)) Au' F hF').homologyMap (q + 3) a := by
    intro F hF hF' a
    exact WallSurgery.Odd.relativeMap_comp (discSphere (q + 3)) Au Au' F
      (ContinuousMap.id (PathCover x)) hF (fun _ h => hAA h) (q + 3) a
  rw [map_add, hjj, hi2, hc2, hF3, hι Fi hFiA hFiA', hι Fc hFcA hFcA', hι F hFA hFA', hGi, hj1,
    hj2, hshr, ← hmove]
  exact hcoll.symm

end Novikov.SmoothCobordism.HandleSlide
