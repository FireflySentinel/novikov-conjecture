module

public import Novikov.SmoothCobordism.Slide.InverseHighGeom

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Matrix
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
  OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide.Inverse

open Whitney HandleHomology RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Novikov.Fibering

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

theorem core_boundary_eq {q s α β : ℕ} {x : c.total} {f : c.MorseFunction}
    {ξ : f.GradientLikeField} (m : Marking ξ q s α β x) {g : c.MorseFunction}
    (η : g.GradientLikeField) (hηξ : η.toFun = ξ.toFun) (hgc : g.criticalPoints = f.criticalPoints)
    (hcritv : ∀ y ∈ g.criticalPoints, (y ∈ range m.low ∧ g y = 1 / 4) ∨
      (y ∈ range m.high ∧ g y = 3 / 4) ∨
      ∃ l, q + 4 ≤ l ∧ l ≤ k + 2 ∧ y ∈ η.criticalOfIndex l ∧ g y = 1 - 1 / ((l : ℝ) + 8))
    {E π : Type u} [TopologicalSpace E] [Group π] [MulAction π E] [ContinuousConstSMul π E]
    (p : C(E, c.total)) (hp : IsQuotientCoveringMap p π) (hπ : ∀ (a : π) y, p (a • y) = p y)
    (Φ : C(ℝ × E, E)) (hΦp : ∀ t e, p (Φ (t, e)) = flow η t (p e)) (hΦ0 : ∀ e, Φ (0, e) = e)
    (i : Fin α) {ε : ℝ} (hε : ε < 1 / 32) {χ : Model k (q + 3) → c.total}
    (hM : IsModel η χ (3 / 4) ε) (hχ0 : χ 0 = m.high i)
    (hχopen : ∀ N ⊆ modelBall k (q + 3) ε, IsOpen N → IsOpen (χ '' N))
    (hχinj : InjOn χ (modelBall k (q + 3) ε)) {r : ℝ} (hr0 : 0 < r) (hr2 : r ^ 2 = 3 * ε / 2)
    (bd : C(HandleSphere (q + 3), p ⁻¹' {y | g y < 3 / 4 - ε}))
    (hbd : ∀ θ, p (bd θ).1 = χ (r • (θ : EuclideanSpace ℝ (Fin (q + 3))), 0))
    (T₁ : ℝ) (Sl : C(HandleSphere (q + 3), E))
    (hSl : ∀ a, p (Sl a) = m.level.incl (m.sphere i a))
    (hT₁ : ∀ a, g (flow η (-T₁) (m.level.incl (m.sphere i a))) < 1 / 2)
    (F : C(HandleSphere (q + 3), p ⁻¹' {y | g y < 3 / 4 - ε}))
    (hF : ∀ a, (F a).1 = Φ (-T₁, Sl a))
    (z : Relative.Homology ℤ (∅ : Set (HandleSphere (q + 3))) (q + 2))
    (hz : ∀ w, ∃ n : ℤ, w = n • z) (hzu : IsUnit (chartCoordinates q m.spherePoint z))
    (A : Set c.total)
    (hbdA : MapsTo bd (∅ : Set (HandleSphere (q + 3)))
      (sublevelPair p A {y | g y < 3 / 4 - ε}))
    (hFA : MapsTo F (∅ : Set (HandleSphere (q + 3)))
      (sublevelPair p A {y | g y < 3 / 4 - ε})) :
    ∃ (a : π) (n : ℤˣ),
      (Relative.inducedMap ℤ (∅ : Set (HandleSphere (q + 3)))
        (sublevelPair p A {y | g y < 3 / 4 - ε}) bd hbdA).homologyMap (q + 2) z =
      (n : ℤ) • translateHom p hπ A {y | g y < 3 / 4 - ε} (q + 2) a
        ((Relative.inducedMap ℤ _ _ F hFA).homologyMap (q + 2) z) := by
  have hpos := hM.pos
  have hcov := hp.isCoveringMap
  have hσc : Continuous fun θ : HandleSphere (q + 3) =>
      χ (r • (θ : EuclideanSpace ℝ (Fin (q + 3))), 0) := by
    have e : (fun θ : HandleSphere (q + 3) =>
        χ (r • (θ : EuclideanSpace ℝ (Fin (q + 3))), 0)) = fun θ => p (bd θ).1 :=
      funext fun θ => (hbd θ).symm
    rw [e]
    exact p.continuous.comp (continuous_subtype_val.comp bd.continuous)
  obtain ⟨τ, h, hh⟩ := core_sphere_homeomorph m η hηξ hgc hcritv i hε hM hχ0 hχopen hχinj hr0
    hr2 hσc
  have : SimplyConnectedSpace (HandleSphere (q + 3)) :=
    simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)
  have : LocallyPathConnectedSpace (HandleSphere (q + 3)) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (q + 2))) _
  have hproj : ∀ θ, p (Φ (τ θ - T₁, (bd θ).1)) = p (F (h θ)).1 := by
    intro θ
    rw [hF, hΦp, hΦp, hbd, hSl, hh, flow_flow, neg_add_eq_sub]
  obtain ⟨a, ha₀⟩ := MulAction.mem_orbit_iff.mp
    (hp.apply_eq_iff_mem_orbit.mp (hproj m.spherePoint))
  have ha : ∀ θ, Φ (τ θ - T₁, (bd θ).1) = a • (F (h θ)).1 := by
    intro θ
    have hc₁ : Continuous fun θ => Φ (τ θ - T₁, (bd θ).1) :=
      Φ.continuous.comp ((τ.continuous.sub continuous_const).prodMk
        (continuous_subtype_val.comp bd.continuous))
    have hc₂ : Continuous fun θ => a • (F (h θ)).1 :=
      (continuous_subtype_val.comp (F.continuous.comp h.continuous)).const_smul a
    exact congrFun (hcov.eq_of_comp_eq hc₁ hc₂ (funext fun θ => by
      change p (Φ (τ θ - T₁, (bd θ).1)) = p (a • (F (h θ)).1)
      rw [hπ]
      exact hproj θ) m.spherePoint ha₀.symm) θ
  obtain ⟨Hc, hHc⟩ : ∃ Hc : C(HandleSphere (q + 3), HandleSphere (q + 3)), ∀ θ, Hc θ = h θ :=
    ⟨⟨h, h.continuous⟩, fun _ => rfl⟩
  obtain ⟨Hi, hHi⟩ : ∃ Hi : C(HandleSphere (q + 3), HandleSphere (q + 3)),
      ∀ θ, Hi θ = h.symm θ := ⟨⟨h.symm, h.symm.continuous⟩, fun _ => rfl⟩
  have h0 : ∀ G : C(HandleSphere (q + 3), HandleSphere (q + 3)),
      MapsTo G (∅ : Set (HandleSphere (q + 3))) ∅ := fun G => mapsTo_empty _ _
  obtain ⟨n₁, hn₁⟩ := hz ((Relative.inducedMap ℤ _ _ Hc (h0 Hc)).homologyMap (q + 2) z)
  obtain ⟨n₂, hn₂⟩ := hz ((Relative.inducedMap ℤ _ _ Hi (h0 Hi)).homologyMap (q + 2) z)
  have hcomp : (Relative.inducedMap ℤ _ _ Hi (h0 Hi)).homologyMap (q + 2)
      ((Relative.inducedMap ℤ _ _ Hc (h0 Hc)).homologyMap (q + 2) z) = z := by
    rw [WallSurgery.Odd.relativeMap_comp _ _ _ Hc Hi (h0 Hc) (h0 Hi)]
    have e : Hi.comp Hc = ContinuousMap.id _ :=
      ContinuousMap.ext fun θ => by
        change Hi (Hc θ) = θ
        rw [hHi, hHc, h.symm_apply_apply]
    exact (WallSurgery.Odd.relativeMap_congr _ _ _ _ e _ (mapsTo_id _) _ _).trans
      (WallSurgery.Odd.relativeMap_id _ _ _ _)
  rw [hn₁, map_zsmul, hn₂, smul_smul] at hcomp
  have hunit : IsUnit n₁ := by
    have h₁ := congrArg (chartCoordinates q m.spherePoint) hcomp
    rw [map_zsmul, zsmul_eq_mul, Int.cast_id] at h₁
    have h₂ : n₁ * n₂ = 1 := by
      refine mul_right_cancel₀ hzu.ne_zero ?_
      rw [one_mul]
      exact h₁
    exact IsUnit.of_mul_eq_one _ h₂
  refine ⟨a, hunit.unit, ?_⟩
  have hTmap : MapsTo ((coverTranslate p hπ {y | g y < 3 / 4 - ε} a).comp (F.comp Hc))
      (∅ : Set (HandleSphere (q + 3))) (sublevelPair p A {y | g y < 3 / 4 - ε}) :=
    mapsTo_empty _ _
  have hpb : ∀ θ, p (bd θ).1 = χ (r • (θ : EuclideanSpace ℝ (Fin (q + 3))), 0) := hbd
  have hσv : ∀ θ : HandleSphere (q + 3),
      g (χ (r • (θ : EuclideanSpace ℝ (Fin (q + 3))), 0)) < 3 / 4 - ε := by
    intro θ
    have h₁ : ‖r • (θ : EuclideanSpace ℝ (Fin (q + 3)))‖ ^ 2 = 3 * ε / 2 := by
      rw [norm_smul, mem_sphere_zero_iff_norm.mp θ.2, mul_one, Real.norm_of_nonneg hr0.le, hr2]
    have h₂ : ((r • (θ : EuclideanSpace ℝ (Fin (q + 3))), 0) : Model k (q + 3)) ∈
        modelBall k (q + 3) ε := by
      rw [mem_modelBall_iff, h₁, norm_zero]
      linarith
    rw [hM.value _ h₂, h₁, norm_zero]
    linarith
  have hhom : ∀ (t : unitInterval) (θ : HandleSphere (q + 3)),
      p (Φ ((t : ℝ) * (τ θ - T₁), (bd θ).1)) ∈ {y : c.total | g y < 3 / 4 - ε} := by
    intro t θ
    change g (p (Φ ((t : ℝ) * (τ θ - T₁), (bd θ).1))) < 3 / 4 - ε
    rw [hΦp, hpb]
    have h₂ : g (flow η (τ θ - T₁) (χ (r • (θ : EuclideanSpace ℝ (Fin (q + 3))), 0))) <
        3 / 4 - ε := by
      have e : flow η (τ θ - T₁) (χ (r • (θ : EuclideanSpace ℝ (Fin (q + 3))), 0)) =
          flow η (-T₁) (m.level.incl (m.sphere i (h θ))) := by
        rw [hh, flow_flow, neg_add_eq_sub]
      rw [e]
      have := hT₁ (h θ)
      linarith
    have ht0 := t.2.1
    have ht1 := t.2.2
    rcases le_total 0 (τ θ - T₁) with hd | hd
    · exact (monotone_value_flow η _ (mul_le_of_le_one_left hd ht1)).trans_lt h₂
    · have h₃ : (t : ℝ) * (τ θ - T₁) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hd
      refine (monotone_value_flow η _ h₃).trans_lt ?_
      change g (flow η 0 (χ (r • (θ : EuclideanSpace ℝ (Fin (q + 3))), 0))) < 3 / 4 - ε
      rw [flow_zero]
      exact hσv θ
  let K : ContinuousMap.Homotopy bd
      ((coverTranslate p hπ {y | g y < 3 / 4 - ε} a).comp (F.comp Hc)) :=
    { toFun := fun w => ⟨Φ ((w.1 : ℝ) * (τ w.2 - T₁), (bd w.2).1), hhom w.1 w.2⟩
      continuous_toFun := (Φ.continuous.comp
        (((continuous_subtype_val.comp continuous_fst).mul
          ((τ.continuous.comp continuous_snd).sub continuous_const)).prodMk
            (continuous_subtype_val.comp (bd.continuous.comp continuous_snd)))).subtype_mk _
      map_zero_left := fun θ => Subtype.ext (by
        change Φ (((0 : unitInterval) : ℝ) * (τ θ - T₁), (bd θ).1) = (bd θ).1
        rw [Set.Icc.coe_zero, zero_mul, hΦ0])
      map_one_left := fun θ => Subtype.ext (by
        change Φ (((1 : unitInterval) : ℝ) * (τ θ - T₁), (bd θ).1) = a • (F (Hc θ)).1
        rw [Set.Icc.coe_one, one_mul, ha, hHc]) }
  have h₁ := inducedMap_empty_of_homotopic ⟨K⟩ (sublevelPair p A {y | g y < 3 / 4 - ε}) hbdA hTmap
    (q + 2) z
  refine h₁.trans ?_
  have h₂ := WallSurgery.Odd.relativeMap_comp (∅ : Set (HandleSphere (q + 3)))
    (sublevelPair p A {y | g y < 3 / 4 - ε}) (sublevelPair p A {y | g y < 3 / 4 - ε})
    (F.comp Hc) (coverTranslate p hπ {y | g y < 3 / 4 - ε} a) (hFA.comp (h0 Hc))
    (mapsTo_coverTranslate p hπ A {y | g y < 3 / 4 - ε} a) (q + 2) z
  refine h₂.symm.trans ?_
  have h₃ := WallSurgery.Odd.relativeMap_comp (∅ : Set (HandleSphere (q + 3)))
    (∅ : Set (HandleSphere (q + 3))) (sublevelPair p A {y | g y < 3 / 4 - ε}) Hc F (h0 Hc) hFA
    (q + 2) z
  rw [← h₃, hn₁, map_zsmul, IsUnit.unit_spec]
  exact map_zsmul (translateHom p hπ A {y | g y < 3 / 4 - ε} (q + 2) a) n₁ _

end Novikov.SmoothCobordism.Slide.Inverse
