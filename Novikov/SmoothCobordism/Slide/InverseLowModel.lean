module

public import Novikov.SmoothCobordism.Slide.InverseLowSum

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Matrix
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide.Inverse

open Whitney HandleHomology RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Novikov.Fibering

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {q s α β : ℕ}
  {x : c.total} {f : c.MorseFunction} {ξ : f.GradientLikeField}

theorem exists_low_charts (m : Marking ξ q s α β x) {g : c.MorseFunction}
    (η : g.GradientLikeField) (L : LevelCharts η (1 / 4) (ULift.{u} (Fin β)))
    (hL : ∀ j, L.point j = m.low j.down) (hind : ∀ j, (L.chart j).index = q + 2)
    (hε : L.ε < 1 / 32) (e : ULift.{u} (Fin β) → C(modelBall k (q + 2) L.ε, c.total))
    (hopen : ∀ i, IsOpenEmbedding (e i))
    (hchart : ∀ i z, ∃ w : (L.chart i).domain, HEq w.1 z.1 ∧ (L.chart i).toFun w = e i z) :
    ∃ χ : Fin β → Model k (q + 2) → c.total,
      (∀ j, IsModel η (χ j) (1 / 4) L.ε) ∧ (∀ j, χ j 0 = m.low j) ∧
      (∀ j (z : modelBall k (q + 2) L.ε), χ j z.1 = e ⟨j⟩ z) ∧
      (∀ j, ∀ z ∈ modelBall k (q + 2) L.ε, ∃ ζ : c.total → Model k (q + 2),
        ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ, Model k (q + 2)) ∞ ζ (χ j z) ∧
          ∀ᶠ z' in 𝓝 z, ζ (χ j z') = z') ∧
      (∀ j, ∀ N ⊆ modelBall k (q + 2) L.ε, IsOpen N → IsOpen (χ j '' N)) ∧
      (∀ j, InjOn (χ j) (modelBall k (q + 2) L.ε)) ∧
      ∀ j, ∀ z ∈ modelBall k (q + 2) L.ε, L.lowered (χ j z) =
        1 / 4 - ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 - bump L.ε (radius z) := by
  have hpos := L.pos
  have hmodel : ∀ j : Fin β, ∃ χ : Model k (q + 2) → c.total, IsModel η χ (1 / 4) L.ε ∧
      χ 0 = m.low j ∧ (∀ z : modelBall k (q + 2) L.ε, χ z.1 = e ⟨j⟩ z) ∧
      (∀ z ∈ modelBall k (q + 2) L.ε, ∃ ζ : c.total → Model k (q + 2),
        ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ, Model k (q + 2)) ∞ ζ (χ z) ∧
          ∀ᶠ z' in 𝓝 z, ζ (χ z') = z') := by
    intro j
    obtain ⟨χ, hag, hχ0, hsm, hinv, hfield⟩ := exists_vector_chart η (L.chart ⟨j⟩) (hind ⟨j⟩)
      (modelBall k (q + 2) L.ε) (isOpen_modelBall _ _ _) (e ⟨j⟩) (hchart ⟨j⟩)
    refine ⟨χ, ⟨hpos, by linarith, by linarith, hsm, hfield, fun z hz => ?_⟩, ?_, hag, hinv⟩
    · obtain ⟨e', -, hv, -, -, -, hrel⟩ := exists_modelChart L ⟨j⟩ (hind ⟨j⟩)
      obtain ⟨w₁, h₁, h₁'⟩ := hrel ⟨z, hz⟩
      obtain ⟨w₂, h₂, h₂'⟩ := hchart ⟨j⟩ ⟨z, hz⟩
      have hw : w₁ = w₂ := Subtype.ext (eq_of_heq (h₁.trans h₂.symm))
      rw [hag ⟨z, hz⟩, ← h₂', ← hw, h₁']
      exact hv _
    · rw [hχ0, hL]
  choose χ hM hχ0 hag hinv using hmodel
  have hopenχ : ∀ j, ∀ N ⊆ modelBall k (q + 2) L.ε, IsOpen N → IsOpen (χ j '' N) := by
    intro j N hN hNo
    have h : χ j '' N = e ⟨j⟩ '' (Subtype.val ⁻¹' N) := by
      ext y
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨⟨z, hN hz⟩, hz, (hag j ⟨z, hN hz⟩).symm⟩
      · rintro ⟨z, hz, rfl⟩
        exact ⟨z.1, hz, hag j z⟩
    rw [h]
    exact (hopen ⟨j⟩).isOpenMap _ (hNo.preimage continuous_subtype_val)
  have hinj : ∀ j, InjOn (χ j) (modelBall k (q + 2) L.ε) := by
    intro j a ha b hb h
    have h' : e ⟨j⟩ ⟨a, ha⟩ = e ⟨j⟩ ⟨b, hb⟩ := by
      rw [← hag, ← hag]
      exact h
    exact congrArg Subtype.val ((hopen ⟨j⟩).injective h')
  refine ⟨χ, hM, hχ0, hag, hinv, hopenχ, hinj, fun j z hz => ?_⟩
  obtain ⟨e', -, -, hl, -, -, hrel⟩ := exists_modelChart L ⟨j⟩ (hind ⟨j⟩)
  obtain ⟨w₁, h₁, h₁'⟩ := hrel ⟨z, hz⟩
  obtain ⟨w₂, h₂, h₂'⟩ := hchart ⟨j⟩ ⟨z, hz⟩
  have hw : w₁ = w₂ := Subtype.ext (eq_of_heq (h₁.trans h₂.symm))
  rw [hag j ⟨z, hz⟩, ← h₂', ← hw, h₁']
  exact hl _

theorem low_basis [ConnectedSpace c.total] {g : c.MorseFunction} {η : g.GradientLikeField}
    (L : LevelCharts η (1 / 4) (ULift.{u} (Fin β)))
    (J : FundamentalGroup c.total x × ULift.{u} (Fin β) → C(modelTotal k (q + 2) L.ε,
      coverProj c x ⁻¹' {y | L.lowered y < 1 / 4 - L.ε}))
    (hJA : ∀ s, MapsTo (J s) (modelSub k (q + 2) L.ε) (sublevelPair (coverProj c x)
      {y | g y < 1 / 4 - L.ε} {y | L.lowered y < 1 / 4 - L.ε}))
    (hbij : Bijective (Finsupp.lsum ℤ fun s =>
      (Relative.inducedMap ℤ _ _ (J s) (hJA s)).homologyMap (q + 2)))
    (e : Relative.Homology ℤ (modelSub k (q + 2) L.ε) (q + 2) ≃ₗ[ℤ] ℤ)
    (b : Fin β → Relative.Homology ℤ (sublevelPair (coverProj c x) {y | g y < 1 / 4 - L.ε}
      {y | L.lowered y < 1 / 4 - L.ε}) (q + 2))
    (hb : ∀ (a : FundamentalGroup c.total x) (j : Fin β),
      translateHom (coverProj c x) coverProj_smul {y | g y < 1 / 4 - L.ε}
        {y | L.lowered y < 1 / 4 - L.ε} (q + 2) a (b j) =
      (Relative.inducedMap ℤ _ _ (J (a, ⟨j⟩)) (hJA _)).homologyMap (q + 2) (e.symm 1)) :
    Bijective (Finsupp.linearCombination ℤ fun y : FundamentalGroup c.total x × Fin β =>
      translateHom (coverProj c x) coverProj_smul {y | g y < 1 / 4 - L.ε}
        {y | L.lowered y < 1 / 4 - L.ε} (q + 2) y.1 (b y.2)) := by
  let ev : FundamentalGroup c.total x × Fin β ≃ FundamentalGroup c.total x × ULift.{u} (Fin β) :=
    Equiv.prodCongr (Equiv.refl _) Equiv.ulift.symm
  let M := Finsupp.mapRange.linearEquiv
    (α := FundamentalGroup c.total x × ULift.{u} (Fin β)) e.symm
  have h : ⇑(Finsupp.linearCombination ℤ fun y : FundamentalGroup c.total x × Fin β =>
        translateHom (coverProj c x) coverProj_smul {y | g y < 1 / 4 - L.ε}
          {y | L.lowered y < 1 / 4 - L.ε} (q + 2) y.1 (b y.2)) =
      (Finsupp.lsum ℤ fun s => (Relative.inducedMap ℤ _ _ (J s) (hJA s)).homologyMap (q + 2)) ∘
        M ∘ (Finsupp.domLCongr (R := ℤ) (M := ℤ) ev) := by
    funext v
    refine LinearMap.congr_fun (show Finsupp.linearCombination ℤ (fun y :
        FundamentalGroup c.total x × Fin β => translateHom (coverProj c x) coverProj_smul
          {y | g y < 1 / 4 - L.ε} {y | L.lowered y < 1 / 4 - L.ε} (q + 2) y.1 (b y.2)) =
      (Finsupp.lsum ℤ fun s => (Relative.inducedMap ℤ _ _ (J s) (hJA s)).homologyMap
          (q + 2)) ∘ₗ M.toLinearMap ∘ₗ (Finsupp.domLCongr ev).toLinearMap from ?_) v
    refine Finsupp.lhom_ext fun y n => ?_
    change _ = (Finsupp.lsum ℤ fun s => (Relative.inducedMap ℤ _ _ (J s) (hJA s)).homologyMap
      (q + 2)) (M (Finsupp.domLCongr ev (Finsupp.single y n)))
    rw [Finsupp.linearCombination_single, Finsupp.domLCongr_single,
      Finsupp.mapRange.linearEquiv_apply, Finsupp.mapRange_single, Finsupp.lsum_single, hb]
    have hn : (e.symm : ℤ →ₗ[ℤ] _) n = n • e.symm 1 := by
      rw [← map_zsmul]
      change e.symm n = e.symm (n • 1)
      rw [smul_eq_mul, mul_one]
    change _ = (Relative.inducedMap ℤ _ _ (J (ev y)) (hJA _)).homologyMap (q + 2) (e.symm n)
    rw [show e.symm n = n • e.symm 1 from hn, map_zsmul]
    rfl
  rw [h]
  exact hbij.comp (M.bijective.comp (Finsupp.domLCongr ev).bijective)

theorem exists_belt_lifts (m : Marking ξ q s α β x) [ConnectedSpace c.total]
    (hcov : IsCoveringMap (coverProj c x)) :
    ∃ Bl : Fin β → C(HandleSphere (s + 4), PathCover x),
      (∀ j a, coverProj c x (Bl j a) = m.level.incl (m.belt j a)) ∧
        ∀ j, Bl j m.beltPoint = ⟨m.level.incl (m.belt j m.beltPoint),
          (Path.Homotopic.Quotient.mk (m.arc' j)).symm⟩ := by
  have := stronglyLocallyContractibleSpace_total c
  have : SimplyConnectedSpace (HandleSphere (s + 4)) :=
    simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)
  have : LocallyPathConnectedSpace (HandleSphere (s + 4)) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin (s + 3))) _
  have hBlex : ∀ j, ∃ S : C(HandleSphere (s + 4), PathCover x),
      (∀ a, coverProj c x (S a) = m.level.incl (m.belt j a)) ∧
        S m.beltPoint = ⟨m.level.incl (m.belt j m.beltPoint),
          (Path.Homotopic.Quotient.mk (m.arc' j)).symm⟩ := by
    intro j
    obtain ⟨S, ⟨h₀, hS⟩, -⟩ := hcov.existsUnique_continuousMap_lifts
      ⟨m.level.incl ∘ m.belt j, m.continuous_incl_belt j⟩ m.beltPoint
      ⟨m.level.incl (m.belt j m.beltPoint), (Path.Homotopic.Quotient.mk (m.arc' j)).symm⟩ rfl
    exact ⟨S, fun a => congrFun hS a, h₀⟩
  choose Bl hBlp hBl0 using hBlex
  exact ⟨Bl, hBlp, hBl0⟩

theorem exists_belt_decks (m : Marking ξ q s α β x) [ConnectedSpace c.total] {g : c.MorseFunction}
    (η : g.GradientLikeField) (hηξ : η.toFun = ξ.toFun)
    (hlowg : ∀ j, m.low j ∈ g.criticalPoints) (hP : ∀ y ∈ range m.low, g y = 1 / 4)
    (hp : IsQuotientCoveringMap (coverProj c x) (FundamentalGroup c.total x))
    (Φ : C(ℝ × PathCover x, PathCover x))
    (hΦp : ∀ t e, coverProj c x (Φ (t, e)) = flow η t (coverProj c x e)) {ε : ℝ}
    (χ : Fin β → Model k (q + 2) → c.total) (hM : ∀ j, IsModel η (χ j) (1 / 4) ε)
    (hχ0 : ∀ j, χ j 0 = m.low j)
    (hopenχ : ∀ j, ∀ N ⊆ modelBall k (q + 2) ε, IsOpen N → IsOpen (χ j '' N))
    (hinj : ∀ j, InjOn (χ j) (modelBall k (q + 2) ε))
    (e : ULift.{u} (Fin β) → C(modelBall k (q + 2) ε, c.total))
    (hopen : ∀ i, IsOpenEmbedding (e i))
    (hag : ∀ j (z : modelBall k (q + 2) ε), χ j z.1 = e ⟨j⟩ z)
    (t : ULift.{u} (Fin β) → C(modelBall k (q + 2) ε, PathCover x))
    (ht : ∀ i z, coverProj c x (t i z) = e i z)
    (Bl : Fin β → C(HandleSphere (s + 4), PathCover x))
    (hBlp : ∀ j a, coverProj c x (Bl j a) = m.level.incl (m.belt j a)) :
    ∃ (d : Fin β → FundamentalGroup c.total x) (t₁ : ℝ), ∀ j, ∀ t' ≥ t₁,
      ∀ p' : HandleSphere (s + 4), ∃ w : EuclideanSpace ℝ (Fin (k + 2 - (q + 2))),
        ∃ hw : ((0, w) : Model k (q + 2)) ∈ modelBall k (q + 2) ε, ‖w‖ ^ 2 < ε / 2 ∧
          χ j (0, w) = flow η (-t') (m.level.incl (m.belt j p')) ∧
          Φ (-t', Bl j p') = d j • t ⟨j⟩ ⟨(0, w), hw⟩ := by
  have h : ∀ j : Fin β, ∃ (d : FundamentalGroup c.total x) (t₁ : ℝ), ∀ t' ≥ t₁,
      ∀ p' : HandleSphere (s + 4), ∃ w : EuclideanSpace ℝ (Fin (k + 2 - (q + 2))),
        ∃ hw : ((0, w) : Model k (q + 2)) ∈ modelBall k (q + 2) ε, ‖w‖ ^ 2 < ε / 2 ∧
          χ j (0, w) = flow η (-t') (m.level.incl (m.belt j p')) ∧
          Φ (-t', Bl j p') = d • t ⟨j⟩ ⟨(0, w), hw⟩ := fun j =>
    exists_belt_deck (ε := ε) (χ := χ j) m η hηξ hlowg hP hp Φ hΦp j (hM j) (hχ0 j) (hopenχ j)
      (hinj j) (e ⟨j⟩) (hopen ⟨j⟩) (hag j) (t ⟨j⟩) (ht ⟨j⟩) (Bl j) (hBlp j)
  choose d t₁ hd using h
  refine ⟨d, ∑ j, |t₁ j|, fun j t' ht' => hd j t' (le_trans ?_ ht')⟩
  exact (le_abs_self _).trans
    (Finset.single_le_sum (f := fun j => |t₁ j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))

theorem low_frame (m : Marking ξ q s α β x) {g : c.MorseFunction} (η : g.GradientLikeField)
    (hηξ : η.toFun = ξ.toFun) (hgc : g.criticalPoints = f.criticalPoints) (T₁ : ℝ) {ε : ℝ}
    (hlowg : ∀ j, m.low j ∈ g.criticalPoints)
    (χ : Fin β → Model k (q + 2) → c.total) (hM : ∀ j, IsModel η (χ j) (1 / 4) ε)
    (hopenχ : ∀ j, ∀ N ⊆ modelBall k (q + 2) ε, IsOpen N → IsOpen (χ j '' N))
    (hinj : ∀ j, InjOn (χ j) (modelBall k (q + 2) ε))
    (hinv : ∀ j, ∀ z ∈ modelBall k (q + 2) ε, ∃ ζ : c.total → Model k (q + 2),
      ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ, Model k (q + 2)) ∞ ζ (χ j z) ∧
        ∀ᶠ z' in 𝓝 z, ζ (χ j z') = z')
    (hΘat : ∀ j p', ∃ w : EuclideanSpace ℝ (Fin (k + 2 - (q + 2))),
      ((0, w) : Model k (q + 2)) ∈ modelBall k (q + 2) ε ∧
        flow η (-T₁) (m.level.incl (m.belt j p')) = χ j (0, w))
    (Θ : Fin β → m.level.manifold → EuclideanSpace ℝ (Fin (q + 2)))
    (hΘdef : ∀ j y, Θ j y = (invFunOn (χ j) (modelBall k (q + 2) ε)
      (flow η (-T₁) (m.level.incl y))).1) :
    (∀ j p', ContMDiffAt (manifoldModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) ∞
        (Θ j) (m.belt j p') ∧
      Surjective (mfderiv (manifoldModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) (Θ j)
        (m.belt j p'))) ∧
    (∀ j p', Θ j (m.belt j p') = 0) ∧
    ∃ lam : Fin β → ℤˣ, ∀ j p', ∀ P : (Fin (k + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (s + 3)),
      (∀ v, P ((show EuclideanSpace ℝ (Fin (s + 3)) →L[ℝ] (Fin (k + 1) → ℝ) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3))) (manifoldModel (k + 1)) (m.belt j) p') v)
          = v) →
      ((m.normal j).sign p' : ℤ) * (SignType.sign (frameDet m.model
        (show (Fin (k + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2)) from
          mfderiv (manifoldModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) (Θ j)
            (m.belt j p')) P) : ℤ) = lam j := by
  have : SimplyConnectedSpace (HandleSphere (s + 4)) :=
    simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)
  have hbeltlim := tendsto_belt m η hηξ hlowg
  have hyc : ∀ j p', m.level.incl (m.belt j p') ∉ f.criticalPoints := by
    intro j p' h
    have hg' : m.level.incl (m.belt j p') ∈ g.criticalPoints := hgc ▸ h
    have hfix : (fun t => flow η (-t) (m.level.incl (m.belt j p'))) =
        fun _ => m.level.incl (m.belt j p') :=
      funext fun t => η.speedFlow.apply_critical hg' _
    have h' := hbeltlim j p'
    rw [hfix] at h'
    have e' := tendsto_nhds_unique tendsto_const_nhds h'
    have h₁ := m.apply_low_lt j
    rw [← e', m.value_incl] at h₁
    exact h₁.false
  have hΘ : ∀ j p', ContMDiffAt (manifoldModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) ∞
        (Θ j) (m.belt j p') ∧
      Surjective (mfderiv (manifoldModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) (Θ j)
        (m.belt j p')) := by
    intro j p'
    obtain ⟨w, hw, he⟩ := hΘat j p'
    have e : Θ j = fun y => (invFunOn (χ j) (modelBall k (q + 2) ε)
        (flow η (-T₁) (m.level.incl y))).1 := funext (hΘdef j)
    rw [e]
    exact surjective_mfderiv_of_field_coordinate (a := m.value) ⟨m.value_pos, m.value_lt_one⟩ η
      hηξ m.level T₁ (m.belt j p') (hyc j p') (isOpen_modelBall _ _ _) (hopenχ j) (hinj j)
      (hM j).smooth (hinv j) (hM j).field hw he
  have hΘ0 : ∀ j p', Θ j (m.belt j p') = 0 := by
    intro j p'
    obtain ⟨w, hw, he⟩ := hΘat j p'
    rw [hΘdef, he, (hinj j).leftInvOn_invFunOn hw]
  have hframe : ∀ j : Fin β, ∃ lam : ℤˣ, ∀ p', ∀ P : (Fin (k + 1) → ℝ) →L[ℝ]
        EuclideanSpace ℝ (Fin (s + 3)),
      (∀ v, P ((show EuclideanSpace ℝ (Fin (s + 3)) →L[ℝ] (Fin (k + 1) → ℝ) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3))) (manifoldModel (k + 1)) (m.belt j) p') v)
          = v) →
      ((m.normal j).sign p' : ℤ) * (SignType.sign (frameDet m.model
        (show (Fin (k + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2)) from
          mfderiv (manifoldModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) (Θ j)
            (m.belt j p')) P) : ℤ) = lam := by
    intro j
    exact exists_frame_sign (m.belt j) (m.isSmoothEmbedding_belt j).isImmersion.contMDiff
      (fun p' => (m.isSmoothEmbedding_belt j).isImmersion.mfderiv_injective (by simp) p')
      (fun y => m.belt_interior j (mem_range_self y)) (Θ j) (fun y => (hΘ j y).1)
      (hΘ0 j) (fun y => (hΘ j y).2) m.model (m.normal j)
  choose lam hlam using hframe
  exact ⟨hΘ, hΘ0, lam, hlam⟩

theorem low_generator (k q : ℕ) {ε : ℝ} (hpos : 0 < ε) :
    ∃ (R₀ : ℝ) (_ : 0 < R₀) (β₀ : C(Fin (q + 2) → ℝ, HandleHomology.ball (q + 2) ε))
      (_ : ∀ w : Fin (q + 2) → ℝ, ‖w‖ ≤ R₀ → (β₀ w).1 = (chartEquiv q).symm w)
      (hβm : MapsTo β₀ ({0}ᶜ : Set (Fin (q + 2) → ℝ)) (punctured (q + 2) ε))
      (γ : Relative.Homology ℤ (annulus (q + 2) ε) (q + 2))
      (hap : MapsTo (ContinuousMap.id (HandleHomology.ball (q + 2) ε)) (annulus (q + 2) ε)
        (punctured (q + 2) ε))
      (hmi : MapsTo (modelInclusion k (q + 2) hpos) (annulus (q + 2) ε) (modelSub k (q + 2) ε))
      (e : Relative.Homology ℤ (modelSub k (q + 2) ε) (q + 2) ≃ₗ[ℤ] ℤ),
      (Relative.inducedMap ℤ (annulus (q + 2) ε) (punctured (q + 2) ε)
          (ContinuousMap.id _) hap).homologyMap (q + 2) γ =
        (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (q + 2) → ℝ)) (punctured (q + 2) ε) β₀
          hβm).homologyMap (q + 2) (localStandardClass (q + 2)) ∧
      e.symm 1 = (Relative.inducedMap ℤ (annulus (q + 2) ε) (modelSub k (q + 2) ε)
        (modelInclusion k (q + 2) hpos) hmi).homologyMap (q + 2) γ := by
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℝ, R₀ = Real.sqrt ε / (q + 3) := ⟨_, rfl⟩
  have hR : 0 < R₀ := hR₀ ▸ div_pos (Real.sqrt_pos.2 hpos) (by positivity)
  have hball : ∀ v : Fin (q + 2) → ℝ, ‖v‖ ≤ R₀ →
      (chartEquiv q).symm v ∈ HandleHomology.ball (q + 2) ε := by
    intro v hv
    change ‖(chartEquiv q).symm v‖ ^ 2 < 2 * ε
    rw [EuclideanSpace.norm_sq_eq]
    have h₁ : ∀ i, ‖(chartEquiv q).symm v i‖ ^ 2 ≤ R₀ ^ 2 := fun i => by
      have h : ‖v i‖ ≤ R₀ := (norm_le_pi_norm v i).trans hv
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    refine (Finset.sum_le_sum fun i _ => h₁ i).trans_lt ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hR₀, div_pow,
      Real.sq_sqrt hpos.le, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
    push_cast
    have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have h₂ : (q : ℝ) + 2 < 2 * ((q : ℝ) + 3) ^ 2 := by nlinarith
    have := mul_lt_mul_of_pos_right h₂ hpos
    linarith
  let β₀ : C(Fin (q + 2) → ℝ, HandleHomology.ball (q + 2) ε) :=
    ⟨fun v => ⟨(chartEquiv q).symm (ballRetraction (q + 2) R₀ hR v),
        hball _ (norm_ballRetraction_le hR v)⟩,
      ((chartEquiv q).symm.continuous.comp (ballRetraction (q + 2) R₀ hR).continuous).subtype_mk _⟩
  have hβm : MapsTo β₀ ({0}ᶜ : Set (Fin (q + 2) → ℝ)) (punctured (q + 2) ε) := fun v hv h => by
    exact punctureMap_ballRetraction (q + 2) R₀ hR hv ((chartEquiv q).symm.map_eq_zero_iff.1 h)
  have hap : MapsTo (ContinuousMap.id (HandleHomology.ball (q + 2) ε)) (annulus (q + 2) ε)
      (punctured (q + 2) ε) := (quasiIso_annulus (q + 2) hpos).1
  obtain ⟨γ, hγ, e, he⟩ := exists_low_generator k q hpos hR β₀
    (fun v => (chartEquiv q).apply_symm_apply _) hβm hap
  have hmi : MapsTo (modelInclusion k (q + 2) hpos) (annulus (q + 2) ε)
      (modelSub k (q + 2) ε) := (quasiIso_model k (q + 2) hpos).1
  refine ⟨R₀, hR, β₀, fun w hw => ?_, hβm, γ, hap, hmi, e, hγ, he hmi⟩
  change (chartEquiv q).symm (ballRetraction (q + 2) R₀ hR w) = _
  rw [ballRetraction_of_norm_le hR hw]

end Novikov.SmoothCobordism.Slide.Inverse
