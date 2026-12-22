module

public import Novikov.SmoothCobordism.Slide.InverseLowModel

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

theorem low_side_core (m : Marking ξ q s α β x) [ConnectedSpace c.total] {g : c.MorseFunction}
    (η : g.GradientLikeField) (hηξ : η.toFun = ξ.toFun)
    (hgc : g.criticalPoints = f.criticalPoints) (glow : ∀ j, g (m.low j) = 1 / 4)
    (ghigh : ∀ i, g (m.high i) = 3 / 4)
    (hcritv : ∀ y ∈ g.criticalPoints, (y ∈ range m.low ∧ g y = 1 / 4) ∨
      (y ∈ range m.high ∧ g y = 3 / 4) ∨
      ∃ l, q + 4 ≤ l ∧ l ≤ k + 2 ∧ y ∈ η.criticalOfIndex l ∧ g y = 1 - 1 / ((l : ℝ) + 8))
    (Φ : C(ℝ × PathCover x, PathCover x))
    (hΦp : ∀ t e, coverProj c x (Φ (t, e)) = flow η t (coverProj c x e))
    (hΦs : ∀ (a : FundamentalGroup c.total x) t e, Φ (t, a • e) = a • Φ (t, e))
    (L : LevelCharts η (1 / 4) (ULift.{u} (Fin β))) (hL : ∀ j, L.point j = m.low j.down)
    (hind : ∀ j, (L.chart j).index = q + 2) (hε : L.ε < 1 / 32)
    (e : ULift.{u} (Fin β) → C(modelBall k (q + 2) L.ε, c.total))
    (t : ULift.{u} (Fin β) → C(modelBall k (q + 2) L.ε, PathCover x))
    (jj : FundamentalGroup c.total x × ULift.{u} (Fin β) → C(modelTotal k (q + 2) L.ε,
      coverProj c x ⁻¹' {y | L.lowered y < 1 / 4 - L.ε}))
    (hjj : ∀ z, MapsTo (jj z) (modelSub k (q + 2) L.ε) (sublevelPair (coverProj c x)
      {y | g y < 1 / 4 - L.ε} {y | L.lowered y < 1 / 4 - L.ε}))
    (hopen : ∀ i, IsOpenEmbedding (e i))
    (hchart : ∀ i z, ∃ w : (L.chart i).domain, HEq w.1 z.1 ∧ (L.chart i).toFun w = e i z)
    (ht : ∀ i z, coverProj c x (t i z) = e i z)
    (hjt : ∀ (a : FundamentalGroup c.total x) i (z : modelTotal k (q + 2) L.ε),
      (jj (a, i) z).1 = a • t i ⟨z.1, z.2.1⟩)
    (hbij : Bijective (Finsupp.lsum ℤ fun s =>
      (Relative.inducedMap ℤ _ _ (jj s) (hjj s)).homologyMap (q + 2))) :
    ∃ b : Fin β → Relative.Homology ℤ (sublevelPair (coverProj c x) {y | g y < 1 / 4 - L.ε}
        {y | L.lowered y < 1 / 4 - L.ε}) (q + 2),
      IsPairBasis {y | g y < 1 / 4 - L.ε} {y | L.lowered y < 1 / 4 - L.ε} (q + 2) b ∧
      ∀ (i : Fin α) (T : ℝ)
        (F : C(HandleSphere (q + 3), coverProj c x ⁻¹' {y | L.lowered y < 1 / 4 - L.ε}))
        (_ : ∀ a, (F a).1 = Φ (-T, m.liftedSphere i a))
        (hF : MapsTo F (∅ : Set (HandleSphere (q + 3))) (sublevelPair (coverProj c x)
          {y | g y < 1 / 4 - L.ε} {y | L.lowered y < 1 / 4 - L.ε})),
        (Relative.inducedMap ℤ _ _ F hF).homologyMap (q + 2) (orientedSphereClass (m.orient i)) =
          pairSum {y | g y < 1 / 4 - L.ε} {y | L.lowered y < 1 / 4 - L.ε} (q + 2)
            (fun j => m.entry i j) b := by
  have : PathConnectedSpace c.total := RelativeCobordism.pathConnectedSpace_total
  have hp : IsQuotientCoveringMap (coverProj c x) (FundamentalGroup c.total x) :=
    isQuotientCoveringMap_pathCover
  have hcov := hp.isCoveringMap
  have hpos := L.pos
  obtain ⟨χ, hM, hχ0, hag, hinv, hopenχ, hinj, hlowered⟩ :=
    exists_low_charts m η L hL hind hε e hopen hchart
  have hP : ∀ p ∈ range m.low, g p = 1 / 4 := by
    rintro _ ⟨j, rfl⟩
    exact glow j
  have hlowg : ∀ j, m.low j ∈ g.criticalPoints := fun j => by
    have h := L.critical ⟨j⟩
    rwa [hL] at h
  obtain ⟨Bl, hBlp, hBl0⟩ := exists_belt_lifts m hcov
  obtain ⟨d, t₁, hd⟩ := exists_belt_decks m η hηξ hlowg hP hp Φ hΦp (ε := L.ε) χ hM hχ0 hopenχ
    hinj e hopen hag t ht Bl hBlp
  obtain ⟨T₀, hT₀⟩ := exists_low_time m η hηξ hgc ghigh hcritv L hL hε
  obtain ⟨T₁, hT₁⟩ : ∃ T₁ : ℝ, T₁ = max T₀ t₁ := ⟨_, rfl⟩
  have hT₁₀ : T₀ ≤ T₁ := hT₁ ▸ le_max_left _ _
  have hT₁₁ : t₁ ≤ T₁ := hT₁ ▸ le_max_right _ _
  have hdT : ∀ j p', ∃ w : EuclideanSpace ℝ (Fin (k + 2 - (q + 2))),
      ∃ hw : ((0, w) : Model k (q + 2)) ∈ modelBall k (q + 2) L.ε, ‖w‖ ^ 2 < L.ε / 2 ∧
        χ j (0, w) = flow η (-T₁) (m.level.incl (m.belt j p')) ∧
        Φ (-T₁, Bl j p') = d j • t ⟨j⟩ ⟨(0, w), hw⟩ := fun j p' =>
    hd j T₁ hT₁₁ p'
  obtain ⟨R₀, hR, β₀, hβ₀, hβm, γ, hap, hmi, eγ, hγ, heγ⟩ := low_generator k q hpos
  obtain ⟨Θ, hΘdef⟩ : ∃ Θ : Fin β → m.level.manifold → EuclideanSpace ℝ (Fin (q + 2)),
      ∀ j y, Θ j y = (invFunOn (χ j) (modelBall k (q + 2) L.ε)
        (flow η (-T₁) (m.level.incl y))).1 := ⟨_, fun _ _ => rfl⟩
  obtain ⟨hΘ, hΘ0, lam, hlam⟩ := low_frame m η hηξ hgc T₁ (ε := L.ε) hlowg χ hM hopenχ hinj
    hinv (fun j p' => by
      obtain ⟨w, hw, -, he, -⟩ := hdT j p'
      exact ⟨w, hw, he.symm⟩) Θ hΘdef
  let J : FundamentalGroup c.total x × Fin β →
      C(modelTotal k (q + 2) L.ε, coverProj c x ⁻¹' {y | L.lowered y < 1 / 4 - L.ε}) :=
    fun z => jj (z.1, ⟨z.2⟩)
  have hJA : ∀ z, MapsTo (J z) (modelSub k (q + 2) L.ε) (sublevelPair (coverProj c x)
      {y | g y < 1 / 4 - L.ε} {y | L.lowered y < 1 / 4 - L.ε}) := fun z => hjj (z.1, ⟨z.2⟩)
  have hJt : ∀ (a : FundamentalGroup c.total x) j (z : modelTotal k (q + 2) L.ε),
      (J (a, j) z).1 = a • t ⟨j⟩ ⟨z.1, z.2.1⟩ := fun a j z => hjt a ⟨j⟩ z
  have hJp : ∀ z y, coverProj c x (J z y).1 = χ z.2 y.1 := by
    rintro ⟨a, j⟩ y
    rw [hJt, coverProj_smul, ht]
    exact (hag j ⟨y.1, y.2.1⟩).symm
  obtain ⟨b, hb⟩ : ∃ b : Fin β → Relative.Homology ℤ (sublevelPair (coverProj c x)
      {y | g y < 1 / 4 - L.ε} {y | L.lowered y < 1 / 4 - L.ε}) (q + 2),
      ∀ j, b j = (lam j : ℤ) • translateHom (coverProj c x) coverProj_smul
        {y | g y < 1 / 4 - L.ε} {y | L.lowered y < 1 / 4 - L.ε} (q + 2) (d j)
        ((Relative.inducedMap ℤ _ _ (J (1, j)) (hJA _)).homologyMap (q + 2)
          ((Relative.inducedMap ℤ (annulus (q + 2) L.ε) (modelSub k (q + 2) L.ε)
            (modelInclusion k (q + 2) L.pos) hmi).homologyMap (q + 2) γ)) := ⟨_, fun _ => rfl⟩
  refine ⟨b, ?_, ?_⟩
  · obtain ⟨b₀, hb₀⟩ : ∃ b₀ : Fin β → Relative.Homology ℤ (sublevelPair (coverProj c x)
        {y | g y < 1 / 4 - L.ε} {y | L.lowered y < 1 / 4 - L.ε}) (q + 2),
        ∀ j, b₀ j = (Relative.inducedMap ℤ _ _ (J (1, j)) (hJA _)).homologyMap (q + 2)
          (eγ.symm 1) := ⟨_, fun _ => rfl⟩
    have hbasis₀ := low_basis (x := x) L jj hjj hbij eγ b₀ (fun a j => by
      rw [hb₀]
      exact low_translate L J hJA (fun j => t ⟨j⟩) hJt (eγ.symm 1) a j)
    obtain ⟨E, hE⟩ := exists_rescale (translateHom (coverProj c x) coverProj_smul
      {y | g y < 1 / 4 - L.ε} {y | L.lowered y < 1 / 4 - L.ε} (q + 2)) b₀ b d lam fun j => by
        rw [hb, hb₀, heγ]
    have h : ⇑(Finsupp.linearCombination ℤ fun y : FundamentalGroup c.total x × Fin β =>
          translateHom (coverProj c x) coverProj_smul {y | g y < 1 / 4 - L.ε}
            {y | L.lowered y < 1 / 4 - L.ε} (q + 2) y.1 (b y.2)) =
        (Finsupp.linearCombination ℤ fun y : FundamentalGroup c.total x × Fin β =>
          translateHom (coverProj c x) coverProj_smul {y | g y < 1 / 4 - L.ε}
            {y | L.lowered y < 1 / 4 - L.ε} (q + 2) y.1 (b₀ y.2)) ∘ E := funext hE
    unfold IsPairBasis
    rw [h]
    exact hbasis₀.comp E.bijective
  · intro i T' F hF1 hF
    have hmem : ∀ a, coverProj c x (Φ (-T₁, m.liftedSphere i a)) ∈
        {y | L.lowered y < 1 / 4 - L.ε} := fun a => by
      rw [hΦp, m.proj_liftedSphere]
      exact hT₀ T₁ hT₁₀ i a
    let F₁ : C(HandleSphere (q + 3), coverProj c x ⁻¹' {y | L.lowered y < 1 / 4 - L.ε}) :=
      ⟨fun a => ⟨Φ (-T₁, m.liftedSphere i a), hmem a⟩,
        (Φ.continuous.comp (continuous_const.prodMk (m.liftedSphere i).continuous)).subtype_mk _⟩
    have hFA : MapsTo F₁ (∅ : Set (HandleSphere (q + 3))) (sublevelPair (coverProj c x)
        {y | g y < 1 / 4 - L.ε} {y | L.lowered y < 1 / 4 - L.ε}) := mapsTo_empty _ _
    have hsum := low_sum m η hηξ Φ hΦp hΦs hcov L i T₁ hε F₁ (fun _ => rfl)
      (fun θ => hT₀ T₁ hT₁₀ i θ) hP hlowg
      (fun y hy h => by
        rcases hcritv y hy with ⟨h', -⟩ | ⟨-, h'⟩ | ⟨l, hl, -, -, h'⟩
        · exact h'
        · linarith
        · have h₂ : (12 : ℝ) ≤ (l : ℝ) + 8 := by
            have : (4 : ℝ) ≤ l := by exact_mod_cast (show 4 ≤ l by omega)
            linarith
          have h₃ := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 12) h₂
          linarith)
      χ hM hopenχ hinj hinv hlowered J hJp hJA (fun j => t ⟨j⟩) hJt Bl hBlp hBl0 d hdT Θ
      hΘdef hΘ hΘ0 lam hlam hR β₀ hβ₀ hβm γ hap hγ hmi b hb hFA
    have hK : ∀ (a : unitInterval) (y : HandleSphere (q + 3)),
        coverProj c x (Φ (-((1 - (a : ℝ)) * T' + (a : ℝ) * T₁), m.liftedSphere i y)) ∈
          {y | L.lowered y < 1 / 4 - L.ε} := by
      intro a y
      rw [hΦp, m.proj_liftedSphere]
      have h1 : L.lowered (flow η (-T') (m.level.incl (m.sphere i y))) < 1 / 4 - L.ε := by
        have h2 : coverProj c x (F y).1 ∈ {y | L.lowered y < 1 / 4 - L.ε} := (F y).2
        rw [hF1, hΦp, m.proj_liftedSphere] at h2
        exact h2
      have h3 : L.lowered (flow η (-T₁) (m.level.incl (m.sphere i y))) < 1 / 4 - L.ε :=
        hT₀ T₁ hT₁₀ i y
      have ha0 := a.2.1
      have ha1 := a.2.2
      change L.lowered _ < 1 / 4 - L.ε
      rcases le_total T' T₁ with h4 | h4
      · refine lt_of_le_of_lt (lowered_flow_monotone η L _ (neg_le_neg ?_)) h1
        have := mul_le_mul_of_nonneg_left h4 ha0
        linarith
      · refine lt_of_le_of_lt (lowered_flow_monotone η L _ (neg_le_neg ?_)) h3
        have := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 ha1)
        linarith
    let K : ContinuousMap.Homotopy F F₁ :=
      { toFun := fun w => ⟨Φ (-((1 - (w.1 : ℝ)) * T' + (w.1 : ℝ) * T₁),
          m.liftedSphere i w.2), hK w.1 w.2⟩
        continuous_toFun := (Φ.continuous.comp
          ((((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            continuous_const).add ((continuous_subtype_val.comp continuous_fst).mul
              continuous_const)).neg.prodMk
            ((m.liftedSphere i).continuous.comp continuous_snd))).subtype_mk _
        map_zero_left := fun y => Subtype.ext (by
          change Φ (-((1 - ((0 : unitInterval) : ℝ)) * T' + ((0 : unitInterval) : ℝ) * T₁),
            m.liftedSphere i y) = (F y).1
          rw [hF1, Set.Icc.coe_zero]
          congr 2
          ring)
        map_one_left := fun y => Subtype.ext (by
          change Φ (-((1 - ((1 : unitInterval) : ℝ)) * T' + ((1 : unitInterval) : ℝ) * T₁),
            m.liftedSphere i y) = Φ (-T₁, m.liftedSphere i y)
          rw [Set.Icc.coe_one]
          congr 2
          ring) }
    have hsame := LinearMap.congr_fun
      (relative_eq_of_homotopy K (fun _ _ h => h.elim) hF hFA (q + 2))
      (orientedSphereClass (m.orient i))
    exact hsame.trans hsum


end Novikov.SmoothCobordism.Slide.Inverse
