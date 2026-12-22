module

public import Novikov.SmoothCobordism.Slide.InverseLowLocal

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

theorem low_translate [ConnectedSpace c.total] {g : c.MorseFunction} {η : g.GradientLikeField}
    (L : LevelCharts η (1 / 4) (ULift.{u} (Fin β)))
    (J : FundamentalGroup c.total x × Fin β → C(modelTotal k (q + 2) L.ε,
      coverProj c x ⁻¹' {y | L.lowered y < 1 / 4 - L.ε}))
    (hJA : ∀ s, MapsTo (J s) (modelSub k (q + 2) L.ε) (sublevelPair (coverProj c x)
      {y | g y < 1 / 4 - L.ε} {y | L.lowered y < 1 / 4 - L.ε}))
    (t : Fin β → C(modelBall k (q + 2) L.ε, PathCover x))
    (hJt : ∀ (a : FundamentalGroup c.total x) j (z : modelTotal k (q + 2) L.ε),
      (J (a, j) z).1 = a • t j ⟨z.1, z.2.1⟩)
    (γ' : Relative.Homology ℤ (modelSub k (q + 2) L.ε) (q + 2))
    (a : FundamentalGroup c.total x) (j : Fin β) :
    translateHom (coverProj c x) coverProj_smul {y | g y < 1 / 4 - L.ε}
        {y | L.lowered y < 1 / 4 - L.ε} (q + 2) a
        ((Relative.inducedMap ℤ _ _ (J (1, j)) (hJA _)).homologyMap (q + 2) γ') =
      (Relative.inducedMap ℤ _ _ (J (a, j)) (hJA _)).homologyMap (q + 2) γ' := by
  have h : (coverTranslate (coverProj c x) coverProj_smul {y | L.lowered y < 1 / 4 - L.ε} a).comp
      (J (1, j)) = J (a, j) :=
    ContinuousMap.ext fun z => Subtype.ext (by
      change a • (J (1, j) z).1 = (J (a, j) z).1
      rw [hJt, hJt, one_smul])
  refine (WallSurgery.Odd.relativeMap_comp _ _ _ _
    (coverTranslate (coverProj c x) coverProj_smul {y | L.lowered y < 1 / 4 - L.ε} a) (hJA _)
    (mapsTo_coverTranslate (coverProj c x) coverProj_smul _ _ a) (q + 2) γ').trans ?_
  exact WallSurgery.Odd.relativeMap_congr _ _ _ _ h _ (hJA _) _ _

theorem sum_crossings {S P H ι : Type*} [AddCommGroup H] [Fintype ι] (Q : ι → Finset (S × P))
    (Z : Finset S) (jθ : Z → ι) (pθ : Z → P) (hθ : ∀ θ : Z, (θ.1, pθ θ) ∈ Q (jθ θ))
    (huniq : ∀ θ j₁ p₁ j₂ p₂, (θ, p₁) ∈ Q j₁ → (θ, p₂) ∈ Q j₂ → j₁ = j₂ ∧ p₁ = p₂)
    (hZ : ∀ θ j p, (θ, p) ∈ Q j → θ ∈ Z) (g : ∀ j, ∀ pr : S × P, pr ∈ Q j → H) :
    ∑ θ ∈ Z.attach, g (jθ θ) (θ.1, pθ θ) (hθ θ) = ∑ j, ∑ pr ∈ (Q j).attach, g j pr.1 pr.2 := by
  rw [Finset.sum_sigma' Finset.univ (fun j => (Q j).attach) fun j pr => g j pr.1 pr.2]
  refine Finset.sum_bij (fun θ _ => ⟨jθ θ, ⟨(θ.1, pθ θ), hθ θ⟩⟩)
    (fun _ _ => Finset.mem_sigma.2 ⟨Finset.mem_univ _, Finset.mem_attach _ _⟩)
    (fun θ₁ _ θ₂ _ h => Subtype.ext (congrArg (fun y => y.2.1.1) h))
    (fun y _ => ?_) (fun _ _ => rfl)
  obtain ⟨j, ⟨⟨θ, p⟩, hy⟩⟩ := y
  set θ' : Z := ⟨θ, hZ θ j p hy⟩ with hθ'
  refine ⟨θ', Finset.mem_attach _ _, ?_⟩
  obtain ⟨e1, e2⟩ := huniq θ _ _ _ _ (hθ θ') hy
  have key : ∀ (j' : ι) (p' : P) (hm : (θ, p') ∈ Q j'), j' = j → p' = p →
      (⟨j', ⟨(θ, p'), hm⟩⟩ : Σ j : ι, Q j) = ⟨j, ⟨(θ, p), hy⟩⟩ := by
    intro j' p' hm ej ep
    subst ej ep
    rfl
  exact key _ _ _ e1 e2

theorem lift_sum_single {π M ι : Type*} [Group π] [AddCommGroup M] (T : π →* Module.End ℤ M)
    (Q : Finset ι) (g : ι → π) (n : ι → ℤ) (v : M) :
    MonoidAlgebra.lift ℤ (Module.End ℤ M) π T (∑ p ∈ Q, MonoidAlgebra.single (g p) (n p)) v =
      ∑ p ∈ Q, n p • T (g p) v := by
  rw [map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [MonoidAlgebra.lift_single, LinearMap.smul_apply]

theorem smul_transport {π M N : Type*} [Group π] [AddCommGroup M] [AddCommGroup N]
    (T : π →* Module.End ℤ M) (F : M →ₗ[ℤ] N) {σ δ lam I : ℤ} (h : σ * δ = lam * I) (g d : π)
    {b₀ b : M} (hb : b = lam • T d b₀) : σ • δ • F (T (g * d) b₀) = F (I • T g b) := by
  subst hb
  rw [smul_smul, h, map_zsmul (T g), ← Module.End.mul_apply, ← map_mul, smul_smul, map_zsmul,
    mul_comm]

theorem low_sum (m : Marking ξ q s α β x) [ConnectedSpace c.total] {g : c.MorseFunction}
    (η : g.GradientLikeField) (hηξ : η.toFun = ξ.toFun)
    (Φ : C(ℝ × PathCover x, PathCover x))
    (hΦp : ∀ t e, coverProj c x (Φ (t, e)) = flow η t (coverProj c x e))
    (hΦs : ∀ (a : FundamentalGroup c.total x) t e, Φ (t, a • e) = a • Φ (t, e))
    (hcov : IsCoveringMap (coverProj c x))
    (L : LevelCharts η (1 / 4) (ULift.{u} (Fin β))) (i : Fin α) (T₁ : ℝ) (hε : L.ε < 1 / 32)
    (F₁ : C(HandleSphere (q + 3), coverProj c x ⁻¹' {y | L.lowered y < 1 / 4 - L.ε}))
    (hF₁v : ∀ θ, (F₁ θ).1 = Φ (-T₁, m.liftedSphere i θ))
    (hlow : ∀ θ, L.lowered (flow η (-T₁) (m.level.incl (m.sphere i θ))) < 1 / 4 - L.ε)
    (hP : ∀ y ∈ range m.low, g y = 1 / 4) (hlowg : ∀ j, m.low j ∈ g.criticalPoints)
    (hcritv : ∀ y ∈ g.criticalPoints, g y < 3 / 4 → y ∈ range m.low)
    (χ : Fin β → Model k (q + 2) → c.total) (hM : ∀ j, IsModel η (χ j) (1 / 4) L.ε)
    (hopenχ : ∀ j, ∀ N ⊆ modelBall k (q + 2) L.ε, IsOpen N → IsOpen (χ j '' N))
    (hinj : ∀ j, InjOn (χ j) (modelBall k (q + 2) L.ε))
    (hinv : ∀ j, ∀ z ∈ modelBall k (q + 2) L.ε, ∃ ζ : c.total → Model k (q + 2),
      ContMDiffAt (cobordismModel (k + 1)) 𝓘(ℝ, Model k (q + 2)) ∞ ζ (χ j z) ∧
        ∀ᶠ z' in 𝓝 z, ζ (χ j z') = z')
    (hlowered : ∀ j, ∀ z ∈ modelBall k (q + 2) L.ε, L.lowered (χ j z) =
      1 / 4 - ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 - bump L.ε (radius z))
    (J : FundamentalGroup c.total x × Fin β → C(modelTotal k (q + 2) L.ε,
      coverProj c x ⁻¹' {y | L.lowered y < 1 / 4 - L.ε}))
    (hJp : ∀ s z, coverProj c x (J s z).1 = χ s.2 z.1)
    (hJA : ∀ s, MapsTo (J s) (modelSub k (q + 2) L.ε) (sublevelPair (coverProj c x)
      {y | g y < 1 / 4 - L.ε} {y | L.lowered y < 1 / 4 - L.ε}))
    (t : Fin β → C(modelBall k (q + 2) L.ε, PathCover x))
    (hJt : ∀ (a : FundamentalGroup c.total x) j (z : modelTotal k (q + 2) L.ε),
      (J (a, j) z).1 = a • t j ⟨z.1, z.2.1⟩)
    (Bl : Fin β → C(HandleSphere (s + 4), PathCover x))
    (hBlp : ∀ j a, coverProj c x (Bl j a) = m.level.incl (m.belt j a))
    (hBl0 : ∀ j, Bl j m.beltPoint = ⟨m.level.incl (m.belt j m.beltPoint),
      (Path.Homotopic.Quotient.mk (m.arc' j)).symm⟩)
    (d : Fin β → FundamentalGroup c.total x)
    (hd : ∀ j p', ∃ w : EuclideanSpace ℝ (Fin (k + 2 - (q + 2))),
      ∃ hw : ((0, w) : Model k (q + 2)) ∈ modelBall k (q + 2) L.ε, ‖w‖ ^ 2 < L.ε / 2 ∧
        χ j (0, w) = flow η (-T₁) (m.level.incl (m.belt j p')) ∧
        Φ (-T₁, Bl j p') = d j • t j ⟨(0, w), hw⟩)
    (Θ : Fin β → m.level.manifold → EuclideanSpace ℝ (Fin (q + 2)))
    (hΘdef : ∀ j y, Θ j y = (invFunOn (χ j) (modelBall k (q + 2) L.ε)
      (flow η (-T₁) (m.level.incl y))).1)
    (hΘ : ∀ j p', ContMDiffAt (manifoldModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) ∞
        (Θ j) (m.belt j p') ∧
      Surjective (mfderiv (manifoldModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) (Θ j)
        (m.belt j p')))
    (hΘ0 : ∀ j p', Θ j (m.belt j p') = 0) (lam : Fin β → ℤˣ)
    (hlam : ∀ j p', ∀ P : (Fin (k + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (s + 3)),
      (∀ v, P ((show EuclideanSpace ℝ (Fin (s + 3)) →L[ℝ] (Fin (k + 1) → ℝ) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3))) (manifoldModel (k + 1)) (m.belt j) p') v)
          = v) →
      ((m.normal j).sign p' : ℤ) * (SignType.sign (frameDet m.model
        (show (Fin (k + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (q + 2)) from
          mfderiv (manifoldModel (k + 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2))) (Θ j)
            (m.belt j p')) P) : ℤ) = lam j)
    {R₀ : ℝ} (hR : 0 < R₀)
    (β₀ : C(Fin (q + 2) → ℝ, HandleHomology.ball (q + 2) L.ε))
    (hβ₀ : ∀ w : Fin (q + 2) → ℝ, ‖w‖ ≤ R₀ → (β₀ w).1 = (chartEquiv q).symm w)
    (hβm : MapsTo β₀ ({0}ᶜ : Set (Fin (q + 2) → ℝ)) (punctured (q + 2) L.ε))
    (γ : Relative.Homology ℤ (annulus (q + 2) L.ε) (q + 2))
    (hap : MapsTo (ContinuousMap.id (HandleHomology.ball (q + 2) L.ε)) (annulus (q + 2) L.ε)
      (punctured (q + 2) L.ε))
    (hγ : (Relative.inducedMap ℤ (annulus (q + 2) L.ε) (punctured (q + 2) L.ε)
        (ContinuousMap.id _) hap).homologyMap (q + 2) γ =
      (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (q + 2) → ℝ)) (punctured (q + 2) L.ε) β₀
        hβm).homologyMap (q + 2) (localStandardClass (q + 2)))
    (hmi : MapsTo (modelInclusion k (q + 2) L.pos) (annulus (q + 2) L.ε)
      (modelSub k (q + 2) L.ε))
    (b : Fin β → Relative.Homology ℤ (sublevelPair (coverProj c x) {y | g y < 1 / 4 - L.ε}
      {y | L.lowered y < 1 / 4 - L.ε}) (q + 2))
    (hb : ∀ j, b j = (lam j : ℤ) • translateHom (coverProj c x) coverProj_smul
      {y | g y < 1 / 4 - L.ε} {y | L.lowered y < 1 / 4 - L.ε} (q + 2) (d j)
      ((Relative.inducedMap ℤ _ _ (J (1, j)) (hJA _)).homologyMap (q + 2)
        ((Relative.inducedMap ℤ (annulus (q + 2) L.ε) (modelSub k (q + 2) L.ε)
          (modelInclusion k (q + 2) L.pos) hmi).homologyMap (q + 2) γ)))
    (hFA : MapsTo F₁ (∅ : Set (HandleSphere (q + 3))) (sublevelPair (coverProj c x)
      {y | g y < 1 / 4 - L.ε} {y | L.lowered y < 1 / 4 - L.ε})) :
    (Relative.inducedMap ℤ _ _ F₁ hFA).homologyMap (q + 2) (orientedSphereClass (m.orient i)) =
      ∑ j, MonoidAlgebra.lift ℤ (Module.End ℤ _) _ (translateHom (coverProj c x) coverProj_smul
        {y | g y < 1 / 4 - L.ε} {y | L.lowered y < 1 / 4 - L.ε} (q + 2)) (m.entry i j) (b j) := by
  have := stronglyLocallyContractibleSpace_total c
  have : PathConnectedSpace c.total := RelativeCobordism.pathConnectedSpace_total
  have hpos := L.pos
  let p := coverProj c x
  let A : Set c.total := {y | g y < 1 / 4 - L.ε}
  let S₃ : Set c.total := {y | L.lowered y < 1 / 4 - L.ε}
  obtain ⟨T, hTdef⟩ : ∃ T : FundamentalGroup c.total x →*
      Module.End ℤ (Relative.Homology ℤ (sublevelPair p A S₃) (q + 2)),
      T = translateHom p coverProj_smul A S₃ (q + 2) := ⟨_, rfl⟩
  let γ' := (Relative.inducedMap ℤ (annulus (q + 2) L.ε) (modelSub k (q + 2) L.ε)
    (modelInclusion k (q + 2) L.pos) hmi).homologyMap (q + 2) γ
  let b₀ : Fin β → Relative.Homology ℤ (sublevelPair p A S₃) (q + 2) := fun j =>
    (Relative.inducedMap ℤ _ _ (J (1, j)) (hJA _)).homologyMap (q + 2) γ'
  have hTb : ∀ (a : FundamentalGroup c.total x) (j : Fin β), T a (b₀ j) =
      (Relative.inducedMap ℤ _ _ (J (a, j)) (hJA _)).homologyMap (q + 2) γ' := fun a j => by
    rw [hTdef]
    exact low_translate L J hJA t hJt γ' a j
  have hgI : ∀ y : m.level.manifold, g (m.level.incl y) ∈ Ioo (0 : ℝ) 1 := fun y => by
    refine (apply_mem_Ioo_iff f g _).mp ?_
    rw [m.value_incl]
    exact ⟨m.value_pos, m.value_lt_one⟩
  have hbeltlim := tendsto_belt m η hηξ hlowg
  have hbeltatt : ∀ j p', m.level.incl (m.belt j p') ∈ attracted η (range m.low) := fun j p' =>
    ⟨m.low j, mem_range_self j, hbeltlim j p'⟩
  have hF₁p : ∀ θ, p (F₁ θ).1 = flow η (-T₁) (m.level.incl (m.sphere i θ)) := fun θ => by
    rw [hF₁v]
    change coverProj c x (Φ (-T₁, m.liftedSphere i θ)) = _
    rw [hΦp, m.proj_liftedSphere]
  have hΘat : ∀ j p', ∃ w : EuclideanSpace ℝ (Fin (k + 2 - (q + 2))),
      ((0, w) : Model k (q + 2)) ∈ modelBall k (q + 2) L.ε ∧ ‖w‖ ^ 2 < L.ε / 2 ∧
        flow η (-T₁) (m.level.incl (m.belt j p')) = χ j (0, w) := by
    intro j p'
    obtain ⟨w, hw, hw2, he, -⟩ := hd j p'
    exact ⟨w, hw, hw2, he.symm⟩
  have hfin : ∀ j, {pr : HandleSphere (q + 3) × HandleSphere (s + 4) |
      m.sphere i pr.1 = m.belt j pr.2}.Finite := fun j =>
    HandleSlide.finite_crossings m.dim_eq (m.isSmoothEmbedding_sphere i)
      (fun z => m.sphere_interior i (mem_range_self z)) (m.isSmoothEmbedding_belt j)
      (fun z => m.belt_interior j (mem_range_self z)) (m.isTransverse i j)
  have hSlp : ∀ a, p (m.liftedSphere i a) = m.level.incl (m.sphere i a) := m.proj_liftedSphere i
  let W₁ : Set c.total := {y | y ∈ S₃ ∧ y ∉ attracted η (range m.low)}
  have hAW : A ⊆ W₁ := by
    intro y (hy : g y < 1 / 4 - L.ε)
    refine ⟨(L.lowered_le y).trans_lt hy, notMem_attracted η hP (s := 0) ?_⟩
    rw [neg_zero, flow_zero]
    linarith
  have hWS : W₁ ⊆ S₃ := fun y hy => hy.1
  have hVAW : Subsingleton (Relative.Homology ℤ (sublevelPair p A W₁) (q + 2)) := by
    have hAo : IsOpen A := isOpen_lt g.contMDiff.continuous continuous_const
    have hAback : ∀ y ∈ A, ∀ t, 0 ≤ t → flow η (-t) y ∈ A := fun y hy t ht => by
      have h := monotone_value_flow η y (neg_nonpos.2 ht)
      simp only [flow_zero] at h
      exact h.trans_lt hy
    refine subsingleton_of_flow_back η p hcov hAo Subset.rfl hAback hAback (fun y hy t ht => ?_)
      (fun y hy => ?_) _
    · refine ⟨?_, fun h => hy.2 ((mem_attracted_flow η _ _ _).1 h)⟩
      have h := lowered_flow_monotone η L y (neg_nonpos.2 ht)
      simp only [flow_zero] at h
      exact h.trans_lt hy.1
    · have hg : g y < 1 / 4 + L.ε := (L.lowered_lt_iff y).1 (lt_trans hy.1 (by linarith))
      exact exists_value_lt η (P := range m.low) (U := 3 / 4) (a := 1 / 4 - L.ε)
        (fun z hz hv => hcritv z hz hv) (by norm_num) (by linarith) hy.2 (by linarith)
  have hatt : ∀ θ, m.level.incl (m.sphere i θ) ∈ attracted η (range m.low) ↔
      ∃ j p', m.sphere i θ = m.belt j p' := by
    intro θ
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, h⟩
      have h' : m.level.incl (m.sphere i θ) ∈ η.rightHandSet (m.low j) :=
        (mem_rightHandSet_iff η (hgI _) (hlowg j)).mpr
          ((h.comp tendsto_neg_atBot_atTop).congr fun t => by
            simp only [Function.comp_apply, neg_neg])
      rw [rightHandSet_congr hηξ] at h'
      have h'' : m.sphere i θ ∈ m.level.incl ⁻¹' ξ.rightHandSet (m.low j) := h'
      rw [← m.range_belt] at h''
      obtain ⟨p', hp'⟩ := h''
      exact ⟨j, p', hp'.symm⟩
    · rintro ⟨j, p', h⟩
      rw [h]
      exact hbeltatt j p'
  have huniq : ∀ θ j₁ p₁ j₂ p₂, m.sphere i θ = m.belt j₁ p₁ → m.sphere i θ = m.belt j₂ p₂ →
      j₁ = j₂ ∧ HEq p₁ p₂ := by
    intro θ j₁ p₁ j₂ p₂ h₁ h₂
    have l₁ := hbeltlim j₁ p₁
    have l₂ := hbeltlim j₂ p₂
    rw [← h₁] at l₁
    rw [← h₂] at l₂
    have hj : j₁ = j₂ := m.low_injective (tendsto_nhds_unique l₁ l₂)
    subst hj
    exact ⟨rfl, heq_of_eq ((m.isSmoothEmbedding_belt j₁).isEmbedding.injective
      (h₁.symm.trans h₂))⟩
  have hlocal : ∀ θ j p' (h : m.sphere i θ = m.belt j p'),
      ∃ ψ : C(Fin (q + 2) → ℝ, HandleSphere (q + 3)), ψ 0 = θ ∧
        (∃ hψ : MapsTo ψ ({0}ᶜ : Set (Fin (q + 2) → ℝ)) ({θ}ᶜ : Set (HandleSphere (q + 3))),
          (Relative.inducedMap ℤ _ _ ψ hψ).homologyMap (q + 2) (localStandardClass (q + 2)) =
            chartClass q θ) ∧
        ∃ hF₁ : MapsTo (F₁.comp ψ) ({0}ᶜ : Set (Fin (q + 2) → ℝ)) (sublevelPair p W₁ S₃),
          ∃ δ : ℤ, ((m.orient i).sign θ : ℤ) * δ = (lam j : ℤ) *
              intersectionSign m.model (m.orient i) (m.normal j) (m.sphere i) θ p' ∧
            (Relative.inducedMap ℤ _ _ (F₁.comp ψ) hF₁).homologyMap (q + 2)
                (localStandardClass (q + 2)) =
              δ • (tripleOut p (Y := S₃) hAW).homologyMap (q + 2)
                (T ((m.crossing i j θ p' h)⁻¹ * d j) (b₀ j)) := by
    intro θ j p' h
    obtain ⟨w₀, hw₀, hw₀2, hwe⟩ := hΘat j p'
    set a : FundamentalGroup c.total x := (m.crossing i j θ p' h)⁻¹ * d j with ha
    have hSl : m.liftedSphere i θ = (m.crossing i j θ p' h)⁻¹ • Bl j p' := by
      have e1 := pathCover_lift_apply (m.liftedSphere i)
        ⟨m.level.incl ∘ m.sphere i, m.continuous_incl_sphere i⟩ hSlp
        (PathConnectedSpace.somePath m.spherePoint θ) (m.arc i) (m.liftedSphere_spherePoint i)
      have e2 := pathCover_lift_apply (Bl j)
        ⟨m.level.incl ∘ m.belt j, m.continuous_incl_belt j⟩ (hBlp j)
        (PathConnectedSpace.somePath p' m.beltPoint).symm (m.arc' j).symm
        (by rw [hBl0, Path.Homotopic.Quotient.mk_symm]; rfl)
      rw [e1, e2]
      exact smul_crossing (m.arc i)
        ((PathConnectedSpace.somePath m.spherePoint θ).map (m.continuous_incl_sphere i))
        ((PathConnectedSpace.somePath p' m.beltPoint).map (m.continuous_incl_belt j))
        (congrArg m.level.incl h) (m.arc' j)
    have hJ₀ : ∀ z : modelTotal k (q + 2) L.ε, z.1 = (0, w₀) →
        (F₁ θ).1 = (J (a, j) z).1 := by
      intro z hz
      obtain ⟨w₁, hw₁, -, hwe₁, hΦB⟩ := hd j p'
      have e0 : ((0, w₁) : Model k (q + 2)) = (0, w₀) :=
        hinj j hw₁ hw₀ (hwe₁.trans hwe)
      have e5 : (⟨z.1, z.2.1⟩ : modelBall k (q + 2) L.ε) = ⟨(0, w₁), hw₁⟩ :=
        Subtype.ext (hz.trans e0.symm)
      rw [hJt, e5, hF₁v, hSl, hΦs, hΦB, ha, mul_smul]
    obtain ⟨ψ, hψ0, hψ, hF₁m, δ, hδ, hδc⟩ := low_local m η p hcov L i T₁ F₁
      hF₁p hlow hP j (hM j) (hopenχ j) (hinj j) (hinv j) (hlowered j)
      (J (a, j)) (hJp (a, j)) (hJA _) θ p' h w₀ hw₀2 hwe hJ₀ (Θ j) (hΘdef j) (hΘ j p').1
      (hΘ j p').2 (hΘ0 j) (lam j) (hlam j p') hR β₀
      hβ₀ hβm γ hap hγ hmi hAW
    refine ⟨ψ, hψ0, hψ, hF₁m, δ, hδ, hδc.trans ?_⟩
    rw [hTb]
  classical
  let Z : Finset (HandleSphere (q + 3)) :=
    Finset.univ.biUnion fun j => (hfin j).toFinset.image Prod.fst
  have hZ : ∀ θ, θ ∈ Z ↔ ∃ j p', m.sphere i θ = m.belt j p' := by
    intro θ
    change θ ∈ Finset.univ.biUnion (fun j => (hfin j).toFinset.image Prod.fst) ↔ _
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
      Set.Finite.mem_toFinset]
    constructor
    · rintro ⟨j, pr, hpr, rfl⟩
      exact ⟨j, pr.2, hpr⟩
    · rintro ⟨j, p', h⟩
      exact ⟨j, (θ, p'), h, rfl⟩
  choose jθ pθ hθ using fun θ : Z => (hZ θ.1).1 θ.2
  choose ψ hψ0 hψ hF₁m δ hδ hδc using fun θ : Z => hlocal θ.1 (jθ θ) (pθ θ) (hθ θ)
  choose hψm hψc using hψ
  let Ψ : HandleSphere (q + 3) → C(Fin (q + 2) → ℝ, HandleSphere (q + 3)) := fun θ =>
    if h : θ ∈ Z then ψ ⟨θ, h⟩ else sphereChart q θ
  have eΨ : ∀ θ : Z, Ψ θ.1 = ψ θ := fun θ => dite_eq_left θ.2
  have hFZ : MapsTo F₁ (↑Z : Set (HandleSphere (q + 3)))ᶜ (sublevelPair p W₁ S₃) := by
    intro θ hθZ
    refine ⟨(F₁ θ).2, fun h => hθZ ((hZ θ).2 ((hatt θ).1 ?_))⟩
    change p (F₁ θ).1 ∈ attracted η (range m.low) at h
    rwa [hF₁p, mem_attracted_flow] at h
  let z := orientedSphereClass (m.orient i)
  have hsum := inducedMap_eq_sum_local (n := q + 1) (S := HandleSphere (q + 3))
    (fun y => ⟨⟨sphereChart q y, isOpenEmbedding_sphereChart q y⟩, 0, sphereChart_zero q y⟩)
    F₁ (sublevelPair p W₁ S₃) Z hFZ z Ψ
    (fun θ hθZ => by rw [eΨ ⟨θ, hθZ⟩]; exact hψ0 _)
    (fun θ hθZ v hv => by
      by_contra h0
      rw [eΨ ⟨θ, hθZ⟩] at hv
      have h1 := (hF₁m ⟨θ, hθZ⟩ h0).2
      change p (F₁ (ψ ⟨θ, hθZ⟩ v)).1 ∉ attracted η (range m.low) at h1
      rw [hF₁p, mem_attracted_flow, hatt] at h1
      exact h1 ((hZ _).1 hv))
    (fun θ hθZ => by rw [eΨ ⟨θ, hθZ⟩]; exact hψm _)
    (fun θ => ((m.orient i).sign θ : ℤ))
    (fun θ hθZ => by
      refine ((exists_orientedSphereClass (m.orient i)).choose_spec.2 θ).trans ?_
      refine congrArg _ ((hψc ⟨θ, hθZ⟩).symm.trans ?_)
      exact WallSurgery.Odd.relativeMap_congr _ _ _ _ (eΨ ⟨θ, hθZ⟩).symm _ _ _ _)
    (fun θ hθZ => by rw [eΨ ⟨θ, hθZ⟩]; exact hF₁m _)
  have hFA : MapsTo F₁ (∅ : Set (HandleSphere (q + 3))) (sublevelPair p A S₃) := mapsTo_empty _ _
  have hF₁sum : (Relative.inducedMap ℤ _ _ F₁ hFA).homologyMap (q + 2) z =
      ∑ θ ∈ Z.attach, intersectionSign m.model (m.orient i) (m.normal (jθ θ)) (m.sphere i)
          θ.1 (pθ θ) •
        T (m.crossing i (jθ θ) θ.1 (pθ θ) (hθ θ))⁻¹ (b (jθ θ)) := by
    refine injective_tripleOut p hAW hWS (q + 2) hVAW ?_
    rw [map_sum]
    refine Eq.trans (WallSurgery.Odd.relativeMap_comp _ _ _ F₁ (ContinuousMap.id _) hFA
      (mapsTo_enlarge p hAW) (q + 2) z) (hsum.trans (Finset.sum_congr rfl fun θ _ => ?_))
    have h1 : (Relative.inducedMap ℤ _ _ (F₁.comp (Ψ θ.1))
        (show MapsTo (F₁.comp (Ψ θ.1)) ({0}ᶜ : Set (Fin (q + 2) → ℝ)) (sublevelPair p W₁ S₃) by
          rw [eΨ θ]; exact hF₁m θ)).homologyMap (q + 2) (localStandardClass (q + 2)) =
        δ θ • (tripleOut p (Y := S₃) hAW).homologyMap (q + 2)
          (T ((m.crossing i (jθ θ) θ.1 (pθ θ) (hθ θ))⁻¹ * d (jθ θ)) (b₀ (jθ θ))) :=
      (WallSurgery.Odd.relativeMap_congr _ _ _ _ (by rw [eΨ θ]) _ (hF₁m θ) _ _).trans (hδc θ)
    refine (congrArg _ h1).trans ?_
    have h2 : b (jθ θ) = (lam (jθ θ) : ℤ) • T (d (jθ θ)) (b₀ (jθ θ)) := by
      rw [hTdef]
      exact hb _
    exact smul_transport T _ (hδ θ) _ _ h2
  have hentry : ∀ j, MonoidAlgebra.lift ℤ (Module.End ℤ _) _ T (m.entry i j) (b j) =
      ∑ pr ∈ (hfin j).toFinset.attach,
        intersectionSign m.model (m.orient i) (m.normal j) (m.sphere i) pr.1.1 pr.1.2 •
          T (m.crossing i j pr.1.1 pr.1.2 ((hfin j).mem_toFinset.1 pr.2))⁻¹ (b j) := by
    intro j
    have h1 : m.entry i j = ∑ pr ∈ (hfin j).toFinset.attach,
        MonoidAlgebra.single (m.crossing i j pr.1.1 pr.1.2 ((hfin j).mem_toFinset.1 pr.2))⁻¹
          (intersectionSign m.model (m.orient i) (m.normal j) (m.sphere i) pr.1.1 pr.1.2) := by
      unfold Marking.entry
      rw [finsum_eq_sum_of_support_subset _ (s := (hfin j).toFinset) (fun pr hpr => by
        rw [Finset.mem_coe, Set.Finite.mem_toFinset]
        by_contra hn
        refine hpr ?_
        change (∑ᶠ h : m.sphere i pr.1 = m.belt j pr.2,
          MonoidAlgebra.single (m.crossing i j pr.1 pr.2 h)⁻¹
            (intersectionSign m.model (m.orient i) (m.normal j) (m.sphere i) pr.1 pr.2)) = 0
        rw [finsum_eq_dif]
        exact dite_eq_right hn)]
      rw [← Finset.sum_attach]
      refine Finset.sum_congr rfl fun pr _ => ?_
      rw [finsum_eq_dif]
      exact dite_eq_left ((hfin j).mem_toFinset.1 pr.2)
    exact (congrArg (fun z => MonoidAlgebra.lift ℤ (Module.End ℤ _) _ T z (b j)) h1).trans
      (lift_sum_single T _ _ _ _)
  have hcross := sum_crossings (fun j => (hfin j).toFinset) Z jθ pθ
    (fun θ => (hfin _).mem_toFinset.2 (hθ θ))
    (fun θ j₁ p₁ j₂ p₂ h₁ h₂ => by
      obtain ⟨e1, e2⟩ := huniq θ j₁ p₁ j₂ p₂ ((hfin j₁).mem_toFinset.1 h₁)
        ((hfin j₂).mem_toFinset.1 h₂)
      exact ⟨e1, eq_of_heq e2⟩)
    (fun θ j p' h => (hZ θ).2 ⟨j, p', (hfin j).mem_toFinset.1 h⟩)
    (fun j pr hpr => intersectionSign m.model (m.orient i) (m.normal j) (m.sphere i) pr.1 pr.2 •
      T (m.crossing i j pr.1 pr.2 ((hfin j).mem_toFinset.1 hpr))⁻¹ (b j))
  have hback := Finset.sum_congr (s₁ := Finset.univ) rfl fun j (_ : j ∈ Finset.univ) =>
    (hentry j).symm
  have htotal := (hF₁sum.trans hcross).trans hback
  rw [hTdef] at htotal
  exact htotal

end Novikov.SmoothCobordism.Slide.Inverse
