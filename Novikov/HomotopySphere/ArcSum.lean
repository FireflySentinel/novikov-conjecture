module

public import Novikov.HomotopySphere.ArcTube
public import Novikov.HomotopySphere.ArcSumClass
public import Novikov.HomotopySphere.ArcSumHomology
public import Novikov.HomotopySphere.DiscTheorem

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter TopologicalSpace CategoryTheory
open scoped Manifold ContDiff unitInterval
open OAI.Topology.SingularHomology

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold IsSmoothOpenEmbedding openUnitBall)

variable {n : ℕ}

theorem hCobordant_of_orientedDiffeomorph {M M' : OrientedHomotopySphere.{u} n}
    (φ : OrientedDiffeomorph M M') : HCobordant M M' := by
  set c := HCobordism.refl M' with hc
  set e : M.space ≃ₜ M'.space := φ.toDiffeomorph.toHomeomorph with he
  refine ⟨{
    total := c.total
    inl := e.toHomotopyEquiv.trans c.inl
    inr := c.inr
    inl_isSmoothEmbedding := ?_
    inr_isSmoothEmbedding := c.inr_isSmoothEmbedding
    disjoint_range := ?_
    boundary_total := ?_
    map_fundamentalClass := ?_ }⟩
  · exact isSmoothEmbedding_comp_diffeomorph c.inl_isSmoothEmbedding φ.toDiffeomorph
  · refine c.disjoint_range.mono_left ?_
    exact range_comp_subset_range e c.inl
  · have h : range (e.toHomotopyEquiv.trans c.inl) = range c.inl := e.surjective.range_comp c.inl
    rw [h]
    exact c.boundary_total
  · have e₁ : TopCat.ofHom (e.toHomotopyEquiv.trans c.inl).toFun =
        TopCat.ofHom ⟨φ.toDiffeomorph, φ.toDiffeomorph.continuous⟩ ≫ TopCat.ofHom c.inl.toFun :=
      rfl
    have hcomp : ∀ {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (z : integralHomology X n),
        integralHomologyMap (f ≫ g) n z = integralHomologyMap g n (integralHomologyMap f n z) := by
      intro X Y Z f g z
      unfold integralHomologyMap
      rw [Functor.map_comp]
      rfl
    rw [e₁, hcomp, φ.map_fundamentalClass]
    exact c.map_fundamentalClass

theorem isLocalDiffeomorph_ballReflect_prod [NeZero n] :
    IsLocalDiffeomorph ((𝓡 n).prod (𝓡∂ 1)) ((𝓡 n).prod (𝓡∂ 1)) ∞
      (Prod.map (ballReflect (n := n)) (id : I → I)) := by
  let φ : openUnitBall n ≃ₘ⟮𝓡 n, 𝓡 n⟯ openUnitBall n :=
    { toFun := ballReflect
      invFun := ballReflect
      left_inv := ballReflect_ballReflect
      right_inv := ballReflect_ballReflect
      contMDiff_toFun := contMDiff_ballReflect
      contMDiff_invFun := contMDiff_ballReflect }
  rintro ⟨v, t⟩
  exact WallSurgery.Normal.isLocalDiffeomorphAt_prodMap (φ.isLocalDiffeomorph v)
    ((Diffeomorph.refl (𝓡∂ 1) I ∞).isLocalDiffeomorph t)

theorem eq_zero_or_one_of_mem_boundary (W : CompactManifold.{u} (manifoldModel (n + 1)))
    (τ : openUnitBall n × I → W)
    (hτ : IsSmoothOpenEmbedding ((𝓡 n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) τ)
    (v : openUnitBall n) (t : I) (h : τ (v, t) ∈ (manifoldModel (n + 1)).boundary W) :
    t = 0 ∨ t = 1 := by
  have k : (v, t) ∈ ((𝓡 n).prod (𝓡∂ 1)).boundary (openUnitBall n × I) :=
    ((hτ.isLocalDiffeomorph (v, t)).isBoundaryPoint_iff (by simp : (∞ : ℕ∞ω) ≠ 0)).2 h
  rw [boundary_product] at k
  exact k.2

theorem exists_hCobordant_connectedSum (hn : 5 ≤ n)
    {M₁ M₁' M₂ : OrientedHomotopySphere.{u} n} (h : HCobordant M₁ M₁') :
    ∃ (P P' : OrientedHomotopySphere.{u} n), Nonempty (ConnectedSum M₁ M₂ P) ∧
      Nonempty (ConnectedSum M₁' M₂ P') ∧ HCobordant P P' := by
  obtain ⟨c⟩ := h
  have : NeZero n := ⟨by omega⟩
  have : PathConnectedSpace M₁.space := M₁.pathConnectedSpace (by omega)
  have : PathConnectedSpace M₁'.space := M₁'.pathConnectedSpace (by omega)
  have : PathConnectedSpace M₂.space := M₂.pathConnectedSpace (by omega)
  have simply : ∀ N : OrientedHomotopySphere.{u} n, SimplyConnectedSpace N.space := fun N => by
    have : SimplyConnectedSpace (Model N) := simplyConnectedSpace_model N (by omega)
    exact (modelHomeomorph N).toHomotopyEquiv.simplyConnectedSpace
  have := simply M₁
  have : SimplyConnectedSpace c.total := c.inl.symm.simplyConnectedSpace
  have : Nonempty M₁.space := inferInstance
  have : Nonempty M₁'.space := inferInstance
  obtain ⟨κ₀, h₀, e₀⟩ := exists_collar c.inl_isSmoothEmbedding (by
    rw [c.boundary_total]
    exact subset_union_left)
  obtain ⟨κ₁, h₁, e₁⟩ := exists_collar c.inr_isSmoothEmbedding (by
    rw [c.boundary_total]
    exact subset_union_right)
  have hdisj : ∀ x y, κ₀ (x, halfLine 0 le_rfl) ≠ κ₁ (y, halfLine 0 le_rfl) := fun x y k => by
    rw [e₀, e₁] at k
    exact disjoint_left.1 c.disjoint_range (mem_range_self x) ⟨y, k.symm⟩
  have hbd : ∀ w ∈ (manifoldModel (n + 1)).boundary c.total,
      (∃ x, κ₀ (x, halfLine 0 le_rfl) = w) ∨ ∃ y, κ₁ (y, halfLine 0 le_rfl) = w := by
    intro w hw
    rw [c.boundary_total] at hw
    rcases hw with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨x, e₀ x⟩
    · exact Or.inr ⟨y, e₁ y⟩
  obtain ⟨d₀, d₁, τ, hd₀, hd₁, hτ, hτ₀, hτ₁, pd₀⟩ : ∃ (d₀ : openUnitBall n → M₁.space)
      (d₁ : openUnitBall n → M₁'.space) (τ : openUnitBall n × I → c.total)
      (hd₀ : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d₀)
      (_ : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d₁)
      (_ : IsSmoothOpenEmbedding ((𝓡 n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) τ)
      (_ : ∀ v, τ (v, 0) = c.inl (d₀ v)) (_ : ∀ v, τ (v, 1) = c.inr (d₁ v)),
      IsPositiveDisc hd₀ := by
    obtain ⟨d₀, d₁, τ, hd₀, hd₁, hτ, hτ₀, hτ₁⟩ :=
      exists_collarArcTube (by omega) c.total κ₀ κ₁ h₀ h₁ hdisj hbd
    have k₀ : ∀ v, τ (v, 0) = c.inl (d₀ v) := fun v => (hτ₀ v).trans (e₀ _)
    have k₁ : ∀ v, τ (v, 1) = c.inr (d₁ v) := fun v => (hτ₁ v).trans (e₁ _)
    rcases isPositiveDisc_or_reflect hd₀ with p | p
    · exact ⟨d₀, d₁, τ, hd₀, hd₁, hτ, k₀, k₁, p⟩
    have hr := isLocalDiffeomorph_ballReflect_prod (n := n)
    have hri : Function.Injective (Prod.map (ballReflect (n := n)) (id : I → I)) :=
      (LeftInverse.injective (g := ballReflect (n := n)) ballReflect_ballReflect).prodMap
        injective_id
    have hτ' : IsSmoothOpenEmbedding ((𝓡 n).prod (𝓡∂ 1)) (manifoldModel (n + 1))
        (τ ∘ Prod.map (ballReflect (n := n)) (id : I → I)) := by
      have l : IsLocalDiffeomorph ((𝓡 n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) ∞
          (τ ∘ Prod.map (ballReflect (n := n)) (id : I → I)) := fun z =>
        IsLocalDiffeomorphAt.comp (hf := hr z) (hg := hτ.isLocalDiffeomorph _)
      exact ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap l.contMDiff.continuous
        (hτ.isOpenEmbedding.injective.comp hri) l.isOpenMap, l⟩
    exact ⟨_, _, _, isSmoothOpenEmbedding_comp_ballReflect hd₀,
      isSmoothOpenEmbedding_comp_ballReflect hd₁, hτ', fun v => k₀ _, fun v => k₁ _, p⟩
  have hinl : Injective c.inl := c.inl_isSmoothEmbedding.isEmbedding.injective
  have hinr : Injective c.inr := c.inr_isSmoothEmbedding.isEmbedding.injective
  have bdl : ∀ a, c.inl a ∈ (manifoldModel (n + 1)).boundary c.total := fun a => by
    rw [c.boundary_total]
    exact Or.inl (mem_range_self _)
  have bdr : ∀ a, c.inr a ∈ (manifoldModel (n + 1)).boundary c.total := fun a => by
    rw [c.boundary_total]
    exact Or.inr (mem_range_self _)
  have h₀τ : ∀ a v t, c.inl a = τ (v, t) ↔ t = 0 ∧ a = d₀ v := by
    intro a v t
    constructor
    · intro k
      rcases eq_zero_or_one_of_mem_boundary c.total τ hτ v t (k ▸ bdl a) with rfl | rfl
      · exact ⟨rfl, hinl (k.trans (hτ₀ v))⟩
      · exact (disjoint_left.1 c.disjoint_range (mem_range_self a)
          ⟨d₁ v, (k.trans (hτ₁ v)).symm⟩).elim
    · rintro ⟨rfl, rfl⟩
      exact (hτ₀ v).symm
  have h₁τ : ∀ a v t, c.inr a = τ (v, t) ↔ t = 1 ∧ a = d₁ v := by
    intro a v t
    constructor
    · intro k
      rcases eq_zero_or_one_of_mem_boundary c.total τ hτ v t (k ▸ bdr a) with rfl | rfl
      · exact (disjoint_left.1 c.disjoint_range ⟨d₀ v, (k.trans (hτ₀ v)).symm⟩
          (mem_range_self a)).elim
      · exact ⟨rfl, hinr (k.trans (hτ₁ v))⟩
    · rintro ⟨rfl, rfl⟩
      exact (hτ₁ v).symm
  have pd₁ : IsPositiveDisc hd₁ :=
    isPositiveDisc_of_arc c.total τ hτ.isOpenEmbedding M₁ M₁' c.inl.toFun c.inr.toFun d₀ d₁
      hd₀ hd₁ h₀τ h₁τ c.map_fundamentalClass pd₀
  obtain ⟨x₂⟩ : Nonempty M₂.space := inferInstance
  obtain ⟨d', hd', -, -, q'⟩ := exists_positiveDisc M₂ x₂ isOpen_univ (mem_univ _)
  set d₂ : openUnitBall n → M₂.space := d' ∘ ballReflect with hd₂d
  have hd₂ : IsSmoothOpenEmbedding (𝓡 n) (closedModel n) d₂ :=
    isSmoothOpenEmbedding_comp_ballReflect hd'
  have q₂ := isPositiveDisc_reflect_reflect hd' q'
  obtain ⟨P, cP, cP₁, cP₂⟩ := exists_connectedSum_of_discs hn M₁ M₂ d₀ d₂ hd₀ hd₂ pd₀ q₂
  obtain ⟨P', cP', cP'₁, cP'₂⟩ := exists_connectedSum_of_discs hn M₁' M₂ d₁ d₂ hd₁ hd₂ pd₁ q₂
  set δ : openUnitBall n × I → (productCompactManifold (n := n) M₂.space).carrier :=
    fun z => productPoint (n := n) M₂.space (d₂ z.1, z.2) with hδd
  have hδ : IsSmoothOpenEmbedding ((𝓡 n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) δ := by
    have l : IsLocalDiffeomorph ((𝓡 n).prod (𝓡∂ 1)) (manifoldModel (n + 1)) ∞ δ := by
      rintro ⟨v, t⟩
      have k := WallSurgery.Normal.isLocalDiffeomorphAt_prodMap (hd₂.isLocalDiffeomorph v)
        ((Diffeomorph.refl (𝓡∂ 1) I ∞).isLocalDiffeomorph t)
      exact IsLocalDiffeomorphAt.comp (hf := k)
        (hg := isLocalDiffeomorphAt_productHalfSpace M₂.space _)
    refine ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap l.contMDiff.continuous
      (fun a b e => ?_) l.isOpenMap, l⟩
    have e' : (d₂ a.1, a.2) = (d₂ b.1, b.2) := e
    exact Prod.ext (hd₂.isOpenEmbedding.injective (congrArg Prod.fst e' :))
      (congrArg Prod.snd e' :)
  have hcore : IsCompact (arcCore n) := isCompact_singleton.prod isCompact_univ
  set A₁ : Opens c.total := ⟨(τ '' arcCore n)ᶜ,
    (hcore.image hτ.isOpenEmbedding.continuous).isClosed.isOpen_compl⟩ with hA₁
  set A₂ : Opens (productCompactManifold (n := n) M₂.space).carrier := ⟨(δ '' arcCore n)ᶜ,
    (hcore.image hδ.isOpenEmbedding.continuous).isClosed.isOpen_compl⟩ with hA₂
  obtain ⟨G, o₁, o₂, ho₁, ho₂, hcov, hrel⟩ := exists_arcGluing (by omega) c.total
    (productCompactManifold (n := n) M₂.space) τ δ hτ hδ A₁ A₂ rfl rfl
  have hs₀ : Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞
      (fun b : M₂.space => productPoint (n := n) M₂.space (b, 0)) :=
    isSmoothEmbedding_productEnd M₂.space 0 (IccLeftChart 0 1) (ite_eq_left zero_lt_one)
      (sub_zero 0)
  have hs₁ : Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞
      (fun b : M₂.space => productPoint (n := n) M₂.space (b, 1)) :=
    isSmoothEmbedding_productEnd M₂.space 1 (IccRightChart 0 1) (ite_eq_right (lt_irrefl 1))
      (sub_self 1)
  have hP₀ : ∀ a v t, c.inl a = τ (v, t) ↔ t = 0 ∧ a = cP.disc₁ v := by
    rw [cP₁]
    exact h₀τ
  have hP₁ : ∀ a v t, c.inr a = τ (v, t) ↔ t = 1 ∧ a = cP'.disc₁ v := by
    rw [cP'₁]
    exact h₁τ
  obtain ⟨β, m₁, m₂, hβs, hβ₁, hβ₂, hβr⟩ := exists_sumBoundary cP c.total G τ d₂ cP₂ δ
    (fun _ => rfl) A₁ A₂ rfl rfl o₁ o₂ ho₁ ho₂ hrel 0 hs₀ c.inl.toFun c.inl_isSmoothEmbedding
    hP₀
  obtain ⟨β', m₁', m₂', hβs', hβ₁', hβ₂', hβr'⟩ := exists_sumBoundary cP' c.total G τ d₂ cP'₂ δ
    (fun _ => rfl) A₁ A₂ rfl rfl o₁ o₂ ho₁ ho₂ hrel 1 hs₁ c.inr.toFun c.inr_isSmoothEmbedding
    hP₁
  have hq : (inducedMap ℤ β).QuasiIso :=
    quasiIso_sumBoundary cP c.total G τ hτ.isOpenEmbedding d₂ cP₂ δ (fun _ => rfl) A₁ A₂ rfl rfl
      o₁ o₂ ho₁.isOpenEmbedding ho₂.isOpenEmbedding hcov hrel 0 c.inl.toFun
      (Homology.quasiIso_of_homotopy_inverse ℤ _ _ c.inl.left_inv c.inl.right_inv) hP₀ β m₁ m₂
      hβ₁ hβ₂
  have hq' : (inducedMap ℤ β').QuasiIso :=
    quasiIso_sumBoundary cP' c.total G τ hτ.isOpenEmbedding d₂ cP'₂ δ (fun _ => rfl) A₁ A₂ rfl
      rfl o₁ o₂ ho₁.isOpenEmbedding ho₂.isOpenEmbedding hcov hrel 1 c.inr.toFun
      (Homology.quasiIso_of_homotopy_inverse ℤ _ _ c.inr.left_inv c.inr.right_inv) hP₁ β' m₁' m₂'
      hβ₁' hβ₂'
  have : SimplyConnectedSpace G :=
    simplyConnectedSpace_arcSum (by omega) M₂ c.total G τ hτ.isOpenEmbedding d₂
      hd₂.isOpenEmbedding δ (fun _ => rfl) A₁ A₂ rfl rfl o₁ o₂ ho₁.isOpenEmbedding
      ho₂.isOpenEmbedding hcov hrel
  have := simply P
  have := simply P'
  obtain ⟨X, _, _, _, gX, hX⟩ := exists_shrink_closed n P.space
  obtain ⟨X', _, _, _, gX', hX'⟩ := exists_shrink_closed n P'.space
  obtain ⟨Z, _, _, _, gZ, hZ⟩ := exists_shrink_bounded G
  obtain ⟨E, hE⟩ := exists_homotopyEquiv_of_bijective_homology gX gZ hX hZ β hq
  obtain ⟨E', hE'⟩ := exists_homotopyEquiv_of_bijective_homology gX' gZ hX' hZ β' hq'
  have hEf : E.toFun = β := DFunLike.coe_injective hE
  have hEf' : E'.toFun = β' := DFunLike.coe_injective hE'
  have hA₂m : ∀ (b : M₂.space) (t : I),
      productPoint (n := n) M₂.space (b, t) ∈ A₂ ↔ b ≠ d₂ (ballCenter n) := by
    intro b t
    constructor
    · intro k e
      exact k ⟨(ballCenter n, t), ⟨rfl, mem_univ _⟩, by
        change productPoint (n := n) M₂.space (d₂ (ballCenter n), t) = _
        rw [e]⟩
    · rintro k ⟨⟨v, r⟩, ⟨hv, -⟩, e⟩
      obtain rfl : v = ballCenter n := hv
      exact k (congrArg Prod.fst (show (d₂ (ballCenter n), r) = (b, t) from e)).symm
  have fib : ∀ {N Q : OrientedHomotopySphere.{u} n} (cQ : ConnectedSum N M₂ Q)
      (hQ₂ : cQ.disc₂ = d₂) (j : N.space → c.total) (s : I)
      (hQ : ∀ a v t, j a = τ (v, t) ↔ t = s ∧ a = cQ.disc₁ v) (γ : C(Q.space, G))
      (n₁ : ∀ a ∈ puncture N (cQ.disc₁ (ballCenter n)), j a ∈ A₁)
      (n₂ : ∀ b ∈ puncture M₂ (cQ.disc₂ (ballCenter n)),
        productPoint (n := n) M₂.space (b, s) ∈ A₂)
      (_ : ∀ a : puncture N (cQ.disc₁ (ballCenter n)), γ (cQ.old₁ a) = o₁ ⟨j a.1, n₁ a.1 a.2⟩)
      (_ : ∀ b : puncture M₂ (cQ.disc₂ (ballCenter n)),
        γ (cQ.old₂ b) = o₂ ⟨productPoint (n := n) M₂.space (b.1, s), n₂ b.1 b.2⟩)
      (x : Q.space) (y : A₂), γ x = o₂ y →
      ∀ b : puncture M₂ (cQ.disc₂ (ballCenter n)), b.1 = (y.1 : M₂.space × I).1 →
        x = cQ.old₂ b := by
    intro N Q cQ hQ₂ j s hQ γ n₁ n₂ g₁ g₂ x y k b hb
    have hx : x ∈ range cQ.old₁ ∪ range cQ.old₂ := by
      rw [cQ.covers]
      exact mem_univ x
    rcases hx with ⟨a, rfl⟩ | ⟨b', rfl⟩
    · rw [g₁] at k
      obtain ⟨v, t, hv, k₁, k₂⟩ := (hrel _ _).1 k
      obtain ⟨-, ha⟩ := (hQ a.1 v t).1 k₁.symm
      refine (cQ.old_eq_old_flip a b).2 ⟨v, hv, ha.symm, ?_⟩
      exact (congrFun hQ₂ (ballFlip v)).trans
        ((congrArg Prod.fst (show (d₂ (ballFlip v), t) = (y.1 : M₂.space × I) from k₂)).trans
          hb.symm)
    · rw [g₂] at k
      have e := congrArg Subtype.val (ho₂.isOpenEmbedding.injective k)
      have e' : (b'.1, s) = (y.1 : M₂.space × I) := e
      exact congrArg cQ.old₂ (Subtype.ext ((congrArg Prod.fst e').trans hb.symm))
  have hfund := map_fundamentalClass_arcSum hn cP cP' d₂ cP₂ cP'₂ G A₂ o₂ ho₂.isOpenEmbedding
    hA₂m β β' hq
    (fun b y hy => (hβ₂ b).trans (congrArg o₂ (Subtype.ext hy.symm)))
    (fun b y hy => (hβ₂' b).trans (congrArg o₂ (Subtype.ext hy.symm)))
    (fib cP cP₂ c.inl 0 hP₀ β m₁ m₂ hβ₁ hβ₂) (fib cP' cP'₂ c.inr 1 hP₁ β' m₁' m₂' hβ₁' hβ₂')
  refine ⟨P, P', ⟨cP⟩, ⟨cP'⟩, ⟨{
    total := G
    inl := E
    inr := E'
    inl_isSmoothEmbedding := ?_
    inr_isSmoothEmbedding := ?_
    disjoint_range := ?_
    boundary_total := ?_
    map_fundamentalClass := ?_ }⟩⟩
  · exact hE.symm ▸ hβs
  · exact hE'.symm ▸ hβs'
  · have k : Disjoint (range β) (range β') := by
      rw [hβr, hβr']
      refine disjoint_left.2 ?_
      rintro w (⟨x, rfl, a, ha⟩ | ⟨y, rfl, hy⟩) (⟨x', k, a', ha'⟩ | ⟨y', k, hy'⟩)
      · obtain rfl := ho₁.isOpenEmbedding.injective k
        exact disjoint_left.1 c.disjoint_range ⟨a, ha⟩ ⟨a', ha'⟩
      · obtain ⟨v, t, -, k₁, k₂⟩ := (hrel _ _).1 k.symm
        have t₁ : t = 1 := (congrArg Prod.snd
          (show (d₂ (ballFlip v), t) = (y'.1 : M₂.space × I) from k₂)).trans hy'
        have t₀ := ((h₀τ a v t).1 (ha.trans k₁.symm)).1
        exact zero_ne_one (t₀.symm.trans t₁)
      · obtain ⟨v, t, -, k₁, k₂⟩ := (hrel _ _).1 k
        have t₀ : t = 0 := (congrArg Prod.snd
          (show (d₂ (ballFlip v), t) = (y.1 : M₂.space × I) from k₂)).trans hy
        have t₁ := ((h₁τ a' v t).1 (ha'.trans k₁.symm)).1
        exact zero_ne_one (t₀.symm.trans t₁)
      · obtain rfl := ho₂.isOpenEmbedding.injective k
        exact zero_ne_one (hy.symm.trans hy')
    exact hE.symm ▸ hE'.symm ▸ k
  · have bd₁ : ∀ x : A₁, o₁ x ∈ (manifoldModel (n + 1)).boundary G ↔
        x.1 ∈ (manifoldModel (n + 1)).boundary c.total := fun x =>
      ((ho₁.isLocalDiffeomorph x).isBoundaryPoint_iff (by simp : (∞ : ℕ∞ω) ≠ 0)).symm
    have bd₂ : ∀ y : A₂, o₂ y ∈ (manifoldModel (n + 1)).boundary G ↔
        (y.1 : M₂.space × I).2 = 0 ∨ (y.1 : M₂.space × I).2 = 1 := fun y => by
      have k : o₂ y ∈ (manifoldModel (n + 1)).boundary G ↔
          y.1 ∈ (manifoldModel (n + 1)).boundary
            (productCompactManifold (n := n) M₂.space).carrier :=
        ((ho₂.isLocalDiffeomorph y).isBoundaryPoint_iff (by simp : (∞ : ℕ∞ω) ≠ 0)).symm
      rw [k, boundary_productCompactManifold]
      exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
    have key : (manifoldModel (n + 1)).boundary G = range β ∪ range β' := by
      rw [hβr, hβr']
      refine Subset.antisymm (fun w hw => ?_) ?_
      · have hwc : w ∈ range o₁ ∪ range o₂ := by
          rw [hcov]
          exact mem_univ w
        rcases hwc with ⟨x, rfl⟩ | ⟨y, rfl⟩
        · have k := (bd₁ x).1 hw
          rw [c.boundary_total] at k
          rcases k with k | k
          · exact Or.inl (Or.inl ⟨x, rfl, k⟩)
          · exact Or.inr (Or.inl ⟨x, rfl, k⟩)
        · rcases (bd₂ y).1 hw with k | k
          · exact Or.inl (Or.inr ⟨y, rfl, k⟩)
          · exact Or.inr (Or.inr ⟨y, rfl, k⟩)
      · rintro w ((⟨x, rfl, a, ha⟩ | ⟨y, rfl, hy⟩) | (⟨x, rfl, a, ha⟩ | ⟨y, rfl, hy⟩))
        · exact (bd₁ x).2 (ha ▸ bdl a)
        · exact (bd₂ y).2 (Or.inl hy)
        · exact (bd₁ x).2 (ha ▸ bdr a)
        · exact (bd₂ y).2 (Or.inr hy)
    exact hE.symm ▸ hE'.symm ▸ key
  · rw [hEf, hEf']
    exact hfund

end Novikov.HomotopySphere
