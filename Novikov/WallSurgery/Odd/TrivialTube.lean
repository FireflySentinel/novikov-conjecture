module

public import Novikov.WallSurgery.Odd.TubeFraming
public import Novikov.WallSurgery.Odd.TubeSheets
public import Novikov.WallSurgery.Odd.Lagrangians

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

open Novikov.Wall
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel deckAction sphereClass
  sphereSign sphereSplit Orientation op_single_smul_coverHomology)
open Novikov.SmoothCobordism (HandleSphere)

universe u v

section Adjoin

variable {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ} {z : Chains ℤ U.space (2 * k + 1)}
  {ι : Type}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "V" => Fin (2 * k + 1) → ℝ

theorem exists_shrunk_tubes {P : DegreeOneNormalMap.{u} w U A ξ k z}
    (hP : IsConnectedMap k P.map) [Finite ι] {f : ι → FramedTube U P.map k}
    (hf : P.IsTubeSystem f) :
    ∃ f' : ι → FramedTube U P.map k, P.IsTubeSystem f' ∧
      (∀ i a (v : F₁), ‖v‖ ≤ 1 → f' i (a, v) = f i (a, v)) ∧
      ∃ K : Set P.manifold, IsClosed K ∧ (∀ i p, (f' i p).1.1 ∈ K) ∧
        ∃ y, y ∉ K ∧ (manifoldModel (2 * k + 1)).IsInteriorPoint y := by
  set ρ : C(F₁, F₁) := ⟨fibreStretch, (contDiff_fibreStretch (F := F₁)).continuous⟩ with hρ
  set S : C(HandleSphere (k + 1) × F₁, HandleSphere (k + 1) × F₁) :=
    ⟨Prod.map id ρ, continuous_id.prodMap ρ.continuous⟩ with hS
  have hSo : IsOpenEmbedding S :=
    IsOpenEmbedding.prodMap IsOpenEmbedding.id isOpenEmbedding_fibreStretch
  have hSd : IsLocalDiffeomorph (tubeModel (k + 1) k) (tubeModel (k + 1) k) ∞ S := by
    rintro ⟨a, v⟩
    exact isLocalDiffeomorphAt_prodMap
      ((Diffeomorph.refl (𝓡 k) (HandleSphere (k + 1)) ∞).isLocalDiffeomorph a)
      (isLocalDiffeomorph_fibreStretch v)
  have hfix : ∀ a (v : F₁), ‖v‖ ≤ 1 → S (a, v) = (a, v) := fun a v hv =>
    Prod.ext rfl (fibreStretch_of_norm_le hv)
  have h0 : ∀ a : HandleSphere (k + 1), S (a, 0) = (a, 0) := fun a =>
    hfix a 0 (by rw [norm_zero]; exact zero_le_one)
  set f' : ι → FramedTube U P.map k := fun i => (f i).comp S with hf'
  set T : ι → HandleSphere (k + 1) × F₁ → P.manifold := fun i p => (f i p).1.1 with hT
  have hTo : ∀ i, IsOpenEmbedding (T i) := fun i =>
    (hf.framed i).isSmoothOpenEmbedding.isOpenEmbedding
  set K : Set P.manifold := ⋃ i, T i '' (univ ×ˢ closedBall 0 2) with hK
  have : CompactSpace (HandleSphere (k + 1)) :=
    isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  have hKc : IsClosed K := by
    refine isClosed_iUnion_of_finite fun i => IsCompact.isClosed ?_
    exact (isCompact_univ.prod (isCompact_closedBall _ _)).image (hTo i).continuous
  have hsys : P.IsTubeSystem f' := by
    refine ⟨fun i => ?_, fun i j hij => ?_⟩
    · have h := hf.framed i
      refine ⟨⟨(hTo i).comp hSo, fun p => ?_⟩, fun p => h.isInteriorPoint (S p), ?_, fun a => ?_⟩
      · exact (hSd p).comp (K := manifoldModel (2 * k + 1)) (P := P.manifold)
          (h.isSmoothOpenEmbedding.isLocalDiffeomorph (S p))
      · obtain ⟨β, hβ, hext⟩ := h.framed
        have hev : ∀ a : HandleSphere (k + 1),
            (fun p => (f' i p).1.1) =ᶠ[𝓝 (a, 0)] fun p => (f i p).1.1 := by
          intro a
          have hn : ∀ᶠ p : HandleSphere (k + 1) × F₁ in 𝓝 (a, 0), ‖p.2‖ < 1 :=
            (continuous_snd.norm.continuousAt).eventually_lt_const (by
              change ‖(0 : F₁)‖ < 1
              rw [norm_zero]
              exact one_pos)
          filter_upwards [hn] with p hp
          change (f i (S p)).1.1 = (f i p).1.1
          rw [hfix p.1 p.2 hp.le]
        refine ⟨β, fun x => (hβ x).trans ?_, ?_⟩
        · change (f i (x, 0)).1.1 = (f i (S (x, 0))).1.1
          rw [h0]
        · obtain ⟨j, Φ, hc, ha, hb, he⟩ := hext
          refine ⟨j, Φ, hc, ha, hb, fun x v r e w c => ?_⟩
          have h₁ : (f' i (x, 0)).1.1 = (f i (x, 0)).1.1 := (hev x).self_of_nhds
          have h₂ := (hev x).mfderiv_eq (I := tubeModel (k + 1) k)
            (I' := manifoldModel (2 * k + 1))
          have key : ∀ (m m' : P.manifold), m = m' → ∀ (a : Fin (2 * k + 1) → ℝ)
              (b : Fin ξ.amb → ℝ) (d : Fin P.stab → ℝ),
              P.framing.toFun m (a, b, d) = P.framing.toFun m' (a, b, d) := by
            rintro m m' rfl a b d
            rfl
          have h₃ : P.framing.toFun ((f' i (x, 0)).1.1)
              (mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
                (fun p => (f' i p).1.1) (x, 0) (v, e), w, fun l => c (Fin.castAdd j l)) =
              P.framing.toFun ((f i (x, 0)).1.1)
              (mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
                (fun p => (f i p).1.1) (x, 0) (v, e), w, fun l => c (Fin.castAdd j l)) := by
            refine (key _ _ h₁ _ _ _).trans (congrArg (fun q => P.framing.toFun ((f i (x, 0)).1.1)
              (q, w, fun l => c (Fin.castAdd j l))) ?_)
            exact DFunLike.congr_fun h₂ (v, e)
          intro y
          have hy : y = P.framing.toFun ((f i (x, 0)).1.1)
              (mfderiv (tubeModel (k + 1) k) (manifoldModel (2 * k + 1))
                (fun p => (f i p).1.1) (x, 0) (v, e), w, fun l => c (Fin.castAdd j l)) := h₃
          rw [hy]
          exact he x v r e w c
      · have hev : (fun p => (f' i p).1.1) =ᶠ[𝓝 (a, 0)] fun p => (f i p).1.1 := by
          have hn : ∀ᶠ p : HandleSphere (k + 1) × F₁ in 𝓝 (a, 0), ‖p.2‖ < 1 :=
            (continuous_snd.norm.continuousAt).eventually_lt_const (by
              change ‖(0 : F₁)‖ < 1
              rw [norm_zero]
              exact one_pos)
          filter_upwards [hn] with p hp
          change (f i (S p)).1.1 = (f i p).1.1
          rw [hfix p.1 p.2 hp.le]
        rw [← h.tubeSign_eq a]
        have h₁ : f' i (a, 0) = f i (a, 0) := congrArg (f i) (h0 a)
        unfold tubeSign
        dsimp only
        rw [h₁, hev.mfderiv_eq]
        rfl
    · refine Disjoint.mono ?_ ?_ (hf.disjoint hij)
      · rintro _ ⟨p, rfl⟩
        exact ⟨S p, rfl⟩
      · rintro _ ⟨p, rfl⟩
        exact ⟨S p, rfl⟩
  refine ⟨f', hsys, fun i a v hv => congrArg (f i) (hfix a v hv), K, hKc, fun i p => ?_, ?_⟩
  · refine mem_iUnion.2 ⟨i, S p, ⟨mem_univ _, mem_closedBall_zero_iff.2 ?_⟩, rfl⟩
    exact norm_fibreStretch_le _
  · rcases isEmpty_or_nonempty ι with h | ⟨⟨i₀⟩⟩
    · have hM : Nonempty P.manifold := by
        obtain ⟨e⟩ := (inferInstance : Nonempty U.space)
        have he : IsEmpty (HandleSphere 0) := inferInstance
        let α : SphereDatum P.map 0 :=
          { sphere := ⟨fun x => (he.false x).elim, continuous_of_const fun x => (he.false x).elim⟩
            disc := ContinuousMap.const _ (U.proj e)
            disc_sphere := fun x => (he.false x).elim }
        obtain ⟨q, -⟩ := hP 0 (Nat.zero_le _) α
        exact ⟨q ⟨0, mem_closedBall_self zero_le_one⟩⟩
      obtain ⟨y, hy⟩ := exists_isInteriorPoint (k := k) (M := P.manifold)
      refine ⟨y, fun hyK => ?_, hy⟩
      obtain ⟨i, -⟩ := mem_iUnion.1 hyK
      exact h.false i
    · set v : F₁ := (3 : ℝ) • EuclideanSpace.single 0 1 with hv
      have hv3 : ‖v‖ = 3 := by
        rw [hv, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_of_nonneg]
        norm_num
      refine ⟨T i₀ (basePoint k, v), fun hyK => ?_,
        (hf.framed i₀).isInteriorPoint (basePoint k, v)⟩
      obtain ⟨i, p, hp, hpv⟩ := mem_iUnion.1 hyK
      by_cases hi : i = i₀
      · subst hi
        have h := (hTo i).injective hpv
        have h2 := mem_closedBall_zero_iff.1 hp.2
        rw [h] at h2
        change ‖v‖ ≤ 2 at h2
        linarith
      · exact Set.disjoint_left.1 (hf.disjoint hi) (mem_range_self p)
          ⟨(basePoint k, v), hpv.symm⟩

theorem exists_lift_cover {M : Type u} [TopologicalSpace M] [SimplyConnectedSpace (Fin (2 * k + 1) → ℝ)]
    (U : UniversalCover π Y) (φ : C(M, Y)) (G : C(Fin (2 * k + 1) → ℝ, M)) :
    ∃ lam : C(Fin (2 * k + 1) → ℝ, Cover U φ), ∀ v, (lam v).1.1 = G v := by
  have cov : IsCoveringMap U.proj := U.isQuotientCoveringMap.isCoveringMap
  obtain ⟨e, he⟩ := U.isQuotientCoveringMap.surjective (φ (G 0))
  obtain ⟨σ, ⟨-, hσ⟩, -⟩ := cov.existsUnique_continuousMap_lifts (φ.comp G) 0 e he
  have hmem : ∀ v, φ (G v) = U.proj (σ v) := fun v => (congrFun hσ v).symm
  exact ⟨⟨fun v => ⟨(G v, σ v), hmem v⟩, (G.continuous.prodMk σ.continuous).subtype_mk _⟩,
    fun _ => rfl⟩

theorem isFramedTube_modelTube {P : DegreeOneNormalMap.{u} w U A ξ k z} {s : ℕ}
    {G : C(V, P.manifold)} (hGo : IsOpenEmbedding G)
    (hGd : IsLocalDiffeomorph 𝓘(ℝ, V) (manifoldModel (2 * k + 1)) ∞ G)
    (hGi : ∀ v, (manifoldModel (2 * k + 1)).IsInteriorPoint (G v))
    {new : Fin s → FramedTube U P.map k}
    (hnewval : ∀ (j : Fin s) p, (new j p).1.1 = G (modelTube k j p)) (j : Fin s)
    (hsign : ∀ a, tubeSign P.degreeOne.orientation (oddCoordinates k) (new j) a = 1) :
    IsFramedTube P.framing P.degreeOne.orientation (oddCoordinates k) (new j) := by
  have hfun : (fun p => (new j p).1.1) = G ∘ modelTube k j := funext (hnewval j)
  refine ⟨?_, fun p => ?_, ?_, hsign⟩
  · rw [hfun]
    refine ⟨hGo.comp (isOpenEmbedding_modelTube j), fun p => ?_⟩
    exact (isLocalDiffeomorph_modelTube j p).comp (K := manifoldModel (2 * k + 1))
      (P := P.manifold) (hGd (modelTube k j p))
  · rw [hnewval]
    exact hGi _
  · have hc : Continuous fun x : closedBall (0 : F₁) 1 =>
        G (modelSplit k (tubeCenter k j + x.1, 0)) :=
      G.continuous.comp ((modelSplit k).continuous.comp
        ((continuous_const.add continuous_subtype_val).prodMk continuous_const))
    have hs : Continuous fun a : HandleSphere (k + 1) => G (modelTube k j (a, 0)) :=
      G.continuous.comp ((contMDiff_modelTube j).continuous.comp
        (continuous_id.prodMk continuous_const))
    refine ⟨{ sphere := ⟨_, hs⟩
              disc := P.map.comp ⟨_, hc⟩
              disc_sphere := fun a => congrArg (fun v => P.map (G v)) (modelTube_zero j a).symm },
      fun a => (hnewval j _).symm, ?_⟩
    exact framingExtendsIn_modelTube P.framing hGd j _ (hnewval j) _ fun _ => rfl

theorem isTubeSystem_sumElim {P : DegreeOneNormalMap.{u} w U A ξ k z} {s : ℕ}
    {f' : ι → FramedTube U P.map k} (hf' : P.IsTubeSystem f')
    {new : Fin s → FramedTube U P.map k}
    (hnewframed : ∀ j : Fin s, IsFramedTube P.framing P.degreeOne.orientation
      (oddCoordinates k) (new j))
    {G : C(V, P.manifold)}
    (hnewval : ∀ (j : Fin s) p, (new j p).1.1 = G (modelTube k j p)) (hGo : IsOpenEmbedding G)
    (hG : ∀ i p v, G v ≠ (f' i p).1.1) : P.IsTubeSystem (Sum.elim f' new) := by
  refine ⟨fun i => ?_, fun i j hij => ?_⟩
  · rcases i with i | j
    · exact hf'.framed i
    · exact hnewframed j
  have hon : ∀ (i : ι) (j : Fin s), Disjoint (range fun p => (f' i p).1.1)
      (range fun p => (new j p).1.1) := by
    intro i j
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
    exact hG i p (modelTube k j q) ((hnewval j q).symm.trans hq)
  rcases i with i | i <;> rcases j with j | j
  · exact hf'.disjoint fun h => hij (congrArg _ h)
  · exact hon i j
  · exact (hon j i).symm
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨p, rfl⟩ ⟨q, hq⟩
  have h : G (modelTube k j q) = G (modelTube k i p) :=
    (hnewval j q).symm.trans (hq.trans (hnewval i p))
  exact hij (congrArg _ (Fin.ext (eq_of_modelTube_eq (hGo.injective h)).1.symm))

theorem sphereImage_modelCore {M : Type u} [TopologicalSpace M] {φ : C(M, Y)} (hk : 1 ≤ k)
    (lam : C(V, Cover U φ)) (j : ℕ) (f : FramedTube U φ k)
    (hf : ∀ p, f p = lam (modelTube k j p)) : sphereImage (f.comp (coreSphere k)) = 0 := by
  have hc : Continuous fun x : F₁ => lam (modelSplit k (tubeCenter k j + x, 0)) :=
    lam.continuous.comp ((modelSplit k).continuous.comp
      ((continuous_const.add continuous_id).prodMk continuous_const))
  have e : f.comp (coreSphere k) =
      (⟨_, hc⟩ : C(F₁, Cover U φ)).comp ⟨Subtype.val, continuous_subtype_val⟩ :=
    ContinuousMap.ext fun a => (hf _).trans (congrArg lam (modelTube_zero j a))
  rw [e]
  exact sphereImage_comp_eq_zero hk _ _

theorem relations_adjoin (hk : 2 ≤ k) {P : DegreeOneNormalMap.{u} w U A ξ k z} [Fintype ι]
    [DecidableEq ι] {s : ℕ} {f : ι → FramedTube U P.map k} (hf : P.IsTubeSystem f)
    {g : ι ⊕ Fin s → FramedTube U P.map k} (hg : P.IsTubeSystem g) {G : C(V, P.manifold)}
    {lam : C(V, Cover U P.map)} (hGo : IsOpenEmbedding G) (hlam : ∀ v, (lam v).1.1 = G v)
    (hGC : ∀ v, G v ∉ coreUnion f)
    (hC' : coreUnion g = coreUnion f ∪ ⋃ j : Fin s, G '' modelCore k j)
    (hbsG : ∀ t a v, G v ≠ (boundarySpheres f t a).1.1)
    (hgb : ∀ t a, boundarySpheres g (Sum.map Sum.inl Sum.inl t) a = boundarySpheres f t a)
    (hmer : ∀ (j : Fin s) a, boundarySpheres g (Sum.inl (Sum.inr j)) a =
      lam (modelTube k j (basePoint k, a.1)))
    (hpar : ∀ (j : Fin s) a, boundarySpheres g (Sum.inr (Sum.inr j)) a =
      lam (modelTube k j (a, (basePoint k).1))) :
    hg.relations = adjoinPlanes (Fin s) hf.relations := by
  have hk1 : 1 ≤ k := le_trans one_le_two hk
  have hCC' : coreUnion f ⊆ coreUnion g := by
    rw [hC']
    exact subset_union_left
  obtain ⟨R, hR0, hBc, hcoreB⟩ := exists_ball_of_cores (k := k) s
  obtain ⟨C'', hC''⟩ : ∃ C'' : Set P.manifold,
      C'' = coreUnion f ∪ G '' {v : V | ‖WithLp.toLp 2 v‖ ≤ R} := ⟨_, rfl⟩
  have hC'C'' : coreUnion g ⊆ C'' := by
    rw [hC', hC'']
    exact union_subset_union_right _ (iUnion_subset fun j => image_mono (hcoreB j))
  have hCC'' : coreUnion f ⊆ C'' := by
    rw [hC'']
    exact subset_union_left
  have hWinj := injective_coverRestrict_of_ball (U := U) (φ := P.map) hk1 hlam hGC hGo hR0 hBc
    hC'' hCC''
  have hWmem : ∀ t a, (boundarySpheres f t a).1.1 ∈ C''ᶜ := by
    intro t a h
    rw [hC''] at h
    rcases h with h | ⟨v, -, hv⟩
    · exact hf.boundary_notMem t a h
    · exact hbsG t a v hv
  set γ : ι ⊕ ι → Homology ℤ (Cover U (offMap P.map (coreUnion f))) k := fun t =>
    sphereImage (liftOff (coreUnion f) (boundarySpheres f t) (hf.boundary_notMem t)) with hγ
  set γW : ι ⊕ ι → Homology ℤ (Cover U (offMap P.map C'')) k := fun t =>
    sphereImage (liftOff C'' (boundarySpheres f t) (hWmem t)) with hγW
  set β : (ι ⊕ Fin s) ⊕ (ι ⊕ Fin s) → Homology ℤ (Cover U (offMap P.map (coreUnion g))) k :=
    fun t => sphereImage (liftOff (coreUnion g) (boundarySpheres g t) (hg.boundary_notMem t))
    with hβ
  have equiv : ∀ {D D' : Set P.manifold} (h : D ⊆ D') (p : π) x,
      coverRestrict (U := U) (φ := P.map) h (p • x) = p • coverRestrict h x :=
    fun _ _ _ => rfl
  have hγWγ : ∀ t, Homology.map ℤ (coverRestrict (U := U) (φ := P.map) hCC'') k (γW t) = γ t :=
    fun t => (map_sphereImage _ _).trans (congrArg _ (ContinuousMap.ext fun _ => rfl))
  have hγWβ : ∀ t, Homology.map ℤ (coverRestrict (U := U) (φ := P.map) hC'C'') k (γW t) =
      β (Sum.map Sum.inl Sum.inl t) := by
    intro t
    refine (map_sphereImage _ _).trans (congrArg _ (ContinuousMap.ext fun a => ?_))
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    · exact congrArg (fun x : Cover U P.map => x.1.1) (hgb t a).symm
    · exact congrArg (fun x : Cover U P.map => x.1.2) (hgb t a).symm
  have hinc : ∀ t, Homology.map ℤ (coverRestrict (U := U) (φ := P.map) hCC') k
      (β (Sum.map Sum.inl Sum.inl t)) = γ t := by
    intro t
    refine (map_sphereImage _ _).trans (congrArg _ (ContinuousMap.ext fun a => ?_))
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    · exact congrArg (fun x : Cover U P.map => x.1.1) (hgb t a)
    · exact congrArg (fun x : Cover U P.map => x.1.2) (hgb t a)
  have hβmer : ∀ j, Homology.map ℤ (coverRestrict (U := U) (φ := P.map) hCC') k
      (β (Sum.inl (Sum.inr j))) = 0 := by
    intro j
    have hc : Continuous fun v : V =>
        coverRestrict (U := U) (φ := P.map) hCC' (liftOff (coreUnion g)
          (boundarySpheres g (Sum.inl (Sum.inr j))) (hg.boundary_notMem _) (basePoint k)) :=
      continuous_const
    let : TopologicalSpace π := ⊥
    have : DiscreteTopology π := ⟨rfl⟩
    set mer : C(HandleSphere (k + 1), V) :=
      (⟨modelTube k j, (contMDiff_modelTube j).continuous⟩ :
        C(HandleSphere (k + 1) × F₁, V)).comp (meridian k) with hmerdef
    have e : (coverRestrict (U := U) (φ := P.map) hCC').comp (liftOff (coreUnion g)
        (boundarySpheres g (Sum.inl (Sum.inr j))) (hg.boundary_notMem _)) =
        (sheet (π := π) hlam hGC 1).comp mer := by
      refine ContinuousMap.ext fun a => Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
      · exact (congrArg (fun x : Cover U P.map => x.1.1) (hmer j a)).trans (hlam _)
      · change _ = (1 : π) • (lam (mer a)).1.2
        rw [one_smul]
        exact congrArg (fun x : Cover U P.map => x.1.2) (hmer j a)
    refine (map_sphereImage _ _).trans ?_
    rw [e]
    exact sphereImage_comp_eq_zero hk1 _ _
  have hβpar : ∀ j, β (Sum.inr (Sum.inr j)) = 0 := fun j =>
    sphereImage_parallel hk1 hlam hGC hGo hC' j _
      (fun a => (congrArg (fun x : Cover U P.map => x.1.1) (hpar j a)).trans (hlam _))
      (fun a => congrArg (fun x : Cover U P.map => x.1.2) (hpar j a))
  refine Submodule.ext fun x => ?_
  rw [mem_adjoinPlanes]
  have hsum : ∑ t, op (x t) • β t =
      ∑ t, op (x (Sum.map Sum.inl Sum.inl t)) • β (Sum.map Sum.inl Sum.inl t) +
        ∑ j, op (x (Sum.inl (Sum.inr j))) • β (Sum.inl (Sum.inr j)) := by
    have h₀ : ∑ j, op (x (Sum.inr (Sum.inr j))) • β (Sum.inr (Sum.inr j)) = 0 :=
      Finset.sum_eq_zero fun j _ => by rw [hβpar, smul_zero]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, h₀, add_zero]
    exact add_right_comm _ _ _
  have hrg : x ∈ hg.relations ↔
      ∑ t, op (x (Sum.map Sum.inl Sum.inl t)) • β (Sum.map Sum.inl Sum.inl t) +
        ∑ j, op (x (Sum.inl (Sum.inr j))) • β (Sum.inl (Sum.inr j)) = 0 := by
    rw [← hsum]
    exact Iff.rfl
  have hrf : x ∘ Sum.map Sum.inl Sum.inl ∈ hf.relations ↔
      ∑ t, op (x (Sum.map Sum.inl Sum.inl t)) • γ t = 0 := Iff.rfl
  rw [hrg, hrf]
  have haW₁ : Homology.map ℤ (coverRestrict (U := U) (φ := P.map) hCC'') k
      (∑ t, op (x (Sum.map Sum.inl Sum.inl t)) • γW t) =
        ∑ t, op (x (Sum.map Sum.inl Sum.inl t)) • γ t := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun t _ => by
      rw [map_op_smul_of_equivariant _ (equiv hCC''), hγWγ]
  have haW₂ : Homology.map ℤ (coverRestrict (U := U) (φ := P.map) hC'C'') k
      (∑ t, op (x (Sum.map Sum.inl Sum.inl t)) • γW t) =
        ∑ t, op (x (Sum.map Sum.inl Sum.inl t)) • β (Sum.map Sum.inl Sum.inl t) := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun t _ => by
      rw [map_op_smul_of_equivariant _ (equiv hC'C''), hγWβ]
  have hold : ∑ t, op (x (Sum.map Sum.inl Sum.inl t)) • γ t = 0 →
      ∑ t, op (x (Sum.map Sum.inl Sum.inl t)) • β (Sum.map Sum.inl Sum.inl t) = 0 := by
    intro h
    have h₀ : ∑ t, op (x (Sum.map Sum.inl Sum.inl t)) • γW t = 0 :=
      hWinj (by rw [haW₁, h, map_zero])
    rw [← haW₂, h₀, map_zero]
  constructor
  · intro h
    have h₁ : ∑ t, op (x (Sum.map Sum.inl Sum.inl t)) • γ t = 0 := by
      have h' := congrArg (Homology.map ℤ (coverRestrict (U := U) (φ := P.map) hCC') k) h
      have e₁ : Homology.map ℤ (coverRestrict (U := U) (φ := P.map) hCC') k
          (∑ t, op (x (Sum.map Sum.inl Sum.inl t)) • β (Sum.map Sum.inl Sum.inl t)) =
            ∑ t, op (x (Sum.map Sum.inl Sum.inl t)) • γ t := by
        rw [map_sum]
        exact Finset.sum_congr rfl fun t _ => by
          rw [map_op_smul_of_equivariant _ (equiv hCC'), hinc]
      have e₂ : Homology.map ℤ (coverRestrict (U := U) (φ := P.map) hCC') k
          (∑ j, op (x (Sum.inl (Sum.inr j))) • β (Sum.inl (Sum.inr j))) = 0 := by
        rw [map_sum]
        exact Finset.sum_eq_zero fun j _ => by
          rw [map_op_smul_of_equivariant _ (equiv hCC'), hβmer, smul_zero]
      rwa [map_add, map_zero, e₁, e₂, add_zero] at h'
    refine ⟨h₁, fun j => ?_⟩
    rw [hold h₁, zero_add] at h
    exact meridians_independent hk hlam hGC hGo hC' hCC' _
      (fun j a => (congrArg (fun x : Cover U P.map => x.1.1) (hmer j a)).trans (hlam _))
      (fun j a => congrArg (fun x : Cover U P.map => x.1.2) (hmer j a)) _ h j
  · rintro ⟨h₁, h₂⟩
    rw [hold h₁, zero_add]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [h₂ j, op_zero, zero_smul]

theorem exists_adjoin_trivial_tubes (hk : 2 ≤ k) {P : DegreeOneNormalMap.{u} w U A ξ k z}
    (hP : IsConnectedMap k P.map) [Fintype ι] [DecidableEq ι] {f : ι → FramedTube U P.map k}
    (hf : P.IsTubeSystem f) (s : ℕ) :
    ∃ (g : ι ⊕ Fin s → FramedTube U P.map k) (hg : P.IsTubeSystem g),
      coreClass g = Sum.elim (coreClass f) 0 ∧
        hg.relations = adjoinPlanes (Fin s) hf.relations := by
  have hk1 : 1 ≤ k := le_trans one_le_two hk
  obtain ⟨f', hf', hff, K, hKc, hfK, y, hyK, hyi⟩ := exists_shrunk_tubes hP hf
  obtain ⟨G, lam, hGo, hGd, hlam, hGK, hGi, hsign⟩ :=
    exists_signedChart (exists_lift_cover U P.map) P.degreeOne.orientation hKc hyK hyi
  obtain ⟨new, hnew⟩ : ∃ new : Fin s → FramedTube U P.map k,
      ∀ j p, new j p = lam (modelTube k j p) :=
    ⟨fun j => lam.comp ⟨modelTube k j, (contMDiff_modelTube j).continuous⟩, fun _ _ => rfl⟩
  have hnewval : ∀ (j : Fin s) p, (new j p).1.1 = G (modelTube k j p) := fun j p => by
    rw [hnew, hlam]
  have hnewframed : ∀ j : Fin s, IsFramedTube P.framing P.degreeOne.orientation
      (oddCoordinates k) (new j) := fun j =>
    isFramedTube_modelTube hGo hGd hGi hnewval j (hsign j (new j) (hnew j))
  have hg : P.IsTubeSystem (Sum.elim f' new) :=
    isTubeSystem_sumElim hf' hnewframed hnewval hGo (fun i p v h => hGK v (h ▸ hfK i p))
  have h0 : ∀ i a, f' i (a, 0) = f i (a, 0) := fun i a =>
    hff i a 0 (by rw [norm_zero]; exact zero_le_one)
  refine ⟨Sum.elim f' new, hg, ?_, ?_⟩
  · funext i
    rcases i with i | j
    · refine congrArg sphereImage (ContinuousMap.ext fun a => ?_)
      exact h0 i a
    · exact sphereImage_modelCore hk1 lam j (new j) (hnew j)
  have hGC : ∀ v, G v ∉ coreUnion f := by
    intro v h
    obtain ⟨i, a, ha⟩ := mem_iUnion.1 h
    refine hGK v ?_
    rw [← ha]
    change (f i (a, 0)).1.1 ∈ K
    rw [← h0]
    exact hfK i _
  have hC' : coreUnion (Sum.elim f' new) =
      coreUnion f ∪ ⋃ j : Fin s, G '' modelCore k j := by
    have h₁ : ∀ i a, (Sum.elim f' new (Sum.inl i) (a, 0)).1.1 = (f i (a, 0)).1.1 := fun i a =>
      congrArg (fun x : Cover U P.map => x.1.1) (h0 i a)
    refine Subset.antisymm (fun m hm => ?_) (union_subset (fun m hm => ?_) fun m hm => ?_)
    · obtain ⟨i, a, rfl⟩ := mem_iUnion.1 hm
      rcases i with i | j
      · exact Or.inl (mem_iUnion.2 ⟨i, a, (h₁ i a).symm⟩)
      · exact Or.inr (mem_iUnion.2 ⟨j, _, mem_range_self a, (hnewval j _).symm⟩)
    · obtain ⟨i, a, rfl⟩ := mem_iUnion.1 hm
      exact mem_iUnion.2 ⟨Sum.inl i, a, h₁ i a⟩
    · obtain ⟨j, _, ⟨a, rfl⟩, rfl⟩ := mem_iUnion.1 hm
      exact mem_iUnion.2 ⟨Sum.inr j, a, hnewval j _⟩
  have hgb : ∀ t a, boundarySpheres (Sum.elim f' new) (Sum.map Sum.inl Sum.inl t) a =
      boundarySpheres f t a := by
    rintro (i | i) a
    · exact hff i _ _ (le_of_eq (mem_sphere_zero_iff_norm.1 a.2))
    · exact hff i _ _ (le_of_eq (mem_sphere_zero_iff_norm.1 (basePoint k).2))
  have hbsK : ∀ t a, (boundarySpheres f t a).1.1 ∈ K := by
    intro t a
    rw [← hgb]
    rcases t with i | i
    · exact hfK i _
    · exact hfK i _
  have hbsG : ∀ t a v, G v ≠ (boundarySpheres f t a).1.1 := fun t a v h =>
    hGK v (h ▸ hbsK t a)
  have hmer : ∀ (j : Fin s) a, boundarySpheres (Sum.elim f' new) (Sum.inl (Sum.inr j)) a =
      lam (modelTube k j (basePoint k, a.1)) := fun j a => hnew j _
  have hpar : ∀ (j : Fin s) a, boundarySpheres (Sum.elim f' new) (Sum.inr (Sum.inr j)) a =
      lam (modelTube k j (a, (basePoint k).1)) := fun j a => hnew j _
  exact relations_adjoin hk hf hg hGo hlam hGC hC' hbsG hgb hmer hpar

end Adjoin

end Novikov.WallSurgery.Odd
