module

public import Novikov.WallSurgery.Tori.Assembly
public import Novikov.WallSurgery.Tori.OddTorus
public import Novikov.StableHomeomorphism.Torus
public import Novikov.StableHomeomorphism.Pullback
public import Mathlib.Geometry.Manifold.Diffeomorph

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (CompactManifold HandleSphere openUnitBall)
open StableSmoothing (TorusCover standardTorusStructure latticeScaling)

variable {n : ℕ}

def flatModel (n : ℕ) : (Fin n → ℝ) ≃L[ℝ] (Fin (0 + n) → ℝ) :=
  (LinearEquiv.funCongrLeft ℝ ℝ (finCongr (Nat.zero_add n))).toContinuousLinearEquiv

def flatChart (h : 0 < 0 + n) : OpenPartialHomeomorph (Fin n → ℝ) (ManifoldHalfSpace (0 + n)) :=
  (flatModel n).toHomeomorph.toOpenPartialHomeomorph.trans (halfEmbed h)

instance : Unique (Disc 0) :=
  ⟨⟨⟨0, mem_closedBall_self zero_le_one⟩⟩, fun _ => Subtype.ext (Subsingleton.elim _ _)⟩

def emptyCollar {M : Type} [TopologicalSpace M] [ChartedSpace (ManifoldHalfSpace (0 + n)) M]
    (f : C(M, Target 0 n)) : Collar f ⊤ where
  toFun a := isEmptyElim a.1.1
  isLocalDiffeomorph a := isEmptyElim a.1.1
  eq_iff a := isEmptyElim a.1.1
  map_toFun a := isEmptyElim a.1.1
  range_toFun := by
    refine Set.ext fun q => ⟨?_, ?_⟩
    · rintro ⟨a, _⟩
      exact isEmptyElim a.1.1
    · rintro ⟨u, _⟩
      exact isEmptyElim u

theorem contMDiff_flatChart (h : 0 < 0 + n) :
    ContMDiff 𝓘(ℝ, Fin n → ℝ) (manifoldModel (0 + n)) ∞ (flatChart h) :=
  (contMDiff_halfEmbed h).comp (flatModel n).contDiff.contMDiff

theorem contMDiffOn_flatChart_symm (h : 0 < 0 + n) :
    ContMDiffOn (manifoldModel (0 + n)) 𝓘(ℝ, Fin n → ℝ) ∞ (flatChart h).symm
      (flatChart h).target := by
  have h₁ : ContMDiff 𝓘(ℝ, Fin (0 + n) → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ (flatModel n).symm :=
    (flatModel n).symm.contDiff.contMDiff
  exact h₁.comp_contMDiffOn ((contMDiffOn_halfEmbed_symm h).mono fun y hy => hy.1)

def Copy (τ : Type) : Type := τ

instance (τ : Type) [TopologicalSpace τ] : TopologicalSpace (Copy τ) :=
  inferInstanceAs (TopologicalSpace τ)

instance (τ : Type) [TopologicalSpace τ] [T2Space τ] : T2Space (Copy τ) :=
  inferInstanceAs (T2Space τ)

instance (τ : Type) [TopologicalSpace τ] [CompactSpace τ] : CompactSpace (Copy τ) :=
  inferInstanceAs (CompactSpace τ)

instance (τ : Type) [TopologicalSpace τ] [SecondCountableTopology τ] :
    SecondCountableTopology (Copy τ) :=
  inferInstanceAs (SecondCountableTopology τ)

def copyHomeomorph (τ : Type) [TopologicalSpace τ] : τ ≃ₜ Copy τ := Homeomorph.refl τ

theorem exists_structure_of_homotopyEquiv (hn : 0 < n) (τ : Type) [TopologicalSpace τ] [T2Space τ]
    [SecondCountableTopology τ] [CompactSpace τ] [ChartedSpace (Fin n → ℝ) τ]
    [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ τ] (h : ContinuousMap.HomotopyEquiv τ (UnitAddTorus (Fin n))) :
    ∃ (y : StructureRep 0 n)
      (K : τ ≃ₘ⟮𝓘(ℝ, Fin n → ℝ), manifoldModel (0 + n)⟯ y.manifold),
        ∀ t, (y.map (K t)).2 = h t := by
  have h0 : 0 < 0 + n := by omega
  set c₀ := copyHomeomorph τ with hc₀
  set g := flatChart h0 with hg
  set S : Set (OpenPartialHomeomorph (Copy τ) (ManifoldHalfSpace (0 + n))) :=
    {e | ∃ c ∈ atlas (Fin n → ℝ) τ, e = (c.symm.trans c₀.toOpenPartialHomeomorph).symm.trans g}
    with hS
  have cmax : ∀ c ∈ atlas (Fin n → ℝ) τ,
      c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) ∞ τ := fun c hc =>
    IsManifold.subset_maximalAtlas hc
  have mem_src : ∀ (c : OpenPartialHomeomorph τ (Fin n → ℝ)) (x : τ), x ∈ c.source →
      c₀ x ∈ ((c.symm.trans c₀.toOpenPartialHomeomorph).symm.trans g).source := by
    intro c x hx
    exact ⟨⟨mem_univ _, hx⟩, mem_univ _, mem_univ _⟩
  have cov : ∀ p : Copy τ, ∃ e ∈ S, p ∈ e.source := fun p =>
    ⟨_, ⟨chartAt (Fin n → ℝ) (c₀.symm p), chart_mem_atlas _ _, rfl⟩,
      mem_src _ _ (mem_chart_source _ (c₀.symm p))⟩
  have tr : ∀ e ∈ S, ∀ e' ∈ S, ContMDiffOn (manifoldModel (0 + n)) (manifoldModel (0 + n)) ∞
      (e.symm.trans e') (e.symm.trans e').source := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨c', hc', rfl⟩
    refine contMDiffOn_transition (I := manifoldModel (0 + n)) (J := 𝓘(ℝ, Fin n → ℝ))
      (J' := 𝓘(ℝ, Fin n → ℝ)) _ _ _ _ (contMDiffOn_flatChart_symm h0)
      (contMDiff_flatChart h0).contMDiffOn ?_
    have h₁ := contMDiffOn_symm_of_mem_maximalAtlas (cmax c hc)
    have h₂ := contMDiffOn_of_mem_maximalAtlas (cmax c' hc')
    refine (h₂.comp (h₁.mono ?_) ?_).congr ?_
    · intro u hu
      exact hu.1.1
    · intro u hu
      exact hu.2.2
    · intro u _
      rfl
  obtain ⟨ρ, hρ⟩ := exists_diffStructure_of_atlas (I := manifoldModel (0 + n)) S cov tr
  let _ := ρ.chartedSpace
  have := ρ.isManifold
  have ld : IsLocalDiffeomorph 𝓘(ℝ, Fin n → ℝ) (manifoldModel (0 + n)) ∞ (c₀ : τ → Copy τ) := by
    intro x
    set c := chartAt (Fin n → ℝ) x with hc
    have hx : x ∈ c.source := mem_chart_source _ x
    let Φ : PartialDiffeomorph 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) τ (Fin n → ℝ) ∞ :=
      { toPartialEquiv := c.toPartialEquiv
        open_source := c.open_source
        open_target := c.open_target
        contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas (cmax c (chart_mem_atlas _ x))
        contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas (cmax c (chart_mem_atlas _ x)) }
    have s₁ := Φ.isLocalDiffeomorphAt _ _ _ hx
    have s₂ := isLocalDiffeomorphAt_of_chart (I := manifoldModel (0 + n))
      (J := 𝓘(ℝ, Fin n → ℝ)) ρ (c.symm.trans c₀.toOpenPartialHomeomorph) g
      (hρ ⟨c, chart_mem_atlas _ x, rfl⟩) (contMDiff_flatChart h0).contMDiffOn
      (contMDiffOn_flatChart_symm h0) (a := c x) ⟨c.map_source hx, mem_univ _⟩
      ⟨mem_univ _, mem_univ _⟩
    refine isLocalDiffeomorphAt_congr (IsLocalDiffeomorphAt.comp (K := manifoldModel (0 + n))
      (P := Copy τ) s₁ s₂) ?_
    filter_upwards [c.open_source.mem_nhds hx] with w hw
    exact (congrArg c₀ (c.left_inv hw)).symm
  let K : τ ≃ₘ⟮𝓘(ℝ, Fin n → ℝ), manifoldModel (0 + n)⟯ Copy τ :=
    { toEquiv := c₀.toEquiv
      contMDiff_toFun := ld.contMDiff
      contMDiff_invFun := contMDiff_of_isLocalDiffeomorph_inverse ld c₀.symm c₀.symm_apply_apply
        c₀.apply_symm_apply }
  let M : CompactManifold.{0} (manifoldModel (0 + n)) :=
    { carrier := Copy τ
      charts := ρ.chartedSpace
      smooth := ρ.isManifold }
  let f : C(M, Target 0 n) := ⟨fun q : Copy τ => (default, h (c₀.symm q)),
    continuous_const.prodMk (h.toFun.continuous.comp c₀.symm.continuous)⟩
  have bd : ∀ p ∈ (manifoldModel (0 + n)).boundary M,
      ‖((f p).1 : EuclideanSpace ℝ (Fin 0))‖ = 1 := by
    intro p hp
    obtain ⟨e, he, hpe⟩ := cov p
    have h1 := (mem_boundary_iff_atlas (V := M) h0 (e := e) (hρ he) hpe).1 hp
    obtain ⟨c, hc, rfl⟩ := he
    refine absurd h1 ?_
    set u := (c.symm.trans c₀.toOpenPartialHomeomorph).symm p with hu
    change Function.update (flatModel n u) ⟨0, h0⟩ (Real.exp (flatModel n u ⟨0, h0⟩)) ⟨0, h0⟩ ≠ 0
    rw [Function.update_self]
    exact (Real.exp_pos _).ne'
  refine ⟨⟨M, f, bd, emptyCollar f, ?_⟩, K, fun t => ?_⟩
  · refine ⟨(c₀.symm.toHomotopyEquiv.trans h).trans
      (Homeomorph.uniqueProd (Disc 0) (Torus n)).symm.toHomotopyEquiv, ?_⟩
    exact ContinuousMap.ext fun _ => rfl
  · exact congrArg h (c₀.symm_apply_apply t)

theorem exists_diffeomorph_torus_cover_of_even (n : ℕ) (hn : 6 ≤ n) (he : Even n) (τ : Type)
    [TopologicalSpace τ] [T2Space τ] [SecondCountableTopology τ] [CompactSpace τ]
    [ChartedSpace (Fin n → ℝ) τ] [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ τ]
    (h : ContinuousMap.HomotopyEquiv τ (UnitAddTorus (Fin n))) :
    ∃ (k : ℕ) (hk : k ≠ 0),
      letI := pullbackChartedSpace (H := Fin n → ℝ)
        (isLocalHomeomorph_pullback_fst (f := ⇑h.toFun) h.toFun.continuous
          (isLocalHomeomorph_torusCovering n hk))
      Nonempty (UnitAddTorus (Fin n) ≃ₘ⟮𝓘(ℝ, Fin n → ℝ), 𝓘(ℝ, Fin n → ℝ)⟯
        Function.Pullback h.toFun (torusCovering n k)) := by
  obtain ⟨y, K, hK⟩ := exists_structure_of_homotopyEquiv (by omega) τ h
  obtain ⟨y₀, hstd, hmod⟩ := exists_isStandard 0 n (by omega)
  obtain ⟨l, hl, y', ⟨p, hp⟩, D, _, _⟩ := exists_cover_sEquiv_standard hn he y y₀ hstd hmod
  refine ⟨l, hl, ?_⟩
  set hlh := isLocalHomeomorph_pullback_fst (f := ⇑h.toFun) h.toFun.continuous
    (isLocalHomeomorph_torusCovering n hl) with hlh'
  let _ := pullbackChartedSpace (H := Fin n → ℝ) hlh
  obtain ⟨e₀, he₀, _⟩ := hmod
  obtain ⟨emb, hemb, hmap⟩ := hstd
  set T : UnitAddTorus (Fin n) → y₀.manifold := fun t => e₀.symm (default, t) with hT
  have Tld : IsLocalDiffeomorph 𝓘(ℝ, Fin n → ℝ) (manifoldModel (0 + n)) ∞ T := by
    intro t
    set c := _root_.Novikov.torusChart (_root_.Novikov.torusChartCenter t) with hc
    have ht : t ∈ c.source := _root_.Novikov.mem_torusChart_source t
    have cmax : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) ∞ (UnitAddTorus (Fin n)) :=
      IsManifold.subset_maximalAtlas ⟨_, rfl⟩
    let Φ : PartialDiffeomorph 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) (UnitAddTorus (Fin n))
        (Fin n → ℝ) ∞ :=
      { toPartialEquiv := c.toPartialEquiv
        open_source := c.open_source
        open_target := c.open_target
        contMDiffOn_toFun := contMDiffOn_of_mem_maximalAtlas cmax
        contMDiffOn_invFun := contMDiffOn_symm_of_mem_maximalAtlas cmax }
    have s₁ := Φ.isLocalDiffeomorphAt _ _ _ ht
    let z₀ : openUnitBall 0 := ⟨0, mem_ball_self one_pos⟩
    let ι : (Fin n → ℝ) ≃ₘ⟮𝓘(ℝ, Fin n → ℝ), (𝓡 0).prod 𝓘(ℝ, Fin n → ℝ)⟯
        openUnitBall 0 × (Fin n → ℝ) :=
      { toFun := fun v => (z₀, v)
        invFun := Prod.snd
        left_inv := fun _ => rfl
        right_inv := fun w => Prod.ext (Subtype.ext (Subsingleton.elim _ _)) rfl
        contMDiff_toFun := contMDiff_const.prodMk contMDiff_id
        contMDiff_invFun := contMDiff_snd }
    have s₂ := ι.isLocalDiffeomorph (c t)
    refine isLocalDiffeomorphAt_congr (IsLocalDiffeomorphAt.comp (K := manifoldModel (0 + n))
      (P := y₀.manifold) (IsLocalDiffeomorphAt.comp (K := (𝓡 0).prod 𝓘(ℝ, Fin n → ℝ))
        (P := openUnitBall 0 × (Fin n → ℝ)) s₁ s₂) (hemb _)) ?_
    filter_upwards [c.open_source.mem_nhds ht] with w hw
    change e₀.symm (default, w) = emb (z₀, c w)
    apply e₀.injective
    rw [e₀.apply_symm_apply, he₀, hmap]
    refine Prod.ext (Subsingleton.elim _ _) ?_
    exact (c.left_inv hw).symm
  let Td : UnitAddTorus (Fin n) ≃ₘ⟮𝓘(ℝ, Fin n → ℝ), manifoldModel (0 + n)⟯ y₀.manifold :=
    { toFun := T
      invFun := fun q => (e₀ q).2
      left_inv := fun t => by
        change (e₀ (e₀.symm (default, t))).2 = t
        rw [e₀.apply_symm_apply]
      right_inv := fun q => by
        change e₀.symm (default, (e₀ q).2) = q
        refine (e₀.symm_apply_eq).2 (Prod.ext (Subsingleton.elim _ _) rfl)
      contMDiff_toFun := Tld.contMDiff
      contMDiff_invFun := contMDiff_of_isLocalDiffeomorph_inverse Tld _
        (fun t => by
          change (e₀ (e₀.symm (default, t))).2 = t
          rw [e₀.apply_symm_apply])
        (fun q => (e₀.symm_apply_eq).2 (Prod.ext (Subsingleton.elim _ _) rfl)) }
  have hover : ∀ q, h.toFun (K.symm (p q)) = torusCovering n l (y'.map q).2 := fun q => by
    have h₁ := hK (K.symm (p q))
    rw [K.apply_symm_apply, hp.2.1] at h₁
    exact h₁.symm
  set P := Function.Pullback h.toFun (torusCovering n l) with hP
  set Ψ : y'.manifold → P := fun q => ⟨(K.symm (p q), (y'.map q).2), hover q⟩ with hΨ
  have pc : Continuous p := (show IsLocalDiffeomorph _ _ ∞ p from hp.1).contMDiff.continuous
  have Ψc : Continuous Ψ := Continuous.subtype_mk ((K.symm.continuous.comp pc).prodMk
    (continuous_snd.comp y'.map.continuous)) _
  have Ψinj : Injective Ψ := by
    intro q q' hqq
    have h₁ : p q = p q' := K.symm.injective (congrArg (fun w : P => w.1.1) hqq)
    have h₂ : y'.map q = y'.map q' :=
      Prod.ext (Subsingleton.elim _ _) (congrArg (fun w : P => w.1.2) hqq)
    exact (hp.2.2 (p q) (y'.map q) (hp.2.1 q)).unique ⟨rfl, rfl⟩ ⟨h₁.symm, h₂.symm⟩
  have Ψsurj : Surjective Ψ := by
    rintro ⟨⟨t, z⟩, htz⟩
    have h₁ : y.map (K t) = coverMap (fun _ => l) (default, z) :=
      Prod.ext (Subsingleton.elim _ _) ((hK t).trans htz)
    obtain ⟨q, hq₁, hq₂⟩ := (hp.2.2 (K t) _ h₁).exists
    have hq₃ : (y'.map q).2 = z := by rw [hq₂]
    refine ⟨q, Subtype.ext (Prod.ext ?_ hq₃)⟩
    change K.symm (p q) = t
    rw [hq₁, K.symm_apply_apply]
  have Ψld : IsLocalDiffeomorph (manifoldModel (0 + n)) 𝓘(ℝ, Fin n → ℝ) ∞ Ψ := by
    intro q
    have g := isLocalDiffeomorphAt_of_pullbackCharts (E := Fin n → ℝ) hlh (Ψ q)
    have gi := g.localInverse_isLocalDiffeomorphAt
    have s₁ := IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ, Fin n → ℝ)) (P := τ) (hp.1 q)
      (K.symm.isLocalDiffeomorph (p q))
    have hev : ∀ᶠ w in 𝓝 q, g.localInverse (Ψ w).1.1 = Ψ w :=
      Ψc.continuousAt.eventually g.localInverse_eventuallyEq_left
    refine isLocalDiffeomorphAt_congr (IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ, Fin n → ℝ)) (P := P)
      s₁ gi) ?_
    filter_upwards [hev] with w hw
    exact hw.symm
  have : HasGroupoid P (contDiffGroupoid ∞ 𝓘(ℝ, Fin n → ℝ)) := hasGroupoid_pullback hlh _
  set E := Equiv.ofBijective Ψ ⟨Ψinj, Ψsurj⟩ with hE
  let Ψd : y'.manifold ≃ₘ⟮manifoldModel (0 + n), 𝓘(ℝ, Fin n → ℝ)⟯ P :=
    { toEquiv := E
      contMDiff_toFun := Ψld.contMDiff
      contMDiff_invFun := contMDiff_of_isLocalDiffeomorph_inverse Ψld E.symm
        E.symm_apply_apply E.apply_symm_apply }
  exact ⟨(Td.trans D.symm).trans Ψd⟩

theorem exists_diffeomorph_torus_cover_of_homotopyEquiv (n : ℕ) (hn : 6 ≤ n) (τ : Type)
    [TopologicalSpace τ] [T2Space τ] [SecondCountableTopology τ] [CompactSpace τ]
    [ChartedSpace (Fin n → ℝ) τ] [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ τ]
    (h : ContinuousMap.HomotopyEquiv τ (UnitAddTorus (Fin n))) :
    ∃ (k : ℕ) (hk : k ≠ 0),
      letI := pullbackChartedSpace (H := Fin n → ℝ)
        (isLocalHomeomorph_pullback_fst (f := ⇑h.toFun) h.toFun.continuous
          (isLocalHomeomorph_torusCovering n hk))
      Nonempty (UnitAddTorus (Fin n) ≃ₘ⟮𝓘(ℝ, Fin n → ℝ), 𝓘(ℝ, Fin n → ℝ)⟯
        Function.Pullback h.toFun (torusCovering n k)) := by
  rcases Nat.even_or_odd n with he | ho
  · exact exists_diffeomorph_torus_cover_of_even n hn he τ h
  · exact exists_diffeomorph_torus_cover_of_succ n hn (fun σ _ _ _ _ _ _ h =>
      exists_diffeomorph_torus_cover_of_even (n + 1) (by omega) ho.add_one σ h) τ h

theorem exists_diffeomorph_torus_cover_of_homeomorph (n : ℕ) (hn : 6 ≤ n) (τ : Type)
    [TopologicalSpace τ] [ChartedSpace (Fin n → ℝ) τ] [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ τ]
    (h : τ ≃ₜ UnitAddTorus (Fin n)) :
    ∃ (k : ℕ) (hk : k ≠ 0),
      letI := pullbackChartedSpace (H := Fin n → ℝ)
        (isLocalHomeomorph_pullback_fst (f := ⇑h) h.continuous
          (isLocalHomeomorph_torusCovering n hk))
      Nonempty (UnitAddTorus (Fin n) ≃ₘ⟮𝓘(ℝ, Fin n → ℝ), 𝓘(ℝ, Fin n → ℝ)⟯
        Function.Pullback h (torusCovering n k)) := by
  have : T2Space τ := h.symm.t2Space
  have : CompactSpace τ := h.symm.compactSpace
  have : SecondCountableTopology τ := h.isEmbedding.secondCountableTopology
  exact exists_diffeomorph_torus_cover_of_homotopyEquiv n hn τ h.toHomotopyEquiv

end Novikov.WallSurgery.Tori
