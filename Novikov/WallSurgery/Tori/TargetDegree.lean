module

public import Novikov.WallSurgery.Even.AugmentedCocycle
public import Novikov.WallSurgery.Even.OrientedChain
public import Novikov.WallSurgery.Even.ChainLift
public import Novikov.WallSurgery.Even.Duality
public import Novikov.WallSurgery.Normal.Boundary
public import Novikov.WallSurgery.Tori.ObstructionBase
public import Novikov.WallSurgery.Tori.Model

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori

open _root_.Set Function Metric Filter Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Topology.SingularHomology.BarycentricSubdivision OAI.Topology.HomotopyGroup
open Novikov.LefschetzDuality
open _root_.Novikov.WallSurgery.Even (UniversalCover IsPoincarePair twistRelations twistedCap
  twistedDeckSum IsTwistedCycle exists_chain_of_charts chainLift push_chainLift
  chainLift_supportedIn intCast_int)
open _root_.Novikov.StableSmoothing (TorusCover)
open scoped Manifold ContDiff

theorem isCollaredManifold_boundary {m N : ℕ} (h : m = N + 1)
    (M : SmoothCobordism.CompactManifold.{0} (manifoldModel m)) :
    IsCollaredManifold N ((manifoldModel m).boundary M) := by
  subst h
  obtain ⟨B, ⟨β⟩⟩ := _root_.Novikov.WallSurgery.Normal.exists_boundaryManifold M
  rw [← β.range_eq]
  exact isCollaredManifold_range_boundaryParametrization β

theorem isCollaredManifold_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {A : Set X} {B : Set Y} (h : e ⁻¹' B = A) {n : ℕ}
    (hX : IsCollaredManifold n A) : IsCollaredManifold n B := by
  obtain ⟨c, hc, h0, ho⟩ := hX.collar
  obtain ⟨cI⟩ := hX.interiorCharts
  obtain ⟨cB⟩ := hX.boundaryCharts
  let eA : A ≃ₜ B := e.sets h.symm
  let eI : (Aᶜ : Set X) ≃ₜ (Bᶜ : Set Y) := e.sets (s := Aᶜ) (t := Bᶜ) (by rw [preimage_compl, h])
  let c' : B × unitInterval → Y := fun p => e (c (eA.symm p.1, p.2))
  have hc' : IsClosedEmbedding c' :=
    e.isClosedEmbedding.comp
      (hc.comp (eA.symm.prodCongr (Homeomorph.refl unitInterval)).isClosedEmbedding)
  refine ⟨⟨c', hc', fun b => ?_, ?_⟩, ?_, ?_⟩
  · change e (c (eA.symm b, 0)) = b
    rw [h0]
    exact congrArg Subtype.val (eA.apply_symm_apply b)
  · have e1 : c' '' {p | (p.2 : ℝ) < 1} = e '' (c '' {p | (p.2 : ℝ) < 1}) := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨_, ⟨(eA.symm p.1, p.2), hp, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
        refine ⟨(eA p.1, p.2), hp, ?_⟩
        change e (c (eA.symm (eA p.1), p.2)) = e (c p)
        rw [eA.symm_apply_apply]
    rw [e1]
    exact e.isOpenMap _ ho
  · let : ChartedSpace (Aᶜ : Set X) (Bᶜ : Set Y) :=
      eI.symm.toOpenPartialHomeomorph.singletonChartedSpace rfl
    exact ⟨ChartedSpace.comp (Fin (n + 1) → ℝ) (Aᶜ : Set X) (Bᶜ : Set Y)⟩
  · let : ChartedSpace A B := eA.symm.toOpenPartialHomeomorph.singletonChartedSpace rfl
    exact ⟨ChartedSpace.comp (Fin n → ℝ) A B⟩

theorem nonempty_manifoldCollar {X : Type} [TopologicalSpace X] [T2Space X] {A : Set X} {n : ℕ}
    (hX : IsCollaredManifold n A) : Nonempty (ManifoldCollar (TopCat.of X) A) := by
  obtain ⟨c, hc, h0, ho⟩ := hX.collar
  have e : Subtype.val ∘ hc.isEmbedding.toHomeomorph = c := rfl
  exact ⟨{ carrier := range c
           closed_carrier := hc.isClosed_range
           chart := hc.isEmbedding.toHomeomorph
           zero_apply := h0
           open_initial := by
             rw [e]
             exact ho }⟩

theorem mem_boundary_collarDomain_of_eq_zero {j n : ℕ} {O : Opens (SmoothCobordism.HandleSphere j)}
    (a : collarDomain j n O) (ha : (a.1.2.2 : ℝ) = 0) :
    a ∈ (collarModel j n).boundary (collarDomain j n O) := by
  have hv : IsLocalDiffeomorph (collarModel j n) (collarModel j n) ∞
      (Subtype.val : collarDomain j n O →
        SmoothCobordism.HandleSphere j × (Fin n → ℝ) × unitInterval) :=
    fun b => isLocalDiffeomorphAt_opensVal (I := collarModel j n) _ b
  rw [← hv.preimage_boundary (by simp), mem_preimage, ModelWithCorners.boundary_prod,
    ModelWithCorners.boundary_prod, boundary_Icc]
  exact Or.inl ⟨mem_univ _, Or.inl ⟨mem_univ _, Or.inl (Subtype.ext ha)⟩⟩

theorem isCollaredManifold_targetBoundary {k n N : ℕ} (h : k + 1 + n = N + 1) :
    IsCollaredManifold N (targetBoundary (k + 1) n : Set (Target (k + 1) n)) := by
  obtain ⟨y, -, hy⟩ := exists_isStandard (k + 1) n (by omega)
  obtain ⟨e, he, -⟩ := hy
  refine isCollaredManifold_homeomorph e ?_ (isCollaredManifold_boundary h y.manifold)
  ext p
  change ‖((e p).1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 ↔
    p ∈ (manifoldModel (k + 1 + n)).boundary y.manifold
  rw [show e p = y.map p from congrFun he p]
  refine ⟨fun hp => ?_, fun hp => y.norm_map p hp⟩
  have hm : p ∈ range y.collar.toFun := by
    rw [y.collar.range_toFun]
    set v : EuclideanSpace ℝ (Fin (k + 1)) := (y.map p).1.1 with hv
    refine ⟨⟨v, mem_sphere_zero_iff_norm.2 hp⟩, trivial, 1, by norm_num, ?_⟩
    rw [one_smul]
  obtain ⟨a, rfl⟩ := hm
  rw [y.collar.map_toFun, norm_collarPoint] at hp
  have ha : (a.1.2.2 : ℝ) = 0 := by linarith
  have hb := mem_boundary_collarDomain_of_eq_zero a ha
  rw [← y.collar.isLocalDiffeomorph.preimage_boundary (by simp)] at hb
  exact hb

theorem mem_intParam_target_of_norm_lt {k n : ℕ} (z : Target k n)
    (hz : ‖(z.1 : EuclideanSpace ℝ (Fin k))‖ < 1) (t : Fin n → ℝ) (ht : torusMk t = z.2) :
    z ∈ (intParam (k := k) fun i => t i - 1 / 2).target := by
  have hR := modelRadius_pos k
  set w : TorusCover k n :=
    (WithLp.ofLp (modelRadius k • (z.1 : EuclideanSpace ℝ (Fin k))), t) with hw
  have hwn : WithLp.toLp 2 w.1 = modelRadius k • (z.1 : EuclideanSpace ℝ (Fin k)) := rfl
  have hws : w ∈ (intParam (k := k) fun i => t i - 1 / 2).source := by
    refine mem_intParam_source.2 ⟨?_, fun i => ⟨?_, ?_⟩⟩
    · change ‖WithLp.toLp 2 w.1‖ < modelRadius k
      rw [hwn, norm_smul, Real.norm_of_nonneg hR.le]
      exact mul_lt_of_lt_one_right hR hz
    · change t i - 1 / 2 < t i
      linarith
    · change t i < t i - 1 / 2 + 1
      linarith
  have e : (intParam (k := k) fun i => t i - 1 / 2) w = z := by
    refine Prod.ext (Subtype.ext ?_) ht
    change (discPoint ((modelRadius k)⁻¹ • WithLp.toLp 2 w.1)).1 = z.1.1
    rw [hwn, inv_smul_smul₀ hR.ne', discPoint_of_le hz.le]
  rw [← e]
  exact (intParam _).map_source hws

theorem exists_isFundamentalChain_target {k n N : ℕ} (h : k + 1 + n = N + 1) (hN : 1 ≤ N) :
    ∃ z : Chains ℤ (Target (k + 1) n) (N + 1),
      IsFundamentalChain (targetBoundary (k + 1) n : Set (Target (k + 1) n)) N z := by
  set A : Set (Target (k + 1) n) := (targetBoundary (k + 1) n : Set (Target (k + 1) n)) with hA
  have hcol : IsCollaredManifold N A := isCollaredManifold_targetBoundary h
  obtain ⟨K⟩ := nonempty_manifoldCollar hcol
  obtain ⟨cI⟩ := hcol.interiorCharts
  have hAc : IsClosed A := (targetBoundary (k + 1) n).closed
  let L : TorusCover (k + 1) n ≃L[ℝ] (Fin (N + 1) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by
      rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
        Module.finrank_fin_fun, h])
  have hlt : ∀ x : (Aᶜ : Set (Target (k + 1) n)),
      ‖(x.1.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ < 1 :=
    fun x => lt_of_le_of_ne (norm_coe_disc_le x.1.1) x.2
  have hsurj : ∀ z : Torus n, ∃ t : Fin n → ℝ, torusMk t = z := fun z =>
    ⟨fun i => (QuotientAddGroup.mk_surjective (z i)).choose,
      funext fun i => (QuotientAddGroup.mk_surjective (z i)).choose_spec⟩
  choose t ht using fun x : (Aᶜ : Set (Target (k + 1) n)) => hsurj x.1.2
  let a : (Aᶜ : Set (Target (k + 1) n)) → Fin n → ℝ := fun x i => t x i - 1 / 2
  have hne : ∀ x : (Aᶜ : Set (Target (k + 1) n)), Nonempty (Aᶜ : Set (Target (k + 1) n)) :=
    fun x => ⟨x⟩
  have hval : IsOpenEmbedding (Subtype.val : (Aᶜ : Set (Target (k + 1) n)) → Target (k + 1) n) :=
    hAc.isOpen_compl.isOpenEmbedding_subtypeVal
  let f : (Aᶜ : Set (Target (k + 1) n)) →
      OpenPartialHomeomorph (Aᶜ : Set (Target (k + 1) n)) (Fin (N + 1) → ℝ) := fun x =>
    haveI := hne x
    ((hval.toOpenPartialHomeomorph Subtype.val).trans
      (intParam (k := k + 1) (a x)).symm).transHomeomorph L.toHomeomorph
  have hsource : ∀ x y : (Aᶜ : Set (Target (k + 1) n)), y ∈ (f x).source ↔
      y.1 ∈ (intParam (k := k + 1) (a x)).target := fun x y => by
    change y ∈ univ ∧ y.1 ∈ (intParam (k := k + 1) (a x)).target ↔ _
    simp
  have hf : ∀ x, x ∈ (f x).source := fun x =>
    (hsource x x).2 (mem_intParam_target_of_norm_lt x.1 (hlt x) (t x) (ht x))
  have hs : ∀ x, ∀ᶠ y in 𝓝 x,
      (fderiv ℝ ((f y).symm.trans (f x)) (f y y)).det ≠ 0 ∧
        (((1 : ℤˣ)) : ℤ) = ((1 : ℤˣ) : ℤ) *
          SignType.sign (fderiv ℝ ((f y).symm.trans (f x)) (f y y)).det := by
    intro x
    filter_upwards [(f x).open_source.mem_nhds (hf x)] with y hy
    have h1 : y.1 ∈ (intParam (k := k + 1) (a x)).target := (hsource x y).1 hy
    have h0 : y.1 ∈ (intParam (k := k + 1) (a y)).target := (hsource y y).1 (hf y)
    set w0 := (intParam (k := k + 1) (a y)).symm y.1 with hw0
    set w1 := (intParam (k := k + 1) (a x)).symm y.1 with hw1
    have hw0s : w0 ∈ (intParam (k := k + 1) (a y)).source :=
      (intParam (k := k + 1) (a y)).map_target h0
    have hw1s : w1 ∈ (intParam (k := k + 1) (a x)).source :=
      (intParam (k := k + 1) (a x)).map_target h1
    have e0 : modelMap w0 = y.1 := (intParam (k := k + 1) (a y)).right_inv h0
    have e1 : modelMap w1 = y.1 := (intParam (k := k + 1) (a x)).right_inv h1
    have hm : ∀ i, ∃ m : ℤ, w1.2 i = w0.2 i + m := fun i => by
      have h2 : torusMk w1.2 = torusMk w0.2 :=
        (congrArg Prod.snd e1).trans (congrArg Prod.snd e0).symm
      exact (torusMk_eq_iff _ _).1 h2 i
    choose m hm using hm
    have hdisc : w1.1 = w0.1 := rfl
    have hw1eq : w1 = w0 + (0, fun i => (m i : ℝ)) :=
      Prod.ext (by rw [hdisc, Prod.fst_add, add_zero]) (funext fun i => hm i)
    have hper : ∀ w : TorusCover (k + 1) n,
        modelMap (w + (0, fun i => (m i : ℝ))) = modelMap w := fun w => by
      refine Prod.ext ?_ ?_
      · change discPoint ((modelRadius (k + 1))⁻¹ • WithLp.toLp 2 (w.1 + 0)) = _
        rw [add_zero]
        rfl
      · exact torusMk_add_intCast w.2 m
    set v0 := f y y with hv0
    have hv0w : L.symm v0 = w0 := L.symm_apply_apply _
    have hT : (f y).symm.trans (f x) =ᶠ[𝓝 v0] fun v => v + L (0, fun i => (m i : ℝ)) := by
      have ht0 : ∀ᶠ v in 𝓝 v0, v ∈ (f y).target :=
        (f y).open_target.mem_nhds ((f y).map_source (hf y))
      have ht1 : ∀ᶠ v in 𝓝 v0, L.symm v ∈ (intParam (k := k + 1) (a y)).source := by
        refine L.symm.continuous.continuousAt.preimage_mem_nhds ?_
        rw [hv0w]
        exact (intParam (k := k + 1) (a y)).open_source.mem_nhds hw0s
      have ht2 : ∀ᶠ v in 𝓝 v0, L.symm v + (0, fun i => (m i : ℝ)) ∈
          (intParam (k := k + 1) (a x)).source := by
        refine (L.symm.continuous.add continuous_const).continuousAt.preimage_mem_nhds ?_
        change _ ∈ 𝓝 (L.symm v0 + (0, fun i => (m i : ℝ)))
        rw [hv0w, ← hw1eq]
        exact (intParam (k := k + 1) (a x)).open_source.mem_nhds hw1s
      filter_upwards [ht0, ht1, ht2] with v hv h1v h2v
      have hq : ((f y).symm v).1 = modelMap (L.symm v) := by
        have hr : f y ((f y).symm v) = v := (f y).right_inv hv
        have hr' : (intParam (k := k + 1) (a y)).symm ((f y).symm v).1 = L.symm v :=
          (L.symm_apply_apply _).symm.trans (congrArg L.symm hr)
        have hmem : ((f y).symm v).1 ∈ (intParam (k := k + 1) (a y)).target :=
          (hsource y _).1 ((f y).map_target hv)
        have h3 := (intParam (k := k + 1) (a y)).right_inv hmem
        rw [hr'] at h3
        exact h3.symm
      change L ((intParam (k := k + 1) (a x)).symm ((f y).symm v).1) =
        v + L (0, fun i => (m i : ℝ))
      have h4 : (intParam (k := k + 1) (a x)).symm (modelMap (L.symm v)) =
          L.symm v + (0, fun i => (m i : ℝ)) := by
        rw [← hper (L.symm v)]
        exact (intParam (k := k + 1) (a x)).left_inv h2v
      rw [hq, h4, map_add, L.apply_symm_apply]
    have hd : fderiv ℝ ((f y).symm.trans (f x)) v0 = ContinuousLinearMap.id ℝ _ := by
      rw [hT.fderiv_eq, fderiv_add_const, fderiv_fun_id]
    have hdet : (fderiv ℝ ((f y).symm.trans (f x)) v0).det = 1 := by
      rw [hd]
      exact LinearMap.det_id
    rw [hdet]
    exact ⟨one_ne_zero, by rw [sign_one, SignType.coe_one, mul_one]⟩
  obtain ⟨c, hc, -⟩ := exists_chain_of_charts K hAc hN f hf (fun _ => 1) hs
  exact ⟨c, hc⟩

theorem exists_sub_zsmul_mem {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [PathConnectedSpace X] {A : Set X} {N : ℕ} (hX : IsCollaredManifold N A)
    {z : Chains ℤ X (N + 1)} (hz : IsFundamentalChain A N z) (c : Chains ℤ X (N + 1))
    (hc : boundary ℤ N c ∈ supportedIn ℤ A N) :
    ∃ l : ℤ, c - l • z ∈
      LinearMap.range (boundary ℤ (N + 1)) ⊔ supportedIn ℤ A (N + 1) := by
  obtain ⟨D, hD⟩ := exists_lefschetzDuality_absolute ℤ hX hz (N + 1) 0 rfl
  have hcc : (supportedComplex ℤ A).projection.f (N + 1) c ∈
      (Relative.complex ℤ A).cycles (N + 1) :=
    (Subcomplex.projection_mem_cycles _).2 hc
  have hzc : (supportedComplex ℤ A).projection.f (N + 1) z ∈
      (Relative.complex ℤ A).cycles (N + 1) :=
    (Subcomplex.projection_mem_cycles _).2 hz.boundary_mem
  set u := (Relative.complex ℤ A).cycleClass _ hcc with hu
  obtain ⟨φ, hφ⟩ : ∃ φ : compactCocycles ℤ (∅ : Set X) 0, compactClass ℤ φ = D.symm u :=
    Submodule.mkQ_surjective _ (D.symm u)
  let x0 : X := Classical.arbitrary X
  set l : ℤ := φ.1 (generator (ContinuousMap.const _ x0)) with hl
  have hpt : ∀ a b : Simplex 0, a = b := fun a b => by
    refine Subtype.ext (funext fun i => ?_)
    have ha := a.2.2
    have hb := b.2.2
    rw [Fin.sum_univ_one] at ha hb
    have hi : i = 0 := Fin.ext (by omega)
    rw [hi, ha, hb]
  have hconst : ∀ σ : C(Simplex 0, X), φ.1 (generator σ) = l := by
    intro σ
    have e : σ = ContinuousMap.const _ (σ (vertex 0)) :=
      ContinuousMap.ext fun a => congrArg σ (hpt _ _)
    set γ := PathConnectedSpace.somePath (σ (vertex 0)) x0 with hγ
    let τ : C(Simplex 1, X) :=
      ⟨fun a => γ ⟨a.1 1, OAI.Analysis.FunctionSimplex.mem_Icc_of_mem_stdSimplex a.2 1⟩,
        γ.continuous.comp (((continuous_apply 1).comp continuous_subtype_val).subtype_mk _)⟩
    have h0 : τ.comp (facet 0) = ContinuousMap.const _ x0 := by
      refine ContinuousMap.ext fun a => ?_
      have ha : a = vertex 0 := hpt _ _
      subst ha
      refine (congrArg γ (Subtype.ext ?_)).trans γ.target
      change (facet (0 : Fin 2) (vertex (n := 0) 0)).1 1 = 1
      rw [facet_vertex]
      simp
    have h1 : τ.comp (facet 1) = ContinuousMap.const _ (σ (vertex 0)) := by
      refine ContinuousMap.ext fun a => ?_
      have ha : a = vertex 0 := hpt _ _
      subst ha
      refine (congrArg γ (Subtype.ext ?_)).trans γ.source
      change (facet (1 : Fin 2) (vertex (n := 0) 0)).1 1 = 0
      rw [facet_vertex]
      simp
    have hcob : coboundary ℤ 0 φ.1 = 0 := φ.2.2
    have h2 : φ.1 (boundary ℤ 0 (generator τ)) = 0 := DFunLike.congr_fun hcob (generator τ)
    rw [boundary_generator, Fin.sum_univ_two, h0, h1] at h2
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul, map_add,
      map_neg] at h2
    rw [e]
    linarith
  have hcap : capAt ℤ (N + 1) 0 (N + 1) rfl φ.1 z = l • z := by
    refine DFunLike.congr_fun (show capAt ℤ (N + 1) 0 (N + 1) rfl φ.1 =
      l • LinearMap.id from hom_ext fun σ => ?_) z
    have e : σ.comp (LefschetzDuality.frontFace (N + 1) (N + 1) le_rfl) = σ := by
      refine ContinuousMap.ext fun a => congrArg σ ?_
      have h1 : (Fin.castLE (le_refl (N + 1 + 1)) : Fin (N + 1 + 1) → Fin (N + 1 + 1)) = id :=
        funext fun i => Fin.ext rfl
      change OAI.Analysis.FunctionSimplex.stdSimplex.map (Fin.castLE _) a = a
      rw [h1]
      exact OAI.Analysis.FunctionSimplex.stdSimplex.map_id_apply a
    rw [capAt, linearExtend_generator, LinearMap.smul_apply, LinearMap.id_apply, hconst, e]
  obtain ⟨hcy, hDφ⟩ := hD φ
  rw [hφ, D.apply_symm_apply] at hDφ
  have e2 : capAt ℤ (N + 1) 0 (N + 1) rfl φ.1 (intCast ℤ (N + 1) z) = l • z := by
    rw [intCast_int, hcap]
  have hdiff : (supportedComplex ℤ A).projection.f (N + 1) (c - l • z) ∈
      (Relative.complex ℤ A).cycles (N + 1) := by
    refine (Subcomplex.projection_mem_cycles _).2 ?_
    change boundary ℤ N (c - l • z) ∈ supportedIn ℤ A N
    rw [map_sub, map_zsmul]
    exact sub_mem hc (Submodule.smul_mem _ _ hz.boundary_mem)
  have hzero : (Relative.complex ℤ A).cycleClass _ hdiff = 0 := by
    have h1 : (Relative.complex ℤ A).cycleClass _ hdiff =
        u - (Relative.complex ℤ A).cycleClass _ hcy := by
      rw [hu]
      change (Relative.complex ℤ A).quotientMap (N + 1) ⟨_, hdiff⟩ =
        (Relative.complex ℤ A).quotientMap (N + 1) ⟨_, hcc⟩ -
          (Relative.complex ℤ A).quotientMap (N + 1) ⟨_, hcy⟩
      rw [← map_sub]
      refine congrArg _ (Subtype.ext ?_)
      refine (map_sub ((supportedComplex ℤ A).projection.f (N + 1)) c (l • z)).trans ?_
      exact congrArg (_ - ·) (congrArg ((supportedComplex ℤ A).projection.f (N + 1)) e2.symm)
    rw [h1, ← hDφ, sub_self]
  have h3 := (Complex.cycleClass_eq_zero_iff _ _).1 hzero
  obtain ⟨w, hw⟩ := (Subcomplex.projection_mem_boundaries _).1 h3
  exact ⟨l, Submodule.mem_sup.2 ⟨boundary ℤ (N + 1) w, ⟨w, rfl⟩, _, hw, add_sub_cancel _ _⟩⟩

theorem exists_boundary_fundamentalChain {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {A : Set X} {N : ℕ} (hX : IsCollaredManifold N A)
    {z : Chains ℤ X (N + 1)} (hz : IsFundamentalChain A N z) :
    ∃ b : Chains ℤ A N, boundary ℤ N z = push ℤ (Chains.inclusion A) N b ∧
      ∀ x : A, IsLocalGenerator N x b := by
  obtain ⟨⟨C⟩, hA⟩ := hX.exists_collar
  obtain ⟨cB⟩ := hX.boundaryCharts
  have : CompactSpace A := isCompact_iff_compactSpace.1 hA.isCompact
  have hbc := C.isCompact_box (isCompact_univ : IsCompact (univ : Set A))
  set b := boundaryPart hz.family (C.box univ) hbc with hb
  refine ⟨b, ?_, fun x => boundaryPart_generator hz.family C isCompact_univ x (mem_univ x)⟩
  have h1 : boundary ℤ N z - push ℤ (Chains.inclusion A) N b ∈
      supportedIn ℤ (C.box univ)ᶜ N := boundaryPart_spec hz.family (C.box univ) hbc
  have h2 : boundary ℤ N z - push ℤ (Chains.inclusion A) N b ∈ supportedIn ℤ A N :=
    sub_mem hz.boundary_mem
      (push_supportedIn ℤ (Chains.inclusion A) (fun a _ => a.2) N (mem_supportedIn_univ b))
  have hAbox : A ⊆ C.box univ := fun a ha =>
    ⟨(⟨a, ha⟩, 0), ⟨mem_univ _, show ((0 : unitInterval) : ℝ) ≤ 1 / 2 by norm_num⟩,
      C.zero ⟨a, ha⟩⟩
  have h3 : boundary ℤ N z - push ℤ (Chains.inclusion A) N b ∈ supportedIn ℤ (∅ : Set X) N := by
    have h4 : simplicesIn A N ∩ simplicesIn (C.box univ)ᶜ N ⊆ simplicesIn (∅ : Set X) N :=
      fun σ hσ => (hσ.2 (vertex 0) (hAbox (hσ.1 (vertex 0)))).elim
    refine Finsupp.supported_mono h4 ?_
    rw [Finsupp.supported_inter]
    exact ⟨h2, h1⟩
  have h5 : supportedIn ℤ (∅ : Set X) N ≤ ⊥ :=
    supported_le fun σ hσ => (hσ (vertex 0)).elim
  exact sub_eq_zero.1 ((Submodule.mem_bot ℤ).1 (h5 h3))

theorem exists_sign_sub_push_target {k n N : ℕ} (h : k + 1 + n = N + 1) (hN : 1 ≤ N)
    {z : Chains ℤ (targetCover (k + 1) n).space (N + 1)}
    (hz : IsPoincarePair (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n)
      (targetBoundary (k + 1) n : Set (Target (k + 1) n)) N z)
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {B : Set M}
    (hM : IsCollaredManifold N B) [Nonempty B] {cM : Chains ℤ M (N + 1)}
    (hcM : IsFundamentalChain B N cM) (f : C(M, Target (k + 1) n))
    (g : ContinuousMap.HomotopyEquiv B (targetBoundary (k + 1) n : Set (Target (k + 1) n)))
    (hg : ∀ x, (g.toFun x).1 = f x.1) :
    ∃ e : ℤ, e * e = 1 ∧
      e • push ℤ f (N + 1) cM - push ℤ (targetCover (k + 1) n).proj (N + 1) z ∈
        LinearMap.range (boundary ℤ (N + 1)) ⊔
          supportedIn ℤ (targetBoundary (k + 1) n : Set (Target (k + 1) n)) (N + 1) := by
  let A : Set (Target (k + 1) n) := (targetBoundary (k + 1) n : Set (Target (k + 1) n))
  have : PathConnectedSpace (Target (k + 1) n) :=
    (targetCover (k + 1) n).isQuotientCoveringMap.surjective.pathConnectedSpace
      (targetCover (k + 1) n).proj.continuous
  have hcol : IsCollaredManifold N A := isCollaredManifold_targetBoundary h
  obtain ⟨z0, hz0⟩ := exists_isFundamentalChain_target h hN
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  set c : Chains ℤ (Target (k + 1) n) (m + 1 + 1) := push ℤ f (m + 1 + 1) cM with hcdef
  obtain ⟨b, hb, hbgen⟩ := exists_boundary_fundamentalChain hM hcM
  obtain ⟨bY, hbY, -⟩ := exists_boundary_fundamentalChain hcol hz0
  have hsq : (Chains.inclusion A).comp g.toFun = f.comp (Chains.inclusion B) :=
    ContinuousMap.ext hg
  have hdc : boundary ℤ (m + 1) c =
      push ℤ (Chains.inclusion A) (m + 1) (push ℤ g.toFun (m + 1) b) := by
    rw [hcdef, ← push_boundary, hb, push_comp, push_comp, hsq]
  have hc : boundary ℤ (m + 1) c ∈ supportedIn ℤ A (m + 1) := by
    rw [hdc]
    exact push_supportedIn ℤ (Chains.inclusion A) (fun a _ => a.2) _ (mem_supportedIn_univ _)
  obtain ⟨l, hl⟩ := exists_sub_zsmul_mem hcol hz0 c hc
  have hinj : ∀ i, Function.Injective (push ℤ (Chains.inclusion A) i) := fun i =>
    injective_push ℤ (Chains.inclusion A) Subtype.val_injective i
  have hrel : ∃ r : Chains ℤ A (m + 1 + 1),
      push ℤ g.toFun (m + 1) b - l • bY = boundary ℤ (m + 1) r := by
    obtain ⟨_, ⟨w, rfl⟩, r, hr, e⟩ := Submodule.mem_sup.1 hl
    obtain ⟨r', -, hr'⟩ : r ∈ (supportedIn ℤ (univ : Set A) (m + 1 + 1)).map
        (push ℤ (Chains.inclusion A) (m + 1 + 1)) := by
      rw [map_supportedIn ℤ (Chains.inclusion A) _root_.Topology.IsInducing.subtypeVal, image_univ,
        show range (Chains.inclusion A) = A from Subtype.range_val]
      exact hr
    refine ⟨r', hinj (m + 1) ?_⟩
    have h1 := congrArg (boundary ℤ (m + 1)) e
    rw [map_add, map_sub, map_zsmul, hdc, hbY,
      show boundary ℤ (m + 1) (boundary ℤ (m + 1 + 1) w) = 0 from
        (singularComplex ℤ (Target (k + 1) n)).d_sq (m + 1) w, zero_add, ← hr',
      ← push_boundary] at h1
    rw [map_sub, map_zsmul]
    exact h1.symm
  obtain ⟨r, hr⟩ := hrel
  have hbY0 : boundary ℤ m bY = 0 := by
    refine hinj m ?_
    rw [push_boundary, ← hbY, map_zero]
    exact (singularComplex ℤ (Target (k + 1) n)).d_sq m z0
  have hb0 : boundary ℤ m b = 0 := by
    refine injective_push ℤ (Chains.inclusion B) Subtype.val_injective m ?_
    rw [push_boundary, ← hb, map_zero]
    exact (singularComplex ℤ M).d_sq m cM
  set w : Chains ℤ B (m + 1) := push ℤ g.invFun (m + 1) bY with hw
  have hw0 : boundary ℤ m w = 0 := by
    rw [hw, ← push_boundary, hbY0, map_zero]
  have hbd : b - l • w ∈ LinearMap.range (boundary ℤ (m + 1) (X := B)) := by
    have hbc : b ∈ (singularComplex ℤ B).cycles (m + 1) := hb0
    have hbc' : push ℤ (g.invFun.comp g.toFun) (m + 1) b ∈
        (singularComplex ℤ B).cycles (m + 1) := by
      change boundary ℤ m (push ℤ (g.invFun.comp g.toFun) (m + 1) b) = 0
      rw [← push_boundary, hb0, map_zero]
    have hid : (singularComplex ℤ B).cycleClass _ hbc' =
        (singularComplex ℤ B).cycleClass _ hbc := by
      have h1 := Homology.map_eq_of_homotopic ℤ (n := m + 1) g.left_inv
      have h2 := DFunLike.congr_fun h1 ((singularComplex ℤ B).cycleClass _ hbc)
      rw [Homology.map_id] at h2
      refine Eq.trans ?_ h2
      exact congrArg ((singularComplex ℤ B).quotientMap (m + 1)) (Subtype.ext rfl)
    have hsub : push ℤ (g.invFun.comp g.toFun) (m + 1) b - b ∈
        LinearMap.range (boundary ℤ (m + 1) (X := B)) := by
      have h3 : push ℤ (g.invFun.comp g.toFun) (m + 1) b - b ∈
          (singularComplex ℤ B).cycles (m + 1) := sub_mem hbc' hbc
      have h4 : (singularComplex ℤ B).cycleClass _ h3 = 0 := by
        have h5 : (singularComplex ℤ B).cycleClass _ h3 =
            (singularComplex ℤ B).cycleClass _ hbc' -
              (singularComplex ℤ B).cycleClass _ hbc := by
          change (singularComplex ℤ B).quotientMap (m + 1) ⟨_, h3⟩ =
            (singularComplex ℤ B).quotientMap (m + 1) ⟨_, hbc'⟩ -
              (singularComplex ℤ B).quotientMap (m + 1) ⟨_, hbc⟩
          rw [← map_sub]
          rfl
        rw [h5, hid, sub_self]
      exact (Complex.cycleClass_eq_zero_iff _ _).1 h4
    obtain ⟨v, hv⟩ := hsub
    refine ⟨push ℤ g.invFun (m + 1 + 1) r - v, ?_⟩
    have h6 := congrArg (push ℤ g.invFun (m + 1)) hr
    rw [map_sub, map_zsmul, push_comp, ← hw, push_boundary] at h6
    rw [map_sub, ← h6, hv]
    abel
  have hll : l * l = 1 := by
    obtain ⟨x⟩ := ‹Nonempty B›
    have : T2Space B := inferInstance
    obtain ⟨hbx, ε, hε⟩ := hbgen x
    have hwx : (supportedComplex ℤ ({x}ᶜ : Set B)).projection.f (m + 1) w ∈
        (Relative.complex ℤ ({x}ᶜ : Set B)).cycles (m + 1) := by
      refine (Subcomplex.projection_mem_cycles _).2 ?_
      change boundary ℤ m w ∈ supportedIn ℤ ({x}ᶜ : Set B) m
      rw [hw0]
      exact zero_mem _
    have hcl : (Relative.complex ℤ ({x}ᶜ : Set B)).cycleClass _ hbx =
        l • (Relative.complex ℤ ({x}ᶜ : Set B)).cycleClass _ hwx := by
      have hd : (supportedComplex ℤ ({x}ᶜ : Set B)).projection.f (m + 1) (b - l • w) ∈
          (Relative.complex ℤ ({x}ᶜ : Set B)).cycles (m + 1) := by
        refine (Subcomplex.projection_mem_cycles _).2 ?_
        change boundary ℤ m (b - l • w) ∈ supportedIn ℤ ({x}ᶜ : Set B) m
        rw [map_sub, map_zsmul, hb0, hw0, smul_zero, sub_zero]
        exact zero_mem _
      have h0 : (Relative.complex ℤ ({x}ᶜ : Set B)).cycleClass _ hd = 0 := by
        obtain ⟨v, hv⟩ := hbd
        refine (Complex.cycleClass_eq_zero_iff _ _).2
          ((Subcomplex.projection_mem_boundaries _).2 ⟨v, ?_⟩)
        change b - l • w - boundary ℤ (m + 1) v ∈ supportedIn ℤ ({x}ᶜ : Set B) (m + 1)
        rw [hv, sub_self]
        exact zero_mem _
      refine sub_eq_zero.1 ?_
      rw [← h0]
      change (Relative.complex ℤ ({x}ᶜ : Set B)).quotientMap (m + 1) ⟨_, hbx⟩ -
          l • (Relative.complex ℤ ({x}ᶜ : Set B)).quotientMap (m + 1) ⟨_, hwx⟩ =
        (Relative.complex ℤ ({x}ᶜ : Set B)).quotientMap (m + 1) ⟨_, hd⟩
      rw [← map_zsmul, ← map_sub]
      refine congrArg _ (Subtype.ext ?_)
      refine Eq.symm ((map_sub ((supportedComplex ℤ
        ({x}ᶜ : Set B)).projection.f (m + 1)) b (l • w)).trans ?_)
      exact congrArg (_ - ·) (map_zsmul _ l w)
    rw [hcl, map_zsmul, smul_eq_mul] at hε
    exact Int.isUnit_mul_self (IsUnit.of_mul_eq_one _ hε)
  set q : Chains ℤ (Target (k + 1) n) (m + 1 + 1) :=
    push ℤ (targetCover (k + 1) n).proj (m + 1 + 1) z with hq
  have hqc : boundary ℤ (m + 1) q ∈ supportedIn ℤ A (m + 1) := by
    rw [hq, ← push_boundary]
    obtain ⟨a, ha, d, hd, had⟩ := Submodule.mem_sup.1 hz.isTwistedCycle
    have htw : push ℤ (targetCover (k + 1) n).proj (m + 1) d = 0 := by
      refine Submodule.span_induction
        (p := fun y _ => push ℤ (targetCover (k + 1) n).proj (m + 1) y = 0) ?_ (map_zero _)
        (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
        (fun r x _ hx => by rw [map_smul, hx, smul_zero]) hd
      rintro _ ⟨⟨g, d⟩, rfl⟩
      have e : (targetCover (k + 1) n).proj.comp (translate (FreeAbelian n) g) =
          (targetCover (k + 1) n).proj :=
        ContinuousMap.ext fun x => (targetCover (k + 1) n).proj_smul g x
      rw [map_sub, map_zsmul, push_comp, e, MonoidHom.one_apply, Units.val_one, one_smul,
        sub_self]
    rw [← had, map_add, htw, add_zero]
    exact push_supportedIn ℤ (targetCover (k + 1) n).proj (mapsTo_preimage _ _) _ ha
  obtain ⟨μ, hμ⟩ := exists_sub_zsmul_mem hcol hz0 q hqc
  obtain ⟨ψ, hψA, hψb, hψq⟩ := exists_augmented_cocycle hz
  have hμμ : μ * μ = 1 := by
    have hkill : ∀ d ∈ LinearMap.range (boundary ℤ (m + 1 + 1)) ⊔
        supportedIn ℤ A (m + 1 + 1), ψ d = 0 := by
      intro d hd
      obtain ⟨_, ⟨v, rfl⟩, r, hr, rfl⟩ := Submodule.mem_sup.1 hd
      rw [map_add, hψb, hψA r hr, add_zero]
    have h1 := hkill _ hμ
    rw [map_sub, map_zsmul, show ψ q = 1 from hψq, smul_eq_mul] at h1
    have hμ1 : μ * ψ z0 = 1 := by omega
    exact Int.isUnit_mul_self (IsUnit.of_mul_eq_one _ hμ1)
  refine ⟨μ * l, by linear_combination (l * l) * hμμ + hll, ?_⟩
  have e : (μ * l) • c - q = (μ * l) • (c - l • z0) - (q - μ • z0) := by
    rw [smul_sub, smul_smul, show μ * l * l = μ by rw [mul_assoc, hll, mul_one]]
    abel
  rw [e]
  exact sub_mem (Submodule.smul_mem _ _ hl) hμ

end Novikov.WallSurgery.Tori
