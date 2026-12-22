module

public import Novikov.HomotopySphere.BoundarySum.Degree
public import Novikov.HomotopySphere.BoundarySum.Neck
public import Novikov.HomotopySphere.BoundarySum.Parallel
public import Novikov.HomotopySphere.CollarPush
public import Novikov.HomotopySphere.EvenSurgery.Spheres

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Analysis
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization IsSmoothOpenEmbedding
  openUnitBall)
open LefschetzDuality (compactCocycles CompactCohomology)

variable {n : ℕ}

theorem pathConnectedSpace_of_connected (m : ℕ) (V : Type*) [TopologicalSpace V]
    [ChartedSpace (ManifoldHalfSpace m) V] [ConnectedSpace V] : PathConnectedSpace V := by
  have : LocallyPathConnectedSpace (ManifoldHalfSpace m) := by
    have h : Convex ℝ {v : Fin m → ℝ | ∀ i : Fin m, i.val = 0 → 0 ≤ v i} :=
      fun x hx y hy a b ha hb _ i hi =>
        add_nonneg (mul_nonneg ha (hx i hi)) (mul_nonneg hb (hy i hi))
    exact h.locallyPathConnectedSpace
  have := ChartedSpace.locallyPathConnectedSpace (ManifoldHalfSpace m) V
  exact pathConnectedSpace_iff_connectedSpace.2 inferInstance

theorem pathConnectedSpace_of_homotopyEquiv {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PathConnectedSpace X] (e : ContinuousMap.HomotopyEquiv X Y) : PathConnectedSpace Y := by
  obtain ⟨H⟩ := e.right_inv
  have back (y : Y) : Joined (e.toFun (e.invFun y)) y :=
    ⟨⟨⟨fun t => H (t, y), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
      H.apply_zero y, H.apply_one y⟩⟩
  refine ⟨(PathConnectedSpace.nonempty (X := X)).map e.toFun, fun x y => ?_⟩
  exact (back x).symm.trans (((PathConnectedSpace.joined (e.invFun x) (e.invFun y)).map
    e.toFun.continuous).trans (back y))

theorem subsingleton_compactCohomology_zero {X : Type*} [TopologicalSpace X] [PathConnectedSpace X]
    {A : Set X} (hA : A.Nonempty) : Subsingleton (CompactCohomology ℤ A 0) := by
  obtain ⟨a₀, ha₀⟩ := hA
  refine subsingleton_of_forall_eq 0 fun a => ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  have h0 : φ.1 = 0 := by
    refine Chains.hom_ext fun τ => ?_
    have : Subsingleton (Simplex 0) :=
      inferInstanceAs (Subsingleton (↥(FunctionSimplex.stdSimplex ℝ (Fin 1))))
    have hτ : τ = ContinuousMap.const (Simplex 0) (τ (vertex 0)) :=
      ContinuousMap.ext fun t => congrArg τ (Subsingleton.elim _ _)
    have h₁ : φ.1 (Chains.boundary ℤ 0 (generator (EvenSurgery.pathSimplex
        (PathConnectedSpace.somePath a₀ (τ (vertex 0)))))) = 0 :=
      LinearMap.congr_fun (LinearMap.mem_ker.1 φ.2.2) _
    rw [EvenSurgery.boundary_pathSimplex, map_sub, ← hτ, sub_eq_zero] at h₁
    have h₂ : generator (ContinuousMap.const (Simplex 0) a₀) ∈ supportedIn ℤ A 0 := by
      have h := push_inclusion_mem ℤ A
        (generator (ContinuousMap.const (Simplex 0) (⟨a₀, ha₀⟩ : A)))
      rwa [push_generator] at h
    rw [LinearMap.zero_apply, h₁]
    exact φ.2.1.1 _ h₂
  rw [show φ = 0 from Subtype.ext h0]
  rfl

namespace BoundaryGluing

variable {M₁ M₂ : OrientedHomotopySphere.{u} n}
  {V₁ V₂ : CompactManifold.{u} (manifoldModel (n + 1))}
  {β₁ : BoundaryParametrization M₁.toCompactManifold V₁}
  {β₂ : BoundaryParametrization M₂.toCompactManifold V₂}
  (G : BoundaryGluing M₁ M₂ V₁ V₂ β₁ β₂)

@[reducible] def symm : BoundaryGluing M₂ M₁ V₂ V₁ β₂ β₁ where
  sphere := G.sphere
  sum := G.sum.symm
  collar₁ := G.collar₂
  collar₂ := G.collar₁
  collar₁_isSmoothOpenEmbedding := G.collar₂_isSmoothOpenEmbedding
  collar₂_isSmoothOpenEmbedding := G.collar₁_isSmoothOpenEmbedding
  collar₁_zero := G.collar₂_zero
  collar₂_zero := G.collar₁_zero
  total := G.total
  side₁ := G.side₂
  side₂ := G.side₁
  side₁_isSmoothOpenEmbedding := G.side₂_isSmoothOpenEmbedding
  side₂_isSmoothOpenEmbedding := G.side₁_isSmoothOpenEmbedding
  covers := (union_comm _ _).trans G.covers
  side_eq_side b a := by
    refine eq_comm.trans ((G.side_eq_side a b).trans ?_)
    constructor
    · rintro ⟨z, hz, ha, hb⟩
      exact ⟨halfFlip z, halfFlip_ne_center hz, hb, by rwa [halfFlip_halfFlip hz]⟩
    · rintro ⟨z, hz, hb, ha⟩
      exact ⟨halfFlip z, halfFlip_ne_center hz, ha, by rwa [halfFlip_halfFlip hz]⟩
  boundary := G.boundary
  end₁ := G.end₂
  end₂ := G.end₁
  end₁_val := G.end₂_val
  end₂_val := G.end₁_val
  boundary_old₁ := G.boundary_old₂
  boundary_old₂ := G.boundary_old₁

def disc : halfBall n → V₁ :=
  boundaryDisc G.collar₁ G.sum.disc₁

theorem isOpenEmbedding_disc : IsOpenEmbedding G.disc :=
  (isSmoothOpenEmbedding_boundaryDisc G.collar₁ G.collar₁_isSmoothOpenEmbedding G.sum.disc₁
    G.sum.disc₁_isSmoothOpenEmbedding).isOpenEmbedding

theorem collar_mem (q : collarModel (G.sum.disc₁ (ballCenter n))) :
    G.collar₁ q.1 ∈ CompactManifold.puncture V₁
      (boundaryDisc G.collar₁ G.sum.disc₁ (halfCenter n)) := fun h =>
  q.2.2 (G.collar₁_isSmoothOpenEmbedding.isOpenEmbedding.injective
    (h.trans (boundaryDisc_center _ _)))

def neck (q : collarModel (G.sum.disc₁ (ballCenter n))) : G.total :=
  G.side₁ ⟨G.collar₁ q.1, G.collar_mem q⟩

theorem isOpenEmbedding_neck : IsOpenEmbedding G.neck := by
  have : T2Space (EuclideanHalfSpace 1) :=
    inferInstanceAs (T2Space {x : EuclideanSpace ℝ (Fin 1) // 0 ≤ x 0})
  have h₁ : IsOpen (collarModel (G.sum.disc₁ (ballCenter n))) :=
    (isOpen_lt (contMDiff_halfLineCoordinate.continuous.comp continuous_snd)
      continuous_const).inter isOpen_compl_singleton
  refine G.side₁_isSmoothOpenEmbedding.isOpenEmbedding.comp
    ((CompactManifold.puncture V₁ _).isOpen.isOpenEmbedding_subtypeVal.of_comp_iff _ |>.1 ?_)
  exact G.collar₁_isSmoothOpenEmbedding.isOpenEmbedding.comp h₁.isOpenEmbedding_subtypeVal

theorem neck_eq_neck (p : collarModel (G.sum.disc₁ (ballCenter n)))
    (q : collarModel (G.sum.disc₂ (ballCenter n))) :
    G.neck p = G.symm.neck q ↔ ∃ z : halfBall n, z ≠ halfCenter n ∧
      p.1 = neckPoint G.sum.disc₁ z ∧ q.1 = neckPoint G.sum.disc₂ (halfFlip z) := by
  refine (G.side_eq_side _ _).trans (exists_congr fun z => and_congr_right fun _ => and_congr
    ?_ ?_)
  · exact (G.collar₁_isSmoothOpenEmbedding.isOpenEmbedding.injective.eq_iff).trans eq_comm
  · exact (G.collar₂_isSmoothOpenEmbedding.isOpenEmbedding.injective.eq_iff).trans eq_comm

def neckAt (z : halfBall n) (hz : z ≠ halfCenter n) : G.total :=
  G.neck ⟨neckPoint G.sum.disc₁ z,
    neckPoint_mem G.sum.disc₁_isSmoothOpenEmbedding.isOpenEmbedding.injective hz⟩

theorem neckAt_eq_symm {z : halfBall n} (hz : z ≠ halfCenter n) :
    G.neckAt z hz = G.symm.neckAt (halfFlip z) (halfFlip_ne_center hz) :=
  (G.neck_eq_neck _ _).2 ⟨z, hz, rfl, rfl⟩

theorem contractibleSpace_neckAt {S : Set ℝ} (hS : Convex ℝ S) (hS01 : S ⊆ Ioo 0 1)
    (hS2 : (1 / 2 : ℝ) ∈ S) :
    ContractibleSpace (range fun z : {z : halfBall n // halfRadius z ∈ S} =>
      G.neckAt z.1 (ne_halfCenter_of_halfRadius_pos (hS01 z.2).1)) := by
  have := contractibleSpace_halfBall_radii n hS hS01 hS2
  have hd := G.sum.disc₁_isSmoothOpenEmbedding.isOpenEmbedding
  have hf : IsEmbedding fun z : {z : halfBall n // halfRadius z ∈ S} =>
      G.neckAt z.1 (ne_halfCenter_of_halfRadius_pos (hS01 z.2).1) :=
    G.isOpenEmbedding_neck.isEmbedding.comp
      (((isEmbedding_neckPoint hd.isEmbedding).comp IsEmbedding.subtypeVal).codRestrict _
        fun z => neckPoint_mem hd.injective
          (ne_halfCenter_of_halfRadius_pos (hS01 z.2).1))
  exact hf.toHomeomorph.symm.contractibleSpace

def core : Set G.total :=
  G.side₁ '' (Subtype.val ⁻¹' (G.disc '' {z | halfRadius z ≤ 1 / 3})ᶜ)

theorem isOpen_core : IsOpen G.core := by
  refine G.side₁_isSmoothOpenEmbedding.isOpenEmbedding.isOpenMap _
    (IsOpen.preimage continuous_subtype_val ?_)
  exact ((isCompact_halfRadius_le (by norm_num : (1 / 3 : ℝ) < 1)).image
    G.isOpenEmbedding_disc.continuous).isClosed.isOpen_compl

theorem disc_notMem {z : halfBall n} (hz : 1 / 3 < halfRadius z) :
    G.disc z ∉ G.disc '' {z | halfRadius z ≤ 1 / 3} := by
  rintro ⟨w, hw, e⟩
  rw [G.isOpenEmbedding_disc.injective e] at hw
  exact not_le.2 hz hw

theorem neckAt_mem_core {z : halfBall n} (hz : z ≠ halfCenter n) (h : 1 / 3 < halfRadius z) :
    G.neckAt z hz ∈ G.core :=
  ⟨_, G.disc_notMem h, rfl⟩

theorem side_mem_core (a : CompactManifold.puncture V₁
      (boundaryDisc G.collar₁ G.sum.disc₁ (halfCenter n))) :
    G.side₁ a ∈ G.core ∪ G.symm.core := by
  by_cases h : a.1 ∈ G.disc '' {z | halfRadius z ≤ 1 / 3}
  · obtain ⟨z, hz, e⟩ := h
    have hz0 : z ≠ halfCenter n := fun h => a.2 (e.symm.trans (congrArg G.disc h))
    have hr : halfRadius z ≤ 1 / 3 := hz
    have ha : G.side₁ a = G.neckAt z hz0 := congrArg G.side₁ (Subtype.ext e.symm)
    rw [ha, G.neckAt_eq_symm hz0]
    refine Or.inr (G.symm.neckAt_mem_core _ ?_)
    rw [halfRadius_halfFlip hz0]
    linarith
  · exact Or.inl ⟨a, h, rfl⟩

theorem union_core : G.core ∪ G.symm.core = univ := by
  refine eq_univ_of_forall fun v => ?_
  have hv : v ∈ range G.side₁ ∪ range G.side₂ := G.covers ▸ mem_univ v
  rcases hv with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact G.side_mem_core a
  · exact (G.symm.side_mem_core b).symm

theorem range_side_inter :
    range G.side₁ ∩ range G.side₂ = range fun z : {z : halfBall n // halfRadius z ∈ Ioo 0 1} =>
      G.neckAt z.1 (ne_halfCenter_of_halfRadius_pos z.2.1) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨a, rfl⟩, b, hb⟩
    obtain ⟨z, hz, ha, -⟩ := (G.side_eq_side a b).1 hb.symm
    exact ⟨⟨z, halfRadius_pos hz, halfRadius_lt_one z⟩,
      congrArg G.side₁ (Subtype.ext ha)⟩
  · rintro _ ⟨z, rfl⟩
    have hz : z.1 ≠ halfCenter n := ne_halfCenter_of_halfRadius_pos z.2.1
    refine ⟨⟨_, rfl⟩, ?_⟩
    change G.neckAt z.1 hz ∈ range G.side₂
    rw [G.neckAt_eq_symm hz]
    exact ⟨_, rfl⟩

theorem inter_core :
    G.core ∩ G.symm.core =
      range fun z : {z : halfBall n // halfRadius z ∈ Ioo (1 / 3) (2 / 3)} =>
        G.neckAt z.1 (ne_halfCenter_of_halfRadius_pos (lt_trans (by norm_num) z.2.1)) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨⟨a, ha, rfl⟩, b, hb, e⟩
    obtain ⟨z, hz, hza, hzb⟩ := (G.side_eq_side a b).1 e.symm
    have h₁ : 1 / 3 < halfRadius z := not_le.1 fun h => ha ⟨z, h, hza⟩
    have h₂ : 1 / 3 < halfRadius (halfFlip z) := not_le.1 fun h => hb ⟨_, h, hzb⟩
    rw [halfRadius_halfFlip hz] at h₂
    exact ⟨⟨z, h₁, by linarith⟩, congrArg G.side₁ (Subtype.ext hza)⟩
  · rintro _ ⟨z, rfl⟩
    have hz : z.1 ≠ halfCenter n :=
      ne_halfCenter_of_halfRadius_pos (lt_trans (by norm_num) z.2.1)
    refine ⟨G.neckAt_mem_core hz z.2.1, ?_⟩
    change G.neckAt z.1 hz ∈ G.symm.core
    rw [G.neckAt_eq_symm hz]
    refine G.symm.neckAt_mem_core _ ?_
    rw [halfRadius_halfFlip hz]
    linarith [z.2.2]

theorem boundary_eq_neck (a : puncture M₁ (G.sum.disc₁ (ballCenter n))) :
    ∃ q : collarModel (G.sum.disc₁ (ballCenter n)),
      q.1 = (a.1, halfLine 0 le_rfl) ∧ G.boundary.toFun (G.sum.old₁ a) = G.neck q := by
  refine ⟨⟨(a.1, halfLine 0 le_rfl), show (0 : ℝ) < 1 from one_pos, fun h =>
    a.2 (congrArg Prod.fst h)⟩, rfl, ?_⟩
  refine (G.boundary_old₁ a).trans (congrArg G.side₁ (Subtype.ext ?_))
  exact (G.end₁_val a).trans (G.collar₁_zero a.1).symm

theorem exists_push : ∃ (ι : C(V₁, G.total)) (g : ContinuousMap.HomotopyEquiv V₁ G.core),
    (∀ v, ι v = (g.toFun v).1) ∧
    (∀ x, ∃ q : collarModel (G.sum.disc₁ (ballCenter n)),
      q.1.1 = x ∧ ι (β₁.toFun x) = G.neck q) ∧
    ∃ U : Opens V₁, (U : Set V₁) = (manifoldModel (n + 1)).interior V₁ ∧
      IsSmoothOpenEmbedding (manifoldModel (n + 1)) (manifoldModel (n + 1))
        fun x : U => ι x.1 := by
  have hc := G.collar₁_isSmoothOpenEmbedding
  have hd := G.sum.disc₁_isSmoothOpenEmbedding
  obtain ⟨κ, φ, hκ, hκd, hφc, hφ0, hφn, hφm, hφ1, hφb, U, hU, hUs⟩ :=
    exists_collarPush G.collar₁ hc G.sum.disc₁ hd
  have avoid (v : V₁) (z : halfBall n) (hz : halfRadius z ≤ 11 / 20) : φ (1, v) ≠ G.disc z := by
    intro h
    refine hφ1 v ⟨neckPoint G.sum.disc₁ z, ?_, h.symm⟩
    change z.1.1 0 < κ (G.sum.disc₁ (halfTail z))
    have ht : ‖(halfTail z).1‖ ≤ 11 / 20 := (euclideanNorm_tail_le z.1.1).trans hz
    rw [hκd, pushBump_of_le (norm_nonneg _) ht]
    exact lt_of_le_of_lt ((apply_zero_le_euclideanNorm z.1.1).trans hz) (by norm_num)
  set A₀ : Set V₁ := (G.disc '' {z | halfRadius z ≤ 1 / 3})ᶜ with hA₀
  have hψA (v : V₁) : φ (1, v) ∈ A₀ := by
    rintro ⟨z, hz, e⟩
    have hz' : halfRadius z ≤ 1 / 3 := hz
    exact avoid v z (by linarith) e.symm
  have stay (s : I) (v : V₁) (hv : v ∈ A₀) : φ (s, v) ∈ A₀ := by
    rintro ⟨z, hz, e⟩
    by_cases hvc : v ∈ range G.collar₁
    · obtain ⟨⟨y, t⟩, rfl⟩ := hvc
      obtain ⟨t', ht', htt⟩ := hφm s y t
      have h := hc.isOpenEmbedding.injective (e.trans ht')
      have h₁ : G.sum.disc₁ (halfTail z) = y := congrArg Prod.fst h
      have h₂ : z.1.1 0 = t'.1 0 :=
        congrArg (fun q : M₁.space × EuclideanHalfSpace 1 => q.2.1 0) h
      set w : Fin (n + 1) → ℝ := Fin.cons (t.1 0) (Fin.tail z.1.1) with hw
      have hw0 : w 0 = t.1 0 := rfl
      have hwt : Fin.tail w = Fin.tail z.1.1 := Fin.tail_cons _ _
      have hwn : euclideanNorm w ≤ halfRadius z := by
        refine (sq_le_sq₀ (euclideanNorm_nonneg _) (euclideanNorm_nonneg _)).1 ?_
        rw [euclideanNorm_sq_eq w, euclideanNorm_sq_eq z.1.1, hwt, hw0]
        exact add_le_add (pow_le_pow_left₀ t.2 (htt.trans_eq h₂.symm) 2) le_rfl
      set z' : halfBall n := ⟨⟨w, fun i hi => by
        obtain rfl : i = 0 := Fin.ext hi
        exact t.2⟩, show euclideanNorm w < 1 from hwn.trans_lt (halfRadius_lt_one z)⟩ with hz'
      refine hv ⟨z', (show halfRadius z' ≤ halfRadius z from hwn).trans hz, ?_⟩
      have e₁ : halfTail z' = halfTail z := Subtype.ext (congrArg (WithLp.toLp 2) hwt)
      change G.collar₁ (G.sum.disc₁ (halfTail z'), halfLine (t.1 0) _) = G.collar₁ (y, t)
      rw [e₁, h₁, halfLine_coordinate]
    · rw [hφn s v hvc] at e
      exact hv ⟨z, hz, e⟩
  have hψc : Continuous fun v => φ (1, v) :=
    hφc.comp (continuous_const.prodMk continuous_id)
  let e : ContinuousMap.HomotopyEquiv V₁ A₀ :=
    { toFun := ⟨fun v => ⟨φ (1, v), hψA v⟩, hψc.subtype_mk _⟩
      invFun := ⟨Subtype.val, continuous_subtype_val⟩
      left_inv := by
        refine (ContinuousMap.Homotopic.symm ⟨?_⟩)
        exact
          { toFun := φ
            continuous_toFun := hφc
            map_zero_left := hφ0
            map_one_left := fun _ => rfl }
      right_inv := by
        refine (ContinuousMap.Homotopic.symm ⟨?_⟩)
        exact
          { toFun := fun p => ⟨φ (p.1, p.2.1), stay p.1 p.2.1 p.2.2⟩
            continuous_toFun := (hφc.comp (continuous_fst.prodMk
              (continuous_subtype_val.comp continuous_snd))).subtype_mk _
            map_zero_left := fun a => Subtype.ext (hφ0 a.1)
            map_one_left := fun _ => rfl } }
  have hne (a : A₀) : a.1 ∈ CompactManifold.puncture V₁
      (boundaryDisc G.collar₁ G.sum.disc₁ (halfCenter n)) := fun h =>
    a.2 ⟨halfCenter n, show halfRadius (halfCenter n) ≤ 1 / 3 by
      rw [halfRadius_eq_zero.2 rfl]; norm_num, h.symm⟩
  let j : A₀ → G.total := fun a => G.side₁ ⟨a.1, hne a⟩
  have hj : IsEmbedding j := G.side₁_isSmoothOpenEmbedding.isOpenEmbedding.isEmbedding.comp
    (IsEmbedding.subtypeVal.codRestrict _ hne)
  have hr : range j = G.core := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨a, rfl⟩
      exact ⟨⟨a.1, hne a⟩, a.2, rfl⟩
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨⟨a.1, ha⟩, rfl⟩
  let g : ContinuousMap.HomotopyEquiv V₁ G.core :=
    e.trans (hj.toHomeomorph.trans (Homeomorph.setCongr hr)).toHomotopyEquiv
  let ι : C(V₁, G.total) :=
    ⟨fun v => (g.toFun v).1, continuous_subtype_val.comp g.toFun.continuous⟩
  have hψP (v : V₁) : φ (1, v) ∈ CompactManifold.puncture V₁
      (boundaryDisc G.collar₁ G.sum.disc₁ (halfCenter n)) := hne ⟨_, hψA v⟩
  have hι (v : V₁) : ι v = G.side₁ ⟨φ (1, v), hψP v⟩ := rfl
  refine ⟨ι, g, fun _ => rfl, fun x => ?_, U, hU, ?_⟩
  · obtain ⟨t, ht, htκ⟩ := hφb x
    have hxt : φ (1, β₁.toFun x) = G.collar₁ (x, t) :=
      (congrArg (fun v => φ (1, v)) (G.collar₁_zero x).symm).trans ht
    have hq : (x, t) ∈ collarModel (G.sum.disc₁ (ballCenter n)) := by
      refine ⟨show t.1 0 < 1 by rw [htκ]; exact lt_of_le_of_lt (hκ x) (by norm_num), fun h => ?_⟩
      refine hψP (β₁.toFun x) (hxt.trans ?_)
      exact (congrArg G.collar₁ h).trans (boundaryDisc_center _ _).symm
    exact ⟨⟨(x, t), hq⟩, rfl, (hι _).trans (congrArg G.side₁ (Subtype.ext hxt))⟩
  · set P := CompactManifold.puncture V₁
      (boundaryDisc G.collar₁ G.sum.disc₁ (halfCenter n)) with hP
    have ho := G.side₁_isSmoothOpenEmbedding
    refine ⟨?_, fun u => ?_⟩
    · exact ho.isOpenEmbedding.comp
        ((P.isOpen.isOpenEmbedding_subtypeVal.of_comp_iff
          (fun u : U => (⟨φ (1, u.1), hψP u.1⟩ : P))).1 hUs.isOpenEmbedding)
    classical
    set s : V₁ → G.total := fun v =>
      if h : v ∈ P then G.side₁ ⟨v, h⟩ else G.side₁ ⟨φ (1, u.1), hψP u.1⟩ with hs
    have hsP : (fun v : P => s v.1) = G.side₁ := funext fun v => dite_eq_left v.2
    have h₁ : IsLocalDiffeomorphAt (manifoldModel (n + 1)) (manifoldModel (n + 1)) ∞ s
        (φ (1, u.1)) := by
      refine EvenSurgery.isLocalDiffeomorphAt_of_comp_val P s ⟨_, hψP u.1⟩ ?_
      rw [hsP]
      exact ho.isLocalDiffeomorph _
    have h₂ := (hUs.isLocalDiffeomorph u).comp (manifoldModel (n + 1)) _ h₁
    have e₂ : s ∘ (fun u : U => φ (1, u.1)) = fun x : U => ι x.1 :=
      funext fun x => (dite_eq_left (hψP x.1)).trans (hι x.1).symm
    exact e₂ ▸ h₂

end BoundaryGluing

theorem exists_boundaryConnectedSum (hn : 5 ≤ n) {M₁ M₂ : OrientedHomotopySphere.{u} n}
    (V₁ V₂ : CompactManifold.{u} (manifoldModel (n + 1)))
    (β₁ : BoundaryParametrization M₁.toCompactManifold V₁)
    (β₂ : BoundaryParametrization M₂.toCompactManifold V₂)
    (h₁ : IsParallelizable V₁) (h₂ : IsParallelizable V₂)
    [ConnectedSpace V₁] [ConnectedSpace V₂] :
    ∃ (M : OrientedHomotopySphere.{u} n) (V : CompactManifold.{u} (manifoldModel (n + 1)))
      (β : BoundaryParametrization M.toCompactManifold V) (ι₁ : C(V₁, V)) (ι₂ : C(V₂, V)),
      Nonempty (ConnectedSum M₁ M₂ M) ∧ IsParallelizable V ∧ ConnectedSpace V ∧
        (SimplyConnectedSpace V₁ → SimplyConnectedSpace V₂ → SimplyConnectedSpace V) ∧
        (∀ k, 0 < k → Bijective ((Homology.map ℤ ι₁ k).coprod (Homology.map ℤ ι₂ k))) ∧
        (∃ E : Set V, PathConnectedSpace E ∧ range β.toFun ⊆ E ∧ range (ι₁ ∘ β₁.toFun) ⊆ E ∧
          range (ι₂ ∘ β₂.toFun) ⊆ E ∧ (∀ k, 0 < k → k < n → Subsingleton (Homology ℤ E k)) ∧
          ∀ (z₀ : Chains ℤ V (n + 1)) (z₁ : Chains ℤ V₁ (n + 1)) (z₂ : Chains ℤ V₂ (n + 1)),
            EvenSurgery.IsFundamentalChain M β z₀ → EvenSurgery.IsFundamentalChain M₁ β₁ z₁ →
              EvenSurgery.IsFundamentalChain M₂ β₂ z₂ →
                ∃ z : Chains ℤ V (n + 1), EvenSurgery.IsFundamentalChain M β z ∧
                  z - push ℤ ι₁ (n + 1) z₁ - push ℤ ι₂ (n + 1) z₂ ∈ supportedIn ℤ E (n + 1)) ∧
        (∃ U₁ : TopologicalSpace.Opens V₁, (U₁ : Set V₁) = (manifoldModel (n + 1)).interior V₁ ∧
          SmoothCobordism.IsSmoothOpenEmbedding (manifoldModel (n + 1)) (manifoldModel (n + 1))
            fun x : U₁ => ι₁ x.1) ∧
        ∃ U₂ : TopologicalSpace.Opens V₂, (U₂ : Set V₂) = (manifoldModel (n + 1)).interior V₂ ∧
          SmoothCobordism.IsSmoothOpenEmbedding (manifoldModel (n + 1)) (manifoldModel (n + 1))
            fun x : U₂ => ι₂ x.1 := by
  obtain ⟨G⟩ := nonempty_boundaryGluing hn M₁ M₂ V₁ V₂ β₁ β₂
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨ι₁, g₁, hg₁, hb₁, hU₁⟩ := G.exists_push
  obtain ⟨ι₂, g₂, hg₂, hb₂, hU₂⟩ := G.symm.exists_push
  have hd₁ := G.sum.disc₁_isSmoothOpenEmbedding.isOpenEmbedding
  have hd₂ := G.sum.disc₂_isSmoothOpenEmbedding.isOpenEmbedding
  have hpar : IsParallelizable G.total := by
    have : ContractibleSpace (range G.side₁ ∩ range G.side₂ : Set G.total) := by
      have := G.contractibleSpace_neckAt (convex_Ioo (0 : ℝ) 1) Subset.rfl
        ⟨by norm_num, by norm_num⟩
      exact (Homeomorph.setCongr G.range_side_inter).contractibleSpace
    exact isParallelizable_of_isSmoothOpenEmbedding_cover _ _ G.side₁_isSmoothOpenEmbedding
      G.side₂_isSmoothOpenEmbedding h₁ h₂ G.covers
  have hcore : ContractibleSpace (G.core ∩ G.symm.core : Set G.total) := by
    have := G.contractibleSpace_neckAt (convex_Ioo (1 / 3 : ℝ) (2 / 3))
      (Ioo_subset_Ioo (by norm_num) (by norm_num)) ⟨by norm_num, by norm_num⟩
    exact (Homeomorph.setCongr G.inter_core).contractibleSpace
  have hinter : IsPathConnected (G.core ∩ G.symm.core) :=
    isPathConnected_iff_pathConnectedSpace.2 inferInstance
  have : PathConnectedSpace V₁ := pathConnectedSpace_of_connected (m + 2 + 1) V₁
  have : PathConnectedSpace V₂ := pathConnectedSpace_of_connected (m + 2 + 1) V₂
  have : PathConnectedSpace G.total := by
    have hp₁ : IsPathConnected G.core :=
      isPathConnected_iff_pathConnectedSpace.2 (pathConnectedSpace_of_homotopyEquiv g₁)
    have hp₂ : IsPathConnected G.symm.core :=
      isPathConnected_iff_pathConnectedSpace.2 (pathConnectedSpace_of_homotopyEquiv g₂)
    have h := hp₁.union hp₂ hinter.nonempty
    rw [G.union_core] at h
    exact pathConnectedSpace_iff_univ.2 h
  have hsc : SimplyConnectedSpace V₁ → SimplyConnectedSpace V₂ →
      SimplyConnectedSpace G.total := fun _ _ => by
    have : SimplyConnectedSpace G.core := g₁.symm.simplyConnectedSpace
    have : SimplyConnectedSpace G.symm.core := g₂.symm.simplyConnectedSpace
    exact simplyConnectedSpace_of_isOpen_cover G.isOpen_core G.symm.isOpen_core G.union_core
      hinter
  have hbij : ∀ k, 0 < k → Bijective ((Homology.map ℤ ι₁ k).coprod (Homology.map ℤ ι₂ k)) := by
    intro k hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have h := bijective_homology_of_cover G.isOpen_core G.symm.isOpen_core G.union_core j
    have e₁ : ι₁ = (Chains.inclusion G.core).comp g₁.toFun := ContinuousMap.ext hg₁
    have e₂ : ι₂ = (Chains.inclusion G.symm.core).comp g₂.toFun := ContinuousMap.ext hg₂
    rw [e₁, e₂, Homology.map_comp, Homology.map_comp]
    exact h.comp (Prod.map_bijective.2 ⟨bijective_map_of_homotopyEquiv g₁ (j + 1),
      bijective_map_of_homotopyEquiv g₂ (j + 1)⟩)
  set E : Set G.total := range G.neck ∪ range G.symm.neck with hE
  have hEo : IsOpen E :=
    G.isOpenEmbedding_neck.isOpen_range.union G.symm.isOpenEmbedding_neck.isOpen_range
  let C : NeckCover G.sum.disc₁ G.sum.disc₂ E :=
    { e₁ := fun q => ⟨G.neck q, Or.inl (mem_range_self q)⟩
      e₂ := fun q => ⟨G.symm.neck q, Or.inr (mem_range_self q)⟩
      isOpenEmbedding₁ := (hEo.isOpenEmbedding_subtypeVal.of_comp_iff _).1 G.isOpenEmbedding_neck
      isOpenEmbedding₂ :=
        (hEo.isOpenEmbedding_subtypeVal.of_comp_iff _).1 G.symm.isOpenEmbedding_neck
      union := by
        refine eq_univ_of_forall fun v => ?_
        rcases v with ⟨v, ⟨q, hq⟩ | ⟨q, hq⟩⟩
        · exact Or.inl ⟨q, Subtype.ext hq⟩
        · exact Or.inr ⟨q, Subtype.ext hq⟩
      eq_iff := fun p q => Subtype.ext_iff.trans (G.neck_eq_neck p q) }
  have : PathConnectedSpace M₁.space := M₁.pathConnectedSpace (by omega)
  have : PathConnectedSpace M₂.space := M₂.pathConnectedSpace (by omega)
  have hEpc : PathConnectedSpace E := C.pathConnectedSpace hd₁.injective hd₂.injective
  have hEh : ∀ k, 0 < k → k < m + 2 → Subsingleton (Homology ℤ E k) := by
    intro k h0 hk
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨a, b, rfl⟩ := C.exists_eq_add_sect hd₁.isEmbedding hd₂.injective j x
    have := EvenSurgery.subsingleton_homology_of_homotopySphere M₁ h0 hk
    have := EvenSurgery.subsingleton_homology_of_homotopySphere M₂ h0 hk
    rw [Subsingleton.elim a 0, Subsingleton.elim b 0, map_zero, map_zero, add_zero]
  have hβE : range G.boundary.toFun ⊆ E := by
    rintro _ ⟨x, rfl⟩
    have hx : x ∈ range G.sum.old₁ ∪ range G.sum.old₂ := G.sum.covers ▸ mem_univ x
    rcases hx with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨q, -, hq⟩ := G.boundary_eq_neck a
      exact Or.inl ⟨q, hq.symm⟩
    · obtain ⟨q, -, hq⟩ := G.symm.boundary_eq_neck b
      exact Or.inr ⟨q, hq.symm⟩
  have hι₁E : range (ι₁ ∘ β₁.toFun) ⊆ E := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨q, -, hq⟩ := hb₁ x
    exact Or.inl ⟨q, hq.symm⟩
  have hι₂E : range (ι₂ ∘ β₂.toFun) ⊆ E := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨q, -, hq⟩ := hb₂ x
    exact Or.inr ⟨q, hq.symm⟩
  refine ⟨G.sphere, G.total, G.boundary, ι₁, ι₂, ⟨G.sum⟩, hpar, inferInstance, hsc, hbij,
    ⟨E, hEpc, hβE, hι₁E, hι₂E, hEh, ?_⟩, hU₁, hU₂⟩
  intro z₀ z₁ z₂ hz₀ hz₁ hz₂
  obtain ⟨hβ, c, hc, hz₀b⟩ := hz₀.oriented
  obtain ⟨hβ₁, c₁, hc₁, hz₁b⟩ := hz₁.oriented
  obtain ⟨hβ₂, c₂, hc₂, hz₂b⟩ := hz₂.oriented
  let bM : C(G.sphere.space, E) :=
    ⟨fun x => ⟨G.boundary.toFun x, hβE (mem_range_self x)⟩, hβ.subtype_mk _⟩
  let b₁ : C(M₁.space, E) :=
    ⟨fun x => ⟨ι₁ (β₁.toFun x), hι₁E (mem_range_self x)⟩,
      (ι₁.continuous.comp hβ₁).subtype_mk _⟩
  let b₂ : C(M₂.space, E) :=
    ⟨fun x => ⟨ι₂ (β₂.toFun x), hι₂E (mem_range_self x)⟩,
      (ι₂.continuous.comp hβ₂).subtype_mk _⟩
  have hs₁ : Homology.map ℤ b₁ (m + 2) = Homology.map ℤ C.sect (m + 2) :=
    C.map_eq_sect b₁ (fun x => by
      obtain ⟨q, hq, e⟩ := hb₁ x
      exact ⟨q, hq, Subtype.ext e⟩) _
  have hs₂ : Homology.map ℤ b₂ (m + 2) = Homology.map ℤ C.symm.sect (m + 2) :=
    C.symm.map_eq_sect b₂ (fun x => by
      obtain ⟨q, hq, e⟩ := hb₂ x
      exact ⟨q, hq, Subtype.ext e⟩) _
  have degree {N₁ N₂ : OrientedHomotopySphere.{u} (m + 2)} (S : ConnectedSum N₁ N₂ G.sphere)
      (f : C(G.sphere.space, N₁.space)) (hf : ∀ a, f (S.old₁ a) = a.1)
      (hout : ∀ y ∉ range S.old₁, f y ∈ range S.disc₁)
      (cN : (singularComplex ℤ N₁.space).cycles (m + 2))
      (hcN : (singularComplex ℤ N₁.space).cycleClass cN.1 cN.2 =
        OddSurgery.homologyEquiv N₁.space (m + 2) N₁.fundamentalClass) :
      Homology.map ℤ f (m + 2) ((singularComplex ℤ G.sphere.space).cycleClass c.1 c.2) =
        (singularComplex ℤ N₁.space).cycleClass cN.1 cN.2 := by
    have hx : ∃ x : N₁.space, x ∉ range S.disc₁ := by
      by_contra h
      push Not at h
      have hu : range S.disc₁ = univ := eq_univ_of_forall h
      have : CompactSpace (openUnitBall (m + 2)) := by
        have e := S.disc₁_isSmoothOpenEmbedding.isOpenEmbedding.isEmbedding.toHomeomorph.trans
          ((Homeomorph.setCongr hu).trans (Homeomorph.Set.univ _))
        exact e.symm.compactSpace
      have hk : IsCompact (ball (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) :=
        isCompact_iff_compactSpace.2 this
      have huniv := IsClopen.eq_univ ⟨hk.isClosed, isOpen_ball⟩
        ⟨0, mem_ball_self one_pos⟩
      have h1 : EuclideanSpace.single 0 1 ∈
          ball (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 := huniv ▸ mem_univ _
      rw [mem_ball_zero_iff, PiLp.norm_single, norm_one] at h1
      exact lt_irrefl _ h1
    obtain ⟨x, hx⟩ := hx
    have hdeg := map_fundamentalClass_of_collapse S f hf
      ⟨x, fun h => hx (h ▸ mem_range_self _)⟩ fun y hy => by
        by_cases h : y ∈ range S.old₁
        · obtain ⟨a, rfl⟩ := h
          exact congrArg S.old₁ (Subtype.ext ((hf a).symm.trans hy))
        · have h' := hout y h
          rw [hy] at h'
          exact (hx h').elim
    rw [hc, ← OddSurgery.homologyEquiv_natural, hdeg, hcN]
  set x := (singularComplex ℤ G.sphere.space).cycleClass c.1 c.2 with hx
  have hr₁ : Homology.map ℤ (C.retraction hd₁.continuous hd₂) (m + 2)
      (Homology.map ℤ bM (m + 2) x) =
      (singularComplex ℤ M₁.space).cycleClass c₁.1 c₁.2 := by
    rw [← LinearMap.comp_apply, ← Homology.map_comp]
    refine degree G.sum _ (fun a => ?_) (fun y hy => ?_) c₁ hc₁
    · obtain ⟨q, hq, e⟩ := G.boundary_eq_neck a
      have e' : bM (G.sum.old₁ a) = C.e₁ q := Subtype.ext e
      change C.retractionFun (bM (G.sum.old₁ a)) = a.1
      rw [e']
      exact (C.retractionFun_e₁ q).trans (congrArg Prod.fst hq)
    · have hy' : y ∈ range G.sum.old₁ ∪ range G.sum.old₂ := G.sum.covers ▸ mem_univ y
      obtain ⟨b, rfl⟩ := hy'.resolve_left hy
      obtain ⟨q, -, e⟩ := G.symm.boundary_eq_neck b
      have e' : bM (G.sum.old₂ b) = C.e₂ q := Subtype.ext e
      change C.retractionFun (bM (G.sum.old₂ b)) ∈ range G.sum.disc₁
      rw [e']
      exact mem_of_eq_of_mem (C.retractionFun_e₂ hd₂.injective q) (mem_range_self _)
  have hr₂ : Homology.map ℤ (C.symm.retraction hd₂.continuous hd₁) (m + 2)
      (Homology.map ℤ bM (m + 2) x) =
      (singularComplex ℤ M₂.space).cycleClass c₂.1 c₂.2 := by
    rw [← LinearMap.comp_apply, ← Homology.map_comp]
    refine degree G.sum.symm _ (fun a => ?_) (fun y hy => ?_) c₂ hc₂
    · obtain ⟨q, hq, e⟩ := G.symm.boundary_eq_neck a
      have e' : bM (G.sum.old₂ a) = C.symm.e₁ q := Subtype.ext e
      change C.symm.retractionFun (bM (G.sum.old₂ a)) = a.1
      rw [e']
      exact (C.symm.retractionFun_e₁ q).trans (congrArg Prod.fst hq)
    · have hy' : y ∈ range G.sum.old₂ ∪ range G.sum.old₁ :=
        (union_comm _ _).trans G.sum.covers ▸ mem_univ y
      obtain ⟨b, rfl⟩ := hy'.resolve_left hy
      obtain ⟨q, -, e⟩ := G.boundary_eq_neck b
      have e' : bM (G.sum.old₁ b) = C.symm.e₂ q := Subtype.ext e
      change C.symm.retractionFun (bM (G.sum.old₁ b)) ∈ range G.sum.disc₂
      rw [e']
      exact mem_of_eq_of_mem (C.symm.retractionFun_e₂ hd₁.injective q) (mem_range_self _)
  have hsum : Homology.map ℤ bM (m + 2) x =
      Homology.map ℤ b₁ (m + 2) ((singularComplex ℤ M₁.space).cycleClass c₁.1 c₁.2) +
        Homology.map ℤ b₂ (m + 2) ((singularComplex ℤ M₂.space).cycleClass c₂.1 c₂.2) := by
    rw [hs₁, hs₂, ← hr₁, ← hr₂]
    exact C.eq_add_sect_retraction hd₁ hd₂ (m + 1) _
  have hyM := (inducedMap ℤ bM).maps_cycles c.2
  have hy₁ := (inducedMap ℤ b₁).maps_cycles c₁.2
  have hy₂ := (inducedMap ℤ b₂).maps_cycles c₂.2
  obtain ⟨w, hw⟩ := ((singularComplex ℤ E).cycleClass_eq_iff hyM (add_mem hy₁ hy₂)).1 hsum
  let w' : Chains ℤ E (m + 2 + 1) := w
  have hw' : Chains.boundary ℤ (m + 2) w' =
      push ℤ bM (m + 2) c.1 - (push ℤ b₁ (m + 2) c₁.1 + push ℤ b₂ (m + 2) c₂.1) := hw
  set z : Chains ℤ G.total (m + 2 + 1) := push ℤ ι₁ (m + 2 + 1) z₁ + push ℤ ι₂ (m + 2 + 1) z₂ +
    push ℤ (Chains.inclusion E) (m + 2 + 1) w' with hz
  have hz₁' : Chains.boundary ℤ (m + 2) (push ℤ ι₁ (m + 2 + 1) z₁) =
      push ℤ (Chains.inclusion E) (m + 2) (push ℤ b₁ (m + 2) c₁.1) := by
    rw [← push_boundary, hz₁b]
    exact (push_comp ℤ _ ι₁ _ _).trans (push_comp ℤ b₁ (Chains.inclusion E) _ _).symm
  have hz₂' : Chains.boundary ℤ (m + 2) (push ℤ ι₂ (m + 2 + 1) z₂) =
      push ℤ (Chains.inclusion E) (m + 2) (push ℤ b₂ (m + 2) c₂.1) := by
    rw [← push_boundary, hz₂b]
    exact (push_comp ℤ _ ι₂ _ _).trans (push_comp ℤ b₂ (Chains.inclusion E) _ _).symm
  have hzb : Chains.boundary ℤ (m + 2) z =
      push ℤ ⟨fun x => G.boundary.toFun x, hβ⟩ (m + 2) c.1 := by
    rw [hz, map_add, map_add, hz₁', hz₂', ← push_boundary, hw', map_sub, map_add,
      add_sub_cancel]
    exact push_comp ℤ bM (Chains.inclusion E) _ _
  have hHV : Subsingleton (Homology ℤ G.total (m + 2 + 1)) := by
    have hcol : LefschetzDuality.IsCollaredManifold (m + 2) (range G.boundary.toFun) :=
      LefschetzDuality.isCollaredManifold_range_boundaryParametrization G.boundary
    obtain ⟨D, -⟩ := LefschetzDuality.exists_lefschetzDuality_relative ℤ hcol hz₀.relative
      (m + 2 + 1) 0 rfl
    have : Nonempty G.sphere.space := by
      have : PathConnectedSpace G.sphere.space := G.sphere.pathConnectedSpace (by omega)
      infer_instance
    have : Nonempty G.sphere.toCompactManifold := this
    have := subsingleton_compactCohomology_zero (range_nonempty G.boundary.toFun)
    exact D.symm.injective.subsingleton
  have hcyc : z₀ - z ∈ (singularComplex ℤ G.total).cycles (m + 2 + 1) := by
    refine ((singularComplex ℤ G.total).mem_cycles_succ (m + 2) _).2 ?_
    change Chains.boundary ℤ (m + 2) (z₀ - z) = 0
    rw [map_sub, hzb, hz₀b, sub_self]
  obtain ⟨p, hp⟩ := ((singularComplex ℤ G.total).cycleClass_eq_zero_iff hcyc).1
    (Subsingleton.elim (α := Homology ℤ G.total (m + 2 + 1)) _ _)
  let p' : Chains ℤ G.total (m + 2 + 1 + 1) := p
  have hp' : Chains.boundary ℤ (m + 2 + 1) p' = z₀ - z := hp
  refine ⟨z, ⟨⟨?_, fun y hy => ?_⟩, hβ, c, hc, hzb⟩, ?_⟩
  · rw [hzb, ← hz₀b]
    exact hz₀.relative.boundary_mem
  · refine EvenSurgery.isLocalGenerator_of_sub_mem (hz₀.relative.isLocalGenerator y hy)
      (Submodule.mem_sup_left ⟨-p', ?_⟩)
    rw [map_neg, hp', neg_sub]
  · have e : z - push ℤ ι₁ (m + 2 + 1) z₁ - push ℤ ι₂ (m + 2 + 1) z₂ =
        push ℤ (Chains.inclusion E) (m + 2 + 1) w' := by
      rw [hz]
      abel
    rw [e]
    exact push_inclusion_mem ℤ E w'

end Novikov.HomotopySphere
