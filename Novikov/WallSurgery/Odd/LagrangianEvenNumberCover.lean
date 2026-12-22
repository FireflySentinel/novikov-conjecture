module

public import Novikov.WallSurgery.Odd.LagrangianEvenNumberDisc
public import Novikov.WallSurgery.Even.CoverEquivalence
public import Novikov.HomotopySphere.OddSurgery.Parity.Boundary
public import Novikov.LefschetzDuality.Interior
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover)
open Novikov.SmoothCobordism

universe u v

theorem isOpenEmbedding_of_isLocalHomeomorph_comp {Z E B : Type*} [TopologicalSpace Z]
    [TopologicalSpace E] [TopologicalSpace B] {p : E → B} (hp : IsLocalHomeomorph p) {s : Z → E}
    (hs : Continuous s) (h : IsOpenEmbedding (p ∘ s)) : IsOpenEmbedding s := by
  have hinj : Injective s := fun a b hab => h.injective (congrArg p hab)
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap hs hinj fun V hV => ?_
  refine isOpen_iff_forall_mem_open.2 ?_
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨e, he, rfl⟩ := hp (s x)
  refine ⟨e.source ∩ e ⁻¹' (e ∘ s '' (V ∩ s ⁻¹' e.source)), ?_, ?_, he, ?_⟩
  · rintro y ⟨hy, z, ⟨hzV, hzs⟩, hz⟩
    exact ⟨z, hzV, e.injOn hzs hy hz⟩
  · exact e.continuousOn.isOpen_inter_preimage e.open_source
      (h.isOpenMap _ (hV.inter (e.open_source.preimage hs)))
  · exact ⟨x, ⟨hx, he⟩, rfl⟩

theorem t2Space_of_coveringMap {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] [T2Space B]
    {p : E → B} (hp : IsCoveringMap p) : T2Space E := by
  refine ⟨fun x y hxy => ?_⟩
  by_cases h : p x = p y
  · exact hp.isSeparatedMap x y h hxy
  · obtain ⟨a, b, ha, hb, hx, hy, hab⟩ := t2_separation h
    exact ⟨p ⁻¹' a, p ⁻¹' b, ha.preimage hp.continuous, hb.preimage hp.continuous, hx, hy,
      hab.preimage p⟩

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {U : UniversalCover π Y}

theorem eq_one_of_smul_universalCover (U : UniversalCover π Y) {g : π} {x : U.space}
    (h : g • x = x) : g = 1 := by
  obtain ⟨V, hV, hd⟩ := U.isQuotientCoveringMap.disjoint x
  exact hd g ⟨x, ⟨x, mem_of_mem_nhds hV, h⟩, mem_of_mem_nhds hV⟩

theorem t2Space_universalCover [T2Space Y] (U : UniversalCover π Y) : T2Space U.space :=
  t2Space_of_coveringMap U.isQuotientCoveringMap.isCoveringMap

theorem t2Space_coverTotal [T2Space Y] {W : Type*} [TopologicalSpace W] [T2Space W]
    (φ : C(W, Y)) : T2Space (Cover U φ) := by
  have := t2Space_universalCover U
  exact inferInstanceAs (T2Space {p : W × U.space // φ p.1 = U.proj p.2})

section Trace

variable {k : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M] {φ : C(M, Y)} {ξ : ProjectionBundle Y}
  {ι : Type} {f : ι → FramedTube U φ k} (T : HandleTrace.{u} φ ξ (baseTube f))

theorem isCollaredManifold_coverTotal :
    IsCollaredManifold (2 * k + 1) (coverBoundary U (2 * k + 1) T.map) := by
  set B : Set T.total.carrier := (cobordismModel (2 * k + 1)).boundary T.total.carrier with hB
  have hW : IsCollaredManifold (2 * k + 1) B :=
    Novikov.HomotopySphere.OddSurgery.Parity.isCollaredManifold_boundary_cobordism (m := 2 * k)
      T.total
  let l : T.total.carrier ≃ₜ ULift.{v} T.total.carrier := Homeomorph.ulift.symm
  let B' : Set (ULift.{v} T.total.carrier) := ULift.down ⁻¹' B
  obtain ⟨⟨C⟩, -⟩ := hW.exists_collar
  let e : B' ≃ₜ B :=
    { toFun := fun a => ⟨a.1.down, a.2⟩
      invFun := fun a => ⟨ULift.up a.1, a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_uliftDown.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_uliftUp.comp continuous_subtype_val).subtype_mk _ }
  let e' : (B'ᶜ : Set (ULift.{v} T.total.carrier)) ≃ₜ (Bᶜ : Set T.total.carrier) :=
    { toFun := fun a => ⟨a.1.down, a.2⟩
      invFun := fun a => ⟨ULift.up a.1, a.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_uliftDown.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_uliftUp.comp continuous_subtype_val).subtype_mk _ }
  let C₀ : Collar B' :=
    { map := fun q => ULift.up (C.map (e q.1, q.2))
      closedEmbedding := l.isClosedEmbedding.comp (C.closedEmbedding.comp
        (e.prodCongr (Homeomorph.refl _)).isClosedEmbedding)
      zero := fun a => ULift.down_injective (C.zero (e a))
      open_initial := by
        have h : (fun q : B' × unitInterval => ULift.up.{v} (C.map (e q.1, q.2))) ''
            {q | (q.2 : ℝ) < 1} = ULift.down ⁻¹' (C.map '' {q | (q.2 : ℝ) < 1}) := by
          ext x
          constructor
          · rintro ⟨q, hq, rfl⟩
            exact ⟨(e q.1, q.2), hq, rfl⟩
          · rintro ⟨q, hq, h⟩
            refine ⟨(e.symm q.1, q.2), hq, ULift.down_injective ?_⟩
            change C.map (e (e.symm q.1), q.2) = x.down
            rw [e.apply_symm_apply]
            exact h
        rw [h]
        exact C.open_initial.preimage continuous_uliftDown }
  have hW' : IsCollaredManifold (2 * k + 1) B' := by
    have := hW.interiorCharts
    have := hW.boundaryCharts
    exact ⟨⟨C₀.map, C₀.closedEmbedding, C₀.zero, C₀.open_initial⟩,
      nonempty_chartedSpace_of_isLocalHomeomorph e'.isLocalHomeomorph,
      nonempty_chartedSpace_of_isLocalHomeomorph e.isLocalHomeomorph⟩
  let p : C(Cover U T.map, ULift.{v} T.total.carrier) :=
    ⟨fun x => ULift.up (Cover.base U T.map x),
      continuous_uliftUp.comp (Cover.base U T.map).continuous⟩
  have hf := Novikov.WallSurgery.Even.Cover.isQuotientCoveringMap_base U T.map
  have hq : IsQuotientCoveringMap p π :=
    { toIsQuotientMap := l.isQuotientMap.comp hf.toIsQuotientMap
      continuous_const_smul := fun g => continuous_const_smul g
      apply_eq_iff_mem_orbit := fun {a b} =>
        ⟨fun h => hf.apply_eq_iff_mem_orbit.1 (congrArg ULift.down h),
          fun h => congrArg ULift.up (hf.apply_eq_iff_mem_orbit.2 h)⟩
      disjoint := hf.disjoint }
  have hp : IsCoveringMap p := hq.isCoveringMap
  exact isCollaredManifold_of_isLocalHomeomorph hW' (p := p)
    (hp.restrictPreimage _).isLocalHomeomorph (hp.restrictPreimage _).isLocalHomeomorph
    (C₀.lift hp)

def collarPath : C(I × Cover U φ, Y) :=
  ⟨fun p => T.map (T.collar (p.2.1.1, p.1)), T.map.continuous.comp (T.collar.continuous.comp
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst))⟩

def coverPoint : C(Cover U φ, U.space) :=
  ⟨fun c => c.1.2, continuous_snd.comp continuous_subtype_val⟩

theorem collarPath_zero (c : Cover U φ) : collarPath T (0, c) = U.proj (coverPoint c) :=
  (T.map_collar c.1.1).trans c.2

def collarTrack : C(I × Cover U φ, U.space) :=
  U.isQuotientCoveringMap.isCoveringMap.liftHomotopy (collarPath T) coverPoint (collarPath_zero T)

theorem proj_collarTrack (t : I) (c : Cover U φ) :
    U.proj (collarTrack T (t, c)) = T.map (T.collar (c.1.1, t)) :=
  congrFun (U.isQuotientCoveringMap.isCoveringMap.liftHomotopy_lifts (collarPath T) coverPoint
    (collarPath_zero T)) (t, c)

theorem collarTrack_zero (c : Cover U φ) : collarTrack T (0, c) = c.1.2 :=
  U.isQuotientCoveringMap.isCoveringMap.liftHomotopy_zero (collarPath T) coverPoint
    (collarPath_zero T) c

theorem collarTrack_smul (g : π) (t : I) (c : Cover U φ) :
    collarTrack T (t, g • c) = g • collarTrack T (t, c) := by
  have h : (fun t => collarTrack T (t, g • c)) = fun t => g • collarTrack T (t, c) := by
    refine U.isQuotientCoveringMap.isCoveringMap.eq_of_comp_eq
      ((collarTrack T).continuous.comp (continuous_id.prodMk continuous_const))
      ((continuous_const_smul g).comp
        ((collarTrack T).continuous.comp (continuous_id.prodMk continuous_const)))
      (funext fun t => ?_) 0 ?_
    · change U.proj (collarTrack T (t, g • c)) = U.proj (g • collarTrack T (t, c))
      rw [U.proj_smul, proj_collarTrack, proj_collarTrack]
      rfl
    · rw [collarTrack_zero, collarTrack_zero]
      rfl
  exact congrFun h t

def collarLift : C(Cover U φ × I, Cover U T.map) :=
  ⟨fun p => ⟨(T.collar (p.1.1.1, p.2), collarTrack T (p.2, p.1)),
    (proj_collarTrack T p.2 p.1).symm⟩, by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact T.collar.continuous.comp
        ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)
    · exact (collarTrack T).continuous.comp (continuous_snd.prodMk continuous_fst)⟩

theorem collarLift_smul (g : π) (c : Cover U φ) (t : I) :
    collarLift T (g • c, t) = g • collarLift T (c, t) :=
  Subtype.ext (Prod.ext rfl (collarTrack_smul T g t c))

def handleDiscCenter : handleDisc k × handleDisc k := (discZero k, discZero k)

theorem smul_mem_handleDisc (t : I) (b : handleDisc k) :
    (t : ℝ) • (b : EuclideanSpace ℝ (Fin (k + 1))) ∈ handleDisc k := by
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg t.2.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) t.2.2).trans (norm_handleDisc_le k b)

def shrinkDisc : C(I × handleDisc k, handleDisc k) :=
  ⟨fun p => ⟨(p.1 : ℝ) • (p.2 : EuclideanSpace ℝ (Fin (k + 1))), smul_mem_handleDisc p.1 p.2⟩,
    Continuous.subtype_mk ((continuous_subtype_val.comp continuous_fst).smul
      (continuous_subtype_val.comp continuous_snd)) _⟩

theorem shrinkDisc_zero (b : handleDisc k) : shrinkDisc (0, b) = discZero k :=
  Subtype.ext (by
    change ((0 : I) : ℝ) • (b : EuclideanSpace ℝ (Fin (k + 1))) = 0
    rw [Set.Icc.coe_zero, zero_smul])

theorem shrinkDisc_one (b : handleDisc k) : shrinkDisc (1, b) = b :=
  Subtype.ext (by
    change ((1 : I) : ℝ) • (b : EuclideanSpace ℝ (Fin (k + 1))) = b
    rw [Set.Icc.coe_one, one_smul])

theorem exists_handleLift (hk : 1 ≤ k) (i : ι) :
    ∃ L : C(handleDisc k × handleDisc k, Cover U T.map),
      (∀ q, (L q).1.1 = T.handle i q) ∧
      ∀ (s : HandleSphere (k + 1)) (b : handleDisc k),
        L (sphereDisc k s, b) = collarLift T (f i (s, b.1), 1) := by
  have hp := U.isQuotientCoveringMap.isCoveringMap
  let H : C(I × (handleDisc k × handleDisc k), Y) :=
    ⟨fun p => T.map (T.handle i (shrinkDisc (p.1, p.2.1), shrinkDisc (p.1, p.2.2))),
      T.map.continuous.comp ((T.handle i).continuous.comp
        ((shrinkDisc.continuous.comp (continuous_fst.prodMk
          (continuous_fst.comp continuous_snd))).prodMk
        (shrinkDisc.continuous.comp (continuous_fst.prodMk
          (continuous_snd.comp continuous_snd)))))⟩
  obtain ⟨y₀, hy₀⟩ := U.isQuotientCoveringMap.surjective
    (T.map (T.handle i (handleDiscCenter (k := k))))
  have H0 : ∀ q, H (0, q) = U.proj (ContinuousMap.const (handleDisc k × handleDisc k) y₀ q) :=
    fun q => by
      change T.map (T.handle i (shrinkDisc (0, q.1), shrinkDisc (0, q.2))) = U.proj y₀
      rw [shrinkDisc_zero, shrinkDisc_zero, hy₀]
      rfl
  let Γ := hp.liftHomotopy H (ContinuousMap.const _ y₀) H0
  let G : C(handleDisc k × handleDisc k, U.space) :=
    ⟨fun q => Γ (1, q), Γ.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hG : ∀ q, U.proj (G q) = T.map (T.handle i q) := fun q => by
    refine (congrFun (hp.liftHomotopy_lifts H (ContinuousMap.const _ y₀) H0) (1, q)).trans ?_
    change T.map (T.handle i (shrinkDisc (1, q.1), shrinkDisc (1, q.2))) = _
    rw [shrinkDisc_one, shrinkDisc_one]
  set s₀ := basePoint k with hs₀
  have att : ∀ (s : HandleSphere (k + 1)) (b : handleDisc k),
      T.handle i (sphereDisc k s, b) = T.collar (baseTube f i (s, b.1), 1) := fun s b =>
    (T.handle_eq_collar i _ _ _).2 ⟨rfl, s, rfl, rfl⟩
  have hG₀ : U.proj (G (sphereDisc k s₀, discZero k)) =
      U.proj (collarTrack T (1, f i (s₀, (discZero k).1))) := by
    rw [hG, att, proj_collarTrack]
    rfl
  obtain ⟨g, hg⟩ := U.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 hG₀.symm
  have hm : ∀ q, T.map (T.handle i q) = U.proj (g • G q) := fun q => by rw [U.proj_smul, hG]
  let L : C(handleDisc k × handleDisc k, Cover U T.map) :=
    ⟨fun q => ⟨(T.handle i q, g • G q), hm q⟩,
      Continuous.subtype_mk ((T.handle i).continuous.prodMk
        ((continuous_const_smul g).comp G.continuous)) hm⟩
  refine ⟨L, fun q => rfl, fun s b => ?_⟩
  refine Subtype.ext (Prod.ext (att s b) ?_)
  change g • G (sphereDisc k s, b) = collarTrack T (1, f i (s, b.1))
  have : PreconnectedSpace (HandleSphere (k + 1)) :=
    Subtype.preconnectedSpace (isPathConnected_sphere (by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
      exact_mod_cast (by omega : 1 < k + 1)) 0 zero_le_one).isConnected.isPreconnected
  have : PreconnectedSpace (handleDisc k) :=
    Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
  have h : (fun q : HandleSphere (k + 1) × handleDisc k => g • G (sphereDisc k q.1, q.2)) =
      fun q => collarTrack T (1, f i (q.1, q.2.1)) := by
    refine hp.eq_of_comp_eq ((continuous_const_smul g).comp (G.continuous.comp
      (((sphereDisc k).continuous.comp continuous_fst).prodMk continuous_snd)))
      ((collarTrack T).continuous.comp (continuous_const.prodMk ((f i).continuous.comp
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))))
      (funext fun q => ?_) (s₀, discZero k) hg
    change U.proj (g • G (sphereDisc k q.1, q.2)) =
      U.proj (collarTrack T (1, f i (q.1, q.2.1)))
    rw [U.proj_smul, hG, att, proj_collarTrack]
    rfl
  exact congrFun h (s, b)

def handleLift (hk : 1 ≤ k) (i : ι) : C(handleDisc k × handleDisc k, Cover U T.map) :=
  (exists_handleLift T hk i).choose

theorem base_handleLift (hk : 1 ≤ k) (i : ι) (q : handleDisc k × handleDisc k) :
    (handleLift T hk i q).1.1 = T.handle i q :=
  (exists_handleLift T hk i).choose_spec.1 q

theorem handleLift_sphere (hk : 1 ≤ k) (i : ι) (s : HandleSphere (k + 1)) (b : handleDisc k) :
    handleLift T hk i (sphereDisc k s, b) = collarLift T (f i (s, b.1), 1) :=
  (exists_handleLift T hk i).choose_spec.2 s b

def openHandleLift (hk : 1 ≤ k) (i : ι) (g : π) : C(HandleOpen k, Cover U T.map) :=
  ⟨fun q => g • handleLift T hk i q.1,
    (continuous_const_smul g).comp ((handleLift T hk i).continuous.comp continuous_subtype_val)⟩

theorem base_openHandleLift (hk : 1 ≤ k) (i : ι) (g : π) (q : HandleOpen k) :
    Cover.base U T.map (openHandleLift T hk i g q) = T.handle i q.1 :=
  base_handleLift T hk i q.1

theorem handle_ne_collar (i : ι) (q : HandleOpen k) (x : M) (t : I) :
    T.handle i q.1 ≠ T.collar (x, t) := fun h => by
  obtain ⟨-, s, hs, -⟩ := (T.handle_eq_collar i q.1 x t).1 h
  have h₁ : ‖(q.1.1 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 := by
    rw [← hs]
    exact mem_sphere_zero_iff_norm.1 s.2
  exact absurd h₁ q.2.ne

theorem isOpenEmbedding_openHandle [CompactSpace M] [Finite ι] (i : ι) :
    IsOpenEmbedding fun q : HandleOpen k => T.handle i q.1 := by
  have he : IsEmbedding (T.handle i) :=
    ((T.handle i).continuous.isClosedEmbedding (T.handle_injective i)).isEmbedding
  refine ⟨he.comp IsEmbedding.subtypeVal, ?_⟩
  have e : range (fun q : HandleOpen k => T.handle i q.1) =
      (range T.collar ∪ ⋃ j : {j // j ≠ i}, range (T.handle j.1))ᶜ := by
    ext w
    constructor
    · rintro ⟨q, rfl⟩ (⟨⟨x, t⟩, h⟩ | h)
      · exact handle_ne_collar T i q x t h.symm
      · obtain ⟨⟨j, hj⟩, p, hp⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (T.handle_disjoint hj) ⟨p, hp⟩ (mem_range_self q.1)
    · intro hw
      have h : w ∈ range T.collar ∪ ⋃ j, range (T.handle j) := T.covers ▸ mem_univ w
      rcases h with h | h
      · exact absurd (Or.inl h) hw
      obtain ⟨j, p, rfl⟩ := mem_iUnion.1 h
      by_cases hj : j = i
      · subst hj
        refine ⟨⟨p, lt_of_le_of_ne (norm_handleDisc_le k p.1) fun h1 => hw (Or.inl ?_)⟩, rfl⟩
        have hs : (p.1 : EuclideanSpace ℝ (Fin (k + 1))) ∈ sphere (0 : EuclideanSpace ℝ
          (Fin (k + 1))) 1 := mem_sphere_zero_iff_norm.2 h1
        exact ⟨_, ((T.handle_eq_collar j p _ 1).2 ⟨rfl, ⟨_, hs⟩, rfl, rfl⟩).symm⟩
      · exact absurd (show (T.handle j) p ∈ range T.collar ∪ ⋃ j : {j // j ≠ i}, range (T.handle j.1) from
          Or.inr (mem_iUnion.2 ⟨⟨j, hj⟩, mem_range_self p⟩)) hw
  rw [e]
  exact ((isCompact_range T.collar.continuous).isClosed.union
    (isClosed_iUnion_of_finite fun j : {j // j ≠ i} =>
      (isCompact_range (T.handle j.1).continuous).isClosed)).isOpen_compl

theorem isOpenEmbedding_openHandleLift [CompactSpace M] [Finite ι] (hk : 1 ≤ k) (i : ι)
    (g : π) : IsOpenEmbedding (openHandleLift T hk i g) := by
  refine isOpenEmbedding_of_isLocalHomeomorph_comp
    (Novikov.WallSurgery.Even.Cover.isQuotientCoveringMap_base U
      T.map).isCoveringMap.isLocalHomeomorph (openHandleLift T hk i g).continuous ?_
  have e : (Cover.base U T.map) ∘ (openHandleLift T hk i g) =
      fun q : HandleOpen k => T.handle i q.1 := funext (base_openHandleLift T hk i g)
  rw [e]
  exact isOpenEmbedding_openHandle T i

theorem openHandleLift_inj (hk : 1 ≤ k) {i i' : ι} {g g' : π} {q q' : HandleOpen k}
    (h : openHandleLift T hk i g q = openHandleLift T hk i' g' q') :
    i = i' ∧ g = g' ∧ q = q' := by
  have hb := congrArg (Cover.base U T.map) h
  rw [base_openHandleLift, base_openHandleLift] at hb
  have hi : i = i' := by
    by_contra hne
    exact disjoint_left.1 (T.handle_disjoint hne) (mem_range_self q.1) ⟨q'.1, hb.symm⟩
  subst hi
  have hq : q = q' := Subtype.ext (T.handle_injective i hb)
  subst hq
  refine ⟨rfl, ?_, rfl⟩
  have h₂ : g • (handleLift T hk i q.1).1.2 = g' • (handleLift T hk i q.1).1.2 :=
    congrArg (fun c : Cover U T.map => c.1.2) h
  have h₃ : (g'⁻¹ * g) • (handleLift T hk i q.1).1.2 = (handleLift T hk i q.1).1.2 := by
    rw [mul_smul, h₂, inv_smul_smul]
  exact (inv_mul_eq_one.1 (eq_one_of_smul_universalCover U h₃)).symm

theorem collarLift_zero_mem (c : Cover U φ) :
    collarLift T (c, 0) ∈ coverBoundary U (2 * k + 1) T.map := by
  change T.collar (c.1.1, 0) ∈ (cobordismModel (2 * k + 1)).boundary T.total.carrier
  rw [T.boundary_eq]
  exact Or.inl (Or.inl (Or.inl ⟨c.1.1, rfl⟩))

theorem collarLift_one_mem (c : Cover U φ)
    (h : c.1.1 ∉ ⋃ i, baseTube f i '' (univ ×ˢ ball 0 1)) :
    collarLift T (c, 1) ∈ coverBoundary U (2 * k + 1) T.map := by
  change T.collar (c.1.1, 1) ∈ (cobordismModel (2 * k + 1)).boundary T.total.carrier
  rw [T.boundary_eq]
  exact Or.inl (Or.inr ⟨(c.1.1, 1), ⟨rfl, h⟩, rfl⟩)

theorem smul_mem_coverBoundary (g : π) {x : Cover U T.map}
    (hx : x ∈ coverBoundary U (2 * k + 1) T.map) :
    g • x ∈ coverBoundary U (2 * k + 1) T.map := hx

theorem handleLift_mem (hk : 1 ≤ k) (i : ι) (q : handleDisc k × handleDisc k)
    (h : ‖(q.2 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1) :
    handleLift T hk i q ∈ coverBoundary U (2 * k + 1) T.map := by
  change (handleLift T hk i q).1.1 ∈ (cobordismModel (2 * k + 1)).boundary T.total.carrier
  rw [base_handleLift, T.boundary_eq]
  exact Or.inr (mem_iUnion.2 ⟨i, q, h, rfl⟩)

theorem openHandleLift_preimage (hk : 1 ≤ k) (i : ι) (g : π) :
    openHandleLift T hk i g ⁻¹' coverBoundary U (2 * k + 1) T.map = handleOpenBoundary k := by
  ext q
  change Cover.base U T.map (openHandleLift T hk i g q) ∈
    (cobordismModel (2 * k + 1)).boundary T.total.carrier ↔
      ‖(q.1.2 : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1
  rw [base_openHandleLift, T.boundary_eq]
  constructor
  · rintro (((⟨x, h⟩ | ⟨⟨x, t⟩, -, h⟩) | ⟨⟨x, t⟩, -, h⟩) | h)
    · exact absurd h.symm (handle_ne_collar T i q x 0)
    · exact absurd h.symm (handle_ne_collar T i q x t)
    · exact absurd h.symm (handle_ne_collar T i q x t)
    obtain ⟨j, p, hp, e⟩ := mem_iUnion.1 h
    have hj : j = i := by
      by_contra hne
      exact disjoint_left.1 (T.handle_disjoint hne) (mem_range_self p) ⟨q.1, e.symm⟩
    subst hj
    rw [← T.handle_injective j e]
    exact hp
  · intro h
    exact Or.inr (mem_iUnion.2 ⟨i, q.1, h, rfl⟩)

end Trace

end Novikov.WallSurgery.Odd
