module

public import Novikov.WallSurgery.Tori.Basic
public import Mathlib.Geometry.Manifold.Instances.Icc
public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.CompactOpen

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (HandleSphere)

abbrev Fibre (K : ℕ) := EuclideanSpace ℝ (Fin K)

abbrev Twist (k K : ℕ) := C(HandleSphere k, (Fibre K →L[ℝ] Fibre K)ˣ)

structure TwistedEmbedding (K : ℕ) {k n : ℕ} (γ : Twist k K) (y : StructureRep k n) where
  toFun : y.manifold × Fibre K → Target k n × Fibre K
  isOpenEmbedding : IsOpenEmbedding toFun
  smooth : ∀ p, ∃ U ∈ 𝓝 p, ∃ L : y.manifold × Fibre K →
      (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K,
    ContMDiffOn ((manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K))
        𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K) ∞ L U ∧
      (∀ q ∈ U, ((toFun q).1.1 : EuclideanSpace ℝ (Fin k)) = (L q).1.1 ∧
        (toFun q).1.2 = torusMk (L q).1.2 ∧ (toFun q).2 = (L q).2) ∧
      (mfderiv ((manifoldModel (k + n)).prod 𝓘(ℝ, Fibre K))
        𝓘(ℝ, (EuclideanSpace ℝ (Fin k) × (Fin n → ℝ)) × Fibre K) L p).IsInvertible
  collar : ∀ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) ≤ 1 / 2 → ∀ v,
    toFun (y.collar.toFun a, v) = (collarPoint a.1, (γ a.1.1 : Fibre K →L[ℝ] Fibre K) v)
  homotopic : ContinuousMap.HomotopicRel
    ⟨fun x => (toFun (x, 0)).1, continuous_fst.comp
      (isOpenEmbedding.continuous.comp (continuous_id.prodMk continuous_const))⟩
    y.map (y.collar.toFun '' {a | (a.1.2.2 : ℝ) ≤ 1 / 2})

abbrev FibreSphere (K : ℕ) := OnePoint (Fibre K)

def TwistedSphereMap {k K : ℕ} (γ : Twist k K) :=
  {f : C(Disc k × FibreSphere K, FibreSphere K) //
    (∀ d, f (d, OnePoint.infty) = OnePoint.infty) ∧
      ∀ (u : HandleSphere k) (w : Fibre K),
        f (⟨u.1, sphere_subset_closedBall u.2⟩, (w : FibreSphere K)) =
          ((((γ u)⁻¹ : (Fibre K →L[ℝ] Fibre K)ˣ) : Fibre K →L[ℝ] Fibre K) w : FibreSphere K)}

instance {k K : ℕ} (γ : Twist k K) : TopologicalSpace (TwistedSphereMap γ) :=
  instTopologicalSpaceSubtype

namespace TwistedEmbedding

variable {K k n : ℕ} {γ : Twist k K} {y : StructureRep k n} (e : TwistedEmbedding K γ y)

open scoped Classical in
def collapseFun (p : (Target k n) × FibreSphere K) : FibreSphere K :=
  OnePoint.rec OnePoint.infty
    (fun w => if h : (p.1, w) ∈ range e.toFun then ((Classical.choose h).2 : FibreSphere K)
      else OnePoint.infty) p.2

theorem collapseFun_apply (q : y.manifold × Fibre K) :
    e.collapseFun ((e.toFun q).1, ((e.toFun q).2 : FibreSphere K)) = (q.2 : FibreSphere K) := by
  have h : ((e.toFun q).1, (e.toFun q).2) ∈ range e.toFun := ⟨q, rfl⟩
  have hc : Classical.choose h = q := e.isOpenEmbedding.injective (Classical.choose_spec h)
  exact (dite_eq_left h).trans (by rw [hc])

theorem collapseFun_of_notMem (z : Target k n) (w : Fibre K) (h : (z, w) ∉ range e.toFun) :
    e.collapseFun (z, (w : FibreSphere K)) = OnePoint.infty :=
  dite_eq_right h

theorem collapseFun_eq_coe_iff (z : Target k n) (s : FibreSphere K) (v : Fibre K) :
    e.collapseFun (z, s) = (v : FibreSphere K) ↔
      ∃ q : y.manifold × Fibre K, q.2 = v ∧ (e.toFun q).1 = z ∧
        ((e.toFun q).2 : FibreSphere K) = s := by
  constructor
  · intro h
    induction s using OnePoint.rec with
    | infty => exact absurd h (OnePoint.infty_ne_coe v)
    | coe w =>
      by_cases hr : (z, w) ∈ range e.toFun
      · obtain ⟨q, hq⟩ := hr
        obtain rfl : z = (e.toFun q).1 := (congrArg Prod.fst hq).symm
        obtain rfl : w = (e.toFun q).2 := (congrArg Prod.snd hq).symm
        rw [collapseFun_apply] at h
        exact ⟨q, OnePoint.coe_injective h, rfl, rfl⟩
      · rw [e.collapseFun_of_notMem z w hr] at h
        exact absurd h (OnePoint.infty_ne_coe v)
  · rintro ⟨q, rfl, rfl, rfl⟩
    exact e.collapseFun_apply q

theorem continuous_collapseFun : Continuous e.collapseFun := by
  have hi : IsOpenEmbedding (Prod.map (id : Target k n → Target k n)
      ((↑) : Fibre K → FibreSphere K)) :=
    IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
  have himage : ∀ S : Set (Fibre K), e.collapseFun ⁻¹' (((↑) : Fibre K → FibreSphere K) '' S) =
      Prod.map id (↑) '' (e.toFun '' (univ ×ˢ S)) := by
    intro S
    ext ⟨z, s⟩
    constructor
    · rintro ⟨v, hv, h⟩
      obtain ⟨q, hq, hz, hs⟩ := (e.collapseFun_eq_coe_iff z s v).1 h.symm
      exact ⟨e.toFun q, ⟨q, ⟨mem_univ _, hq.symm ▸ hv⟩, rfl⟩, Prod.ext hz hs⟩
    · rintro ⟨_, ⟨q, ⟨-, hq⟩, rfl⟩, h⟩
      exact ⟨q.2, hq, ((e.collapseFun_eq_coe_iff z s q.2).2
        ⟨q, rfl, (Prod.ext_iff.1 h).1, (Prod.ext_iff.1 h).2⟩).symm⟩
  refine continuous_def.2 fun O hO => ?_
  by_cases hinf : OnePoint.infty ∈ O
  · have hC : IsCompact (((↑) : Fibre K → FibreSphere K) ⁻¹' O)ᶜ :=
      (OnePoint.isOpen_iff_of_mem hinf).1 hO |>.2
    have hcompl : Oᶜ = ((↑) : Fibre K → FibreSphere K) '' (((↑) : Fibre K → FibreSphere K) ⁻¹' O)ᶜ := by
      ext s
      induction s using OnePoint.rec with
      | infty => simp [hinf, OnePoint.coe_ne_infty]
      | coe w => simp
    refine isClosed_compl_iff.1 ?_
    rw [← preimage_compl, hcompl, himage]
    exact (((isCompact_univ.prod hC).image e.isOpenEmbedding.continuous).image
      hi.continuous).isClosed
  · have hO' : O = ((↑) : Fibre K → FibreSphere K) '' (((↑) : Fibre K → FibreSphere K) ⁻¹' O) := by
      refine (image_preimage_eq_of_subset fun s hs => ?_).symm
      induction s using OnePoint.rec with
      | infty => exact absurd hs hinf
      | coe w => exact mem_range_self w
    rw [hO', himage]
    exact hi.isOpenMap _ (e.isOpenEmbedding.isOpenMap _
      (isOpen_univ.prod (hO.preimage OnePoint.continuous_coe)))

def collapseAux : C(Torus n × (Disc k × FibreSphere K), FibreSphere K) :=
  ⟨fun p => e.collapseFun ((p.2.1, p.1), p.2.2), e.continuous_collapseFun.comp
    (((continuous_fst.comp continuous_snd).prodMk continuous_fst).prodMk
      (continuous_snd.comp continuous_snd))⟩

theorem collapseFun_boundary (t : Torus n) (u : HandleSphere k) (w : Fibre K) :
    e.collapseFun ((⟨u.1, sphere_subset_closedBall u.2⟩, t), (w : FibreSphere K)) =
      ((((γ u)⁻¹ : (Fibre K →L[ℝ] Fibre K)ˣ) : Fibre K →L[ℝ] Fibre K) w : FibreSphere K) := by
  have hs : ∀ i, ∃ s : ℝ, (s : AddCircle (1 : ℝ)) = t i := fun i => QuotientAddGroup.mk_surjective (t i)
  choose s hs using hs
  have h0 : (0 : ℝ) < 1 := one_pos
  let a : collarDomain k n ⊤ := ⟨(u, s, 0), trivial, h0⟩
  refine (e.collapseFun_eq_coe_iff _ _ _).2 ⟨(y.collar.toFun a, _), rfl, ?_⟩
  have hc := e.collar a (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    ((((γ u)⁻¹ : (Fibre K →L[ℝ] Fibre K)ˣ) : Fibre K →L[ℝ] Fibre K) w)
  rw [hc]
  refine ⟨Prod.ext (Subtype.ext ?_) (funext hs), congrArg _ ?_⟩
  · change (1 - (0 : ℝ) / 2) • (u : EuclideanSpace ℝ (Fin k)) = u.1
    rw [zero_div, sub_zero, one_smul]
  · change ((γ u : (Fibre K →L[ℝ] Fibre K)) * (((γ u)⁻¹ : (Fibre K →L[ℝ] Fibre K)ˣ) :
      Fibre K →L[ℝ] Fibre K)) w = w
    rw [Units.mul_inv]
    rfl

def collapse : C(Torus n, TwistedSphereMap γ) :=
  ⟨fun t => ⟨e.collapseAux.curry t, fun _ => rfl, fun u w => e.collapseFun_boundary t u w⟩,
    e.collapseAux.curry.continuous.subtype_mk _⟩

end TwistedEmbedding

end Novikov.WallSurgery.Tori
