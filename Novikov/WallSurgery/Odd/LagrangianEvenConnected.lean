module

public import Novikov.WallSurgery.Normal.BelowMiddle.Trace
public import Novikov.WallSurgery.Odd.LagrangianEvenDefs
public import Novikov.WallSurgery.Odd.DegreeSurjective
public import Novikov.WallSurgery.Odd.SphereInjective
public import Novikov.WallSurgery.Odd.TubeSheets
public import Novikov.WallSurgery.Odd.HandleMayerVietoris
public import Novikov.WallSurgery.Normal.BelowMiddle.ENR

@[expose] public section

noncomputable section

open Set Function Metric Topology MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel IsPoincarePair)
open Novikov.SmoothCobordism

universe u v

section Bottom

variable {k : ℕ} {M : Type u} [TopologicalSpace M]
  [ChartedSpace (ManifoldHalfSpace (2 * k + 1)) M] [CompactSpace M] [T2Space M] {Y : Type v}
  [TopologicalSpace Y] {φ : C(M, Y)} {ξ : ProjectionBundle Y} {ι : Type} [Finite ι]
  {g : ι → C(HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)), M)}

def HandleTrace.bottom (T : HandleTrace.{u} φ ξ g) : C(M, T.total) :=
  T.collar.comp ⟨fun x => (x, 0), by fun_prop⟩

omit [T2Space M] in
theorem HandleTrace.isConnectedMap_bottom (T : HandleTrace.{u} φ ξ g) :
    IsConnectedMap k T.bottom := by
  have hcl (i : ι) : IsClosedEmbedding (T.handle i) :=
    (T.handle i).continuous.isClosedEmbedding (T.handle_injective i)
  have hcollar : IsClosedEmbedding T.collar :=
    T.collar.continuous.isClosedEmbedding T.collar_injective
  have hle (p : handleDisc k × handleDisc k) : ‖p.1.1‖ ≤ 1 := mem_closedBall_zero_iff.1 p.1.2
  have hC : Continuous fun p : handleDisc k × handleDisc k => ‖p.1.1‖ :=
    continuous_norm.comp (continuous_subtype_val.comp continuous_fst)
  have mix (i : ι) (p : handleDisc k × handleDisc k) (x : M) (t : I)
      (h : T.handle i p = T.collar (x, t)) : ‖p.1.1‖ = 1 := by
    obtain ⟨-, s, hs, -⟩ := (T.handle_eq_collar i p x t).1 h
    rw [← hs]
    exact mem_sphere_zero_iff_norm.1 s.2
  have same {i j : ι} {p p' : handleDisc k × handleDisc k} (h : T.handle i p = T.handle j p') :
      i = j := by
    by_contra hij
    exact disjoint_left.1 (T.handle_disjoint hij) (mem_range_self p) ⟨p', h.symm⟩
  let core (i : ι) : Set T.total := T.handle i '' {p | ‖p.1.1‖ = 0}
  let P : Set T.total := (⋃ i, core i)ᶜ
  let Qi (i : ι) : Set T.total := T.handle i '' {p | ‖p.1.1‖ < 1}
  let Q : Set T.total := ⋃ i, Qi i
  have hP : IsOpen P :=
    (isClosed_iUnion_of_finite fun i =>
      (hcl i).isClosedMap _ (isClosed_eq hC continuous_const)).isOpen_compl
  have hQi (i : ι) : IsOpen (Qi i) := by
    have e : Qi i = (range T.collar ∪ (⋃ j : {j // j ≠ i}, range (T.handle j.1)) ∪
        T.handle i '' {p | ‖p.1.1‖ = 1})ᶜ := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩ ((⟨⟨x, t⟩, h⟩ | h) | ⟨p', hp', h⟩)
        · exact hp.ne (mix i p x t h.symm)
        · obtain ⟨⟨j, hj⟩, p', h⟩ := mem_iUnion.1 h
          exact hj (same h)
        · rw [(hcl i).injective h] at hp'
          exact hp.ne hp'
      · intro hy
        have hc : y ∈ range T.collar ∪ ⋃ j, range (T.handle j) := T.covers ▸ mem_univ y
        rcases hc with hc | hc
        · exact absurd (Or.inl (Or.inl hc)) hy
        obtain ⟨j, p, rfl⟩ := mem_iUnion.1 hc
        by_cases hj : j = i
        · subst hj
          rcases (hle p).lt_or_eq with h | h
          · exact ⟨p, h, rfl⟩
          · exact absurd (Or.inr ⟨p, h, rfl⟩) hy
        · exact (hy (Or.inl (Or.inr (mem_iUnion.2 ⟨(⟨j, hj⟩ : {j // j ≠ i}), ⟨p, rfl⟩⟩)))).elim
    rw [e]
    have h₁ : IsClosed (range T.collar) := hcollar.isClosed_range
    have h₂ : IsClosed (⋃ j : {j // j ≠ i}, range (T.handle j.1)) :=
      isClosed_iUnion_of_finite fun j => (hcl j.1).isClosed_range
    have h₃ : IsClosed (T.handle i '' {p | ‖p.1.1‖ = 1}) :=
      (hcl i).isClosedMap _ (isClosed_eq hC continuous_const)
    exact ((h₁.union h₂).union h₃).isOpen_compl
  have hQ : IsOpen Q := isOpen_iUnion hQi
  have hPQ : P ∪ Q = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases hy : y ∈ P
    · exact Or.inl hy
    obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 (not_not.1 hy)
    exact Or.inr (mem_iUnion.2 ⟨i, p, show ‖p.1.1‖ < 1 by rw [show ‖p.1.1‖ = 0 from hp]; norm_num,
      rfl⟩)
  have memP (i : ι) (p : handleDisc k × handleDisc k) : T.handle i p ∈ P ↔ p.1.1 ≠ 0 := by
    constructor
    · intro h h0
      exact h (mem_iUnion.2 ⟨i, p, show ‖p.1.1‖ = 0 by rw [h0, norm_zero], rfl⟩)
    · intro h0 h
      obtain ⟨j, p', hp', e⟩ := mem_iUnion.1 h
      obtain rfl := same e
      rw [(hcl j).injective e] at hp'
      exact h0 (norm_eq_zero.1 hp')
  have collarP (a : M × I) : T.collar a ∈ P := by
    intro h
    obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 h
    have h1 := mix i p a.1 a.2 e
    rw [show ‖p.1.1‖ = 0 from hp] at h1
    exact zero_ne_one h1
  have hincl : IsConnectedMap k (⟨Subtype.val, continuous_subtype_val⟩ : C(P, T.total)) := by
    refine isConnectedMap_val_of_union hP hQ hPQ k fun r hr α => ?_
    have bd (z : HandleSphere r) : (α.disc (sphereToBall z)).1 = (α.sphere z).1 :=
      congrArg Subtype.val (α.disc_sphere z)
    have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin r)) 1) :=
      isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
    let c₀ : closedBall (0 : EuclideanSpace ℝ (Fin r)) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 (α.disc c₀).2
    have hd (x) : (α.disc x).1 ∈ Qi i := by
      have h := (isPreconnected_range (continuous_subtype_val.comp α.disc.continuous)
        ).subset_left_of_subset_union (hQi i) (isOpen_iUnion fun j : {j // j ≠ i} => hQi j.1)
        (disjoint_left.2 fun y hy hy' => by
          obtain ⟨⟨j, hj⟩, p', -, e'⟩ := mem_iUnion.1 hy'
          obtain ⟨p, -, e⟩ := hy
          exact hj (same (e'.trans e.symm)))
        (by
          rintro _ ⟨x, rfl⟩
          obtain ⟨j, hj⟩ := mem_iUnion.1 (α.disc x).2
          by_cases h : j = i
          · exact Or.inl (h ▸ hj)
          · exact Or.inr (mem_iUnion.2 ⟨⟨j, h⟩, hj⟩))
        ⟨_, mem_range_self c₀, hi⟩
      exact h (mem_range_self x)
    let m : openUnitBall (k + 1) × handleDisc k → T.total := fun p =>
      T.handle i (⟨p.1.1, ball_subset_closedBall p.1.2⟩, p.2)
    have hm : IsEmbedding m :=
      (hcl i).isEmbedding.comp
        ((IsEmbedding.inclusion ball_subset_closedBall).prodMap IsEmbedding.id)
    have hmr : range m = Qi i := by
      ext y
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨(⟨p.1.1, ball_subset_closedBall p.1.2⟩, p.2), mem_ball_zero_iff.1 p.1.2, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(⟨p.1.1, mem_ball_zero_iff.2 hp⟩, p.2), rfl⟩
    let e : openUnitBall (k + 1) × handleDisc k ≃ₜ Qi i :=
      hm.toHomeomorph.trans (Homeomorph.setCongr hmr)
    have he (y : Qi i) : m (e.symm y) = y.1 := congrArg Subtype.val (e.apply_symm_apply y)
    have hsQ (z : HandleSphere r) : (α.sphere z).1 ∈ Qi i := bd z ▸ hd _
    let d' : C(closedBall (0 : EuclideanSpace ℝ (Fin r)) 1, openUnitBall (k + 1) × handleDisc k) :=
      ⟨fun x => e.symm ⟨_, hd x⟩, e.symm.continuous.comp
        ((continuous_subtype_val.comp α.disc.continuous).subtype_mk _)⟩
    let s' : C(HandleSphere r, openUnitBall (k + 1) × handleDisc k) :=
      ⟨fun z => e.symm ⟨_, hsQ z⟩, e.symm.continuous.comp
        ((continuous_subtype_val.comp α.sphere.continuous).subtype_mk _)⟩
    have hs0 (z : HandleSphere r) : (s' z).1.1 ≠ 0 := by
      intro h0
      have h : T.handle i (⟨(s' z).1.1, ball_subset_closedBall (s' z).1.2⟩, (s' z).2) ∈ P := by
        change m (e.symm ⟨_, hsQ z⟩) ∈ P
        rw [he]
        exact (α.sphere z).2.1
      exact (memP _ _).1 h h0
    let τ₀ : C(HandleSphere r, {x : openUnitBall (k + 1) // x.1 ≠ 0} × handleDisc k) :=
      ⟨fun z => (⟨(s' z).1, hs0 z⟩, (s' z).2),
        ((continuous_fst.comp s'.continuous).subtype_mk _).prodMk
          (continuous_snd.comp s'.continuous)⟩
    have c := isConnectedMap_prodMap (isConnectedMap_puncturedBall (q := k + 1) (r := r) (by omega))
      (isConnectedMap_homeomorph (Homeomorph.refl (handleDisc k)) r)
    obtain ⟨h, hb, ⟨H⟩⟩ := c r le_rfl ⟨τ₀, d', fun z =>
      congrArg e.symm (Subtype.ext (bd z))⟩
    have mQ (p : openUnitBall (k + 1) × handleDisc k) : m p ∈ Q :=
      mem_iUnion.2 ⟨i, hmr ▸ mem_range_self p⟩
    have mP (p : {x : openUnitBall (k + 1) // x.1 ≠ 0} × handleDisc k) : m (p.1.1, p.2) ∈ P :=
      (memP _ _).2 p.1.2
    let h' : C(closedBall (0 : EuclideanSpace ℝ (Fin r)) 1, (P ∩ Q : Set T.total)) :=
      ⟨fun x => ⟨m ((h x).1.1, (h x).2), mP _, mQ _⟩,
        (hm.continuous.comp ((continuous_subtype_val.comp (continuous_fst.comp h.continuous)).prodMk
          (continuous_snd.comp h.continuous))).subtype_mk _⟩
    have hb' (z : HandleSphere r) : h' (sphereToBall z) = α.sphere z := by
      refine Subtype.ext ?_
      change m ((h (sphereToBall z)).1.1, (h (sphereToBall z)).2) = (α.sphere z).1
      rw [hb z]
      exact he _
    refine ⟨h', hb', ⟨⟨⟨⟨fun w => ⟨m (H w), mQ _⟩,
      (hm.continuous.comp H.continuous).subtype_mk _⟩, fun x => Subtype.ext ?_,
      fun x => Subtype.ext ?_⟩, fun t x hx => Subtype.ext ?_⟩⟩⟩
    · exact congrArg m (H.apply_zero x)
    · change m (H (1, x)) = (α.disc x).1
      rw [H.apply_one]
      exact he _
    · exact congrArg m (H.eq_fst t hx)
  let Hd (i : ι) := T.handle i ⁻¹' P
  let q : (M × I) ⊕ (Σ i, Hd i) → P :=
    Sum.elim (fun a => ⟨T.collar a, collarP a⟩) fun p => ⟨T.handle p.1 p.2.1, p.2.2⟩
  have hqc : Continuous q :=
    (T.collar.continuous.subtype_mk _).sumElim
      (continuous_sigma fun i => ((T.handle i).continuous.comp continuous_subtype_val).subtype_mk _)
  have hqcl : IsClosedMap q := by
    refine IsClosedMap.sumElim (fun s hs => ?_) (fun s hs => ?_)
    · have e : (fun a => (⟨T.collar a, collarP a⟩ : P)) '' s = Subtype.val ⁻¹' (T.collar '' s) := by
        ext y
        exact ⟨fun ⟨a, ha, h⟩ => ⟨a, ha, congrArg Subtype.val h⟩,
          fun ⟨a, ha, h⟩ => ⟨a, ha, Subtype.ext h⟩⟩
      rw [e]
      exact (hcollar.isClosedMap s hs).preimage continuous_subtype_val
    · have e : (fun p : Σ i, Hd i => (⟨T.handle p.1 p.2.1, p.2.2⟩ : P)) '' s =
          ⋃ i, (P.restrictPreimage (T.handle i)) ''
            ((fun p : Hd i => (⟨i, p⟩ : Σ i, Hd i)) ⁻¹' s) := by
        ext y
        constructor
        · rintro ⟨⟨i, p⟩, hp, rfl⟩
          exact mem_iUnion.2 ⟨i, p, hp, rfl⟩
        · intro hy
          obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 hy
          exact ⟨⟨i, p⟩, hp, rfl⟩
      rw [e]
      exact isClosed_iUnion_of_finite fun i =>
        (hcl i).isClosedMap.restrictPreimage P _
          (hs.preimage continuous_sigmaMk)
  have hqs : Surjective q := by
    rintro ⟨y, hy⟩
    have hc : y ∈ range T.collar ∪ ⋃ j, range (T.handle j) := T.covers ▸ mem_univ y
    rcases hc with ⟨a, rfl⟩ | hc
    · exact ⟨.inl a, rfl⟩
    obtain ⟨i, p, rfl⟩ := mem_iUnion.1 hc
    exact ⟨.inr ⟨i, p, hy⟩, rfl⟩
  let qc : C((M × I) ⊕ (Σ i, Hd i), P) := ⟨q, hqc⟩
  have hq : IsQuotientMap qc := hqcl.isQuotientMap hqc hqs
  have ne (i : ι) (p : Hd i) : p.1.1.1 ≠ 0 := (memP i p.1).1 p.2
  have sph (i : ι) (p : Hd i) : ‖p.1.1.1‖⁻¹ • p.1.1.1 ∈
      sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (ne i p))]
  let n (i : ι) (p : Hd i) : HandleSphere (k + 1) := ⟨_, sph i p⟩
  have hn (i : ι) : Continuous (n i) := by
    have h : Continuous fun p : Hd i => p.1.1.1 :=
      continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
    exact ((h.norm.inv₀ fun p => norm_ne_zero_iff.2 (ne i p)).smul h).subtype_mk _
  let base (i : ι) (p : Hd i) : M := g i (n i p, p.1.2.1)
  have hbase (i : ι) : Continuous (base i) :=
    (g i).continuous.comp ((hn i).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)))
  let R : (M × I) ⊕ (Σ i, Hd i) → M := Sum.elim Prod.fst fun p => base p.1 p.2
  have hR : Continuous R := continuous_fst.sumElim (continuous_sigma hbase)
  have seg (s : I) (i : ι) (p : Hd i) (hs : ¬(s : ℝ) ≤ 1 / 2) :
      (2 - 2 * (s : ℝ)) • (n i p).1 + (2 * (s : ℝ) - 1) • p.1.1.1 ∈
          closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ∧
        (2 - 2 * (s : ℝ)) • (n i p).1 + (2 * (s : ℝ) - 1) • p.1.1.1 ≠ 0 := by
    have h0 : 0 < ‖p.1.1.1‖ := norm_pos_iff.2 (ne i p)
    have h1 : ‖p.1.1.1‖ ≤ 1 := hle p.1
    have a0 : 0 ≤ 2 - 2 * (s : ℝ) := by linarith [s.2.2]
    have a1 : 0 ≤ 2 * (s : ℝ) - 1 := by linarith [not_le.1 hs]
    have e : (2 - 2 * (s : ℝ)) • (n i p).1 + (2 * (s : ℝ) - 1) • p.1.1.1 =
        ((2 - 2 * (s : ℝ)) * ‖p.1.1.1‖⁻¹ + (2 * (s : ℝ) - 1)) • p.1.1.1 := by
      change (2 - 2 * (s : ℝ)) • (‖p.1.1.1‖⁻¹ • p.1.1.1) + _ = _
      rw [smul_smul, add_smul]
    have c0 : 0 < (2 - 2 * (s : ℝ)) * ‖p.1.1.1‖⁻¹ + (2 * (s : ℝ) - 1) :=
      add_pos_of_nonneg_of_pos (mul_nonneg a0 (inv_nonneg.2 h0.le)) (by linarith [not_le.1 hs])
    have c1 : ((2 - 2 * (s : ℝ)) * ‖p.1.1.1‖⁻¹ + (2 * (s : ℝ) - 1)) * ‖p.1.1.1‖ ≤ 1 := by
      rw [add_mul, mul_assoc, inv_mul_cancel₀ h0.ne', mul_one]
      nlinarith
    refine ⟨?_, e ▸ smul_ne_zero c0.ne' (ne i p)⟩
    rw [e, mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg c0.le]
    exact c1
  classical
  let slide (i : ι) (w : I × Hd i) : T.total :=
    if hs : (w.1 : ℝ) ≤ 1 / 2 then T.collar (base i w.2, clampI (2 * w.1))
    else T.handle i (⟨_, (seg w.1 i w.2 hs).1⟩, w.2.1.2)
  have slide_low (i : ι) (w : I × Hd i) (hs : (w.1 : ℝ) ≤ 1 / 2) :
      slide i w = T.collar (base i w.2, clampI (2 * w.1)) := dite_eq_left hs
  have slide_high (i : ι) (w : I × Hd i) (hs : ¬(w.1 : ℝ) ≤ 1 / 2) :
      slide i w = T.handle i (⟨_, (seg w.1 i w.2 hs).1⟩, w.2.1.2) := dite_eq_right hs
  have slideP (i : ι) (w : I × Hd i) : slide i w ∈ P := by
    by_cases hs : (w.1 : ℝ) ≤ 1 / 2
    · rw [slide_low i w hs]
      exact collarP _
    · rw [slide_high i w hs]
      exact (memP _ _).2 (seg w.1 i w.2 hs).2
  have slidec (i : ι) : Continuous (slide i) := by
    have hs : Continuous fun w : I × Hd i => (w.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    let C₁ : Set (I × Hd i) := {w | (w.1 : ℝ) ≤ 1 / 2}
    let C₂ : Set (I × Hd i) := {w | 1 / 2 ≤ (w.1 : ℝ)}
    have hC₁ : IsClosed C₁ := isClosed_le hs continuous_const
    have hC₂ : IsClosed C₂ := isClosed_le continuous_const hs
    have c₁ : ContinuousOn (slide i) C₁ :=
      (T.collar.continuous.comp (((hbase i).comp continuous_snd).prodMk
        (clampI.continuous.comp (continuous_const.mul hs)))).continuousOn.congr
          fun w hw => slide_low i w hw
    have c₂ : ContinuousOn (slide i) C₂ := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hs' : Continuous fun w : C₂ => (w.1.1 : ℝ) := hs.comp continuous_subtype_val
      have hp : Continuous fun w : C₂ => w.1.2.1.1.1 :=
        continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp
          (continuous_snd.comp continuous_subtype_val)))
      have hnv : Continuous fun w : C₂ => (n i w.1.2).1 :=
        continuous_subtype_val.comp ((hn i).comp (continuous_snd.comp continuous_subtype_val))
      have mem (w : C₂) : (2 - 2 * (w.1.1 : ℝ)) • (n i w.1.2).1 +
          (2 * (w.1.1 : ℝ) - 1) • w.1.2.1.1.1 ∈
            closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := by
        by_cases h : (w.1.1 : ℝ) ≤ 1 / 2
        · have e : (w.1.1 : ℝ) = 1 / 2 := le_antisymm h w.2
          rw [e]
          norm_num
        · exact (seg _ i _ h).1
      have c : Continuous fun w : C₂ => T.handle i (⟨_, mem w⟩, w.1.2.1.2) :=
        (T.handle i).continuous.comp ((Continuous.subtype_mk
          (((continuous_const.sub (continuous_const.mul hs')).smul hnv).add
            (((continuous_const.mul hs').sub continuous_const).smul hp)) _).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp
            (continuous_snd.comp continuous_subtype_val))))
      refine c.congr fun w => ?_
      change _ = slide i w.1
      by_cases h : (w.1.1 : ℝ) ≤ 1 / 2
      · have e : (w.1.1 : ℝ) = 1 / 2 := le_antisymm h w.2
        rw [slide_low i w.1 h]
        refine (T.handle_eq_collar _ _ _ _).2 ⟨clampI_one (by rw [e]; norm_num), n i w.1.2, ?_, rfl⟩
        change (n i w.1.2).1 = (2 - 2 * (w.1.1 : ℝ)) • (n i w.1.2).1 +
          (2 * (w.1.1 : ℝ) - 1) • w.1.2.1.1.1
        rw [e]
        norm_num
      · rw [slide_high i w.1 h]
    have hu : C₁ ∪ C₂ = univ := eq_univ_of_forall fun w => le_total (w.1 : ℝ) (1 / 2)
    rw [← continuousOn_univ, ← hu]
    exact (continuousOn_union_iff_of_isClosed hC₁ hC₂).2 ⟨c₁, c₂⟩
  let K : I × ((M × I) ⊕ (Σ i, Hd i)) → P := fun w =>
    Sum.elim (fun a => ⟨T.collar (a.1, clampI (min 1 (2 * w.1)) * a.2), collarP _⟩)
      (fun p => ⟨slide p.1 (w.1, p.2), slideP _ _⟩) w.2
  have hK : Continuous K := by
    let e : I × ((M × I) ⊕ (Σ i, Hd i)) ≃ₜ (I × (M × I)) ⊕ (Σ i, Hd i × I) :=
      Homeomorph.prodSumDistrib.trans ((Homeomorph.refl _).sumCongr
        ((Homeomorph.prodComm _ _).trans Homeomorph.sigmaProdDistrib))
    let G : (I × (M × I)) ⊕ (Σ i, Hd i × I) → P :=
      Sum.elim (fun w => ⟨T.collar (w.2.1, clampI (min 1 (2 * w.1)) * w.2.2), collarP _⟩)
        fun p => ⟨slide p.1 (p.2.2, p.2.1), slideP _ _⟩
    have h₁ : Continuous fun w : I × (M × I) => clampI (min 1 (2 * (w.1 : ℝ))) :=
      clampI.continuous.comp (continuous_const.min (continuous_const.mul
        (continuous_subtype_val.comp continuous_fst)))
    have hG : Continuous G := by
      refine Continuous.sumElim (Continuous.subtype_mk (T.collar.continuous.comp
        ((continuous_fst.comp continuous_snd).prodMk
          (h₁.mul (continuous_snd.comp continuous_snd)))) _) (continuous_sigma fun i => ?_)
      exact ((slidec i).comp (continuous_snd.prodMk continuous_fst)).subtype_mk _
    refine (hG.comp e.continuous).congr fun w => ?_
    obtain ⟨s, a | ⟨i, p⟩⟩ := w <;> rfl
  have key (a b : (M × I) ⊕ (Σ i, Hd i)) (h : q a = q b) :
      R a = R b ∧ ∀ s, K (s, a) = K (s, b) := by
    have mixed (a : M × I) (i : ι) (p : Hd i) (h : T.handle i p.1 = T.collar a) :
        a.1 = base i p ∧ ∀ s, K (s, .inl a) = K (s, .inr ⟨i, p⟩) := by
      obtain ⟨ht, z, hz, hx⟩ := (T.handle_eq_collar i p.1 a.1 a.2).1 h
      have h1 : ‖p.1.1.1‖ = 1 := by
        rw [← hz]
        exact mem_sphere_zero_iff_norm.1 z.2
      have ez : n i p = z := by
        refine Subtype.ext ?_
        change ‖p.1.1.1‖⁻¹ • p.1.1.1 = z.1
        rw [h1, inv_one, one_smul, hz]
      have eb : a.1 = base i p := by
        change a.1 = g i (n i p, p.1.2.1)
        rw [ez]
        exact hx
      refine ⟨eb, fun s => Subtype.ext ?_⟩
      change T.collar (a.1, clampI (min 1 (2 * s)) * a.2) = slide i (s, p)
      rw [ht, mul_one]
      by_cases hs : (s : ℝ) ≤ 1 / 2
      · rw [slide_low i (s, p) hs, min_eq_right (by linarith), eb]
      · rw [slide_high i (s, p) hs,
          clampI_one (min_eq_left (by linarith [not_le.1 hs])), ← ht]
        refine h.symm.trans (congrArg (T.handle i) (Prod.ext (Subtype.ext ?_) rfl))
        change p.1.1.1 = (2 - 2 * (s : ℝ)) • (n i p).1 + (2 * (s : ℝ) - 1) • p.1.1.1
        rw [ez, hz, ← add_smul, show 2 - 2 * (s : ℝ) + (2 * s - 1) = 1 by ring, one_smul]
    have h' := congrArg Subtype.val h
    rcases a with a | ⟨i, p⟩ <;> rcases b with b | ⟨j, p'⟩
    · obtain rfl := T.collar_injective h'
      exact ⟨rfl, fun _ => rfl⟩
    · exact mixed a j p' h'.symm
    · exact ⟨(mixed b i p h').1.symm, fun s => ((mixed b i p h').2 s).symm⟩
    · change T.handle i p.1 = T.handle j p'.1 at h'
      obtain rfl := same h'
      obtain rfl : p = p' := Subtype.ext ((hcl i).injective h')
      exact ⟨rfl, fun _ => rfl⟩
  let j : C(M, P) := ⟨fun x => ⟨T.collar (x, 0), collarP _⟩,
    (T.collar.continuous.comp (continuous_id.prodMk continuous_const)).subtype_mk _⟩
  have hfac : FactorsThrough (⟨R, hR⟩ : C((M × I) ⊕ (Σ i, Hd i), M)) qc := fun a b h =>
    (key a b h).1
  let r : C(P, M) := hq.lift ⟨R, hR⟩ hfac
  have hr (a) : r (q a) = R a := DFunLike.congr_fun (hq.lift_comp ⟨R, hR⟩ hfac) a
  let L : I × P → P := fun w => K (w.1, surjInv hqs w.2)
  have hL (s a) : L (s, q a) = K (s, a) := (key _ _ (surjInv_eq hqs (q a))).2 s
  have hLc : Continuous L := by
    refine hq.continuous_lift_prod_right ?_
    exact hK.congr fun w => (hL w.1 w.2).symm
  have hj : IsConnectedMap k j := by
    refine isConnectedMap_of_retraction j r (fun x => hr (.inl (x, 0)))
      { toFun := L
        continuous_toFun := hLc
        map_zero_left := fun y => ?_
        map_one_left := fun y => ?_
        prop' := fun s y hy => ?_ } k
    · obtain ⟨a, rfl⟩ := hqs y
      change L (0, q a) = j (r (q a))
      rw [hL, hr]
      refine Subtype.ext ?_
      rcases a with a | ⟨i, p⟩
      · change T.collar (a.1, clampI (min 1 (2 * ((0 : I) : ℝ))) * a.2) = T.collar (a.1, 0)
        rw [clampI_zero (by norm_num), zero_mul]
      · change slide i (0, p) = T.collar (base i p, 0)
        rw [slide_low i (0, p) (by norm_num), clampI_zero (by norm_num)]
    · obtain ⟨a, rfl⟩ := hqs y
      change L (1, q a) = q a
      rw [hL]
      refine Subtype.ext ?_
      rcases a with a | ⟨i, p⟩
      · change T.collar (a.1, clampI (min 1 (2 * ((1 : I) : ℝ))) * a.2) = T.collar a
        rw [clampI_one (by norm_num), one_mul]
      · change slide i (1, p) = T.handle i p.1
        rw [slide_high i (1, p) (by norm_num)]
        refine congrArg (T.handle i) (Prod.ext (Subtype.ext ?_) rfl)
        change (2 - 2 * ((1 : I) : ℝ)) • (n i p).1 + (2 * ((1 : I) : ℝ) - 1) • p.1.1.1 = p.1.1.1
        rw [Set.Icc.coe_one, mul_one, sub_self, zero_smul, zero_add,
          show (2 : ℝ) - 1 = 1 by norm_num, one_smul]
    · obtain ⟨x, rfl⟩ := hy
      change L (s, q (.inl (x, 0))) = j (r (q (.inl (x, 0))))
      rw [hL, hr]
      refine Subtype.ext ?_
      change T.collar (x, clampI (min 1 (2 * (s : ℝ))) * 0) = T.collar (x, 0)
      rw [mul_zero]
  have e : T.bottom = (⟨Subtype.val, continuous_subtype_val⟩ : C(P, T.total)).comp j := rfl
  rw [e]
  exact isConnectedMap_comp hj hincl

end Bottom

section Span

variable {d k : ℕ} {Y : Type v} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y} {ι : Type} [Finite ι]

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

theorem isConnectedMap_handleTrace_of_span (hk : 2 ≤ k)
    (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    (P : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z) (hP : IsConnectedMap k P.map)
    (f : ι → FramedTube U P.map k)
    (hs : surgeryKernel w U P.map k =
      Submodule.span (OrientedGroupRing w)ᵐᵒᵖ (range (coreClass f)))
    (T : HandleTrace.{u} P.map ξ (baseTube f)) : IsConnectedMap (k + 1) T.map := by
  have e₀ : T.map.comp T.bottom = P.map := ContinuousMap.ext T.map_collar
  have hb := T.isConnectedMap_bottom
  have push {r : ℕ} (γ : SphereDatum (T.map.comp T.bottom) r) (t : γ.IsTrivial) :
      (γ.push T.bottom T.map rfl).IsTrivial := by
    obtain ⟨h, hh, H⟩ := t
    exact ⟨T.bottom.comp h, fun x => congrArg T.bottom (hh x), H⟩
  have low : IsConnectedMap k T.map := by
    intro r hr β
    obtain ⟨γ, hγ⟩ := exists_homotopic_push_of_pred (j := T.bottom)
      (fun p hp => hb p (le_trans hp (le_trans (Nat.sub_le _ _) hr))) β
    have c : IsConnectedMap k (T.map.comp T.bottom) := by
      rw [e₀]
      exact hP
    exact SphereDatum.IsTrivial.of_homotopic hγ (push γ (c r hr γ))
  intro r hr β
  rcases hr.lt_or_eq with hr | rfl
  · exact low r (by omega) β
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨γ, hγ⟩ := exists_homotopic_push_of_pred (j := T.bottom) (q := m + 1 + 1)
    (fun p hp => hb p hp) β
  refine SphereDatum.IsTrivial.of_homotopic hγ ?_
  have hcov : IsCoveringMap U.proj := U.isQuotientCoveringMap.isCoveringMap
  have bd (x : HandleSphere (m + 1 + 1)) : γ.disc (sphereToBall x) = P.map (γ.sphere x) :=
    (γ.disc_sphere x).trans (DFunLike.congr_fun e₀ _)
  have ball (n : ℕ) : LocallyPathConnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (convex_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1).locallyPathConnectedSpace
  have ballc (n : ℕ) : ContractibleSpace (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  let st : C(HandleSphere (m + 1 + 1), closedBall (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1) :=
    ⟨sphereToBall, continuous_subtype_val.subtype_mk _⟩
  let c₀ : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1 :=
    ⟨0, mem_closedBall_self zero_le_one⟩
  obtain ⟨u₀, hu₀⟩ := U.isQuotientCoveringMap.surjective (γ.disc c₀)
  obtain ⟨δ, ⟨-, hδ⟩, -⟩ := hcov.existsUnique_continuousMap_lifts γ.disc c₀ u₀ hu₀
  have hδ' (x) : U.proj (δ x) = γ.disc x := congrFun hδ x
  let s₁ : C(HandleSphere (m + 1 + 1), Cover U P.map) :=
    ⟨fun x => ⟨(γ.sphere x, δ (sphereToBall x)), (bd x).symm.trans (hδ' _).symm⟩,
      (γ.sphere.continuous.prodMk (δ.continuous.comp st.continuous)).subtype_mk _⟩
  have hx : (sphereImage s₁ : Homology ℤ (Cover U P.map) (m + 1)) ∈
      surgeryKernel w U P.map (m + 1) := by
    change Homology.map ℤ (Cover.map U P.map) (m + 1) (sphereImage s₁) = 0
    rw [map_sphereImage]
    exact sphereImage_comp_eq_zero (by omega) st δ
  have mapT (a : Cover U P.map) : T.map (T.bottom a.1.1) = U.proj a.1.2 :=
    (DFunLike.congr_fun e₀ a.1.1).trans a.2
  let J : C(Cover U P.map, Cover U T.map) :=
    ⟨fun a => ⟨(T.bottom a.1.1, a.1.2), mapT a⟩,
      ((T.bottom.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)).subtype_mk _⟩
  have : PreconnectedSpace (HandleSphere (m + 1 + 1)) :=
    isPreconnected_iff_preconnectedSpace.1 (isPathConnected_sphere
      (by
        rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
        exact_mod_cast (by omega : 1 < m + 1 + 1)) 0 zero_le_one).isConnected.isPreconnected
  have core (i : ι) : Homology.map ℤ J (m + 1) (coreClass f i) = 0 := by
    change Homology.map ℤ J (m + 1) (sphereImage ((f i).comp (coreSphere (m + 1)))) = 0
    rw [map_sphereImage]
    have mem (x : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1) :
        x.1 ∈ handleDisc (m + 1) := x.2
    let d₀ : C(closedBall (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1, T.total) :=
      (T.handle i).comp ⟨fun x => (⟨x.1, mem x⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
        (continuous_subtype_val.subtype_mk _).prodMk continuous_const⟩
    let g₀ : C(HandleSphere (m + 1 + 1), P.manifold) :=
      (baseTube f i).comp (coreSphere (m + 1))
    obtain ⟨D, -, hD⟩ := exists_disc_homotopy d₀
      ⟨fun v => T.collar (g₀ v.2, unitInterval.symm v.1), T.collar.continuous.comp
        ((g₀.continuous.comp continuous_snd).prodMk
          (unitInterval.continuous_symm.comp continuous_fst))⟩ fun x => by
        change T.collar (g₀ x, unitInterval.symm 0) = d₀ (sphereToBall x)
        rw [unitInterval.symm_zero]
        exact ((T.handle_eq_collar i (⟨x.1, sphere_subset_closedBall x.2⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩) (g₀ x) 1).2 ⟨rfl, x, rfl, rfl⟩).symm
    let d₁ : C(closedBall (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1, T.total) :=
      D.comp ⟨fun x => (1, x), by fun_prop⟩
    have hd₁ (x : HandleSphere (m + 1 + 1)) : d₁ (sphereToBall x) = T.bottom (g₀ x) := by
      change D (1, sphereToBall x) = _
      rw [hD]
      change T.collar (g₀ x, unitInterval.symm 1) = _
      rw [unitInterval.symm_one]
      rfl
    obtain ⟨x₀⟩ : Nonempty (HandleSphere (m + 1 + 1)) := ⟨basePoint (m + 1)⟩
    let a₀ := J (f i (coreSphere (m + 1) x₀))
    have ha₀ : U.proj a₀.1.2 = (T.map.comp d₁) (sphereToBall x₀) := by
      change _ = T.map (d₁ (sphereToBall x₀))
      rw [hd₁]
      exact (mapT (f i (coreSphere (m + 1) x₀))).symm
    obtain ⟨ε, ⟨hε0, hε⟩, -⟩ :=
      hcov.existsUnique_continuousMap_lifts (T.map.comp d₁) (sphereToBall x₀) a₀.1.2 ha₀
    have hε' (x) : U.proj (ε x) = T.map (d₁ x) := congrFun hε x
    have same : (fun x => ε (sphereToBall x)) = fun x => (J (f i (coreSphere (m + 1) x))).1.2 := by
      refine hcov.eq_of_comp_eq (ε.continuous.comp st.continuous)
        (continuous_snd.comp (continuous_subtype_val.comp
          (J.continuous.comp ((f i).continuous.comp (coreSphere (m + 1)).continuous))))
        (funext fun x => ?_) x₀ hε0
      change U.proj (ε (sphereToBall x)) = U.proj (J (f i (coreSphere (m + 1) x))).1.2
      rw [hε', hd₁]
      exact mapT (f i (coreSphere (m + 1) x))
    let E : C(closedBall (0 : EuclideanSpace ℝ (Fin (m + 1 + 1))) 1, Cover U T.map) :=
      ⟨fun x => ⟨(d₁ x, ε x), (hε' x).symm⟩,
        (d₁.continuous.prodMk ε.continuous).subtype_mk _⟩
    have eE : J.comp ((f i).comp (coreSphere (m + 1))) = E.comp st := by
      refine ContinuousMap.ext fun x => Subtype.ext (Prod.ext ?_ ?_)
      · exact (hd₁ x).symm
      · exact (congrFun same x).symm
    rw [eE]
    exact sphereImage_comp_eq_zero (by omega) st E
  have hJx : Homology.map ℤ J (m + 1) (sphereImage s₁) = 0 := by
    rw [hs] at hx
    let Jl : Homology ℤ (Cover U P.map) (m + 1) →ₗ[(OrientedGroupRing w)ᵐᵒᵖ]
        Homology ℤ (Cover U T.map) (m + 1) :=
      { toFun := Homology.map ℤ J (m + 1)
        map_add' := fun x y => map_add (Homology.map ℤ J (m + 1)) x y
        map_smul' := fun a x => by
          have h := map_op_smul_of_equivariant J (fun _ _ => rfl) a.unop x
          exact h }
    have le : Submodule.span (OrientedGroupRing w)ᵐᵒᵖ (range (coreClass f)) ≤ LinearMap.ker Jl :=
      Submodule.span_le.2 (range_subset_iff.2 fun i => LinearMap.mem_ker.2 (core i))
    exact LinearMap.mem_ker.1 (le hx)
  have surj : Surjective (Homology.map ℤ (Cover.map U T.map) (m + 1 + 1)) := by
    intro y
    obtain ⟨x, hx⟩ := surjective_homology_coverMap_odd (by omega) hX P (m + 1 + 1) (m + 1)
      (by omega) y
    have e : (Cover.map U T.map).comp J = Cover.map U P.map := rfl
    refine ⟨Homology.map ℤ J (m + 1 + 1) x, ?_⟩
    rw [← hx, ← e, Homology.map_comp]
    rfl
  have : Small.{0} Y := by
    obtain ⟨N, V, -, i, r, hr⟩ := isEuclideanNeighborhoodRetract_of_finite_cwComplex Y
    refine small_of_injective (f := fun y => (i y).1) fun a b h => ?_
    have h' : i a = i b := Subtype.ext h
    rw [← hr a, ← hr b, h']
  have : Small.{0} T.total.carrier := by
    obtain ⟨e, he⟩ := TopologicalSpace.exists_isInducing_l_infty T.total.carrier
    exact small_of_injective he.injective
  let s₂ := J.comp s₁
  obtain ⟨x₀⟩ : Nonempty (HandleSphere (m + 1 + 1)) := ⟨basePoint (m + 1)⟩
  let a₁ : C(HandleSphere (m + 1 + 1), Cover U T.map) := ContinuousMap.const _ (s₂ x₀)
  let β₀ : SphereDatum T.map (m + 1 + 1) :=
    { sphere := ContinuousMap.const _ (s₂ x₀).1.1
      disc := ContinuousMap.const _ (T.map (s₂ x₀).1.1)
      disc_sphere := fun _ => rfl }
  have eq : (sphereImage a₁ : Homology ℤ (Cover U T.map) (m + 1)) = sphereImage s₂ := by
    rw [show a₁ = ContinuousMap.const _ (s₂ x₀) from rfl, sphereImage_const (by omega)]
    exact hJx.symm.trans (map_sphereImage J s₁)
  have h := sphereDatum_homotopic_of_surjective U T.map (j := m) (by omega) low surj a₁ s₂ eq β₀
    (γ.push T.bottom T.map rfl) (fun _ => rfl) fun _ => rfl
  refine SphereDatum.IsTrivial.of_homotopic h
    ⟨ContinuousMap.const _ (s₂ x₀).1.1, fun _ => rfl, ?_⟩
  exact ContinuousMap.HomotopicRel.refl _

end Span

end Novikov.WallSurgery.Odd
