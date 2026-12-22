module

public import Novikov.StableHomeomorphism.Torus
public import Novikov.StableHomeomorphism.PuncturedTorus
public import Novikov.StableHomeomorphism.Cap.Holes
public import Novikov.StableHomeomorphism.Cap.Merge
public import Novikov.StableHomeomorphism.Cap.Filling
public import Novikov.StableHomeomorphism.Cap.Diffeomorphism
public import Novikov.HomotopySphere.Finite

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Novikov

namespace Cap

open SmoothCobordism (closedModel IsSmoothOpenEmbedding openUnitBall)
open HomotopySphere

variable {m : ℕ}

theorem exists_disjoint_positiveDiscs [NeZero m] (M : OrientedHomotopySphere.{0} m) :
    ∃ (a b : openUnitBall m → M.space)
      (ha : IsSmoothOpenEmbedding (𝓡 m) (closedModel m) a)
      (hb : IsSmoothOpenEmbedding (𝓡 m) (closedModel m) b),
      IsPositiveDisc ha ∧ IsPositiveDisc hb ∧ Disjoint (range a) (range b) := by
  have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have : PathConnectedSpace M.space := M.pathConnectedSpace hm
  obtain ⟨p⟩ : Nonempty M.space := PathConnectedSpace.nonempty
  obtain ⟨d, hd, -, -, -⟩ := exists_positiveDisc M p isOpen_univ (mem_univ _)
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) := by
    have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
    exact (WithLp.equiv 2 (Fin m → ℝ)).nontrivial
  obtain ⟨v, hv⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin m))
  have hz : (2 * ‖v‖)⁻¹ • v ∈ openUnitBall m := by
    refine mem_ball_zero_iff.2 ?_
    rw [norm_smul, norm_inv, norm_mul, norm_norm, Real.norm_two, mul_inv, mul_assoc,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 hv)]
    norm_num
  have hne : d ⟨_, hz⟩ ≠ d (ballCenter m) := by
    intro h
    have h1 := congrArg Subtype.val (hd.isOpenEmbedding.injective h)
    change (2 * ‖v‖)⁻¹ • v = 0 at h1
    exact (smul_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero (norm_ne_zero_iff.2 hv))) hv) h1
  obtain ⟨U, V, hU, hV, hpU, hqV, hUV⟩ := t2_separation hne
  obtain ⟨a, ha, -, haU, pa⟩ := exists_positiveDisc M _ hU hpU
  obtain ⟨b, hb, -, hbV, pb⟩ := exists_positiveDisc M _ hV hqV
  exact ⟨a, b, ha, hb, pa, pb, hUV.mono haU hbV⟩

section

variable {P : Type} [TopologicalSpace P] [ChartedSpace (Fin (m + 1) → ℝ) P]
  [IsManifold (closedModel (m + 1)) ∞ P] [T2Space P] {ι : P → UnitAddTorus (Fin (m + 1))}
  (hι : IsOpenEmbedding ι) {f : P → Fin (m + 1) → ℝ}
  (hf : IsLocalDiffeomorph (closedModel (m + 1)) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ f)

def Signed {M : OrientedHomotopySphere.{0} m} (E : End ι M) (f : P → Fin (m + 1) → ℝ) (σ : ℝ) :
    Prop :=
  ∀ d : PositiveChart M, 0 < σ * E.jetDet f d.chart 0

omit [IsManifold (closedModel (m + 1)) ∞ P] [T2Space P] in
include hf in
theorem signed_of_one (hm : 1 ≤ m) {M : OrientedHomotopySphere.{0} m} (E : End ι M) {σ : ℝ}
    (c : PositiveChart M) (h : 0 < σ * E.jetDet f c.chart 0) : Signed E f σ := by
  intro d
  have h1 := E.jetDet_mul_jetDet_pos hf hm c d 0 0
  have h2 := mul_pos h h1
  have e : σ * E.jetDet f c.chart 0 * (E.jetDet f c.chart 0 * E.jetDet f d.chart 0) =
      (σ * E.jetDet f d.chart 0) * E.jetDet f c.chart 0 ^ 2 := by ring
  rw [e] at h2
  exact pos_of_mul_pos_left h2 (sq_nonneg _)

def lower (x : ℝ) : ℝ := -Real.exp (-x)

theorem contDiff_lower : ContDiff ℝ ∞ lower := (contDiff_id.neg.exp).neg

theorem hasDerivAt_lower (x : ℝ) : HasDerivAt lower (Real.exp (-x)) x := by
  have h := ((hasDerivAt_neg x).exp).neg
  rw [mul_neg_one, neg_neg] at h
  exact h

theorem deriv_lower_pos (x : ℝ) : 0 < deriv lower x := by
  rw [(hasDerivAt_lower x).deriv]
  exact Real.exp_pos _

theorem range_lower : range lower = Iio 0 := by
  refine Subset.antisymm (range_subset_iff.2 fun x => neg_lt_zero.2 (Real.exp_pos _))
    fun y hy => ⟨-Real.log (-y), ?_⟩
  have hy' : 0 < -y := neg_pos.2 hy
  rw [lower, neg_neg, Real.exp_log hy', neg_neg]

theorem isLowerSet_range_lower : IsLowerSet (range lower) := by
  rw [range_lower]
  exact isLowerSet_Iio 0

def shrink {M : OrientedHomotopySphere.{0} m} (E : End ι M) (h : Nonempty M.space) : End ι M :=
  E.reparam lower contDiff_lower deriv_lower_pos isLowerSet_range_lower h

omit [IsManifold (closedModel (m + 1)) ∞ P] [T2Space P] in
theorem shrink_region_subset {M : OrientedHomotopySphere.{0} m} (E : End ι M)
    (h : Nonempty M.space) : (shrink E h).region ⊆ E.hull 0 := by
  rintro x (hx | ⟨p, rfl⟩)
  · exact Or.inl hx
  · refine Or.inr ⟨(p.1, lower p.2), ⟨mem_univ _, ?_⟩, rfl⟩
    exact (neg_lt_zero.2 (Real.exp_pos _)).le

omit [IsManifold (closedModel (m + 1)) ∞ P] [T2Space P] in
include hf in
theorem signed_shrink (hm : 1 ≤ m) {M : OrientedHomotopySphere.{0} m} (E : End ι M)
    (h : Nonempty M.space) {σ : ℝ} (hs : Signed E f σ) : Signed (shrink E h) f σ := by
  intro d
  have hl0 : lower 0 = -1 := by simp [lower]
  set g : (Fin m → ℝ) × ℝ → (Fin m → ℝ) × ℝ := fun p => (p.1, lower p.2) with hg
  have hgd : HasFDerivAt g (ContinuousLinearMap.id ℝ ((Fin m → ℝ) × ℝ)) (0, 0) := by
    have h1 : HasDerivAt lower 1 0 := by
      have h := hasDerivAt_lower 0
      rwa [neg_zero, Real.exp_zero] at h
    have h2 : HasFDerivAt (fun p : (Fin m → ℝ) × ℝ => lower p.2)
        (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ℝ) (0, 0) := by
      have h3 := h1.hasFDerivAt.comp ((0 : Fin m → ℝ), (0 : ℝ))
        (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : Fin m → ℝ), (0 : ℝ))))
      have e : (ContinuousLinearMap.toSpanSingleton ℝ (1 : ℝ)).comp
          (ContinuousLinearMap.snd ℝ (Fin m → ℝ) ℝ) =
          ContinuousLinearMap.snd ℝ (Fin m → ℝ) ℝ := by
        ext <;> simp
      rwa [e] at h3
    exact hasFDerivAt_fst.prodMk h2
  have hg0 : g (0, 0) = (0, -1) := Prod.ext rfl hl0
  have hdiff : DifferentiableAt ℝ (E.jet f d.chart) (g (0, 0)) := by
    have h := E.contMDiffOn_family hf d (fun _ x => x) contMDiff_snd
    have h' := h.contDiffAt (x := ((0 : ℝ), g (0, 0))) ((isOpen_univ.prod
      (d.chart.open_source.prod isOpen_univ)).mem_nhds ⟨mem_univ _, d.zero_mem, mem_univ _⟩)
    exact (h'.comp (g (0, 0)) (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)
  have e : (shrink E h).jetDet f d.chart 0 = E.jetDet f d.chart (-1) := by
    have h1 := hdiff.hasFDerivAt.comp (0, 0) hgd
    rw [ContinuousLinearMap.comp_id, hg0] at h1
    have h2 : (shrink E h).jet f d.chart = E.jet f d.chart ∘ g := rfl
    unfold End.jetDet
    rw [h2, h1.fderiv]
  rw [e]
  have h1 := E.jetDet_mul_jetDet_pos hf hm d d 0 (-1)
  have h2 := mul_pos (hs d) h1
  have e2 : σ * E.jetDet f d.chart 0 * (E.jetDet f d.chart 0 * E.jetDet f d.chart (-1)) =
      (σ * E.jetDet f d.chart (-1)) * E.jetDet f d.chart 0 ^ 2 := by ring
  rw [e2] at h2
  exact pos_of_mul_pos_left h2 (sq_nonneg _)

omit [IsManifold (closedModel (m + 1)) ∞ P] [T2Space P] in
include hι in
theorem isPreconnected_diff_hulls (hm : 2 ≤ m) {S : OrientedHomotopySphere.{0} m}
    {J : Type*} (E : J → End ι S) (R : Finset J)
    (hdisj : ∀ j ∈ R, ∀ j' ∈ R, j ≠ j' → Disjoint (E j).region (E j').region)
    {U : Set (UnitAddTorus (Fin (m + 1)))} (hU : IsOpen U) (hUc : IsPreconnected U)
    (h : ∀ j ∈ R, (E j).region ⊆ U) : IsPreconnected (U \ ⋃ j ∈ R, (E j).hull 0) := by
  classical
  have key : ∀ T ⊆ R, IsPreconnected (U \ ⋃ j ∈ T, (E j).hull 0) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simpa using hUc
    | insert j T hj ih =>
      intro hsub
      have hjR : j ∈ R := hsub (Finset.mem_insert_self _ _)
      have hTR : T ⊆ R := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      have ho : IsOpen (U \ ⋃ j ∈ T, (E j).hull 0) :=
        hU.sdiff (isClosed_biUnion_finset fun i _ => ((E i).isCompact_hull' 0).isClosed)
      have hr : (E j).region ⊆ U \ ⋃ j ∈ T, (E j).hull 0 := by
        intro x hx
        refine ⟨h j hjR hx, fun hc => ?_⟩
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hc
        have hne : j ≠ i := fun e => hj (e ▸ hi)
        exact disjoint_left.1 (hdisj j hjR i (hTR hi) hne) hx ((E i).hull_subset_region 0 hxi)
      have := (E j).isPreconnected_diff_hull hm hι ho (ih hTR) hr
      rw [Finset.set_biUnion_insert, union_comm, ← Set.sdiff_sdiff]
      exact this
  exact key R Subset.rfl

include hι hf in
theorem exists_merge_all (hm : 5 ≤ m) {S : OrientedHomotopySphere.{0} m}
    [AddCommGroup (Theta.{0} m)]
    (hadd : ∀ M₁ M₂ M : OrientedHomotopySphere.{0} m, Nonempty (ConnectedSum M₁ M₂ M) →
      Theta.mk M = Theta.mk M₁ + Theta.mk M₂)
    {σ : ℝ} {J : Type*} (R : Finset J) :
    ∀ (M : OrientedHomotopySphere.{0} m) (E : End ι M) (Ej : J → End ι S),
      (∀ j ∈ R, Disjoint E.region (Ej j).region) →
      (∀ j ∈ R, ∀ j' ∈ R, j ≠ j' → Disjoint (Ej j).region (Ej j').region) →
      (∀ t ∉ range ι, t ∈ E.core ∨ ∃ j ∈ R, t ∈ (Ej j).core) →
      Signed E f σ → (∀ j ∈ R, Signed (Ej j) f σ) →
      ∃ (M' : OrientedHomotopySphere.{0} m) (E' : End ι M'), (∀ t ∉ range ι, t ∈ E'.core) ∧
        Theta.mk M' = Theta.mk M + R.card • Theta.mk S := by
  classical
  have : NeZero m := ⟨by omega⟩
  induction R using Finset.induction_on with
  | empty =>
    intro M E Ej _ _ hcov _ _
    refine ⟨M, E, fun t ht => ?_, by rw [Finset.card_empty, zero_nsmul, add_zero]⟩
    rcases hcov t ht with h | ⟨j, hj, -⟩
    · exact h
    · exact absurd hj (Finset.notMem_empty _)
  | insert j₀ R hj₀ ih =>
    intro M E Ej hd1 hd2 hcov hs hsj
    have hj₀m : j₀ ∈ insert j₀ R := Finset.mem_insert_self _ _
    have hRm : ∀ j ∈ R, j ∈ insert j₀ R := fun j hj => Finset.mem_insert_of_mem hj
    have hne₀ : ∀ j ∈ R, j₀ ≠ j := fun j hj e => hj₀ (e ▸ hj)
    have : PathConnectedSpace S.space := S.pathConnectedSpace (by omega)
    have hSne : Nonempty S.space := PathConnectedSpace.nonempty
    set F := ⋃ j ∈ R, (Ej j).hull 0 with hF
    have hFc : IsClosed F :=
      isClosed_biUnion_finset fun i _ => ((Ej i).isCompact_hull' 0).isClosed
    have hF₁ : Disjoint F E.region := by
      refine disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
      exact disjoint_left.1 (hd1 i (hRm i hi)) hx' ((Ej i).hull_subset_region 0 hxi)
    have hF₂ : Disjoint F (Ej j₀).region := by
      refine disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.1 hx
      exact disjoint_left.1 (hd2 j₀ hj₀m i (hRm i hi) (hne₀ i hi)) hx'
        ((Ej i).hull_subset_region 0 hxi)
    have hW : IsPreconnected (ι ⁻¹' (E.hull 0 ∪ (Ej j₀).hull 0 ∪ F)ᶜ) := by
      have h1 : IsPreconnected (univ \ E.hull 0) :=
        E.isPreconnected_diff_hull (by omega) hι isOpen_univ isPreconnected_univ (subset_univ _)
      have ho1 : IsOpen (univ \ E.hull 0) := isOpen_univ.sdiff (E.isCompact_hull' 0).isClosed
      have hr1 : ∀ j ∈ insert j₀ R, (Ej j).region ⊆ univ \ E.hull 0 := fun j hj x hx =>
        ⟨mem_univ _, fun hc => disjoint_left.1 (hd1 j hj) (E.hull_subset_region 0 hc) hx⟩
      have h2 := (Ej j₀).isPreconnected_diff_hull (by omega) hι ho1 h1 (hr1 j₀ hj₀m)
      have ho2 : IsOpen ((univ \ E.hull 0) \ (Ej j₀).hull 0) :=
        ho1.sdiff ((Ej j₀).isCompact_hull' 0).isClosed
      have h3 := isPreconnected_diff_hulls hι (by omega) Ej R
        (fun j hj j' hj' => hd2 j (hRm j hj) j' (hRm j' hj')) ho2 h2 (fun j hj x hx =>
          ⟨hr1 j (hRm j hj) hx, fun hc => disjoint_left.1
            (hd2 j₀ hj₀m j (hRm j hj) (hne₀ j hj)) ((Ej j₀).hull_subset_region 0 hc) hx⟩)
      have e : (E.hull 0 ∪ (Ej j₀).hull 0 ∪ F)ᶜ =
          ((univ \ E.hull 0) \ (Ej j₀).hull 0) \ F := by
        rw [compl_union, compl_union, ← compl_eq_univ_sdiff, sdiff_eq, sdiff_eq]
      rw [e]
      refine h3.preimage_of_isOpenMap hι.injective hι.isOpenMap fun t ht => ?_
      by_contra hc
      rcases hcov t hc with h | ⟨j, hj, h⟩
      · exact ht.1.1.2 (Or.inl h)
      rcases Finset.mem_insert.1 hj with rfl | hjR
      · exact ht.1.2 (Or.inl h)
      · exact ht.2 (mem_iUnion₂.2 ⟨j, hjR, Or.inl h⟩)
    obtain ⟨a₁, b, ha₁, hb, pa₁, pb, hab⟩ := exists_disjoint_positiveDiscs M
    obtain ⟨a₂, -, ha₂, -, pa₂, -, -⟩ := exists_disjoint_positiveDiscs S
    have hsign : 0 < E.jetDet f (discChart ha₁) 0 * (Ej j₀).jetDet f (discChart ha₂) 0 := by
      have h1 := hs (positiveChart ha₁ pa₁)
      have h2 := hsj j₀ hj₀m (positiveChart ha₂ pa₂)
      change 0 < σ * E.jetDet f (discChart ha₁) 0 at h1
      change 0 < σ * (Ej j₀).jetDet f (discChart ha₂) 0 at h2
      have h3 := mul_pos h1 h2
      have e : σ * E.jetDet f (discChart ha₁) 0 * (σ * (Ej j₀).jetDet f (discChart ha₂) 0) =
          (E.jetDet f (discChart ha₁) 0 * (Ej j₀).jetDet f (discChart ha₂) 0) * σ ^ 2 := by ring
      rw [e] at h3
      exact pos_of_mul_pos_left h3 (sq_nonneg _)
    obtain ⟨M', E', hcs, hcore, hFE, c, hc, pc, hsg⟩ := exists_merge hm hι hf E (Ej j₀)
      (hd1 j₀ hj₀m) hFc hF₁ hF₂ hW ha₁ hb ha₂ pa₁ pb pa₂ hab hsign
    have hs' : Signed E' f σ := by
      refine signed_of_one hf (by omega) E' (positiveChart hc pc) ?_
      have h1 := hs (positiveChart ha₁ pa₁)
      change 0 < σ * E.jetDet f (discChart ha₁) 0 at h1
      change 0 < σ * E'.jetDet f (discChart hc) 0
      have h2 := mul_pos h1 hsg
      have e : σ * E.jetDet f (discChart ha₁) 0 *
          (E'.jetDet f (discChart hc) 0 * E.jetDet f (discChart ha₁) 0) =
          (σ * E'.jetDet f (discChart hc) 0) * E.jetDet f (discChart ha₁) 0 ^ 2 := by ring
      rw [e] at h2
      exact pos_of_mul_pos_left h2 (sq_nonneg _)
    set Ej' : J → End ι S := fun j => shrink (Ej j) hSne with hEj'
    have hsubr : ∀ j, (Ej' j).region ⊆ (Ej j).hull 0 := fun j => shrink_region_subset (Ej j) hSne
    obtain ⟨M'', E'', hcov'', hθ⟩ := ih M' E' Ej'
      (fun j hj => disjoint_left.2 fun x hx hx' => disjoint_left.1 hFE
        (mem_iUnion₂.2 ⟨j, hj, hsubr j hx'⟩) hx)
      (fun j hj j' hj' hne => (hd2 j (hRm j hj) j' (hRm j' hj') hne).mono
        ((hsubr j).trans ((Ej j).hull_subset_region 0))
        ((hsubr j').trans ((Ej j').hull_subset_region 0)))
      (fun t ht => by
        rcases hcov t ht with h | ⟨j, hj, h⟩
        · exact Or.inl (hcore (Or.inl h))
        rcases Finset.mem_insert.1 hj with rfl | hjR
        · exact Or.inl (hcore (Or.inr h))
        · exact Or.inr ⟨j, hjR, h⟩)
      hs' (fun j hj => signed_shrink hf (by omega) (Ej j) hSne (hsj j (hRm j hj)))
    refine ⟨M'', E'', hcov'', ?_⟩
    rw [hθ, hadd M S M' hcs, Finset.card_insert_of_notMem hj₀, succ_nsmul', add_assoc]

end

end Cap

open Cap HomotopySphere SmoothCobordism in
theorem exists_smooth_torus_of_puncturedTorus (n : ℕ) (hn : 6 ≤ n) (η : ℝ) (hη : 0 < η)
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (hF : IsLatticePeriodic F)
    (hloc : ∀ x, NearInteger η x → ∃ e : OpenPartialHomeomorph (Fin n → ℝ) (Fin n → ℝ),
      x ∈ e.source ∧ ⇑e = F) :
    ∃ (k : ℕ) (_ : k ≠ 0) (τ : Type) (_ : TopologicalSpace τ)
      (_ : ChartedSpace (Fin n → ℝ) τ) (_ : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ τ)
      (h : τ ≃ₜ UnitAddTorus (Fin n)) (e : OpenPartialHomeomorph τ (Fin n → ℝ)),
      e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) ∞ τ ∧ e.source.Nonempty ∧
        ∀ t ∈ e.source, ∀ x, torusProjection n x = h t →
          NearInteger η ((k : ℝ) • x) ∧ e t = F ((k : ℝ) • x) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 5 ≤ m := by omega
  have : NeZero m := ⟨by omega⟩
  have : Finite (Theta.{0} m) := finite_theta hm
  obtain ⟨S0, hS0⟩ := exists_standardSphere.{0} hm
  have : Nonempty (Theta.{0} m) := ⟨Theta.mk S0⟩
  set lam := Nat.card (Theta.{0} m) with hlamd
  have hlam : lam ≠ 0 := Nat.card_pos.ne'
  obtain ⟨G, hG⟩ := exists_addCommGroup_theta.{0} m hm
  let := G
  obtain ⟨P, _, _, _, _, ι, hι, f, hf, S, E, hdisj, hcov, hjet, hprop⟩ :=
    exists_holes hm η hη F hF hloc lam hlam
  set j₀ : Fin (m + 1) → Fin lam := fun _ => ⟨0, Nat.pos_of_ne_zero hlam⟩ with hj₀
  obtain ⟨a, -, ha, -, pa, -, -⟩ := exists_disjoint_positiveDiscs S
  set σ := (E j₀).jetDet f (discChart ha) 0 with hσ
  have hσ0 : σ ≠ 0 := (E j₀).jetDet_ne_zero hf (positiveChart ha pa) 0
  have hsig : ∀ j, Signed (E j) f σ := by
    intro j
    refine signed_of_one hf (by omega) (E j) (positiveChart ha pa) ?_
    change 0 < σ * (E j).jetDet f (discChart ha) 0
    rw [hjet j j₀]
    exact mul_self_pos.2 hσ0
  obtain ⟨M, E', hcov', hθ⟩ := exists_merge_all hι hf hm (S := S) hG
    (Finset.univ.erase j₀) S (E j₀) E
    (fun j hj => hdisj j₀ j (Finset.ne_of_mem_erase hj).symm)
    (fun j _ j' _ h => hdisj j j' h)
    (fun t ht => by
      obtain ⟨j, hj⟩ := hcov t ht
      by_cases h : j = j₀
      · exact Or.inl (h ▸ hj)
      · exact Or.inr ⟨j, Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩, hj⟩)
    (hsig j₀) (fun j _ => hsig j)
  have hzero : Theta.mk M = 0 := by
    have hcard : (Finset.univ.erase j₀).card + 1 = lam ^ (m + 1) := by
      rw [Finset.card_erase_add_one (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_fin]
    rw [hθ, ← succ_nsmul', hcard, pow_succ, mul_nsmul, hlamd, card_nsmul_eq_zero']
  have hS00 : Theta.mk S0 = 0 := by
    obtain ⟨c⟩ := nonempty_connectedSum_standardSphere hm hS0 S0
    have h := hG S0 S0 S0 ⟨c⟩
    exact left_eq_add.1 h
  have hcob : HCobordant M S0 := Quotient.exact (hzero.trans hS00.symm)
  obtain ⟨φ⟩ := nonempty_diffeomorph_of_hCobordant hm M S0 hcob
  obtain ⟨ψ⟩ := hS0
  obtain ⟨cs, mf, e, he, hne, hval⟩ := exists_filled_structure (by omega) hι hf E'
    (fun t ht => by_contra fun h => ht (hcov' t h)) (φ.trans ψ)
  refine ⟨lam, hlam, UnitAddTorus (Fin (m + 1)), inferInstance, cs, mf, Homeomorph.refl _, e, he,
    hne, fun t ht x hx => ?_⟩
  obtain ⟨p, hp, hep⟩ := hval t ht
  have h := hprop p x (hx.trans hp.symm)
  exact ⟨h.1, hep.trans h.2⟩

end Novikov
