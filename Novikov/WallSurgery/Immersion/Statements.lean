module

public import Novikov.SmoothCobordism.Basic
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
public import Mathlib.Geometry.Manifold.MFDeriv.Tangent
public import Mathlib.Geometry.Manifold.VectorBundle.Tangent
public import Mathlib.Topology.UnitInterval

@[expose] public section

noncomputable section

open Set Function Metric Topology
open Novikov.SmoothCobordism
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery

section Closed

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {V M : Type*} [TopologicalSpace V] [ChartedSpace H V] [TopologicalSpace M] [ChartedSpace H' M]

structure IsSmoothImmersion (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (g : V → M) : Prop where
  contMDiff : ContMDiff I J ∞ g
  injective_mfderiv : ∀ x, Injective (mfderiv I J g x)

structure RegularlyHomotopic (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    [IsManifold I 1 V] [IsManifold J 1 M] (g₀ g₁ : V → M) : Prop where
  exists_family : ∃ G : unitInterval → V → M, (∀ t, IsSmoothImmersion I J (G t)) ∧
    Continuous (fun w : unitInterval × TangentBundle I V => tangentMap I J (G w.1) w.2) ∧
    G 0 = g₀ ∧ G 1 = g₁

structure BundleMonomorphism (I : ModelWithCorners ℝ E H) (J : ModelWithCorners ℝ E' H')
    (V M : Type*) [TopologicalSpace V] [ChartedSpace H V] [TopologicalSpace M]
    [ChartedSpace H' M] [IsManifold I 1 V] [IsManifold J 1 M] (k : ℕ) where
  base : V → M
  toFun : TangentBundle I V × (Fin k → ℝ) → TangentBundle J M × (Fin k → ℝ)
  continuous_toFun : Continuous toFun
  linear : ∀ x, ∃ L : (E × (Fin k → ℝ)) →ₗ[ℝ] E' × (Fin k → ℝ), Injective L ∧
    ∀ (X : E) (w : Fin k → ℝ),
      toFun (⟨x, X⟩, w) = (⟨base x, (L (X, w)).1⟩, (L (X, w)).2)

def stabilizeLinear {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
    {k N : ℕ} (h : k ≤ N) (L : (A × (Fin k → ℝ)) →ₗ[ℝ] B × (Fin k → ℝ)) :
    (A × (Fin N → ℝ)) →ₗ[ℝ] B × (Fin N → ℝ) where
  toFun v := ((L (v.1, fun i => v.2 (Fin.castLE h i))).1, fun i =>
    if hi : (i : ℕ) < k then (L (v.1, fun i => v.2 (Fin.castLE h i))).2 ⟨i, hi⟩ else v.2 i)
  map_add' u v := by
    have he : ((u + v).1, fun i => (u + v).2 (Fin.castLE h i)) =
        (u.1, fun i => u.2 (Fin.castLE h i)) + (v.1, fun i => v.2 (Fin.castLE h i)) := rfl
    refine Prod.ext ?_ (funext fun i => ?_)
    · exact (congrArg (fun z => (L z).1) he).trans (congrArg Prod.fst (map_add L _ _))
    · simp only [Prod.snd_add, Pi.add_apply]
      split_ifs with hi
      · exact congrFun (congrArg Prod.snd ((congrArg L he).trans (map_add L _ _))) ⟨i, hi⟩
      · rfl
  map_smul' a v := by
    have he : ((a • v).1, fun i => (a • v).2 (Fin.castLE h i)) =
        a • (v.1, fun i => v.2 (Fin.castLE h i)) := rfl
    refine Prod.ext ?_ (funext fun i => ?_)
    · exact (congrArg (fun z => (L z).1) he).trans (congrArg Prod.fst (map_smul L _ _))
    · simp only [RingHom.id_apply, Prod.smul_snd, Pi.smul_apply]
      split_ifs with hi
      · exact congrFun (congrArg Prod.snd ((congrArg L he).trans (map_smul L _ _))) ⟨i, hi⟩
      · rfl

theorem stabilizeLinear_injective {A B : Type*} [AddCommGroup A] [Module ℝ A] [AddCommGroup B]
    [Module ℝ B] {k N : ℕ} (h : k ≤ N) {L : (A × (Fin k → ℝ)) →ₗ[ℝ] B × (Fin k → ℝ)}
    (hL : Injective L) : Injective (stabilizeLinear h L) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h1 : (L (v.1, fun i => v.2 (Fin.castLE h i))).1 = 0 := congrArg Prod.fst hv
  have h2 : (L (v.1, fun i => v.2 (Fin.castLE h i))).2 = 0 := funext fun i => by
    have := congrFun (congrArg Prod.snd hv) (Fin.castLE h i)
    simpa [stabilizeLinear] using this
  have h3 : (v.1, fun i => v.2 (Fin.castLE h i)) = 0 :=
    (map_eq_zero_iff L hL).1 (Prod.ext h1 h2)
  refine Prod.ext (congrArg Prod.fst h3 :) (funext fun i => ?_)
  by_cases hi : (i : ℕ) < k
  · exact congrFun (congrArg Prod.snd h3) ⟨i, hi⟩
  · have := congrFun (congrArg Prod.snd hv) i
    simpa [stabilizeLinear, hi] using this

namespace BundleMonomorphism

variable [IsManifold I 1 V] [IsManifold J 1 M] {k l : ℕ}

def stabilize (Φ : BundleMonomorphism I J V M k) (N : ℕ) (h : k ≤ N) :
    BundleMonomorphism I J V M N where
  base := Φ.base
  toFun p := ((Φ.toFun (p.1, fun i => p.2 (Fin.castLE h i))).1, fun i =>
    if hi : (i : ℕ) < k then (Φ.toFun (p.1, fun i => p.2 (Fin.castLE h i))).2 ⟨i, hi⟩ else p.2 i)
  continuous_toFun := by
    have hr : Continuous fun p : TangentBundle I V × (Fin N → ℝ) =>
        Φ.toFun (p.1, fun i => p.2 (Fin.castLE h i)) :=
      Φ.continuous_toFun.comp (continuous_fst.prodMk
        (continuous_pi fun i => (continuous_apply _).comp continuous_snd))
    refine (continuous_fst.comp hr).prodMk (continuous_pi fun i => ?_)
    by_cases hi : (i : ℕ) < k
    · simp only [dite_eq_left hi]
      exact (continuous_apply _).comp (continuous_snd.comp hr)
    · simp only [dite_eq_right hi]
      exact (continuous_apply _).comp continuous_snd
  linear x := by
    obtain ⟨L, hL, hΦ⟩ := Φ.linear x
    refine ⟨stabilizeLinear h L, stabilizeLinear_injective h hL, fun X w => ?_⟩
    simp only [hΦ]
    rfl

structure Homotopic (Φ Ψ : BundleMonomorphism I J V M k) : Prop where
  exists_family : ∃ K : unitInterval → BundleMonomorphism I J V M k,
    Continuous (fun w : unitInterval × (TangentBundle I V × (Fin k → ℝ)) => (K w.1).toFun w.2) ∧
    K 0 = Φ ∧ K 1 = Ψ

structure StablyHomotopic (Φ : BundleMonomorphism I J V M k)
    (Ψ : BundleMonomorphism I J V M l) : Prop where
  exists_stabilization : ∃ (N : ℕ) (hk : k ≤ N) (hl : l ≤ N),
    (Φ.stabilize N hk).Homotopic (Ψ.stabilize N hl)

end BundleMonomorphism

def IsSmoothImmersion.differential [IsManifold I ∞ V] [IsManifold J ∞ M] {g : V → M}
    (hg : IsSmoothImmersion I J g) : BundleMonomorphism I J V M 0 where
  base := g
  toFun p := (tangentMap I J g p.1, p.2)
  continuous_toFun :=
    ((hg.contMDiff.continuous_tangentMap (by exact_mod_cast le_top)).comp
      continuous_fst).prodMk continuous_snd
  linear x := by
    let D : E →ₗ[ℝ] E' := (mfderiv I J g x).toLinearMap
    exact ⟨D.prodMap LinearMap.id,
      Prod.map_injective.2 ⟨hg.injective_mfderiv x, injective_id⟩, fun _ _ => rfl⟩

end Closed

section Tube

variable {n q m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (Fin n → ℝ) M] [IsManifold (closedModel n) ∞ M]

abbrev tubeModel (q m : ℕ) :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (q - 1)) × EuclideanSpace ℝ (Fin (m + 1)))
      (ModelProd (EuclideanSpace ℝ (Fin (q - 1))) (EuclideanSpace ℝ (Fin (m + 1)))) :=
  (𝓡 (q - 1)).prod (𝓡 (m + 1))

end Tube

section Pair

variable {q p n : ℕ}

local notation "𝔽" => EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)

def pairTube (q p : ℕ) : Set (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)) :=
  closedBall 0 1 ×ˢ univ

theorem uniqueDiffOn_pairTube (q p : ℕ) : UniqueDiffOn ℝ (pairTube q p) :=
  (uniqueDiffOn_convex (convex_closedBall _ _)
    ⟨0, by simp [interior_closedBall (0 : EuclideanSpace ℝ (Fin q)) one_ne_zero]⟩).prod
    uniqueDiffOn_univ

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (ManifoldHalfSpace n) N]
  [IsManifold (manifoldModel n) ∞ N]

variable (n) in
structure IsPairImmersion (g : 𝔽 → N) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, 𝔽) (manifoldModel n) ∞ g (pairTube q p)
  injective_mfderivWithin : ∀ z ∈ pairTube q p,
    Injective (mfderivWithin 𝓘(ℝ, 𝔽) (manifoldModel n) g (pairTube q p) z)
  mem_boundary_iff : ∀ z ∈ pairTube q p,
    g z ∈ (manifoldModel n).boundary N ↔ ‖z.1‖ = 1

variable (n) in
structure PairRegularlyHomotopic (g₀ g₁ : 𝔽 → N) : Prop where
  exists_family : ∃ G : unitInterval → 𝔽 → N, (∀ t, IsPairImmersion n (G t)) ∧
    ContinuousOn (fun w : unitInterval × TangentBundle 𝓘(ℝ, 𝔽) 𝔽 =>
      tangentMapWithin 𝓘(ℝ, 𝔽) (manifoldModel n) (G w.1) (pairTube q p) w.2)
      (univ ×ˢ (Bundle.TotalSpace.proj ⁻¹' pairTube q p)) ∧
    EqOn (G 0) g₀ (pairTube q p) ∧ EqOn (G 1) g₁ (pairTube q p)

structure PairMonomorphism (q p n : ℕ) (N : Type*) [TopologicalSpace N]
    [ChartedSpace (ManifoldHalfSpace n) N] [IsManifold (manifoldModel n) ∞ N] (k : ℕ) where
  base : pairTube q p → N
  toFun : pairTube q p × (EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)) × (Fin k → ℝ) →
    TangentBundle (manifoldModel n) N × (Fin k → ℝ)
  continuous_toFun : Continuous toFun
  mem_boundary_iff : ∀ z, base z ∈ (manifoldModel n).boundary N ↔ ‖z.1.1‖ = 1
  linear : ∀ z, ∃ L : ((EuclideanSpace ℝ (Fin q) × EuclideanSpace ℝ (Fin p)) × (Fin k → ℝ))
      →ₗ[ℝ] (Fin n → ℝ) × (Fin k → ℝ), Injective L ∧
    (∀ X w, toFun (z, X, w) = (⟨base z, (L (X, w)).1⟩, (L (X, w)).2)) ∧
    (‖z.1.1‖ = 1 → ∀ X w, ∀ i : Fin n, i.val = 0 →
      (0 ≤ (L (X, w)).1 i ↔ ⟪X.1, z.1.1⟫ ≤ 0))

namespace PairMonomorphism

variable {k l : ℕ}

def stabilize (Φ : PairMonomorphism q p n N k) (K : ℕ) (h : k ≤ K) :
    PairMonomorphism q p n N K where
  base := Φ.base
  toFun w := ((Φ.toFun (w.1, w.2.1, fun i => w.2.2 (Fin.castLE h i))).1, fun i =>
    if hi : (i : ℕ) < k then (Φ.toFun (w.1, w.2.1, fun i => w.2.2 (Fin.castLE h i))).2 ⟨i, hi⟩
    else w.2.2 i)
  continuous_toFun := by
    have hr : Continuous fun w : pairTube q p × 𝔽 × (Fin K → ℝ) =>
        Φ.toFun (w.1, w.2.1, fun i => w.2.2 (Fin.castLE h i)) :=
      Φ.continuous_toFun.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (continuous_pi fun i => (continuous_apply _).comp (continuous_snd.comp continuous_snd))))
    refine (continuous_fst.comp hr).prodMk (continuous_pi fun i => ?_)
    by_cases hi : (i : ℕ) < k
    · simp only [dite_eq_left hi]
      exact (continuous_apply _).comp (continuous_snd.comp hr)
    · simp only [dite_eq_right hi]
      exact (continuous_apply _).comp (continuous_snd.comp continuous_snd)
  mem_boundary_iff := Φ.mem_boundary_iff
  linear z := by
    obtain ⟨L, hL, hΦ, hb⟩ := Φ.linear z
    refine ⟨stabilizeLinear h L, stabilizeLinear_injective h hL, fun X w => ?_,
      fun hz X w i hi => hb hz X _ i hi⟩
    simp only [hΦ]
    rfl

structure Homotopic (Φ Ψ : PairMonomorphism q p n N k) : Prop where
  exists_family : ∃ K : unitInterval → PairMonomorphism q p n N k,
    Continuous (fun w : unitInterval × (pairTube q p × 𝔽 × (Fin k → ℝ)) => (K w.1).toFun w.2) ∧
    K 0 = Φ ∧ K 1 = Ψ

structure StablyHomotopic (Φ : PairMonomorphism q p n N k)
    (Ψ : PairMonomorphism q p n N l) : Prop where
  exists_stabilization : ∃ (K : ℕ) (hk : k ≤ K) (hl : l ≤ K),
    (Φ.stabilize K hk).Homotopic (Ψ.stabilize K hl)

end PairMonomorphism

omit [IsManifold (manifoldModel n) ∞ N] in
theorem IsPairImmersion.coord_mfderivWithin_nonneg_iff {g : 𝔽 → N} (hg : IsPairImmersion n g)
    (hqp : q + p = n) {z X : 𝔽} (hz : z ∈ pairTube q p) (hz1 : ‖z.1‖ = 1) {i : Fin n}
    (hi : i.val = 0) :
    0 ≤ (show Fin n → ℝ from mfderivWithin 𝓘(ℝ, 𝔽) (manifoldModel n) g (pairTube q p) z X) i ↔
      ⟪X.1, z.1⟫ ≤ 0 := by
  let A : 𝔽 →L[ℝ] Fin n → ℝ := mfderivWithin 𝓘(ℝ, 𝔽) (manifoldModel n) g (pairTube q p) z
  change 0 ≤ A X i ↔ _
  let h : 𝔽 → ℝ := fun w => extChartAt (manifoldModel n) (g z) (g w) i
  have hA : HasFDerivWithinAt (fun w => extChartAt (manifoldModel n) (g z) (g w)) A
      (pairTube q p) z := by
    have hd := ((hg.contMDiffOn z hz).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, CompTriple.comp_eq, preimage_id_eq, id_eq,
      modelWithCornersSelf_coe, range_id, inter_univ] at hd
    exact hd
  have hh : HasFDerivWithinAt h ((ContinuousLinearMap.proj i).comp A) (pairTube q p) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt
      |>.comp_hasFDerivWithinAt z hA
  have hnonneg : ∀ w, 0 ≤ h w := fun w =>
    (chartAt (ManifoldHalfSpace n) (g z) (g w)).2 i hi
  have hzero : h z = 0 := by
    have hb : extChartAt (manifoldModel n) (g z) (g z) ∈
        frontier (range (manifoldModel n)) := (hg.mem_boundary_iff z hz).2 hz1
    refine le_antisymm (not_lt.1 fun hpos => hb.2 ?_) (hnonneg z)
    refine interior_maximal (t := {v : Fin n → ℝ | 0 < v i}) (fun v hv => ?_)
      (isOpen_lt continuous_const (continuous_apply i)) hpos
    have hv' : v ∈ (manifoldModel n).target := fun j hj => by
      obtain rfl : j = i := Fin.ext (hj.trans hi.symm)
      exact hv.le
    rwa [(manifoldModel n).target_eq] at hv'
  have hmin : IsLocalMinOn h (pairTube q p) z :=
    Filter.Eventually.of_forall fun w => hzero.le.trans (hnonneg w)
  have hconv : Convex ℝ (pairTube q p) := (convex_closedBall _ _).prod convex_univ
  have step1 : ∀ Y : 𝔽, ⟪Y.1, z.1⟫ < 0 → 0 ≤ A Y i := by
    intro Y hY
    set t : ℝ := -⟪Y.1, z.1⟫ / (‖Y.1‖ ^ 2 + 1) with ht
    have ht0 : 0 < t := div_pos (neg_pos.2 hY) (by positivity)
    have htm : t * (‖Y.1‖ ^ 2 + 1) = -⟪Y.1, z.1⟫ := div_mul_cancel₀ _ (by positivity)
    have hmem : z + t • Y ∈ pairTube q p := by
      refine ⟨mem_closedBall_zero_iff.2 ?_, mem_univ _⟩
      have hsq : ‖z.1 + t • Y.1‖ ^ 2 ≤ 1 := by
        rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm, norm_smul, hz1,
          Real.norm_of_nonneg ht0.le]
        have : t * (t * (‖Y.1‖ ^ 2 + 1)) = t * -⟪Y.1, z.1⟫ := by rw [htm]
        nlinarith [mul_neg_of_pos_of_neg ht0 hY, sq_nonneg t]
      exact (sq_le_one_iff₀ (norm_nonneg _)).1 hsq
    have := hmin.hasFDerivWithinAt_nonneg hh
      (mem_posTangentConeAt_of_segment_subset (hconv.segment_subset hz hmem))
    rw [map_smul, smul_eq_mul] at this
    exact nonneg_of_mul_nonneg_right this ht0
  have step2 : ∀ Y : 𝔽, ⟪Y.1, z.1⟫ ≤ 0 → 0 ≤ A Y i := by
    intro Y hY
    have hlim : Filter.Tendsto (fun ε : ℝ => A Y i - ε * A (z.1, 0) i) (𝓝[>] 0)
        (𝓝 (A Y i)) := by
      have hc : Continuous fun ε : ℝ => A Y i - ε * A (z.1, 0) i := by fun_prop
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => ?_)
    have := step1 (Y - ε • (z.1, 0)) (by
      rw [Prod.fst_sub, Prod.smul_fst, inner_sub_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hz1]
      linarith)
    rwa [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
  refine ⟨fun hX => not_lt.1 fun hpos => ?_, step2 X⟩
  have hXi : A X i = 0 := by
    have := step1 (-X) (by simpa [inner_neg_left] using hpos)
    rw [map_neg, Pi.neg_apply] at this
    linarith
  have hall : ∀ Y : 𝔽, A Y i = 0 := by
    intro Y
    set c : ℝ := ⟪Y.1, z.1⟫ / ⟪X.1, z.1⟫
    have hc : ⟪(Y - c • X).1, z.1⟫ = 0 := by
      rw [Prod.fst_sub, Prod.smul_fst, inner_sub_left, real_inner_smul_left,
        div_mul_cancel₀ _ hpos.ne', sub_self]
    have h1 := step2 (Y - c • X) hc.le
    have h2 := step2 (-(Y - c • X)) (by rw [Prod.fst_neg, inner_neg_left, hc, neg_zero])
    rw [map_neg, Pi.neg_apply] at h2
    have h3 : A (Y - c • X) i = 0 := by linarith
    simpa [map_sub, map_smul, hXi] using h3
  have hsurj : Surjective (A : 𝔽 →ₗ[ℝ] Fin n → ℝ) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin,
        Module.finrank_fin_fun, hqp])).1 (hg.injective_mfderivWithin z hz)
  obtain ⟨Y, hY⟩ := hsurj (Pi.single i 1)
  have hY' : A Y = Pi.single i 1 := hY
  have := hall Y
  rw [hY', Pi.single_eq_same] at this
  exact one_ne_zero this

def IsPairImmersion.differential {g : 𝔽 → N} (hg : IsPairImmersion n g) (hqp : q + p = n) :
    PairMonomorphism q p n N 0 where
  base z := g z
  toFun w := (tangentMapWithin 𝓘(ℝ, 𝔽) (manifoldModel n) g (pairTube q p) ⟨w.1, w.2.1⟩, w.2.2)
  continuous_toFun := by
    have hc := hg.contMDiffOn.continuousOn_tangentMapWithin (by exact_mod_cast le_top)
      (uniqueDiffOn_pairTube q p).uniqueMDiffOn
    have hi : Continuous fun w : pairTube q p × 𝔽 × (Fin 0 → ℝ) =>
        (⟨w.1, w.2.1⟩ : TangentBundle 𝓘(ℝ, 𝔽) 𝔽) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, 𝔽)).symm.continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
    exact (hc.comp_continuous hi fun w => w.1.2).prodMk (continuous_snd.comp continuous_snd)
  mem_boundary_iff z := hg.mem_boundary_iff z z.2
  linear z := by
    let D : 𝔽 →ₗ[ℝ] Fin n → ℝ :=
      (mfderivWithin 𝓘(ℝ, 𝔽) (manifoldModel n) g (pairTube q p) z.1).toLinearMap
    refine ⟨D.prodMap LinearMap.id,
      Prod.map_injective.2 ⟨hg.injective_mfderivWithin z z.2, injective_id⟩,
      fun _ _ => rfl, fun hz X _ i hi => ?_⟩
    exact hg.coord_mfderivWithin_nonneg_iff hqp z.2 hz hi

end Pair

end Novikov.WallSurgery
