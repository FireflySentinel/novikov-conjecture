module

public import Mathlib.Geometry.Manifold.WhitneyEmbedding
import all Mathlib.Geometry.Manifold.WhitneyEmbedding
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

@[expose] public section

noncomputable section

open Set Function Topology Module Filter
open scoped Manifold ContDiff

namespace Novikov.Transversality

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (Fin m → ℝ) M] [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ M]

structure IsImmersionOn {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin m → ℝ) M]
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (φ : M → V) (K : Set M) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, V) ∞ φ
  injOn : InjOn φ K
  injective_mfderiv : ∀ x ∈ K, Injective (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, V) φ x)

omit [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ M] in
theorem IsImmersionOn.clm_comp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {φ : M → V} {K : Set M} (h : IsImmersionOn (m := m) φ K)
    (A : V →L[ℝ] W) (hinj : InjOn (A ∘ φ) K)
    (hd : ∀ x ∈ K, ∀ u, A (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, V) φ x u) = 0 → u = 0) :
    IsImmersionOn (m := m) (A ∘ φ) K := by
  refine ⟨A.contMDiff.comp h.contMDiff, hinj, fun x hx => ?_⟩
  have e : mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, W) (A ∘ φ) x =
      A.comp (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, V) φ x) := by
    rw [mfderiv_comp x A.differentiableAt.mdifferentiableAt
      (h.contMDiff.mdifferentiableAt (by simp)), A.mfderiv_eq]
    rfl
  rw [e]
  exact (injective_iff_map_eq_zero _).mpr fun u hu => hd x hx u hu

omit [T2Space M] [SecondCountableTopology M] [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ M] in
theorem exists_immersionOn_of_injective_clm {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {φ : M → V} {K : Set M} (h : IsImmersionOn (m := m) φ K)
    (A : V →L[ℝ] W) (hA : Injective A) : IsImmersionOn (m := m) (A ∘ φ) K :=
  h.clm_comp A (hA.comp_injOn h.injOn) fun x hx _ hu =>
    h.injective_mfderiv x hx (((hA.eq_iff' A.map_zero).mp hu).trans (map_zero _).symm)

omit [T2Space M] in
theorem exists_immersionOn_succ {N : ℕ} {K : Set M} {φ : M → EuclideanSpace ℝ (Fin (N + 1))}
    (h : IsImmersionOn (m := m) φ K) (hN : 2 * m + 1 < N + 1) :
    ∃ ψ : M → EuclideanSpace ℝ (Fin N), IsImmersionOn (m := m) ψ K := by
  obtain ⟨s, hs, hcover⟩ := TopologicalSpace.countable_cover_nhds
    (fun x : M => chart_source_mem_nhds (Fin m → ℝ) x)
  have : Countable s := hs.to_subtype
  let c (x : M) := chartAt (Fin m → ℝ) x
  let g (x : M) : (Fin m → ℝ) → EuclideanSpace ℝ (Fin (N + 1)) := φ ∘ (c x).symm
  have hg (x : M) : ContDiffOn ℝ ∞ (g x) (c x).target := by
    rw [← contMDiffOn_iff_contDiffOn]
    exact h.contMDiff.comp_contMDiffOn contMDiffOn_chart_symm
  have hgd (x : M) {z} (hz : z ∈ (c x).target) : DifferentiableAt ℝ (g x) z :=
    ((hg x).contDiffAt ((c x).open_target.mem_nhds hz)).differentiableAt (by simp)
  let F (i j : s) : (Fin m → ℝ) × (Fin m → ℝ) × ℝ → EuclideanSpace ℝ (Fin (N + 1)) :=
    fun p => p.2.2 • (g i p.1 - g j p.2.1)
  let G (i : s) : (Fin m → ℝ) × (Fin m → ℝ) → EuclideanSpace ℝ (Fin (N + 1)) :=
    fun p => fderiv ℝ (g i) p.1 p.2
  let B : Set (EuclideanSpace ℝ (Fin (N + 1))) :=
    (⋃ ij : s × s, F ij.1 ij.2 '' ((c ij.1).target ×ˢ ((c ij.2).target ×ˢ univ))) ∪
      ⋃ i : s, G i '' ((c i).target ×ˢ univ)
  have hF (i j : s) : DifferentiableOn ℝ (F i j)
      ((c i).target ×ˢ ((c j).target ×ˢ univ)) := by
    intro p hp
    have h₁ : DifferentiableAt ℝ (fun q : (Fin m → ℝ) × (Fin m → ℝ) × ℝ => g i q.1) p :=
      (hgd i hp.1).comp p differentiableAt_fst
    have h₂ : DifferentiableAt ℝ (fun q : (Fin m → ℝ) × (Fin m → ℝ) × ℝ => g j q.2.1) p :=
      DifferentiableAt.comp (g := g j) (f := fun q : (Fin m → ℝ) × (Fin m → ℝ) × ℝ => q.2.1) p (hgd j hp.2.1) (by fun_prop)
    have h₃ : DifferentiableAt ℝ (fun q : (Fin m → ℝ) × (Fin m → ℝ) × ℝ => q.2.2) p := by fun_prop
    exact (h₃.smul (h₁.sub h₂)).differentiableWithinAt
  have hG (i : s) : DifferentiableOn ℝ (G i) ((c i).target ×ˢ univ) := by
    intro p hp
    have h₁ : DifferentiableAt ℝ (fderiv ℝ (g i)) p.1 :=
      (((hg i).contDiffAt ((c i).open_target.mem_nhds hp.1)).fderiv_right
        (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact ((h₁.comp p differentiableAt_fst).clm_apply differentiableAt_snd).differentiableWithinAt
  have hB : dimH B < finrank ℝ (EuclideanSpace ℝ (Fin (N + 1))) := by
    have h₃ : dimH B ≤ ((2 * m + 1 : ℕ) : ENNReal) := by
      rw [dimH_union]
      refine max_le ?_ ?_ <;> rw [dimH_iUnion] <;> refine iSup_le fun i => ?_
      · refine (hF i.1 i.2).dimH_image_le.trans ((dimH_mono (subset_univ _)).trans ?_)
        rw [Real.dimH_univ_eq_finrank]
        refine le_of_eq (congrArg Nat.cast ?_)
        rw [finrank_prod, finrank_prod, finrank_fin_fun, finrank_self]
        omega
      · refine (hG i).dimH_image_le.trans ((dimH_mono (subset_univ _)).trans ?_)
        rw [Real.dimH_univ_eq_finrank]
        refine Nat.cast_le.mpr ?_
        rw [finrank_prod, finrank_fin_fun]
        omega
    rw [finrank_euclideanSpace_fin]
    exact h₃.trans_lt (Nat.cast_lt.mpr hN)
  obtain ⟨v, hvB, hv0⟩ : ∃ v, v ∈ Bᶜ ∧ v ≠ 0 := by
    have hne : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (N + 1)))).Nonempty :=
      ⟨EuclideanSpace.single 0 1, fun h => by
        have := congrArg (fun w : EuclideanSpace ℝ (Fin (N + 1)) => w 0) (mem_singleton_iff.mp h)
        simp at this⟩
    exact (dense_compl_of_dimH_lt_finrank hB).inter_open_nonempty _ isOpen_compl_singleton hne
      |>.imp fun v hv => ⟨hv.2, hv.1⟩
  let H := (ℝ ∙ v)ᗮ
  have hH : finrank ℝ H = N := by
    have h₁ := (ℝ ∙ v).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hv0, finrank_euclideanSpace_fin] at h₁
    change finrank ℝ (ℝ ∙ v)ᗮ = N
    omega
  let e : H ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hH, finrank_euclideanSpace_fin])
  let A : EuclideanSpace ℝ (Fin (N + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    (e : H →L[ℝ] EuclideanSpace ℝ (Fin N)).comp H.orthogonalProjectionOnto
  have hA (w) (hw : A w = 0) : ∃ a : ℝ, a • v = w := by
    have h₁ : H.orthogonalProjectionOnto w = 0 := e.injective (hw.trans e.map_zero.symm)
    rw [Submodule.orthogonalProjectionOnto_eq_zero_iff, Submodule.orthogonal_orthogonal] at h₁
    exact Submodule.mem_span_singleton.mp h₁
  have hmem (x : M) : ∃ i : s, x ∈ (c i).source := by
    have : x ∈ ⋃ y ∈ s, (chartAt (Fin m → ℝ) y).source := hcover ▸ mem_univ x
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp this
    exact ⟨⟨y, hy⟩, hxy⟩
  have key : ∀ x y : M, A (φ x) = A (φ y) → φ x = φ y := by
    intro x y hxy
    obtain ⟨a, ha⟩ := hA (φ x - φ y) (by rw [map_sub, hxy, sub_self])
    by_cases ha0 : a = 0
    · rw [ha0, zero_smul] at ha
      exact sub_eq_zero.mp ha.symm
    obtain ⟨i, hi⟩ := hmem x
    obtain ⟨j, hj⟩ := hmem y
    refine (hvB (Or.inl (mem_iUnion.mpr ⟨(i, j), (c i x, c j y, a⁻¹),
      ⟨(c i).map_source hi, (c j).map_source hj, mem_univ _⟩, ?_⟩))).elim
    change a⁻¹ • (φ ((c i).symm (c i x)) - φ ((c j).symm (c j y))) = v
    rw [(c i).left_inv hi, (c j).left_inv hj, ← ha, inv_smul_smul₀ ha0]
  refine ⟨A ∘ φ, h.clm_comp A (fun x hx y hy hxy => h.injOn hx hy (key x y hxy)) ?_⟩
  intro x hx u hu
  obtain ⟨a, ha⟩ := hA _ hu
  by_cases ha0 : a = 0
  · rw [ha0, zero_smul] at ha
    exact h.injective_mfderiv x hx (ha.symm.trans (map_zero _).symm)
  obtain ⟨i, hi⟩ := hmem x
  have hc : MDifferentiableAt 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) (c i) x :=
    mdifferentiableAt_atlas (chart_mem_atlas _ _) hi
  have he : φ =ᶠ[𝓝 x] g i ∘ c i := by
    filter_upwards [(c i).open_source.mem_nhds hi] with y hy
    exact congrArg φ ((c i).left_inv hy).symm
  have hgx := (hgd i ((c i).map_source hi)).mdifferentiableAt
  have hd : mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (N + 1))) φ x u =
      fderiv ℝ (g i) (c i x) (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) (c i) x u) := by
    rw [he.mfderiv_eq, mfderiv_comp x hgx hc, mfderiv_eq_fderiv]
    rfl
  let w : Fin m → ℝ := mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, Fin m → ℝ) (c i) x u
  refine (hvB (Or.inr (mem_iUnion.mpr ⟨i, (c i x, a⁻¹ • w),
    ⟨(c i).map_source hi, mem_univ _⟩, ?_⟩))).elim
  change fderiv ℝ (g i) (c i x) (a⁻¹ • w) = v
  have hd' : fderiv ℝ (g i) (c i x) w = a • v := hd.symm.trans ha.symm
  exact (map_smul _ _ _).trans ((congrArg (a⁻¹ • ·) hd').trans (inv_smul_smul₀ ha0 v))

omit [T2Space M] in
theorem exists_immersionOn_fixed {K : Set M} : ∀ {N : ℕ} {φ : M → EuclideanSpace ℝ (Fin N)},
    IsImmersionOn (m := m) φ K → ∃ ψ : M → EuclideanSpace ℝ (Fin (2 * m + 1)),
      IsImmersionOn (m := m) ψ K := by
  intro N
  induction N with
  | zero =>
    intro φ h
    let A : EuclideanSpace ℝ (Fin 0) →L[ℝ] EuclideanSpace ℝ (Fin (2 * m + 1)) := 0
    have hA : Injective A := fun a b _ => Subsingleton.elim a b
    exact ⟨A ∘ φ, exists_immersionOn_of_injective_clm h A hA⟩
  | succ N ih =>
    intro φ h
    by_cases hN : 2 * m + 1 < N + 1
    · obtain ⟨ψ, hψ⟩ := exists_immersionOn_succ h hN
      exact ih hψ
    obtain ⟨A, hA⟩ : ∃ A : EuclideanSpace ℝ (Fin (N + 1)) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin (2 * m + 1)), Injective A :=
      finrank_le_iff_exists_linearMap.mp (by
        rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
        omega)
    exact ⟨_, exists_immersionOn_of_injective_clm h A.toContinuousLinearMap hA⟩

theorem exists_immersionOn_compact {K : Set M} (hK : IsCompact K) :
    ∃ ψ : M → EuclideanSpace ℝ (Fin (2 * m + 1)), IsImmersionOn (m := m) ψ K := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Fin m → ℝ) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_locallyCompact_secondCountable
  obtain ⟨ι, f, -⟩ := SmoothBumpCovering.exists_isSubordinate 𝓘(ℝ, Fin m → ℝ) hK.isClosed
    (fun (x : M) _ => univ_mem)
  have hfin : Finite ι := by
    have h := f.locallyFinite.finite_nonempty_inter_compact hK
    have e : {i | (support (f i) ∩ K).Nonempty} = univ :=
      eq_univ_of_forall fun i => ⟨f.c i, (f i).c_mem_support, f.c_mem' i⟩
    rw [e] at h
    exact finite_univ_iff.mp h
  have := Fintype.ofFinite ι
  let e : (ι → (Fin m → ℝ) × ℝ) ≃L[ℝ]
      EuclideanSpace ℝ (Fin (finrank ℝ (ι → (Fin m → ℝ) × ℝ))) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  have h : IsImmersionOn (m := m) f.embeddingPiTangent K :=
    ⟨f.embeddingPiTangent.contMDiff, f.embeddingPiTangent_injOn,
      f.embeddingPiTangent_injective_mfderiv⟩
  exact exists_immersionOn_fixed
    (exists_immersionOn_of_injective_clm h e.toContinuousLinearMap e.injective)

theorem exists_proper_contMDiff (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (Fin m → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ M] :
    ∃ h : M → ℝ, ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ) ∞ h ∧ (∀ x, 0 ≤ h x) ∧
      ∀ r : ℝ, IsCompact (h ⁻¹' Iic r) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Fin m → ℝ) M
  have : SigmaCompactSpace M := sigmaCompactSpace_of_locallyCompact_secondCountable
  let K := CompactExhaustion.choice M
  have hφ (n : ℕ) : ∃ φ : C^∞⟮𝓘(ℝ, Fin m → ℝ), M; 𝓘(ℝ), ℝ⟯,
      EqOn φ 0 (K n) ∧ EqOn φ 1 (interior (K (n + 1)))ᶜ ∧ ∀ x, φ x ∈ Icc 0 1 :=
    exists_contMDiffMap_zero_one_of_isClosed _ (K.isCompact n).isClosed
      isOpen_interior.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr (K.subset_interior_succ n))
  choose φ h₀ h₁ hI using hφ
  have hlf : LocallyFinite fun n => support (φ n) := by
    intro x
    obtain ⟨j, hj⟩ : ∃ j, x ∈ interior (K j) :=
      ⟨K.find x + 1, K.subset_interior_succ _ (K.mem_find x)⟩
    refine ⟨interior (K j), isOpen_interior.mem_nhds hj, (finite_Iio j).subset ?_⟩
    rintro n ⟨y, hy, hyj⟩
    by_contra hn
    exact hy (h₀ n (K.subset (not_lt.mp hn) (interior_subset hyj)))
  have hs (x : M) : (support fun n => φ n x).Finite := hlf.point_finite x
  have hsm : ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ) ∞ fun x => ∑ᶠ n, φ n x :=
    contMDiff_finsum (fun n => (φ n).contMDiff) hlf
  refine ⟨fun x => ∑ᶠ n, φ n x, hsm, fun x => finsum_nonneg fun n => (hI n x).1, fun r => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_gt r
  refine (K.isCompact (j + 1)).of_isClosed_subset (isClosed_Iic.preimage hsm.continuous)
    fun x hx => ?_
  by_contra hxj
  have h1 : ∀ n ∈ Finset.range (j + 1), φ n x = 1 := fun n hn =>
    h₁ n fun h => hxj (K.subset (Nat.succ_le_of_lt (Finset.mem_range.mp hn) |>.trans le_rfl)
      (interior_subset h))
  have h2 : ((j + 1 : ℕ) : ℝ) ≤ ∑ᶠ n, φ n x := by
    rw [finsum_eq_sum_of_support_subset (fun n => φ n x)
      (s := (hs x).toFinset ∪ Finset.range (j + 1)) (by simp)]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_union_right (s₁ := (hs x).toFinset)) fun n _ _ => (hI n x).1)
    rw [Finset.sum_congr rfl h1]
    simp
  have h3 : ∑ᶠ n, φ n x ≤ r := hx
  push_cast at h2
  linarith

theorem exists_closedEmbedding (M : Type*) [TopologicalSpace M] [T2Space M]
    [SecondCountableTopology M] [ChartedSpace (Fin m → ℝ) M]
    [IsManifold 𝓘(ℝ, Fin m → ℝ) ∞ M] :
    ∃ N : ℕ, ∃ e : M → EuclideanSpace ℝ (Fin N),
      ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) ∞ e ∧ IsClosedEmbedding e ∧
        ∀ x, Injective (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin N)) e x) := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Fin m → ℝ) M
  obtain ⟨h, hh, h0, hprop⟩ := exists_proper_contMDiff (m := m) M
  have hK (i : ℕ) : IsCompact (h ⁻¹' Icc ((i : ℝ) - 1 / 4) (i + 5 / 4)) :=
    (hprop (i + 5 / 4)).of_isClosed_subset (isClosed_Icc.preimage hh.continuous)
      (preimage_mono Icc_subset_Iic_self)
  choose φ hφ using fun i => exists_immersionOn_compact (m := m) (hK i)
  let b (t : ℝ) : ℝ := Real.smoothTransition (8 * t + 2) * Real.smoothTransition (10 - 8 * t)
  have hb : ContDiff ℝ ∞ b :=
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)).mul
      (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))
  have hb1 (t : ℝ) (h₁ : -(1 / 8) ≤ t) (h₂ : t ≤ 9 / 8) : b t = 1 := by
    change Real.smoothTransition _ * Real.smoothTransition _ = 1
    rw [Real.smoothTransition.one_of_one_le (by linarith),
      Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  have hb0 (t : ℝ) (ht : b t ≠ 0) : -(1 / 4) < t ∧ t < 5 / 4 := by
    constructor
    · by_contra hc
      exact ht (by
        change Real.smoothTransition _ * _ = 0
        rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul])
    · by_contra hc
      exact ht (by
        change _ * Real.smoothTransition _ = 0
        rw [Real.smoothTransition.zero_of_nonpos (x := 10 - 8 * t) (by linarith), mul_zero])
  let ρ (i : ℕ) (x : M) : ℝ := b (h x - i)
  have hρ (i : ℕ) : ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ) ∞ (ρ i) :=
    (hb.comp (contDiff_id.sub contDiff_const)).contMDiff.comp hh
  have hsupp (i : ℕ) (x : M) (hx : ρ i x ≠ 0) : (i : ℝ) - 1 / 4 < h x ∧ h x < i + 5 / 4 := by
    have := hb0 _ hx
    constructor <;> linarith [this.1, this.2]
  have hlf (p : ℕ) : LocallyFinite fun k => support fun x => ρ (2 * k + p) x • φ (2 * k + p) x := by
    intro x
    obtain ⟨j, hj⟩ := exists_nat_gt (h x + 1)
    refine ⟨h ⁻¹' Iio (h x + 1), (isOpen_Iio.preimage hh.continuous).mem_nhds
      (show h x < h x + 1 by linarith), (finite_Iio (j + 1)).subset ?_⟩
    rintro k ⟨y, hy, hyx⟩
    have h₁ := (hsupp (2 * k + p) y fun hc => hy (by
      change ρ (2 * k + p) y • φ (2 * k + p) y = 0
      rw [hc, zero_smul])).1
    have h₂ : h y < h x + 1 := hyx
    have h₃ : ((2 * k + p : ℕ) : ℝ) < (j : ℝ) + 1 := by linarith
    have h₄ : 2 * k + p < j + 1 := by exact_mod_cast h₃
    change k < j + 1
    omega
  let S (p : ℕ) (x : M) : EuclideanSpace ℝ (Fin (2 * m + 1)) :=
    ∑ᶠ k, ρ (2 * k + p) x • φ (2 * k + p) x
  have hS (p : ℕ) : ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * m + 1))) ∞ (S p) :=
    contMDiff_finsum (fun k => (hρ _).smul (hφ _).contMDiff) (hlf p)
  have hSloc (i : ℕ) (x : M) (h₁ : (i : ℝ) - 1 / 8 ≤ h x) (h₂ : h x ≤ i + 9 / 8) :
      S (i % 2) x = φ i x := by
    have hi : 2 * (i / 2) + i % 2 = i := by omega
    change ∑ᶠ k, ρ (2 * k + i % 2) x • φ (2 * k + i % 2) x = _
    rw [finsum_eq_single _ (i / 2)]
    · rw [hi]
      have : ρ i x = 1 := hb1 _ (by linarith) (by linarith)
      rw [this, one_smul]
    · intro k hk
      have : ρ (2 * k + i % 2) x = 0 := by
        by_contra hc
        have h₃ := hsupp _ x hc
        rcases lt_or_gt_of_ne hk with hk | hk
        · have : 2 * k + i % 2 + 2 ≤ i := by omega
          have : ((2 * k + i % 2 : ℕ) : ℝ) + 2 ≤ i := by exact_mod_cast this
          linarith [h₃.2]
        · have : i + 2 ≤ 2 * k + i % 2 := by omega
          have : (i : ℝ) + 2 ≤ ((2 * k + i % 2 : ℕ) : ℝ) := by exact_mod_cast this
          linarith [h₃.1]
      rw [this, zero_smul]
  let Φ (x : M) := (S 0 x, S 1 x, h x)
  have hΦ : ContMDiff 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * m + 1)) ×
      EuclideanSpace ℝ (Fin (2 * m + 1)) × ℝ) ∞ Φ :=
    (hS 0).prodMk_space ((hS 1).prodMk_space hh)
  have hfloor (x : M) : (⌊h x⌋₊ : ℝ) ≤ h x ∧ h x < ⌊h x⌋₊ + 1 :=
    ⟨Nat.floor_le (h0 x), Nat.lt_floor_add_one _⟩
  have hsel (x y : M) (i : ℕ) (hxy : Φ x = Φ y) : S (i % 2) x = S (i % 2) y := by
    rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> rw [hi]
    · exact congrArg Prod.fst hxy
    · exact congrArg (fun q => q.2.1) hxy
  have hinj : Injective Φ := by
    intro x y hxy
    have hxy' : h x = h y := congrArg (fun q => q.2.2) hxy
    let i := ⌊h x⌋₊
    have h₁ := hfloor x
    have hx : h x ∈ Icc ((i : ℝ) - 1 / 4) (i + 5 / 4) :=
      ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
    refine (hφ i).injOn hx (show h y ∈ _ from hxy' ▸ hx) ?_
    have ex := hSloc i x (by linarith [h₁.1]) (by linarith [h₁.2])
    have ey := hSloc i y (by rw [← hxy']; linarith [h₁.1]) (by rw [← hxy']; linarith [h₁.2])
    exact ex.symm.trans ((hsel x y i hxy).trans ey)
  have himm (x : M) : Injective (mfderiv 𝓘(ℝ, Fin m → ℝ)
      𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * m + 1)) × EuclideanSpace ℝ (Fin (2 * m + 1)) × ℝ) Φ x) := by
    let i := ⌊h x⌋₊
    have h₁ := hfloor x
    have hx : x ∈ h ⁻¹' Icc ((i : ℝ) - 1 / 4) (i + 5 / 4) :=
      ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
    have hev : S (i % 2) =ᶠ[𝓝 x] φ i := by
      have : h ⁻¹' Ioo ((i : ℝ) - 1 / 8) (i + 9 / 8) ∈ 𝓝 x :=
        (isOpen_Ioo.preimage hh.continuous).mem_nhds
          ⟨by linarith [h₁.1], by linarith [h₁.2]⟩
      filter_upwards [this] with y hy
      exact hSloc i y hy.1.le hy.2.le
    obtain ⟨A, hA⟩ : ∃ A : (EuclideanSpace ℝ (Fin (2 * m + 1)) ×
        EuclideanSpace ℝ (Fin (2 * m + 1)) × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (2 * m + 1)),
        A ∘ Φ = S (i % 2) := by
      rcases Nat.mod_two_eq_zero_or_one i with hi | hi <;> rw [hi]
      · exact ⟨ContinuousLinearMap.fst ℝ _ _, rfl⟩
      · exact ⟨(ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _), rfl⟩
    have hd : A.comp (mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, _) Φ x) =
        mfderiv 𝓘(ℝ, Fin m → ℝ) 𝓘(ℝ, _) (φ i) x := by
      have h₂ := mfderiv_comp (I'' := 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 * m + 1)))) x
        A.differentiableAt.mdifferentiableAt
        (hΦ.mdifferentiableAt (x := x) (by simp))
      rw [hA, A.mfderiv_eq] at h₂
      exact h₂.symm.trans hev.mfderiv_eq
    refine (injective_iff_map_eq_zero _).mpr fun u hu => ?_
    refine (hφ i).injective_mfderiv x hx (Eq.trans ?_ (map_zero _).symm)
    rw [← hd]
    exact (congrArg A hu).trans A.map_zero
  have hproper : IsProperMap Φ := by
    refine isProperMap_iff_isCompact_preimage.mpr ⟨hΦ.continuous, fun C hC => ?_⟩
    obtain ⟨r, hr⟩ := (hC.image (continuous_snd.comp continuous_snd)).bddAbove
    refine (hprop r).of_isClosed_subset (hC.isClosed.preimage hΦ.continuous) fun x hx => ?_
    exact hr ⟨Φ x, hx, rfl⟩
  have hcl : IsClosedEmbedding Φ :=
    IsClosedEmbedding.of_continuous_injective_isClosedMap hΦ.continuous hinj hproper.isClosedMap
  let V := EuclideanSpace ℝ (Fin (2 * m + 1)) × EuclideanSpace ℝ (Fin (2 * m + 1)) × ℝ
  let e : V ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ V)) :=
    ContinuousLinearEquiv.ofFinrankEq finrank_euclideanSpace_fin.symm
  refine ⟨_, e ∘ Φ, e.toDiffeomorph.contMDiff.comp hΦ,
    e.toHomeomorph.isClosedEmbedding.comp hcl, fun x => ?_⟩
  rw [mfderiv_comp x e.differentiableAt.mdifferentiableAt (hΦ.mdifferentiableAt (by simp)),
    e.mfderiv_eq]
  exact e.injective.comp (himm x)

end Novikov.Transversality
