module

public import Novikov.CollapseMap
public import Novikov.OrientationSign

@[expose] public section

noncomputable section

open Set Function Module Filter Matrix
open scoped ContDiff Topology InnerProductSpace Manifold

namespace Novikov

variable {n N k : ℕ}

def splitIndex (hN : N = n + k) : Fin N ≃ Fin n ⊕ Fin k :=
  (finCongr hN).trans finSumFinEquiv.symm

def normalMatrix (hN : N = n + k) (D : (Fin n → ℝ) →L[ℝ] (Fin N → ℝ))
    (A : Matrix (Fin N) (Fin k) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  (fromCols (LinearMap.toMatrix' D.toLinearMap) A).submatrix id (splitIndex hN)

theorem normalMatrix_mulVec (hN : N = n + k) (D : (Fin n → ℝ) →L[ℝ] (Fin N → ℝ))
    (A : Matrix (Fin N) (Fin k) ℝ) (w : Fin N → ℝ) :
    normalMatrix hN D A *ᵥ w = D (w ∘ (splitIndex hN).symm ∘ Sum.inl) +
      A *ᵥ (w ∘ (splitIndex hN).symm ∘ Sum.inr) := by
  rw [normalMatrix, submatrix_mulVec_equiv, fromCols_mulVec, LinearMap.toMatrix'_mulVec]
  rfl

theorem det_normalMatrix_mul (hN : N = n + k) (D : (Fin n → ℝ) →L[ℝ] (Fin N → ℝ))
    (A : Matrix (Fin N) (Fin k) ℝ) (g : Matrix (Fin k) (Fin k) ℝ) :
    (normalMatrix hN D (A * g)).det = (normalMatrix hN D A).det * g.det := by
  have h : normalMatrix hN D (A * g) = normalMatrix hN D A *
      (fromBlocks (1 : Matrix (Fin n) (Fin n) ℝ) 0 0 g).submatrix (splitIndex hN)
        (splitIndex hN) := by
    unfold normalMatrix
    rw [submatrix_mul_equiv, fromCols_mul_fromBlocks]
    simp
  rw [h, det_mul, det_submatrix_equiv_self, det_fromBlocks_zero₁₂, det_one, one_mul]

theorem det_normalMatrix_comp (hN : N = n + k) (D : (Fin n → ℝ) →L[ℝ] (Fin N → ℝ))
    (J : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) (A : Matrix (Fin N) (Fin k) ℝ) :
    (normalMatrix hN (D.comp J) A).det = (normalMatrix hN D A).det * J.det := by
  have h : normalMatrix hN (D.comp J) A = normalMatrix hN D A *
      (fromBlocks (LinearMap.toMatrix' J.toLinearMap) 0 0
        (1 : Matrix (Fin k) (Fin k) ℝ)).submatrix (splitIndex hN) (splitIndex hN) := by
    unfold normalMatrix
    rw [submatrix_mul_equiv, fromCols_mul_fromBlocks]
    simp [LinearMap.toMatrix'_comp]
  rw [h, det_mul, det_submatrix_equiv_self, det_fromBlocks_zero₁₂, det_one, mul_one,
    LinearMap.det_toMatrix']

instance compactSpace_frame (q k : ℕ) : CompactSpace (Frame q k) := by
  refine isCompact_iff_compactSpace.mp ?_
  have hc : IsClosed {A : Matrix (Fin q) (Fin k) ℝ | A.transpose * A = 1} :=
    isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
  refine IsCompact.of_isClosed_subset (isCompact_univ_pi fun _ : Fin q =>
    isCompact_univ_pi fun _ : Fin k => isCompact_Icc (a := (-1 : ℝ)) (b := 1)) hc ?_
  intro A hA i _ j _
  have h : ∑ l, A l j * A l j = 1 := by
    have h := congrFun (congrFun (show A.transpose * A = 1 from hA) j) j
    rwa [Matrix.one_apply_eq] at h
  have hi : A i j * A i j ≤ 1 := h ▸ Finset.single_le_sum
    (f := fun l => A l j * A l j) (fun l _ => mul_self_nonneg _) (Finset.mem_univ i)
  exact abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr hi)

theorem frameProjection_mul_orthogonal {q k : ℕ} (A : Matrix (Fin q) (Fin k) ℝ)
    {g : Matrix (Fin k) (Fin k) ℝ} (hg : g * g.transpose = 1) :
    frameProjection (A * g) = frameProjection A := by
  unfold frameProjection
  rw [← frameMap_mul, ← frameMap_mul, transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc g, hg, Matrix.one_mul]

theorem exists_frame_of_finrank {q k : ℕ} (K : Submodule ℝ (EuclideanSpace ℝ (Fin q)))
    (hK : finrank ℝ K = k) :
    ∃ A : Frame q k, frameProjection A.1 = K.starProjection := by
  let b : OrthonormalBasis (Fin k) ℝ K := (stdOrthonormalBasis ℝ K).reindex (finCongr hK)
  let A : Matrix (Fin q) (Fin k) ℝ := Matrix.of fun i j => (b j).1 i
  have hA : A.transpose * A = 1 := by
    ext j l
    have h := orthonormal_iff_ite.mp b.orthonormal j l
    rw [Submodule.coe_inner, PiLp.inner_apply] at h
    rw [Matrix.one_apply, ← h, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun i _ => by
      simp [A, mul_comm]
  have hsum (c : EuclideanSpace ℝ (Fin k)) : frameMap A c = ∑ j, c j • (b j).1 := by
    ext i
    simp [frameMap, A, Matrix.mulVec, dotProduct, mul_comm]
  have hmem (c : EuclideanSpace ℝ (Fin k)) : frameMap A c ∈ K := by
    rw [hsum]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (b j).2
  refine ⟨⟨A, hA⟩, ContinuousLinearMap.ext fun v => ?_⟩
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hmem _) fun w hw => ?_).symm
  have hw' : w = frameMap A (WithLp.toLp 2 fun j => b.repr ⟨w, hw⟩ j) := by
    rw [hsum]
    have h := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩)
    rw [Submodule.coe_sum] at h
    exact h.symm
  rw [hw', ← ContinuousLinearMap.adjoint_inner_left, map_sub, adjoint_frameMap]
  change ⟪frameMap A.transpose v - (frameMap A.transpose).comp
    ((frameMap A).comp (frameMap A.transpose)) v, _⟫_ℝ = 0
  rw [← ContinuousLinearMap.comp_assoc, ← frameMap_mul A.transpose A, hA, frameMap_one,
    ContinuousLinearMap.id_comp, sub_self, inner_zero_left]

namespace TubularEmbedding

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Fin n → ℝ) M]
  (T : TubularEmbedding M n N)

def chartDerivative (e : OpenPartialHomeomorph M (Fin n → ℝ)) (z : M) :
    (Fin n → ℝ) →L[ℝ] (Fin N → ℝ) :=
  fderiv ℝ (T.embed ∘ e.symm) (e z)

theorem contDiffOn_embed_symm {e : OpenPartialHomeomorph M (Fin n → ℝ)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) ∞ M) :
    ContDiffOn ℝ ∞ (T.embed ∘ e.symm) e.target :=
  contMDiffOn_iff_contDiffOn.mp
    (T.contMDiff_embed.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas he))

theorem proj_embed (x : M) : T.proj (T.embed x) = x := by
  refine T.isEmbedding.injective ?_
  rw [T.embed_proj _ (T.embed_mem_neighbourhood x), T.retraction_embed]

theorem differentiableAt_embed_symm {e : OpenPartialHomeomorph M (Fin n → ℝ)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) ∞ M) {z : M} (hz : z ∈ e.source) :
    DifferentiableAt ℝ (T.embed ∘ e.symm) (e z) :=
  ((T.contDiffOn_embed_symm he).contDiffAt
    (e.open_target.mem_nhds (e.map_source hz))).differentiableAt (by simp)

theorem injective_chartDerivative {e : OpenPartialHomeomorph M (Fin n → ℝ)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) ∞ M) {z : M} (hz : z ∈ e.source) :
    Injective (T.chartDerivative e z) := by
  have hf := T.differentiableAt_embed_symm he hz
  have hfz : (T.embed ∘ e.symm) (e z) = T.embed z := congrArg T.embed (e.left_inv hz)
  have hg : DifferentiableAt ℝ (e ∘ T.proj) ((T.embed ∘ e.symm) (e z)) := by
    rw [hfz]
    have h : ContMDiffOn 𝓘(ℝ, Fin N → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ (e ∘ T.proj)
        (T.neighbourhood ∩ T.proj ⁻¹' e.source) :=
      (contMDiffOn_of_mem_maximalAtlas he).comp (T.contMDiffOn_proj.mono inter_subset_left)
        inter_subset_right
    refine ((contMDiffOn_iff_contDiffOn.mp h).contDiffAt ?_).differentiableAt (by simp)
    refine (T.contMDiffOn_proj.continuousOn.isOpen_inter_preimage T.isOpen_neighbourhood
      e.open_source).mem_nhds ⟨T.embed_mem_neighbourhood z, ?_⟩
    change T.proj (T.embed z) ∈ e.source
    rwa [T.proj_embed]
  have hid : (e ∘ T.proj) ∘ (T.embed ∘ e.symm) =ᶠ[𝓝 (e z)] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hz)] with u hu
    change e (T.proj (T.embed (e.symm u))) = u
    rw [T.proj_embed, e.right_inv hu]
  have h : (fderiv ℝ (e ∘ T.proj) ((T.embed ∘ e.symm) (e z))).comp (T.chartDerivative e z) =
      ContinuousLinearMap.id ℝ (Fin n → ℝ) := by
    rw [chartDerivative, ← fderiv_comp (e z) hg hf, hid.fderiv_eq, fderiv_id]
  intro u v huv
  have h₁ := DFunLike.congr_fun h u
  have h₂ := DFunLike.congr_fun h v
  rw [ContinuousLinearMap.comp_apply, huv] at h₁
  exact h₁.symm.trans h₂

theorem range_chartDerivative {e : OpenPartialHomeomorph M (Fin n → ℝ)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) ∞ M) {z : M} (hz : z ∈ e.source) :
    LinearMap.range (T.chartDerivative e z).toLinearMap =
      LinearMap.range (fderiv ℝ T.retraction (T.embed z)).toLinearMap := by
  have hf := T.differentiableAt_embed_symm he hz
  have hfz : (T.embed ∘ e.symm) (e z) = T.embed z := congrArg T.embed (e.left_inv hz)
  have hr : DifferentiableAt ℝ T.retraction ((T.embed ∘ e.symm) (e z)) := by
    rw [hfz]
    exact (T.contDiffOn_retraction.contDiffAt
      (T.isOpen_neighbourhood.mem_nhds (T.embed_mem_neighbourhood z))).differentiableAt (by simp)
  have hrf : T.retraction ∘ (T.embed ∘ e.symm) = T.embed ∘ e.symm :=
    funext fun u => T.retraction_embed (e.symm u)
  have h : (fderiv ℝ T.retraction (T.embed z)).comp (T.chartDerivative e z) =
      T.chartDerivative e z := by
    have h := fderiv_comp (e z) hr hf
    rw [hrf, hfz] at h
    exact h.symm
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨u, rfl⟩
    exact ⟨T.chartDerivative e z u, DFunLike.congr_fun h u⟩
  · rw [LinearMap.finrank_range_of_inj (T.injective_chartDerivative he hz), T.finrank_tangent,
      finrank_fin_fun]

theorem det_normalMatrix_ne_zero (hN : N = n + k) {e : OpenPartialHomeomorph M (Fin n → ℝ)}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) ∞ M) {z : M} (hz : z ∈ e.source)
    (A : Frame N k) (hA : frameProjection A.1 = T.normalProjection (T.embed z)) :
    (normalMatrix hN (T.chartDerivative e z) A.1).det ≠ 0 := by
  intro h0
  obtain ⟨w, hw, h⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  rw [normalMatrix_mulVec] at h
  let u := w ∘ (splitIndex hN).symm ∘ Sum.inl
  let v := w ∘ (splitIndex hN).symm ∘ Sum.inr
  change T.chartDerivative e z u + A.1 *ᵥ v = 0 at h
  let K := (LinearMap.range (T.derivative (T.embed z)).toLinearMap)ᗮ
  let a : EuclideanSpace ℝ (Fin N) := toVector (T.chartDerivative e z u)
  let b : EuclideanSpace ℝ (Fin N) := frameMap A.1 (WithLp.toLp 2 v)
  have hab : a + b = 0 := by
    have hb : b = toVector (A.1 *ᵥ v) := rfl
    rw [hb, show a = toVector (T.chartDerivative e z u) from rfl, ← map_add, h, map_zero]
  have hb : b ∈ K := by
    refine (Submodule.starProjection_eq_self_iff (K := K)).mp ?_
    rw [← T.normalProjection_eq (T.embed z) z (T.retraction_embed z).symm, ← hA]
    exact frameProjection_frameMap A.2 _
  have ha : a ∈ LinearMap.range (T.derivative (T.embed z)).toLinearMap := by
    have hu : T.chartDerivative e z u ∈
        LinearMap.range (fderiv ℝ T.retraction (T.embed z)).toLinearMap := by
      rw [← T.range_chartDerivative he hz]
      exact ⟨u, rfl⟩
    obtain ⟨t, ht⟩ := hu
    refine ⟨toVector t, ?_⟩
    change toVector (fderiv ℝ T.retraction (T.embed z) (toVector.symm (toVector t))) = a
    rw [ContinuousLinearEquiv.symm_apply_apply]
    exact congrArg toVector ht
  have hinner : ⟪a, b⟫_ℝ = 0 := Submodule.inner_right_of_mem_orthogonal ha hb
  have hb0 : b = 0 := by
    refine (inner_self_eq_zero (𝕜 := ℝ)).mp ?_
    have h₁ : a = -b := eq_neg_of_add_eq_zero_left hab
    rwa [h₁, inner_neg_left, neg_eq_zero] at hinner
  have ha0 : a = 0 := by rwa [hb0, add_zero] at hab
  have hv : v = 0 := by
    have h₁ : ‖b‖ = ‖WithLp.toLp 2 v‖ := norm_frameMap A.2 _
    rw [hb0, norm_zero, eq_comm, norm_eq_zero] at h₁
    exact congrArg WithLp.ofLp h₁
  have hu : u = 0 := by
    refine T.injective_chartDerivative he hz ?_
    rw [map_zero]
    exact toVector.injective (ha0.trans (map_zero _).symm)
  refine hw (funext fun i => ?_)
  obtain ⟨j, rfl⟩ := (splitIndex hN).symm.surjective i
  cases j with
  | inl j => exact congrFun hu j
  | inr j => exact congrFun hv j

theorem exists_normalOrientation [T2Space M] (hN : N = n + k) (hk : 0 < k)
    (c : M → OpenPartialHomeomorph M (Fin n → ℝ)) (s : M → ℤ)
    (hc : ∀ x, x ∈ (c x).source)
    (hatlas : ∀ x, c x ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) ∞ M)
    (hs : ∀ x, IsUnit (s x))
    (hcoh : ∀ x y z, z ∈ (c x).source → z ∈ (c y).source →
      0 < (s x : ℝ) * s y * (fderiv ℝ ((c x).symm.trans (c y)) (c x z)).det) :
    ∃ γ : C(M, OrientedPlane N k),
      (∀ x, (γ x).projection = T.normalProjection (T.embed x)) ∧
      ∀ x z, z ∈ (c x).source → ∀ A : Frame N k, γ z = Quotient.mk (frameSetoid N k) A ↔
        frameProjection A.1 = T.normalProjection (T.embed z) ∧
          0 < (s x : ℝ) * (normalMatrix hN (T.chartDerivative (c x) z) A.1).det := by
  have hss (x : M) : (s x : ℝ) * s x = 1 := by exact_mod_cast Int.isUnit_mul_self (hs x)
  have hs0 (x : M) : (s x : ℝ) ≠ 0 := by
    intro h
    have h₁ := hss x
    rw [h, mul_zero] at h₁
    exact zero_ne_one h₁
  have hchange (x y z : M) (hx : z ∈ (c x).source) (hy : z ∈ (c y).source) (A : Frame N k) :
      ∃ r : ℝ, 0 < r ∧ (s x : ℝ) * (normalMatrix hN (T.chartDerivative (c x) z) A.1).det =
        r * ((s y : ℝ) * (normalMatrix hN (T.chartDerivative (c y) z) A.1).det) := by
    let τ := (c x).symm.trans (c y)
    have hp : c x z ∈ τ.source := ⟨(c x).map_source hx, by
      change (c x).symm (c x z) ∈ (c y).source
      rwa [(c x).left_inv hx]⟩
    have hτp : τ (c x z) = c y z := congrArg (c y) ((c x).left_inv hx)
    have hτ : DifferentiableAt ℝ τ (c x z) := by
      have h : ContMDiffOn 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ τ τ.source :=
        (contMDiffOn_of_mem_maximalAtlas (hatlas y)).comp
          ((contMDiffOn_symm_of_mem_maximalAtlas (hatlas x)).mono fun u hu => hu.1)
          fun u hu => hu.2
      exact ((contMDiffOn_iff_contDiffOn.mp h).contDiffAt
        (τ.open_source.mem_nhds hp)).differentiableAt (by simp)
    have heq : T.embed ∘ (c x).symm =ᶠ[𝓝 (c x z)] (T.embed ∘ (c y).symm) ∘ τ := by
      filter_upwards [τ.open_source.mem_nhds hp] with u hu
      exact (congrArg T.embed
        ((c y).left_inv (show (c x).symm u ∈ (c y).source from hu.2))).symm
    have hD : T.chartDerivative (c x) z =
        (T.chartDerivative (c y) z).comp (fderiv ℝ τ (c x z)) := by
      have hf := T.differentiableAt_embed_symm (hatlas y) hy
      rw [← hτp] at hf
      rw [chartDerivative, heq.fderiv_eq, fderiv_comp (c x z) hf hτ, hτp]
      rfl
    refine ⟨(s x : ℝ) * s y * (fderiv ℝ τ (c x z)).det, hcoh x y z hx hy, ?_⟩
    rw [hD, det_normalMatrix_comp]
    linear_combination (-(s x : ℝ) * (fderiv ℝ τ (c x z)).det *
      (normalMatrix hN (T.chartDerivative (c y) z) A.1).det) * hss y
  let Q (z : M) (A : Frame N k) : Prop :=
    frameProjection A.1 = T.normalProjection (T.embed z) ∧
      0 < (s z : ℝ) * (normalMatrix hN (T.chartDerivative (c z) z) A.1).det
  have hQiff (x z : M) (hz : z ∈ (c x).source) (A : Frame N k) :
      Q z A ↔ frameProjection A.1 = T.normalProjection (T.embed z) ∧
        0 < (s x : ℝ) * (normalMatrix hN (T.chartDerivative (c x) z) A.1).det := by
    obtain ⟨r, hr, h⟩ := hchange x z z hz (hc z) A
    exact and_congr_right fun _ => by rw [h, mul_pos_iff_of_pos_left hr]
  have hex (z : M) : ∃ A : Frame N k, Q z A := by
    have hrank : finrank ℝ (LinearMap.range (T.derivative (T.embed z)).toLinearMap)ᗮ = k := by
      have h := (LinearMap.range (T.derivative (T.embed z)).toLinearMap).finrank_add_finrank_orthogonal
      rw [T.finrank_range_derivative, finrank_euclideanSpace_fin] at h
      omega
    obtain ⟨A, hA⟩ := exists_frame_of_finrank _ hrank
    rw [← T.normalProjection_eq (T.embed z) z (T.retraction_embed z).symm] at hA
    have h0 := mul_ne_zero (hs0 z) (T.det_normalMatrix_ne_zero hN (hatlas z) (hc z) A hA)
    rcases lt_or_gt_of_ne h0 with hlt | hgt
    · let g : Matrix (Fin k) (Fin k) ℝ := diagonal (Function.update 1 ⟨0, hk⟩ (-1))
      have hg : g * g.transpose = 1 := by
        rw [diagonal_transpose, diagonal_mul_diagonal, ← diagonal_one]
        refine congrArg diagonal (funext fun i => ?_)
        rcases eq_or_ne i ⟨0, hk⟩ with rfl | hi
        · simp
        · simp [Function.update_of_ne hi]
      have hgdet : g.det = -1 := by
        rw [det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ _)]
        simp
      have hAg : (A.1 * g).transpose * (A.1 * g) = 1 := by
        rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.1.transpose, A.2,
          Matrix.one_mul]
        exact mul_eq_one_comm.mp hg
      refine ⟨⟨A.1 * g, hAg⟩, (frameProjection_mul_orthogonal A.1 hg).trans hA, ?_⟩
      change 0 < (s z : ℝ) * (normalMatrix hN (T.chartDerivative (c z) z) (A.1 * g)).det
      rw [det_normalMatrix_mul, hgdet]
      linarith
    · exact ⟨A, hA, hgt⟩
  choose A hA using hex
  have hclass (z : M) (B : Frame N k) :
      Quotient.mk (frameSetoid N k) (A z) = Quotient.mk (frameSetoid N k) B ↔ Q z B := by
    constructor
    · intro h
      obtain ⟨g, hg, hB⟩ := Quotient.exact h
      have hg' := mem_specialOrthogonalGroup_iff.mp hg
      have hgg := (mem_orthogonalGroup_iff (Fin k) ℝ).mp hg'.1
      refine ⟨?_, ?_⟩
      · rw [hB, frameProjection_mul_orthogonal _ hgg]
        exact (hA z).1
      · rw [hB, det_normalMatrix_mul, hg'.2, mul_one]
        exact (hA z).2
    · intro hB
      let g := (A z).1.transpose * B.1
      have hAg : (A z).1 * g = B.1 := by
        have h : frameMap ((A z).1 * g) = frameMap B.1 := by
          have hp : frameMap ((A z).1 * g) = (frameProjection (A z).1).comp (frameMap B.1) := by
            unfold frameProjection
            rw [← frameMap_mul, ← frameMap_mul, Matrix.mul_assoc]
          rw [hp, (hA z).1, ← hB.1]
          exact ContinuousLinearMap.ext fun v => frameProjection_frameMap B.2 v
        exact (Matrix.toEuclideanLin (𝕜 := ℝ)).injective
          (LinearMap.toContinuousLinearMap.injective h)
      have hgg : g.transpose * g = 1 := by
        rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, hAg, B.2]
      have hgdet : g.det = 1 := by
        have h₁ : g.det * g.det = 1 := by
          have h := congrArg det hgg
          rwa [det_mul, det_transpose, det_one] at h
        have h₂ := hB.2
        rw [← hAg, det_normalMatrix_mul, ← mul_assoc] at h₂
        have h₃ := pos_of_mul_pos_right h₂ (hA z).2.le
        rcases mul_self_eq_one_iff.mp h₁ with h | h
        · exact h
        · rw [h] at h₃
          norm_num at h₃
      exact Quotient.sound (s := frameSetoid N k) ⟨g, mem_specialOrthogonalGroup_iff.mpr
        ⟨(mem_orthogonalGroup_iff' (Fin k) ℝ).mpr hgg, hgdet⟩, hAg.symm⟩
  let γ (z : M) : OrientedPlane N k := Quotient.mk (frameSetoid N k) (A z)
  let S : Set (M × Frame N k) := {p | frameProjection p.2.1 = T.normalProjection (T.embed p.1) ∧
    0 ≤ (s p.1 : ℝ) * (normalMatrix hN (T.chartDerivative (c p.1) p.1) p.2.1).det}
  have hSQ (p : M × Frame N k) : p ∈ S ↔ Q p.1 p.2 := by
    refine ⟨fun h => ⟨h.1, lt_of_le_of_ne h.2 ?_⟩, fun h => ⟨h.1, h.2.le⟩⟩
    exact (mul_ne_zero (hs0 p.1)
      (T.det_normalMatrix_ne_zero hN (hatlas p.1) (hc p.1) p.2 h.1)).symm
  have hPc : Continuous fun z => T.normalProjection (T.embed z) :=
    T.contDiffOn_normalProjection.continuousOn.comp_continuous T.isEmbedding.continuous
      T.embed_mem_neighbourhood
  have hS : IsClosed S := by
    refine isClosed_of_closure_subset fun p hp => ?_
    have hproj : IsClosed {p : M × Frame N k |
        frameProjection p.2.1 = T.normalProjection (T.embed p.1)} :=
      isClosed_eq (continuous_frameProjection.comp (continuous_subtype_val.comp continuous_snd))
        (hPc.comp continuous_fst)
    refine ⟨hproj.closure_subset_iff.mpr (fun _ h => h.1) hp, ?_⟩
    let e := c p.1
    let f (q : M × Frame N k) : ℝ :=
      (s p.1 : ℝ) * (normalMatrix hN (T.chartDerivative e q.1) q.2.1).det
    have hD : ContinuousAt (fun z => T.chartDerivative e z) p.1 := by
      have h₁ : ContinuousAt (fderiv ℝ (T.embed ∘ e.symm)) (e p.1) :=
        ((T.contDiffOn_embed_symm (hatlas p.1)).continuousOn_fderiv_of_isOpen e.open_target
          (by simp)).continuousAt (e.open_target.mem_nhds (e.map_source (hc p.1)))
      exact h₁.comp (e.continuousAt (hc p.1))
    have hf : ContinuousAt f p := by
      have hD' : ContinuousAt (fun q : M × Frame N k => T.chartDerivative e q.1) p :=
        hD.comp continuousAt_fst
      have hmat : ContinuousAt (fun q : M × Frame N k =>
          normalMatrix hN (T.chartDerivative e q.1) q.2.1) p := by
        refine continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => ?_
        unfold normalMatrix
        simp only [submatrix_apply, id_eq]
        cases splitIndex hN j with
        | inl l =>
          simp only [fromCols_apply_inl, LinearMap.toMatrix'_apply]
          exact (continuous_apply i).continuousAt.comp (hD'.clm_apply continuousAt_const)
        | inr l =>
          simp only [fromCols_apply_inr]
          exact ((continuous_subtype_val.comp continuous_snd).matrix_elem i l).continuousAt
      exact continuousAt_const.mul
        ((continuous_id.matrix_det).continuousAt.comp hmat)
    have hfreq : ∃ᶠ q in 𝓝 p, 0 ≤ f q := by
      have hsource : ∀ᶠ q : M × Frame N k in 𝓝 p, q.1 ∈ e.source :=
        continuousAt_fst.preimage_mem_nhds (e.open_source.mem_nhds (hc p.1))
      refine ((mem_closure_iff_frequently.mp hp).and_eventually hsource).mono fun q hq => ?_
      obtain ⟨r, hr, h⟩ := hchange q.1 p.1 q.1 (hc q.1) hq.2 q.2
      have h₁ := hq.1.2
      rw [h] at h₁
      exact nonneg_of_mul_nonneg_right h₁ hr
    exact isClosed_Ici.mem_of_frequently_of_tendsto hfreq hf
  have hγ : Continuous γ := by
    refine continuous_iff_isClosed.mpr fun C hC => ?_
    have h : γ ⁻¹' C = Prod.fst '' (S ∩ Prod.snd ⁻¹' (Quotient.mk (frameSetoid N k) ⁻¹' C)) := by
      ext z
      constructor
      · intro hz
        exact ⟨(z, A z), ⟨(hSQ (z, A z)).mpr (hA z), hz⟩, rfl⟩
      · rintro ⟨⟨z', B⟩, ⟨hB, hBC⟩, rfl⟩
        have h := (hclass z' B).mpr ((hSQ (z', B)).mp hB)
        change Quotient.mk (frameSetoid N k) (A z') ∈ C
        rw [h]
        exact hBC
    rw [h]
    exact isClosedMap_fst_of_compactSpace _
      (hS.inter ((hC.preimage continuous_quotient_mk').preimage continuous_snd))
  refine ⟨⟨γ, hγ⟩, fun x => (hA x).1, fun x z hz B => ?_⟩
  exact (hclass z B).trans (hQiff x z hz B)

end TubularEmbedding

end Novikov
