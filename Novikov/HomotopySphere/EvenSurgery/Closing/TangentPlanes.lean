module

public import Novikov.HomotopySphere.EvenSurgery.Closing.Planes
public import Novikov.HomotopySphere.EvenSurgery.Closing.Puncture
public import Novikov.CollapseMap

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Module Novikov.PontryaginDef Novikov.ThomSpace
open Novikov.Serre
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (closedModel CompactManifold)

section Stab

variable {n Q s : ℕ}

def blockMatrix {a b c d : ℕ} (A : Matrix (Fin a) (Fin c) ℝ) (D : Matrix (Fin b) (Fin d) ℝ) :
    Matrix (Fin (a + b)) (Fin (c + d)) ℝ :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 D)

theorem blockMatrix_mul {a b c d e f : ℕ} (A : Matrix (Fin a) (Fin c) ℝ)
    (D : Matrix (Fin b) (Fin d) ℝ) (A' : Matrix (Fin c) (Fin e) ℝ)
    (D' : Matrix (Fin d) (Fin f) ℝ) :
    blockMatrix A D * blockMatrix A' D' = blockMatrix (A * A') (D * D') := by
  unfold blockMatrix
  rw [reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv, fromBlocks_multiply]
  simp

theorem blockMatrix_transpose {a b c d : ℕ} (A : Matrix (Fin a) (Fin c) ℝ)
    (D : Matrix (Fin b) (Fin d) ℝ) : (blockMatrix A D)ᵀ = blockMatrix Aᵀ Dᵀ := by
  unfold blockMatrix
  rw [transpose_reindex, fromBlocks_transpose, transpose_zero, transpose_zero]

theorem blockMatrix_one {a b : ℕ} :
    blockMatrix (1 : Matrix (Fin a) (Fin a) ℝ) (1 : Matrix (Fin b) (Fin b) ℝ) = 1 := by
  unfold blockMatrix
  rw [fromBlocks_one, reindex_apply, submatrix_one_equiv]

theorem one_sub_blockMatrix {a b : ℕ} (A : Matrix (Fin a) (Fin a) ℝ)
    (D : Matrix (Fin b) (Fin b) ℝ) : 1 - blockMatrix A D = blockMatrix (1 - A) (1 - D) := by
  rw [← blockMatrix_one]
  unfold blockMatrix
  refine congrArg (reindex finSumFinEquiv finSumFinEquiv (α := ℝ)) (?_ : fromBlocks 1 0 0 1 -
    fromBlocks A 0 0 D = fromBlocks (1 - A) 0 0 (1 - D))
  rw [sub_eq_add_neg, fromBlocks_neg, fromBlocks_add]
  simp only [neg_zero, add_zero, ← sub_eq_add_neg]

theorem blockMatrix_mulVec {a b c d : ℕ} (A : Matrix (Fin a) (Fin c) ℝ)
    (D : Matrix (Fin b) (Fin d) ℝ) (z : Fin (c + d) → ℝ) :
    blockMatrix A D *ᵥ z =
      Fin.append (A *ᵥ (z ∘ Fin.castAdd d)) (D *ᵥ (z ∘ Fin.natAdd c)) := by
  funext i
  unfold blockMatrix
  rw [reindex_apply, submatrix_mulVec_equiv, fromBlocks_mulVec]
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left, Function.comp_apply, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]
    simp only [zero_mulVec, add_zero]
    rfl
  · rw [Fin.append_right, Function.comp_apply, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]
    simp only [zero_mulVec, zero_add]
    rfl

theorem continuous_blockMatrix {X : Type*} [TopologicalSpace X] {a b c d : ℕ}
    {A : X → Matrix (Fin a) (Fin c) ℝ} (hA : Continuous A) (D : Matrix (Fin b) (Fin d) ℝ) :
    Continuous fun x => blockMatrix (A x) D :=
  (hA.matrix_fromBlocks continuous_const continuous_const continuous_const).matrix_submatrix _ _

theorem continuousOn_blockMatrix {X : Type*} [TopologicalSpace X] {a b c d : ℕ}
    {A : X → Matrix (Fin a) (Fin c) ℝ} {U : Set X} (hA : ContinuousOn A U)
    (D : Matrix (Fin b) (Fin d) ℝ) : ContinuousOn (fun x => blockMatrix (A x) D) U := by
  rw [continuousOn_iff_continuous_domRestrict] at hA ⊢
  exact continuous_blockMatrix hA D

theorem injective_blockMatrix_one {L : Matrix (Fin Q) (Fin n) ℝ} (hL : Injective L.mulVec) :
    Injective (blockMatrix L (1 : Matrix (Fin s) (Fin s) ℝ)).mulVec := fun x y h => by
  rw [blockMatrix_mulVec, blockMatrix_mulVec, one_mulVec, one_mulVec] at h
  have h1 := hL (funext fun i => by
    simpa only [Fin.append_left] using congrFun h (Fin.castAdd s i))
  have h2 : x ∘ Fin.natAdd n = y ∘ Fin.natAdd n := funext fun i => by
    simpa only [Fin.append_right] using congrFun h (Fin.natAdd Q i)
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · exact congrFun h1 i
  · exact congrFun h2 i

def normalMatrix (L : Matrix (Fin Q) (Fin n) ℝ) : Matrix (Fin Q) (Fin Q) ℝ :=
  1 - L * (Lᵀ * L)⁻¹ * Lᵀ

theorem planeOperator_orientedComplement_gram {q k r : ℕ} (h : r + k = q) (hk : 0 < k)
    {B : Matrix (Fin q) (Fin r) ℝ} (hB : Injective B.mulVec) :
    planeOperator true (orientedComplement h hk B hB) = normalMatrix B := by
  obtain ⟨A, hA⟩ := exists_isOrientedComplement h hk hB
  rw [orientedComplement_eq h hk hB hA, planeOperator_true, normalMatrix, eq_sub_iff_add_eq]
  have zero : A.1ᵀ * B = 0 := by
    have := congrArg Matrix.transpose hA.orthogonal
    rwa [transpose_mul, transpose_transpose, transpose_zero] at this
  have gram : Bᵀ * B * (Bᵀ * B)⁻¹ = 1 :=
    mul_nonsing_inv _ (det_transpose_mul_self_ne_zero hB).isUnit
  have gram' : (Bᵀ * B)⁻¹ * (Bᵀ * B) = 1 :=
    nonsing_inv_mul _ (det_transpose_mul_self_ne_zero hB).isUnit
  have unit : (joinedMatrix h B A.1).det ≠ 0 := hA.det_pos.ne'
  have fixed : (A.1 * A.1ᵀ + B * (Bᵀ * B)⁻¹ * Bᵀ) * joinedMatrix h B A.1 =
      joinedMatrix h B A.1 := by
    have left : (A.1 * A.1ᵀ + B * (Bᵀ * B)⁻¹ * Bᵀ) * B = B := by
      rw [Matrix.add_mul, Matrix.mul_assoc, zero, Matrix.mul_zero, zero_add, Matrix.mul_assoc,
        Matrix.mul_assoc, gram', Matrix.mul_one]
    have right : (A.1 * A.1ᵀ + B * (Bᵀ * B)⁻¹ * Bᵀ) * A.1 = A.1 := by
      rw [Matrix.add_mul, Matrix.mul_assoc, A.2, Matrix.mul_one, Matrix.mul_assoc,
        hA.orthogonal, Matrix.mul_zero, add_zero]
    unfold joinedMatrix
    set e := finSumFinEquiv.trans (finCongr h) with he
    have columns : (A.1 * A.1ᵀ + B * (Bᵀ * B)⁻¹ * Bᵀ) * fromCols B A.1 = fromCols B A.1 := by
      rw [mul_fromCols, left, right]
    exact (Eq.trans (by rfl) (congrArg (fun m => m.submatrix id e.symm) columns))
  have := congrArg (· * (joinedMatrix h B A.1)⁻¹) fixed
  simpa only [Matrix.mul_assoc, mul_nonsing_inv _ unit.isUnit, Matrix.mul_one] using this

theorem normalMatrix_blockMatrix_one {L : Matrix (Fin Q) (Fin n) ℝ} (hL : Injective L.mulVec) :
    normalMatrix (blockMatrix L (1 : Matrix (Fin s) (Fin s) ℝ)) =
      blockMatrix (normalMatrix L) (0 : Matrix (Fin s) (Fin s) ℝ) := by
  have unit := (det_transpose_mul_self_ne_zero hL).isUnit
  have inverse : (blockMatrix (Lᵀ * L) (1 : Matrix (Fin s) (Fin s) ℝ))⁻¹ =
      blockMatrix (Lᵀ * L)⁻¹ 1 := by
    refine inv_eq_right_inv ?_
    rw [blockMatrix_mul, mul_nonsing_inv _ unit, Matrix.one_mul, blockMatrix_one]
  unfold normalMatrix
  rw [blockMatrix_transpose, blockMatrix_mul, transpose_one, Matrix.one_mul, inverse,
    blockMatrix_mul, blockMatrix_mul, one_sub_blockMatrix, Matrix.one_mul, Matrix.one_mul,
    sub_self]

theorem normalMatrix_mul {r : ℕ} {B : Matrix (Fin Q) (Fin r) ℝ} (hB : Injective B.mulVec)
    {G : Matrix (Fin r) (Fin r) ℝ} (hG : G.det ≠ 0) :
    normalMatrix (B * G) = normalMatrix B := by
  have unit := (det_transpose_mul_self_ne_zero hB).isUnit
  have inverse : ((B * G)ᵀ * (B * G))⁻¹ = G⁻¹ * (Bᵀ * B)⁻¹ * (Gᵀ)⁻¹ := by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Bᵀ, Matrix.mul_inv_rev,
      Matrix.mul_inv_rev]
  have h1 : G * G⁻¹ = 1 := mul_nonsing_inv _ hG.isUnit
  have h2 : (Gᵀ)⁻¹ * Gᵀ = 1 := nonsing_inv_mul _ (by rw [det_transpose]; exact hG.isUnit)
  unfold normalMatrix
  rw [inverse, transpose_mul]
  refine congrArg (1 - ·) ?_
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc G, h1, Matrix.one_mul, ← Matrix.mul_assoc (Gᵀ)⁻¹, h2, Matrix.one_mul]

theorem toEuclidean_normalMatrix {L : Matrix (Fin Q) (Fin n) ℝ} (hL : Injective L.mulVec)
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin Q)))
    (hK : ∀ v, v ∈ K ↔ ∃ a, WithLp.ofLp v = L *ᵥ a) :
    (Matrix.toEuclideanLin (normalMatrix L)).toContinuousLinearMap = Kᗮ.starProjection := by
  refine ContinuousLinearMap.ext fun v => ?_
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := Kᗮ) ?_ fun w hw => ?_).symm
  · rw [Submodule.mem_orthogonal]
    intro u hu
    obtain ⟨a, ha⟩ := (hK u).mp hu
    have zero : Lᵀ *ᵥ (normalMatrix L *ᵥ WithLp.ofLp v) = 0 := by
      rw [mulVec_mulVec, normalMatrix, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, mul_nonsing_inv _ (det_transpose_mul_self_ne_zero hL).isUnit,
        Matrix.one_mul, sub_self, zero_mulVec]
    change inner ℝ u (WithLp.toLp 2 (normalMatrix L *ᵥ WithLp.ofLp v)) = 0
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, ha, dotProduct_comm,
      mulVec_transpose] at *
    rw [dotProduct_comm, dotProduct_mulVec, zero, zero_dotProduct]
  · have inside : v - WithLp.toLp 2 (normalMatrix L *ᵥ WithLp.ofLp v) ∈ K := by
      refine (hK _).mpr ⟨(Lᵀ * L)⁻¹ *ᵥ (Lᵀ *ᵥ WithLp.ofLp v), ?_⟩
      change WithLp.ofLp v - normalMatrix L *ᵥ WithLp.ofLp v = _
      rw [normalMatrix, sub_mulVec, one_mulVec, sub_sub_cancel, ← mulVec_mulVec, ← mulVec_mulVec]
    exact Submodule.inner_right_of_mem_orthogonal inside hw

end Stab

section Tangent

variable {Q : ℕ} {M : Type*} [TopologicalSpace M]

def derivativeRange (n : ℕ) [ChartedSpace (Fin n → ℝ) M] (f : M → Fin Q → ℝ) (x : M) :
    Submodule ℝ (Fin Q → ℝ) :=
  LinearMap.range (show (Fin n → ℝ) →L[ℝ] (Fin Q → ℝ) from
    mfderiv (closedModel n) 𝓘(ℝ, Fin Q → ℝ) f x).toLinearMap

structure IsStableTangent (n s : ℕ) [ChartedSpace (Fin n → ℝ) M] (f : M → Fin Q → ℝ) (x : M)
    (A : Matrix (Fin (Q + s)) (Fin (n + s)) ℝ) : Prop where
  factor : ∃ (L : Matrix (Fin Q) (Fin n) ℝ) (K : Matrix (Fin (n + s)) (Fin (n + s)) ℝ),
    K.det ≠ 0 ∧ Injective L.mulVec ∧ LinearMap.range L.mulVecLin = derivativeRange n f x ∧
      A = blockMatrix L (1 : Matrix (Fin s) (Fin s) ℝ) * K

namespace IsStableTangent

variable {n s : ℕ} [ChartedSpace (Fin n → ℝ) M] {f : M → Fin Q → ℝ} {x : M}
  {A : Matrix (Fin (Q + s)) (Fin (n + s)) ℝ}

theorem injective (h : IsStableTangent n s f x A) : Injective A.mulVec := by
  obtain ⟨L, K, hK, hL, -, rfl⟩ := h.factor
  intro a b hab
  rw [← mulVec_mulVec, ← mulVec_mulVec] at hab
  exact mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det K).mpr hK.isUnit)
    (injective_blockMatrix_one hL hab)

theorem det_transpose_mul_ne_zero (h : IsStableTangent n s f x A)
    {L' : Matrix (Fin Q) (Fin n) ℝ} (hL' : Injective L'.mulVec)
    (hr' : LinearMap.range L'.mulVecLin = derivativeRange n f x) :
    Matrix.det (Aᵀ * blockMatrix L' (1 : Matrix (Fin s) (Fin s) ℝ)) ≠ 0 := by
  obtain ⟨L, K, hK, hL, hr, rfl⟩ := h.factor
  intro zero
  obtain ⟨z, z0, hz⟩ := exists_mulVec_eq_zero_iff.mpr zero
  set w := blockMatrix L' (1 : Matrix (Fin s) (Fin s) ℝ) *ᵥ z with hw
  obtain ⟨a, ha⟩ : L' *ᵥ (z ∘ Fin.castAdd s) ∈ LinearMap.range L.mulVecLin := by
    rw [hr, ← hr']
    exact ⟨_, rfl⟩
  have source : ∃ y, w = (blockMatrix L (1 : Matrix (Fin s) (Fin s) ℝ) * K) *ᵥ y := by
    refine ⟨K⁻¹ *ᵥ Fin.append a (z ∘ Fin.natAdd n), ?_⟩
    rw [mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv _ hK.isUnit, Matrix.mul_one, hw,
      blockMatrix_mulVec, blockMatrix_mulVec]
    have h1 : Fin.append a (z ∘ Fin.natAdd n) ∘ Fin.castAdd s = a :=
      funext fun i => Fin.append_left _ _ i
    have h2 : Fin.append a (z ∘ Fin.natAdd n) ∘ Fin.natAdd n = z ∘ Fin.natAdd n :=
      funext fun i => Fin.append_right _ _ i
    rw [h1, h2, ← show L *ᵥ a = L' *ᵥ (z ∘ Fin.castAdd s) from ha]
  obtain ⟨y, hy⟩ := source
  have self : w ⬝ᵥ w = 0 := by
    conv_lhs => arg 1; rw [hy]
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hw, mulVec_mulVec, hz,
      zero_dotProduct]
  refine z0 (injective_blockMatrix_one hL' ?_)
  rw [mulVec_zero]
  exact dotProduct_self_eq_zero.mp self

theorem normalMatrix_eq (h : IsStableTangent n s f x A) {L : Matrix (Fin Q) (Fin n) ℝ}
    (hL : Injective L.mulVec) (hr : LinearMap.range L.mulVecLin = derivativeRange n f x) :
    normalMatrix A = blockMatrix (normalMatrix L) (0 : Matrix (Fin s) (Fin s) ℝ) := by
  obtain ⟨L₀, K, hK, hL₀, hr₀, rfl⟩ := h.factor
  rw [normalMatrix_mul (injective_blockMatrix_one hL₀) hK, normalMatrix_blockMatrix_one hL₀]
  refine congrArg (blockMatrix · _) ?_
  have eq : LinearMap.range L₀.mulVecLin = LinearMap.range L.mulVecLin := hr₀.trans hr.symm
  have both := fun (P : Matrix (Fin Q) (Fin n) ℝ) (hP : Injective P.mulVec)
      (e : LinearMap.range P.mulVecLin = LinearMap.range L.mulVecLin) =>
    toEuclidean_normalMatrix hP
      ((LinearMap.range L.mulVecLin).comap (WithLp.linearEquiv 2 ℝ (Fin Q → ℝ)).toLinearMap)
      fun v => by
        rw [← e]
        exact ⟨fun ⟨a, ha⟩ => ⟨a, ha.symm⟩, fun ⟨a, ha⟩ => ⟨a, ha.symm⟩⟩
  have same := (both L₀ hL₀ eq).trans (both L hL rfl).symm
  refine Matrix.toEuclideanLin.injective ?_
  exact LinearMap.toContinuousLinearMap.injective same

end IsStableTangent

end Tangent

section Glue

variable {n : ℕ} {M : CompactManifold.{0} (closedModel (n + 1))} (d : Disc M)
  {V : Type*} [TopologicalSpace V] [CompactSpace V] (ι : V → M) (X Y : Type*)

theorem continuousOn_glue [TopologicalSpace X] [TopologicalSpace Y] (hι : IsEmbedding ι)
    (range_eq : range ι = (d.toFun '' ball 0 1)ᶜ) {U : Set M} {G : M × X → Y}
    (inner : ContinuousOn (fun p : EuclideanSpace ℝ (Fin (n + 1)) × X => G (d.toFun p.1, p.2))
      ((closedBall 0 1 ∩ d.toFun ⁻¹' U) ×ˢ univ))
    (outer : ContinuousOn (fun p : V × X => G (ι p.1, p.2)) ((ι ⁻¹' U) ×ˢ univ)) :
    ContinuousOn G (U ×ˢ univ) := by
  have disc : IsEmbedding (Prod.map d.toFun (id : X → X)) :=
    d.isSmoothOpenEmbedding.isOpenEmbedding.isEmbedding.prodMap IsEmbedding.id
  have outside : IsEmbedding (Prod.map ι (id : X → X)) := hι.prodMap IsEmbedding.id
  have first : ContinuousOn G ((d.toFun '' closedBall 0 1 ∩ U) ×ˢ univ) := by
    have e : (d.toFun '' closedBall 0 1 ∩ U) ×ˢ (univ : Set X) =
        Prod.map d.toFun id '' ((closedBall 0 1 ∩ d.toFun ⁻¹' U) ×ˢ univ) := by
      rw [prodMap_image_prod, image_id, image_inter_preimage]
    rw [e, disc.isInducing.continuousOn_image_iff]
    exact inner
  have second : ContinuousOn G ((range ι ∩ U) ×ˢ univ) := by
    have e : (range ι ∩ U) ×ˢ (univ : Set X) = Prod.map ι id '' ((ι ⁻¹' U) ×ˢ univ) := by
      rw [prodMap_image_prod, image_id, image_preimage_eq_range_inter]
    rw [e, outside.isInducing.continuousOn_image_iff]
    exact outer
  have closed₁ : IsClosed (d.toFun '' closedBall 0 1) :=
    ((isCompact_closedBall _ _).image d.continuous).isClosed
  have closed₂ : IsClosed (range ι) := (isCompact_range hι.continuous).isClosed
  have within : ∀ (C : Set M), IsClosed C → ContinuousOn G ((C ∩ U) ×ˢ univ) →
      ∀ p ∈ U ×ˢ (univ : Set X), ContinuousWithinAt G ((C ∩ U) ×ˢ univ) p := by
    intro C hC h p hp
    by_cases m : p.1 ∈ C
    · exact h p ⟨⟨m, hp.1⟩, trivial⟩
    · refine continuousWithinAt_of_notMem_closure fun c => m ?_
      exact closure_minimal (fun q hq => (show q ∈ C ×ˢ (univ : Set X) from ⟨hq.1.1, trivial⟩))
        (hC.prod isClosed_univ) c |>.1
  intro p hp
  refine ((within _ closed₁ first p hp).union (within _ closed₂ second p hp)).mono ?_
  intro q hq
  by_cases m : q.1 ∈ d.toFun '' closedBall 0 1
  · exact Or.inl ⟨⟨m, hq.1⟩, trivial⟩
  · refine Or.inr ⟨⟨?_, hq.1⟩, trivial⟩
    rw [range_eq]
    exact fun c => m (image_mono ball_subset_closedBall c)

variable {ι X Y}

def glue [Nonempty V] (inner : EuclideanSpace ℝ (Fin (n + 1)) × X → Y) (outer : V × X → Y)
    (ι : V → M) : M × X → Y := fun p =>
  letI := Classical.propDecidable (p.1 ∈ d.toFun '' closedBall 0 1)
  if p.1 ∈ d.toFun '' closedBall 0 1 then inner (d.inverse p.1, p.2)
  else outer (invFun ι p.1, p.2)

omit [TopologicalSpace V] [CompactSpace V] in
theorem glue_inner [Nonempty V] (inner : EuclideanSpace ℝ (Fin (n + 1)) × X → Y)
    (outer : V × X → Y) {y : EuclideanSpace ℝ (Fin (n + 1))} (hy : y ∈ closedBall 0 1) (x : X) :
    glue d inner outer ι (d.toFun y, x) = inner (y, x) := by
  unfold glue
  rw [ite_eq_left (mem_image_of_mem _ hy), d.inverse_apply]

omit [TopologicalSpace V] [CompactSpace V] in
theorem glue_outer [Nonempty V] (inner : EuclideanSpace ℝ (Fin (n + 1)) × X → Y)
    (outer : V × X → Y) (hι : Injective ι) (range_eq : range ι = (d.toFun '' ball 0 1)ᶜ)
    (i : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → V)
    (hi : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ι (i u) = d.toFun (u : EuclideanSpace ℝ (Fin (n + 1))))
    (agree : ∀ (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x,
      inner ((u : EuclideanSpace ℝ (Fin (n + 1))), x) = outer (i u, x))
    (v : V) (x : X) : glue d inner outer ι (ι v, x) = outer (v, x) := by
  by_cases m : ι v ∈ d.toFun '' closedBall 0 1
  · obtain ⟨y, hy, e⟩ := m
    have notMem : ι v ∈ (d.toFun '' ball 0 1)ᶜ := range_eq ▸ mem_range_self v
    have unit : ‖y‖ = 1 := by
      refine le_antisymm (mem_closedBall_zero_iff.mp hy) (not_lt.mp fun c => notMem ?_)
      exact ⟨y, mem_ball_zero_iff.mpr c, e⟩
    set u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := ⟨y, mem_sphere_zero_iff_norm.mpr unit⟩
    have same : i u = v := hι ((hi u).trans e)
    rw [← e, glue_inner d inner outer hy, ← same]
    exact agree u x
  · unfold glue
    rw [ite_eq_right m, leftInverse_invFun hι]

end Glue

end Novikov.HomotopySphere.EvenSurgery.Closing
