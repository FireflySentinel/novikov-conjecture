module

public import Novikov.HomotopySphere.EvenSurgery.Closing.OrientedCapped
public import Novikov.HomotopySphere.EvenSurgery.Closing.Clutching
public import Novikov.HomotopySphere.EvenSurgery.Closing.Surgery

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Module Novikov.PontryaginDef Novikov.ThomSpace
open Novikov.Serre Novikov.Serre.VectorK
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization HandleSphere)
open WallSurgery.Normal (ProjectionBundle StableFraming)

theorem appendStab_eq_append {a b : ℕ} (x : Fin a → ℝ) (y : Fin b → ℝ) :
    WallSurgery.Normal.appendStab a b (x, y) = Fin.append x y := by
  funext i
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · rw [Fin.append_left]
    change Sum.elim x y (finSumFinEquiv.symm (Fin.castAdd b i)) = _
    rw [finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl]
  · rw [Fin.append_right]
    change Sum.elim x y (finSumFinEquiv.symm (Fin.natAdd a i)) = _
    rw [finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr]

theorem stack_mul_transpose {N a b : ℕ} (A C : Matrix (Fin a) (Fin N) ℝ)
    (B D : Matrix (Fin b) (Fin N) ℝ) : stack A B * (stack C D)ᵀ =
      reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (A * Cᵀ) (A * Dᵀ) (B * Cᵀ) (B * Dᵀ)) := by
  unfold stack
  rw [transpose_submatrix, reindex_apply, ← fromRows_mul_fromCols, ← transpose_fromRows]
  exact (submatrix_mul _ _ _ id _ bijective_id).symm

theorem blockMatrix_mul_stack {N a b : ℕ} (P : Matrix (Fin a) (Fin a) ℝ)
    (Q : Matrix (Fin b) (Fin b) ℝ) (A : Matrix (Fin a) (Fin N) ℝ)
    (B : Matrix (Fin b) (Fin N) ℝ) : blockMatrix P Q * stack A B = stack (P * A) (Q * B) := by
  unfold blockMatrix stack
  rw [reindex_apply, submatrix_mul_equiv, fromBlocks_mul_fromRows]
  simp

theorem injective_stack_smul {N a b : ℕ} (A : Matrix (Fin a) (Fin N) ℝ)
    (B : Matrix (Fin b) (Fin N) ℝ) (x y : ℝ)
    (h : (x ≠ 0 ∧ Injective A.mulVec) ∨ (y ≠ 0 ∧ Injective B.mulVec)) :
    Injective (stack (x • A) (y • B)).mulVec := fun v w e => by
  rcases h with ⟨hx, hA⟩ | ⟨hy, hB⟩
  · have key (z : Fin N → ℝ) : (stack (x • A) (y • B) *ᵥ z) ∘ Fin.castAdd b = x • (A *ᵥ z) := by
      funext i
      rw [Function.comp_apply, stack_mulVec, Fin.append_left, smul_mulVec]
    have := (key v).symm.trans ((congrArg (· ∘ Fin.castAdd b) e).trans (key w))
    exact hA (smul_right_injective _ hx this)
  · have key (z : Fin N → ℝ) : (stack (x • A) (y • B) *ᵥ z) ∘ Fin.natAdd a = y • (B *ᵥ z) := by
      funext i
      rw [Function.comp_apply, stack_mulVec, Fin.append_right, smul_mulVec]
    have := (key v).symm.trans ((congrArg (· ∘ Fin.natAdd a) e).trans (key w))
    exact hB (smul_right_injective _ hy this)

theorem normalMatrix_stack_zero {N a b : ℕ} (A : Matrix (Fin a) (Fin N) ℝ) :
    normalMatrix (stack A (0 : Matrix (Fin b) (Fin N) ℝ)) =
      blockMatrix (normalMatrix A) (1 : Matrix (Fin b) (Fin b) ℝ) := by
  have gram := stack_transpose_mul_stack A (0 : Matrix (Fin b) (Fin N) ℝ) A 0
  rw [transpose_zero, Matrix.zero_mul, add_zero] at gram
  have first := stack_mul A (0 : Matrix (Fin b) (Fin N) ℝ) (Aᵀ * A)⁻¹
  rw [Matrix.zero_mul] at first
  have second := stack_mul_transpose (A * (Aᵀ * A)⁻¹) A (0 : Matrix (Fin b) (Fin N) ℝ)
    (0 : Matrix (Fin b) (Fin N) ℝ)
  simp only [transpose_zero, Matrix.mul_zero, Matrix.zero_mul] at second
  unfold normalMatrix
  rw [gram, first, second]
  exact (one_sub_blockMatrix _ _).trans (by rw [sub_zero])

theorem normalMatrix_zero_stack {N a b : ℕ} (B : Matrix (Fin b) (Fin N) ℝ) :
    normalMatrix (stack (0 : Matrix (Fin a) (Fin N) ℝ) B) =
      blockMatrix (1 : Matrix (Fin a) (Fin a) ℝ) (normalMatrix B) := by
  have gram := stack_transpose_mul_stack (0 : Matrix (Fin a) (Fin N) ℝ) B 0 B
  rw [transpose_zero, Matrix.zero_mul, zero_add] at gram
  have first := stack_mul (0 : Matrix (Fin a) (Fin N) ℝ) B (Bᵀ * B)⁻¹
  rw [Matrix.zero_mul] at first
  have second := stack_mul_transpose (0 : Matrix (Fin a) (Fin N) ℝ)
    (0 : Matrix (Fin a) (Fin N) ℝ) (B * (Bᵀ * B)⁻¹) B
  simp only [transpose_zero, Matrix.mul_zero, Matrix.zero_mul] at second
  unfold normalMatrix
  rw [gram, first, second]
  exact (one_sub_blockMatrix _ _).trans (by rw [sub_zero])

theorem planeOperator_planeSum {q k q' k' : ℕ} (P : OrientedPlane q k)
    (P' : OrientedPlane q' k') : planeOperator true (planeSum q k q' k' (P, P')) =
      blockMatrix (planeOperator true P) (planeOperator true P') := by
  obtain ⟨A, rfl⟩ := Quotient.mk_surjective P
  obtain ⟨B, rfl⟩ := Quotient.mk_surjective P'
  rw [planeSum_mk, planeOperator_true, planeOperator_true, planeOperator_true]
  change realBlock A.1 B.1 * (realBlock A.1 B.1)ᵀ = _
  rw [realBlock_transpose, realBlock_mul]
  rfl

theorem projection_eq_planeOperator {q k : ℕ} (P : OrientedPlane q k) :
    P.projection = (Matrix.toEuclideanLin (planeOperator true P)).toContinuousLinearMap := by
  obtain ⟨A, rfl⟩ := Quotient.mk_surjective P
  rw [planeOperator_true]
  exact (frameMap_mul A.1 A.1ᵀ).symm

theorem coeff_total_eq_zero_iff (c : ∀ j : ℕ, LinearStableCochain (4 * (j + 1))) {X : Type}
    [TopologicalSpace X] {q k : ℕ} (h : k ≤ q) (f : C(X, OrientedPlane q k)) (j : ℕ) :
    PowerSeries.coeff (j + 1) (total c h f) = 0 ↔ planeClass c h f j = 0 := by
  have move : ∀ (d : ℕ) (e : 4 * (j + 1) = d) (a : rationalCohomology (TopCat.of X) (4 * (j + 1))),
      (e ▸ a : rationalCohomology (TopCat.of X) d) = 0 ↔ a = 0 := by
    rintro d rfl a
    rfl
  rw [coeff_total_succ, evenClass_of _ (n := 2 * (j + 1)) (by omega),
    ← move (2 * (2 * (j + 1))) (by omega)]
  constructor
  · intro e
    exact rationalEvenClass_injective _ _ (e.trans (rationalEvenClass_zero _ _).symm)
  · intro e
    rw [e, rationalEvenClass_zero]

theorem exists_gluedComplement {n : ℕ} {M : CompactManifold.{0} (closedModel (n + 1))}
    (d : Disc M) {V : Type} [TopologicalSpace V] [CompactSpace V] [Nonempty V] {ι : V → M}
    (hι : IsEmbedding ι) (range_eq : range ι = (d.toFun '' ball 0 1)ᶜ)
    (i : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → V)
    (hi : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ι (i u) = d.toFun (u : EuclideanSpace ℝ (Fin (n + 1))))
    {X : Type} [TopologicalSpace X] {q k r : ℕ} (h : r + k = q) (hk : 0 < k)
    (A : EuclideanSpace ℝ (Fin (n + 1)) × X → Matrix (Fin q) (Fin r) ℝ)
    (B : V × X → Matrix (Fin q) (Fin r) ℝ) (hA : Continuous A) (hB : Continuous B)
    (Ai : ∀ p, Injective (A p).mulVec) (Bi : ∀ p, Injective (B p).mulVec)
    (D : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → Matrix (Fin r) (Fin r) ℝ)
    (Ddet : ∀ u, (D u).det = 1)
    (agree : ∀ (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x,
      A ((u : EuclideanSpace ℝ (Fin (n + 1))), x) = B (i u, x) * D u) :
    ∃ Γ : C(M × X, OrientedPlane q k),
      (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ∀ x,
        Γ (d.toFun y, x) = orientedComplement h hk (A (y, x)) (Ai _)) ∧
      ∀ v x, Γ (ι v, x) = orientedComplement h hk (B (v, x)) (Bi _) := by
  set a : EuclideanSpace ℝ (Fin (n + 1)) × X → OrientedPlane q k := fun p =>
    orientedComplement h hk (A p) (Ai p) with ha
  set b : V × X → OrientedPlane q k := fun p => orientedComplement h hk (B p) (Bi p) with hb
  have same : ∀ (u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) x,
      a ((u : EuclideanSpace ℝ (Fin (n + 1))), x) = b (i u, x) := by
    intro u x
    have inj : Injective (B (i u, x) * D u).mulVec := by
      rw [← agree]
      exact Ai _
    have e : a ((u : EuclideanSpace ℝ (Fin (n + 1))), x) =
        orientedComplement h hk (B (i u, x) * D u) inj := by
      change orientedComplement h hk _ _ = _
      congr 1
      exact agree u x
    rw [e]
    exact orientedComplement_mul h hk (Bi _) (by rw [Ddet]; exact one_pos) inj
  have inner : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ∀ x,
      glue d a b ι (d.toFun y, x) = a (y, x) := fun y hy x => glue_inner d a b hy x
  have outer : ∀ v x, glue d a b ι (ι v, x) = b (v, x) :=
    glue_outer d a b hι.injective range_eq i hi same
  have continuous : ContinuousOn (glue d a b ι) (univ ×ˢ univ) := by
    refine continuousOn_glue d ι X (OrientedPlane q k) hι range_eq ?_ ?_
    · exact (continuous_orientedComplement h hk A hA Ai).continuousOn.congr
        fun p hp => inner p.1 hp.1.1 p.2
    · exact (continuous_orientedComplement h hk B hB Bi).continuousOn.congr
        fun p _ => outer p.1 p.2
  rw [univ_prod_univ, continuousOn_univ] at continuous
  exact ⟨⟨_, continuous⟩, inner, outer⟩

theorem isParallelizable_exterior {n s Q : ℕ} (hn : 1 ≤ n)
    {M : CompactManifold.{0} (closedModel (n + 1))} {d : Disc M}
    {V : Type} [TopologicalSpace V] [CompactSpace V] [ConnectedSpace V] {ι : V → M}
    {i : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → V}
    {D : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
      Matrix (Fin (n + 1 + s)) (Fin (n + 1 + s)) ℝ} {f : M → Fin Q → ℝ}
    (G : GluedFrame s d ι i D f) (hι : IsEmbedding ι)
    (range_eq : range ι = (d.toFun '' ball 0 1)ᶜ)
    (hf : ContMDiff (closedModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) ∞ f)
    (hfi : ∀ x, Injective (mfderiv (closedModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) f x))
    {S : CompactManifold.{0} (closedModel n)} [Nonempty S]
    (β : BoundaryParametrization S d.exterior) : IsParallelizable d.exterior := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have mem (x : d.exterior) : d.inclusion x ∈ range ι := by
    rw [range_eq]
    exact (show d.Exterior from x).2
  set e : V ≃ₜ range ι := hι.toHomeomorph with he
  let v (x : d.exterior) : V := e.symm ⟨d.inclusion x, mem x⟩
  have v_spec (x : d.exterior) : ι (v x) = d.inclusion x :=
    congrArg Subtype.val (e.apply_symm_apply ⟨d.inclusion x, mem x⟩)
  have incl : ContMDiff (manifoldModel (n + 1)) (closedModel (n + 1)) ∞ d.inclusion :=
    fun x => (d.contMDiff_inclusion_and_bijective_mfderiv x).1
  have v_cont : Continuous v := e.symm.continuous.comp (incl.continuous.subtype_mk mem)
  have : ConnectedSpace d.exterior := by
    have w : V ≃ₜ d.exterior :=
      e.trans (show range ι ≃ₜ ((d.toFun '' ball 0 1)ᶜ : Set M) from Homeomorph.setCongr range_eq)
    exact w.surjective.connectedSpace w.continuous
  set A : d.exterior → Matrix (Fin (Q + s)) (Fin (n + 1 + s)) ℝ := fun x => G.outer (v x) with hA
  have A_cont : Continuous A := G.continuous_outer.comp v_cont
  have A_inj (x) : Injective (A x).mulVec := (G.outer_tangent (v x)).injective
  set P : d.exterior → Matrix (Fin (n + 1 + s)) (Fin (Q + s)) ℝ := fun x =>
    ((A x)ᵀ * A x)⁻¹ * (A x)ᵀ with hP
  have P_cont : Continuous P := by
    have gram : Continuous fun x => (A x)ᵀ * A x := A_cont.matrix_transpose.matrix_mul A_cont
    refine (continuous_iff_continuousAt.mpr fun x => ?_).matrix_mul A_cont.matrix_transpose
    refine ContinuousAt.comp (g := fun m => m⁻¹) (continuousAt_matrix_inv _ ?_) gram.continuousAt
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (det_transpose_mul_self_ne_zero (A_inj x))
  have left (x) (z : Fin (n + 1 + s) → ℝ) : P x *ᵥ (A x *ᵥ z) = z := by
    change (((A x)ᵀ * A x)⁻¹ * (A x)ᵀ) *ᵥ (A x *ᵥ z) = z
    rw [mulVec_mulVec, Matrix.mul_assoc,
      nonsing_inv_mul _ (det_transpose_mul_self_ne_zero (A_inj x)).isUnit, one_mulVec]
  let df (x : d.exterior) : (Fin (n + 1) → ℝ) →L[ℝ] (Fin Q → ℝ) :=
    mfderiv (manifoldModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) (f ∘ d.inclusion) x
  have chain (x : d.exterior) (w : Fin (n + 1) → ℝ) : df x w = (show Fin Q → ℝ from
      mfderiv (closedModel (n + 1)) 𝓘(ℝ, Fin Q → ℝ) f (d.inclusion x)
        (mfderiv (manifoldModel (n + 1)) (closedModel (n + 1)) d.inclusion x w)) :=
    DFunLike.congr_fun (mfderiv_comp (I' := closedModel (n + 1)) x
      (hf.mdifferentiableAt h1) (incl.mdifferentiableAt h1)) w
  have reach (x : d.exterior) (w : Fin (n + 1) → ℝ) (a : Fin s → ℝ) :
      ∃ z, A x *ᵥ z = Fin.append (df x w) a := by
    obtain ⟨L, K, hK, -, ran, eq⟩ := (G.outer_tangent (v x)).factor
    have inside : df x w ∈ derivativeRange (n + 1) f (ι (v x)) := by
      rw [v_spec, chain]
      exact ⟨_, rfl⟩
    rw [← ran] at inside
    obtain ⟨b, hb⟩ := inside
    refine ⟨K⁻¹ *ᵥ Fin.append b a, ?_⟩
    change G.outer (v x) *ᵥ _ = _
    rw [eq, mulVec_mulVec, Matrix.mul_assoc, mul_nonsing_inv _ hK.isUnit, Matrix.mul_one,
      blockMatrix_mulVec, one_mulVec]
    have p1 : Fin.append b a ∘ Fin.castAdd s = b := funext fun i => Fin.append_left _ _ i
    have p2 : Fin.append b a ∘ Fin.natAdd (n + 1) = a := funext fun i => Fin.append_right _ _ i
    rw [p1, p2, ← show L *ᵥ b = df x w from hb]
  let combine (x : d.exterior) : ((Fin (n + 1) → ℝ) × (Fin (nullBundle d.exterior).amb → ℝ) ×
      (Fin s → ℝ)) →L[ℝ] (Fin (Q + s) → ℝ) :=
    (WallSurgery.Normal.appendStab Q s).toContinuousLinearMap ∘L
      (((df x) ∘L ContinuousLinearMap.fst ℝ _ _).prod
        (ContinuousLinearMap.snd ℝ _ _ ∘L ContinuousLinearMap.snd ℝ _ _))
  let unpack : (Fin (n + 1 + s) → ℝ) →L[ℝ]
      (Fin (n + 1) → ℝ) × (Fin (nullBundle d.exterior).rank → ℝ) × (Fin s → ℝ) :=
    ((ContinuousLinearMap.fst ℝ _ _ ∘L
        (WallSurgery.Normal.appendStab (n + 1) s).symm.toContinuousLinearMap).prod
      ((0 : (Fin (n + 1 + s) → ℝ) →L[ℝ] (Fin (nullBundle d.exterior).rank → ℝ)).prod
        (ContinuousLinearMap.snd ℝ _ _ ∘L
          (WallSurgery.Normal.appendStab (n + 1) s).symm.toContinuousLinearMap)))
  let T (x : d.exterior) : ((Fin (n + 1) → ℝ) × (Fin (nullBundle d.exterior).amb → ℝ) ×
      (Fin s → ℝ)) →L[ℝ]
      (Fin (n + 1) → ℝ) × (Fin (nullBundle d.exterior).rank → ℝ) × (Fin s → ℝ) :=
    unpack ∘L (Matrix.toLin' (P x)).toContinuousLinearMap ∘L combine x
  have T_apply (x w) (b : Fin (nullBundle d.exterior).amb → ℝ) (a) : T x (w, b, a) =
      unpack (P x *ᵥ Fin.append (df x w) a) := by
    rw [← appendStab_eq_append]
    rfl
  have T_cont : Continuous fun p : TangentBundle (manifoldModel (n + 1)) d.exterior ×
      (Fin (nullBundle d.exterior).amb → ℝ) × (Fin s → ℝ) => T p.1.proj (p.1.2, p.2) := by
    have tangent : Continuous fun q : TangentBundle (manifoldModel (n + 1)) d.exterior =>
        (show Fin Q → ℝ from df q.proj q.2) :=
      (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin Q → ℝ)).continuous).comp
        ((hf.comp incl).continuous_tangentMap (by simp))
    have joined := (WallSurgery.Normal.appendStab Q s).continuous.comp
      ((tangent.comp (continuous_fst (X := TangentBundle (manifoldModel (n + 1)) d.exterior)
        (Y := (Fin (nullBundle d.exterior).amb → ℝ) × (Fin s → ℝ)))).prodMk
          (continuous_snd.comp continuous_snd))
    have base : Continuous fun q : TangentBundle (manifoldModel (n + 1)) d.exterior => q.proj :=
      FiberBundle.continuous_proj _ _
    exact unpack.continuous.comp
      ((P_cont.comp (base.comp continuous_fst)).matrix_mulVec joined)
  have T_inj (x) : Injective (T x) := by
    refine (injective_iff_map_eq_zero (T x)).mpr fun ⟨w, b, a⟩ h => ?_
    obtain ⟨z, hz⟩ := reach x w a
    rw [T_apply, ← hz, left] at h
    have z0 : z = 0 := by
      apply (WallSurgery.Normal.appendStab (n + 1) s).symm.injective
      rw [map_zero]
      exact Prod.ext (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
    rw [z0, mulVec_zero] at hz
    have part1 : df x w = 0 := funext fun j => by
      have := congrFun hz (Fin.castAdd s j)
      rwa [Fin.append_left, eq_comm] at this
    have part2 : a = 0 := funext fun j => by
      have := congrFun hz (Fin.natAdd Q j)
      rwa [Fin.append_right, eq_comm] at this
    have w0 : w = 0 := by
      rw [chain] at part1
      have inner := (hfi (d.inclusion x)) (part1.trans (map_zero _).symm)
      exact (d.contMDiff_inclusion_and_bijective_mfderiv x).2.1 (inner.trans (map_zero _).symm)
    have : Subsingleton (Fin (nullBundle d.exterior).amb → ℝ) :=
      inferInstanceAs (Subsingleton (Fin 0 → ℝ))
    exact Prod.ext w0 (Prod.ext (Subsingleton.elim _ _) part2)
  have T_surj (x) : Surjective (T x) := by
    have dims : finrank ℝ ((Fin (n + 1) → ℝ) × (Fin (nullBundle d.exterior).amb → ℝ) ×
        (Fin s → ℝ)) =
        finrank ℝ ((Fin (n + 1) → ℝ) × (Fin (nullBundle d.exterior).rank → ℝ) ×
          (Fin s → ℝ)) := by
      simp only [finrank_prod, finrank_fin_fun]
      rfl
    exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank dims
      (f := (T x).toLinearMap)).mp (T_inj x)
  let framing : StableFraming (manifoldModel (n + 1)) (nullBundle d.exterior) s :=
    { toFun := T
      continuous := T_cont
      apply_proj := fun x w b a => by
        have : Subsingleton (Fin (nullBundle d.exterior).amb → ℝ) :=
          inferInstanceAs (Subsingleton (Fin 0 → ℝ))
        exact congrArg (fun c => T x (w, c, a)) (Subsingleton.elim _ _)
      bijOn := fun x => by
        have : Subsingleton (Fin (nullBundle d.exterior).amb → ℝ) :=
          inferInstanceAs (Subsingleton (Fin 0 → ℝ))
        refine ⟨mapsTo_univ _ _, (T_inj x).injOn, fun y _ => ?_⟩
        obtain ⟨p, hp⟩ := T_surj x y
        exact ⟨p, Subsingleton.elim _ _, hp⟩ }
  exact isParallelizable_of_stableFraming hn β (nullBundle d.exterior) rfl rfl framing

end Novikov.HomotopySphere.EvenSurgery.Closing
