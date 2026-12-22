module

public import Novikov.HomotopySphere.Framed.Obstruction.Gauss
public import Novikov.HomotopySphere.Framed.Obstruction.PlaneStabilization
public import Novikov.HomotopySphere.EvenSurgery.Plumbing.Signature
public import Novikov.GaussMapSignature
public import Novikov.SerreClass.GrassmannPontryagin
public import Novikov.ProjectiveBinaryDegree

@[expose] public section

noncomputable section

open Matrix Function Set Topology CategoryTheory Module Novikov.ThomSpace Novikov.PontryaginDef
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere

open SmoothCobordism (closedModel)

universe u

attribute [local instance] ClosedOrientedManifold.charts

section Algebra

variable {a b q k s : ℕ}

theorem extendBlock_castSucc_castSucc (m : Matrix (Fin a) (Fin b) ℝ) (i : Fin a) (j : Fin b) :
    extendBlock m i.castSucc j.castSucc = m i j := by
  change fromBlocks m 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (finSumFinEquiv.symm (Fin.castAdd 1 i)) (finSumFinEquiv.symm (Fin.castAdd 1 j)) = _
  rw [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem extendBlock_castSucc_last (m : Matrix (Fin a) (Fin b) ℝ) (i : Fin a) :
    extendBlock m i.castSucc (Fin.last b) = 0 := by
  change fromBlocks m 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (finSumFinEquiv.symm (Fin.castAdd 1 i)) (finSumFinEquiv.symm (Fin.natAdd b (0 : Fin 1))) = _
  rw [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem extendBlock_last_castSucc (m : Matrix (Fin a) (Fin b) ℝ) (j : Fin b) :
    extendBlock m (Fin.last a) j.castSucc = 0 := by
  change fromBlocks m 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (finSumFinEquiv.symm (Fin.natAdd a (0 : Fin 1))) (finSumFinEquiv.symm (Fin.castAdd 1 j)) = _
  rw [finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem extendBlock_last_last (m : Matrix (Fin a) (Fin b) ℝ) :
    extendBlock m (Fin.last a) (Fin.last b) = 1 := by
  change fromBlocks m 0 0 (1 : Matrix (Fin 1) (Fin 1) ℝ)
    (finSumFinEquiv.symm (Fin.natAdd a (0 : Fin 1)))
    (finSumFinEquiv.symm (Fin.natAdd b (0 : Fin 1))) = _
  rw [finSumFinEquiv_symm_apply_natAdd, finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem extendBlock_mulVec_snoc (m : Matrix (Fin a) (Fin b) ℝ) (v : Fin (b+1) → ℝ) :
    extendBlock m *ᵥ v = Fin.snoc (m *ᵥ Fin.init v) (v (Fin.last b)) := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [mulVec, dotProduct, Fin.sum_univ_castSucc, extendBlock_last_castSucc,
      extendBlock_last_last]
  · simp [mulVec, dotProduct, Fin.sum_univ_castSucc, extendBlock_castSucc_castSucc,
      extendBlock_castSucc_last, Fin.init]

theorem padRows_castSucc (i j : Fin q) :
    padRows q i.castSucc j = (1 : Matrix (Fin q) (Fin q) ℝ) i j := by
  change fromRows (1 : Matrix (Fin q) (Fin q) ℝ) (0 : Matrix (Fin 1) (Fin q) ℝ)
    (finSumFinEquiv.symm (Fin.castAdd 1 i)) j = _
  rw [finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem padRows_last (j : Fin q) : padRows q (Fin.last q) j = 0 := by
  change fromRows (1 : Matrix (Fin q) (Fin q) ℝ) (0 : Matrix (Fin 1) (Fin q) ℝ)
    (finSumFinEquiv.symm (Fin.natAdd q (0 : Fin 1))) j = _
  rw [finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem padRows_mulVec (v : Fin q → ℝ) : padRows q *ᵥ v = Fin.snoc v 0 := by
  funext i
  refine Fin.lastCases ?_ (fun i => ?_) i
  · simp [mulVec, dotProduct, padRows_last]
  · simp [mulVec, dotProduct, padRows_castSucc, Matrix.one_apply]

theorem padRows_mul_castSucc (A : Matrix (Fin q) (Fin k) ℝ) (i : Fin q) (c : Fin k) :
    (padRows q * A) i.castSucc c = A i c := by
  change (padRows q *ᵥ fun l => A l c) i.castSucc = _
  rw [padRows_mulVec, Fin.snoc_castSucc]

theorem padRows_mul_last (A : Matrix (Fin q) (Fin k) ℝ) (c : Fin k) :
    (padRows q * A) (Fin.last q) c = 0 := by
  change (padRows q *ᵥ fun l => A l c) (Fin.last q) = _
  rw [padRows_mulVec, Fin.snoc_last]

theorem padRows_transpose_mul_extendBlock (A : Matrix (Fin q) (Fin k) ℝ) :
    (padRows q).transpose * extendBlock A = A * (padRows k).transpose := by
  ext i j
  refine Fin.lastCases ?_ (fun j => ?_) j
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc, padRows_castSucc, padRows_last,
      extendBlock_castSucc_last]
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc, padRows_castSucc, padRows_last,
      extendBlock_castSucc_castSucc, Matrix.one_apply]

theorem joinedMatrix_apply_left (h : s + k = q) (B : Matrix (Fin q) (Fin s) ℝ)
    (A : Matrix (Fin q) (Fin k) ℝ) (i : Fin q) (c : Fin s) :
    joinedMatrix h B A i (finSumFinEquiv.trans (finCongr h) (Sum.inl c)) = B i c := by
  unfold joinedMatrix
  rw [submatrix_apply, Equiv.symm_apply_apply]
  rfl

theorem joinedMatrix_apply_right (h : s + k = q) (B : Matrix (Fin q) (Fin s) ℝ)
    (A : Matrix (Fin q) (Fin k) ℝ) (i : Fin q) (c : Fin k) :
    joinedMatrix h B A i (finSumFinEquiv.trans (finCongr h) (Sum.inr c)) = A i c := by
  unfold joinedMatrix
  rw [submatrix_apply, Equiv.symm_apply_apply]
  rfl

theorem joinedMatrix_pad (h : s + k = q) (h' : s + (k+1) = q+1) (B : Matrix (Fin q) (Fin s) ℝ)
    (A : Matrix (Fin q) (Fin k) ℝ) :
    joinedMatrix h' (padRows q * B) (extendBlock A) = extendBlock (joinedMatrix h B A) := by
  refine Matrix.ext fun i j => ?_
  obtain ⟨c, rfl⟩ := (finSumFinEquiv.trans (finCongr h')).surjective j
  rcases c with c | c
  · have e : finSumFinEquiv.trans (finCongr h') (Sum.inl c) =
        (finSumFinEquiv.trans (finCongr h) (Sum.inl c)).castSucc := Fin.ext rfl
    rw [joinedMatrix_apply_left, e]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [padRows_mul_last, extendBlock_last_castSucc]
    · rw [padRows_mul_castSucc, extendBlock_castSucc_castSucc, joinedMatrix_apply_left]
  · rw [joinedMatrix_apply_right]
    refine Fin.lastCases ?_ (fun c => ?_) c
    · have e : finSumFinEquiv.trans (finCongr h') (Sum.inr (Fin.last k)) = Fin.last q :=
        Fin.ext h
      rw [e]
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [extendBlock_last_last, extendBlock_last_last]
      · rw [extendBlock_castSucc_last, extendBlock_castSucc_last]
    · have e : finSumFinEquiv.trans (finCongr h') (Sum.inr c.castSucc) =
          (finSumFinEquiv.trans (finCongr h) (Sum.inr c)).castSucc := Fin.ext rfl
      rw [e]
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [extendBlock_last_castSucc, extendBlock_last_castSucc]
      · rw [extendBlock_castSucc_castSucc, extendBlock_castSucc_castSucc,
          joinedMatrix_apply_right]

theorem det_joinedMatrix_trivial (h : s + k = q) (h' : (s+1) + k = q+1)
    (B : Matrix (Fin q) (Fin s) ℝ) (A : Matrix (Fin q) (Fin k) ℝ) (hk : Even k) :
    (joinedMatrix h' (extendBlock B) (padRows q * A)).det = (joinedMatrix h B A).det := by
  set p : Fin (q+1) := finSumFinEquiv.trans (finCongr h') (Sum.inl (Fin.last s)) with hp
  have hps : p.val = s := rfl
  have hentry : joinedMatrix h' (extendBlock B) (padRows q * A) (Fin.last q) p = 1 := by
    rw [hp, joinedMatrix_apply_left, extendBlock_last_last]
  have hsign : (-1 : ℝ) ^ ((Fin.last q : ℕ) + (p : ℕ)) = 1 := by
    refine Even.neg_one_pow ?_
    rw [Fin.val_last, hps, ← h]
    obtain ⟨t, ht⟩ := hk
    exact ⟨s + t, by omega⟩
  have hminor : (joinedMatrix h' (extendBlock B) (padRows q * A)).submatrix
      (Fin.last q).succAbove p.succAbove = joinedMatrix h B A := by
    refine Matrix.ext fun i j => ?_
    obtain ⟨c, rfl⟩ := (finSumFinEquiv.trans (finCongr h)).surjective j
    rw [submatrix_apply, Fin.succAbove_last]
    rcases c with c | c
    · have e : p.succAbove (finSumFinEquiv.trans (finCongr h) (Sum.inl c)) =
          finSumFinEquiv.trans (finCongr h') (Sum.inl c.castSucc) := by
        rw [Fin.succAbove_of_castSucc_lt]
        · exact Fin.ext rfl
        · exact Fin.lt_def.2 c.isLt
      rw [e, joinedMatrix_apply_left, joinedMatrix_apply_left, extendBlock_castSucc_castSucc]
    · have e : p.succAbove (finSumFinEquiv.trans (finCongr h) (Sum.inr c)) =
          finSumFinEquiv.trans (finCongr h') (Sum.inr c) := by
        rw [Fin.succAbove_of_le_castSucc]
        · exact Fin.ext (by change s + c.val + 1 = s + 1 + c.val; omega)
        · exact Fin.le_def.2 (Nat.le_add_right s c.val)
      rw [e, joinedMatrix_apply_right, joinedMatrix_apply_right, padRows_mul_castSucc]
  rw [det_succ_row _ (Fin.last q), Finset.sum_eq_single p]
  · rw [hsign, hentry, one_mul, one_mul, hminor]
  · intro j _ hj
    obtain ⟨c, rfl⟩ := (finSumFinEquiv.trans (finCongr h')).surjective j
    have h0 : joinedMatrix h' (extendBlock B) (padRows q * A) (Fin.last q)
        (finSumFinEquiv.trans (finCongr h') c) = 0 := by
      rcases c with c | c
      · rw [joinedMatrix_apply_left]
        revert hj
        refine Fin.lastCases (fun hj => absurd rfl hj) (fun c _ => ?_) c
        exact extendBlock_last_castSucc _ _
      · rw [joinedMatrix_apply_right, padRows_mul_last]
    rw [h0, mul_zero, zero_mul]
  · exact fun h => absurd (Finset.mem_univ _) h

theorem inner_frameMap (A : Matrix (Fin q) (Fin k) ℝ) (v : EuclideanSpace ℝ (Fin q))
    (w : EuclideanSpace ℝ (Fin k)) :
    inner ℝ v (frameMap A w) = inner ℝ (frameMap A.transpose v) w := by
  change inner ℝ v (Matrix.toEuclideanLin A w) = inner ℝ (Matrix.toEuclideanLin A.transpose v) w
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]

end Algebra

section Datum

variable {n r q k : ℕ} {M : OrientedHomotopySphere.{u} n}
  (D : GaussDatum (closedModel n) M.space r q)

theorem chartMatrix_mulVec (φ : OpenPartialHomeomorph M.space (Fin n → ℝ)) (x : M.space)
    (v : Fin (n+r) → ℝ) :
    D.chartMatrix M φ x *ᵥ v = D.toFun x
      (chartInverseDeriv M φ x ((appendEquiv n r).symm v).1, ((appendEquiv n r).symm v).2) := by
  unfold GaussDatum.chartMatrix
  rw [LinearMap.toMatrix'_mulVec]
  rfl

theorem exists_frame_gaussMap (hn : 1 ≤ n) (h : n + r + k = q) (hk : 0 < k) (x : M.space) :
    ∃ A : Frame q k, IsOrientedComplement h (D.chartMatrix M (positiveChart M hn x) x) A ∧
      D.gaussMap hn h hk x = Quotient.mk (frameSetoid q k) A := by
  have hi := injective_chartMatrix D (positiveChart_spec M hn x).1 (positiveChart_spec M hn x).2.1
  obtain ⟨A, hA⟩ := exists_isOrientedComplement h hk hi
  exact ⟨A, hA, orientedComplement_eq h hk hi hA⟩

theorem gaussMap_of_pad (D' : GaussDatum (closedModel n) M.space r (q+1))
    (hD : ∀ x v, D'.toFun x v = padRows q *ᵥ D.toFun x v) (hn : 1 ≤ n) (h : n + r + k = q)
    (hk : 0 < k) (h' : n + r + (k+1) = q+1) (hk' : 0 < k+1) :
    D'.gaussMap hn h' hk' = planeStab.comp (D.gaussMap hn h hk) := by
  refine ContinuousMap.ext fun x => ?_
  obtain ⟨A, hA, e⟩ := exists_frame_gaussMap D hn h hk x
  change D'.gaussPlane hn h' hk' x = planeStab (D.gaussMap hn h hk x)
  rw [e]
  have hm : D'.chartMatrix M (positiveChart M hn x) x =
      padRows q * D.chartMatrix M (positiveChart M hn x) x :=
    Matrix.mulVec_injective (funext fun v => by
      rw [chartMatrix_mulVec, ← mulVec_mulVec, chartMatrix_mulVec, hD])
  refine orientedComplement_eq h' hk' _ (A := planeStabFrame A) ⟨?_, ?_⟩
  · change (D'.chartMatrix M (positiveChart M hn x) x).transpose * extendBlock A.1 = 0
    rw [hm, transpose_mul, Matrix.mul_assoc, padRows_transpose_mul_extendBlock,
      ← Matrix.mul_assoc, hA.orthogonal, Matrix.zero_mul]
  · change 0 < (joinedMatrix h' (D'.chartMatrix M (positiveChart M hn x) x) (extendBlock A.1)).det
    rw [hm, joinedMatrix_pad h, det_extendBlock]
    exact hA.det_pos

def GaussDatum.trivial : GaussDatum (closedModel n) M.space (r+1) (q+1) where
  toFun x := (appendEquiv q 1 : ((Fin q → ℝ) × (Fin 1 → ℝ)) →L[ℝ] (Fin (q+1) → ℝ)).comp
    (((D.toFun x).comp ((ContinuousLinearMap.fst ℝ (Fin n → ℝ) (Fin (r+1) → ℝ)).prod
      ((ContinuousLinearMap.pi fun i : Fin r => ContinuousLinearMap.proj i.castSucc).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin (r+1) → ℝ))))).prod
      ((ContinuousLinearMap.pi fun _ : Fin 1 => ContinuousLinearMap.proj (Fin.last r)).comp
        (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (Fin (r+1) → ℝ))))
  injective x a b hab := by
    have h1 := (appendEquiv q 1).injective hab
    obtain ⟨h2, h3⟩ := Prod.mk.inj h1
    obtain ⟨h4, h5⟩ := Prod.mk.inj (D.injective x h2)
    refine Prod.ext h4 (funext fun i => ?_)
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact congrFun h3 0
    · exact congrFun h5 i
  continuous_toFun := by
    have h1 : Continuous fun w : Fin (r+1) → ℝ => fun i : Fin r => w i.castSucc :=
      continuous_pi fun i => continuous_apply i.castSucc
    have h2 : Continuous fun w : Fin (r+1) → ℝ => fun _ : Fin 1 => w (Fin.last r) :=
      continuous_pi fun _ => continuous_apply (Fin.last r)
    exact (appendEquiv q 1).continuous.comp
      ((D.continuous_toFun.comp (continuous_fst.prodMk (h1.comp continuous_snd))).prodMk
        (h2.comp continuous_snd))

theorem chartMatrix_trivial (φ : OpenPartialHomeomorph M.space (Fin n → ℝ)) (x : M.space) :
    D.trivial.chartMatrix M φ x = extendBlock (D.chartMatrix M φ x) := by
  refine Matrix.mulVec_injective (funext fun v : Fin (n+r+1) → ℝ => ?_)
  rw [extendBlock_mulVec_snoc, chartMatrix_mulVec D]
  refine (chartMatrix_mulVec D.trivial φ x v).trans ?_
  rw [appendEquiv_symm_apply, appendEquiv_symm_apply]
  change appendEquiv q 1 (D.toFun x (chartInverseDeriv M φ x (fun i => v (Fin.castAdd (r+1) i)),
    fun i => v (Fin.natAdd n i.castSucc)), fun _ => v (Fin.natAdd n (Fin.last r))) = _
  rw [appendEquiv_apply, Fin.append_right_eq_snoc]
  rfl

theorem gaussMap_trivial (hn : 1 ≤ n) (h : n + r + k = q) (hk : 0 < k) (h' : n + (r+1) + k = q+1)
    (he : Even k) :
    D.trivial.gaussMap hn h' hk = planeInclusion.comp (D.gaussMap hn h hk) := by
  refine ContinuousMap.ext fun x => ?_
  obtain ⟨A, hA, e⟩ := exists_frame_gaussMap D hn h hk x
  change D.trivial.gaussPlane hn h' hk x = planeInclusion (D.gaussMap hn h hk x)
  rw [e]
  have hm := chartMatrix_trivial D (positiveChart M hn x) x
  refine orientedComplement_eq h' hk _ (A := planeInclusionFrame A) ⟨?_, ?_⟩
  · have t := congrArg Matrix.transpose
      (padRows_transpose_mul_extendBlock (D.chartMatrix M (positiveChart M hn x) x))
    rw [transpose_mul, transpose_mul, transpose_transpose, transpose_transpose] at t
    change (D.trivial.chartMatrix M (positiveChart M hn x) x).transpose *
      (planeInclusionFrame A).1 = 0
    rw [hm, planeInclusionFrame_eq_padRows]
    change (extendBlock (D.chartMatrix M (positiveChart M hn x) x)).transpose *
      (padRows q * A.1) = 0
    rw [← Matrix.mul_assoc]
    refine (congrArg (· * A.1) t).trans ?_
    rw [Matrix.mul_assoc, hA.orthogonal, Matrix.mul_zero]
  · rw [hm, planeInclusionFrame_eq_padRows]
    change 0 < (joinedMatrix (s := n+r+1) h' (extendBlock (D.chartMatrix M (positiveChart M hn x) x))
      (padRows q * A.1)).det
    rw [det_joinedMatrix_trivial h h' _ _ he]
    exact hA.det_pos

theorem stabilize_zero : D.stabilize 0 = D := by
  have e : (D.stabilize 0).toFun = D.toFun := by
    funext x
    refine ContinuousLinearMap.ext fun v => ?_
    change appendEquiv q 0 (D.toFun x v, 0) = D.toFun x v
    have h0 : (0 : Fin 0 → ℝ) = Fin.elim0 := funext fun i => i.elim0
    rw [appendEquiv_apply, h0, Fin.append_elim0]
    rfl
  cases D
  unfold GaussDatum.stabilize at e ⊢
  congr 1

theorem stabilize_succ_toFun (e : ℕ) (x : M.space) (v : (Fin n → ℝ) × (Fin r → ℝ)) :
    (D.stabilize (e+1)).toFun x v = padRows (q+e) *ᵥ (D.stabilize e).toFun x v := by
  change appendEquiv q (e+1) (D.toFun x v, 0) =
    padRows (q+e) *ᵥ appendEquiv q e (D.toFun x v, 0)
  have h0 : (0 : Fin (e+1) → ℝ) = Fin.snoc (0 : Fin e → ℝ) 0 := funext fun i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [Fin.snoc_last]
      rfl
    · rw [Fin.snoc_castSucc]
      rfl
  rw [padRows_mulVec, appendEquiv_apply, appendEquiv_apply]
  conv_lhs => rw [h0]
  exact Fin.append_snoc _ _ _

end Datum

section Classes

variable {n r q k : ℕ} {M : OrientedHomotopySphere.{u} n}
  (D : GaussDatum (closedModel n) M.space r q) (a : C(OnePoint (Fin n → ℝ), M.space))

theorem rationalCohomologyMap_homotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (h : ContinuousMap.Homotopic f g) (j : ℕ)
    (x : rationalCohomology (TopCat.of Y) j) :
    rationalCohomologyMap (TopCat.ofHom f) j x = rationalCohomologyMap (TopCat.ofHom g) j x := by
  obtain ⟨H⟩ := h
  refine LinearMap.ext fun z => ?_
  change x (rationalHomologyMap (TopCat.ofHom f) j z) =
    x (rationalHomologyMap (TopCat.ofHom g) j z)
  rw [rationalHomologyMap_homotopy (f := TopCat.ofHom f) (g := TopCat.ofHom g) H j]

def gaussClass (hn : 1 ≤ n) (h : n + r + k = q) (hk : 0 < k) (h' : q = k + (n+r)) {j : ℕ}
    (c : LinearStableCochain j) : rationalCohomology (TopCat.of (OnePoint (Fin n → ℝ))) j :=
  rationalCohomologyMap (TopCat.ofHom ((D.gaussMap hn h hk).comp a)) j (planeTangentClass h' c)

theorem gaussClass_pad (D' : GaussDatum (closedModel n) M.space r (q+1))
    (hD : ∀ x v, D'.toFun x v = padRows q *ᵥ D.toFun x v) (hn : 1 ≤ n) (h : n + r + k = q)
    (hk : 0 < k) (h' : q = k + (n+r)) (h1 : n + r + (k+1) = q+1) (hk1 : 0 < k+1)
    (h1' : q+1 = (k+1) + (n+r)) {j : ℕ} {c : LinearStableCochain j}
    (hc : IsLinearStableCocycle c) :
    gaussClass D' a hn h1 hk1 h1' c = gaussClass D a hn h hk h' c := by
  unfold gaussClass
  rw [gaussMap_of_pad D D' hD hn h hk h1 hk1, ← planeTangentClass_stabilize h' hc h1',
    rationalCohomologyMap_map]
  rfl

theorem gaussClass_stabilize (hn : 1 ≤ n) (h : n + r + k = q) (hk : 0 < k) (h' : q = k + (n+r))
    {j : ℕ} {c : LinearStableCochain j} (hc : IsLinearStableCocycle c) (e : ℕ) :
    ∀ (k' : ℕ) (_ : k' = k + e) (h1 : n + r + k' = q + e) (hk1 : 0 < k')
      (h1' : q + e = k' + (n+r)),
      gaussClass (D.stabilize e) a hn h1 hk1 h1' c = gaussClass D a hn h hk h' c := by
  induction e with
  | zero =>
    intro k' hk' h1 hk1 h1'
    subst hk'
    unfold gaussClass
    rw [stabilize_zero D]
  | succ e ih =>
    intro k' hk' h1 hk1 h1'
    subst hk'
    refine (gaussClass_pad (D.stabilize e) a (k := k + e) (D.stabilize (e+1))
      (stabilize_succ_toFun D e) hn (by omega) (by omega) (by omega) h1 hk1 h1' hc).trans ?_
    exact ih (k+e) rfl _ _ _

theorem gaussClass_eq_of_same (D₁ D₂ : GaussDatum (closedModel n) M.space r q) (hn : 1 ≤ n)
    (h : n + r + k = q) (hk : 0 < k) (h' : q = k + (n+r)) {j : ℕ} {c : LinearStableCochain j}
    (hc : IsLinearStableCocycle c)
    (H : ∀ (k' : ℕ) (h1 : n + r + k' = q + q) (hk1 : 0 < k'), ContinuousMap.Homotopic
      ((D₁.stabilize q).gaussMap hn h1 hk1) ((D₂.stabilize q).gaussMap hn h1 hk1)) :
    gaussClass D₁ a hn h hk h' c = gaussClass D₂ a hn h hk h' c := by
  rw [← gaussClass_stabilize D₁ a hn h hk h' hc q (k+q) rfl (by omega) (by omega) (by omega),
    ← gaussClass_stabilize D₂ a hn h hk h' hc q (k+q) rfl (by omega) (by omega) (by omega)]
  have h1 : n + r + (k+q) = q + q := by omega
  have hk1 : 0 < k+q := by omega
  have h2 : q + q = (k+q) + (n+r) := by omega
  exact rationalCohomologyMap_homotopic
    (f := ((D₁.stabilize q).gaussMap hn h1 hk1).comp a)
    (g := ((D₂.stabilize q).gaussMap hn h1 hk1).comp a)
    ((H (k+q) h1 hk1).comp (ContinuousMap.Homotopic.refl a)) j (planeTangentClass h2 c)

theorem gaussClass_trivial (hn : 1 ≤ n) (h : n + r + k = q) (hk : 0 < k) (h' : q = k + (n+r))
    (h1 : n + (r+1) + k = q+1) (h1' : q+1 = k + (n+(r+1))) (he : Even k) {j : ℕ}
    {c : LinearStableCochain j} (hc : IsLinearStableCocycle c) :
    gaussClass D.trivial a hn h1 hk h1' c = gaussClass D a hn h hk h' c := by
  unfold gaussClass
  rw [gaussMap_trivial D hn h hk h1 he]
  have e := planeTangentClass_inclusion (q := q) (k := k) (d := n+r) h' hc h1'
  rw [← e, rationalCohomologyMap_map]
  rfl

end Classes

section Top

theorem ordinarySignature_eq_zero_of_subsingleton {k : ℕ} (N : ClosedOrientedManifold.{0} (4*k))
    [Subsingleton (rationalCohomology N.space (2*k))] : ordinarySignature N = 0 := by
  classical
  have h0 : Module.finrank ℚ (rationalCohomology N.space (2*k)) = 0 :=
    Module.finrank_zero_of_subsingleton
  have : IsEmpty (Fin (Module.finrank ℚ (rationalCohomology N.space (2*k)))) := by
    rw [h0]
    infer_instance
  have e : intersectionHermitianData N = HermitianFormData.zeroForm _ := by
    apply HermitianFormData.ext' <;> exact Subsingleton.elim _ _
  unfold ordinarySignature intersectionWittClass
  rw [e, Witt.ofData_zeroForm, map_zero, map_zero]

theorem eq_zero_of_apply_rationalFundamentalClass {d : ℕ} (N : ClosedOrientedManifold.{0} d)
    [PathConnectedSpace N.space] (a : rationalCohomology N.space d)
    (ha : a N.rationalFundamentalClass = 0) : a = 0 := by
  have h0 : rationalHomology N.space 0 ≃ₗ[ℚ] ℚ :=
    (asIso ((TopCat.toSSet.obj N.space).homology₀ε rationalCoefficient)).toLinearEquiv.trans
      ULift.moduleEquiv
  have h1 : Module.finrank ℚ (rationalCohomology N.space 0) = 1 := by
    change Module.finrank ℚ (Module.Dual ℚ (rationalHomology N.space 0)) = 1
    have : Module.Finite ℚ (rationalHomology N.space 0) := Module.Finite.equiv h0.symm
    rw [Subspace.dual_finrank_eq, h0.finrank_eq, Module.finrank_self]
  have h2 : Module.finrank ℚ (rationalHomology N.space d) = 1 := by
    rw [← (N.rationalPoincareDualityEquiv d 0 (by omega)).finrank_eq, h1]
  obtain ⟨x⟩ : Nonempty N.space := PathConnectedSpace.nonempty
  refine LinearMap.ext fun z => ?_
  rw [manifoldFundamentalClass_multiple_local N x h2 z, map_smul, ha, smul_zero,
    LinearMap.zero_apply]

theorem gaussClass_top_eq_zero (j : ℕ) (M : OrientedHomotopySphere.{u} (4*(j+1)))
    (a : ContinuousMap.HomotopyEquiv (OnePoint (Fin (4*(j+1)) → ℝ)) M.space)
    (N : ClosedOrientedManifold.{0} (4*(j+1))) (hN : IsSmoothAtlas N)
    (e : M.space ≃ₘ⟮closedModel (4*(j+1)), 𝓘(ℝ, Fin (4*(j+1)) → ℝ)⟯ N.space)
    {q k : ℕ} (D : GaussDatum (closedModel (4*(j+1))) M.space 3 q) (hn : 1 ≤ 4*(j+1))
    (h : 4*(j+1) + 3 + k = q) (hk : 0 < k) (h' : q = k + (4*(j+1)+3))
    (c : LinearStableCochain (4*(j+1))) (hc : IsLinearStableCocycle c)
    (hcn : LinearNormalizedPontryagin j c) :
    gaussClass D a.toFun hn h hk h' c = 0 := by
  have := N.hausdorff
  have := N.compact
  have : IsManifold 𝓘(ℝ, Fin (4*(j+1)) → ℝ) ∞ N.space := hN
  have : IsManifold 𝓘(ℝ, Fin (4*j+3+1) → ℝ) ∞ N.space := hN
  have := M.pathConnectedSpace hn
  have : PathConnectedSpace N.space :=
    e.toHomeomorph.surjective.pathConnectedSpace e.toHomeomorph.continuous
  have : Nonempty N.space := PathConnectedSpace.nonempty
  set a' : ContinuousMap.HomotopyEquiv (OnePoint (Fin (4*(j+1)) → ℝ)) N.space :=
    a.trans e.toHomeomorph.toHomotopyEquiv with ha'
  have vanish : ∀ m, 0 < m → m < 4*(j+1) → Subsingleton (rationalCohomology N.space m) := by
    intro m hm0 hm
    have := Novikov.Serre.subsingleton_rationalHomology_sphere (4*(j+1)) m hm0 hm
    have : Subsingleton (rationalHomology N.space m) :=
      (rationalHomologyEquivOfHomotopy (X := TopCat.of (OnePoint (Fin (4*(j+1)) → ℝ)))
        (Y := N.space) a' m).symm.toEquiv.subsingleton
    exact inferInstanceAs (Subsingleton (Module.Dual ℚ (rationalHomology N.space m)))
  obtain ⟨d, hd⟩ := exists_tubularEmbedding_forall N.space (n := 4*(j+1))
  obtain ⟨t, ht⟩ : ∃ t, t = 4*(j+1) + 3 + d + q := ⟨_, rfl⟩
  obtain ⟨K, hK⟩ : ∃ K, K = 2*t := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 4*(j+1) + K := ⟨_, rfl⟩
  obtain ⟨T⟩ := hd Q (by omega)
  have hKe : Even K := ⟨t, by omega⟩
  have hK0 : 0 < K := by omega
  set f : M.space → (Fin Q → ℝ) := T.embed ∘ e with hf
  have hfs : ContMDiff (closedModel (4*(j+1))) 𝓘(ℝ, Fin Q → ℝ) ∞ f :=
    T.contMDiff_embed.comp e.contMDiff
  set df : M.space → (Fin (4*(j+1)) → ℝ) →L[ℝ] (Fin Q → ℝ) := fun x =>
    mfderiv (closedModel (4*(j+1))) 𝓘(ℝ, Fin Q → ℝ) f x with hdf
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hproj : ∀ z, T.proj (T.embed z) = z := by
    intro z
    refine T.isEmbedding.injective ?_
    rw [T.embed_proj _ (T.embed_mem_neighbourhood z), T.retraction_embed]
  have hdfi : ∀ x, Function.Injective (df x) := by
    intro x
    have hp : MDifferentiableAt 𝓘(ℝ, Fin Q → ℝ) 𝓘(ℝ, Fin (4*(j+1)) → ℝ) T.proj (f x) :=
      (T.contMDiffOn_proj.contMDiffAt
        (T.isOpen_neighbourhood.mem_nhds (T.embed_mem_neighbourhood _))).mdifferentiableAt h1
    have hc' := mfderiv_comp x hp (hfs.mdifferentiableAt h1)
    have he : T.proj ∘ f = e := funext fun y => hproj (e y)
    rw [he] at hc'
    intro v w hvw
    apply (e.mfderivToContinuousLinearEquiv h1 x).injective
    have ec : ∀ u, e.mfderivToContinuousLinearEquiv h1 x u =
        mfderiv (closedModel (4*(j+1))) 𝓘(ℝ, Fin (4*(j+1)) → ℝ) e x u := fun u =>
      DFunLike.congr_fun (e.mfderivToContinuousLinearEquiv_coe h1) u
    refine (ec v).trans (Eq.trans ?_ (ec w).symm)
    rw [hc']
    exact congrArg (mfderiv 𝓘(ℝ, Fin Q → ℝ) 𝓘(ℝ, Fin (4*(j+1)) → ℝ) T.proj (f x)) hvw
  set DT : GaussDatum (closedModel (4*(j+1))) M.space 0 Q :=
    ⟨fun x => (df x).comp (ContinuousLinearMap.fst ℝ (Fin (4*(j+1)) → ℝ) (Fin 0 → ℝ)),
      fun x v w hvw => Prod.ext (hdfi x hvw) (Subsingleton.elim _ _), by
      have htm : Continuous fun p : TangentBundle (closedModel (4*(j+1))) M.space =>
          df p.proj p.2 := by
        have h2 := hfs.continuous_tangentMap (mod_cast le_top)
        exact continuous_snd.comp
          ((tangentBundleModelSpaceHomeomorph 𝓘(ℝ, Fin Q → ℝ)).continuous.comp h2)
      exact htm.comp continuous_fst⟩ with hDT
  have hQ0 : 4*(j+1) + 0 + K = Q := by omega
  have hQ0' : Q = K + (4*(j+1)+0) := by omega
  set γ := DT.gaussMap hn hQ0 hK0 with hγ
  set γN : C(N.space, OrientedPlane Q K) :=
    γ.comp ⟨e.symm, e.symm.continuous⟩ with hγN
  have hγproj : ∀ y, (γN y).projection = T.normalProjection (T.embed y) := by
    intro y
    set x := e.symm y with hx
    have hey : e x = y := e.apply_symm_apply y
    obtain ⟨A, hA, he⟩ := exists_frame_gaussMap DT hn hQ0 hK0 x
    change (γ x).projection = _
    rw [he]
    change frameProjection A.1 = _
    rw [T.normalProjection_eq (T.embed y) y (T.retraction_embed y).symm]
    set S := LinearMap.range (T.derivative (T.embed y)).toLinearMap with hS
    set φ := positiveChart M hn x with hφd
    set B := DT.chartMatrix M φ x with hB
    obtain ⟨hφ, hxφ, -, -⟩ := positiveChart_spec M hn x
    have hBi : Function.Injective B.mulVec := injective_chartMatrix DT hφ hxφ
    have hmem : ∀ u, TubularEmbedding.toVector (B *ᵥ u) ∈ S := by
      intro u
      rw [hB, chartMatrix_mulVec]
      set w := chartInverseDeriv M φ x ((appendEquiv (4*(j+1)) 0).symm u).1 with hw
      change TubularEmbedding.toVector (df x w) ∈ S
      have hemb : MDifferentiableAt 𝓘(ℝ, Fin (4*(j+1)) → ℝ) 𝓘(ℝ, Fin Q → ℝ) T.embed (e x) :=
        T.contMDiff_embed.mdifferentiableAt h1
      have hc' := mfderiv_comp x hemb (e.contMDiff.mdifferentiableAt h1)
      set z : Fin (4*(j+1)) → ℝ :=
        mfderiv (closedModel (4*(j+1))) 𝓘(ℝ, Fin (4*(j+1)) → ℝ) e x w with hz
      set g : (Fin (4*(j+1)) → ℝ) →L[ℝ] (Fin Q → ℝ) :=
        mfderiv 𝓘(ℝ, Fin (4*(j+1)) → ℝ) 𝓘(ℝ, Fin Q → ℝ) T.embed (e x) with hg
      have hdfw : df x w = g z := DFunLike.congr_fun hc' w
      have hfix : fderiv ℝ T.retraction (T.embed (e x)) (g z) = g z := by
        have hr : MDifferentiableAt 𝓘(ℝ, Fin Q → ℝ) 𝓘(ℝ, Fin Q → ℝ) T.retraction
            (T.embed (e x)) :=
          (T.hasFDerivAt_retraction (T.embed_mem_neighbourhood (e x))).differentiableAt
            |>.mdifferentiableAt
        have h2 := mfderiv_comp (e x) hr hemb
        have he' : T.retraction ∘ T.embed = T.embed := funext T.retraction_embed
        rw [he', mfderiv_eq_fderiv] at h2
        exact (DFunLike.congr_fun h2 z).symm
      rw [hdfw]
      refine ⟨TubularEmbedding.toVector (g z), ?_⟩
      change TubularEmbedding.toVector (fderiv ℝ T.retraction (T.embed y)
        (TubularEmbedding.toVector.symm (TubularEmbedding.toVector (g z)))) = _
      rw [ContinuousLinearEquiv.symm_apply_apply, ← hey, hfix]
    set L : (Fin (4*(j+1)+0) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin Q) :=
      (TubularEmbedding.toVector : (Fin Q → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin Q)).toLinearEquiv
        |>.toLinearMap |>.comp B.mulVecLin with hL
    have hLi : Function.Injective L := TubularEmbedding.toVector.injective.comp hBi
    have hLS : LinearMap.range L = S := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rintro _ ⟨u, rfl⟩
        exact hmem u
      · rw [LinearMap.finrank_range_of_inj hLi, finrank_fin_fun, hS,
          T.finrank_range_derivative]
        rfl
    have hframe : ∀ z, frameMap A.1.transpose (frameMap A.1 z) = z := by
      intro z
      have h3 := DFunLike.congr_fun (frameMap_mul A.1.transpose A.1) z
      rw [A.2, frameMap_one] at h3
      exact h3.symm
    have hAi : Function.Injective (frameMap A.1) := fun v w hvw => by
      have h2 := congrArg (frameMap A.1.transpose) hvw
      rwa [hframe, hframe] at h2
    have hrange : LinearMap.range (frameMap A.1).toLinearMap = Sᗮ := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rintro _ ⟨z, rfl⟩
        refine (Submodule.mem_orthogonal _ _).2 fun s hs => ?_
        rw [← hLS] at hs
        obtain ⟨u, rfl⟩ := hs
        change inner ℝ (L u) (frameMap A.1 z) = 0
        rw [inner_frameMap]
        have h0 : frameMap A.1.transpose (L u) = 0 := by
          change WithLp.toLp 2 (A.1.transpose *ᵥ (B *ᵥ u)) = 0
          have h3 := congrArg Matrix.transpose hA.orthogonal
          rw [transpose_mul, transpose_transpose, transpose_zero] at h3
          rw [mulVec_mulVec, h3, zero_mulVec]
          rfl
        rw [h0, inner_zero_left]
      · have h2 := S.finrank_add_finrank_orthogonal
        rw [hS, T.finrank_range_derivative, ← hS, finrank_euclideanSpace_fin] at h2
        rw [LinearMap.finrank_range_of_inj (show Function.Injective (frameMap A.1).toLinearMap from hAi),
          finrank_euclideanSpace_fin]
        omega
    refine ContinuousLinearMap.ext fun v => ?_
    symm
    refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw => ?_
    · rw [← hrange]
      exact ⟨frameMap A.1.transpose v, rfl⟩
    · rw [← hrange] at hw
      obtain ⟨z, rfl⟩ := hw
      change inner ℝ (v - frameMap A.1 (frameMap A.1.transpose v)) (frameMap A.1 z) = 0
      rw [inner_sub_left, inner_frameMap, inner_frameMap, hframe, sub_self]
  have hNq : Q = K + (4*j+3+1) := by omega
  choose cs hcs hcsn using fun i : Fin j => exists_linearNormalizedPontryagin i.val
  set p : ∀ i : Fin (j+1), rationalCohomology N.space (4*(i.val+1)) :=
    Fin.lastCases (motive := fun i : Fin (j+1) => rationalCohomology N.space (4*(i.val+1)))
      (rationalCohomologyMap (TopCat.ofHom γN) (4*(j+1)) (planeTangentClass hNq c))
      (fun i => rationalCohomologyMap (TopCat.ofHom γN) (4*(i.val+1))
        (planeTangentClass hNq (cs i))) with hp
  have hpl : p (Fin.last j) =
      rationalCohomologyMap (TopCat.ofHom γN) (4*(j+1)) (planeTangentClass hNq c) := by
    rw [hp, Fin.lastCases_last]
  have hps : ∀ i : Fin (j+1), IsSmoothRationalPontryagin N i.val (p i) := by
    intro i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [hpl]
      exact isSmoothRationalPontryagin_gaussMap (m := 4*j+3) N T γN hγproj hNq j hc hcn
    · have e1 : p i.castSucc = rationalCohomologyMap (TopCat.ofHom γN) (4*(i.val+1))
          (planeTangentClass hNq (cs i)) := by
        rw [hp, Fin.lastCases_castSucc]
      rw [e1]
      exact isSmoothRationalPontryagin_gaussMap (m := 4*j+3) N T γN hγproj hNq i.val (hcs i)
        (hcsn i)
  have low : ∀ i : Fin (j+1), i.val < j → p i = 0 := by
    intro i hi
    have := vanish (4*(i.val+1)) (by omega) (by omega)
    exact Subsingleton.elim _ _
  have hsig : ordinarySignature N = 0 := by
    have := vanish (2*(j+1)) (by omega) (by omega)
    exact ordinarySignature_eq_zero_of_subsingleton (k := j+1) N
  have htop : p (Fin.last j) = 0 := by
    refine eq_zero_of_apply_rationalFundamentalClass N _ ?_
    by_contra hne
    exact EvenSurgery.ordinarySignature_ne_zero_of_pontryagin j N hN p hps low hne hsig
  have hT : gaussClass DT a.toFun hn hQ0 hK0 hQ0' c = 0 := by
    have e1 : γ.comp a.toFun = γN.comp a'.toFun := by
      refine ContinuousMap.ext fun z => ?_
      change γ (a.toFun z) = γ (e.symm (e (a.toFun z)))
      rw [e.symm_apply_apply]
    unfold gaussClass
    rw [← hγ, e1]
    have e2 : rationalCohomologyMap (TopCat.ofHom (γN.comp a'.toFun)) (4*(j+1))
        (planeTangentClass (q := Q) (k := K) (d := 4*(j+1)+0) hQ0' c) =
        rationalCohomologyMap (TopCat.ofHom a'.toFun) (4*(j+1)) (p (Fin.last j)) := by
      rw [hpl, rationalCohomologyMap_map]
      rfl
    rw [e2, htop, map_zero]
  have hT1 : gaussClass DT.trivial a.toFun hn (r := 1) (q := Q+1) (k := K) (by omega) hK0
      (by omega) c = 0 :=
    (gaussClass_trivial DT a.toFun hn hQ0 hK0 hQ0' (by omega) (by omega) hKe hc).trans hT
  have hT2 : gaussClass DT.trivial.trivial a.toFun hn (r := 2) (q := Q+1+1) (k := K) (by omega) hK0
      (by omega) c = 0 :=
    (gaussClass_trivial DT.trivial a.toFun hn (by omega) hK0 (by omega) (by omega) (by omega)
      hKe hc).trans hT1
  have hT3 : gaussClass DT.trivial.trivial.trivial a.toFun hn (r := 3) (q := Q+1+1+1) (k := K)
      (by omega) hK0 (by omega) c = 0 :=
    (gaussClass_trivial DT.trivial.trivial a.toFun hn (by omega) hK0 (by omega) (by omega)
      (by omega) hKe hc).trans hT2
  have key : ∀ q', q' = Q+1+1+1 → ∃ D₂ : GaussDatum (closedModel (4*(j+1))) M.space 3 q',
      ∀ (h1 : 4*(j+1) + 3 + K = q') (h2 : q' = K + (4*(j+1)+3)),
        gaussClass D₂ a.toFun hn h1 hK0 h2 c = 0 := by
    rintro _ rfl
    exact ⟨DT.trivial.trivial.trivial, fun _ _ => hT3⟩
  obtain ⟨s, hs⟩ : ∃ s, Q+1+1+1 = q + s := ⟨Q+1+1+1 - q, by omega⟩
  obtain ⟨D₂, hD₂⟩ := key (q+s) hs.symm
  have h3 : 4*(j+1) + 3 + K = q + s := by omega
  have h4 : q + s = K + (4*(j+1)+3) := by omega
  rw [← gaussClass_stabilize D a.toFun hn h hk h' hc s K (by omega) h3 hK0 h4,
    gaussClass_eq_of_same a.toFun (D.stabilize s) D₂ hn h3 hK0 h4 hc
      (fun _ h5 hk5 => homotopic_gaussMap_stabilize (D.stabilize s) D₂ hn h5 hk5)]
  exact hD₂ h3 h4

end Top

end Novikov.HomotopySphere
