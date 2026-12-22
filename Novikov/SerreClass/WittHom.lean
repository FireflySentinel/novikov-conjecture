module

public import Novikov.SerreClass.WittToK

@[expose] public section

noncomputable section

open Matrix Set Function
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

namespace Novikov.Serre.VectorK

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]
  {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def evalRing (x : X) : C(X,ℂ) →+* ℂ := (ContinuousMap.evalStarAlgHom ℂ ℂ x).toRingHom

def family (M : Matrix ι κ C(X,ℂ)) : C(X, Matrix ι κ ℂ) :=
  ⟨fun x => M.map (evalRing x),continuous_matrix fun i j => (M i j).continuous⟩

omit [CompactSpace X] [Fintype ι] [DecidableEq ι] [DecidableEq κ] in
theorem family_mul {μ : Type} [Fintype μ] (M : Matrix ι κ C(X,ℂ)) (N : Matrix κ μ C(X,ℂ)) (x : X) :
    family (M * N) x = family M x * family N x :=
  Matrix.map_mul

omit [CompactSpace X] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem family_conjTranspose (M : Matrix ι κ C(X,ℂ)) (x : X) :
    family Mᴴ x = (family M x)ᴴ :=
  rfl

omit [CompactSpace X] [DecidableEq ι] in
theorem form_regular (a : HermitianFormData C(X,ℂ) ι) :
    Regular (family a.gram) (family a.inverse) where
  self x := by
    change (family a.gram x)ᴴ = family a.gram x
    rw [← family_conjTranspose,a.gram_selfAdjoint]
  quasi x := by
    have left : a.projectionᴴ * a.gram = a.gram := by
      have idem : a.projectionᴴ * a.projectionᴴ = a.projectionᴴ := by
        have := congrArg conjTranspose a.projection_sq
        rwa [conjTranspose_mul] at this
      conv_lhs => rw [← a.gram_corner]
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,idem,a.gram_corner]
    have e : a.gram * a.inverse * a.gram = a.gram := by rw [a.gram_inverse,left]
    have := congrArg (fun M => family M x) e
    simpa only [family_mul] using this

def formSignature (a : HermitianFormData C(X,ℂ) ι) : K X := signature (form_regular a)

theorem formSignature_isometry {a : HermitianFormData C(X,ℂ) ι} {b : HermitianFormData C(X,ℂ) κ}
    (h : a.Isometry b) : formSignature a = formSignature b := by
  have back : h.backwardᴴ * a.gram * h.backward = b.gram := by
    rw [← h.preserves_gram]
    have e : h.backwardᴴ * (h.forwardᴴ * b.gram * h.forward) * h.backward =
        (h.forward * h.backward)ᴴ * b.gram * (h.forward * h.backward) := by
      simp only [conjTranspose_mul,Matrix.mul_assoc]
    rw [e,h.forward_backward,b.gram_corner]
  refine signature_isometric _ _ (family h.forward) (family h.backward) (fun x => ?_) fun x => ?_
  · have := congrArg (fun M => family M x) h.preserves_gram
    simpa only [family_mul,family_conjTranspose] using this
  · have := congrArg (fun M => family M x) back
    simpa only [family_mul,family_conjTranspose] using this

def blockHom : (Matrix ι ι ℂ × Matrix κ κ ℂ) →ₐ[ℝ] Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ where
  toFun p := fromBlocks p.1 0 0 p.2
  map_one' := fromBlocks_one
  map_mul' p q := by
    change fromBlocks (p.1 * q.1) 0 0 (p.2 * q.2) =
      fromBlocks p.1 0 0 p.2 * fromBlocks q.1 0 0 q.2
    rw [fromBlocks_multiply]
    simp
  map_zero' := fromBlocks_zero
  map_add' p q := by
    change fromBlocks (p.1 + q.1) 0 0 (p.2 + q.2) = fromBlocks p.1 0 0 p.2 + fromBlocks q.1 0 0 q.2
    rw [fromBlocks_add,add_zero,add_zero]
  commutes' c := by
    change fromBlocks (algebraMap ℝ _ c) 0 0 (algebraMap ℝ _ c) = algebraMap ℝ _ c
    simp only [Algebra.algebraMap_eq_smul_one]
    rw [← fromBlocks_one,fromBlocks_smul,smul_zero,smul_zero]

theorem cfc_fromBlocks {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} (hA : IsSelfAdjoint A)
    (hB : IsSelfAdjoint B) (f : ℝ → ℝ) :
    cfc f (fromBlocks A 0 0 B) = fromBlocks (cfc f A) 0 0 (cfc f B) := by
  have hC : IsSelfAdjoint (fromBlocks A 0 0 B) := by
    change (fromBlocks A 0 0 B)ᴴ = fromBlocks A 0 0 B
    rw [fromBlocks_conjTranspose,conjTranspose_zero,conjTranspose_zero,
      show Aᴴ = A from hA.star_eq,show Bᴴ = B from hB.star_eq]
  have fin : (spectrum ℝ A ∪ spectrum ℝ B ∪ spectrum ℝ (fromBlocks A 0 0 B)).Finite :=
    (Set.Finite.union (Set.Finite.union (Matrix.finite_real_spectrum (A := A))
      (Matrix.finite_real_spectrum (A := B)))
      (Matrix.finite_real_spectrum (A := fromBlocks A 0 0 B)))
  set p := Lagrange.interpolate fin.toFinset id f with hp
  have val : ∀ t ∈ spectrum ℝ A ∪ spectrum ℝ B ∪ spectrum ℝ (fromBlocks A 0 0 B),
      f t = p.eval t := by
    intro t ht
    exact (Lagrange.eval_interpolate_at_node f (Set.injOn_id _) (fin.mem_toFinset.mpr ht)).symm
  have step : ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (C : Matrix ν ν ℂ), IsSelfAdjoint C →
      (∀ t ∈ spectrum ℝ C, f t = p.eval t) → cfc f C = Polynomial.aeval C p := by
    intro ν _ _ C hC h
    rw [cfc_congr h,cfc_polynomial p C hC]
  rw [step A hA fun t ht => val t (Or.inl (Or.inl ht)),
    step B hB fun t ht => val t (Or.inl (Or.inr ht)),step _ hC fun t ht => val t (Or.inr ht)]
  have h := Polynomial.aeval_algHom_apply (blockHom (ι := ι) (κ := κ)) (A,B) p
  rw [Polynomial.aeval_prod_apply] at h
  exact h

omit [CompactSpace X] in
theorem gapped_mono {δ ε : ℝ} {G : C(X, Matrix ι ι ℂ)} (h : δ ≤ ε) (g : Gapped ε G) :
    Gapped δ G := fun x t ht => (g x t ht).imp id fun e => h.trans e

omit [CompactSpace X] [DecidableEq ι] [DecidableEq κ] in
theorem equivalent_blocks {P : C(X, Matrix ι ι ℂ)} {Q : C(X, Matrix κ κ ℂ)}
    {R : C(X, Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)} {hi hh hi' hh' hi'' hh''}
    (h : ∀ x, R x = fromBlocks (P x) 0 0 (Q x)) :
    Equivalent ((ofIndex P hi hh).add (ofIndex Q hi' hh')) (ofIndex R hi'' hh'') := by
  refine equivalent_of_reindex
    ((finSumFinEquiv.symm.trans ((Fintype.equivFin ι).symm.sumCongr
      (Fintype.equivFin κ).symm)).trans (Fintype.equivFin (ι ⊕ κ))) fun x => ?_
  have key : ∀ M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ, M = fromBlocks (P x) 0 0 (Q x) →
      reindex (Fintype.equivFin (ι ⊕ κ)) (Fintype.equivFin (ι ⊕ κ)) M =
        reindex ((finSumFinEquiv.symm.trans ((Fintype.equivFin ι).symm.sumCongr
          (Fintype.equivFin κ).symm)).trans (Fintype.equivFin (ι ⊕ κ)))
          ((finSumFinEquiv.symm.trans ((Fintype.equivFin ι).symm.sumCongr
            (Fintype.equivFin κ).symm)).trans (Fintype.equivFin (ι ⊕ κ)))
          (blockMat (reindex (Fintype.equivFin ι) (Fintype.equivFin ι) (P x))
            (reindex (Fintype.equivFin κ) (Fintype.equivFin κ) (Q x))) := by
    intro M hM
    subst hM
    have e : blockMat (reindex (Fintype.equivFin ι) (Fintype.equivFin ι) (P x))
        (reindex (Fintype.equivFin κ) (Fintype.equivFin κ) (Q x)) =
        reindex (((Fintype.equivFin ι).sumCongr (Fintype.equivFin κ)).trans finSumFinEquiv)
          (((Fintype.equivFin ι).sumCongr (Fintype.equivFin κ)).trans finSumFinEquiv)
          (fromBlocks (P x) 0 0 (Q x)) := by
      ext i j
      obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
      obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective j
      cases i <;> cases j <;> simp [blockMat,-finSumFinEquiv_apply_left,
        -finSumFinEquiv_apply_right]
    rw [e]
    ext i j
    simp only [reindex_apply,submatrix_apply]
    congr 1 <;> simp [Equiv.sumCongr_symm,-finSumFinEquiv_apply_left,
      -finSumFinEquiv_apply_right]
  exact key (R x) (h x)

theorem signature_sum {G H : C(X, Matrix ι ι ℂ)} {G' H' : C(X, Matrix κ κ ℂ)}
    {G'' H'' : C(X, Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)} (r : Regular G H) (r' : Regular G' H')
    (r'' : Regular G'' H'') (hG : ∀ x, G'' x = fromBlocks (G x) 0 0 (G' x)) :
    signature r'' = signature r + signature r' := by
  have key : ∀ {G H : C(X, Matrix ι ι ℂ)} {G' H' : C(X, Matrix κ κ ℂ)}
      {G'' H'' : C(X, Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)} (r : Regular G H) (r' : Regular G' H')
      (r'' : Regular G'' H''), (∀ x, G'' x = fromBlocks (G x) 0 0 (G' x)) →
      cls (posBundle r'') = cls (posBundle r) + cls (posBundle r') := by
    intro G H G' H' G'' H'' r r' r'' hG
    set δ := min (gap H) (min (gap H') (gap H'')) with hδ
    have δpos : 0 < δ := lt_min (gap_pos H) (lt_min (gap_pos H') (gap_pos H''))
    have g : Gapped δ G := gapped_mono (min_le_left _ _) (gapped_of_regular r)
    have g' : Gapped δ G' :=
      gapped_mono ((min_le_right _ _).trans (min_le_left _ _)) (gapped_of_regular r')
    have g'' : Gapped δ G'' :=
      gapped_mono ((min_le_right _ _).trans (min_le_right _ _)) (gapped_of_regular r'')
    have blocks : ∀ x, posProj G'' H'' r''.self x =
        fromBlocks (posProj G H r.self x) 0 0 (posProj G' H' r'.self x) := by
      intro x
      rw [posProj_eq r'' δpos g'',posProj_eq r δpos g,posProj_eq r' δpos g',hG,
        cfc_fromBlocks (r.self x) (r'.self x)]
    have e : Equivalent ((posBundle r).add (posBundle r')) (posBundle r'') :=
      equivalent_blocks blocks
    have q : (Quotient.mk _ (posBundle r'') : Classes X) =
        Quotient.mk _ (posBundle r) + Quotient.mk _ (posBundle r') :=
      (Quotient.sound e).symm
    unfold cls
    rw [q,map_add]
  have neg : ∀ x, (-G'') x = fromBlocks ((-G) x) 0 0 ((-G') x) := fun x => by
    change -G'' x = fromBlocks (-G x) 0 0 (-G' x)
    rw [hG,fromBlocks_neg,neg_zero,neg_zero]
  unfold signature
  rw [key r r' r'' hG,key r.neg r'.neg r''.neg neg]
  abel

theorem formSignature_sum (a : HermitianFormData C(X,ℂ) ι) (b : HermitianFormData C(X,ℂ) κ) :
    formSignature (a.orthogonalSum b) = formSignature a + formSignature b := by
  refine signature_sum (form_regular a) (form_regular b) (form_regular (a.orthogonalSum b))
    fun x => ?_
  change (fromBlocks a.gram 0 0 b.gram).map (evalRing x) =
    fromBlocks (a.gram.map (evalRing x)) 0 0 (b.gram.map (evalRing x))
  rw [fromBlocks_map,Matrix.map_zero _ (map_zero _),Matrix.map_zero _ (map_zero _)]

theorem signature_eq_zero {G H : C(X, Matrix ι ι ℂ)} (r : Regular G H) (J : Matrix ι ι ℂ)
    (hJ : Jᴴ = J) (hJJ : J * J = 1) (h : ∀ x, J * G x * J = -G x) : signature r = 0 := by
  have unit : J ∈ unitary (Matrix ι ι ℂ) := by
    rw [Unitary.mem_iff,star_eq_conjTranspose,hJ]
    exact ⟨hJJ,hJJ⟩
  have rn := r.neg
  set δ := min (gap H) (gap (-H)) with hδ
  have δpos : 0 < δ := lt_min (gap_pos H) (gap_pos (-H))
  have g := gapped_mono (min_le_left (gap H) (gap (-H))) (gapped_of_regular r)
  have gn := gapped_mono (min_le_right (gap H) (gap (-H))) (gapped_of_regular r.neg)
  have conj : ∀ x, posProj (-G) (-H) r.neg.self x = J * posProj G H r.self x * J := by
    intro x
    rw [posProj_eq r.neg δpos gn,posProj_eq r δpos g]
    let φ := (Unitary.conjStarAlgAut ℝ (Matrix ι ι ℂ) ⟨J,unit⟩).toStarAlgHom
    have val : ∀ M, φ M = J * M * J := fun M => by
      change J * M * star J = J * M * J
      rw [star_eq_conjTranspose,hJ]
    have c : Continuous φ := by
      have e : (φ : Matrix ι ι ℂ → Matrix ι ι ℂ) = fun M => J * M * J := funext val
      rw [e]
      exact (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
    have m := StarAlgHom.map_cfc (R := ℝ) φ (ramp δ) (G x) (continuous_ramp δ).continuousOn c
      (r.self x) ((r.self x).map φ)
    rw [val,val,h] at m
    exact m.symm
  have e : Equivalent (posBundle r) (posBundle r.neg) := by
    let v : C(X, Matrix ι ι ℂ) := ⟨fun x => J * posProj G H r.self x,
      continuous_const.matrix_mul (posProj G H r.self).continuous⟩
    refine ofIndex_equivalent v fun x => ?_
    have ph := posProj_self G H r.self x
    have pi := posProj_idem r x
    change (J * posProj G H r.self x)ᴴ * (J * posProj G H r.self x) = posProj G H r.self x ∧
      J * posProj G H r.self x * (J * posProj G H r.self x)ᴴ = posProj (-G) (-H) r.neg.self x
    rw [conjTranspose_mul,hJ,ph,conj]
    constructor
    · rw [Matrix.mul_assoc,← Matrix.mul_assoc J J,hJJ,Matrix.one_mul,pi]
    · rw [Matrix.mul_assoc,← Matrix.mul_assoc (posProj G H r.self x) (posProj G H r.self x),pi,
        Matrix.mul_assoc]
  have q : (Quotient.mk _ (posBundle r) : Classes X) = Quotient.mk _ (posBundle r.neg) :=
    Quotient.sound e
  unfold signature cls
  rw [q,sub_self]

theorem formSignature_hyperbolic {n : ℕ} (p : Matrix (Fin n) (Fin n) C(X,ℂ)) (hp : p * p = p) :
    formSignature (HermitianFormData.hyperbolic p hp) = 0 := by
  refine signature_eq_zero (form_regular _) (fromBlocks 1 0 0 (-1)) ?_ ?_ fun x => ?_
  · simp [fromBlocks_conjTranspose]
  · rw [fromBlocks_multiply]
    simp [← fromBlocks_one]
  · change fromBlocks 1 0 0 (-1) * (fromBlocks 0 pᴴ p 0).map (evalRing x) * fromBlocks 1 0 0 (-1) =
      -(fromBlocks 0 pᴴ p 0).map (evalRing x)
    rw [fromBlocks_map,Matrix.map_zero _ (map_zero _),fromBlocks_multiply,fromBlocks_multiply,
      fromBlocks_neg]
    simp

def wittHom : Witt C(X,ℂ) →+ K X :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift fun b : HermitianForm C(X,ℂ) =>
    formSignature b.data) (by
    apply (AddSubgroup.closure_le _).mpr
    intro z hz
    change HermitianForm.WittRelation C(X,ℂ) z at hz
    change FreeAbelianGroup.lift (fun b : HermitianForm C(X,ℂ) => formSignature b.data) z = 0
    cases hz with
    | isometry a b h =>
      rw [map_sub,HermitianForm.generator,HermitianForm.generator,FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of,formSignature_isometry h,sub_self]
    | sum a b c h =>
      rw [map_sub,map_sub,HermitianForm.generator,HermitianForm.generator,
        HermitianForm.generator,FreeAbelianGroup.lift_apply_of,FreeAbelianGroup.lift_apply_of,
        FreeAbelianGroup.lift_apply_of,← formSignature_isometry h,formSignature_sum]
      abel
    | hyperbolic b n p hp h =>
      rw [HermitianForm.generator,FreeAbelianGroup.lift_apply_of,← formSignature_isometry h,
        formSignature_hyperbolic])

theorem wittHom_of (b : HermitianForm C(X,ℂ)) : wittHom (Witt.of b) = formSignature b.data := by
  change FreeAbelianGroup.lift (fun b : HermitianForm C(X,ℂ) => formSignature b.data)
    (FreeAbelianGroup.of b) = _
  rw [FreeAbelianGroup.lift_apply_of]

end Novikov.Serre.VectorK
