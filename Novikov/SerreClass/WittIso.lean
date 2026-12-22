module

public import Novikov.SerreClass.WittHom
public import Novikov.SerreClass.KDescent

@[expose] public section

noncomputable section

open Matrix Set Function
open scoped ComplexOrder Matrix.Norms.L2Operator MatrixOrder

namespace Novikov.Serre.VectorK

variable {X Y : Type} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace Y] [CompactSpace Y]
  {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq ι] [DecidableEq κ]

def unfamily (P : C(X, Matrix ι κ ℂ)) : Matrix ι κ C(X,ℂ) :=
  of fun i j => ⟨fun x => P x i j,P.continuous.matrix_elem i j⟩

omit [CompactSpace X] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem family_unfamily (P : C(X, Matrix ι κ ℂ)) (x : X) : family (unfamily P) x = P x :=
  rfl

omit [CompactSpace X] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem family_injective {M N : Matrix ι κ C(X,ℂ)} (h : ∀ x, family M x = family N x) : M = N := by
  ext i j x
  exact congrFun (congrFun (h x) i) j

def positiveData (P : C(X, Matrix ι ι ℂ)) (hi : ∀ x, P x * P x = P x) (hh : ∀ x, (P x)ᴴ = P x) :
    HermitianFormData C(X,ℂ) ι :=
  HermitianFormData.projectionForm (unfamily P) 1
    (family_injective fun x => by rw [family_mul]; exact hi x) conjTranspose_one
    (one_mul 1) (by
      rw [mul_one,one_mul]
      exact family_injective fun x => by rw [family_conjTranspose]; exact hh x)

def positiveForm (p : Bundle X) : HermitianForm C(X,ℂ) :=
  ⟨p.n,positiveData p.proj p.idem p.herm⟩

omit [CompactSpace X] in
theorem positive_isometry {p q : Bundle X} (h : Equivalent p q) :
    Nonempty ((positiveForm p).data.Isometry (positiveForm q).data) := by
  obtain ⟨v,hv⟩ := h
  let w : C(X, Matrix (Fin p.n) (Fin q.n) ℂ) :=
    ⟨fun x => (v x)ᴴ,v.continuous.matrix_conjTranspose⟩
  have vp : ∀ x, v x * p.proj x = v x := fun x =>
    isometry_mul_proj (hv x).1 (p.idem x) (p.herm x)
  have wq : ∀ x, (v x)ᴴ * q.proj x = (v x)ᴴ := fun x =>
    isometry_mul_proj (by rw [conjTranspose_conjTranspose]; exact (hv x).2) (q.idem x) (q.herm x)
  have qv : ∀ x, q.proj x * v x = v x := fun x => by
    have := congrArg conjTranspose (wq x)
    rwa [conjTranspose_mul,conjTranspose_conjTranspose,q.herm] at this
  have pw : ∀ x, p.proj x * (v x)ᴴ = (v x)ᴴ := fun x => by
    have := congrArg conjTranspose (vp x)
    rwa [conjTranspose_mul,p.herm] at this
  have eg : ∀ r : Bundle X, (positiveForm r).data.gram = unfamily r.proj := fun r => one_mul _
  refine ⟨{
    forward := unfamily v
    backward := unfamily w
    forward_corner := family_injective fun x => ?_
    backward_corner := family_injective fun x => ?_
    backward_forward := family_injective fun x => ?_
    forward_backward := family_injective fun x => ?_
    preserves_gram := ?_ }⟩
  · change family (unfamily q.proj * unfamily v * unfamily p.proj) x = v x
    rw [family_mul,family_mul]
    change q.proj x * v x * p.proj x = v x
    rw [qv,vp]
  · change family (unfamily p.proj * unfamily w * unfamily q.proj) x = (v x)ᴴ
    rw [family_mul,family_mul]
    change p.proj x * (v x)ᴴ * q.proj x = (v x)ᴴ
    rw [pw,wq]
  · change family (unfamily w * unfamily v) x = p.proj x
    rw [family_mul]
    exact (hv x).1
  · change family (unfamily v * unfamily w) x = q.proj x
    rw [family_mul]
    exact (hv x).2
  · rw [eg,eg]
    refine family_injective fun x => ?_
    refine (family_mul _ _ x).trans ?_
    refine (congrArg₂ (· * ·) (family_mul _ _ x) rfl).trans ?_
    change (v x)ᴴ * q.proj x * v x = p.proj x
    rw [wq]
    exact (hv x).1

omit [CompactSpace X] [DecidableEq ι] in
theorem data_ext {R : Type*} [Ring R] [StarRing R] {a b : HermitianFormData R ι}
    (h₁ : a.projection = b.projection) (h₂ : a.gram = b.gram) (h₃ : a.inverse = b.inverse) :
    a = b := by
  cases a
  cases b
  subst h₁ h₂ h₃
  rfl

omit [CompactSpace X] in
theorem positiveData_gram (P : C(X, Matrix ι ι ℂ)) (hi : ∀ x, P x * P x = P x)
    (hh : ∀ x, (P x)ᴴ = P x) : (positiveData P hi hh).gram = unfamily P :=
  one_mul _

omit [CompactSpace X] in
theorem positiveData_inverse (P : C(X, Matrix ι ι ℂ)) (hi : ∀ x, P x * P x = P x)
    (hh : ∀ x, (P x)ᴴ = P x) : (positiveData P hi hh).inverse = unfamily P :=
  mul_one _

omit [CompactSpace X] in
theorem positiveData_reindex {P : C(X, Matrix ι ι ℂ)} {Q : C(X, Matrix κ κ ℂ)} {hi hh hi' hh'}
    (e : ι ≃ κ) (h : ∀ x, Q x = (P x).submatrix e.symm e.symm) :
    Witt.ofData (positiveData Q hi' hh') = Witt.ofData (positiveData P hi hh) := by
  have u : unfamily Q = (unfamily P).submatrix e.symm e.symm :=
    family_injective fun x => h x
  have eq : positiveData Q hi' hh' = (positiveData P hi hh).reindex e := by
    refine data_ext u ?_ ?_
    · change (positiveData Q hi' hh').gram = (positiveData P hi hh).gram.submatrix e.symm e.symm
      rw [positiveData_gram,positiveData_gram,u]
    · change (positiveData Q hi' hh').inverse =
        (positiveData P hi hh).inverse.submatrix e.symm e.symm
      rw [positiveData_inverse,positiveData_inverse,u]
  rw [eq]
  exact (Witt.ofData_isometry _ _ ((positiveData P hi hh).reindexIsometry e)).symm

omit [CompactSpace X] in
theorem positiveData_blocks {P : C(X, Matrix ι ι ℂ)} {Q : C(X, Matrix κ κ ℂ)}
    {R : C(X, Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)} {hi hh hi' hh' hi'' hh''}
    (h : ∀ x, R x = fromBlocks (P x) 0 0 (Q x)) :
    Witt.ofData (positiveData R hi'' hh'') =
      Witt.ofData (positiveData P hi hh) + Witt.ofData (positiveData Q hi' hh') := by
  have u : unfamily R = fromBlocks (unfamily P) 0 0 (unfamily Q) := by
    refine family_injective fun x => ?_
    change R x = (fromBlocks (unfamily P) 0 0 (unfamily Q)).map (evalRing x)
    rw [fromBlocks_map,Matrix.map_zero _ (map_zero _),Matrix.map_zero _ (map_zero _)]
    exact h x
  have eq : positiveData R hi'' hh'' =
      (positiveData P hi hh).orthogonalSum (positiveData Q hi' hh') := by
    refine data_ext u ?_ ?_
    · change (positiveData R hi'' hh'').gram =
        fromBlocks (positiveData P hi hh).gram 0 0 (positiveData Q hi' hh').gram
      rw [positiveData_gram,positiveData_gram,positiveData_gram,u]
    · change (positiveData R hi'' hh'').inverse =
        fromBlocks (positiveData P hi hh).inverse 0 0 (positiveData Q hi' hh').inverse
      rw [positiveData_inverse,positiveData_inverse,positiveData_inverse,u]
  rw [eq]
  exact Witt.ofData_sum _ _

theorem form_splits (a : HermitianFormData C(X,ℂ) ι) (P N : C(X, Matrix ι ι ℂ))
    (hP : ∀ x, P x = posProj (family a.gram) (family a.inverse) (form_regular a).self x)
    (hN : ∀ x, N x = posProj (-family a.gram) (-family a.inverse) (form_regular a).neg.self x)
    (Pi_ : ∀ x, P x * P x = P x) (Ph : ∀ x, (P x)ᴴ = P x) (Ni : ∀ x, N x * N x = N x)
    (Nh : ∀ x, (N x)ᴴ = N x) :
    Nonempty (a.Isometry ((positiveData P Pi_ Ph).orthogonalSum
      (positiveData N Ni Nh).negative)) := by
  set G := family a.gram with hG
  set H := family a.inverse with hH
  have r : Regular G H := form_regular a
  have key : ∀ x, ∃ s : Matrix ι ι ℂ, sᴴ = s ∧ s * (P x - N x) * s = G x ∧
      s * H x * s = P x - N x ∧ P x * N x = 0 ∧ N x * P x = 0 ∧
      (∃ m : Matrix ι ι ℂ, s = m * G x) ∧ s = cfc (fun t => Real.sqrt |t|) (G x) := by
    intro x
    have self : IsSelfAdjoint (G x) := r.self x
    have fin : (spectrum ℝ (G x)).Finite := Matrix.finite_real_spectrum (A := G x)
    have con : ∀ f : ℝ → ℝ, ContinuousOn f (spectrum ℝ (G x)) := fun f => fin.continuousOn f
    have val := fun t (ht : t ∈ spectrum ℝ (G x)) =>
      ramp_value (gap_pos H) (gapped_of_regular r) x ht
    have gN : gap (-H) = gap H := by rw [gap,gap,norm_neg]
    set χ : ℝ → ℝ := ramp (gap H) with hχ
    set ψ : ℝ → ℝ := fun t => ramp (gap H) (-t) with hψ
    have eP : P x = cfc χ (G x) := hP x
    have eN : N x = cfc ψ (G x) := by
      rw [hN x]
      change cfc (ramp (gap (-H))) (-G x) = cfc ψ (G x)
      rw [gN,hψ,cfc_comp_neg (ramp (gap H)) (G x) (continuous_ramp _).continuousOn self]
    have sign : ∀ t ∈ spectrum ℝ (G x), χ t * ψ t = 0 ∧ (χ t - ψ t) * t = |t| ∧
        (t = 0 → χ t = 0 ∧ ψ t = 0) ∧ (t ≠ 0 → (χ t - ψ t) * (χ t - ψ t) = 1) := by
      intro t ht
      rcases lt_trichotomy t 0 with c | c | c
      · have a0 : χ t = 0 := ramp_of_nonpos (gap_pos H) c.le
        have b1 : ψ t = 1 := by
          refine ramp_of_ge (gap_pos H) ?_
          rcases gapped_of_regular r x t ht with e | e
          · exact absurd e c.ne
          · rwa [abs_of_neg c] at e
        rw [a0,b1,abs_of_neg c]
        exact ⟨zero_mul _,by ring,fun e => absurd e c.ne,fun _ => by ring⟩
      · have a0 : χ t = 0 := ramp_of_nonpos (gap_pos H) c.le
        have b0 : ψ t = 0 := ramp_of_nonpos (gap_pos H) (by rw [c,neg_zero])
        rw [a0,b0,c]
        exact ⟨zero_mul _,by simp,fun _ => ⟨rfl,rfl⟩,fun e => absurd rfl e⟩
      · have a1 : χ t = 1 := by
          refine ramp_of_ge (gap_pos H) ?_
          rcases gapped_of_regular r x t ht with e | e
          · exact absurd e c.ne'
          · rwa [abs_of_pos c] at e
        have b0 : ψ t = 0 := ramp_of_nonpos (gap_pos H) (by linarith)
        rw [a1,b0,abs_of_pos c]
        exact ⟨mul_zero _,by ring,fun e => absurd e c.ne',fun _ => by ring⟩
    set σ₀ : ℝ → ℝ := fun t => Real.sqrt |t| with hσ
    set k : ℝ → ℝ := fun t => t⁻¹ * Real.sqrt |t| with hk
    set s := cfc σ₀ (G x) with hs
    have sh : sᴴ = s := (cfc_predicate σ₀ (G x) : IsSelfAdjoint (cfc σ₀ (G x))).star_eq
    have diff : P x - N x = cfc (fun t => χ t - ψ t) (G x) := by
      rw [eP,eN,cfc_sub (a := G x) (f := χ) (g := ψ) (hf := con χ) (hg := con ψ)]
    have sGs : s * (P x - N x) * s = G x := by
      rw [diff,hs,← cfc_mul σ₀ (fun t => χ t - ψ t) (G x) (con _) (con _),
        ← cfc_mul (fun t => σ₀ t * (χ t - ψ t)) σ₀ (G x) (con _) (con _)]
      conv_rhs => rw [← cfc_id' ℝ (G x) self]
      refine cfc_congr fun t ht => ?_
      have h := (sign t ht).2.1
      change Real.sqrt |t| * (χ t - ψ t) * Real.sqrt |t| = t
      rw [mul_right_comm,Real.mul_self_sqrt (abs_nonneg t),← h]
      rcases eq_or_ne t 0 with c | c
      · simp [c]
      · have q := (sign t ht).2.2.2 c
        linear_combination t * q
    have sm : s = cfc k (G x) * G x := by
      conv_rhs => arg 2; rw [← cfc_id' ℝ (G x) self]
      rw [← cfc_mul k (fun t => t) (G x) (con _) (con _),hs]
      refine cfc_congr fun t ht => ?_
      change Real.sqrt |t| = t⁻¹ * Real.sqrt |t| * t
      rcases eq_or_ne t 0 with c | c
      · simp [c]
      · field_simp
    have sHs : s * H x * s = P x - N x := by
      have comm : G x * cfc k (G x) = cfc k (G x) * G x := by
        have h : Commute (G x) (cfc k (G x)) :=
          ((Commute.refl (G x)).cfc_real k).symm
        exact h.eq
      have sm' : s = G x * cfc k (G x) := by rw [sm,comm]
      have e : s * H x * s = cfc k (G x) * (G x * H x * G x) * cfc k (G x) := by
        conv_lhs => arg 1; arg 1; rw [sm]
        conv_lhs => arg 2; rw [sm']
        simp only [Matrix.mul_assoc]
      rw [e,r.quasi,Matrix.mul_assoc,← sm',diff,hs,← cfc_mul k σ₀ (G x) (con _) (con _)]
      refine cfc_congr fun t ht => ?_
      change t⁻¹ * Real.sqrt |t| * Real.sqrt |t| = χ t - ψ t
      rcases eq_or_ne t 0 with c | c
      · have z := (sign t ht).2.2.1 c
        rw [z.1,z.2,c]
        simp
      · rw [mul_assoc,Real.mul_self_sqrt (abs_nonneg t),← (sign t ht).2.1]
        field_simp
    have PN : P x * N x = 0 := by
      rw [eP,eN,← cfc_mul χ ψ (G x) (con _) (con _),← cfc_const_zero ℝ (G x)]
      exact cfc_congr fun t ht => (sign t ht).1
    have NP : N x * P x = 0 := by
      rw [eP,eN,← cfc_mul ψ χ (G x) (con _) (con _),← cfc_const_zero ℝ (G x)]
      refine cfc_congr fun t ht => ?_
      change ψ t * χ t = 0
      rw [mul_comm]
      exact (sign t ht).1
    exact ⟨s,sh,sGs,sHs,PN,NP,⟨_,sm⟩,rfl⟩
  choose S Sh SGS SHS PN NP Sm Se using key
  have Sc : Continuous S := by
    have e : S = fun x => cfc (fun t => Real.sqrt |t|) (G x) := funext Se
    rw [e]
    exact continuous_cfc_family r.self _ (Real.continuous_sqrt.comp continuous_abs)
  let E := family a.projection
  have Ei : ∀ x, E x * E x = E x := fun x => by
    rw [← family_mul,a.projection_sq]
  have corner : ∀ x, (E x)ᴴ * G x * E x = G x := fun x => by
    change (family a.projection x)ᴴ * family a.gram x * family a.projection x = family a.gram x
    rw [← family_conjTranspose,← family_mul,← family_mul,a.gram_corner]
  have GE : ∀ x, G x * E x = G x := fun x => by
    conv_lhs => arg 1; rw [← corner x]
    rw [Matrix.mul_assoc,Ei,corner]
  have SE : ∀ x, S x * E x = S x := fun x => by
    obtain ⟨m,hm⟩ := Sm x
    rw [hm,Matrix.mul_assoc,GE]
  have EH : ∀ x, E x * H x = H x := fun x => by
    have c : E x * H x * (E x)ᴴ = H x := by
      change family a.projection x * family a.inverse x * (family a.projection x)ᴴ =
        family a.inverse x
      rw [← family_conjTranspose,← family_mul,← family_mul,a.inverse_corner]
    conv_lhs => arg 2; rw [← c]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Ei,c]
  have HG : ∀ x, H x * G x = E x := fun x => by
    change family a.inverse x * family a.gram x = family a.projection x
    rw [← family_mul,a.inverse_gram]
  let Sf : C(X, Matrix ι ι ℂ) := ⟨S,Sc⟩
  let f : C(X, Matrix (ι ⊕ ι) ι ℂ) := ⟨fun x => fromRows (P x * S x) (N x * S x),by
    refine continuous_matrix fun i j => ?_
    cases i with
    | inl i => exact (P.continuous.matrix_mul Sc).matrix_elem i j
    | inr i => exact (N.continuous.matrix_mul Sc).matrix_elem i j⟩
  let g : C(X, Matrix ι (ι ⊕ ι) ℂ) :=
    ⟨fun x => fromCols (H x * S x * P x) (-(H x * S x * N x)),by
      have c1 := (H.continuous.matrix_mul Sc).matrix_mul P.continuous
      have c2 := (H.continuous.matrix_mul Sc).matrix_mul N.continuous
      refine continuous_matrix fun i j => ?_
      cases j with
      | inl j => exact c1.matrix_elem i j
      | inr j => exact (c2.matrix_elem i j).neg⟩
  set b := (positiveData P Pi_ Ph).orthogonalSum (positiveData N Ni Nh).negative with hb
  have bp : ∀ x, family b.projection x = fromBlocks (P x) 0 0 (N x) := fun x => by
    change (fromBlocks (unfamily P) 0 0 (unfamily N)).map (evalRing x) = _
    rw [fromBlocks_map]
    rfl
  have bg : ∀ x, family b.gram x = fromBlocks (P x) 0 0 (-N x) := fun x => by
    have e : b.gram = fromBlocks (unfamily P) 0 0 (-unfamily N) := by
      change fromBlocks (positiveData P Pi_ Ph).gram 0 0 (-(positiveData N Ni Nh).gram) = _
      rw [positiveData_gram,positiveData_gram]
    rw [e]
    change (fromBlocks (unfamily P) 0 0 (-unfamily N)).map (evalRing x) = _
    rw [fromBlocks_map]
    refine congrArg (fromBlocks (P x) 0 0) ?_
    ext i j
    exact map_neg (evalRing x) _
  refine ⟨{
    forward := unfamily f
    backward := unfamily g
    forward_corner := family_injective fun x => ?_
    backward_corner := family_injective fun x => ?_
    backward_forward := family_injective fun x => ?_
    forward_backward := family_injective fun x => ?_
    preserves_gram := family_injective fun x => ?_ }⟩
  · rw [family_mul,family_mul,bp,family_unfamily]
    change fromBlocks (P x) 0 0 (N x) * fromRows (P x * S x) (N x * S x) * E x =
      fromRows (P x * S x) (N x * S x)
    rw [fromBlocks_mul_fromRows]
    simp only [Matrix.zero_mul,add_zero,zero_add,← Matrix.mul_assoc,Pi_,Ni]
    rw [fromRows_mul,Matrix.mul_assoc,Matrix.mul_assoc,SE]
  · rw [family_mul,family_mul,bp,family_unfamily]
    change E x * fromCols (H x * S x * P x) (-(H x * S x * N x)) * fromBlocks (P x) 0 0 (N x) =
      fromCols (H x * S x * P x) (-(H x * S x * N x))
    rw [mul_fromCols,fromCols_mul_fromBlocks]
    simp only [Matrix.mul_zero,add_zero,zero_add,Matrix.mul_neg,Matrix.neg_mul,
      ← Matrix.mul_assoc,EH]
    rw [Matrix.mul_assoc _ (P x),Pi_,Matrix.mul_assoc _ (N x),Ni]
  · rw [family_mul,family_unfamily,family_unfamily]
    change fromCols (H x * S x * P x) (-(H x * S x * N x)) * fromRows (P x * S x) (N x * S x) =
      E x
    have e1 : H x * S x * P x * (P x * S x) = H x * (S x * P x * S x) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (P x) (P x),Pi_]
    have e2 : H x * S x * N x * (N x * S x) = H x * (S x * N x * S x) := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (N x) (N x),Ni]
    rw [fromCols_mul_fromRows,Matrix.neg_mul,e1,e2,← sub_eq_add_neg,← Matrix.mul_sub,
      ← Matrix.sub_mul,← Matrix.mul_sub,SGS,HG]
  · rw [family_mul,family_unfamily,family_unfamily,bp]
    change fromRows (P x * S x) (N x * S x) * fromCols (H x * S x * P x) (-(H x * S x * N x)) =
      fromBlocks (P x) 0 0 (N x)
    have mid : ∀ A B : Matrix ι ι ℂ, A * S x * (H x * S x * B) = A * (P x - N x) * B := by
      intro A B
      rw [← SHS x]
      simp only [Matrix.mul_assoc]
    rw [fromRows_mul_fromCols]
    simp only [Matrix.mul_neg,mid]
    have a1 : P x * (P x - N x) * P x = P x := by
      rw [Matrix.mul_sub,Pi_,PN,sub_zero,Pi_]
    have a2 : P x * (P x - N x) * N x = 0 := by
      rw [Matrix.mul_sub,Pi_,PN,sub_zero,PN]
    have a3 : N x * (P x - N x) * P x = 0 := by
      rw [Matrix.mul_sub,NP,Ni,zero_sub,Matrix.neg_mul,NP,neg_zero]
    have a4 : N x * (P x - N x) * N x = -N x := by
      rw [Matrix.mul_sub,NP,Ni,zero_sub,Matrix.neg_mul,Ni]
    rw [a1,a2,a3,a4,neg_zero,neg_neg]
  · rw [family_mul,family_mul,family_conjTranspose,bg,family_unfamily]
    change (fromRows (P x * S x) (N x * S x))ᴴ * fromBlocks (P x) 0 0 (-N x) *
      fromRows (P x * S x) (N x * S x) = G x
    have c1 : (P x * S x)ᴴ = S x * P x := by rw [conjTranspose_mul,Sh,Ph]
    have c2 : (N x * S x)ᴴ = S x * N x := by rw [conjTranspose_mul,Sh,Nh]
    rw [conjTranspose_fromRows_eq_fromCols_conjTranspose,c1,c2,fromCols_mul_fromBlocks,
      fromCols_mul_fromRows]
    simp only [Matrix.mul_zero,add_zero,zero_add,Matrix.mul_neg,Matrix.neg_mul]
    have e1 : S x * P x * P x * (P x * S x) = S x * P x * S x := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (P x) (P x) (S x),Pi_,← Matrix.mul_assoc (P x) (P x) (S x),Pi_]
    have e2 : S x * N x * N x * (N x * S x) = S x * N x * S x := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (N x) (N x) (S x),Ni,← Matrix.mul_assoc (N x) (N x) (S x),Ni]
    rw [e1,e2,← sub_eq_add_neg,← Matrix.sub_mul,← Matrix.mul_sub,SGS]

def bundleWitt (p : Bundle X) : Witt C(X,ℂ) := Witt.ofData (positiveData p.proj p.idem p.herm)

omit [CompactSpace X] in
theorem bundleWitt_add (p q : Bundle X) : bundleWitt (p.add q) = bundleWitt p + bundleWitt q := by
  let R : C(X, Matrix (Fin p.n ⊕ Fin q.n) (Fin p.n ⊕ Fin q.n) ℂ) :=
    ⟨fun x => fromBlocks (p.proj x) 0 0 (q.proj x),Continuous.matrix_fromBlocks p.proj.continuous
      continuous_const continuous_const q.proj.continuous⟩
  have hi : ∀ x, R x * R x = R x := fun x => by
    change fromBlocks _ 0 0 _ * fromBlocks _ 0 0 _ = fromBlocks _ 0 0 _
    rw [fromBlocks_multiply]
    simp [p.idem,q.idem]
  have hh : ∀ x, (R x)ᴴ = R x := fun x => by
    change (fromBlocks _ 0 0 _)ᴴ = fromBlocks _ 0 0 _
    rw [fromBlocks_conjTranspose,p.herm,q.herm,conjTranspose_zero,conjTranspose_zero]
  exact (positiveData_reindex (P := R) (Q := (p.add q).proj) (hi := hi) (hh := hh)
    finSumFinEquiv (fun _ => rfl)).trans (positiveData_blocks fun _ => rfl)

def classWitt : Classes X →+ Witt C(X,ℂ) :=
  AddMonoidHom.mk' (Quotient.lift bundleWitt fun _ _ h => by
    obtain ⟨i⟩ := positive_isometry h
    exact Witt.ofData_isometry _ _ i) fun a b =>
      Quotient.inductionOn₂ a b fun p q => bundleWitt_add p q

def toWitt : K X →+ Witt C(X,ℂ) := Algebra.GrothendieckAddGroup.lift classWitt

omit [CompactSpace X] in
theorem toWitt_cls (p : Bundle X) : toWitt (cls p) = bundleWitt p :=
  DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply classWitt)
    (Quotient.mk _ p)

theorem wittHom_toWitt (z : K X) : wittHom (toWitt z) = z := by
  have key : ∀ p : Bundle X, wittHom (toWitt (cls p)) = cls p := by
    intro p
    rw [toWitt_cls]
    unfold bundleWitt
    set a := positiveData p.proj p.idem p.herm with ha
    change wittHom (Witt.of a.toFin) = cls p
    rw [wittHom_of]
    change formSignature (a.reindex (Fintype.equivFin (Fin p.n))) = cls p
    rw [← formSignature_isometry (a.reindexIsometry (Fintype.equivFin (Fin p.n)))]
    have r := form_regular a
    have gram : family a.gram = p.proj := by
      rw [ha,positiveData_gram]
      rfl
    have pos : ∀ x, posProj (family a.gram) (family a.inverse) r.self x = p.proj x := by
      intro x
      change cfc (ramp (gap (family a.inverse))) (family a.gram x) = p.proj x
      rw [gram]
      have self : IsSelfAdjoint (p.proj x) := p.herm x
      have idem : IsIdempotentElem (p.proj x) := p.idem x
      conv_rhs => rw [← cfc_id' ℝ (p.proj x) self]
      refine cfc_congr fun t ht => ?_
      have mem := idem.spectrum_subset ℝ ht
      rcases mem with h | h
      · rw [h,ramp_of_nonpos (gap_pos _) le_rfl]
      · rw [Set.mem_singleton_iff] at h
        rw [h,ramp_of_ge (gap_pos _)]
        exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (norm_nonneg _))
    have neg : ∀ x, posProj (-family a.gram) (-family a.inverse) r.neg.self x = 0 := by
      intro x
      change cfc (ramp (gap (-family a.inverse))) (-family a.gram x) = 0
      rw [gram]
      have self : IsSelfAdjoint (p.proj x) := p.herm x
      have idem : IsIdempotentElem (p.proj x) := p.idem x
      rw [← cfc_comp_neg (ramp (gap (-family a.inverse))) (p.proj x)
        (continuous_ramp _).continuousOn self]
      conv_rhs => rw [← cfc_const_zero ℝ (p.proj x)]
      refine cfc_congr fun t ht => ?_
      have mem := idem.spectrum_subset ℝ ht
      refine ramp_of_nonpos (gap_pos _) ?_
      rcases mem with h | h
      · rw [h,neg_zero]
      · rw [Set.mem_singleton_iff] at h
        rw [h]
        norm_num
    have e1 : Equivalent (posBundle r) p := by
      have h : Equivalent (posBundle r) (ofIndex p.proj p.idem p.herm) :=
        ofIndex_equivalent p.proj fun x => by
          rw [pos x,p.herm,p.idem]
          exact ⟨rfl,rfl⟩
      refine h.trans (equivalent_of_reindex (Fintype.equivFin (Fin p.n)).symm fun x => ?_)
      change p.proj x = reindex (Fintype.equivFin (Fin p.n)).symm (Fintype.equivFin (Fin p.n)).symm
        (reindex (Fintype.equivFin (Fin p.n)) (Fintype.equivFin (Fin p.n)) (p.proj x))
      ext i j
      simp
    have e2 : Equivalent (posBundle r.neg) (Bundle.zero X) := by
      refine ⟨0,fun x => ?_⟩
      have z : (posBundle r.neg).proj x = 0 := by
        change reindex _ _ (posProj (-family a.gram) (-family a.inverse) r.neg.self x) = 0
        rw [neg x]
        rfl
      constructor
      · rw [z]
        exact Matrix.mul_zero _
      · ext i
        exact i.elim0
    change cls (posBundle r) - cls (posBundle r.neg) = cls p
    have q1 : (Quotient.mk _ (posBundle r) : Classes X) = Quotient.mk _ p := Quotient.sound e1
    have q2 : (Quotient.mk _ (posBundle r.neg) : Classes X) = 0 := Quotient.sound e2
    unfold cls
    rw [q1,q2,map_zero,sub_zero]
  have hom : (wittHom (X := X)).comp toWitt = AddMonoidHom.id (K X) := by
    apply Algebra.GrothendieckAddGroup.lift.symm.injective
    refine AddMonoidHom.ext fun c => ?_
    induction c using Quotient.inductionOn with
    | h p => exact key p
  exact DFunLike.congr_fun hom z

theorem toWitt_wittHom (w : Witt C(X,ℂ)) : toWitt (wittHom w) = w := by
  have hom : (toWitt (X := X)).comp wittHom = AddMonoidHom.id (Witt C(X,ℂ)) := by
    refine Witt.hom_ext fun b => ?_
    change toWitt (wittHom (Witt.of b)) = Witt.of b
    rw [wittHom_of]
    change toWitt (cls (posBundle (form_regular b.data)) -
      cls (posBundle (form_regular b.data).neg)) = Witt.of b
    rw [map_sub,toWitt_cls,toWitt_cls]
    set r := form_regular b.data with hr
    let P := posProj (family b.data.gram) (family b.data.inverse) r.self
    let N := posProj (-family b.data.gram) (-family b.data.inverse) r.neg.self
    have Pi_ : ∀ x, P x * P x = P x := posProj_idem r
    have Ph : ∀ x, (P x)ᴴ = P x := posProj_self _ _ r.self
    have Ni : ∀ x, N x * N x = N x := posProj_idem r.neg
    have Nh : ∀ x, (N x)ᴴ = N x := posProj_self _ _ r.neg.self
    have eP : bundleWitt (posBundle r) = Witt.ofData (positiveData P Pi_ Ph) :=
      positiveData_reindex (P := P) (hi := Pi_) (hh := Ph) (Fintype.equivFin (Fin b.size))
        (fun _ => rfl)
    have eN : bundleWitt (posBundle r.neg) = Witt.ofData (positiveData N Ni Nh) :=
      positiveData_reindex (P := N) (hi := Ni) (hh := Nh) (Fintype.equivFin (Fin b.size))
        (fun _ => rfl)
    obtain ⟨i⟩ := form_splits b.data P N (fun _ => rfl) (fun _ => rfl) Pi_ Ph Ni Nh
    have h := Witt.ofData_isometry _ _ i
    rw [Witt.ofData_sum,Witt.ofData_negative] at h
    rw [eP,eN,sub_eq_add_neg,← h]
    change Witt.of b.data.toFin = Witt.of b
    exact (Witt.of_isometry b b.data.toFin
      (b.data.reindexIsometry (Fintype.equivFin (Fin b.size)))).symm
  exact DFunLike.congr_fun hom w

def wittEquiv : K X ≃+ Witt C(X,ℂ) where
  toFun := toWitt
  invFun := wittHom
  left_inv := wittHom_toWitt
  right_inv := toWitt_wittHom
  map_add' := map_add toWitt

end Novikov.Serre.VectorK
