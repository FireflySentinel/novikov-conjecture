module

public import Novikov.HomotopySphere.EvenSurgery.Closing.ClutchingBott
public import Novikov.HomotopySphere.EvenSurgery.Closing.FrameHomotopy

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Module Novikov.PontryaginDef Novikov.ThomSpace
open Novikov.Serre Novikov.Serre.VectorK
open scoped unitInterval Topology.Homotopy

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (HandleSphere)

theorem planeOperator_planeSum_reindex {q k q' k' : ℕ} (P : OrientedPlane q k) (Q : OrientedPlane q' k') :
    planeOperator true (planeSum q k q' k' (P, Q)) =
      reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (planeOperator true P) 0 0 (planeOperator true Q)) := by
  obtain ⟨A, rfl⟩ := Quotient.mk_surjective P
  obtain ⟨B, rfl⟩ := Quotient.mk_surjective Q
  rw [planeSum_mk, planeOperator_true, planeOperator_true, planeOperator_true]
  change realBlock A.1 B.1 * (realBlock A.1 B.1)ᵀ = _
  rw [realBlock_transpose, realBlock_mul]
  rfl

theorem total_eq_of_stabilized (c : ∀ j : ℕ, LinearStableCochain (4 * (j + 1)))
    (hc : ∀ j, IsLinearStableCocycle (c j)) (hn : ∀ j, LinearNormalizedPontryagin j (c j))
    {X : Type} [TopologicalSpace X] {N K : ℕ} (Em : Matrix (Fin N) (Fin K) ℝ)
    (hE : Emᵀ * Em = 1) (g : C(X, OrientedPlane (N + N) N)) (f : C(X, OrientedPlane (K + K) K))
    (rel : ∀ x, planeOperator true (g x) =
      realBlock Em Em * planeOperator true (f x) * (realBlock Em Em)ᵀ +
        realBlock (1 - Em * Emᵀ) 0) :
    total c (Nat.le_add_left N N) g = total c (Nat.le_add_left K K) f := by
  have whole (m : ℕ) : ∃ P : OrientedPlane m m, planeOperator true P = 1 := by
    refine ⟨Quotient.mk _ ⟨1, by rw [transpose_one, Matrix.one_mul]⟩, ?_⟩
    rw [planeOperator_true]
    change (1 : Matrix (Fin m) (Fin m) ℝ) * (1 : Matrix (Fin m) (Fin m) ℝ)ᵀ = 1
    rw [transpose_one, Matrix.one_mul]
  obtain ⟨PK, hPK⟩ := whole K
  obtain ⟨PN, hPN⟩ := whole N
  have s1 : N + K ≤ N + N + K := by omega
  have s2 : N + K ≤ K + K + N := by omega
  have rank : K + N = N + K := Nat.add_comm _ _
  set g' := (planeSum (N + N) N K K).comp (g.prodMk (ContinuousMap.const X PK)) with hg'
  set f' : C(X, OrientedPlane (K + K + N) (K + N)) :=
    (planeSum (K + K) K N N).comp (f.prodMk (ContinuousMap.const X PN)) with hf'
  have eg : total c s1 g' = total c (Nat.le_add_left N N) g := by
    rw [hg', total_planeSum c hc hn (Nat.le_add_left N N) (le_refl K), total_const, mul_one]
  have s3 : K + N ≤ K + K + N := by omega
  have ef : total c s3 f' = total c (Nat.le_add_left K K) f := by
    rw [hf', total_planeSum c hc hn (Nat.le_add_left K K) (le_refl N), total_const, mul_one]
  have key : ∀ (m : ℕ) (e : K + N = m) (le : m ≤ K + K + N),
      ∃ F : C(X, OrientedPlane (K + K + N) m), total c le F = total c s3 f' ∧
        ∀ x, planeOperator true (F x) = planeOperator true (f' x) := by
    rintro m rfl le
    exact ⟨f', rfl, fun _ => rfl⟩
  obtain ⟨F, hF, Fop⟩ := key (N + K) rank s2
  rw [← eg, ← ef, ← hF]
  set P : Matrix (Fin N) (Fin N) ℝ := 1 - Em * Emᵀ with hP
  have Ps : Pᵀ = P := by
    rw [hP, transpose_sub, transpose_one, transpose_mul, transpose_transpose]
  have PE : P * Em = 0 := by
    rw [hP, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hE, Matrix.mul_one, sub_self]
  have Pi : P * P = P := by
    conv_lhs => arg 2; rw [hP]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, PE, Matrix.zero_mul, sub_zero]
  have EP : Emᵀ * P = 0 := by
    have := congrArg Matrix.transpose PE
    rwa [transpose_mul, Ps, transpose_zero] at this
  set V := realBlock Em Em with hV
  have VV : Vᵀ * V = 1 := by
    rw [hV, realBlock_transpose, realBlock_mul, hE, realBlock_one]
  set R : Matrix (Fin N) (Fin (N + N)) ℝ :=
    (fromCols P (0 : Matrix (Fin N) (Fin N) ℝ)).submatrix id finSumFinEquiv.symm with hR
  have RtR : Rᵀ * R = realBlock P 0 := by
    rw [hR, transpose_submatrix]
    have : (fromCols P (0 : Matrix (Fin N) (Fin N) ℝ))ᵀ *
        fromCols P (0 : Matrix (Fin N) (Fin N) ℝ) =
        fromBlocks P (0 : Matrix (Fin N) (Fin N) ℝ) (0 : Matrix (Fin N) (Fin N) ℝ)
          (0 : Matrix (Fin N) (Fin N) ℝ) := by
      rw [transpose_fromCols, fromRows_mul_fromCols, Ps, transpose_zero, Pi, Matrix.zero_mul,
        Matrix.zero_mul, Matrix.mul_zero]
    change ((fromCols P (0 : Matrix (Fin N) (Fin N) ℝ))ᵀ.submatrix finSumFinEquiv.symm id) *
      ((fromCols P (0 : Matrix (Fin N) (Fin N) ℝ)).submatrix id finSumFinEquiv.symm) = _
    have q : ((fromCols P (0 : Matrix (Fin N) (Fin N) ℝ))ᵀ.submatrix finSumFinEquiv.symm id) *
        ((fromCols P (0 : Matrix (Fin N) (Fin N) ℝ)).submatrix id finSumFinEquiv.symm) =
        ((fromCols P (0 : Matrix (Fin N) (Fin N) ℝ))ᵀ * fromCols P 0).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm := by
      rw [submatrix_mul _ _ finSumFinEquiv.symm id finSumFinEquiv.symm bijective_id]
    rw [q, this]
    rfl
  have RE : Rᵀ * Em = 0 := by
    have q : Rᵀ * Em = ((fromCols P (0 : Matrix (Fin N) (Fin N) ℝ))ᵀ * Em).submatrix
        finSumFinEquiv.symm id := by
      rw [hR, transpose_submatrix]
      rfl
    rw [q, transpose_fromCols, fromRows_mul, Ps, PE, transpose_zero, Matrix.zero_mul,
      fromRows_zero]
    rfl
  have RV : R * V = 0 := by
    have q : R * V = (fromCols P (0 : Matrix (Fin N) (Fin N) ℝ) *
        fromBlocks Em 0 0 Em).submatrix id finSumFinEquiv.symm := by
      rw [hR, hV]
      unfold realBlock
      rw [reindex_apply, submatrix_mul_equiv]
    rw [q, fromCols_mul_fromBlocks]
    simp [PE]
  have RRt : R * Rᵀ = P := by
    have q : (fromCols P (0 : Matrix (Fin N) (Fin N) ℝ)) *
        (fromCols P (0 : Matrix (Fin N) (Fin N) ℝ))ᵀ = P := by
      rw [transpose_fromCols, fromCols_mul_fromRows, Ps, transpose_zero, Pi, Matrix.zero_mul,
        add_zero]
    rw [hR, transpose_submatrix, submatrix_mul_equiv, submatrix_id_id]
    exact q
  let Pa (x : X) := planeOperator true (f x)
  have Pac : Continuous Pa := (continuous_planeOperator true).comp f.continuous
  let W (x : X) : Matrix (Fin (K + K + N)) (Fin (N + N + K)) ℝ :=
    reindex finSumFinEquiv finSumFinEquiv (fromBlocks (Pa x * Vᵀ) 0 R Em)
  have Wc : Continuous W :=
    ((Pac.matrix_mul continuous_const).matrix_fromBlocks continuous_const continuous_const
      continuous_const).matrix_reindex _ _
  refine total_isometry c hc hn s1 s2 g' F ⟨W, Wc⟩ (fun x => ?_) fun x => ?_
  · change (W x)ᵀ * W x = planeOperator true (g' x)
    have e : planeOperator true (g' x) = reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (planeOperator true (g x)) 0 0 1) := by
      rw [← hPK]
      exact planeOperator_planeSum_reindex (g x) PK
    have at_ : Pa x * Pa x = Pa x := planeOperator_idem _ _
    have sym : (Pa x)ᵀ = Pa x := planeOperator_transpose _
    have tl : (Pa x * Vᵀ)ᵀ * (Pa x * Vᵀ) = V * Pa x * Vᵀ := by
      rw [transpose_mul, transpose_transpose, sym, Matrix.mul_assoc, ← Matrix.mul_assoc (Pa x),
        at_, ← Matrix.mul_assoc]
    rw [e, rel x]
    change (reindex finSumFinEquiv finSumFinEquiv (fromBlocks (Pa x * Vᵀ) 0 R Em))ᵀ *
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks (Pa x * Vᵀ) 0 R Em) = _
    have other : Emᵀ * R = 0 := by
      have := congrArg Matrix.transpose RE
      rwa [transpose_mul, transpose_transpose, transpose_zero] at this
    rw [transpose_reindex, reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv,
      fromBlocks_transpose, fromBlocks_multiply]
    simp only [tl, RtR, RE, other, hE, transpose_zero, Matrix.zero_mul, Matrix.mul_zero, add_zero,
      zero_add]
    rfl
  · change W x * (W x)ᵀ = planeOperator true (F x)
    have e : planeOperator true (F x) = reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (Pa x) 0 0 1) := by
      rw [Fop, ← hPN]
      exact planeOperator_planeSum_reindex (f x) PN
    have at_ : Pa x * Pa x = Pa x := planeOperator_idem _ _
    have sym : (Pa x)ᵀ = Pa x := planeOperator_transpose _
    have tl : (Pa x * Vᵀ) * (Pa x * Vᵀ)ᵀ = Pa x := by
      rw [transpose_mul, transpose_transpose, sym, Matrix.mul_assoc, ← Matrix.mul_assoc Vᵀ, VV,
        Matrix.one_mul, at_]
    have tr : (Pa x * Vᵀ) * Rᵀ = 0 := by
      have q : Vᵀ * Rᵀ = 0 := by
        have := congrArg Matrix.transpose RV
        rwa [transpose_mul, transpose_zero] at this
      rw [Matrix.mul_assoc, q, Matrix.mul_zero]
    have bl : R * (Pa x * Vᵀ)ᵀ = 0 := by
      have := congrArg Matrix.transpose tr
      rwa [transpose_mul, transpose_transpose, transpose_zero] at this
    have br : R * Rᵀ + Em * Emᵀ = 1 := by
      rw [RRt, hP, sub_add_cancel]
    rw [e]
    change reindex finSumFinEquiv finSumFinEquiv (fromBlocks (Pa x * Vᵀ) 0 R Em) *
      (reindex finSumFinEquiv finSumFinEquiv (fromBlocks (Pa x * Vᵀ) 0 R Em))ᵀ = _
    rw [transpose_reindex, reindex_apply, reindex_apply, reindex_apply, submatrix_mul_equiv,
      fromBlocks_transpose, fromBlocks_multiply]
    simp only [tl, tr, bl, br, transpose_zero, Matrix.mul_zero, Matrix.zero_mul, add_zero]

theorem exists_stabilized_clutching (j s K : ℕ) [Nonempty (Fin s)] (hs : 0 < s) (hsj : 4 * (j + 1) = s + 1)
    (a : C(HandleSphere (s + 1), Matrix.specialOrthogonalGroup (Fin K) ℝ))
    (ha : a (basePoint (s) hs) = 1)
    (c : ∀ i : ℕ, LinearStableCochain (4 * (i + 1))) (hc : ∀ i, IsLinearStableCocycle (c i))
    (hn : ∀ i, LinearNormalizedPontryagin i (c i))
    (nonzero : planeClass c (Nat.le_add_left K K) ((cubeSphereModel (s)).descLoop
      (clutchLoop hs a ha (cubeLoop hs))) j ≠ 0)
    (N0 : ℕ) (hN0 : 0 < N0)
    (ℓ : Ω^ (Fin (s)) (HandleSphere (s + 1)) (basePoint (s) hs))
    (φ : C(HandleSphere (s + 1), HandleSphere (s + 1)))
    (hφ : φ.comp (sphereCube (s) hs) = ℓ.1)
    (hℓ : (show π_ (s) (HandleSphere (s + 1)) (basePoint (s) hs) from
        Quotient.mk _ ℓ) =
      (show π_ (s) (HandleSphere (s + 1)) (basePoint (s) hs) from
        Quotient.mk _ (cubeLoop hs)) ^ N0)
    (N : ℕ) (Em : Matrix (Fin N) (Fin K) ℝ) (hE : Emᵀ * Em = 1)
    (D : C(HandleSphere (s + 1), Matrix.specialOrthogonalGroup (Fin N) ℝ))
    (hD : ∀ u, (D u : Matrix (Fin N) (Fin N) ℝ) =
      Em * (a (φ u) : Matrix (Fin K) (Fin K) ℝ) * Emᵀ + (1 - Em * Emᵀ))
    (ρ : C(HandleSphere (s + 1) × I, OnePoint (Fin (s + 1) → ℝ)))
    (hρ : ∀ x t, ρ (sphereCube (s) hs x, t) =
      cubeCollapse (s + 1) (Fin.snoc x t)) :
    ∃ g : C(OnePoint (Fin (s + 1) → ℝ), OrientedPlane (N + N) N),
      (∀ u t, g (ρ (u, t)) = clutchPlane (D u) (Real.pi / 2 * (t : ℝ))) ∧
        planeClass c (Nat.le_add_left N N) g j ≠ 0 := by
  let b0 := basePoint s hs
  have φb : φ b0 = b0 := by
    have x : (0 : Fin s → I) ∈ Cube.boundary (Fin s) := ⟨⟨0, hs⟩, Or.inl rfl⟩
    have h := DFunLike.congr_fun hφ (0 : Fin s → I)
    change φ (sphereCube s hs 0) = ℓ 0 at h
    rw [sphereCube_boundary hs x] at h
    exact h.trans (ℓ.2 0 x)
  set P : Matrix (Fin N) (Fin N) ℝ := 1 - Em * Emᵀ with hP
  have Ps : Pᵀ = P := by
    rw [hP, transpose_sub, transpose_one, transpose_mul, transpose_transpose]
  have PE : P * Em = 0 := by
    rw [hP, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hE, Matrix.mul_one, sub_self]
  have EP : Emᵀ * P = 0 := by
    have := congrArg Matrix.transpose PE
    rwa [transpose_mul, Ps, transpose_zero] at this
  have Pi : P * P = P := by
    conv_lhs => arg 2; rw [hP]
    rw [Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, PE, Matrix.zero_mul, sub_zero]
  let A (v : HandleSphere (s + 1)) : Matrix (Fin K) (Fin K) ℝ := (a v).1
  have Ao (v : HandleSphere (s + 1)) : (A v)ᵀ * A v = 1 :=
    (mem_orthogonalGroup_iff' (Fin K) ℝ).mp (mem_specialOrthogonalGroup_iff.mp (a v).2).1
  let M0 (v : HandleSphere (s + 1)) : Matrix (Fin N) (Fin N) ℝ := Em * A v * Emᵀ + P
  have M0c : Continuous M0 :=
    ((continuous_const.matrix_mul (continuous_subtype_val.comp a.continuous)).matrix_mul
      continuous_const).add continuous_const
  have M0o (v : HandleSphere (s + 1)) : (M0 v)ᵀ * M0 v = 1 := by
    have t : (M0 v)ᵀ = Em * (A v)ᵀ * Emᵀ + P := by
      change (Em * A v * Emᵀ + P)ᵀ = _
      rw [transpose_add, transpose_mul, transpose_mul, transpose_transpose, Ps, Matrix.mul_assoc]
    have first : Em * (A v)ᵀ * Emᵀ * (Em * A v * Emᵀ) = Em * Emᵀ := by
      rw [Matrix.mul_assoc (Em * (A v)ᵀ), Matrix.mul_assoc Em (A v), ← Matrix.mul_assoc Emᵀ, hE,
        Matrix.one_mul, Matrix.mul_assoc Em, ← Matrix.mul_assoc (A v)ᵀ, Ao, Matrix.one_mul]
    have second : Em * (A v)ᵀ * Emᵀ * P = 0 := by
      rw [Matrix.mul_assoc, EP, Matrix.mul_zero]
    have third : P * (Em * A v * Emᵀ) = 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, PE, Matrix.zero_mul, Matrix.zero_mul]
    rw [t]
    change (Em * (A v)ᵀ * Emᵀ + P) * (Em * A v * Emᵀ + P) = 1
    rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, first, second, third, Pi, add_zero,
      zero_add, hP, add_sub_cancel]
  have M0b : M0 b0 = 1 := by
    change Em * (a b0).1 * Emᵀ + P = 1
    rw [show a b0 = 1 from ha]
    change Em * (1 : Matrix (Fin K) (Fin K) ℝ) * Emᵀ + P = 1
    rw [Matrix.mul_one, hP, add_sub_cancel]
  have M0det (v : HandleSphere (s + 1)) : (M0 v).det = 1 := by
    have sq (w : HandleSphere (s + 1)) : (M0 w).det * (M0 w).det = 1 := by
      have := congrArg det (M0o w)
      rwa [det_mul, det_transpose, det_one] at this
    have : PathConnectedSpace (HandleSphere (s + 1)) := Novikov.Serre.pathConnectedSpace_sphere hs
    obtain ⟨ε, -, pos⟩ := exists_sign_of_continuous (X := HandleSphere (s + 1))
      (f := fun w => (M0 w).det) M0c.matrix_det fun w h => by
        have := sq w
        rw [h, mul_zero] at this
        exact zero_ne_one this
    have p1 := pos v
    have p2 := pos b0
    rw [M0b, det_one, mul_one] at p2
    have p3 : 0 < (M0 v).det := pos_of_mul_pos_right p1 p2.le
    rcases mul_self_eq_one_iff.mp (sq v) with h | h
    · exact h
    · rw [h] at p3
      linarith
  let D0 : C(HandleSphere (s + 1), Matrix.specialOrthogonalGroup (Fin N) ℝ) :=
    ⟨fun v => ⟨M0 v, mem_specialOrthogonalGroup_iff.mpr
      ⟨(mem_orthogonalGroup_iff' (Fin N) ℝ).mpr (M0o v), M0det v⟩⟩, M0c.subtype_mk _⟩
  have D0b : D0 b0 = 1 := Subtype.ext M0b
  have DD (u : HandleSphere (s + 1)) : D u = D0 (φ u) := Subtype.ext (hD u)
  set g := (cubeSphereModel s).descLoop (clutchLoop hs D0 D0b ℓ) with hg
  set g0 := (cubeSphereModel s).descLoop (clutchLoop hs D0 D0b (cubeLoop hs)) with hg0
  set ga := (cubeSphereModel s).descLoop (clutchLoop hs a ha (cubeLoop hs)) with hga
  refine ⟨g, fun u t => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := surjective_sphereCube hs u
    rw [hρ]
    refine ((cubeSphereModel s).descLoop_map _ _).trans ?_
    change clutchPlane (D0 (ℓ (Fin.init (Fin.snoc x t : Fin (s + 1) → I))))
      (Real.pi / 2 * ((Fin.snoc x t : Fin (s + 1) → I) (Fin.last s) : ℝ)) = _
    rw [Fin.init_snoc, Fin.snoc_last, DD]
    have h := DFunLike.congr_fun hφ x
    change φ (sphereCube s hs x) = ℓ x at h
    rw [h]
  have relation (y : OnePoint (Fin (s + 1) → ℝ)) : planeOperator true (g0 y) =
      realBlock Em Em * planeOperator true (ga y) * (realBlock Em Em)ᵀ + realBlock P 0 := by
    obtain ⟨t, rfl⟩ := (cubeSphereModel s).surj y
    rw [show g0 ((cubeSphereModel s).map t) = clutchPlane (D0 (sphereCube s hs (Fin.init t)))
        (Real.pi / 2 * (t (Fin.last s) : ℝ)) from (cubeSphereModel s).descLoop_map _ _,
      show ga ((cubeSphereModel s).map t) = clutchPlane (a (sphereCube s hs (Fin.init t)))
        (Real.pi / 2 * (t (Fin.last s) : ℝ)) from (cubeSphereModel s).descLoop_map _ _,
      planeOperator_clutchPlane, planeOperator_clutchPlane]
    set v := sphereCube s hs (Fin.init t) with hv
    set θ := Real.pi / 2 * (t (Fin.last s) : ℝ) with hθ
    have split : clutchMatrix (D0 v).1 θ =
        realBlock Em Em * clutchMatrix (a v).1 θ * Emᵀ + stack P 0 := by
      have block {m : ℕ} (X Y : Matrix (Fin K) (Fin m) ℝ) :
          realBlock Em Em * stack X Y = stack (Em * X) (Em * Y) := by
        unfold realBlock stack
        rw [reindex_apply, submatrix_mul_equiv, fromBlocks_mul_fromRows, Matrix.zero_mul,
          Matrix.zero_mul, add_zero, zero_add]
      have add (X Y X' Y' : Matrix (Fin N) (Fin N) ℝ) :
          stack X Y + stack X' Y' = stack (X + X') (Y + Y') := by
        refine Matrix.ext fun i l => ?_
        obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
        change fromRows X Y (finSumFinEquiv.symm (finSumFinEquiv x)) l +
          fromRows X' Y' (finSumFinEquiv.symm (finSumFinEquiv x)) l =
          fromRows (X + X') (Y + Y') (finSumFinEquiv.symm (finSumFinEquiv x)) l
        rw [Equiv.symm_apply_apply]
        rcases x with x | x <;> rfl
      unfold clutchMatrix
      rw [block, stack_mul, add]
      change stack (Real.cos θ ^ 2 • M0 v + Real.sin θ ^ 2 • 1)
        ((Real.sin θ * Real.cos θ) • (1 - M0 v)) = _
      have one : Em * Emᵀ + P = 1 := by rw [hP, add_sub_cancel]
      have PP : Real.cos θ ^ 2 • P + Real.sin θ ^ 2 • P = P := by
        rw [← add_smul, Real.cos_sq_add_sin_sq, one_smul]
      congr 1
      · change Real.cos θ ^ 2 • (Em * A v * Emᵀ + P) + Real.sin θ ^ 2 • 1 =
          Em * (Real.cos θ ^ 2 • A v + Real.sin θ ^ 2 • 1) * Emᵀ + P
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one, smul_add]
        conv_lhs => arg 2; rw [← one, smul_add]
        conv_rhs => arg 2; rw [← PP]
        abel
      · change (Real.sin θ * Real.cos θ) • (1 - (Em * A v * Emᵀ + P)) =
          Em * ((Real.sin θ * Real.cos θ) • (1 - A v)) * Emᵀ + 0
        rw [add_zero, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
          Matrix.mul_one]
        congr 1
        conv_lhs => arg 1; rw [← one]
        abel
    set F := clutchMatrix (a v).1 θ with hF
    set V := realBlock Em Em with hV
    have zeroP : (stack P (0 : Matrix (Fin N) (Fin N) ℝ)) * Em = 0 := by
      rw [stack_mul, PE, Matrix.zero_mul]
      refine Matrix.ext fun i l => ?_
      obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective i
      change fromRows 0 0 (finSumFinEquiv.symm (finSumFinEquiv x)) l = 0
      rw [Equiv.symm_apply_apply]
      rcases x with x | x <;> rfl
    have square : stack P (0 : Matrix (Fin N) (Fin N) ℝ) * (stack P (0 : Matrix (Fin N) (Fin N) ℝ))ᵀ =
        realBlock P 0 := by
      unfold stack realBlock
      rw [transpose_submatrix, transpose_fromRows, reindex_apply]
      have q : fromRows P (0 : Matrix (Fin N) (Fin N) ℝ) * fromCols Pᵀ (0 : Matrix (Fin N) (Fin N) ℝ)ᵀ =
          fromBlocks P 0 0 0 := by
        rw [fromRows_mul_fromCols, Ps, transpose_zero, Pi, Matrix.zero_mul, Matrix.mul_zero,
          Matrix.zero_mul]
      rw [← q]
      exact (submatrix_mul _ _ finSumFinEquiv.symm id finSumFinEquiv.symm bijective_id).symm
    have EE : (V * F * Emᵀ) * (V * F * Emᵀ)ᵀ = V * (F * Fᵀ) * Vᵀ := by
      rw [transpose_mul, transpose_transpose, Matrix.mul_assoc (V * F), ← Matrix.mul_assoc Emᵀ, hE,
        Matrix.one_mul, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc F, ← Matrix.mul_assoc]
    have cross : (V * F * Emᵀ) * (stack P (0 : Matrix (Fin N) (Fin N) ℝ))ᵀ = 0 := by
      have q : Emᵀ * (stack P (0 : Matrix (Fin N) (Fin N) ℝ))ᵀ = 0 := by
        have := congrArg Matrix.transpose zeroP
        rwa [transpose_mul, transpose_zero] at this
      rw [Matrix.mul_assoc, q, Matrix.mul_zero]
    have cross' : stack P (0 : Matrix (Fin N) (Fin N) ℝ) * (V * F * Emᵀ)ᵀ = 0 := by
      have := congrArg Matrix.transpose cross
      rwa [transpose_mul, transpose_transpose, transpose_zero] at this
    rw [split, transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, EE, cross, cross',
      square, add_zero, zero_add]
  have totals := total_eq_of_stabilized c hc hn Em hE g0 ga relation
  have class0 : planeClass c (Nat.le_add_left N N) g0 j ≠ 0 := by
    rw [planeClass_eq_of_total_eq c _ _ g0 ga totals j]
    exact nonzero
  set p := planeTangentClass (q := N + N) (k := N) (d := N) rfl (c j) with hp
  have value (q : Ω^ (Fin s) (HandleSphere (s + 1)) b0) :
      planeClass c (Nat.le_add_left N N)
        ((cubeSphereModel s).descLoop (clutchLoop hs D0 D0b q)) j =
      loopClass s (4 * (j + 1)) p (clutchHom hs D0 D0b (Quotient.mk _ q)) := by
    rw [← planeTangentClass_eq_planeClass c (show N + N = N + N from rfl)]
    exact (loopClass_mk s (4 * (j + 1)) p _ (clutchLoop hs D0 D0b q)
      fun t => (cubeSphereModel s).descLoop_map _ t).symm
  let χ : π_ (s + 1) (OrientedPlane (N + N) N) (basePlane N) →*
      Multiplicative (rationalCohomology (TopCat.of (OnePoint (Fin (s + 1) → ℝ))) (4 * (j + 1))) :=
    MonoidHom.mk' (fun x => Multiplicative.ofAdd (loopClass s (4 * (j + 1)) p x)) fun x y =>
      congrArg Multiplicative.ofAdd (loopClass_mul (d := N) rfl c hc hn hsj (basePlane N) x y)
  have power : loopClass s (4 * (j + 1)) p (clutchHom hs D0 D0b (Quotient.mk _ ℓ)) =
      N0 • loopClass s (4 * (j + 1)) p (clutchHom hs D0 D0b (Quotient.mk _ (cubeLoop hs))) := by
    have h := congrArg (fun x => χ (clutchHom hs D0 D0b x)) hℓ
    change χ (clutchHom hs D0 D0b (Quotient.mk _ ℓ)) =
      χ (clutchHom hs D0 D0b ((show π_ s (HandleSphere (s + 1)) b0 from
        Quotient.mk _ (cubeLoop hs)) ^ N0)) at h
    rw [map_pow, map_pow] at h
    exact congrArg Multiplicative.toAdd h
  rw [hg, value, power, ← value]
  intro zero
  have q : (N0 : ℚ) • planeClass c (Nat.le_add_left N N) g0 j = 0 := by
    rwa [Nat.cast_smul_eq_nsmul]
  exact class0 ((smul_eq_zero.mp q).resolve_left (Nat.cast_ne_zero.mpr hN0.ne'))

end Novikov.HomotopySphere.EvenSurgery.Closing
