module

public import Novikov.WallSurgery.Tori.Normal.Grass
public import Novikov.WallSurgery.Tori.Normal.Cells
public import Novikov.WallSurgery.Tori.Normal.ProjClass
public import Novikov.SerreClass.Projection.Whitney
public import Novikov.SerreClass.Projection.PlaneSeparation
public import Novikov.SmoothCobordism.Slide.Sphere
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Compactification.OnePoint.Sphere

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Novikov.Serre

namespace Novikov.WallSurgery.Tori

variable {m K : ℕ}

theorem trace_eq_rank_of_idempotent {q : ℕ} {P : Matrix (Fin q) (Fin q) ℝ} (h : P * P = P) :
    P.trace = P.rank := by
  have idem : (toLin' P).comp (toLin' P) = toLin' P := by rw [← toLin'_mul, h]
  have proj : LinearMap.IsProj (LinearMap.range (toLin' P)) (toLin' P) :=
    ⟨fun v => LinearMap.mem_range_self _ v, fun v hv => by
      obtain ⟨u, rfl⟩ := hv
      exact LinearMap.congr_fun idem u⟩
  rw [← trace_toLin'_eq, proj.trace]
  rfl

theorem frame_projector_facts (A : Frame m K) :
    (A.1 * A.1ᵀ)ᵀ = A.1 * A.1ᵀ ∧ A.1 * A.1ᵀ * (A.1 * A.1ᵀ) = A.1 * A.1ᵀ ∧
      (A.1 * A.1ᵀ).rank = K := by
  have i : A.1 * A.1ᵀ * (A.1 * A.1ᵀ) = A.1 * A.1ᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc A.1ᵀ, A.2, Matrix.one_mul]
  refine ⟨by rw [transpose_mul, transpose_transpose], i, ?_⟩
  have h := trace_eq_rank_of_idempotent i
  rw [trace_mul_comm, A.2, trace_one, Fintype.card_fin] at h
  exact_mod_cast h.symm

def planeForget (m K : ℕ) : C(OrientedPlane m K, NormalGrass m K) :=
  ⟨fun w => ⟨1 - complementMatrix w, by
    obtain ⟨A, rfl⟩ := Quotient.mk_surjective w
    change (1 - (1 - A.1 * A.1ᵀ))ᵀ = 1 - (1 - A.1 * A.1ᵀ) ∧
      (1 - (1 - A.1 * A.1ᵀ)) * (1 - (1 - A.1 * A.1ᵀ)) = 1 - (1 - A.1 * A.1ᵀ) ∧
      (1 - (1 - A.1 * A.1ᵀ)).rank = K
    rw [sub_sub_cancel]
    exact frame_projector_facts A⟩,
    (continuous_const.sub continuous_complementMatrix).subtype_mk _⟩

theorem planeForget_mk (A : Frame m K) :
    (planeForget m K (Quotient.mk (frameSetoid m K) A)).1 = A.1 * A.1ᵀ :=
  sub_sub_cancel _ _

theorem one_sub_planeForget (w : OrientedPlane m K) :
    1 - (planeForget m K w).1 = complementMatrix w :=
  sub_sub_cancel _ _

theorem planeForget_surjective : Surjective (planeForget m K) := by
  rintro ⟨P, hs, hi, hr⟩
  let b₀ := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  have dim : Module.finrank ℝ (LinearMap.range (toEuclideanLin P)) = K := by
    rw [toEuclideanLin_eq_toLin_orthonormal, ← rank_eq_finrank_range_toLin P b₀ b₀, hr]
  let b := (stdOrthonormalBasis ℝ (LinearMap.range (toEuclideanLin P))).reindex (finCongr dim)
  let A : Matrix (Fin m) (Fin K) ℝ := Matrix.of fun i j => (b j : EuclideanSpace ℝ (Fin m)) i
  have orth : Aᵀ * A = 1 := by
    refine Matrix.ext fun i j => ?_
    have h := b.inner_eq_ite i j
    rw [Submodule.coe_inner, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
      dotProduct_comm] at h
    rw [one_apply]
    exact h
  have fixed : P * A = A := by
    refine Matrix.ext fun i j => ?_
    obtain ⟨u, hu⟩ := (b j).2
    have h : toEuclideanLin P (b j : EuclideanSpace ℝ (Fin m)) = b j := by
      rw [← hu]
      refine (WithLp.ofLp_injective 2) ?_
      change P *ᵥ (P *ᵥ u.ofLp) = P *ᵥ u.ofLp
      rw [mulVec_mulVec, hi]
    exact congrArg (fun v : EuclideanSpace ℝ (Fin m) => v i) h
  have det : (Aᵀ * A).det ≠ 0 := by
    rw [orth, det_one]
    exact one_ne_zero
  have e := mul_leftInverse_eq_of_trace det hs hi
    (by rw [trace_eq_rank_of_idempotent hi, hr]) fixed
  have l : leftInverse A = Aᵀ := by
    change (Aᵀ * A)⁻¹ * Aᵀ = Aᵀ
    rw [orth, inv_one, Matrix.one_mul]
  rw [l] at e
  exact ⟨Quotient.mk (frameSetoid m K) ⟨A, orth⟩, Subtype.ext ((planeForget_mk _).trans e)⟩

theorem columnSign_neg_facts :
    (columnSign K (-1))ᵀ = columnSign K (-1) ∧ columnSign K (-1) * columnSign K (-1) = 1 :=
  ⟨diagonal_transpose _, columnSign_square (by norm_num)⟩

theorem det_columnSign_neg (hK : 0 < K) : (columnSign K (-1)).det = -1 := by
  rw [columnSign, det_diagonal]
  refine (Finset.prod_eq_single (⟨0, hK⟩ : Fin K) (fun j _ hj => ?_)
    fun h => (h (Finset.mem_univ _)).elim).trans (ite_eq_left rfl)
  exact ite_eq_right fun c => hj (Fin.ext c)

def flipFrame (A : Frame m K) : Frame m K :=
  ⟨A.1 * columnSign K (-1), by
    rw [transpose_mul, columnSign_neg_facts.1, Matrix.mul_assoc, ← Matrix.mul_assoc A.1ᵀ, A.2,
      Matrix.one_mul, columnSign_neg_facts.2]⟩

theorem flipFrame_equiv {A B : Frame m K} (h : A ≈ B) : flipFrame A ≈ flipFrame B := by
  obtain ⟨g, hg, e⟩ := h
  have hg' := mem_specialOrthogonalGroup_iff.mp hg
  have go := (mem_orthogonalGroup_iff' (Fin K) ℝ).mp hg'.1
  set D := columnSign K (-1) with hD
  have Ds : Dᵀ = D := columnSign_neg_facts.1
  have Dq : D * D = 1 := columnSign_neg_facts.2
  refine ⟨D * g * D, mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · rw [mem_orthogonalGroup_iff', transpose_mul, transpose_mul, Ds]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D D, Dq, Matrix.one_mul, ← Matrix.mul_assoc gᵀ, go, Matrix.one_mul, Dq]
  · rw [det_mul, det_mul, hg'.2, mul_one, ← det_mul, Dq, det_one]
  · change B.1 * D = A.1 * D * (D * g * D)
    rw [e]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc D D, Dq, Matrix.one_mul]

def planeFlip (m K : ℕ) : C(OrientedPlane m K, OrientedPlane m K) where
  toFun := Quotient.map flipFrame fun _ _ h => flipFrame_equiv h
  continuous_toFun := by
    refine (isOpenQuotientMap_orientedPlane (q := m) (k := K)).isQuotientMap.continuous_iff.mpr ?_
    exact continuous_quotient_mk'.comp
      ((continuous_subtype_val.matrix_mul continuous_const).subtype_mk _)

theorem planeFlip_planeFlip (w : OrientedPlane m K) : planeFlip m K (planeFlip m K w) = w := by
  obtain ⟨A, rfl⟩ := Quotient.mk_surjective w
  refine congrArg (Quotient.mk _) (Subtype.ext ?_)
  change A.1 * columnSign K (-1) * columnSign K (-1) = A.1
  rw [Matrix.mul_assoc, columnSign_neg_facts.2, Matrix.mul_one]

theorem planeForget_planeFlip (w : OrientedPlane m K) :
    planeForget m K (planeFlip m K w) = planeForget m K w := by
  obtain ⟨A, rfl⟩ := Quotient.mk_surjective w
  refine Subtype.ext ?_
  change (planeForget m K (Quotient.mk _ (flipFrame A))).1 = _
  rw [planeForget_mk, planeForget_mk]
  change A.1 * columnSign K (-1) * (A.1 * columnSign K (-1))ᵀ = A.1 * A.1ᵀ
  rw [transpose_mul, columnSign_neg_facts.1, Matrix.mul_assoc,
    ← Matrix.mul_assoc (columnSign K (-1)), columnSign_neg_facts.2, Matrix.one_mul]

theorem planeFlip_ne (hK : 0 < K) (w : OrientedPlane m K) : planeFlip m K w ≠ w := by
  obtain ⟨A, rfl⟩ := Quotient.mk_surjective w
  intro h
  obtain ⟨g, hg, e⟩ := Quotient.exact h
  have c := congrArg (fun M => A.1ᵀ * M) e
  change A.1ᵀ * A.1 = A.1ᵀ * (A.1 * columnSign K (-1) * g) at c
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, A.2, Matrix.one_mul] at c
  have d := congrArg det c
  rw [det_one, det_mul, det_columnSign_neg hK, (mem_specialOrthogonalGroup_iff.mp hg).2] at d
  norm_num at d

theorem eq_or_eq_planeFlip (hK : 0 < K) {w w' : OrientedPlane m K}
    (h : planeForget m K w = planeForget m K w') : w' = w ∨ w' = planeFlip m K w := by
  obtain ⟨A, rfl⟩ := Quotient.mk_surjective w
  obtain ⟨B, rfl⟩ := Quotient.mk_surjective w'
  have e := congrArg Subtype.val h
  rw [planeForget_mk, planeForget_mk] at e
  set g := A.1ᵀ * B.1 with hg
  have hB : A.1 * g = B.1 := by
    rw [hg, ← Matrix.mul_assoc, e, Matrix.mul_assoc, B.2, Matrix.mul_one]
  have go : gᵀ * g = 1 := by
    have t : gᵀ = B.1ᵀ * A.1 := by rw [hg, transpose_mul, transpose_transpose]
    rw [t, Matrix.mul_assoc, hB, B.2]
  have dsq : g.det * g.det = 1 := by
    have d := congrArg det go
    rwa [det_mul, det_transpose, det_one] at d
  rcases mul_self_eq_one_iff.mp dsq with d | d
  · refine Or.inl (Quotient.sound (Setoid.symm ?_))
    exact ⟨g, mem_specialOrthogonalGroup_iff.mpr
      ⟨(mem_orthogonalGroup_iff' (Fin K) ℝ).mpr go, d⟩, hB.symm⟩
  · refine Or.inr (Quotient.sound (Setoid.symm ?_))
    set D := columnSign K (-1) with hD
    have Ds : Dᵀ = D := columnSign_neg_facts.1
    have Dq : D * D = 1 := columnSign_neg_facts.2
    refine ⟨D * g, mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [mem_orthogonalGroup_iff', transpose_mul, Ds, Matrix.mul_assoc, ← Matrix.mul_assoc D,
        Dq, Matrix.one_mul, go]
    · rw [det_mul, det_columnSign_neg hK, d, neg_one_mul, neg_neg]
    · change B.1 = A.1 * D * (D * g)
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, Dq, Matrix.one_mul, hB]

theorem isCoveringMap_planeForget (hK : 0 < K) : IsCoveringMap (planeForget m K) := by
  have : CompactSpace (Frame m K) := Novikov.HomotopySphere.compactSpace_frame m K
  let : MulAction ℤˣ (OrientedPlane m K) :=
    { smul := fun u w => if u = 1 then w else planeFlip m K w
      one_smul := fun w => ite_eq_left rfl
      mul_smul := fun u v w => by
        change (if u * v = 1 then w else planeFlip m K w) =
          if u = 1 then (if v = 1 then w else planeFlip m K w)
          else planeFlip m K (if v = 1 then w else planeFlip m K w)
        rcases Int.units_eq_one_or u with rfl | rfl <;>
          rcases Int.units_eq_one_or v with rfl | rfl <;>
          simp [planeFlip_planeFlip] }
  have one : ∀ w : OrientedPlane m K, (1 : ℤˣ) • w = w := fun w => one_smul _ _
  have neg : ∀ w : OrientedPlane m K, (-1 : ℤˣ) • w = planeFlip m K w :=
    fun w => ite_eq_right (by decide)
  have q : IsQuotientCoveringMap (planeForget m K) ℤˣ :=
    { toIsQuotientMap := (planeForget m K).continuous.isClosedMap.isQuotientMap
        (planeForget m K).continuous planeForget_surjective
      continuous_const_smul := fun u => by
        rcases Int.units_eq_one_or u with rfl | rfl
        · exact continuous_id.congr fun w => (one w).symm
        · exact (planeFlip m K).continuous.congr fun w => (neg w).symm
      apply_eq_iff_mem_orbit := fun {x y} => by
        constructor
        · intro h
          rcases eq_or_eq_planeFlip hK h.symm with e | e
          · exact ⟨1, (one y).trans e.symm⟩
          · exact ⟨-1, (neg y).trans e.symm⟩
        · rintro ⟨u, rfl⟩
          rcases Int.units_eq_one_or u with rfl | rfl
          · exact congrArg _ (one y)
          · exact (congrArg _ (neg y)).trans (planeForget_planeFlip y)
      disjoint := fun w => by
        obtain ⟨U, V, hU, hV, hwU, hwV, d⟩ := t2_separation (planeFlip_ne hK w).symm
        refine ⟨U ∩ planeFlip m K ⁻¹' V, Filter.inter_mem (hU.mem_nhds hwU)
          ((planeFlip m K).continuous.continuousAt.preimage_mem_nhds (hV.mem_nhds hwV)),
          fun u ⟨z, ⟨y, hy, e⟩, hz⟩ => ?_⟩
        rcases Int.units_eq_one_or u with rfl | rfl
        · rfl
        have e' : planeFlip m K y = z := (neg y).symm.trans e
        exact (Set.disjoint_left.mp d hz.1 (e' ▸ hy.2)).elim }
  exact q.isCoveringMap

theorem torusMk_add_int {N : ℕ} (x : Fin N → ℝ) (v : Fin N → ℤ) :
    torusMk (x + fun i => (v i : ℝ)) = torusMk x := by
  funext i
  change ((x i + v i : ℝ) : AddCircle (1 : ℝ)) = (x i : AddCircle (1 : ℝ))
  rw [AddCircle.coe_add, add_eq_left, AddCircle.coe_eq_zero_iff]
  exact ⟨v i, by rw [zsmul_eq_mul, mul_one]⟩

theorem exists_planeForget_lift_double (hK : 0 < K) {N : ℕ} (X : C(Torus N, NormalGrass m K)) :
    ∃ L : C(Torus N, OrientedPlane m K), ∀ z, planeForget m K (L z) = X (2 • z) := by
  have cov := isCoveringMap_planeForget (m := m) hK
  let Y : C(Fin N → ℝ, NormalGrass m K) := X.comp ⟨torusMk, continuous_torusMk N⟩
  obtain ⟨e₀, he⟩ := planeForget_surjective (Y 0)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := cov.existsUnique_continuousMap_lifts Y 0 e₀ he
  have lift : ∀ x, planeForget m K (L x) = Y x := congrFun hL
  have period : ∀ (x : Fin N → ℝ) (v : Fin N → ℤ), Y (x + fun i => (v i : ℝ)) = Y x :=
    fun x v => congrArg X (torusMk_add_int x v)
  let S : AddSubgroup (Fin N → ℤ) :=
    { carrier := {v | ∀ x, L (x + fun i => 2 * (v i : ℝ)) = L x}
      zero_mem' := fun x => congrArg L (by
        funext i
        simp)
      add_mem' := fun {v w} hv hw x => by
        have e : (x + fun i => 2 * (((v + w) i : ℤ) : ℝ)) =
            (x + fun i => 2 * (v i : ℝ)) + fun i => 2 * (w i : ℝ) := by
          funext i
          simp only [Pi.add_apply, Int.cast_add]
          ring
        rw [e, hw, hv]
      neg_mem' := fun {v} hv x => by
        have h := hv (x + fun i => 2 * (((-v) i : ℤ) : ℝ))
        have e : ((x + fun i => 2 * (((-v) i : ℤ) : ℝ)) + fun i => 2 * (v i : ℝ)) = x := by
          funext i
          simp only [Pi.add_apply, Pi.neg_apply, Int.cast_neg]
          ring
        rw [e] at h
        exact h.symm }
  have single : ∀ i : Fin N, Pi.single i (1 : ℤ) ∈ S := by
    intro i x
    set u : Fin N → ℝ := fun j => ((Pi.single i (1 : ℤ) : Fin N → ℤ) j : ℝ) with hu
    have two : (x + fun j => 2 * u j) = x + u + u := by
      funext j
      simp only [Pi.add_apply]
      ring
    change L (x + fun j => 2 * u j) = L x
    rw [two]
    let M : C(Fin N → ℝ, OrientedPlane m K) :=
      L.comp ⟨fun y => y + u, continuous_id.add continuous_const⟩
    have Ml : ∀ y, planeForget m K (M y) = planeForget m K (L y) := fun y => by
      rw [lift y]
      exact (lift _).trans (period y _)
    change M (x + u) = L x
    rcases eq_or_eq_planeFlip hK (Ml 0).symm with h | h
    · have e : (M : (Fin N → ℝ) → OrientedPlane m K) = L :=
        cov.eq_of_comp_eq M.continuous L.continuous (funext Ml) 0 h
      rw [congrFun e]
      exact congrFun e x
    · have e : (M : (Fin N → ℝ) → OrientedPlane m K) = planeFlip m K ∘ L :=
        cov.eq_of_comp_eq M.continuous ((planeFlip m K).continuous.comp L.continuous)
          (funext fun y => (Ml y).trans (planeForget_planeFlip _).symm) 0 h
      rw [congrFun e]
      change planeFlip m K (M x) = L x
      rw [congrFun e]
      exact planeFlip_planeFlip _
  have all : ∀ v : Fin N → ℤ, v ∈ S := fun v =>
    AddSubgroup.pi_mem_of_single_mem v fun i => by
      have e : (Pi.single i (v i) : Fin N → ℤ) = v i • Pi.single i 1 := by
        rw [← Pi.single_smul, smul_eq_mul, mul_one]
      rw [e]
      exact S.zsmul_mem (single i) _
  have q : IsOpenQuotientMap (torusMk (n := N)) :=
    IsOpenQuotientMap.piMap fun _ => QuotientAddGroup.isOpenQuotientMap_mk
  let M : Torus N → OrientedPlane m K := fun z => L ((2 : ℝ) • surjInv q.surjective z)
  have Mmk : ∀ x, M (torusMk x) = L ((2 : ℝ) • x) := by
    intro x
    set y := surjInv q.surjective (torusMk x) with hy
    have e : torusMk y = torusMk x := surjInv_eq q.surjective _
    have d : ∀ i, ∃ d : ℤ, (d : ℝ) = y i - x i := by
      intro i
      have c : ((y i - x i : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [AddCircle.coe_sub, sub_eq_zero]
        exact congrFun e i
      obtain ⟨d, hd⟩ := (AddCircle.coe_eq_zero_iff 1).1 c
      exact ⟨d, by rw [← hd, zsmul_eq_mul, mul_one]⟩
    choose d hd using d
    have ey : (2 : ℝ) • y = (2 : ℝ) • x + fun i => 2 * (d i : ℝ) := by
      funext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hd]
      ring
    change L ((2 : ℝ) • y) = L ((2 : ℝ) • x)
    rw [ey]
    exact all d _
  have Mc : Continuous M := q.isQuotientMap.continuous_iff.mpr
    ((L.continuous.comp (continuous_const_smul (2 : ℝ))).congr fun x => (Mmk x).symm)
  refine ⟨⟨M, Mc⟩, fun z => ?_⟩
  obtain ⟨x, rfl⟩ := q.surjective z
  change planeForget m K (M (torusMk x)) = X (2 • torusMk x)
  rw [Mmk, lift]
  refine congrArg X (funext fun i => ?_)
  change ((((2 : ℝ) • x) i : ℝ) : AddCircle (1 : ℝ)) = 2 • (x i : AddCircle (1 : ℝ))
  rw [Pi.smul_apply, ← AddCircle.coe_nsmul]
  refine congrArg _ ?_
  rw [smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat]

theorem exists_planeForget_lift_sphere (hK : 0 < K) {N : ℕ} (hN : 2 ≤ N)
    (X : C(OnePoint (Fin N → ℝ), NormalGrass m K)) :
    ∃ L : C(OnePoint (Fin N → ℝ), OrientedPlane m K), ∀ z, planeForget m K (L z) = X z := by
  let h : OnePoint (Fin N → ℝ) ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1 :=
    onePointEquivSphereOfFinrankEq (by rw [Module.finrank_fin_fun, Fintype.card_fin])
  have : PathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) := by
    refine isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_sphere ?_ 0 zero_le_one)
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < N + 1)
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) :=
    SmoothCobordism.Slide.simplyConnectedSpace_sphere (by rw [finrank_euclideanSpace_fin]; omega)
  have : SimplyConnectedSpace (OnePoint (Fin N → ℝ)) := h.toHomotopyEquiv.simplyConnectedSpace
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (N + 1))) = N + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (N + 1))) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin N)) _
  have : LocallyPathConnectedSpace (OnePoint (Fin N → ℝ)) :=
    h.symm.isQuotientMap.locallyPathConnectedSpace
  obtain ⟨e₀, he⟩ := planeForget_surjective (X OnePoint.infty)
  obtain ⟨L, ⟨-, hL⟩, -⟩ := (isCoveringMap_planeForget (m := m) hK).existsUnique_continuousMap_lifts
    X OnePoint.infty e₀ he
  exact ⟨L, congrFun hL⟩

def grassSum (m K : ℕ) : C(NormalGrass m K × NormalGrass m K, NormalGrass (m + m) (K + K)) :=
  ⟨fun p => ⟨realBlock p.1.1 p.2.1, by
    have s : (realBlock p.1.1 p.2.1)ᵀ = realBlock p.1.1 p.2.1 := by
      rw [realBlock_transpose, p.1.2.1, p.2.2.1]
    have i : realBlock p.1.1 p.2.1 * realBlock p.1.1 p.2.1 = realBlock p.1.1 p.2.1 := by
      rw [realBlock_mul, p.1.2.2.1, p.2.2.2.1]
    obtain ⟨a, ha⟩ := planeForget_surjective p.1
    obtain ⟨b, hb⟩ := planeForget_surjective p.2
    obtain ⟨A, rfl⟩ := Quotient.mk_surjective a
    obtain ⟨B, rfl⟩ := Quotient.mk_surjective b
    refine ⟨s, i, ?_⟩
    have e : realBlock p.1.1 p.2.1 = (frameSum A B).1 * (frameSum A B).1ᵀ := by
      rw [← ha, ← hb, planeForget_mk, planeForget_mk]
      change _ = realBlock A.1 B.1 * (realBlock A.1 B.1)ᵀ
      rw [realBlock_transpose, realBlock_mul]
    rw [e]
    exact (frame_projector_facts (frameSum A B)).2.2⟩, by
    refine Continuous.subtype_mk ?_ _
    unfold realBlock
    exact Continuous.matrix_submatrix (Continuous.matrix_fromBlocks
      (continuous_subtype_val.comp continuous_fst) continuous_const continuous_const
      (continuous_subtype_val.comp continuous_snd)) _ _⟩

theorem planeForget_planeSum (v w : OrientedPlane m K) :
    planeForget (m + m) (K + K) (planeSum m K m K (v, w)) =
      grassSum m K (planeForget m K v, planeForget m K w) := by
  obtain ⟨A, rfl⟩ := Quotient.mk_surjective v
  obtain ⟨B, rfl⟩ := Quotient.mk_surjective w
  refine Subtype.ext ?_
  change (planeForget (m + m) (K + K) (Quotient.mk _ (frameSum A B))).1 =
    realBlock (planeForget m K (Quotient.mk _ A)).1 (planeForget m K (Quotient.mk _ B)).1
  rw [planeForget_mk, planeForget_mk, planeForget_mk]
  change realBlock A.1 B.1 * (realBlock A.1 B.1)ᵀ = _
  rw [realBlock_transpose, realBlock_mul]

def grassRotate (m K : ℕ) :
    C(ℝ × NormalGrass (m + m) (K + K), NormalGrass (m + m) (K + K)) :=
  ⟨fun p => ⟨rotation m p.1 * p.2.1 * (rotation m p.1)ᵀ, by
    have s : (rotation m p.1 * p.2.1 * (rotation m p.1)ᵀ)ᵀ =
        rotation m p.1 * p.2.1 * (rotation m p.1)ᵀ := by
      rw [transpose_mul, transpose_mul, transpose_transpose, p.2.2.1, Matrix.mul_assoc]
    have i : rotation m p.1 * p.2.1 * (rotation m p.1)ᵀ *
        (rotation m p.1 * p.2.1 * (rotation m p.1)ᵀ) =
        rotation m p.1 * p.2.1 * (rotation m p.1)ᵀ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (rotation m p.1)ᵀ (rotation m p.1), rotation_transpose_mul,
        Matrix.one_mul, ← Matrix.mul_assoc p.2.1 p.2.1, p.2.2.2.1]
    refine ⟨s, i, ?_⟩
    have h := trace_eq_rank_of_idempotent i
    rw [trace_mul_comm, ← Matrix.mul_assoc, rotation_transpose_mul, Matrix.one_mul,
      trace_eq_rank_of_idempotent p.2.2.2.1, p.2.2.2.2] at h
    exact_mod_cast h.symm⟩, by
    refine Continuous.subtype_mk ?_ _
    exact (((continuous_rotation m).comp continuous_fst).matrix_mul
      (continuous_subtype_val.comp continuous_snd)).matrix_mul
        ((continuous_rotation m).comp continuous_fst).matrix_transpose⟩

theorem grassRotate_zero (Z : NormalGrass (m + m) (K + K)) : grassRotate m K (0, Z) = Z := by
  refine Subtype.ext ?_
  change rotation m 0 * Z.1 * (rotation m 0)ᵀ = Z.1
  rw [rotation_zero, Matrix.one_mul, transpose_one, Matrix.mul_one]

theorem grassRotate_quarter (A B : NormalGrass m K) :
    grassRotate m K (Real.pi / 2, grassSum m K (A, B)) = grassSum m K (B, A) := by
  refine Subtype.ext ?_
  change rotation m (Real.pi / 2) * realBlock A.1 B.1 * (rotation m (Real.pi / 2))ᵀ =
    realBlock B.1 A.1
  unfold Novikov.Serre.rotation realBlock
  rw [Real.cos_pi_div_two, Real.sin_pi_div_two, transpose_reindex, reindex_apply, reindex_apply,
    reindex_apply, reindex_apply, submatrix_mul_equiv, submatrix_mul_equiv, fromBlocks_transpose,
    fromBlocks_multiply, fromBlocks_multiply]
  simp

theorem grassRotate_same (θ : ℝ) (A : NormalGrass m K) :
    grassRotate m K (θ, grassSum m K (A, A)) = grassSum m K (A, A) := by
  refine Subtype.ext ?_
  change rotation m θ * realBlock A.1 A.1 * (rotation m θ)ᵀ = realBlock A.1 A.1
  have key := Real.cos_sq_add_sin_sq θ
  unfold Novikov.Serre.rotation realBlock
  simp only [reindex_apply, transpose_submatrix, fromBlocks_transpose, submatrix_mul_equiv,
    fromBlocks_multiply]
  congr 2 <;> simp only [transpose_smul, transpose_neg, transpose_one, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.neg_mul, Matrix.mul_neg, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_zero, add_zero, zero_add, smul_smul, neg_neg, smul_neg, ← add_smul]
  all_goals match_scalars
  all_goals first
    | ring1
    | linear_combination key

end Novikov.WallSurgery.Tori
