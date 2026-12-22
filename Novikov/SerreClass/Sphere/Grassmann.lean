module

public import Novikov.SerreClass.Sphere.FiniteGeneration
public import Novikov.SerreClass.Sphere.Orthogonal
public import Novikov.SpecialClassifying
public import Novikov.StiefelHomology
public import Novikov.HomotopySphere.EvenSurgery.Hurewicz
public import Novikov.HomotopySphere.OddSurgery.Finiteness

@[expose] public section

noncomputable section

open Set Function Matrix Metric Novikov.PontryaginDef
open scoped Topology Topology.Homotopy unitInterval

namespace Novikov.Serre

open OAI.Topology.SingularHomology in
theorem hfg_of_compact_retract {X : Type} [TopologicalSpace X] [CompactSpace X]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (ι : C(X, E)) {U : Set E} (hU : IsOpen U)
    (hι : ∀ x, ι x ∈ U) (r : C(U, X)) (hr : ∀ x, r ⟨ι x, hι x⟩ = x) (n : ℕ) : HFG ℤ X n := by
  have ball : ∀ x, ∃ ε > 0, Metric.ball (ι x) ε ⊆ U := fun x =>
    Metric.isOpen_iff.mp hU _ (hι x)
  choose ε ε0 hε using ball
  obtain ⟨t, ht⟩ := (isCompact_range ι.continuous).elim_finite_subcover
    (fun x => Metric.ball (ι x) (ε x)) (fun _ => isOpen_ball) (by
      rintro _ ⟨x, rfl⟩
      exact mem_iUnion.mpr ⟨x, mem_ball_self (ε0 x)⟩)
  let l := t.toList.map fun x => Metric.ball (ι x) (ε x)
  let W : Set E := ⋃ s ∈ l, s
  have WU : W ⊆ U := by
    refine iUnion₂_subset fun s hs => ?_
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hs
    exact hε x
  have mem : ∀ x, ι x ∈ W := fun x => by
    have h := ht ⟨x, rfl⟩
    obtain ⟨y, hy, m⟩ := mem_iUnion₂.mp h
    exact mem_iUnion₂.mpr ⟨_, List.mem_map.mpr ⟨y, Finset.mem_toList.mpr hy, rfl⟩, m⟩
  have fgW : AddGroup.FG (Homology ℤ W n) :=
    HomotopySphere.OddSurgery.fg_homology_biUnion_convex l (fun s hs => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hs
      exact ⟨isOpen_ball, convex_ball _ _⟩) n
  let f : C(X, W) := ⟨fun x => ⟨ι x, mem x⟩, ι.continuous.subtype_mk _⟩
  let g : C(W, X) := r.comp ⟨Set.inclusion WU, continuous_inclusion WU⟩
  have gf : g.comp f = ContinuousMap.id X := ContinuousMap.ext fun x => hr x
  have fgX : AddGroup.FG (Homology ℤ X n) :=
    HomotopySphere.OddSurgery.fg_homology_of_homotopyEquiv f g (gf ▸ ContinuousMap.Homotopic.refl _)
      n
  rw [hfg_iff_integralHomology]
  have e := HomotopySphere.OddSurgery.homologyEquiv X n
  have : Module.Finite ℤ (Homology ℤ X n) := Module.Finite.iff_addGroup_fg.mpr fgX
  exact Module.Finite.equiv e.symm

instance compactSpace_frame (q k : ℕ) : CompactSpace (Frame q k) := by
  have closed : IsClosed {A : Matrix (Fin q) (Fin k) ℝ | Aᵀ * A = 1} := by
    have c : Continuous fun A : Matrix (Fin q) (Fin k) ℝ => A := continuous_id
    exact isClosed_eq (c.matrix_transpose.matrix_mul c) continuous_const
  refine isCompact_iff_compactSpace.mp ?_
  have box : IsCompact (Set.univ.pi fun _ : Fin q => Set.univ.pi fun _ : Fin k => Icc (-1 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine IsCompact.of_isClosed_subset (s := Set.univ.pi fun _ : Fin q =>
    Set.univ.pi fun _ : Fin k => Icc (-1 : ℝ) 1) box closed fun A hA i _ j _ => ?_
  let M : Matrix (Fin q) (Fin k) ℝ := A
  have h := congrFun₂ (show Mᵀ * M = 1 from hA) j j
  rw [mul_apply, one_apply_eq] at h
  have le : A i j * A i j ≤ 1 := by
    rw [← h]
    exact Finset.single_le_sum (f := fun i => Mᵀ j i * M i j)
      (fun i _ => mul_self_nonneg (M i j)) (Finset.mem_univ i)
  exact abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr le)

theorem hfg_frame (q k n : ℕ) : HFG ℤ (Frame q k) n := by
  obtain ⟨ρ, hρ⟩ := exists_frame_retraction q k
  exact hfg_of_compact_retract
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(InjectiveMatrices q k, Fin q → Fin k → ℝ)).comp
      (frameInclusion q k)) (isOpen_injectiveMatrices q k)
    (fun A => frame_injective A) ρ hρ n

theorem det_mul_det_frame {k : ℕ} (A : Frame k k) : A.1.det * A.1.det = 1 := by
  have h := congrArg Matrix.det A.2
  rwa [det_mul, det_transpose, det_one] at h

def signDiagonal (k : ℕ) (s : ℝ) : Matrix (Fin k) (Fin k) ℝ :=
  diagonal fun i => if (i : ℕ) = 0 then s else 1

theorem det_signDiagonal {k : ℕ} (hk : 0 < k) (s : ℝ) : (signDiagonal k s).det = s := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [signDiagonal, det_diagonal, Fin.prod_univ_succ]
  simp

def toSpecial {k : ℕ} (A : Frame k k) : SO k := by
  refine ⟨A.1 * signDiagonal k A.1.det, mem_specialOrthogonalGroup_iff.mpr ⟨?_, ?_⟩⟩
  · refine (mem_orthogonalGroup_iff' (Fin k) ℝ).mpr ?_
    change (A.1 * signDiagonal k A.1.det)ᵀ * (A.1 * signDiagonal k A.1.det) = 1
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc A.1ᵀ, A.2, Matrix.one_mul,
      signDiagonal, diagonal_transpose, diagonal_mul_diagonal]
    refine Eq.trans (congrArg diagonal (funext fun i => ?_)) diagonal_one
    split_ifs
    · exact det_mul_det_frame A
    · exact one_mul 1
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact det_isEmpty
    · rw [det_mul, det_signDiagonal hk, det_mul_det_frame]

theorem continuous_toSpecial (k : ℕ) : Continuous (toSpecial (k := k)) := by
  refine Continuous.subtype_mk (continuous_subtype_val.matrix_mul ?_) _
  refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
  split_ifs
  · exact continuous_subtype_val.matrix_det
  · exact continuous_const

theorem hfg_specialOrthogonal (k n : ℕ) : HFG ℤ (SO k) n := by
  obtain ⟨ρ, hρ⟩ := exists_frame_retraction k k
  have frame : ∀ g : SO k, (g : Matrix (Fin k) (Fin k) ℝ)ᵀ * g = 1 := fun g =>
    (mem_orthogonalGroup_iff' (Fin k) ℝ).mp (mem_specialOrthogonalGroup_iff.mp g.2).1
  let ι : SO k → Frame k k := fun g => ⟨g.1, frame g⟩
  have ιc : Continuous ι := continuous_subtype_val.subtype_mk _
  have back : ∀ g, toSpecial (ι g) = g := by
    intro g
    refine Subtype.ext ?_
    change g.1 * signDiagonal k g.1.det = g.1
    rw [(mem_specialOrthogonalGroup_iff.mp g.2).2, signDiagonal]
    simp only [ite_self, diagonal_one, Matrix.mul_one]
  have : CompactSpace (SO k) := by
    have surj : Surjective (toSpecial (k := k)) := fun g => ⟨ι g, back g⟩
    exact surj.compactSpace (continuous_toSpecial k)
  exact hfg_of_compact_retract
    ((⟨Subtype.val, continuous_subtype_val⟩ : C(InjectiveMatrices k k, Fin k → Fin k → ℝ)).comp
      ((frameInclusion k k).comp ⟨ι, ιc⟩)) (isOpen_injectiveMatrices k k)
    (fun g => frame_injective (ι g)) (ContinuousMap.comp ⟨toSpecial, continuous_toSpecial k⟩ ρ)
    (fun g => (congrArg toSpecial (hρ (ι g))).trans (back g)) n

theorem pathConnectedSpace_specialOrthogonal (k : ℕ) : PathConnectedSpace (SO k) := by
  induction k with
  | zero =>
    have : Subsingleton (SO 0) := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    exact ⟨⟨1⟩, fun a b => by rw [Subsingleton.elim a b]⟩
  | succ k ih =>
    refine ⟨⟨1⟩, fun a b => ?_⟩
    have down : ∀ a : SO (k + 1), Joined a 1 := by
      intro a
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · have : a = 1 := by
          refine Subtype.ext (Matrix.ext fun i j => ?_)
          rw [Fin.fin_one_eq_zero i, Fin.fin_one_eq_zero j]
          have h := (mem_specialOrthogonalGroup_iff.mp a.2).2
          rw [det_fin_one] at h
          exact h
        rw [this]
      have := pathConnectedSpace_sphere hk
      let γ := PathConnectedSpace.somePath (lastColumn k a) (lastColumn k 1)
      let H : C((Fin 0 → unitInterval) × unitInterval, UnitSphere k) :=
        γ.toContinuousMap.comp ContinuousMap.snd
      obtain ⟨G, G1, G0⟩ := isSerreFibration_lastColumn k 0 (ContinuousMap.const _ a) H
        fun _ => γ.source
      let t : Fin 0 → unitInterval := fun i => i.elim0
      have path : Joined a (G (t, 1)) :=
        ⟨{ toFun := fun s => G (t, s)
           continuous_toFun := G.continuous.comp (continuous_const.prodMk continuous_id)
           source' := G0 t
           target' := rfl }⟩
      have fib : lastColumn k (G (t, 1)) = lastColumn k 1 := (G1 _).trans γ.target
      let g : Fibre (lastColumn k) 1 := ⟨G (t, 1), fib⟩
      have inFib : Joined (G (t, 1)) 1 := by
        have j := (ih.joined (stabilizerRetraction k g) 1).map
          (blockInclusion k).continuous
        have e : blockInclusion k (stabilizerRetraction k g) = G (t, 1) :=
          Subtype.ext (blockMatrix_submatrix fib)
        rwa [e, blockInclusion_one] at j
      exact path.trans inFib
    exact (down a).trans (down b).symm

def lastFrameColumn (q k : ℕ) : C(Frame (q + 1) (k + 1), UnitSphere q) :=
  ⟨fun A => ⟨WithLp.toLp 2 (A.1 *ᵥ Pi.single (Fin.last k) 1), by
    refine mem_sphere_zero_iff_norm.mpr ?_
    have h2 := EuclideanSpace.norm_sq_eq (WithLp.toLp 2 (A.1 *ᵥ Pi.single (Fin.last k) 1))
    have h3 := congrFun₂ A.2 (Fin.last k) (Fin.last k)
    rw [mul_apply, one_apply_eq] at h3
    refine (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (h2.trans (Eq.trans ?_ h3))
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.norm_eq_abs, sq_abs, pow_two, mulVec_single_one]
    rfl⟩,
    ((PiLp.continuous_toLp 2 _).comp
      (continuous_subtype_val.matrix_mulVec continuous_const)).subtype_mk _⟩

def rotateFrame {q k : ℕ} (g : SO (q + 1)) (A : Frame (q + 1) k) : Frame (q + 1) k :=
  ⟨g.1 * A.1, by
    have h : (g : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)ᵀ * g = 1 :=
      (mem_orthogonalGroup_iff' (Fin (q + 1)) ℝ).mp (mem_specialOrthogonalGroup_iff.mp g.2).1
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc g.1ᵀ, h, Matrix.one_mul, A.2]⟩

theorem isSerreFibration_lastFrameColumn (q k : ℕ) : IsSerreFibration (lastFrameColumn q k) := by
  intro m g H hH
  obtain ⟨P, P0, hP⟩ := exists_rotationLift H
  let G : (Fin m → unitInterval) × unitInterval → Frame (q + 1) (k + 1) := fun z =>
    rotateFrame (P z) (g z.1)
  have Gc : Continuous G :=
    ((continuous_subtype_val.comp P.continuous).matrix_mul
      (continuous_subtype_val.comp (g.continuous.comp continuous_fst))).subtype_mk _
  refine ⟨⟨G, Gc⟩, fun z => sphereCoord_injective ?_, fun x => Subtype.ext ?_⟩
  · change ((P z).1 * (g z.1).1) *ᵥ Pi.single (Fin.last k) 1 = sphereCoord (H z)
    have e : (g z.1).1 *ᵥ Pi.single (Fin.last k) 1 = sphereCoord (H (z.1, 0)) := by
      rw [hH z.1]
      rfl
    rw [← mulVec_mulVec, e]
    exact hP z
  · change (P (x, 0)).1 * (g x).1 = (g x).1
    rw [P0]
    exact Matrix.one_mul _

theorem exists_lastColumn {n : ℕ} (hn : 1 ≤ n) (v : UnitSphere n) :
    ∃ R : SO (n + 1), lastColumn n R = v := by
  have := pathConnectedSpace_sphere hn
  let γ := PathConnectedSpace.somePath (lastColumn n 1) v
  let H : C((Fin 0 → unitInterval) × unitInterval, UnitSphere n) :=
    γ.toContinuousMap.comp ContinuousMap.snd
  obtain ⟨G, G1, -⟩ := isSerreFibration_lastColumn n 0 (ContinuousMap.const _ 1) H
    fun _ => γ.source
  exact ⟨G (fun i => i.elim0, 1), (G1 _).trans γ.target⟩

def blockFrame {q k : ℕ} (C : Matrix (Fin q) (Fin k) ℝ) :
    Matrix (Fin (q + 1)) (Fin (k + 1)) ℝ :=
  of fun i j => Fin.lastCases (motive := fun _ => ℝ)
    (Fin.lastCases (motive := fun _ => ℝ) 1 (fun _ => 0) j)
    (fun i' => Fin.lastCases (motive := fun _ => ℝ) 0 (fun j' => C i' j') j) i

theorem blockFrame_orthonormal {q k : ℕ} {C : Matrix (Fin q) (Fin k) ℝ} (h : Cᵀ * C = 1) :
    (blockFrame C)ᵀ * blockFrame C = 1 := by
  ext i j
  rw [mul_apply, Fin.sum_univ_castSucc]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp [transpose_apply, one_apply, blockFrame]
    | cast j => simp [transpose_apply, one_apply, blockFrame, (Fin.castSucc_lt_last j).ne']
  | cast i =>
    induction j using Fin.lastCases with
    | last => simp [transpose_apply, one_apply, blockFrame, (Fin.castSucc_lt_last i).ne]
    | cast j =>
      have e := congrFun₂ h i j
      rw [mul_apply] at e
      simp only [transpose_apply] at e
      simp [transpose_apply, blockFrame, e, one_apply, Fin.castSucc_inj]

theorem nonempty_frameFibre {q k : ℕ} (R : SO (q + 1)) (v : UnitSphere q)
    (hR : lastColumn q R = v) :
    Nonempty (Frame q k ≃ₜ {B : Frame (q + 1) (k + 1) //
      lastFrameColumn q k B = v}) := by
  have o1 : (R : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)ᵀ * R = 1 :=
    (mem_orthogonalGroup_iff' (Fin (q + 1)) ℝ).mp (mem_specialOrthogonalGroup_iff.mp R.2).1
  have o2 : (R : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) * R.1ᵀ = 1 :=
    (mem_orthogonalGroup_iff (Fin (q + 1)) ℝ).mp (mem_specialOrthogonalGroup_iff.mp R.2).1
  have hv : (R : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) *ᵥ Pi.single (Fin.last q) 1 =
      sphereCoord v := by
    rw [← hR]
    rfl
  have fibre : ∀ B : Frame (q + 1) (k + 1), lastFrameColumn q k B = v ↔
      ((R : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)ᵀ * B.1) *ᵥ Pi.single (Fin.last k) 1 =
        Pi.single (Fin.last q) 1 := by
    intro B
    constructor
    · intro h
      have e : B.1 *ᵥ Pi.single (Fin.last k) 1 = sphereCoord v := by
        rw [← h]
        rfl
      rw [← mulVec_mulVec, e, ← hv, mulVec_mulVec, o1, one_mulVec]
    · intro h
      refine sphereCoord_injective ?_
      change B.1 *ᵥ Pi.single (Fin.last k) 1 = sphereCoord v
      have e := congrArg (fun w => (R : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) *ᵥ w) h
      simp only [mulVec_mulVec, ← Matrix.mul_assoc, o2, Matrix.one_mul] at e
      exact e.trans hv
  have fwd : ∀ C : Frame q k,
      ((R : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) * blockFrame C.1)ᵀ *
        ((R : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) * blockFrame C.1) = 1 := fun C => by
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc R.1ᵀ R.1, o1,
      Matrix.one_mul, blockFrame_orthonormal C.2]
  have back : ∀ C : Frame q k, (R : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)ᵀ *
      ((R : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) * blockFrame C.1) = blockFrame C.1 := fun C => by
    rw [← Matrix.mul_assoc, o1, Matrix.one_mul]
  have rows : ∀ B : Frame (q + 1) (k + 1), lastFrameColumn q k B = v →
      let M := (R : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)ᵀ * B.1
      (∀ i, M i (Fin.last k) = if i = Fin.last q then 1 else 0) ∧
      (∀ j : Fin k, M (Fin.last q) j.castSucc = 0) ∧ Mᵀ * M = 1 := by
    intro B hB M
    have col : ∀ i, M i (Fin.last k) = if i = Fin.last q then 1 else 0 := by
      intro i
      have h := congrFun ((fibre B).mp hB) i
      rw [mulVec_single_one] at h
      rw [Pi.single_apply] at h
      exact h
    have orth : Mᵀ * M = 1 := by
      change ((R : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)ᵀ * B.1)ᵀ *
        ((R : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)ᵀ * B.1) = 1
      rw [transpose_mul, transpose_transpose, Matrix.mul_assoc,
        ← Matrix.mul_assoc R.1 R.1ᵀ, o2, Matrix.one_mul, B.2]
    refine ⟨col, fun j => ?_, orth⟩
    have h := congrFun₂ orth (Fin.last k) j.castSucc
    rw [mul_apply, one_apply_ne (Fin.castSucc_lt_last j).ne'] at h
    simp only [transpose_apply, col, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at h
    exact h
  let inv : {B : Frame (q + 1) (k + 1) // lastFrameColumn q k B = v} → Frame q k := fun B =>
    ⟨((R : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)ᵀ * B.1.1).submatrix Fin.castSucc Fin.castSucc, by
      obtain ⟨-, row, orth⟩ := rows B.1 B.2
      ext i j
      have h := congrFun₂ orth i.castSucc j.castSucc
      rw [mul_apply, Fin.sum_univ_castSucc] at h
      simp only [transpose_apply, row, zero_mul, add_zero, one_apply, Fin.castSucc_inj] at h
      simpa only [mul_apply, transpose_apply, submatrix_apply, one_apply] using h⟩
  have block : ∀ B (hB : lastFrameColumn q k B = v), blockFrame (inv ⟨B, hB⟩).1 =
      (R : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)ᵀ * B.1 := by
    intro B hB
    obtain ⟨col, row, -⟩ := rows B hB
    ext i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp [blockFrame, col]
      | cast j => simp [blockFrame, row]
    | cast i =>
      induction j using Fin.lastCases with
      | last => simp [blockFrame, col, (Fin.castSucc_lt_last i).ne]
      | cast j => simp [blockFrame, inv]
  have continuous_block : Continuous fun C : Frame q k => blockFrame C.1 := by
    refine continuous_matrix fun i j => ?_
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simpa [blockFrame] using continuous_const
      | cast j => simpa [blockFrame] using continuous_const
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa [blockFrame] using continuous_const
      | cast j => simpa [blockFrame] using continuous_subtype_val.matrix_elem i j
  refine ⟨{ toFun := fun C => ⟨⟨_, fwd C⟩, (fibre _).mpr ?_⟩
            invFun := inv
            left_inv := fun C => Subtype.ext ?_
            right_inv := fun B => Subtype.ext (Subtype.ext ?_)
            continuous_toFun := ((continuous_const.matrix_mul continuous_block).subtype_mk
              _).subtype_mk _
            continuous_invFun := ?_ }⟩
  · rw [back]
    refine funext fun i => ?_
    rw [mulVec_single_one, Pi.single_apply]
    induction i using Fin.lastCases with
    | last => simp [blockFrame]
    | cast i => simp [blockFrame, (Fin.castSucc_lt_last i).ne]
  · change ((R : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)ᵀ *
      (R.1 * blockFrame C.1)).submatrix Fin.castSucc Fin.castSucc = C.1
    rw [back]
    ext i j
    simp [blockFrame]
  · change (R : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) * blockFrame (inv B).1 = B.1.1
    rw [block B.1 B.2, ← Matrix.mul_assoc, o2, Matrix.one_mul]
  · exact Continuous.subtype_mk ((continuous_const.matrix_mul (continuous_subtype_val.comp
      continuous_subtype_val)).matrix_submatrix _ _) _

theorem subsingleton_pi_one_frame (k m : ℕ) (hm : 2 ≤ m) (A : Frame (m + k) k) :
    Subsingleton (π_ 1 (Frame (m + k) k) A) := by
  induction k with
  | zero =>
    have : Subsingleton (Frame (m + 0) 0) :=
      ⟨fun a b => Subtype.ext (Matrix.ext fun _ j => j.elim0)⟩
    refine ⟨fun a b => ?_⟩
    induction a, b using Quotient.inductionOn₂ with
    | h a b => exact congrArg _ (GenLoop.ext _ _ fun t => Subsingleton.elim _ _)
  | succ k ih =>
    let p := lastFrameColumn (m + k) k
    have hp : IsSerreFibration p := isSerreFibration_lastFrameColumn (m + k) k
    have base : Subsingleton (π_ 1 (UnitSphere (m + k)) (p A)) := by
      have := pathConnectedSpace_sphere (show 1 ≤ m + k by omega)
      have : SimplyConnectedSpace (UnitSphere (m + k)) :=
        SmoothCobordism.Slide.simplyConnectedSpace_sphere
          (by rw [finrank_euclideanSpace_fin]; omega)
      have h : Subsingleton (Path.Homotopic.Quotient (p A) (p A)) := inferInstance
      exact @Equiv.subsingleton _ _ ((homotopyGroupEquivFundamentalGroupOfUnique (Fin 1)).trans
        CategoryTheory.End.homEquiv) h
    have fibre : Subsingleton (π_ 1 (Fibre p A) (fibreBase p A)) := by
      obtain ⟨R, hR⟩ := exists_lastColumn (show 1 ≤ m + k by omega) (p A)
      obtain ⟨e⟩ := nonempty_frameFibre R (p A) hR
      refine ⟨fun a b => ?_⟩
      have one : ∀ c : GenLoop (Fin 1) (Fibre p A) (fibreBase p A),
          GenLoop.Homotopic c GenLoop.const := by
        intro c
        let y := e.symm (fibreBase p A)
        let c' : GenLoop (Fin 1) (Frame (m + k) k) y :=
          ⟨(e.symm : C(Fibre p A, Frame (m + k) k)).comp c.1, fun t ht =>
            congrArg e.symm (c.2 t ht)⟩
        have : Subsingleton (π_ 1 (Frame (m + k) k) y) := ih y
        have h : GenLoop.Homotopic c' GenLoop.const :=
          Quotient.exact (Subsingleton.elim (α := π_ 1 (Frame (m + k) k) y) (⟦c'⟧) (⟦GenLoop.const⟧))
        obtain ⟨H⟩ := h
        exact ⟨{ toFun := fun q => e (H q)
                 continuous_toFun := e.continuous.comp H.continuous
                 map_zero_left := fun t => by
                   rw [H.apply_zero]
                   exact e.apply_symm_apply _
                 map_one_left := fun t => by
                   rw [H.apply_one]
                   exact e.apply_symm_apply _
                 prop' := fun u t ht => (congrArg e (H.eq_fst u ht)).trans (e.apply_symm_apply _) }⟩
      induction a, b using Quotient.inductionOn₂ with
      | h a b => exact Quotient.sound ((one a).trans (one b).symm)
    refine ⟨fun a b => ?_⟩
    have one : ∀ a : π_ 1 (Frame (m + (k + 1)) (k + 1)) A, a = 1 := by
      intro a
      obtain ⟨b, hb⟩ := hp.exact_total 0 a (Subsingleton.elim _ _)
      rw [← hb, Subsingleton.elim b 1]
      exact map_one _
    rw [one a, one b]

theorem isSerreFibration_planeProjection (q k : ℕ) (hk : 0 < k) :
    IsSerreFibration (planeProjectionMap q k) := by
  intro m g H hH
  obtain ⟨φ, -⟩ := HomotopySphere.EvenSurgery.exists_simplex_cube_homeomorph (m + 1)
  let join : (Fin m → unitInterval) × unitInterval ≃ₜ (Fin (m + 1) → unitInterval) :=
    { toFun := fun z => Fin.cons z.2 z.1
      invFun := fun w => (Fin.tail w, w 0)
      left_inv := fun z => by
        obtain ⟨y, t⟩ := z
        change (Fin.tail (Fin.cons (α := fun _ => unitInterval) t y),
          (Fin.cons (α := fun _ => unitInterval) t y) 0) = (y, t)
        rw [Fin.tail_cons, Fin.cons_zero]
      right_inv := fun w => Fin.cons_self_tail w
      continuous_toFun := by
        refine continuous_pi fun i => ?_
        induction i using Fin.cases with
        | zero => exact continuous_snd
        | succ i => exact (continuous_apply i).comp continuous_fst
      continuous_invFun :=
        (continuous_pi fun i => continuous_apply i.succ).prodMk (continuous_apply 0) }
  let e : SimplexWeight (SimplexCategory.mk (m + 1)) ≃ₜ (Fin m → unitInterval) × unitInterval :=
    (singularFunctionSimplexHomeomorph (m + 1)).trans (φ.trans join.symm)
  obtain ⟨s0, hs0⟩ := exists_plane_lift hk (m + 1) (H.comp ⟨e, e.continuous⟩)
  let l : (Fin m → unitInterval) × unitInterval → Frame q k := fun z => s0 (e.symm z)
  have lc : Continuous l := s0.continuous.comp e.symm.continuous
  have pl : ∀ z, planeProjectionMap q k (l z) = H z := by
    intro z
    have h := DFunLike.congr_fun hs0 (e.symm z)
    change planeProjectionMap q k (l z) = H (e (e.symm z)) at h
    rwa [e.apply_symm_apply] at h
  have same : ∀ x, planeProjectionMap q k (g x) = planeProjectionMap q k (l (x, 0)) := fun x => by
    rw [pl, hH]
  let a : (Fin m → unitInterval) → Matrix (Fin k) (Fin k) ℝ := fun x => (l (x, 0)).1ᵀ * (g x).1
  have am : ∀ x, a x ∈ specialOrthogonalGroup (Fin k) ℝ := fun x =>
    (plane_transition (same x)).1
  have av : ∀ x, (l (x, 0)).1 * a x = (g x).1 := fun x => by
    have h := (plane_transition (same x).symm).2
    rwa [transpose_mul, transpose_transpose] at h
  let G : (Fin m → unitInterval) × unitInterval → Frame q k := fun z =>
    ⟨(l z).1 * a z.1, mul_mem_frame (l z).2 (am z.1)⟩
  have Gc : Continuous G := by
    refine Continuous.subtype_mk ((continuous_subtype_val.comp lc).matrix_mul ?_) _
    exact ((continuous_subtype_val.comp (lc.comp
      ((continuous_fst).prodMk continuous_const))).matrix_transpose).matrix_mul
      (continuous_subtype_val.comp (g.continuous.comp continuous_fst))
  refine ⟨⟨G, Gc⟩, fun z => ?_, fun x => Subtype.ext (av x)⟩
  rw [← pl z]
  exact (Quotient.sound (s := frameSetoid q k) ⟨a z.1, am z.1, rfl⟩).symm

theorem nonempty_planeFibre (q k : ℕ) (A : Frame q k) :
    Nonempty (SO k ≃ₜ Fibre (planeProjectionMap q k) A) := by
  have mem : ∀ g : SO k, planeProjectionMap q k
      ⟨A.1 * g.1, mul_mem_frame A.2 g.2⟩ = planeProjectionMap q k A := fun g =>
    (Quotient.sound (s := frameSetoid q k) ⟨g.1, g.2, rfl⟩).symm
  let inv : Fibre (planeProjectionMap q k) A → SO k := fun B =>
    ⟨A.1ᵀ * B.1.1, (plane_transition B.2).1⟩
  refine ⟨{ toFun := fun g => ⟨⟨A.1 * g.1, mul_mem_frame A.2 g.2⟩, mem g⟩
            invFun := inv
            left_inv := fun g => Subtype.ext ?_
            right_inv := fun B => Subtype.ext (Subtype.ext ?_)
            continuous_toFun := ((continuous_const.matrix_mul
              continuous_subtype_val).subtype_mk _).subtype_mk _
            continuous_invFun := (continuous_const.matrix_mul (continuous_subtype_val.comp
              continuous_subtype_val)).subtype_mk _ }⟩
  · change A.1ᵀ * (A.1 * g.1) = g.1
    rw [← Matrix.mul_assoc, A.2, Matrix.one_mul]
  · change A.1 * (A.1ᵀ * B.1.1) = B.1.1
    have h := (plane_transition (show planeProjectionMap q k A = planeProjectionMap q k B.1
      from B.2.symm)).2
    rwa [transpose_mul, transpose_transpose] at h

theorem fg_homotopyGroup_plane (q k n : ℕ) (hk : 0 < k) (hq : k + 2 ≤ q) (x : OrientedPlane q k) :
    Group.FG (π_ (n + 1) (OrientedPlane q k) x) := by
  obtain ⟨A, rfl⟩ := Quotient.mk_surjective x
  change Group.FG (π_ (n + 1) (OrientedPlane q k) (planeProjectionMap q k A))
  let p := planeProjectionMap q k
  have hp : IsSerreFibration p := isSerreFibration_planeProjection q k hk
  have : PathConnectedSpace (Frame q k) := frame_pathConnected q k (by omega)
  have : PathConnectedSpace (OrientedPlane q k) :=
    Quotient.mk_surjective.pathConnectedSpace (f := p) p.continuous
  have : PathConnectedSpace (SO k) := pathConnectedSpace_specialOrthogonal k
  obtain ⟨φ⟩ := nonempty_planeFibre q k A
  have fc : PathConnectedSpace (Fibre p A) := φ.surjective.pathConnectedSpace φ.continuous
  have hpath : ∀ B, p B = p A → ∃ γ : Path B A, ∀ t, p (γ t) = p A := by
    intro B hB
    obtain ⟨γ⟩ := fc.joined ⟨B, hB⟩ (fibreBase p A)
    exact ⟨γ.map continuous_subtype_val, fun t => (γ t).2⟩
  have frameOne : Subsingleton (π_ 1 (Frame q k) A) := by
    obtain ⟨m, rfl⟩ : ∃ m, q = m + k := ⟨q - k, by omega⟩
    exact subsingleton_pi_one_frame k m (by omega) A
  have triv : Subsingleton (π_ 1 (OrientedPlane q k) (p A)) := by
    have surj : Surjective (homotopyGroupMap p A 0) := by
      intro b
      induction b using Quotient.inductionOn with
      | h c =>
        let H : C((Fin 0 → unitInterval) × unitInterval, OrientedPlane q k) :=
          c.1.comp ⟨fun z _ => z.2, continuous_pi fun _ => continuous_snd⟩
        obtain ⟨G, G1, G0⟩ := hp 0 (ContinuousMap.const _ A) H fun _ =>
          (c.2 _ ⟨0, Or.inl rfl⟩)
        let t : Fin 0 → unitInterval := fun i => i.elim0
        have fib : p (G (t, 1)) = p A := (G1 _).trans (c.2 _ ⟨0, Or.inr rfl⟩)
        obtain ⟨δ, hδ⟩ := hpath _ fib
        let γ : Path A (G (t, 1)) :=
          { toFun := fun s => G (t, s)
            continuous_toFun := G.continuous.comp (continuous_const.prodMk continuous_id)
            source' := G0 t
            target' := rfl }
        let loop : GenLoop (Fin 1) (Frame q k) A :=
          (genLoopEquivOfUnique (Fin 1)).symm (γ.trans δ)
        refine ⟨⟦loop⟧, ?_⟩
        change (⟦genLoopMap p A loop⟧ : HomotopyGroup (Fin 1) (OrientedPlane q k) (p A)) = ⟦c⟧
        let e := HomotopyGroup.pi1MulEquivFundamentalGroup (X := OrientedPlane q k) (x := p A)
        refine e.injective (congrArg FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.eq.mpr ?_))
        let γc : Path (p A) (p A) := genLoopEquivOfUnique (Fin 1) c
        have m : (genLoopEquivOfUnique (Fin 1) (genLoopMap p A loop) : Path (p A) (p A)) =
            ((γ.map p.continuous).cast rfl fib.symm).trans
              ((δ.map p.continuous).cast fib.symm rfl) := by
          refine Path.ext (funext fun s => ?_)
          change p ((γ.trans δ) s) = _
          rw [Path.trans_apply, Path.trans_apply]
          split_ifs <;> rfl
        have first : (γ.map p.continuous).cast rfl fib.symm = γc := by
          refine Path.ext (funext fun s => ?_)
          change p (G (t, s)) = c.1 fun _ => s
          rw [G1]
          rfl
        have second : (δ.map p.continuous).cast fib.symm rfl = Path.refl (p A) :=
          Path.ext (funext fun s => hδ s)
        change (genLoopEquivOfUnique (Fin 1) (genLoopMap p A loop)).Homotopic γc
        rw [m, first, second]
        exact ⟨(Path.Homotopy.transRefl γc)⟩
    exact surj.subsingleton
  have : Subsingleton (π_ 1 (OrientedPlane q k) (p A)) := triv
  have homB : ∀ j, HFG ℤ (OrientedPlane q k) j := by
    have homF : ∀ j, HFG ℤ (Fibre p A) j := fun j =>
      hfg_of_homotopyRetract (φ : C(SO k, Fibre p A)) (φ.symm : C(Fibre p A, SO k))
        (by
          have : (φ : C(SO k, Fibre p A)).comp (φ.symm : C(Fibre p A, SO k)) =
              ContinuousMap.id _ := ContinuousMap.ext fun B => φ.apply_symm_apply B
          rw [this]) j (hfg_specialOrthogonal k j)
    exact hfg_base hp hpath (hfg_frame q k) homF
  exact fg_homotopyGroup_of_simplyConnected (p A) triv homB n

end Novikov.Serre
