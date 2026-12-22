module

public import Novikov.HomotopySphere.EvenSurgery.Closing.BottExtension
public import Novikov.HomotopySphere.EvenSurgery.Closing.ClutchingSmooth
public import Novikov.HomotopySphere.EvenSurgery.SphereProductHomology
public import Novikov.SerreClass.Sphere.Grassmann
public import Novikov.WallSurgery.Immersion.Connectivity

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix unitInterval
open OAI.Topology.SingularHomology
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery

open SmoothCobordism (HandleSphere)
open Closing
open _root_.Novikov.Serre (SO UnitSphere lastColumn sphereCoord sphereCoord_lastColumn
  sphereCoord_injective exists_rotationLift blockInclusion blockMatrix blockMatrix_submatrix
  submatrix_mem pathConnectedSpace_specialOrthogonal)

theorem exists_lastColumn_eq {m : ℕ} (hm : 0 < m) (w : UnitSphere m) :
    ∃ Q : SO (m + 1), lastColumn m Q = w := by
  have := _root_.Novikov.Serre.pathConnectedSpace_sphere hm
  obtain ⟨γ⟩ := PathConnectedSpace.joined (lastColumn m 1) w
  let H : C((Fin 0 → I) × I, UnitSphere m) := ⟨fun z => γ z.2, γ.continuous.comp continuous_snd⟩
  obtain ⟨P, -, hP⟩ := exists_rotationLift H
  refine ⟨P (0, 1), sphereCoord_injective ?_⟩
  have h := hP (0, 1)
  change (P (0, 1) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ sphereCoord (γ 0) =
    sphereCoord (γ 1) at h
  rw [γ.source, γ.target, sphereCoord_lastColumn] at h
  change _ *ᵥ ((1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *ᵥ _) = _ at h
  rwa [one_mulVec] at h

theorem exists_blockInclusion_homotopic {k m : ℕ} (θ : C(HandleSphere (k + 1), SO (m + 1)))
    (h : ((lastColumn m).comp θ).Nullhomotopic) (hm : 0 < m) :
    ∃ β : C(HandleSphere (k + 1), SO m), θ.Homotopic ((blockInclusion m).comp β) := by
  have := _root_.Novikov.Serre.pathConnectedSpace_sphere hm
  set p : UnitSphere m := lastColumn m 1 with hp
  obtain ⟨c, hc⟩ := h
  obtain ⟨F⟩ : ((lastColumn m).comp θ).Homotopic (ContinuousMap.const _ p) := by
    obtain ⟨γ⟩ := PathConnectedSpace.joined c p
    exact hc.trans ⟨{ toFun := fun q => γ q.1, continuous_toFun := γ.continuous.comp continuous_fst,
                      map_zero_left := fun _ => γ.source, map_one_left := fun _ => γ.target }⟩
  let D := closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1
  have mem (t : I) (s : HandleSphere (k + 1)) :
      (1 - (t : ℝ)) • (s : EuclideanSpace ℝ (Fin (k + 1))) ∈ D := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 t.2.2),
      mem_sphere_zero_iff_norm.1 s.2, mul_one]
    exact sub_le_self _ t.2.1
  let Φ : C(I × HandleSphere (k + 1), D) := ⟨fun q => ⟨_, mem q.1 q.2⟩,
    ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have Φs : Surjective Φ := by
    rintro ⟨v, hv⟩
    have hn : ‖v‖ ≤ 1 := mem_closedBall_zero_iff.1 hv
    let t : I := ⟨1 - ‖v‖, sub_nonneg.2 hn, sub_le_self _ (norm_nonneg v)⟩
    by_cases h0 : v = 0
    · refine ⟨(t, ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.2 (by simp)⟩),
        Subtype.ext ?_⟩
      change (1 - (1 - ‖v‖)) • _ = v
      rw [h0, norm_zero, sub_zero, sub_self, zero_smul]
    · refine ⟨(t, ⟨‖v‖⁻¹ • v,
        mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) h0)⟩), Subtype.ext ?_⟩
      change (1 - (1 - ‖v‖)) • ‖v‖⁻¹ • v = v
      rw [sub_sub_cancel, smul_inv_smul₀ (norm_ne_zero_iff.2 h0)]
  have Φq : IsQuotientMap Φ := Φ.continuous.isClosedMap.isQuotientMap Φ.continuous Φs
  have fac : FactorsThrough F.toContinuousMap Φ := by
    rintro ⟨t, s⟩ ⟨t', s'⟩ e
    have e' : (1 - (t : ℝ)) • (s : EuclideanSpace ℝ (Fin (k + 1))) =
        (1 - (t' : ℝ)) • (s' : EuclideanSpace ℝ (Fin (k + 1))) := congrArg Subtype.val e
    have ht : t = t' := by
      have := congrArg norm e'
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 t.2.2),
        Real.norm_of_nonneg (sub_nonneg.2 t'.2.2), mem_sphere_zero_iff_norm.1 s.2,
        mem_sphere_zero_iff_norm.1 s'.2, mul_one, mul_one] at this
      exact Subtype.ext (by linarith)
    subst ht
    by_cases h1 : t = 1
    · subst h1
      change F (1, s) = F (1, s')
      rw [F.apply_one, F.apply_one]
      rfl
    · have : (1 - (t : ℝ)) ≠ 0 := fun h => h1 (Subtype.ext (sub_eq_zero.1 h).symm)
      rw [show s = s' from Subtype.ext (smul_right_injective _ this e')]
  let G : C(D, UnitSphere m) := Φq.lift F.toContinuousMap fac
  have hG (t s) : G (Φ (t, s)) = F (t, s) :=
    DFunLike.congr_fun (Φq.lift_comp F.toContinuousMap fac) (t, s)
  let v (x : Fin (k + 1) → I) : EuclideanSpace ℝ (Fin (k + 1)) :=
    WithLp.toLp 2 fun i => 2 * (x i : ℝ) - 1
  have vc : Continuous v := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
    (continuous_const.mul (continuous_subtype_val.comp (continuous_apply i))).sub
      continuous_const)
  have ρmem (z : (Fin (k + 1) → I) × I) :
      (1 - (z.2 : ℝ)) • (max 1 ‖v z.1‖)⁻¹ • v z.1 ∈ D := by
    have h1 : (0 : ℝ) < max 1 ‖v z.1‖ := lt_max_of_lt_left one_pos
    rw [mem_closedBall_zero_iff, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 z.2.2.2),
      norm_inv, Real.norm_of_nonneg h1.le]
    refine (mul_le_mul (sub_le_self _ z.2.2.1) (b := 1) ?_
      (mul_nonneg (inv_nonneg.2 h1.le) (norm_nonneg _)) zero_le_one).trans_eq (one_mul 1)
    rw [inv_mul_le_one₀ h1]
    exact le_max_right _ _
  have ρc : Continuous fun z : (Fin (k + 1) → I) × I =>
      (1 - (z.2 : ℝ)) • (max 1 ‖v z.1‖)⁻¹ • v z.1 :=
    (continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
      (((continuous_const.max (vc.comp continuous_fst).norm).inv₀ fun _ =>
        (lt_max_of_lt_left one_pos).ne').smul (vc.comp continuous_fst))
  let H : C((Fin (k + 1) → I) × I, UnitSphere m) :=
    ⟨fun z => G ⟨_, ρmem z⟩, G.continuous.comp (ρc.subtype_mk _)⟩
  obtain ⟨P, P0, hP⟩ := exists_rotationLift H
  have coord (s : HandleSphere (k + 1)) (i : Fin (k + 1)) :
      ((s : EuclideanSpace ℝ (Fin (k + 1))) i + 1) / 2 ∈ I := by
    have h := PiLp.norm_apply_le (s : EuclideanSpace ℝ (Fin (k + 1))) i
    rw [mem_sphere_zero_iff_norm.1 s.2, Real.norm_eq_abs, abs_le] at h
    constructor <;> linarith [h.1, h.2]
  let e : C(HandleSphere (k + 1), Fin (k + 1) → I) :=
    ⟨fun s i => ⟨_, coord s i⟩, continuous_pi fun i => Continuous.subtype_mk
      ((((PiLp.continuous_apply 2 _ i).comp continuous_subtype_val).add continuous_const).div_const
        2) _⟩
  have ve (s) : v (e s) = s.1 := by
    refine PiLp.ext fun i => ?_
    change 2 * ((s.1 i + 1) / 2) - 1 = s.1 i
    ring
  have He (s) (t : I) : H (e s, t) = F (t, s) := by
    rw [← hG]
    refine congrArg G (Subtype.ext ?_)
    change (1 - (t : ℝ)) • (max 1 ‖v (e s)‖)⁻¹ • v (e s) = (1 - (t : ℝ)) • s.1
    rw [ve, mem_sphere_zero_iff_norm.1 s.2, max_self, inv_one, one_smul]
  let T : C(I × HandleSphere (k + 1), SO (m + 1)) := ⟨fun q => P (e q.2, q.1) * θ q.2,
    (P.continuous.comp ((e.continuous.comp continuous_snd).prodMk continuous_fst)).mul
      (θ.continuous.comp continuous_snd)⟩
  have col (s) : lastColumn m (T (1, s)) = lastColumn m 1 := by
    refine sphereCoord_injective ?_
    have h := hP (e s, 1)
    rw [He, He, F.apply_zero, F.apply_one] at h
    change sphereCoord (lastColumn m (P (e s, 1) * θ s)) = sphereCoord p
    refine Eq.trans ?_ h
    rw [sphereCoord_lastColumn]
    change ((P (e s, 1) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) *
      (θ s : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)) *ᵥ Pi.single (Fin.last m) 1 = _
    rw [← mulVec_mulVec]
    rfl
  let β : C(HandleSphere (k + 1), SO m) := ⟨fun s => ⟨_, submatrix_mem (col s)⟩,
    ((continuous_subtype_val.comp (T.continuous.comp
      (continuous_const.prodMk continuous_id))).matrix_submatrix _ _).subtype_mk _⟩
  refine ⟨β, ⟨{ toContinuousMap := T, map_zero_left := fun s => ?_,
                map_one_left := fun s => Subtype.ext ?_ }⟩⟩
  · change P (e s, 0) * θ s = θ s
    rw [P0, one_mul]
  · exact (blockMatrix_submatrix (col s)).symm

theorem nullhomotopic_lastColumn {k m : ℕ} (hk : 0 < k) (heven : Even k) (hkm : k ≤ m)
    (θ : C(HandleSphere (k + 1), SO (m + 1))) : ((lastColumn m).comp θ).Nullhomotopic := by
  rcases hkm.lt_or_eq with h | rfl
  · exact _root_.Novikov.WallSurgery.nullhomotopic_of_lt h _
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := by
    obtain ⟨r, hr⟩ := heven
    exact ⟨k - 2, by omega⟩
  have hn : Even n := by
    obtain ⟨r, hr⟩ := heven
    exact ⟨r - 1, by omega⟩
  set f : C(HandleSphere (n + 3), HandleSphere (n + 3)) := (lastColumn (n + 2)).comp θ with hf
  set p : UnitSphere (n + 2) := lastColumn (n + 2) 1 with hp
  obtain ⟨g, hg⟩ := exists_lastColumn_eq (m := n + 2) (by omega)
    ⟨-p.1, mem_sphere_zero_iff_norm.2 (by rw [norm_neg, mem_sphere_zero_iff_norm.1 p.2])⟩
  have gv : (g : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) *ᵥ Pi.single (Fin.last (n + 2)) 1 =
      -Pi.single (Fin.last (n + 2)) 1 := by
    have h := congrArg sphereCoord hg
    rw [sphereCoord_lastColumn] at h
    refine h.trans (funext fun i => ?_)
    have h1 := congrFun (show sphereCoord p = Pi.single (Fin.last (n + 2)) 1 by
      rw [hp, sphereCoord_lastColumn]
      exact one_mulVec _) i
    exact congrArg Neg.neg h1
  let θg : C(HandleSphere (n + 3), SO (n + 3)) :=
    ⟨fun u => θ u * g, θ.continuous.mul continuous_const⟩
  have hθ : θ.Homotopic θg := by
    have := pathConnectedSpace_specialOrthogonal (n + 3)
    obtain ⟨γ⟩ := PathConnectedSpace.joined (1 : SO (n + 3)) g
    exact ⟨{ toFun := fun q => θ q.2 * γ q.1
             continuous_toFun := (θ.continuous.comp continuous_snd).mul
               (γ.continuous.comp continuous_fst)
             map_zero_left := fun u => by simp
             map_one_left := fun u => by simp [θg] }⟩
  have hneg : (lastColumn (n + 2)).comp θg = (sphereNeg (n + 3)).comp f := by
    refine ContinuousMap.ext fun u => Subtype.ext (PiLp.ext fun i => ?_)
    have h : sphereCoord (lastColumn (n + 2) (θ u * g)) = -sphereCoord (lastColumn (n + 2) (θ u)) := by
      rw [sphereCoord_lastColumn, sphereCoord_lastColumn]
      change ((θ u : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ) *
        (g : Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ)) *ᵥ Pi.single (Fin.last (n + 2)) 1 = _
      rw [← mulVec_mulVec, gv, mulVec_neg]
    exact congrFun h i
  have zero (x : Homology ℤ (HandleSphere (n + 3)) (n + 2)) : Homology.map ℤ f (n + 2) x = 0 := by
    have h : Homology.map ℤ f (n + 2) x = -Homology.map ℤ f (n + 2) x := by
      conv_lhs => rw [Homology.map_eq_of_homotopic ℤ (show f.Homotopic ((sphereNeg (n + 3)).comp f)
        from hneg ▸ (ContinuousMap.Homotopic.refl (lastColumn (n + 2))).comp hθ)]
      rw [Homology.map_comp, LinearMap.comp_apply, homology_map_sphereNeg_of_even n hn]
    obtain ⟨d, -⟩ := exists_sphere_generator n
    refine d.injective ?_
    have h' := congrArg d h
    rw [map_neg] at h'
    rw [map_zero]
    omega
  refine ⟨p, homotopic_of_homology_map_eq n f (ContinuousMap.const _ p) fun x => ?_⟩
  rw [zero, homology_map_const_eq_zero]

theorem exists_rotation_reduction_base {k : ℕ} (E : Matrix (Fin k) (Fin k) ℝ) (hE : Eᵀ * E = 1)
    (θ : C(HandleSphere (k + 1), SO k)) :
    ∃ α : C(HandleSphere (k + 1), SO k), θ.Homotopic ((rotationExtensionMap E hE).comp α) := by
  have hE' : E * Eᵀ = 1 := mul_eq_one_comm_of_equiv (Equiv.refl (Fin k)) |>.1 hE
  have mem (s : HandleSphere (k + 1)) :
      Eᵀ * (θ s : Matrix (Fin k) (Fin k) ℝ) * E ∈ specialOrthogonalGroup (Fin k) ℝ := by
    obtain ⟨ho, hd⟩ := mem_specialOrthogonalGroup_iff.mp (θ s).2
    have ho' := (mem_orthogonalGroup_iff' (Fin k) ℝ).mp ho
    refine mem_specialOrthogonalGroup_iff.mpr ⟨(mem_orthogonalGroup_iff' _ ℝ).mpr ?_, ?_⟩
    · change (Eᵀ * (θ s).1 * E)ᵀ * (Eᵀ * (θ s).1 * E) = 1
      rw [transpose_mul, transpose_mul, transpose_transpose]
      calc Eᵀ * ((θ s).1ᵀ * E) * (Eᵀ * (θ s).1 * E)
          = Eᵀ * ((θ s).1ᵀ * (E * Eᵀ) * (θ s).1) * E := by simp only [Matrix.mul_assoc]
        _ = 1 := by
          rw [hE', Matrix.mul_one]
          rw [ho', Matrix.mul_one, hE]
    · change (Eᵀ * (θ s).1 * E).det = 1
      rw [det_mul_right_comm, hE, Matrix.one_mul, hd]
  refine ⟨⟨fun s => ⟨_, mem s⟩, Continuous.subtype_mk
    ((continuous_const.matrix_mul (continuous_subtype_val.comp θ.continuous)).matrix_mul
      continuous_const) _⟩, ?_⟩
  have : (rotationExtensionMap E hE).comp ⟨fun s => ⟨_, mem s⟩, Continuous.subtype_mk
      ((continuous_const.matrix_mul (continuous_subtype_val.comp θ.continuous)).matrix_mul
        continuous_const) _⟩ = θ := by
    refine ContinuousMap.ext fun s => Subtype.ext ?_
    change E * (Eᵀ * (θ s).1 * E) * Eᵀ + (1 - E * Eᵀ) = (θ s).1
    calc E * (Eᵀ * (θ s).1 * E) * Eᵀ + (1 - E * Eᵀ)
        = (E * Eᵀ) * (θ s).1 * (E * Eᵀ) + (1 - E * Eᵀ) := by simp only [Matrix.mul_assoc]
      _ = (θ s).1 := by
        rw [hE', sub_self, add_zero]
        rw [Matrix.one_mul, Matrix.mul_one]
  rw [this]

theorem exists_rotation_reduction {k : ℕ} (hk : 0 < k) (heven : Even k) (d : ℕ)
    (E : Matrix (Fin (k + d)) (Fin k) ℝ) (hE : Eᵀ * E = 1)
    (θ : C(HandleSphere (k + 1), SO (k + d))) :
    ∃ α : C(HandleSphere (k + 1), SO k),
      θ.Homotopic ((rotationExtensionMap E hE).comp α) := by
  induction d with
  | zero => exact exists_rotation_reduction_base E hE θ
  | succ d ih =>
    have hm : 0 < k + d := by omega
    obtain ⟨w, hw, w0⟩ : ∃ w : EuclideanSpace ℝ (Fin (k + d + 1)), ‖w‖ = 1 ∧
        Eᵀ *ᵥ (fun i => w i) = 0 := by
      let L : (Fin (k + d + 1) → ℝ) →ₗ[ℝ] (Fin k → ℝ) := Matrix.mulVecLin Eᵀ
      obtain ⟨x, hx, x0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (LinearMap.ker_ne_bot_of_finrank_lt (f := L) (by
          rw [Module.finrank_fin_fun, Module.finrank_fin_fun]
          omega))
      have x1 : WithLp.toLp 2 x ≠ 0 := fun h => x0 (congrArg WithLp.ofLp h)
      refine ⟨‖WithLp.toLp 2 x‖⁻¹ • WithLp.toLp 2 x, norm_smul_inv_norm (𝕜 := ℝ) x1, ?_⟩
      change Eᵀ *ᵥ (‖WithLp.toLp 2 x‖⁻¹ • x) = 0
      rw [mulVec_smul, show Eᵀ *ᵥ x = 0 from hx, smul_zero]
    obtain ⟨Q, hQ⟩ := exists_lastColumn_eq hm ⟨w, mem_sphere_zero_iff_norm.2 hw⟩
    have Qv : (Q : Matrix (Fin (k + d + 1)) (Fin (k + d + 1)) ℝ) *ᵥ
        Pi.single (Fin.last (k + d)) 1 = fun i => w i := by
      have h := congrArg sphereCoord hQ
      rwa [sphereCoord_lastColumn] at h
    have QQ : (Q : Matrix (Fin (k + d + 1)) (Fin (k + d + 1)) ℝ)ᵀ * Q.1 = 1 :=
      (mem_orthogonalGroup_iff' _ ℝ).mp (mem_specialOrthogonalGroup_iff.mp Q.2).1
    have QQ' : (Q : Matrix (Fin (k + d + 1)) (Fin (k + d + 1)) ℝ) * Q.1ᵀ = 1 :=
      (mem_orthogonalGroup_iff _ ℝ).mp (mem_specialOrthogonalGroup_iff.mp Q.2).1
    let E' : Matrix (Fin (k + d + 1)) (Fin k) ℝ := Q.1ᵀ * E
    have last (j : Fin k) : E' (Fin.last (k + d)) j = 0 := by
      have h : (Eᵀ *ᵥ ((Q : Matrix (Fin (k + d + 1)) (Fin (k + d + 1)) ℝ) *ᵥ
          Pi.single (Fin.last (k + d)) 1)) j = 0 :=
        (congrFun (congrArg (Eᵀ *ᵥ ·) Qv) j).trans (congrFun w0 j)
      simp only [mulVec, dotProduct, transpose_apply] at h
      rw [← h]
      change ∑ i, (Q.1ᵀ) (Fin.last (k + d)) i * E i j = _
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [transpose_apply, mul_comm]
      refine congrArg (E i j * ·) ?_
      simp [Pi.single_apply]
    let E₁ : Matrix (Fin (k + d)) (Fin k) ℝ := E'.submatrix Fin.castSucc id
    have hE' : E'ᵀ * E' = 1 := by
      change (Q.1ᵀ * E)ᵀ * (Q.1ᵀ * E) = 1
      rw [transpose_mul, transpose_transpose, Matrix.mul_assoc, ← Matrix.mul_assoc Q.1, QQ',
        Matrix.one_mul, hE]
    have hE₁ : E₁ᵀ * E₁ = 1 := by
      rw [← hE']
      ext a b
      simp only [mul_apply, transpose_apply]
      rw [Fin.sum_univ_castSucc (fun i => E' i a * E' i b), last, zero_mul, add_zero]
      rfl
    let θ' : C(HandleSphere (k + 1), SO (k + d + 1)) :=
      ⟨fun z => 1 * Q⁻¹ * θ z * (Q * 1⁻¹),
        (continuous_const.mul θ.continuous).mul continuous_const⟩
    obtain ⟨β, hβ⟩ := exists_blockInclusion_homotopic θ'
      (nullhomotopic_lastColumn hk heven (Nat.le_add_right k d) θ') hm
    obtain ⟨α, hα⟩ := ih E₁ hE₁ β
    refine ⟨α, ?_⟩
    have block (g : SO k) : blockInclusion (k + d) (rotationExtensionMap E₁ hE₁ g) =
        rotationExtensionMap E' hE' g := by
      refine Subtype.ext ?_
      change blockMatrix (E₁ * g.1 * E₁ᵀ + (1 - E₁ * E₁ᵀ)) = E' * g.1 * E'ᵀ + (1 - E' * E'ᵀ)
      have row (M : Matrix (Fin k) (Fin (k + d + 1)) ℝ) (j) :
          (E' * M) (Fin.last (k + d)) j = 0 := by
        rw [mul_apply]
        exact Finset.sum_eq_zero fun a _ => by rw [last, zero_mul]
      have column (M : Matrix (Fin (k + d + 1)) (Fin k) ℝ) (i) :
          (M * E'ᵀ) i (Fin.last (k + d)) = 0 := by
        rw [mul_apply]
        exact Finset.sum_eq_zero fun a _ => by rw [transpose_apply, last, mul_zero]
      ext i j
      induction i using Fin.lastCases with
      | last =>
        have r : (E' * g.1 * E'ᵀ) (Fin.last (k + d)) j = 0 := by
          rw [Matrix.mul_assoc]
          exact row _ _
        rw [Matrix.add_apply, Matrix.sub_apply, r, row, zero_add, sub_zero]
        induction j using Fin.lastCases with
        | last => rw [_root_.Novikov.Serre.blockMatrix_last_last, one_apply_eq]
        | cast j =>
          rw [_root_.Novikov.Serre.blockMatrix_last_castSucc,
            one_apply_ne (Fin.castSucc_lt_last j).ne']
      | cast i =>
        induction j using Fin.lastCases with
        | last =>
          rw [_root_.Novikov.Serre.blockMatrix_castSucc_last, Matrix.add_apply, Matrix.sub_apply,
            column (E' * g.1), column E',
            one_apply_ne (Fin.castSucc_lt_last i).ne, sub_zero, add_zero]
        | cast j =>
          rw [_root_.Novikov.Serre.blockMatrix_castSucc_castSucc]
          have one : (1 : Matrix (Fin (k + d + 1)) (Fin (k + d + 1)) ℝ) i.castSucc j.castSucc =
              (1 : Matrix (Fin (k + d)) (Fin (k + d)) ℝ) i j := by
            simp [one_apply, Fin.castSucc_inj]
          rw [Matrix.add_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.sub_apply, one]
          rfl
    have h₁ : θ'.Homotopic ((rotationExtensionMap E' hE').comp α) := by
      refine hβ.trans ?_
      have h := (ContinuousMap.Homotopic.refl (blockInclusion (k + d))).comp hα
      exact (ContinuousMap.ext (f := (rotationExtensionMap E' hE').comp α)
        (g := (blockInclusion (k + d)).comp ((rotationExtensionMap E₁ hE₁).comp α))
        fun s => (block (α s)).symm) ▸ h
    have h₂ := (ContinuousMap.Homotopic.refl
      (⟨fun g : SO (k + d + 1) => Q * g * Q⁻¹,
        (continuous_const.mul continuous_id).mul continuous_const⟩ :
          C(SO (k + d + 1), SO (k + d + 1)))).comp h₁
    have e₁ : (⟨fun g : SO (k + d + 1) => Q * g * Q⁻¹,
        (continuous_const.mul continuous_id).mul continuous_const⟩ :
          C(SO (k + d + 1), SO (k + d + 1))).comp θ' = θ := by
      refine ContinuousMap.ext fun z => ?_
      change Q * (1 * Q⁻¹ * θ z * (Q * 1⁻¹)) * Q⁻¹ = θ z
      group
    have e₂ : (⟨fun g : SO (k + d + 1) => Q * g * Q⁻¹,
        (continuous_const.mul continuous_id).mul continuous_const⟩ :
          C(SO (k + d + 1), SO (k + d + 1))).comp ((rotationExtensionMap E' hE').comp α) =
        (rotationExtensionMap E hE).comp α := by
      refine ContinuousMap.ext fun z => Subtype.ext ?_
      change Q.1 * (E' * (α z).1 * E'ᵀ + (1 - E' * E'ᵀ)) * Q.1ᵀ =
        E * (α z).1 * Eᵀ + (1 - E * Eᵀ)
      have qe : Q.1 * E' = E := by
        change Q.1 * (Q.1ᵀ * E) = E
        rw [← Matrix.mul_assoc, QQ', Matrix.one_mul]
      have eq' : E'ᵀ * Q.1ᵀ = Eᵀ := by rw [← transpose_mul, qe]
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, QQ']
      simp only [← Matrix.mul_assoc]
      rw [qe]
      simp only [Matrix.mul_assoc]
      rw [eq']
    rwa [e₁, e₂] at h₂

theorem exists_rotation_destabilization {k N : ℕ} (hk : 0 < k) (heven : Even k)
    (E : Matrix (Fin N) (Fin k) ℝ) (hE : Eᵀ * E = 1)
    (θ : C(HandleSphere (k + 1), Matrix.specialOrthogonalGroup (Fin N) ℝ)) :
    ∃ α : C(HandleSphere (k + 1), Matrix.specialOrthogonalGroup (Fin k) ℝ),
      (∀ i j, ContMDiff (𝓡 k) 𝓘(ℝ, ℝ) ∞ fun u =>
        (α u : Matrix (Fin k) (Fin k) ℝ) i j) ∧
      θ.Homotopic ((rotationExtensionMap E hE).comp α) := by
  have hkN : k ≤ N := by
    have h := (rank_mul_le_right Eᵀ E).trans (rank_le_card_height E)
    rwa [hE, rank_one, Fintype.card_fin, Fintype.card_fin] at h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkN
  obtain ⟨α, hα⟩ := exists_rotation_reduction hk heven d E hE θ
  let b : HandleSphere (k + 1) :=
    ⟨EuclideanSpace.single 0 1, mem_sphere_zero_iff_norm.2 (by simp)⟩
  let a : C(HandleSphere (k + 1), SO k) :=
    ⟨fun u => (α b)⁻¹ * α u, continuous_const.mul α.continuous⟩
  obtain ⟨H, H0, -, Hs⟩ := exists_smooth_rotation_homotopy k k hk a b (inv_mul_cancel (α b))
  let α' : C(HandleSphere (k + 1), SO k) :=
    ⟨fun u => α b * H (1, u), continuous_const.mul
      (H.continuous.comp (continuous_const.prodMk continuous_id))⟩
  have h : α.Homotopic α' := by
    refine ⟨{ toFun := fun q => α b * H q
              continuous_toFun := continuous_const.mul H.continuous
              map_zero_left := fun u => ?_
              map_one_left := fun _ => rfl }⟩
    rw [H0]
    exact mul_inv_cancel_left (α b) (α u)
  refine ⟨α', fun i j => ?_, hα.trans ((ContinuousMap.Homotopic.refl _).comp h)⟩
  change ContMDiff (𝓡 k) 𝓘(ℝ, ℝ) ∞ fun u => ∑ l, (α b).1 i l * (H (1, u)).1 l j
  exact contMDiff_finsetSum fun l _ => (contDiff_const.mul contDiff_id).contMDiff.comp (Hs l j)

end Novikov.HomotopySphere.EvenSurgery
