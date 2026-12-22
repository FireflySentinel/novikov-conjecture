module

public import Novikov.HomotopySphere.EvenSurgery.Closing.ClutchingBott
public import Novikov.HomotopySphere.EvenSurgery.Closing.ClutchingSmooth
public import Novikov.HomotopySphere.EvenSurgery.Closing.ClutchingFamily

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Novikov.PontryaginDef Novikov.ThomSpace
open Novikov.Serre Novikov.Serre.VectorK
open scoped Manifold ContDiff Topology.Homotopy

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (HandleSphere)

theorem exists_bott_family (j s k : ℕ) (hs : 0 < s) [NeZero s] (hsj : 4 * (j + 1) = s + 1) (hk : s < k)
    (hK : 4 * (j + 1) + 1 < k + 1) :
    ∃ (N0 : ℕ) (_ : 0 < N0)
      (ℓ : Ω^ (Fin (s)) (HandleSphere (s + 1)) (basePoint (s) hs))
      (φ : C(HandleSphere (s + 1), HandleSphere (s + 1)))
      (a' : C(HandleSphere (s + 1), Rotations (k + 1)))
      (ha' : a' (basePoint (s) hs) = 1)
      (C : C(unitInterval × HandleSphere (s + 1), Rotations (k + 1))),
      φ.comp (sphereCube (s) hs) = ℓ.1 ∧
      (show π_ (s) (HandleSphere (s + 1)) (basePoint (s) hs) from
          Quotient.mk _ ℓ) =
        (show π_ (s) (HandleSphere (s + 1)) (basePoint (s) hs) from
          Quotient.mk _ (cubeLoop hs)) ^ N0 ∧
      (∀ c : ∀ i : ℕ, LinearStableCochain (4 * (i + 1)),
        (∀ i, IsLinearStableCocycle (c i)) → (∀ i, LinearNormalizedPontryagin i (c i)) →
        planeClass c (Nat.le_add_left (k + 1) (k + 1))
          ((cubeSphereModel (s)).descLoop (clutchLoop hs a' ha' (cubeLoop hs))) j ≠ 0) ∧
      (∀ u, C (0, u) = a' (φ u)) ∧ (∀ τ, C (τ, basePoint (s) hs) = 1) ∧
      (∀ i l, ContMDiff (𝓡 (s)) 𝓘(ℝ, ℝ) ∞ fun u =>
        (C (1, u) : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ) i l) ∧
      (collapseMap (C.comp ⟨fun u => ((1 : unitInterval), u),
          continuous_const.prodMk continuous_id⟩)).HomotopicRel
        (ContinuousMap.const _ OnePoint.infty)
        {(OnePoint.infty : Ambient (s) (k))} := by
  obtain rfl : s = 4 * j + 3 := by omega
  obtain ⟨N0, hN0, ℓ, φ, hφℓ, hℓ, hnull⟩ :=
    exists_null_twist (s := 4 * j + 3) (k := k) hs hk
  obtain ⟨a, ha, hne⟩ := exists_bott_clutching j (k + 1) hK (by omega)
  let b0 := basePoint (4 * j + 3) hs
  obtain ⟨H, H0, Hb, Hs⟩ :=
    exists_smooth_rotation_homotopy (4 * j + 3) (k + 1) hs a b0 ha
  obtain ⟨ψ, ψs, ⟨Ψ⟩⟩ := exists_smooth_homotopic_sphereMap φ
  have φb : φ b0 = b0 := by
    have x : (0 : Fin (4 * j + 3) → unitInterval) ∈ Cube.boundary (Fin (4 * j + 3)) :=
      ⟨⟨0, hs⟩, Or.inl rfl⟩
    have h := DFunLike.congr_fun hφℓ (0 : Fin (4 * j + 3) → unitInterval)
    change φ (sphereCube (4 * j + 3) hs 0) = ℓ 0 at h
    rw [sphereCube_boundary hs x] at h
    exact h.trans (ℓ.2 0 x)
  let R (z : unitInterval × HandleSphere (4 * j + 3 + 1)) :
      Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ := (H z).1
  have Rc : Continuous R := continuous_subtype_val.comp H.continuous
  have Ro (z) : (R z)ᵀ * R z = 1 :=
    (mem_orthogonalGroup_iff' (Fin (k + 1)) ℝ).mp
      (mem_specialOrthogonalGroup_iff.mp (H z).2).1
  have Rdet (z) : (R z).det = 1 := (mem_specialOrthogonalGroup_iff.mp (H z).2).2
  have R1 (u) : R (0, u) = (a u).1 := congrArg Subtype.val (H0 u)
  have Rb (τ) : R (τ, b0) = 1 := congrArg Subtype.val (Hb τ)
  let C (z : unitInterval × HandleSphere (4 * j + 3 + 1)) :
      Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
    (R (1, Ψ (z.1, b0)))ᵀ * R (1, Ψ z)
  have Cc : Continuous C := by
    have one : Continuous fun z : unitInterval × HandleSphere (4 * j + 3 + 1) =>
        (1 : unitInterval) := continuous_const
    exact (Rc.comp (one.prodMk (Ψ.continuous.comp (continuous_fst.prodMk
      continuous_const)))).matrix_transpose.matrix_mul (Rc.comp (one.prodMk Ψ.continuous))
  have Co (z) : (C z)ᵀ * C z = 1 := by
    have o : R (1, Ψ (z.1, b0)) * (R (1, Ψ (z.1, b0)))ᵀ = 1 := mul_eq_one_comm.mp (Ro _)
    change ((R (1, Ψ (z.1, b0)))ᵀ * R (1, Ψ z))ᵀ *
      ((R (1, Ψ (z.1, b0)))ᵀ * R (1, Ψ z)) = 1
    rw [transpose_mul, transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc (R (1, Ψ (z.1, b0))), o, Matrix.one_mul, Ro]
  have Cdet (z) : (C z).det = 1 := by
    change ((R (1, Ψ (z.1, b0)))ᵀ * R (1, Ψ z)).det = 1
    rw [det_mul, det_transpose, Rdet, Rdet, mul_one]
  have Cb (τ) : C (τ, b0) = 1 := Ro _
  have C0 (u) : C (0, u) = R (1, φ u) := by
    change (R (1, Ψ (0, b0)))ᵀ * R (1, Ψ (0, u)) = _
    rw [Ψ.apply_zero, Ψ.apply_zero, φb, Rb, transpose_one, Matrix.one_mul]
  have Csmooth : ∀ i l, ContMDiff (𝓡 (4 * j + 3)) 𝓘(ℝ, ℝ) ∞ fun u => C (1, u) i l := by
    intro i l
    have e : (fun u => C (1, u) i l) = fun u =>
        ∑ m, R (1, Ψ (1, b0)) m i * R (1, ψ u) m l := by
      funext u
      change ∑ m, R (1, Ψ (1, b0)) m i * R (1, Ψ (1, u)) m l = _
      simp only [Ψ.apply_one]
    rw [e]
    exact contMDiff_finsetSum fun m _ => contMDiff_const.mul ((Hs m l).comp ψs)
  let a' : C(HandleSphere (4 * j + 3 + 1), Rotations (k + 1)) :=
    ⟨fun u => H (1, u), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have ha' : a' b0 = 1 := Hb 1
  let CM : C(unitInterval × HandleSphere (4 * j + 3 + 1), Rotations (k + 1)) :=
    ⟨fun z => ⟨C z, mem_specialOrthogonalGroup_iff.mpr
      ⟨(mem_orthogonalGroup_iff' (Fin (k + 1)) ℝ).mpr (Co z), Cdet z⟩⟩,
      Cc.subtype_mk _⟩
  have CM0 (u) : CM (0, u) = a' (φ u) := Subtype.ext (C0 u)
  refine ⟨N0, hN0, ℓ, φ, a', ha', CM, hφℓ, hℓ, fun c hc hn => ?_, CM0,
    fun τ => Subtype.ext (Cb τ), Csmooth, ?_⟩
  · let Ha : C(unitInterval × (Fin (4 * j + 3) → unitInterval),
        Rotations (k + 1)) :=
      ⟨fun z => H (z.1, sphereCube (4 * j + 3) hs z.2), H.continuous.comp
        (continuous_fst.prodMk ((sphereCube (4 * j + 3) hs).continuous.comp continuous_snd))⟩
    rw [← planeClass_clutch_eq hs c a a' ha ha' (cubeLoop hs) (cubeLoop hs) Ha
      (fun x => H0 _) (fun x => rfl) (fun τ x hx => by
        change H (τ, sphereCube (4 * j + 3) hs x) = 1
        rw [sphereCube_boundary hs hx]
        exact Hb τ)]
    exact hne c hc hn
  · let h : (a'.comp φ).Homotopy (CM.comp ⟨fun u => ((1 : unitInterval), u),
        continuous_const.prodMk continuous_id⟩) :=
      { toContinuousMap := CM
        map_zero_left := CM0
        map_one_left := fun _ => rfl }
    exact (homotopicRel_collapseMap h).symm.trans (hnull a')

end Novikov.HomotopySphere.EvenSurgery.Closing
