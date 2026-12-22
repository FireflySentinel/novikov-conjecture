module

public import Novikov.HomotopySphere.EvenSurgery.Closing.Planes
public import Novikov.HomotopySphere.EvenSurgery.Plumbing.Bounding
public import Novikov.SerreClass.LoopClass
public import Novikov.SerreClass.BottElement
public import Novikov.SerreClass.Sphere.Grassmann

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Module Novikov.PontryaginDef Novikov.ThomSpace
open Novikov.Serre Novikov.Serre.VectorK
open scoped unitInterval Topology.Homotopy Manifold ContDiff

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (HandleSphere)

def clutchMatrix {N : ℕ} (D : Matrix (Fin N) (Fin N) ℝ) (θ : ℝ) :
    Matrix (Fin (N + N)) (Fin N) ℝ :=
  stack (Real.cos θ ^ 2 • D + Real.sin θ ^ 2 • 1) ((Real.sin θ * Real.cos θ) • (1 - D))

theorem clutchMatrix_orthonormal {N : ℕ} {D : Matrix (Fin N) (Fin N) ℝ} (hD : Dᵀ * D = 1)
    (θ : ℝ) : (clutchMatrix D θ)ᵀ * clutchMatrix D θ = 1 := by
  unfold clutchMatrix
  rw [stack_transpose_mul_stack]
  set c := Real.cos θ with hc
  set s := Real.sin θ with hs
  have one : s ^ 2 + c ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  simp only [transpose_add, transpose_smul, transpose_one, transpose_sub, Matrix.add_mul,
    Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one, hD, smul_smul, smul_sub]
  match_scalars <;> first
    | ring1
    | linear_combination (s ^ 2 + c ^ 2 + 1) * one

def clutchFrame {N : ℕ} (D : Matrix.specialOrthogonalGroup (Fin N) ℝ) (θ : ℝ) : Frame (N + N) N :=
  ⟨clutchMatrix D.1 θ, clutchMatrix_orthonormal
    ((mem_orthogonalGroup_iff' (Fin N) ℝ).mp (mem_specialOrthogonalGroup_iff.mp D.2).1) θ⟩

def clutchPlane {N : ℕ} (D : Matrix.specialOrthogonalGroup (Fin N) ℝ) (θ : ℝ) :
    OrientedPlane (N + N) N :=
  Quotient.mk _ (clutchFrame D θ)

def basePlane (N : ℕ) : OrientedPlane (N + N) N :=
  clutchPlane (1 : Matrix.specialOrthogonalGroup (Fin N) ℝ) 0

theorem clutchPlane_one {N : ℕ} (θ : ℝ) :
    clutchPlane (1 : Matrix.specialOrthogonalGroup (Fin N) ℝ) θ = basePlane N := by
  refine congrArg (Quotient.mk _) (Subtype.ext ?_)
  change clutchMatrix (1 : Matrix (Fin N) (Fin N) ℝ) θ = clutchMatrix 1 0
  unfold clutchMatrix
  rw [sub_self, smul_zero, smul_zero, ← add_smul, ← add_smul, Real.cos_sq_add_sin_sq,
    Real.cos_zero, Real.sin_zero, one_pow, zero_pow two_ne_zero, add_zero]

theorem clutchPlane_zero {N : ℕ} (D : Matrix.specialOrthogonalGroup (Fin N) ℝ) :
    clutchPlane D 0 = basePlane N := by
  refine (Quotient.sound (s := frameSetoid (N + N) N) ?_).symm
  refine ⟨D.1, D.2, ?_⟩
  change clutchMatrix D.1 0 = clutchMatrix (1 : Matrix (Fin N) (Fin N) ℝ) 0 * D.1
  unfold clutchMatrix
  rw [stack_mul]
  simp [Real.cos_zero, Real.sin_zero]

theorem clutchPlane_half {N : ℕ} (D : Matrix.specialOrthogonalGroup (Fin N) ℝ) :
    clutchPlane D (Real.pi / 2) = basePlane N := by
  refine congrArg (Quotient.mk _) (Subtype.ext ?_)
  change clutchMatrix D.1 (Real.pi / 2) = clutchMatrix (1 : Matrix (Fin N) (Fin N) ℝ) 0
  unfold clutchMatrix
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_zero, Real.sin_zero]

theorem continuous_clutchMatrix {X : Type*} [TopologicalSpace X] {N : ℕ}
    {D : X → Matrix (Fin N) (Fin N) ℝ} (hD : Continuous D) {θ : X → ℝ} (hθ : Continuous θ) :
    Continuous fun x => clutchMatrix (D x) (θ x) :=
  continuous_stack ((((Real.continuous_cos.comp hθ).pow 2).smul hD).add
    (((Real.continuous_sin.comp hθ).pow 2).smul continuous_const))
    (((Real.continuous_sin.comp hθ).mul (Real.continuous_cos.comp hθ)).smul
      (continuous_const.sub hD))

theorem continuous_clutchPlane {X : Type*} [TopologicalSpace X] {N : ℕ}
    {D : X → Matrix.specialOrthogonalGroup (Fin N) ℝ} (hD : Continuous D) {θ : X → ℝ}
    (hθ : Continuous θ) : Continuous fun x => clutchPlane (D x) (θ x) :=
  continuous_quotient_mk'.comp
    ((continuous_clutchMatrix (continuous_subtype_val.comp hD) hθ).subtype_mk _)

theorem planeOperator_clutchPlane {N : ℕ} (D : Matrix.specialOrthogonalGroup (Fin N) ℝ)
    (θ : ℝ) : planeOperator true (clutchPlane D θ) =
      clutchMatrix D.1 θ * (clutchMatrix D.1 θ)ᵀ :=
  planeOperator_true _

section Sphere

variable {s : ℕ}

theorem sphereCube_fibre (hs : 0 < s) {x x' : Fin s → I}
    (h : sphereCube s hs x = sphereCube s hs x') :
    x = x' ∨ x ∈ Cube.boundary (Fin s) ∧ x' ∈ Cube.boundary (Fin s) := by
  have interior : ∀ x : Fin s → I, x ∉ Cube.boundary (Fin s) →
      sphereCube s hs x ≠ basePoint s hs := by
    intro x hx h
    obtain ⟨z, rfl⟩ := mem_range_cubeEmbedding hx
    rw [sphereCube_interior] at h
    exact OnePoint.coe_ne_infty _ ((sphereEquiv s hs).injective h)
  by_cases hx : x ∈ Cube.boundary (Fin s)
  · refine Or.inr ⟨hx, by_contra fun hx' => interior x' hx' ?_⟩
    rw [← h]
    exact sphereCube_boundary hs hx
  by_cases hx' : x' ∈ Cube.boundary (Fin s)
  · exact absurd (h.trans (sphereCube_boundary hs hx')) (interior x hx)
  obtain ⟨z, rfl⟩ := mem_range_cubeEmbedding hx
  obtain ⟨z', rfl⟩ := mem_range_cubeEmbedding hx'
  rw [sphereCube_interior, sphereCube_interior] at h
  exact Or.inl (by rw [OnePoint.coe_injective ((sphereEquiv s hs).injective h)])

theorem snoc_mem_boundary {x : Fin s → I} {t : I}
    (h : x ∈ Cube.boundary (Fin s) ∨ t = 0 ∨ t = 1) :
    (Fin.snoc x t : Fin (s + 1) → I) ∈ Cube.boundary (Fin (s + 1)) := by
  rcases h with ⟨i, hi⟩ | ht
  · exact ⟨i.castSucc, by rwa [Fin.snoc_castSucc]⟩
  · exact ⟨Fin.last s, by rwa [Fin.snoc_last]⟩

theorem exists_reducedMap (hs : 0 < s) :
    ∃ κ : C(HandleSphere (s + 1) × I, OnePoint (Fin (s + 1) → ℝ)),
      (∀ x t, κ (sphereCube s hs x, t) = cubeCollapse (s + 1) (Fin.snoc x t)) ∧
      ∀ u t, t = 0 ∨ t = 1 → κ (u, t) = OnePoint.infty := by
  let Q : C((Fin s → I) × I, HandleSphere (s + 1) × I) :=
    (sphereCube s hs).prodMap (ContinuousMap.id I)
  have quot : IsQuotientMap Q := IsQuotientMap.of_surjective_continuous
    ((surjective_sphereCube hs).prodMap surjective_id) Q.continuous
  let g : C((Fin s → I) × I, OnePoint (Fin (s + 1) → ℝ)) :=
    (cubeCollapse (s + 1)).comp ⟨fun p => Fin.snoc p.1 p.2,
      Continuous.finSnoc (A := fun _ => I) continuous_fst continuous_snd⟩
  have factor : FactorsThrough g Q := by
    rintro ⟨x, t⟩ ⟨x', t'⟩ h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
    change t = t' at h2
    subst h2
    rcases sphereCube_fibre hs h1 with rfl | ⟨a, b⟩
    · rfl
    · exact (cubeCollapse_boundary (snoc_mem_boundary (Or.inl a))).trans
        (cubeCollapse_boundary (snoc_mem_boundary (Or.inl b))).symm
  have value (x : Fin s → I) (t : I) : quot.lift g factor (sphereCube s hs x, t) =
      cubeCollapse (s + 1) (Fin.snoc x t) :=
    DFunLike.congr_fun (quot.lift_comp g factor) (x, t)
  refine ⟨quot.lift g factor, value, fun u t ht => ?_⟩
  obtain ⟨x, rfl⟩ := surjective_sphereCube hs u
  rw [value]
  exact cubeCollapse_boundary (snoc_mem_boundary (Or.inr ht))

def clutchLoop {N : ℕ} (hs : 0 < s)
    (D : C(HandleSphere (s + 1), Matrix.specialOrthogonalGroup (Fin N) ℝ))
    (hD : D (basePoint s hs) = 1)
    (q : Ω^ (Fin s) (HandleSphere (s + 1)) (basePoint s hs)) :
    Ω^ (Fin (s + 1)) (OrientedPlane (N + N) N) (basePlane N) :=
  ⟨⟨fun y => clutchPlane (D (q.1 (Fin.init y))) (Real.pi / 2 * (y (Fin.last s) : ℝ)),
    continuous_clutchPlane (D.continuous.comp (q.1.continuous.comp
      (continuous_pi fun i => continuous_apply i.castSucc)))
      (continuous_const.mul (continuous_subtype_val.comp (continuous_apply (Fin.last s))))⟩,
    fun y hy => by
      obtain ⟨i, hi⟩ := hy
      change clutchPlane (D (q.1 (Fin.init y))) (Real.pi / 2 * (y (Fin.last s) : ℝ)) = _
      induction i using Fin.lastCases with
      | last =>
        rcases hi with hi | hi
        · rw [hi, Set.Icc.coe_zero, mul_zero, clutchPlane_zero]
        · rw [hi, Set.Icc.coe_one, mul_one, clutchPlane_half]
      | cast i =>
        rw [q.2 (Fin.init y) ⟨i, hi⟩, hD, clutchPlane_one]⟩

def clutchHom {N : ℕ} (hs : 0 < s)
    (D : C(HandleSphere (s + 1), Matrix.specialOrthogonalGroup (Fin N) ℝ))
    (hD : D (basePoint s hs) = 1) :
    letI : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
    π_ s (HandleSphere (s + 1)) (basePoint s hs) →*
      π_ (s + 1) (OrientedPlane (N + N) N) (basePlane N) :=
  letI : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  MonoidHom.mk' (Quotient.map (clutchLoop hs D hD) fun q q' h => by
    obtain ⟨H⟩ := h
    refine ⟨{
      toFun := fun z => clutchPlane (D (H (z.1, Fin.init z.2)))
        (Real.pi / 2 * (z.2 (Fin.last s) : ℝ))
      continuous_toFun := continuous_clutchPlane (D.continuous.comp (H.continuous.comp
        (continuous_fst.prodMk (continuous_pi fun i =>
          (continuous_apply i.castSucc).comp continuous_snd))))
        (continuous_const.mul (continuous_subtype_val.comp
          ((continuous_apply (Fin.last s)).comp continuous_snd)))
      map_zero_left := fun y => by
        change clutchPlane (D (H (0, Fin.init y))) _ = clutchPlane (D (q.1 (Fin.init y))) _
        rw [H.apply_zero]
      map_one_left := fun y => by
        change clutchPlane (D (H (1, Fin.init y))) _ = clutchPlane (D (q'.1 (Fin.init y))) _
        rw [H.apply_one]
      prop' := fun τ y hy => by
        change clutchPlane (D (H (τ, Fin.init y))) (Real.pi / 2 * (y (Fin.last s) : ℝ)) =
          clutchPlane (D (q.1 (Fin.init y))) (Real.pi / 2 * (y (Fin.last s) : ℝ))
        obtain ⟨i, hi⟩ := hy
        induction i using Fin.lastCases with
        | last =>
          rcases hi with hi | hi
          · rw [hi, Set.Icc.coe_zero, mul_zero, clutchPlane_zero, clutchPlane_zero]
          · rw [hi, Set.Icc.coe_one, mul_one, clutchPlane_half, clutchPlane_half]
        | cast i => rw [H.eq_fst τ (show Fin.init y ∈ Cube.boundary (Fin s) from ⟨i, hi⟩)]
          }⟩) fun x y => by
    induction x, y using Quotient.inductionOn₂ with
    | h p q =>
      let i : Fin s := ⟨0, hs⟩
      have e1 := HomotopyGroup.mul_spec (i := i) (p := p) (q := q)
      have e2 := HomotopyGroup.mul_spec (i := i.castSucc) (p := clutchLoop hs D hD p)
        (q := clutchLoop hs D hD q)
      refine (congrArg (Quotient.map (clutchLoop hs D hD) _) e1).trans (Eq.trans ?_ e2.symm)
      change Quotient.mk _ (clutchLoop hs D hD (GenLoop.transAt i q p)) = Quotient.mk _ _
      refine congrArg (Quotient.mk _) (GenLoop.ext _ _ fun y => ?_)
      change clutchPlane (D ((GenLoop.transAt i q p) (Fin.init y)))
          (Real.pi / 2 * (y (Fin.last s) : ℝ)) =
        (GenLoop.transAt i.castSucc (clutchLoop hs D hD q) (clutchLoop hs D hD p)) y
      have init (v : I) : Fin.init (update y i.castSucc v) = update (Fin.init y) i v :=
        Fin.init_update_castSucc y i v
      have last (v : I) : update y i.castSucc v (Fin.last s) = y (Fin.last s) :=
        update_of_ne (Fin.castSucc_lt_last i).ne' _ _
      change clutchPlane (D (if (Fin.init y i : ℝ) ≤ 1 / 2 then
          q (update (Fin.init y) i (projIcc 0 1 zero_le_one (2 * (Fin.init y i : ℝ))))
          else p (update (Fin.init y) i (projIcc 0 1 zero_le_one (2 * (Fin.init y i : ℝ) - 1)))))
            (Real.pi / 2 * (y (Fin.last s) : ℝ)) =
        if (y i.castSucc : ℝ) ≤ 1 / 2 then
          clutchLoop hs D hD q (update y i.castSucc
            (projIcc 0 1 zero_le_one (2 * (y i.castSucc : ℝ))))
          else clutchLoop hs D hD p (update y i.castSucc
            (projIcc 0 1 zero_le_one (2 * (y i.castSucc : ℝ) - 1)))
      have same : Fin.init y i = y i.castSucc := rfl
      rw [same]
      split_ifs
      · change _ = clutchPlane (D (q (Fin.init (update y i.castSucc _)))) (Real.pi / 2 *
          (update y i.castSucc _ (Fin.last s) : ℝ))
        rw [init, last]
      · change _ = clutchPlane (D (p (Fin.init (update y i.castSucc _)))) (Real.pi / 2 *
          (update y i.castSucc _ (Fin.last s) : ℝ))
        rw [init, last]

end Sphere

end Novikov.HomotopySphere.EvenSurgery.Closing
