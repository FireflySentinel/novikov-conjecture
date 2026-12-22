module

public import Novikov.WallSurgery.Immersion.Connectivity
public import Mathlib.Analysis.SpecialFunctions.Bernstein

@[expose] public section

noncomputable section

open Set Function Metric Module Topology Novikov.Serre Novikov.WallSurgery.Smale
open scoped ContDiff unitInterval

namespace Novikov.WallSurgery

variable {k q n : ℕ}

theorem exists_sphereData {Z : Type*} [TopologicalSpace Z] (g : Z → Sphere k → 𝔼 n)
    (ψ : Z → Sphere k → 𝔼 q →L[ℝ] 𝔼 n) (hkq : k < q)
    (hψ : Continuous fun w : Z × Sphere k => ψ w.1 w.2) (hi : ∀ z x, Injective (ψ z x))
    (hg : SmoothFamily (fun z => radial (g z)) ({0}ᶜ : Set (𝔼 k)))
    (hg' : SmoothFamily (fun z => radial fun x => ψ z x (coordinateInclusion k q x))
      ({0}ᶜ : Set (𝔼 k)))
    (hd : ∀ z (x : Sphere k) (w : 𝔼 k), inner ℝ (x : 𝔼 k) w = (0 : ℝ) →
      fderiv ℝ (radial (g z)) x w = ψ z x (coordinateInclusion k q w)) :
    ∃ Y : C(Z, TransversalSphere k q n), ∀ z, (Y z).1.1.g = g z ∧ ∀ x, (Y z).1.2.1 x = ψ z x := by
  have h1 : ∀ x : Sphere k, inner ℝ (x : 𝔼 k) x = (1 : ℝ) := fun x => by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 x.2, one_pow]
  have hproj : ∀ (x : Sphere k) (v : 𝔼 k),
      inner ℝ (x : 𝔼 k) (v - inner ℝ (x : 𝔼 k) v • (x : 𝔼 k)) = (0 : ℝ) := fun x v => by
    rw [inner_sub_right, real_inner_smul_right, h1, mul_one, sub_self]
  have hsmooth : ∀ z (x : Sphere k), ContDiffAt ℝ ∞ (radial (g z)) x ∧
      ContDiffAt ℝ ∞ (radial fun x => ψ z x (coordinateInclusion k q x)) x := fun z x =>
    ⟨hg.contDiffAt z x (Sphere.ne_zero x), hg'.contDiffAt z x (Sphere.ne_zero x)⟩
  have hrad : ∀ z (x : Sphere k), fderiv ℝ (radial (g z)) x x = 0 := by
    intro z x
    have hx := Sphere.ne_zero x
    have h2 : (radial (g z)) =ᶠ[𝓝 (x : 𝔼 k)] fun y => radial (g z) (retraction y) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
      exact (radial_retraction (g z) hy).symm
    rw [h2.fderiv_eq]
    have h3 : DifferentiableAt ℝ (radial (g z)) (retraction (x : 𝔼 k)) := by
      rw [retraction_of_mem x.2]
      exact (hsmooth z x).1.differentiableAt (by simp)
    change fderiv ℝ (radial (g z) ∘ retraction) x x = 0
    rw [fderiv_comp _ h3 ((contDiffAt_retraction hx).differentiableAt (by simp)),
      ContinuousLinearMap.comp_apply, fderiv_retraction x.2, h1, one_smul, sub_self, map_zero]
  have htan : ∀ z (x : Sphere k) (v : 𝔼 k), fderiv ℝ (radial (g z)) x v =
      ψ z x (coordinateInclusion k q (v - inner ℝ (x : 𝔼 k) v • (x : 𝔼 k))) := by
    intro z x v
    rw [← hd z x _ (hproj x v), map_sub, map_smul, hrad, smul_zero, sub_zero]
  let b : Z → BoundaryData k n := fun z =>
    { g := g z
      g' := fun x => ψ z x (coordinateInclusion k q x)
      contDiffOn_g := fun x hx => (hg.contDiffAt z x hx).contDiffWithinAt
      contDiffOn_g' := fun x hx => (hg'.contDiffAt z x hx).contDiffWithinAt
      immersion := fun x v hv => by
        refine ⟨inner ℝ (x : 𝔼 k) v, ?_⟩
        rw [htan] at hv
        have h2 := hi z x (hv.trans (map_zero _).symm)
        exact sub_eq_zero.1 (coordinateInclusion_injective hkq (h2.trans (map_zero _).symm))
      transversal := fun x => by
        rintro ⟨v, hv⟩
        rw [htan] at hv
        have h2 := coordinateInclusion_injective hkq (hi z x hv)
        have h3 := congrArg (fun u => inner ℝ (x : 𝔼 k) u) h2
        simp only [hproj, h1] at h3
        exact zero_ne_one h3 }
  have hbd : ∀ z (x : Sphere k), boundaryDerivative (b z) x = ψ z x ∘L coordinateInclusion k q := by
    intro z x
    ext1 v
    rw [boundaryDerivative_apply]
    change fderiv ℝ (radial (g z)) x (v - inner ℝ (x : 𝔼 k) v • (x : 𝔼 k)) +
      inner ℝ (x : 𝔼 k) v • ψ z x (coordinateInclusion k q x) =
      ψ z x (coordinateInclusion k q v)
    rw [hd z x _ (hproj x v), map_sub, map_sub, map_smul, map_smul, sub_add_cancel]
  have hbc : Continuous b := by
    refine BoundaryData.continuous_of_jets (b := b) (fun m => ?_) fun m => ?_
    · exact (hg.continuousOn m).comp_continuous (f := fun w : Z × Sphere k => (w.1, (w.2 : 𝔼 k)))
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        fun w => ⟨mem_univ _, Sphere.ne_zero w.2⟩
    · exact (hg'.continuousOn m).comp_continuous (f := fun w : Z × Sphere k => (w.1, (w.2 : 𝔼 k)))
        (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
        fun w => ⟨mem_univ _, Sphere.ne_zero w.2⟩
  have hfc : Continuous fun z => (⟨⟨ψ z, hψ.comp (Continuous.prodMk_right z)⟩, hi z⟩ :
      QFrameSphere k q n) :=
    (ContinuousMap.continuous_of_continuous_uncurry
      (fun z => (⟨ψ z, hψ.comp (Continuous.prodMk_right z)⟩ :
        C(Sphere k, 𝔼 q →L[ℝ] 𝔼 n))) hψ).subtype_mk _
  refine ⟨⟨fun z => ⟨(b z, ⟨⟨ψ z, hψ.comp (Continuous.prodMk_right z)⟩, hi z⟩),
    fun x => (hbd z x).symm⟩, (hbc.prodMk hfc).subtype_mk _⟩, fun z => ⟨rfl, fun _ => rfl⟩⟩

theorem TransversalSphere.ext_of_data (y z : TransversalSphere k q n) (hg : y.1.1.g = z.1.1.g)
    (hψ : ∀ x, y.1.2.1 x = z.1.2.1 x) : y = z := by
  have h1 : ∀ x : Sphere k, inner ℝ (x : 𝔼 k) x = (1 : ℝ) := fun x => by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 x.2, one_pow]
  have hg' : ∀ w : TransversalSphere k q n, ∀ x : Sphere k,
      w.1.1.g' x = w.1.2.1 x (coordinateInclusion k q x) := fun w x => by
    have h := DFunLike.congr_fun (w.2 x) (x : 𝔼 k)
    rw [boundaryDerivative_apply, h1, one_smul, one_smul, sub_self, map_zero, zero_add] at h
    exact h.symm
  have hb : y.1.1 = z.1.1 := by
    have h2 : y.1.1.g' = z.1.1.g' := funext fun x => by rw [hg', hg', hψ]
    rcases y with ⟨⟨⟨a, a', _, _, _, _⟩, _⟩, _⟩
    rcases z with ⟨⟨⟨c, c', _, _, _, _⟩, _⟩, _⟩
    change a = c at hg
    change a' = c' at h2
    subst hg h2
    rfl
  exact Subtype.ext (Prod.ext hb (Subtype.ext (ContinuousMap.ext hψ)))

theorem exists_germData {Z : Type*} [TopologicalSpace Z] (F : Z → 𝔼 k → 𝔼 n) {Ω : Set (𝔼 k)}
    (hSΩ : sphere (0 : 𝔼 k) 1 ⊆ Ω) (hF : SmoothFamily F Ω)
    (ψ : Z → Sphere k → 𝔼 q →L[ℝ] 𝔼 n) (hkq : k < q)
    (hψ : Continuous fun w : Z × Sphere k => ψ w.1 w.2) (hi : ∀ z x, Injective (ψ z x))
    (hd : ∀ z (x : Sphere k) (w : 𝔼 k),
      fderiv ℝ (F z) x w = ψ z x (coordinateInclusion k q w)) :
    ∃ Y : C(Z, TransversalSphere k q n), ∀ z, (Y z).1.1.g = (fun x : Sphere k => F z x) ∧
      ∀ x, (Y z).1.2.1 x = ψ z x := by
  have hmaps : ∀ _z : Z, MapsTo (retraction : 𝔼 k → 𝔼 k) {0}ᶜ (sphere (0 : 𝔼 k) 1) :=
    fun _ x hx => mem_sphere_zero_iff_norm.2 (norm_retraction hx)
  have hFS : SmoothFamily F (sphere (0 : 𝔼 k) 1) := hF.mono hSΩ
  have hr : ∀ (z : Z), ∀ x ∈ ({0}ᶜ : Set (𝔼 k)),
      radial (fun y : Sphere k => F z y) =ᶠ[𝓝 x] F z ∘ retraction := fun z x hx =>
    radial_eventuallyEq (F := F z) (fun _ => rfl) hx
  have hg : SmoothFamily (fun z => radial fun y : Sphere k => F z y) ({0}ᶜ : Set (𝔼 k)) :=
    (hFS.comp smoothFamily_retraction hmaps).congr hr
  have hg' : SmoothFamily (fun z => radial fun x => ψ z x (coordinateInclusion k q x))
      ({0}ᶜ : Set (𝔼 k)) := by
    have hD : SmoothFamily (fun z x => fderiv ℝ (F z) x x) (sphere (0 : 𝔼 k) 1) :=
      (hFS.fderiv).clm_apply (SmoothFamily.of_contDiff contDiff_id)
    refine (hD.comp smoothFamily_retraction hmaps).congr fun z x hx => ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    have hm : retraction y ∈ sphere (0 : 𝔼 k) 1 := hmaps z hy
    rw [radial_eq_comp (g := fun x : Sphere k => ψ z x (coordinateInclusion k q x))
      (F := fun x => fderiv ℝ (F z) x x) (fun x => hd z x x) hy]
    rfl
  refine exists_sphereData (fun z (x : Sphere k) => F z x) ψ hkq hψ hi hg hg' fun z x w hw => ?_
  have hx := Sphere.ne_zero x
  have h2 : DifferentiableAt ℝ (F z) (retraction (x : 𝔼 k)) := by
    rw [retraction_of_mem x.2]
    exact (hF.contDiffAt z x (hSΩ x.2)).differentiableAt (by simp)
  rw [(hr z x hx).fderiv_eq,
    fderiv_comp _ h2 ((contDiffAt_retraction hx).differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, retraction_of_mem x.2, fderiv_retraction x.2, hw, zero_smul,
    sub_zero]
  exact hd z x w

theorem coordinateInclusion_comp {a b c : ℕ} (hab : a ≤ b) :
    coordinateInclusion b c ∘L coordinateInclusion a b = coordinateInclusion a c := by
  ext x j
  change (if h : (j : ℕ) < b then
    (if h' : (⟨(j : ℕ), h⟩ : Fin b).val < a then x ⟨_, h'⟩ else 0) else 0) =
    if h : (j : ℕ) < a then x ⟨_, h⟩ else 0
  by_cases hj : (j : ℕ) < a
  · rw [dite_eq_left (hj.trans_le hab), dite_eq_left hj]
  · rw [dite_eq_right hj]
    split_ifs <;> rfl

theorem exists_standardFrame (hkq : k < q) (hqn : q ≤ n) (hkn : k < n)
    {L : 𝔼 q →L[ℝ] 𝔼 n} (hL : Injective L) :
    ∃ (J : 𝔼 q →L[ℝ] 𝔼 n) (A : ℝ → 𝔼 n →L[ℝ] 𝔼 n), Continuous A ∧ A 0 = 1 ∧
      (∀ t, Injective (A t)) ∧ A 1 ∘L L = J ∧ Injective J ∧
      J ∘L coordinateInclusion k q = coordinateInclusion k n := by
  have hcomp : coordinateInclusion q n ∘L coordinateInclusion k q = coordinateInclusion k n :=
    coordinateInclusion_comp hkq.le
  rcases lt_or_eq_of_le hqn with h | h
  · obtain ⟨A, hA, hA0, hAi, hA1⟩ := exists_path_linear h hL (coordinateInclusion_injective h)
    exact ⟨coordinateInclusion q n, A, hA, hA0, hAi, ContinuousLinearMap.ext hA1,
      coordinateInclusion_injective h, hcomp⟩
  subst h
  set Le : 𝔼 q ≃ₗ[ℝ] 𝔼 q := LinearEquiv.ofBijective (L : 𝔼 q →ₗ[ℝ] 𝔼 q)
    ⟨hL, (LinearMap.injective_iff_surjective (f := (L : 𝔼 q →ₗ[ℝ] 𝔼 q))).1 hL⟩ with hLe
  have hdet : LinearMap.det (Le.symm : 𝔼 q →ₗ[ℝ] 𝔼 q) ≠ 0 :=
    (LinearEquiv.isUnit_det' Le.symm).ne_zero
  have key : ∀ R : 𝔼 q ≃ₗ[ℝ] 𝔼 q, 0 < LinearMap.det (Le.symm.trans R : 𝔼 q →ₗ[ℝ] 𝔼 q) →
      (∀ x, R (coordinateInclusion k q x) = coordinateInclusion k q x) →
      ∃ (J : 𝔼 q →L[ℝ] 𝔼 q) (A : ℝ → 𝔼 q →L[ℝ] 𝔼 q), Continuous A ∧ A 0 = 1 ∧
        (∀ t, Injective (A t)) ∧ A 1 ∘L L = J ∧ Injective J ∧
        J ∘L coordinateInclusion k q = coordinateInclusion k q := by
    intro R hR hfix
    obtain ⟨A, hA, hA0, hAi, hA1⟩ := exists_path_of_det_pos (Le.symm.trans R) hR
    refine ⟨LinearMap.toContinuousLinearMap (R : 𝔼 q →ₗ[ℝ] 𝔼 q), A, hA, hA0, hAi,
      ContinuousLinearMap.ext fun x => ?_, R.injective, ContinuousLinearMap.ext hfix⟩
    change A 1 (L x) = R x
    rw [hA1]
    exact congrArg R (Le.symm_apply_apply x)
  rcases lt_or_gt_of_ne hdet with hneg | hpos
  swap
  · exact key (LinearEquiv.refl ℝ _) hpos fun _ => rfl
  set e : 𝔼 q := EuclideanSpace.single ⟨q - 1, by omega⟩ 1 with he
  have he0 : e ≠ 0 := fun h => by
    have := congrArg norm h
    rw [he, PiLp.norm_single, norm_one, norm_zero] at this
    exact one_ne_zero this
  set R := ((ℝ ∙ e)ᗮ).reflection
  have hRdet : LinearMap.det (R.toLinearEquiv : 𝔼 q →ₗ[ℝ] 𝔼 q) = -1 := by
    have := Submodule.det_reflection ((ℝ ∙ e)ᗮ)
    rw [Submodule.orthogonal_orthogonal, finrank_span_singleton he0, pow_one] at this
    exact this
  refine key R.toLinearEquiv ?_ fun x => ?_
  · rw [LinearEquiv.coe_trans, LinearMap.det_comp, hRdet]
    linarith
  · refine Submodule.reflection_mem_subspace_eq_self ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, he, EuclideanSpace.inner_single_left]
    change starRingEnd ℝ 1 * (if h : q - 1 < k then x ⟨q - 1, h⟩ else 0) = 0
    rw [dite_eq_right (by omega), mul_zero]

theorem sphereExtends_homotopy {X : Type*} [TopologicalSpace X] (Q : X → Prop)
    (Ψ : C(Disk k, X)) (hΨ : ∀ x, Q (Ψ x)) (h : C(I × Sphere k, X)) (hh : ∀ w, Q (h w))
    (h0 : ∀ x, h (0, x) = Ψ (sphereToDisk x)) :
    ∃ Ψ' : C(Disk k, X), (∀ x, Q (Ψ' x)) ∧ ∀ x, Ψ' (sphereToDisk x) = h (1, x) := by
  obtain ⟨r, hr, hfix⟩ := exists_cylinderRetraction (k := k)
  obtain ⟨G, hG, -, hG1⟩ := exists_glue_cylinder (Z := Unit) r hr hfix (Ψ.comp ContinuousMap.snd)
    (h.comp ContinuousMap.snd) (fun _ x => h0 x) (fun _ _ => Q) (fun _ x => hΨ x)
    fun _ t x => hh (t, x)
  exact ⟨G.comp ⟨fun x => ((), 1, x), by fun_prop⟩, fun x => hG () (1, x), fun x => hG1 () 1 x⟩

def prCoords {k q : ℕ} (h : k ≤ q) : 𝔼 q →L[ℝ] 𝔼 k :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 fun i => x ⟨i.val, i.isLt.trans_le h⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

theorem prCoords_coordinateInclusion {k q : ℕ} (h : k ≤ q) (x : 𝔼 k) :
    prCoords h (coordinateInclusion k q x) = x := by
  ext i
  change (if h' : i.val < k then x ⟨i.val, h'⟩ else 0) = x i
  rw [dite_eq_left i.isLt]

theorem norm_sq_init_last (x : 𝔼 (k + 1)) :
    ‖x‖ ^ 2 = ‖initCoords k x‖ ^ 2 + (lastCoord k x) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc]
  rfl

abbrev pole (j : ℕ) : 𝔼 (j + 1) := EuclideanSpace.single (Fin.last j) 1

theorem norm_pole (j : ℕ) : ‖pole j‖ = 1 := by simp [pole]

def stereo (j : ℕ) (R : ℝ) (y : 𝔼 j) : 𝔼 (j + 1) :=
  (1 + R ^ 2 * ‖y‖ ^ 2)⁻¹ • ((2 * R) • coordinateInclusion j (j + 1) y +
    (R ^ 2 * ‖y‖ ^ 2 - 1) • pole j)

def unstereo (j : ℕ) (R : ℝ) (x : 𝔼 (j + 1)) : 𝔼 j :=
  (R * (1 - lastCoord j x))⁻¹ • initCoords j x

theorem contDiff_stereo (j : ℕ) (R : ℝ) : ContDiff ℝ ∞ (stereo j R) := by
  have hn : ContDiff ℝ ∞ fun y : 𝔼 j => ‖y‖ ^ 2 := contDiff_norm_sq ℝ
  refine ContDiff.smul ((contDiff_const.add (contDiff_const.mul hn)).inv fun y => ?_) ?_
  · positivity
  · exact ((coordinateInclusion j (j + 1)).contDiff.const_smul (2 * R)).add
      (((contDiff_const.mul hn).sub contDiff_const).smul contDiff_const)

theorem lastCoord_stereo (j : ℕ) (R : ℝ) (y : 𝔼 j) :
    lastCoord j (stereo j R y) = (R ^ 2 * ‖y‖ ^ 2 - 1) / (1 + R ^ 2 * ‖y‖ ^ 2) := by
  rw [stereo, map_smul, map_add, map_smul, map_smul, lastCoord_coordinateInclusion,
    lastCoord_single, smul_zero, zero_add, smul_eq_mul, smul_eq_mul, mul_one, inv_mul_eq_div]

theorem initCoords_stereo (j : ℕ) (R : ℝ) (y : 𝔼 j) :
    initCoords j (stereo j R y) = ((1 + R ^ 2 * ‖y‖ ^ 2)⁻¹ * (2 * R)) • y := by
  rw [stereo, map_smul, map_add, map_smul, map_smul, initCoords_coordinateInclusion,
    initCoords_single, smul_zero, add_zero, smul_smul]

theorem norm_stereo (j : ℕ) (R : ℝ) (y : 𝔼 j) : ‖stereo j R y‖ = 1 := by
  have hD : (1 + R ^ 2 * ‖y‖ ^ 2) ≠ 0 := by positivity
  have h : ‖stereo j R y‖ ^ 2 = 1 := by
    rw [norm_sq_init_last, initCoords_stereo, lastCoord_stereo, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h

theorem norm_stereo_sub_pole (j : ℕ) (R : ℝ) (y : 𝔼 j) :
    ‖stereo j R y - pole j‖ ^ 2 = 4 / (1 + R ^ 2 * ‖y‖ ^ 2) := by
  have hD : (1 + R ^ 2 * ‖y‖ ^ 2) ≠ 0 := by positivity
  rw [norm_sq_init_last, map_sub, map_sub, initCoords_single, sub_zero, lastCoord_single,
    initCoords_stereo, lastCoord_stereo, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp
  ring

theorem lastCoord_stereo_lt_one (j : ℕ) (R : ℝ) (y : 𝔼 j) : lastCoord j (stereo j R y) < 1 := by
  rw [lastCoord_stereo, div_lt_one (by positivity)]
  linarith

theorem unstereo_stereo (j : ℕ) {R : ℝ} (hR : R ≠ 0) (y : 𝔼 j) :
    unstereo j R (stereo j R y) = y := by
  have hD : (1 + R ^ 2 * ‖y‖ ^ 2) ≠ 0 := by positivity
  have h1 : R * (1 - (R ^ 2 * ‖y‖ ^ 2 - 1) / (1 + R ^ 2 * ‖y‖ ^ 2)) =
      (1 + R ^ 2 * ‖y‖ ^ 2)⁻¹ * (2 * R) := by
    field_simp
    ring
  rw [unstereo, lastCoord_stereo, initCoords_stereo, h1, inv_smul_smul₀]
  exact mul_ne_zero (inv_ne_zero hD) (mul_ne_zero two_ne_zero hR)

theorem stereo_unstereo (j : ℕ) {R : ℝ} (hR : R ≠ 0) {x : 𝔼 (j + 1)} (hx : ‖x‖ = 1)
    (ht : lastCoord j x < 1) : stereo j R (unstereo j R x) = x := by
  set t := lastCoord j x with htd
  have h1t : 1 - t ≠ 0 := (sub_pos.2 ht).ne'
  have hu : ‖initCoords j x‖ ^ 2 = 1 - t ^ 2 := by
    have := norm_sq_init_last x
    rw [hx, ← htd] at this
    linarith
  have h2 : R ^ 2 * ‖unstereo j R x‖ ^ 2 = (1 + t) / (1 - t) := by
    rw [unstereo, ← htd, norm_smul, mul_pow, hu, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  have h3 : 1 + R ^ 2 * ‖unstereo j R x‖ ^ 2 = 2 / (1 - t) := by
    rw [h2]
    field_simp
    ring
  have h4 : (2 * R) • coordinateInclusion j (j + 1) (unstereo j R x) =
      (2 / (1 - t)) • coordinateInclusion j (j + 1) (initCoords j x) := by
    rw [unstereo, ← htd, map_smul, smul_smul]
    congr 1
    field_simp
  have h5 : R ^ 2 * ‖unstereo j R x‖ ^ 2 - 1 = (2 / (1 - t)) * t := by
    rw [h2]
    field_simp
    ring
  rw [stereo, h3, h4, h5, mul_smul, ← smul_add, inv_smul_smul₀ (div_ne_zero two_ne_zero h1t)]
  exact coordinateInclusion_initCoords x

theorem norm_unstereo_le_iff (j : ℕ) {R : ℝ} (hR : R ≠ 0) {x : 𝔼 (j + 1)} (hx : ‖x‖ = 1)
    (ht : lastCoord j x < 1) :
    ‖unstereo j R x‖ ≤ 1 ↔ lastCoord j x ≤ (R ^ 2 - 1) / (R ^ 2 + 1) := by
  set t := lastCoord j x with htd
  have h1t : 0 < 1 - t := sub_pos.2 ht
  have hR2 : 0 < R ^ 2 := by positivity
  have hu : ‖initCoords j x‖ ^ 2 = 1 - t ^ 2 := by
    have := norm_sq_init_last x
    rw [hx, ← htd] at this
    linarith
  have h2 : ‖unstereo j R x‖ ^ 2 = (1 + t) / (R ^ 2 * (1 - t)) := by
    rw [unstereo, ← htd, norm_smul, mul_pow, hu, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    ring
  rw [← sq_le_one_iff₀ (norm_nonneg _), h2, div_le_one (mul_pos hR2 h1t),
    le_div_iff₀ (by positivity)]
  constructor <;> intro h <;> nlinarith

theorem norm_unstereo_eq_one (j : ℕ) {R : ℝ} (hR : R ≠ 0) {x : 𝔼 (j + 1)} (hx : ‖x‖ = 1)
    (ht : lastCoord j x < 1) (hc : lastCoord j x = (R ^ 2 - 1) / (R ^ 2 + 1)) :
    ‖unstereo j R x‖ = 1 := by
  have h2 := lastCoord_stereo j R (unstereo j R x)
  rw [stereo_unstereo j hR hx ht, hc, div_eq_div_iff (by positivity) (by positivity)] at h2
  have h3 : R ^ 2 * (‖unstereo j R x‖ ^ 2 - 1) = 0 := by
    linear_combination -(1 / 2 : ℝ) * h2
  have h4 := (mul_eq_zero.1 h3).resolve_left (pow_ne_zero 2 hR)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (sub_eq_zero.1 h4)

theorem contDiffAt_unstereo (j : ℕ) {R : ℝ} (hR : R ≠ 0) {x : 𝔼 (j + 1)}
    (ht : lastCoord j x < 1) : ContDiffAt ℝ ∞ (unstereo j R) x := by
  have h1 : ContDiffAt ℝ ∞ (fun x : 𝔼 (j + 1) => R * (1 - lastCoord j x)) x :=
    contDiffAt_const.mul (contDiffAt_const.sub (lastCoord j).contDiff.contDiffAt)
  have h2 := h1.inv (mul_ne_zero hR (sub_pos.2 ht).ne')
  exact h2.smul (initCoords j).contDiff.contDiffAt

def stereoFrame (j : ℕ) (R : ℝ) (y : 𝔼 j) : 𝔼 (j + 1) →L[ℝ] 𝔼 (j + 1) :=
  adjoinColumn (fderiv ℝ (stereo j R) y) (stereo j R y)

theorem injective_stereoFrame (j : ℕ) {R : ℝ} (hR : R ≠ 0) (y : 𝔼 j) :
    Injective (stereoFrame j R y) := by
  have hd : DifferentiableAt ℝ (stereo j R) y :=
    (contDiff_stereo j R).differentiable (by simp) y
  have hinv : (fderiv ℝ (unstereo j R) (stereo j R y)).comp (fderiv ℝ (stereo j R) y) =
      ContinuousLinearMap.id ℝ (𝔼 j) := by
    have h1 := fderiv_comp y ((contDiffAt_unstereo j hR (lastCoord_stereo_lt_one j R y)
      ).differentiableAt (by simp)) hd
    have h2 : unstereo j R ∘ stereo j R = id := funext (unstereo_stereo j hR)
    rw [h2, fderiv_id] at h1
    exact h1.symm
  have hDi : Injective (fderiv ℝ (stereo j R) y) := by
    intro u v huv
    have hu := DFunLike.congr_fun hinv u
    have hv := DFunLike.congr_fun hinv v
    rw [ContinuousLinearMap.comp_apply] at hu hv
    rw [huv, hv] at hu
    exact hu.symm
  refine injective_adjoinColumn hDi fun ⟨u, hu⟩ => ?_
  have hn : (fun z => ‖stereo j R z‖ ^ 2) = fun _ => (1 : ℝ) := by
    funext z
    rw [norm_stereo, one_pow]
  have h1 := (hd.hasFDerivAt.norm_sq).fderiv
  rw [hn, fderiv_const_apply] at h1
  have h2 := DFunLike.congr_fun h1 u
  change (0 : ℝ) = 2 • inner ℝ (stereo j R y) (fderiv ℝ (stereo j R) y u) at h2
  change fderiv ℝ (stereo j R) y u = stereo j R y at hu
  rw [hu, real_inner_self_eq_norm_sq, norm_stereo] at h2
  norm_num at h2

def stereoColumns (j q : ℕ) (hq : j + 1 ≤ q) (R : ℝ) (y : 𝔼 j) : 𝔼 q →L[ℝ] 𝔼 q :=
  coordinateInclusion (j + 1) q ∘L stereoFrame j R y ∘L prCoords hq +
    (ContinuousLinearMap.id ℝ (𝔼 q) - coordinateInclusion (j + 1) q ∘L prCoords hq)

theorem injective_stereoColumns (j : ℕ) {q : ℕ} (hq : j + 1 < q) {R : ℝ} (hR : R ≠ 0) (y : 𝔼 j) :
    Injective (stereoColumns j q hq.le R y) := by
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have h1 := congrArg (prCoords hq.le) hv
  change prCoords hq.le (coordinateInclusion (j + 1) q (stereoFrame j R y (prCoords hq.le v)) +
    (v - coordinateInclusion (j + 1) q (prCoords hq.le v))) = prCoords hq.le 0 at h1
  rw [map_add, map_sub, map_zero, prCoords_coordinateInclusion, prCoords_coordinateInclusion,
    sub_self, add_zero] at h1
  have h2 : prCoords hq.le v = 0 :=
    injective_stereoFrame j hR y (h1.trans (map_zero _).symm)
  change coordinateInclusion (j + 1) q (stereoFrame j R y (prCoords hq.le v)) +
    (v - coordinateInclusion (j + 1) q (prCoords hq.le v)) = 0 at hv
  rw [h2] at hv
  simpa using hv

theorem stereoColumns_coordinateInclusion (j : ℕ) {q : ℕ} (hq : j + 1 ≤ q) (R : ℝ) (y : 𝔼 j)
    (u : 𝔼 j) : stereoColumns j q hq R y (coordinateInclusion j q u) =
      coordinateInclusion (j + 1) q (fderiv ℝ (stereo j R) y u) := by
  have h : coordinateInclusion j q u =
      coordinateInclusion (j + 1) q (coordinateInclusion j (j + 1) u) :=
    (DFunLike.congr_fun (coordinateInclusion_comp (c := q) (Nat.le_succ j)) u).symm
  change coordinateInclusion (j + 1) q (stereoFrame j R y (prCoords hq (coordinateInclusion j q u)))
    + (coordinateInclusion j q u -
      coordinateInclusion (j + 1) q (prCoords hq (coordinateInclusion j q u))) = _
  rw [h, prCoords_coordinateInclusion, sub_self, add_zero]
  exact congrArg _ (DFunLike.congr_fun (adjoinColumn_comp _ _) u)

theorem stereoColumns_pole (j : ℕ) {q : ℕ} (hq : j + 1 ≤ q) (R : ℝ) (y : 𝔼 j) :
    stereoColumns j q hq R y (coordinateInclusion (j + 1) q (pole j)) =
      coordinateInclusion (j + 1) q (stereo j R y) := by
  change coordinateInclusion (j + 1) q (stereoFrame j R y
      (prCoords hq (coordinateInclusion (j + 1) q (pole j)))) +
    (coordinateInclusion (j + 1) q (pole j) - coordinateInclusion (j + 1) q
      (prCoords hq (coordinateInclusion (j + 1) q (pole j)))) = _
  rw [prCoords_coordinateInclusion, sub_self, add_zero]
  exact congrArg _ (adjoinColumn_single _ _)

theorem continuous_stereoColumns (j q : ℕ) (hq : j + 1 ≤ q) (R : ℝ) :
    Continuous (stereoColumns j q hq R) := by
  have hF : Continuous (stereoFrame j R) := by
    have h1 := (contDiff_stereo j R).continuous_fderiv (by simp)
    exact (h1.clm_comp continuous_const).add
      (((ContinuousLinearMap.smulRightL ℝ (𝔼 (j + 1)) (𝔼 (j + 1))) (lastCoord j)).continuous.comp
        (contDiff_stereo j R).continuous)
  exact (continuous_const.clm_comp (hF.clm_comp continuous_const)).add continuous_const

theorem exists_disk_path {j : ℕ} (hjn : j + 1 < n) (hjq : j + 1 < q) (g f₀ : DiskImm j n)
    (hgf : ∀ x : Disk j, (x : 𝔼 j) ∈ sphere (0 : 𝔼 j) 1 → g x = f₀ x ∧ g.deriv x = f₀.deriv x)
    (Φ : C(I × Disk j, 𝔼 q →L[ℝ] 𝔼 n)) (hΦ : ∀ w, Injective (Φ w))
    (h0 : ∀ y, Φ (0, y) ∘L coordinateInclusion j q = g.deriv y)
    (h1 : ∀ y, Φ (1, y) ∘L coordinateInclusion j q = f₀.deriv y)
    (hS : ∀ s (y : Disk j), (y : 𝔼 j) ∈ sphere (0 : 𝔼 j) 1 → Φ (s, y) = Φ (1, y)) :
    ∃ (h : C(I, DiskImm j n)) (φ : C(I × Disk j, 𝔼 q →L[ℝ] 𝔼 n)), (∀ w, Injective (φ w)) ∧
      h 0 = g ∧ h 1 = f₀ ∧ (∀ y, φ (0, y) = Φ (0, y)) ∧ (∀ y, φ (1, y) = Φ (1, y)) ∧
      (∀ s y, φ (s, y) ∘L coordinateInclusion j q = (h s).deriv y) ∧
      (∀ s (y : Disk j), (y : 𝔼 j) ∈ sphere (0 : 𝔼 j) 1 →
        h s y = f₀ y ∧ (h s).deriv y = f₀.deriv y) ∧
      ∀ s (y : Disk j), (y : 𝔼 j) ∈ sphere (0 : 𝔼 j) 1 → φ (s, y) = Φ (1, y) := by
  have hjn' : j < n := by omega
  have hjq' : j < q := by omega
  set φ₁ : C(Disk j, 𝔼 q →L[ℝ] 𝔼 n) := Φ.comp ((ContinuousMap.const _ 1).prodMk
    (ContinuousMap.id _)) with hφ₁
  have h₁ : ∀ x : Disk j, (x : 𝔼 j) ∈ sphere (0 : 𝔼 j) 1 →
      φ₁ x ∘L coordinateInclusion j q = f₀.deriv x := fun x _ => h1 x
  have hslice : ∀ s : I, Continuous fun y : Disk j => Φ (s, y) := fun s =>
    Φ.continuous.comp (Continuous.prodMk_right s)
  let E : I → ExtendedFrame φ₁ := fun s =>
    ⟨⟨fun y => Φ (s, y), hslice s⟩, fun y => hΦ _, fun y hy => hS s y hy⟩
  have hE : Continuous E := (ContinuousMap.continuous_of_continuous_uncurry
    (fun s => (⟨fun y => Φ (s, y), hslice s⟩ : C(Disk j, 𝔼 q →L[ℝ] 𝔼 n)))
      Φ.continuous).subtype_mk _
  let z₀ : MapPullback (derivativeMap f₀) (columnRestriction hjq' h₁) :=
    ⟨(⟨g, hgf⟩, E 0), Subtype.ext (ContinuousMap.ext fun y => (h0 y).symm)⟩
  let z₁ : MapPullback (derivativeMap f₀) (columnRestriction hjq' h₁) :=
    ⟨(⟨f₀, fun _ _ => ⟨rfl, rfl⟩⟩, E 1), Subtype.ext (ContinuousMap.ext fun y => (h1 y).symm)⟩
  have hJ : Joined (E 0) (E 1) := ⟨⟨⟨E, hE⟩, rfl, rfl⟩⟩
  have hw := isWeakHomotopyEquivalence_transversal (q := q) hjn' hjq' h₁
  have hz : Joined z₀ z₁ := Quotient.exact (hw.bijective_components.1 (a₁ := ⟦z₀⟧)
    (a₂ := ⟦z₁⟧) (Quotient.sound hJ))
  obtain ⟨γ⟩ := hz
  have hγ1 : Continuous fun s => (γ s).1.1.1 :=
    continuous_subtype_val.comp (continuous_fst.comp (continuous_subtype_val.comp γ.continuous))
  have hγ2 : Continuous fun w : I × Disk j => (γ w.1).1.2.1 w.2 :=
    (continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp
      (γ.continuous.comp continuous_fst)))).eval continuous_snd
  refine ⟨⟨fun s => (γ s).1.1.1, hγ1⟩, ⟨_, hγ2⟩, fun w => (γ w.1).1.2.2.1 _, ?_, ?_, ?_, ?_,
    ?_, fun s y hy => (γ s).1.1.2 y hy, fun s y hy => (γ s).1.2.2.2 y hy⟩
  · exact congrArg (fun z => z.1.1.1) γ.source
  · exact congrArg (fun z => z.1.1.1) γ.target
  · intro y
    exact congrArg (fun z => z.1.2.1 y) γ.source
  · intro y
    exact congrArg (fun z => z.1.2.1 y) γ.target
  · intro s y
    exact (congrArg (fun a : RelativeFrame f₀ => a.1 y) (γ s).2).symm

theorem smoothFamily_of_local {Z X Y : Type*} [TopologicalSpace Z] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : Z → X → Y} {s : Set X}
    (h : ∀ x ∈ s, ∃ (Q : Z → X → Y) (t : Set X), SmoothFamily Q t ∧ t ∈ 𝓝[s] x ∧
      (∀ᶠ z in 𝓝 x, ∀ c, F c z = Q c z) ∧ x ∈ t) : SmoothFamily F s := by
  refine ⟨fun c x hx => ?_, fun m w hw => ?_⟩
  · obtain ⟨Q, t, hQ, -, he, hxt⟩ := h x hx
    exact (hQ.contDiffAt c x hxt).congr_of_eventuallyEq (he.mono fun z hz => hz c)
  · obtain ⟨Q, t, hQ, ht, he, hxt⟩ := h w.2 hw.2
    have hev : (fun p : Z × X => iteratedFDeriv ℝ m (F p.1) p.2) =ᶠ[𝓝 w]
        fun p => iteratedFDeriv ℝ m (Q p.1) p.2 := by
      refine (continuous_snd.continuousAt.eventually he.eventually_nhds).mono fun p hp => ?_
      have : F p.1 =ᶠ[𝓝 p.2] Q p.1 := hp.mono fun z hz => hz p.1
      exact (this.iteratedFDeriv ℝ m).eq_of_nhds
    have h1 : ContinuousWithinAt (fun p : Z × X => iteratedFDeriv ℝ m (Q p.1) p.2)
        (univ ×ˢ s) w := by
      refine (hQ.continuousOn m w ⟨mem_univ _, hxt⟩).mono_of_mem_nhdsWithin ?_
      rw [nhdsWithin_prod_eq, nhdsWithin_univ]
      exact Filter.prod_mem_prod Filter.univ_mem ht
    exact h1.congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds

theorem exists_relative_smoothing {j : ℕ} (h : C(I, DiskImm j n))
    {g f : 𝔼 j → 𝔼 n} (hf : ContDiff ℝ ∞ f)
    (hfi : ∀ y ∈ closedBall (0 : 𝔼 j) 1, Injective (fderiv ℝ f y))
    (hg : ∀ y : Disk j, g y = h 0 y) (hgs : ContDiff ℝ ∞ g)
    (h1 : ∀ y : Disk j, f y = h 1 y)
    (hgf : ∀ y ∈ sphere (0 : 𝔼 j) 1, g =ᶠ[𝓝 y] f)
    (hrel : ∀ s (y : Disk j), (y : 𝔼 j) ∈ sphere (0 : 𝔼 j) 1 →
      h s y = f y ∧ (h s).deriv y = fderiv ℝ f y) :
    ∃ (η : ℝ) (H : I → I → 𝔼 j → 𝔼 n) (D : C(I × I × Disk j, 𝔼 j →L[ℝ] 𝔼 n)),
      0 < η ∧ η < 1 ∧ SmoothFamily (H 1) univ ∧
      (∀ s y, 1 - η ≤ ‖y‖ → H 1 s y = f y) ∧
      (∀ t (y : Disk j), H t 0 y = g y) ∧ (∀ t (y : Disk j), H t 1 y = f y) ∧
      (∀ w, Injective (D w)) ∧
      (∀ s (y : Disk j), D (0, s, y) = (h s).deriv y) ∧
      (∀ s (y : Disk j), D (1, s, y) = fderiv ℝ (H 1 s) y) ∧
      (∀ t (y : Disk j), D (t, 0, y) = D (0, 0, y)) ∧
      (∀ t (y : Disk j), D (t, 1, y) = D (0, 1, y)) ∧
      ∀ t s (y : Disk j), (y : 𝔼 j) ∈ sphere (0 : 𝔼 j) 1 → D (t, s, y) = fderiv ℝ f y := by
  classical
  set G : I → 𝔼 j → 𝔼 n := fun s y => if ‖y‖ ≤ 1 then (h s).ext y else f y with hG
  have hGin : ∀ s, EqOn (G s) (h s).ext (closedBall 0 1) := fun s y hy =>
    ite_eq_left (mem_closedBall_zero_iff.1 hy)
  have hsph : ∀ s, ∀ y ∈ sphere (0 : 𝔼 j) 1,
      (h s).ext y = f y ∧ fderiv ℝ (h s).ext y = fderiv ℝ f y := by
    intro s y hy
    have hyd : y ∈ closedBall (0 : 𝔼 j) 1 := sphere_subset_closedBall hy
    have h2 := hrel s ⟨y, hyd⟩ hy
    exact ⟨((h s).ext_apply ⟨y, hyd⟩).trans h2.1, h2.2⟩
  have hGd : ∀ s y, HasFDerivAt (G s)
      (if ‖y‖ ≤ 1 then fderiv ℝ (h s).ext y else fderiv ℝ f y) y := by
    intro s y
    have he : HasFDerivAt (h s).ext (fderiv ℝ (h s).ext y) y :=
      ((h s).contDiff_ext.differentiable (by simp) y).hasFDerivAt
    have hfd : HasFDerivAt f (fderiv ℝ f y) y := (hf.differentiable (by simp) y).hasFDerivAt
    rcases lt_trichotomy ‖y‖ 1 with hy | hy | hy
    · rw [ite_eq_left hy.le]
      refine he.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
      exact ite_eq_left (le_of_lt hz)
    · have hys : y ∈ sphere (0 : 𝔼 j) 1 := mem_sphere_zero_iff_norm.2 hy
      obtain ⟨hv, hd⟩ := hsph s y hys
      rw [ite_eq_left hy.le]
      have hin : HasFDerivWithinAt (G s) (fderiv ℝ (h s).ext y) {z | ‖z‖ ≤ 1} y :=
        he.hasFDerivWithinAt.congr (fun z hz => ite_eq_left hz) (ite_eq_left hy.le)
      have hout : HasFDerivWithinAt (G s) (fderiv ℝ (h s).ext y) {z | 1 < ‖z‖} y := by
        rw [hd]
        refine hfd.hasFDerivWithinAt.congr (fun z hz => ite_eq_right (not_le.2 hz)) ?_
        exact (ite_eq_left hy.le).trans hv
      have := hin.union hout
      have hu : {z : 𝔼 j | ‖z‖ ≤ 1} ∪ {z | 1 < ‖z‖} = univ := by
        ext z
        simpa using le_or_gt ‖z‖ 1
      rwa [hu, hasFDerivWithinAt_univ] at this
    · rw [ite_eq_right (not_le.2 hy)]
      refine hfd.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
      exact ite_eq_right (not_le.2 hz)
  have hGf : ∀ s y, fderiv ℝ (G s) y =
      if ‖y‖ ≤ 1 then fderiv ℝ (h s).ext y else fderiv ℝ f y := fun s y => (hGd s y).fderiv
  have hext : SmoothFamily (fun s => (h s).ext) (closedBall (0 : 𝔼 j) 1) :=
    smoothFamily_ext h.continuous
  have hGdc : Continuous fun w : I × 𝔼 j => fderiv ℝ (G w.1) w.2 := by
    have h2 : Continuous fun w : I × 𝔼 j =>
        if ‖w.2‖ ≤ 1 then fderiv ℝ (h w.1).ext w.2 else fderiv ℝ f w.2 := by
      refine continuous_if_le (continuous_norm.comp continuous_snd) continuous_const ?_ ?_ ?_
      · exact (hext.fderiv.continuousOn_eval).mono fun w hw =>
          ⟨mem_univ _, mem_closedBall_zero_iff.2 hw⟩
      · exact ((hf.continuous_fderiv (by simp)).comp continuous_snd).continuousOn
      · exact fun w hw => (hsph w.1 w.2 (mem_sphere_zero_iff_norm.2 hw)).2
    exact h2.congr fun w => (hGf _ _).symm
  have hGc : Continuous fun w : I × 𝔼 j => G w.1 w.2 := by
    refine continuous_if_le (continuous_norm.comp continuous_snd) continuous_const ?_ ?_ ?_
    · exact (hext.continuousOn_eval).mono fun w hw => ⟨mem_univ _, mem_closedBall_zero_iff.2 hw⟩
    · exact (hf.continuous.comp continuous_snd).continuousOn
    · exact fun w hw => (hsph w.1 w.2 (mem_sphere_zero_iff_norm.2 hw)).1
  have hGi : ∀ s, ∀ y ∈ closedBall (0 : 𝔼 j) 1, Injective (fderiv ℝ (G s) y) := by
    intro s y hy
    rw [hGf, ite_eq_left (mem_closedBall_zero_iff.1 hy)]
    exact (h s).injective_fderiv_ext hy
  have hopen : ∀ (F : I → 𝔼 j → 𝔼 n), (Continuous fun w : I × 𝔼 j => fderiv ℝ (F w.1) w.2) →
      (∀ s, ∀ y ∈ closedBall (0 : 𝔼 j) 1, Injective (fderiv ℝ (F s) y)) →
      ∀ y ∈ closedBall (0 : 𝔼 j) 1, ∀ᶠ z in 𝓝 y, ∀ s, Injective (fderiv ℝ (F s) z) := by
    intro F hF hi y hy
    have h2 : ∀ᶠ z in 𝓝 y, ∀ s ∈ (univ : Set I), Injective (fderiv ℝ (F s) z) := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ => ?_
      have h3 : ContinuousAt (fun w : 𝔼 j × I => fderiv ℝ (F w.2) w.1) (y, s) :=
        hF.continuousAt.comp_of_eq (f := fun w : 𝔼 j × I => (w.2, w.1)) (by fun_prop) rfl
      exact h3.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds (hi s y hy))
    filter_upwards [h2] with z hz s
    exact hz s (mem_univ _)
  have hfdc : Continuous fun w : I × 𝔼 j => fderiv ℝ f w.2 :=
    (hf.continuous_fderiv (by simp)).comp continuous_snd
  obtain ⟨d, hd, hthick⟩ : ∃ d : ℝ, 0 < d ∧ ball (0 : 𝔼 j) (d + 1) ⊆
      interior {z | (∀ s, Injective (fderiv ℝ (G s) z)) ∧ Injective (fderiv ℝ f z)} := by
    have hsub : closedBall (0 : 𝔼 j) 1 ⊆
        interior {z | (∀ s, Injective (fderiv ℝ (G s) z)) ∧ Injective (fderiv ℝ f z)} := by
      intro y hy
      rw [mem_interior_iff_mem_nhds]
      exact (hopen G hGdc hGi y hy).and ((hopen (fun _ => f) hfdc (fun _ => hfi) y hy).mono
        fun z hz => hz 0)
    obtain ⟨d, hd, hthick⟩ :=
      (isCompact_closedBall (0 : 𝔼 j) 1).exists_thickening_subset_open isOpen_interior hsub
    rw [thickening_closedBall hd zero_le_one] at hthick
    exact ⟨d, hd, hthick⟩
  set Ω : Set (𝔼 j) := ball 0 (d + 1) with hΩ
  have hDΩ : closedBall (0 : 𝔼 j) 1 ⊆ Ω := closedBall_subset_ball (by linarith)
  have hFfam : ImmersionFamily 1 (fun _ : I => f) Ω :=
    ⟨fun _ => (hf.of_le (mod_cast le_top)).contDiffOn,
      fun _ y hy => (interior_subset (hthick hy)).2,
      (hf.continuous.comp continuous_snd).continuousOn, hfdc.continuousOn⟩
  have hGfam : ImmersionFamily 1 G Ω :=
    ⟨fun s => (contDiff_one_iff_hasFDerivAt.2 ⟨_, hGdc.comp (Continuous.prodMk_right s),
      fun y => (hGd s y).differentiableAt.hasFDerivAt⟩).contDiffOn,
      fun s y hy => (interior_subset (hthick hy)).1 s, hGc.continuousOn, hGdc.continuousOn⟩
  set χ : 𝔼 j → ℝ := radialCutoff 0 (1 / 2) with hχ
  set ν : 𝔼 j → 𝔼 j := fun y => y - (χ y / ‖y‖) • y with hν
  have hχ0 : ∀ y : 𝔼 j, ‖y‖ ≤ 1 / 6 → χ y = 0 := fun y hy =>
    radialCutoff_eq_zero (by norm_num) (by rw [sub_zero]; linarith)
  have hχ1 : ∀ y : 𝔼 j, 1 / 2 ≤ ‖y‖ → χ y = 1 := fun y hy =>
    radialCutoff_eq_one (by norm_num) (by rwa [sub_zero])
  have hνs : ContDiff ℝ ∞ ν := by
    refine contDiff_id.sub (ContDiff.smul (f := fun y : 𝔼 j => χ y / ‖y‖)
      (contDiff_iff_contDiffAt.2 fun y => ?_) contDiff_id)
    by_cases hy : y = 0
    · subst hy
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [ball_mem_nhds (0 : 𝔼 j) (show (0 : ℝ) < 1 / 6 by norm_num)] with z hz
      rw [hχ0 z (mem_ball_zero_iff.1 hz).le, zero_div]
    · exact (contDiff_radialCutoff (p := (0 : 𝔼 j)) (by norm_num : (0 : ℝ) < 1 / 2)
        (n := ⊤)).contDiffAt.div (contDiffAt_id.norm ℝ hy) (norm_ne_zero_iff.2 hy)
  have hνn : ∀ y : 𝔼 j, 1 / 2 ≤ ‖y‖ → y - ν y = ‖y‖⁻¹ • y := fun y hy => by
    simp only [hν, sub_sub_cancel, hχ1 y hy, one_div]
  have hνS : ∀ y ∈ sphere (0 : 𝔼 j) 1, ν y = 0 := fun y hy => by
    have h2 := mem_sphere_zero_iff_norm.1 hy
    have h3 := hνn y (by rw [h2]; norm_num)
    rw [h2, inv_one, one_smul] at h3
    exact sub_eq_self.1 h3
  have hbig : ∀ y : 𝔼 j, y - ν y ∈ sphere (0 : 𝔼 j) 1 → ‖ν y‖ < 1 / 4 →
      3 / 4 ≤ ‖y‖ ∧ ‖y‖ ≤ 5 / 4 := by
    intro y h2 h3
    have h4 := mem_sphere_zero_iff_norm.1 h2
    have h5 : ‖y - ν y‖ - ‖y‖ ≤ ‖ν y‖ := (norm_sub_norm_le _ _).trans_eq
      (by rw [show y - ν y - y = -ν y by abel, norm_neg])
    have h6 : ‖y‖ - ‖y - ν y‖ ≤ ‖ν y‖ := (norm_sub_norm_le _ _).trans_eq (by rw [sub_sub_cancel])
    exact ⟨by linarith, by linarith⟩
  obtain ⟨Cν, hCν⟩ := (isCompact_closedBall (0 : 𝔼 j) 2).exists_bound_of_continuousOn
    (hνs.continuous_fderiv (by simp)).continuousOn
  set W : Set (𝔼 j) := interior {y | g y = f y} ∩ Ω with hW
  have hSW : sphere (0 : 𝔼 j) 1 ⊆ W := fun y hy =>
    ⟨mem_interior_iff_mem_nhds.2 (hgf y hy), hDΩ (sphere_subset_closedBall hy)⟩
  have heqS : ∀ s : I, ∀ y ∈ sphere (0 : 𝔼 j) 1, f y = G s y ∧ fderiv ℝ f y = fderiv ℝ (G s) y := by
    intro s y hy
    have h2 : ‖y‖ ≤ 1 := (mem_sphere_zero_iff_norm.1 hy).le
    constructor
    · rw [show G s y = (h s).ext y from ite_eq_left h2]
      exact (hsph s y hy).1.symm
    · rw [hGf, ite_eq_left h2]
      exact (hsph s y hy).2.symm
  obtain ⟨H, hH⟩ := exists_pinch hFfam hGfam le_rfl isOpen_ball hνs
    (Cν := max Cν 1) (δZ := 1 / 4) (lt_max_of_lt_right one_pos) (by norm_num)
    (Z := sphere (0 : 𝔼 j) 1) (K := sphere (0 : 𝔼 j) 1) (W := W) (U := ∅)
    (isCompact_sphere _ _) hνS
    (fun y h2 h3 => by
      have h4 := (hbig y h2 h3).1
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds
        (show 1 / 2 < ‖y‖ by linarith)] with z hz
      rw [hνn z (le_of_lt hz)]
      exact mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.1
        (lt_trans (by norm_num) hz))))
    (fun y h2 h3 => (hCν y (mem_closedBall_zero_iff.2 (by
      have := (hbig y h2 h3).2
      linarith))).trans (le_max_left _ _))
    (hSW.trans inter_subset_right) (isOpen_interior.inter isOpen_ball) hSW isOpen_empty
    (fun _ => eqOn_empty _ _) (fun y _ h2 => by
      rw [Set.sdiff_self] at h2
      change y ∈ closure (∅ : Set (𝔼 j)) at h2
      rw [closure_empty] at h2
      exact h2.elim)
    (fun s y hy => (heqS s y hy).1) (fun s y hy => (heqS s y hy).2)
  obtain ⟨O, hO, hSO, -, hOΩ, hOF⟩ := hH.near
  obtain ⟨η₀, hη₀, hηO⟩ := (isCompact_sphere (0 : 𝔼 j) 1).exists_cthickening_subset_open hO hSO
  set η : ℝ := min η₀ (1 / 2) with hη
  have hη0 : 0 < η := lt_min hη₀ (by norm_num)
  have hη1 : η < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have hDx : ∀ (F F' : 𝔼 j → 𝔼 n) (y : 𝔼 j), y ∈ closedBall (0 : 𝔼 j) 1 →
      DifferentiableAt ℝ F y → DifferentiableAt ℝ F' y → EqOn F F' (closedBall 0 1) →
      fderiv ℝ F y = fderiv ℝ F' y := by
    intro F F' y hy hF hF' he
    have hu := uniqueDiffOn_disk y hy
    rw [← hF.fderivWithin hu, ← hF'.fderivWithin hu]
    exact fderivWithin_congr he (he hy)
  have hHd : ∀ t s, ∀ y ∈ Ω, DifferentiableAt ℝ (H t s) y := fun t s y hy =>
    hH.family.differentiableAt (c := (t, s)) le_rfl isOpen_ball hy
  have hagree : ∀ t s y, y ∈ Ω → G s y = f y → fderiv ℝ (G s) y = fderiv ℝ f y →
      H t s y = G s y ∧ fderiv ℝ (H t s) y = fderiv ℝ (G s) y := fun t s y hy h2 h3 =>
    hH.agree t s y hy h2 h3
  have hout : ∀ t s (y : 𝔼 j), 1 < ‖y‖ → H t s y = f y := by
    intro t s y hy
    obtain ⟨φ, -, -, he⟩ := hH.coefficient y
    have h2 : G s y = f y := ite_eq_right (not_le.2 hy)
    rw [he.self_of_nhds t s, h2, sub_self, smul_zero, add_zero]
  have hnear : ∀ s y, 1 - η ≤ ‖y‖ → H 1 s y = f y := by
    intro s y hy
    by_cases h1y : 1 < ‖y‖
    · exact hout 1 s y h1y
    refine hOF s (hηO ?_)
    have h1y' := not_lt.1 h1y
    have hy0 : y ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hy
      linarith
    refine mem_cthickening_of_dist_le y (‖y‖⁻¹ • y) η₀ _
      (mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hy0)) ?_
    have hn : 0 < ‖y‖ := norm_pos_iff.2 hy0
    have h3 : y - ‖y‖⁻¹ • y = (1 - ‖y‖⁻¹) • y := by rw [sub_smul, one_smul]
    have h4 : 1 ≤ ‖y‖⁻¹ := (one_le_inv₀ hn).2 h1y'
    have h5 : (‖y‖⁻¹ - 1) * ‖y‖ = 1 - ‖y‖ := by
      rw [sub_mul, inv_mul_cancel₀ hn.ne', one_mul]
    rw [dist_eq_norm, h3, norm_smul, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 h4), h5]
    have := min_le_left η₀ (1 / 2)
    linarith
  have hg0 : ∀ y ∈ closedBall (0 : 𝔼 j) 1, G 0 y = g y ∧ fderiv ℝ (G 0) y = fderiv ℝ g y := by
    intro y hy
    have h2 : EqOn (h 0).ext g (closedBall 0 1) := fun z hz =>
      ((h 0).ext_apply ⟨z, hz⟩).trans (hg ⟨z, hz⟩).symm
    refine ⟨(hGin 0 hy).trans (h2 hy), ?_⟩
    rw [hGf, ite_eq_left (mem_closedBall_zero_iff.1 hy)]
    exact hDx _ _ y hy ((h 0).contDiff_ext.differentiable (by simp) y)
      (hgs.differentiable (by simp) y) h2
  have hg1 : ∀ y ∈ closedBall (0 : 𝔼 j) 1, G 1 y = f y ∧ fderiv ℝ (G 1) y = fderiv ℝ f y := by
    intro y hy
    have h2 : EqOn (h 1).ext f (closedBall 0 1) := fun z hz =>
      ((h 1).ext_apply ⟨z, hz⟩).trans (h1 ⟨z, hz⟩).symm
    refine ⟨(hGin 1 hy).trans (h2 hy), ?_⟩
    rw [hGf, ite_eq_left (mem_closedBall_zero_iff.1 hy)]
    exact hDx _ _ y hy ((h 1).contDiff_ext.differentiable (by simp) y)
      (hf.differentiable (by simp) y) h2
  have hH0 : ∀ t (y : 𝔼 j), y ∈ closedBall (0 : 𝔼 j) 1 → H t 0 y = G 0 y := by
    intro t y hy
    by_cases hyW : y ∈ W
    · have h2 : g =ᶠ[𝓝 y] f :=
        Filter.mem_of_superset (isOpen_interior.mem_nhds hyW.1) interior_subset
      have h3 : G 0 y = f y := (hg0 y hy).1.trans h2.eq_of_nhds
      have h4 : fderiv ℝ (G 0) y = fderiv ℝ f y := (hg0 y hy).2.trans h2.fderiv_eq
      exact (hagree t 0 y (hDΩ hy) h3 h4).1
    · exact (hH.outside t 0 y ⟨hDΩ hy, hyW⟩).1
  have hH1 : ∀ t (y : 𝔼 j), y ∈ closedBall (0 : 𝔼 j) 1 → H t 1 y = G 1 y := fun t y hy =>
    (hagree t 1 y (hDΩ hy) (hg1 y hy).1 (hg1 y hy).2).1
  have hDc : Continuous fun w : I × I × Disk j => fderiv ℝ (H w.1 w.2.1) w.2.2 :=
    hH.family.continuousOn_fderiv.comp_continuous
      (f := fun w : I × I × Disk j => ((w.1, w.2.1), (w.2.2 : 𝔼 j))) (by fun_prop)
      fun w => ⟨mem_univ _, hDΩ w.2.2.2⟩
  have hH00 : ∀ s (y : 𝔼 j), y ∈ closedBall (0 : 𝔼 j) 1 →
      fderiv ℝ (H 0 s) y = fderiv ℝ (h s).ext y := by
    intro s y hy
    have h2 : H 0 s = G s := hH.zero s
    rw [h2, hGf, ite_eq_left (mem_closedBall_zero_iff.1 hy)]
  have hsmooth : SmoothFamily (H 1) univ := by
    refine smoothFamily_of_local fun x _ => ?_
    rcases lt_trichotomy ‖x‖ 1 with hx | hx | hx
    · obtain ⟨φ, hφ, -, he⟩ := hH.coefficient x
      have hxd : x ∈ closedBall (0 : 𝔼 j) 1 := mem_closedBall_zero_iff.2 hx.le
      have hfS : SmoothFamily (fun _ : I => f) (closedBall (0 : 𝔼 j) 1) := SmoothFamily.of_contDiff hf
      have hφ1 : SmoothFamily (fun _ : I => φ 1) (closedBall (0 : 𝔼 j) 1) :=
        (hφ.mono (subset_univ _)).reindex (φ := fun _ : I => (1 : I)) continuous_const
      refine ⟨fun s z => (h s).ext z + φ 1 z • (f z - (h s).ext z), closedBall 0 1,
        hext.add (hφ1.smul (hfS.sub hext)), ?_, ?_, hxd⟩
      · exact nhdsWithin_le_nhds (Filter.mem_of_superset
          ((isOpen_lt continuous_norm continuous_const).mem_nhds hx)
          fun z hz => mem_closedBall_zero_iff.2 (le_of_lt hz))
      · filter_upwards [he, (isOpen_lt continuous_norm continuous_const).mem_nhds hx] with z hz hz1 s
        have h2 : G s z = (h s).ext z := ite_eq_left (le_of_lt hz1)
        rw [hz 1 s, h2]
    · have hxO : x ∈ O := hSO (mem_sphere_zero_iff_norm.2 hx)
      refine ⟨fun _ => f, univ, SmoothFamily.of_contDiff hf, Filter.univ_mem, ?_, mem_univ _⟩
      filter_upwards [hO.mem_nhds hxO] with z hz s
      exact hOF s hz
    · refine ⟨fun _ => f, univ, SmoothFamily.of_contDiff hf, Filter.univ_mem, ?_, mem_univ _⟩
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with z hz s
      exact hout 1 s z hz
  refine ⟨η, H, ⟨_, hDc⟩, hη0, hη1, hsmooth, hnear, fun t y => (hH0 t y y.2).trans (hg0 y y.2).1,
    fun t y => (hH1 t y y.2).trans (hg1 y y.2).1,
    fun w => hH.family.injective_fderiv (w.1, w.2.1) _ (hDΩ w.2.2.2),
    fun s y => hH00 s y y.2, fun _ _ => rfl, fun t y => ?_, fun t y => ?_, fun t s y hy => ?_⟩
  · change fderiv ℝ (H t 0) y = fderiv ℝ (H 0 0) y
    exact hDx _ _ y y.2 (hHd t 0 y (hDΩ y.2)) (hHd 0 0 y (hDΩ y.2)) fun z hz =>
      (hH0 t z hz).trans (hH0 0 z hz).symm
  · change fderiv ℝ (H t 1) y = fderiv ℝ (H 0 1) y
    exact hDx _ _ y y.2 (hHd t 1 y (hDΩ y.2)) (hHd 0 1 y (hDΩ y.2)) fun z hz =>
      (hH1 t z hz).trans (hH1 0 z hz).symm
  · change fderiv ℝ (H t s) y = fderiv ℝ f y
    have h2 := heqS s y hy
    exact (hagree t s y (hDΩ y.2) h2.1.symm h2.2.symm).2.trans h2.2.symm

theorem smoothFamily_sum {ι Z X Y : Type*} [TopologicalSpace Z] [NormedAddCommGroup X]
    [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : ι → Z → X → Y} {s : Set X}
    (t : Finset ι) (h : ∀ i ∈ t, SmoothFamily (F i) s) :
    SmoothFamily (fun z x => ∑ i ∈ t, F i z x) s := by
  classical
  induction t using Finset.induction_on with
  | empty => exact SmoothFamily.of_contDiff contDiff_const
  | insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem exists_smooth_column {j : ℕ} (v : C(I × Disk j, 𝔼 n)) {v₀ : 𝔼 j → 𝔼 n}
    (hv₀ : ContDiff ℝ ∞ v₀) (h0 : ∀ y : Disk j, v (0, y) = v₀ y) (h1 : ∀ y, v (1, y) = 0)
    (hS : ∀ s (y : Disk j), (y : 𝔼 j) ∈ sphere (0 : 𝔼 j) 1 → v (s, y) = 0)
    {η : ℝ} (hη : 0 < η) (hvη : ∀ y, 1 - η ≤ ‖y‖ → v₀ y = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ (η' : ℝ) (w : I → 𝔼 j → 𝔼 n), 0 < η' ∧ η' < 1 ∧ SmoothFamily w univ ∧ w 0 = v₀ ∧
      w 1 = 0 ∧ (∀ s y, 1 - η' ≤ ‖y‖ → w s y = 0) ∧
      ∀ s (y : Disk j), ‖w s y - v (s, y)‖ < ε := by
  have : CompactSpace (Disk j) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have huc : UniformContinuous v := CompactSpace.uniformContinuous_of_continuous v.continuous
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuous_iff.1 huc (ε / 8) (by linarith)
  set η' : ℝ := min (min η (δ / 4)) (1 / 4) with hη'
  have hη'0 : 0 < η' := lt_min (lt_min hη (by linarith)) (by norm_num)
  have hη'η : η' ≤ η := (min_le_left _ _).trans (min_le_left _ _)
  have hη'δ : η' ≤ δ / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have hη'4 : η' ≤ 1 / 4 := min_le_right _ _
  set r : ℝ := 1 - 2 * η' with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  have hr1 : r ≤ 1 := by rw [hr]; linarith
  have hm0 : ∀ y : 𝔼 j, 0 < max r ‖y‖ := fun y => hr0.trans_le (le_max_left _ _)
  have hκm : ∀ y : 𝔼 j, (max r ‖y‖)⁻¹ • y ∈ closedBall (0 : 𝔼 j) 1 := by
    intro y
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hm0 y).le,
      inv_mul_le_iff₀ (hm0 y), mul_one]
    exact le_max_right _ _
  set κ : C(𝔼 j, Disk j) := ⟨fun y => ⟨(max r ‖y‖)⁻¹ • y, hκm y⟩, Continuous.subtype_mk
    (((continuous_const.max continuous_norm).inv₀ fun y => (hm0 y).ne').smul continuous_id) _⟩
    with hκ
  have hκS : ∀ y : 𝔼 j, r ≤ ‖y‖ → (κ y : 𝔼 j) ∈ sphere (0 : 𝔼 j) 1 := by
    intro y hy
    change (max r ‖y‖)⁻¹ • y ∈ sphere (0 : 𝔼 j) 1
    rw [max_eq_right hy]
    exact mem_sphere_zero_iff_norm.2
      (norm_smul_inv_norm (𝕜 := ℝ) (norm_pos_iff.1 (hr0.trans_le hy)))
  have hκd : ∀ y : Disk j, dist (κ y) y < δ := by
    intro y
    have hy : ‖(y : 𝔼 j)‖ ≤ 1 := mem_closedBall_zero_iff.1 y.2
    have hmy : max r ‖(y : 𝔼 j)‖ ≤ 1 := max_le hr1 hy
    change dist ((max r ‖(y : 𝔼 j)‖)⁻¹ • (y : 𝔼 j)) (y : 𝔼 j) < δ
    have h2 : (max r ‖(y : 𝔼 j)‖)⁻¹ • (y : 𝔼 j) - y =
        ((max r ‖(y : 𝔼 j)‖)⁻¹ - 1) • (y : 𝔼 j) := by rw [sub_smul, one_smul]
    have h3 : 1 ≤ (max r ‖(y : 𝔼 j)‖)⁻¹ := (one_le_inv₀ (hm0 _)).2 hmy
    have h4 : ((max r ‖(y : 𝔼 j)‖)⁻¹ - 1) * ‖(y : 𝔼 j)‖ ≤ 1 - max r ‖(y : 𝔼 j)‖ := by
      refine (mul_le_mul_of_nonneg_left (le_max_right r _) (sub_nonneg.2 h3)).trans_eq ?_
      rw [sub_mul, inv_mul_cancel₀ (hm0 _).ne', one_mul]
    rw [dist_eq_norm, h2, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h3)]
    have := le_max_left r ‖(y : 𝔼 j)‖
    linarith
  have hcl : ∀ s (y : Disk j), ‖v (s, κ y) - v (s, y)‖ < ε / 8 := by
    intro s y
    rw [← dist_eq_norm]
    refine hclose ?_
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact hκd y
  set F : C(I, C(Disk j, 𝔼 n)) := v.curry with hF
  obtain ⟨N, hN⟩ : ∃ N, dist (bernsteinApproximation N F) F < ε / 8 := by
    have h2 : ∀ᶠ N in Filter.atTop, bernsteinApproximation N F ∈ Metric.ball F (ε / 8) :=
      (bernsteinApproximation_uniform F).eventually (Metric.ball_mem_nhds F (by linarith))
    obtain ⟨N, hN⟩ := h2.exists
    exact ⟨N, hN⟩
  have happ : ∀ k : Fin (N + 1), ∃ V : 𝔼 j → 𝔼 n, ContDiff ℝ ∞ V ∧
      ∀ y, ‖V y - v (bernstein.z k, κ y)‖ < ε / 8 := by
    intro k
    have hc : Continuous fun y : 𝔼 j => v (bernstein.z k, κ y) :=
      v.continuous.comp (continuous_const.prodMk κ.continuous)
    obtain ⟨V, hV, hVa, -⟩ := hc.exists_contDiff_approx (⊤ : ℕ∞)
      (continuous_const (y := (ε / 8 : ℝ))) fun _ => by linarith
    exact ⟨V, hV, fun y => by simpa [dist_eq_norm] using hVa y⟩
  choose V hVs hVa using happ
  set χ : 𝔼 j → ℝ := fun y => 1 - radialStep ((‖y‖ - r) / η') with hχ
  have hχs : ContDiff ℝ ∞ χ := by
    refine contDiff_iff_contDiffAt.2 fun y => ?_
    by_cases hy : ‖y‖ < r
    · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy] with z hz
      have : radialStep ((‖z‖ - r) / η') = 0 := radialStep_of_le (by
        have : (‖z‖ - r) / η' ≤ 0 := div_nonpos_of_nonpos_of_nonneg
          (by linarith [show ‖z‖ < r from hz]) hη'0.le
        linarith)
      simp only [hχ, this, sub_zero]
    · have hy0 : y ≠ 0 := by
        rintro rfl
        rw [norm_zero] at hy
        exact hy hr0
      exact contDiffAt_const.sub ((contDiff_radialStep (n := ⊤)).contDiffAt.comp y
        (((contDiffAt_id.norm ℝ hy0).sub contDiffAt_const).div_const η'))
  have hχ01 : ∀ y, χ y ∈ Icc (0 : ℝ) 1 := fun y => by
    have := radialStep_mem_Icc ((‖y‖ - r) / η')
    exact ⟨sub_nonneg.2 this.2, sub_le_self _ this.1⟩
  have hχ1 : ∀ y : 𝔼 j, ‖y‖ ≤ r → χ y = 1 := fun y hy => by
    have : radialStep ((‖y‖ - r) / η') = 0 := radialStep_of_le (by
      have : (‖y‖ - r) / η' ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη'0.le
      linarith)
    simp only [hχ, this, sub_zero]
  have hχ0 : ∀ y : 𝔼 j, 1 - η' ≤ ‖y‖ → χ y = 0 := fun y hy => by
    have : radialStep ((‖y‖ - r) / η') = 1 := radialStep_of_ge (by
      have : 1 ≤ (‖y‖ - r) / η' := (one_le_div hη'0).2 (by rw [hr]; linarith)
      linarith)
    simp only [hχ, this, sub_self]
  set w₀ : I → 𝔼 j → 𝔼 n := fun s y => χ y • ∑ k : Fin (N + 1), bernstein N k s • V k y with hw₀
  have hw₀s : SmoothFamily w₀ univ := by
    refine (SmoothFamily.of_contDiff hχs).smul (smoothFamily_sum _ fun k _ => ?_)
    exact (SmoothFamily.param (bernstein N k).continuous).smul (SmoothFamily.of_contDiff (hVs k))
  have hw₀c : ∀ s (y : Disk j), ‖w₀ s y - v (s, y)‖ < 3 * ε / 8 := by
    intro s y
    set A : 𝔼 n := ∑ k : Fin (N + 1), bernstein N k s • V k y with hA
    set B : 𝔼 n := ∑ k : Fin (N + 1), bernstein N k s • v (bernstein.z k, κ y) with hB
    set C' : 𝔼 n := v (s, κ y) with hC
    have hAB : ‖A - B‖ ≤ ε / 8 := by
      rw [hA, hB, ← Finset.sum_sub_distrib]
      refine (norm_sum_le _ _).trans ?_
      have h2 : ∀ k : Fin (N + 1), ‖bernstein N k s • V k y -
          bernstein N k s • v (bernstein.z k, κ y)‖ ≤ bernstein N k s * (ε / 8) := by
        intro k
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg bernstein_nonneg]
        exact mul_le_mul_of_nonneg_left (hVa k y).le bernstein_nonneg
      refine (Finset.sum_le_sum fun k _ => h2 k).trans_eq ?_
      rw [← Finset.sum_mul, bernstein.probability, one_mul]
    have hBC : ‖B - C'‖ < ε / 8 := by
      have h2 : bernsteinApproximation N F s (κ y) = B := by
        rw [bernsteinApproximation.apply, ContinuousMap.sum_apply]
        rfl
      rw [← h2, ← dist_eq_norm]
      exact ((ContinuousMap.dist_apply_le_dist _).trans
        (ContinuousMap.dist_apply_le_dist _)).trans_lt hN
    have hAC : ‖A - C'‖ < ε / 4 := by
      have := norm_sub_le_norm_sub_add_norm_sub A B C'
      linarith
    have hχA : ‖χ y • A - C'‖ ≤ ‖A - C'‖ := by
      by_cases hy : ‖(y : 𝔼 j)‖ ≤ r
      · rw [hχ1 _ hy, one_smul]
      · have h0C : C' = 0 := hS s _ (hκS _ (le_of_lt (not_le.1 hy)))
        rw [h0C, sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg (hχ01 _).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hχ01 _).2
    have := norm_sub_le_norm_sub_add_norm_sub (χ y • A) C' (v (s, y))
    have h3 := hcl s y
    change ‖χ y • A - v (s, y)‖ < 3 * ε / 8
    linarith
  set w : I → 𝔼 j → 𝔼 n := fun s y =>
    w₀ s y + (1 - (s : ℝ)) • (v₀ y - w₀ 0 y) - (s : ℝ) • w₀ 1 y with hw
  have hws : SmoothFamily w univ := by
    have hs : Continuous fun s : I => (s : ℝ) := continuous_subtype_val
    have h00 : SmoothFamily (fun _ : I => w₀ 0) univ :=
      hw₀s.reindex (φ := fun _ : I => (0 : I)) continuous_const
    have h01 : SmoothFamily (fun _ : I => w₀ 1) univ :=
      hw₀s.reindex (φ := fun _ : I => (1 : I)) continuous_const
    exact (hw₀s.add ((SmoothFamily.param (continuous_const.sub hs)).smul
      ((SmoothFamily.of_contDiff hv₀).sub h00))).sub ((SmoothFamily.param hs).smul h01)
  refine ⟨η', w, hη'0, lt_of_le_of_lt hη'4 (by norm_num), hws, ?_, ?_, fun s y hy => ?_,
    fun s y => ?_⟩
  · funext y
    simp [hw]
  · funext y
    simp [hw]
  · have hv0y : v₀ y = 0 := hvη y (by linarith)
    have h2 : ∀ a : I, w₀ a y = 0 := fun a => by simp only [hw₀, hχ0 y hy, zero_smul]
    simp only [hw, h2, hv0y, sub_self, smul_zero, add_zero]
  · have h2 : ‖v₀ y - w₀ 0 y‖ ≤ 3 * ε / 8 := by
      rw [← h0, norm_sub_rev]
      exact (hw₀c 0 y).le
    have h3 : ‖w₀ 1 y‖ ≤ 3 * ε / 8 := by
      have := (hw₀c 1 y).le
      rwa [h1, sub_zero] at this
    have h4 : w s y - v (s, y) = (w₀ s y - v (s, y)) +
        ((1 - (s : ℝ)) • (v₀ y - w₀ 0 y) - (s : ℝ) • w₀ 1 y) := by
      simp only [hw]
      abel
    have h5 : ‖(1 - (s : ℝ)) • (v₀ y - w₀ 0 y) - (s : ℝ) • w₀ 1 y‖ ≤ 3 * ε / 8 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 s.2.2),
        Real.norm_of_nonneg s.2.1]
      have h6 := mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 s.2.2)
      have h7 := mul_le_mul_of_nonneg_left h3 s.2.1
      nlinarith
    rw [h4]
    have h8 := hw₀c s y
    exact (norm_add_le _ _).trans_lt (by linarith)

theorem unstereo_mem_disk (j : ℕ) {R : ℝ} (hR : R ≠ 0) (x : Sphere (j + 1))
    (hx : lastCoord j x ≤ (R ^ 2 - 1) / (R ^ 2 + 1)) :
    unstereo j R x ∈ closedBall (0 : 𝔼 j) 1 := by
  have h1 : lastCoord j (x : 𝔼 (j + 1)) < 1 := lt_of_le_of_lt hx (by
    rw [div_lt_one (by positivity)]
    linarith)
  exact mem_closedBall_zero_iff.2
    ((norm_unstereo_le_iff j hR (mem_sphere_zero_iff_norm.1 x.2) h1).2 hx)

def capMap (j : ℕ) (R : ℝ) (P : 𝔼 j → 𝔼 n) (x : Sphere (j + 1)) : 𝔼 n :=
  if lastCoord j x ≤ (R ^ 2 - 1) / (R ^ 2 + 1) then P (unstereo j R x)
  else coordinateInclusion (j + 1) n x

def capFrames (j : ℕ) {R : ℝ} (hR : R ≠ 0) (φ : Disk j → 𝔼 q →L[ℝ] 𝔼 n)
    (B : 𝔼 j → 𝔼 q →L[ℝ] 𝔼 q) (J : 𝔼 q →L[ℝ] 𝔼 n) (x : Sphere (j + 1)) : 𝔼 q →L[ℝ] 𝔼 n :=
  if hx : lastCoord j x ≤ (R ^ 2 - 1) / (R ^ 2 + 1) then
    φ ⟨unstereo j R x, unstereo_mem_disk j hR x hx⟩ ∘L B (unstereo j R x)
  else J

theorem continuous_capFrames (j : ℕ) {R : ℝ} (hR : R ≠ 0) (φ : I → Disk j → 𝔼 q →L[ℝ] 𝔼 n)
    (hφ : Continuous fun w : I × Disk j => φ w.1 w.2) (B : 𝔼 j → 𝔼 q →L[ℝ] 𝔼 q)
    (hB : Continuous B) (J : 𝔼 q →L[ℝ] 𝔼 n)
    (hS : ∀ s (y : Disk j), (y : 𝔼 j) ∈ sphere (0 : 𝔼 j) 1 → φ s y ∘L B y = J) :
    Continuous fun w : I × Sphere (j + 1) => capFrames j hR (φ w.1) B J w.2 := by
  set c : ℝ := (R ^ 2 - 1) / (R ^ 2 + 1) with hc
  have hc1 : c < 1 := by
    rw [hc, div_lt_one (by positivity)]
    linarith
  have hlc : Continuous fun w : I × Sphere (j + 1) => lastCoord j (w.2 : 𝔼 (j + 1)) :=
    (lastCoord j).continuous.comp (continuous_subtype_val.comp continuous_snd)
  have hbr : ContinuousOn (fun w : I × Sphere (j + 1) => capFrames j hR (φ w.1) B J w.2)
      {w | lastCoord j (w.2 : 𝔼 (j + 1)) ≤ c} := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hσc : Continuous fun w : {w : I × Sphere (j + 1) | lastCoord j (w.2 : 𝔼 (j + 1)) ≤ c} =>
        unstereo j R (w.1.2 : 𝔼 (j + 1)) := by
      refine continuous_iff_continuousAt.2 fun w => ?_
      exact (contDiffAt_unstereo j hR (lt_of_le_of_lt w.2 hc1)).continuousAt.comp_of_eq
        (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)).continuousAt rfl
    have hd : Continuous fun w : {w : I × Sphere (j + 1) | lastCoord j (w.2 : 𝔼 (j + 1)) ≤ c} =>
        (⟨unstereo j R (w.1.2 : 𝔼 (j + 1)), unstereo_mem_disk j hR w.1.2 w.2⟩ : Disk j) :=
      hσc.subtype_mk _
    have h2 : Continuous fun w : {w : I × Sphere (j + 1) | lastCoord j (w.2 : 𝔼 (j + 1)) ≤ c} =>
        φ w.1.1 ⟨unstereo j R (w.1.2 : 𝔼 (j + 1)), unstereo_mem_disk j hR w.1.2 w.2⟩ ∘L
          B (unstereo j R (w.1.2 : 𝔼 (j + 1))) :=
      (hφ.comp ((continuous_fst.comp continuous_subtype_val).prodMk hd)).clm_comp (hB.comp hσc)
    refine h2.congr fun w => ?_
    change _ = capFrames j hR (φ w.1.1) B J w.1.2
    unfold capFrames
    split_ifs with h
    · rfl
    · exact absurd w.2 h
  have h3 : Continuous fun w : I × Sphere (j + 1) =>
      if lastCoord j (w.2 : 𝔼 (j + 1)) ≤ c then capFrames j hR (φ w.1) B J w.2 else J := by
    refine continuous_if_le hlc continuous_const hbr continuousOn_const fun w hw => ?_
    have hx : lastCoord j (w.2 : 𝔼 (j + 1)) ≤ (R ^ 2 - 1) / (R ^ 2 + 1) := le_of_eq hw
    have h1 : ‖unstereo j R (w.2 : 𝔼 (j + 1))‖ = 1 :=
      norm_unstereo_eq_one j hR (mem_sphere_zero_iff_norm.1 w.2.2) (lt_of_le_of_lt hx (hc ▸ hc1)) hw
    unfold capFrames
    split_ifs
    exact hS _ _ (mem_sphere_zero_iff_norm.2 h1)
  refine h3.congr fun w => ?_
  split_ifs with hw
  · rfl
  · unfold capFrames
    split_ifs with h
    · exact absurd h hw
    · rfl

theorem smoothFamily_sphereGlue {j : ℕ} {R : ℝ} (hR : R ≠ 0) {η : ℝ} (hη : 0 < η)
    (P : I → 𝔼 j → 𝔼 n) (hP : SmoothFamily P univ)
    (hPf : ∀ s y, 1 - η ≤ ‖y‖ → P s y = coordinateInclusion (j + 1) n (stereo j R y)) :
    SmoothFamily (fun s => radial fun x : Sphere (j + 1) =>
      if lastCoord j x ≤ (R ^ 2 - 1) / (R ^ 2 + 1) then P s (unstereo j R x)
      else coordinateInclusion (j + 1) n x) ({0}ᶜ : Set (𝔼 (j + 1))) := by
  set c : ℝ := (R ^ 2 - 1) / (R ^ 2 + 1) with hc
  have hc1 : c < 1 := by
    rw [hc, div_lt_one (by positivity)]
    linarith
  set O₁ : Set (𝔼 (j + 1)) := {0}ᶜ ∩ {x | lastCoord j (retraction x) < 1} with hO₁
  set O₂ : Set (𝔼 (j + 1)) := {0}ᶜ ∩ {x | c < lastCoord j (retraction x)} with hO₂
  have hrc : ContinuousOn (retraction : 𝔼 (j + 1) → 𝔼 (j + 1)) {0}ᶜ := fun x hx =>
    (contDiffAt_retraction hx).continuousAt.continuousWithinAt
  have hlc : ContinuousOn (fun x : 𝔼 (j + 1) => lastCoord j (retraction x)) {0}ᶜ :=
    (lastCoord j).continuous.comp_continuousOn hrc
  have h1o : IsOpen O₁ := hlc.isOpen_inter_preimage isOpen_compl_singleton isOpen_Iio
  have h2o : IsOpen O₂ := hlc.isOpen_inter_preimage isOpen_compl_singleton isOpen_Ioi
  have hrad : ∀ s (x : 𝔼 (j + 1)), x ≠ 0 →
      radial (fun x : Sphere (j + 1) => if lastCoord j x ≤ c then P s (unstereo j R x)
        else coordinateInclusion (j + 1) n x) x =
      if lastCoord j (retraction x) ≤ c then P s (unstereo j R (retraction x))
      else coordinateInclusion (j + 1) n (retraction x) := by
    intro s x hx
    have hm : retraction x ∈ sphere (0 : 𝔼 (j + 1)) 1 :=
      mem_sphere_zero_iff_norm.2 (norm_retraction hx)
    exact Subtype.val_injective.extend_apply _ _ (⟨_, hm⟩ : Sphere (j + 1))
  have h1 : ∀ s, ∀ x ∈ O₁, radial (fun x : Sphere (j + 1) =>
      if lastCoord j x ≤ c then P s (unstereo j R x) else coordinateInclusion (j + 1) n x) x =
      P s (unstereo j R (retraction x)) := by
    intro s x hx
    rw [hrad s x hx.1]
    split_ifs with h
    · rfl
    have hn := norm_retraction (k := j + 1) hx.1
    have h2 : 1 < ‖unstereo j R (retraction x)‖ := not_le.1 fun hle =>
      h ((norm_unstereo_le_iff j hR hn hx.2).1 hle)
    rw [hPf s _ (by linarith), stereo_unstereo j hR hn hx.2]
  have h2 : ∀ s, ∀ x ∈ O₂, radial (fun x : Sphere (j + 1) =>
      if lastCoord j x ≤ c then P s (unstereo j R x) else coordinateInclusion (j + 1) n x) x =
      coordinateInclusion (j + 1) n (retraction x) := by
    intro s x hx
    rw [hrad s x hx.1, ite_eq_right (not_le.2 hx.2)]
  have hr1 : SmoothFamily (fun _ : I => (retraction : 𝔼 (j + 1) → 𝔼 (j + 1))) O₁ :=
    smoothFamily_retraction.mono inter_subset_left
  have hF1 : SmoothFamily (fun s x => P s (unstereo j R (retraction x))) O₁ := by
    have hu : SmoothFamily (fun _ : I => unstereo j R ∘ (retraction : 𝔼 (j + 1) → _)) O₁ :=
      SmoothFamily.of_contDiffAt fun x hx =>
        (contDiffAt_unstereo j hR hx.2).comp x (contDiffAt_retraction hx.1)
    exact hP.comp hu fun _ _ _ => mem_univ _
  have hF2 : SmoothFamily (fun _ : I => fun x => coordinateInclusion (j + 1) n (retraction x)) O₂ :=
    (smoothFamily_retraction.mono inter_subset_left).map (t := univ)
      (fun _ _ => (coordinateInclusion (j + 1) n).contDiff.contDiffAt) fun _ => mapsTo_univ _ _
  refine smoothFamily_of_local fun x hx => ?_
  have hn := norm_retraction (k := j + 1) hx
  rcases lt_or_ge (lastCoord j (retraction x)) 1 with h | h
  · have hx1 : x ∈ O₁ := ⟨hx, h⟩
    refine ⟨_, O₁, hF1, nhdsWithin_le_nhds (h1o.mem_nhds hx1), ?_, hx1⟩
    filter_upwards [h1o.mem_nhds hx1] with z hz s
    exact h1 s z hz
  · have hx2 : x ∈ O₂ := ⟨hx, hc1.trans_le h⟩
    refine ⟨_, O₂, hF2, nhdsWithin_le_nhds (h2o.mem_nhds hx2), ?_, hx2⟩
    filter_upwards [h2o.mem_nhds hx2] with z hz s
    exact h2 s z hz

theorem joined_of_diskData {j : ℕ} (hjn : j + 1 < n) (hjq : j + 1 < q)
    {F : 𝔼 (j + 1) → 𝔼 n} (ψ : C(Sphere (j + 1), 𝔼 q →L[ℝ] 𝔼 n))
    {J : 𝔼 q →L[ℝ] 𝔼 n} (hJi : Injective J)
    (hJι : J ∘L coordinateInclusion (j + 1) q = coordinateInclusion (j + 1) n)
    {ρ R : ℝ} (hρ : 0 < ρ) (hR : R ≠ 0) (hRρ : R * ρ = 6)
    (hFρ : ∀ x : 𝔼 (j + 1), ‖x - pole j‖ < ρ → F x = coordinateInclusion (j + 1) n x)
    (hψρ : ∀ x : Sphere (j + 1), ‖(x : 𝔼 (j + 1)) - pole j‖ < ρ → ψ x = J)
    (P : I → 𝔼 j → 𝔼 n) (hP : SmoothFamily P univ)
    (u : I → 𝔼 j → 𝔼 n) (hus : SmoothFamily u univ)
    (φ'' : I → Disk j → 𝔼 q →L[ℝ] 𝔼 n) (hφ''c : Continuous fun w : I × Disk j => φ'' w.1 w.2)
    (hφ''i : ∀ s y, Injective (φ'' s y)) {η₂ : ℝ} (hη₂0 : 0 < η₂)
    (hPf : ∀ s y, 1 - η₂ ≤ ‖y‖ → P s y = coordinateInclusion (j + 1) n (stereo j R y))
    (huf : ∀ s y, 1 - η₂ ≤ ‖y‖ → u s y = coordinateInclusion (j + 1) n (stereo j R y))
    (hφ''ι : ∀ s (y : Disk j) w, φ'' s y (coordinateInclusion j q w) = fderiv ℝ (P s) y w)
    (hφ''e : ∀ s (y : Disk j), φ'' s y (coordinateInclusion (j + 1) q (pole j)) = u s y)
    (hP0 : ∀ y : Disk j, P 0 y = F (stereo j R y))
    (hP1 : ∀ y : Disk j, P 1 y = coordinateInclusion (j + 1) n (stereo j R y))
    (hφ''0 : ∀ y : Disk j, φ'' 0 y = ψ ⟨stereo j R y,
      mem_sphere_zero_iff_norm.2 (norm_stereo j R y)⟩ ∘L stereoColumns j q hjq.le R y)
    (hφ''1 : ∀ y : Disk j, φ'' 1 y = J ∘L stereoColumns j q hjq.le R y)
    (hφ''S : ∀ s (y : Disk j), (y : 𝔼 j) ∈ sphere (0 : 𝔼 j) 1 →
      φ'' s y = J ∘L stereoColumns j q hjq.le R y)
    (Y₀ : TransversalSphere (j + 1) q n) (hY₀g : Y₀.1.1.g = fun x : Sphere (j + 1) => F x)
    (hY₀ψ : ∀ x, Y₀.1.2.1 x = ψ x) :
    ∃ z : TransversalDisk (j + 1) q n, Joined Y₀ (transversalRestriction z) := by
  classical
  have hkn : j + 1 < n := hjn
  have hjq1 : j + 1 ≤ q := hjq.le
  set a : 𝔼 j → 𝔼 (j + 1) := stereo j R with ha
  have haS : ∀ y, a y ∈ sphere (0 : 𝔼 (j + 1)) 1 := fun y =>
    mem_sphere_zero_iff_norm.2 (norm_stereo j R y)
  have has : ContDiff ℝ ∞ a := contDiff_stereo j R
  have had : ∀ y, DifferentiableAt ℝ a y := fun y => has.differentiable (by simp) y
  set f : 𝔼 j → 𝔼 n := fun y => coordinateInclusion (j + 1) n (a y) with hf
  set A : 𝔼 j → 𝔼 q →L[ℝ] 𝔼 q := stereoColumns j q hjq1 R with hA
  have hAi : ∀ y, Injective (A y) := injective_stereoColumns j hjq hR
  have hAu : ∀ y, IsUnit (A y) := fun y => ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨hAi y, (LinearMap.injective_iff_surjective (f := (A y : 𝔼 q →ₗ[ℝ] 𝔼 q))).1 (hAi y)⟩
  have hAc : Continuous A := continuous_stereoColumns j q hjq1 R
  have hAinv : ∀ y v, A y (Ring.inverse (A y) v) = v := fun y v =>
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hAu y)) v
  have hinvA : ∀ y v, Ring.inverse (A y) (A y v) = v := fun y v =>
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hAu y)) v
  have hAic : Continuous fun y => Ring.inverse (A y) := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    obtain ⟨w, hw⟩ := hAu y
    have h1 := NormedRing.inverse_continuousAt w
    rw [hw] at h1
    exact h1.comp_of_eq hAc.continuousAt rfl
  have hAι : ∀ y w, A y (coordinateInclusion j q w) =
      coordinateInclusion (j + 1) q (fderiv ℝ a y w) := fun y w =>
    stereoColumns_coordinateInclusion j hjq1 R y w
  set e : 𝔼 q := coordinateInclusion (j + 1) q (pole j) with he
  have hAe : ∀ y, A y e = coordinateInclusion (j + 1) q (a y) := fun y =>
    stereoColumns_pole j hjq1 R y
  have hJa : ∀ x, J (coordinateInclusion (j + 1) q x) = coordinateInclusion (j + 1) n x :=
    fun x => DFunLike.congr_fun hJι x
  set cst : ℝ := (R ^ 2 - 1) / (R ^ 2 + 1) with hcst
  have hcst1 : cst < 1 := by
    rw [hcst, div_lt_one (by positivity)]
    linarith
  have hσ1 : ∀ x : Sphere (j + 1), lastCoord j x ≤ cst →
      unstereo j R x ∈ closedBall (0 : 𝔼 j) 1 ∧ a (unstereo j R x) = x := by
    intro x hx
    have hx1 : lastCoord j x < 1 := hx.trans_lt hcst1
    have hxn := mem_sphere_zero_iff_norm.1 x.2
    exact ⟨mem_closedBall_zero_iff.2 ((norm_unstereo_le_iff j hR hxn hx1).2 hx),
      stereo_unstereo j hR hxn hx1⟩
  have hcap : ∀ x : Sphere (j + 1), ¬lastCoord j x ≤ cst →
      ‖(x : 𝔼 (j + 1)) - pole j‖ < ρ := by
    intro x hx
    have hxn := mem_sphere_zero_iff_norm.1 x.2
    have h1 : ‖(x : 𝔼 (j + 1)) - pole j‖ ^ 2 = 2 - 2 * lastCoord j x := by
      rw [norm_sq_init_last, map_sub, map_sub, initCoords_single, sub_zero, lastCoord_single]
      have h2 := norm_sq_init_last (x : 𝔼 (j + 1))
      rw [hxn] at h2
      nlinarith
    have h3 : 2 - 2 * cst < ρ ^ 2 := by
      have h4 : R ^ 2 * ρ ^ 2 = 36 := by rw [← mul_pow, hRρ]; norm_num
      have h5 : 2 - 2 * cst = 4 / (R ^ 2 + 1) := by
        rw [hcst]
        field_simp
        ring
      rw [h5, div_lt_iff₀ (by positivity)]
      nlinarith [sq_pos_of_pos hρ]
    refine (pow_lt_pow_iff_left₀ (norm_nonneg _) hρ.le two_ne_zero).1 ?_
    have := not_le.1 hx
    linarith
  obtain ⟨gS, hgS⟩ : ∃ gS : I → Sphere (j + 1) → 𝔼 n, gS = fun s => capMap j R (P s) :=
    ⟨_, rfl⟩
  obtain ⟨ψS, hψS⟩ : ∃ ψS : I → Sphere (j + 1) → 𝔼 q →L[ℝ] 𝔼 n,
      ψS = fun s => capFrames j hR (φ'' s) (fun y => Ring.inverse (A y)) J := ⟨_, rfl⟩
  have hgS1 : ∀ s (x : Sphere (j + 1)), lastCoord j x ≤ cst → gS s x = P s (unstereo j R x) :=
      fun s x hx => by
    rw [hgS]
    exact ite_eq_left (hcst ▸ hx)
  have hgS2 : ∀ s (x : Sphere (j + 1)), ¬lastCoord j x ≤ cst →
      gS s x = coordinateInclusion (j + 1) n x := fun s x hx => by
    rw [hgS]
    exact ite_eq_right (hcst ▸ hx)
  have hψS1 : ∀ s (x : Sphere (j + 1)) (hx : lastCoord j x ≤ cst), ψS s x =
      φ'' s ⟨unstereo j R x, (hσ1 x hx).1⟩ ∘L Ring.inverse (A (unstereo j R x)) := fun s x hx => by
    rw [hψS]
    exact dite_eq_left (hcst ▸ hx)
  have hψS2 : ∀ s (x : Sphere (j + 1)), ¬lastCoord j x ≤ cst → ψS s x = J := fun s x hx => by
    rw [hψS]
    exact dite_eq_right (hcst ▸ hx)
  have hψι : ∀ s x, ψS s x (coordinateInclusion (j + 1) q x) =
      if lastCoord j x ≤ cst then u s (unstereo j R x) else coordinateInclusion (j + 1) n x := by
    intro s x
    by_cases hx : lastCoord j x ≤ cst
    · rw [hψS1 _ _ hx, ite_eq_left hx]
      have h1 : Ring.inverse (A (unstereo j R x)) (coordinateInclusion (j + 1) q x) = e := by
        rw [← (hσ1 x hx).2]
        rw [(hσ1 x hx).2]
        have h2 := hinvA (unstereo j R x) e
        rwa [hAe, (hσ1 x hx).2] at h2
      rw [ContinuousLinearMap.comp_apply, h1, hφ''e]
    · rw [hψS2 _ _ hx, ite_eq_right hx]
      exact hJa x
  have hψSi : ∀ s x, Injective (ψS s x) := by
    intro s x
    by_cases hx : lastCoord j x ≤ cst
    · rw [hψS1 _ _ hx]
      refine (hφ''i _ _).comp fun v₁ v₂ h12 => ?_
      exact (hAinv _ v₁).symm.trans ((congrArg (A (unstereo j R x)) h12).trans (hAinv _ v₂))
    · rw [hψS2 _ _ hx]
      exact hJi
  have hψSc : Continuous fun w : I × Sphere (j + 1) => ψS w.1 w.2 := by
    rw [hψS]
    refine continuous_capFrames j hR φ'' hφ''c (fun y => Ring.inverse (A y)) hAic J fun s y hy => ?_
    rw [hφ''S s y hy]
    ext1 z
    exact congrArg J (hAinv _ z)
  have hgSs : SmoothFamily (fun s => radial (gS s)) ({0}ᶜ : Set (𝔼 (j + 1))) := by
    rw [hgS]
    exact smoothFamily_sphereGlue hR hη₂0 P hP hPf
  have huSs := smoothFamily_sphereGlue hR hη₂0 u hus huf
  have hψSs : SmoothFamily (fun s => radial fun x : Sphere (j + 1) =>
      ψS s x (coordinateInclusion (j + 1) q x)) ({0}ᶜ : Set (𝔼 (j + 1))) := by
    have : (fun s => radial fun x : Sphere (j + 1) => ψS s x (coordinateInclusion (j + 1) q x)) =
        fun s => radial fun x : Sphere (j + 1) =>
          if lastCoord j x ≤ cst then u s (unstereo j R x) else coordinateInclusion (j + 1) n x := by
      funext s
      exact congrArg radial (funext fun x => hψι s x)
    rw [this]
    exact huSs
  have hderiv : ∀ s (x : Sphere (j + 1)) (w : 𝔼 (j + 1)), inner ℝ (x : 𝔼 (j + 1)) w = (0 : ℝ) →
      fderiv ℝ (radial (gS s)) x w = ψS s x (coordinateInclusion (j + 1) q w) := by
    intro s x w hw
    have hx0 := Sphere.ne_zero x
    have hrx : retraction (x : 𝔼 (j + 1)) = x := retraction_of_mem x.2
    have hDr : fderiv ℝ retraction (x : 𝔼 (j + 1)) w = w := by
      rw [fderiv_retraction x.2, hw, zero_smul, sub_zero]
    have hrd : DifferentiableAt ℝ retraction (x : 𝔼 (j + 1)) :=
      (contDiffAt_retraction hx0).differentiableAt (by simp)
    have hradv : ∀ z : 𝔼 (j + 1), z ≠ 0 → radial (gS s) z =
        if lastCoord j (retraction z) ≤ cst then P s (unstereo j R (retraction z))
        else coordinateInclusion (j + 1) n (retraction z) := by
      intro z hz
      have hm : retraction z ∈ sphere (0 : 𝔼 (j + 1)) 1 :=
        mem_sphere_zero_iff_norm.2 (norm_retraction hz)
      refine (Subtype.val_injective.extend_apply (gS s) _ (⟨_, hm⟩ : Sphere (j + 1))).trans ?_
      rw [hgS]
      rfl
    have hlc : ContinuousAt (fun z : 𝔼 (j + 1) => lastCoord j (retraction z)) x :=
      (lastCoord j).continuous.continuousAt.comp hrd.continuousAt
    by_cases hx : lastCoord j x ≤ cst
    · have hx1 : lastCoord j x < 1 := hx.trans_lt hcst1
      set y : 𝔼 j := unstereo j R x with hy
      have hev : ∀ᶠ z in 𝓝 (x : 𝔼 (j + 1)), z ≠ 0 ∧ lastCoord j (retraction z) < 1 := by
        refine Filter.Eventually.and (isOpen_compl_singleton.mem_nhds hx0) (hlc.eventually_lt_const ?_)
        change lastCoord j (retraction (x : 𝔼 (j + 1))) < 1
        rwa [hrx]
      have h1 : radial (gS s) =ᶠ[𝓝 (x : 𝔼 (j + 1))] P s ∘ (unstereo j R ∘ retraction) := by
        filter_upwards [hev] with z hz
        rw [hradv z hz.1]
        split_ifs with h
        · rfl
        have hn := norm_retraction (k := j + 1) hz.1
        have h2 : 1 < ‖unstereo j R (retraction z)‖ := not_le.1 fun hle =>
          h ((norm_unstereo_le_iff j hR hn hz.2).1 hle)
        change _ = P s (unstereo j R (retraction z))
        rw [hPf s _ (by linarith),
          show a (unstereo j R (retraction z)) = retraction z from stereo_unstereo j hR hn hz.2]
      have hσd : DifferentiableAt ℝ (unstereo j R ∘ retraction) (x : 𝔼 (j + 1)) := by
        refine DifferentiableAt.comp _ ?_ hrd
        rw [hrx]
        exact (contDiffAt_unstereo j hR hx1).differentiableAt (by simp)
      have h2 : (a ∘ (unstereo j R ∘ retraction)) =ᶠ[𝓝 (x : 𝔼 (j + 1))] retraction := by
        filter_upwards [hev] with z hz
        exact stereo_unstereo j hR (norm_retraction hz.1) hz.2
      set t : 𝔼 j := fderiv ℝ (unstereo j R ∘ retraction) x w with ht
      have hσx : (unstereo j R ∘ retraction) (x : 𝔼 (j + 1)) = y := by
        rw [comp_apply, hrx]
      have h3 : fderiv ℝ a y t = w := by
        have h4 := h2.fderiv_eq (𝕜 := ℝ)
        rw [fderiv_comp _ (had _) hσd, hσx] at h4
        have h5 := DFunLike.congr_fun h4 w
        rw [ContinuousLinearMap.comp_apply, hDr] at h5
        exact h5
      have hH1d : DifferentiableAt ℝ (P s) ((unstereo j R ∘ retraction) (x : 𝔼 (j + 1))) :=
        (hP.contDiffAt s _ (mem_univ _)).differentiableAt (by simp)
      have h6 : fderiv ℝ (radial (gS s)) x w = fderiv ℝ (P s) y t := by
        rw [h1.fderiv_eq, fderiv_comp _ hH1d hσd, ContinuousLinearMap.comp_apply, hσx]
      have h7 : Ring.inverse (A y) (coordinateInclusion (j + 1) q w) =
          coordinateInclusion j q t := by
        rw [← h3, ← hAι, hinvA]
      rw [h6]
      rw [hψS1 _ _ hx]
      exact (hφ''ι s ⟨y, (hσ1 x hx).1⟩ t).symm.trans
        (congrArg (φ'' s ⟨y, (hσ1 x hx).1⟩) h7.symm)
    · have hev : ∀ᶠ z in 𝓝 (x : 𝔼 (j + 1)), z ≠ 0 ∧ cst < lastCoord j (retraction z) := by
        refine Filter.Eventually.and (isOpen_compl_singleton.mem_nhds hx0) (hlc.eventually_const_lt ?_)
        change cst < lastCoord j (retraction (x : 𝔼 (j + 1)))
        rw [hrx]
        exact not_le.1 hx
      have h1 : radial (gS s) =ᶠ[𝓝 (x : 𝔼 (j + 1))]
          coordinateInclusion (j + 1) n ∘ retraction := by
        filter_upwards [hev] with z hz
        rw [hradv z hz.1, ite_eq_right (not_le.2 hz.2)]
        rfl
      rw [h1.fderiv_eq, ((coordinateInclusion (j + 1) n).hasFDerivAt.comp _
        hrd.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply, hDr]
      rw [hψS2 _ _ hx]
      exact (hJa w).symm
  obtain ⟨Y, hY⟩ := exists_sphereData gS ψS hjq hψSc hψSi hgSs hψSs hderiv
  have hYg0 : gS 0 = fun x : Sphere (j + 1) => F x := by
    funext x
    by_cases hx : lastCoord j x ≤ cst
    · rw [hgS1 _ _ hx]
      rw [hP0 ⟨_, (hσ1 x hx).1⟩]
      exact congrArg F (hσ1 x hx).2
    · rw [hgS2 _ _ hx]
      exact (hFρ x (hcap x hx)).symm
  have hYψ0 : ∀ x, ψS 0 x = ψ x := by
    intro x
    by_cases hx : lastCoord j x ≤ cst
    · rw [hψS1 _ _ hx]
      have h2 : (⟨a (unstereo j R x), haS _⟩ : Sphere (j + 1)) = x := Subtype.ext (hσ1 x hx).2
      have h3 : φ'' 0 ⟨unstereo j R x, (hσ1 x hx).1⟩ = ψ x ∘L A (unstereo j R x) :=
        (hφ''0 _).trans (congrArg (fun z => ψ z ∘L A (unstereo j R x)) h2)
      rw [h3]
      ext1 z
      exact congrArg (ψ x) (hAinv _ z)
    · rw [hψS2 _ _ hx]
      exact (hψρ x (hcap x hx)).symm
  have hYg1 : gS 1 = fun x : Sphere (j + 1) => coordinateInclusion (j + 1) n x := by
    funext x
    by_cases hx : lastCoord j x ≤ cst
    · rw [hgS1 _ _ hx]
      rw [hP1 ⟨_, (hσ1 x hx).1⟩]
      exact congrArg (coordinateInclusion (j + 1) n) (hσ1 x hx).2
    · rw [hgS2 _ _ hx]
  have hYψ1 : ∀ x, ψS 1 x = J := by
    intro x
    by_cases hx : lastCoord j x ≤ cst
    · rw [hψS1 _ _ hx]
      rw [hφ''1]
      ext1 z
      exact congrArg J (hAinv _ z)
    · rw [hψS2 _ _ hx]
  let z : TransversalDisk (j + 1) q n := ⟨(flatImm hkn, ⟨ContinuousMap.const _ J, fun _ => hJi⟩),
    fun x => by
      change J ∘L coordinateInclusion (j + 1) q = (flatImm hkn).deriv x
      rw [hJι, (flatImm hkn).deriv_eq_fderiv (coordinateInclusion (j + 1) n).contDiff
        (fun _ => rfl) x, (coordinateInclusion (j + 1) n).fderiv]⟩
  have h0 : Y 0 = Y₀ := TransversalSphere.ext_of_data _ _ ((hY 0).1.trans (hYg0.trans hY₀g.symm))
    fun x => ((hY 0).2 x).trans ((hYψ0 x).trans (hY₀ψ x).symm)
  have h1 : Y 1 = transversalRestriction z := TransversalSphere.ext_of_data _ _
    ((hY 1).1.trans hYg1) fun x => ((hY 1).2 x).trans (hYψ1 x)
  exact ⟨z, ⟨⟨Y, h0, h1⟩⟩⟩

theorem exists_capRetraction {k : ℕ} {p : 𝔼 k} (hp : ‖p‖ = 1) {ρ : ℝ} (hρ : 0 < ρ)
    (hρ1 : ρ ≤ 1) :
    ∃ r : C(Disk k, Disk k), (∀ x : Sphere k, r (sphereToDisk x) = sphereToDisk x) ∧
      ∀ x : Disk k, ‖(x : 𝔼 k) - p‖ < ρ / 3 →
        (r x : 𝔼 k) = ‖(x : 𝔼 k)‖⁻¹ • (x : 𝔼 k) ∧
        (r x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 ∧ ‖(r x : 𝔼 k) - p‖ < ρ := by
  have hμ01 : ∀ x : 𝔼 k, 1 - radialCutoff p ρ x ∈ Icc (0 : ℝ) 1 := fun x => by
    have := radialStep_mem_Icc (‖x - p‖ / ρ)
    exact ⟨sub_nonneg.2 this.2, sub_le_self _ this.1⟩
  have hd0 : ∀ x ∈ closedBall (0 : 𝔼 k) 1,
      0 < 1 - (1 - radialCutoff p ρ x) * (1 - ‖x‖) ∧
      ‖x‖ ≤ 1 - (1 - radialCutoff p ρ x) * (1 - ‖x‖) := by
    intro x hx
    have h1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.1 hx
    have h2 : ‖x‖ ≤ 1 - (1 - radialCutoff p ρ x) * (1 - ‖x‖) := by
      have := mul_le_of_le_one_left (sub_nonneg.2 h1) (hμ01 x).2
      linarith
    refine ⟨?_, h2⟩
    rcases eq_or_lt_of_le (norm_nonneg x) with h0 | h0
    · have hx0 : x = 0 := norm_eq_zero.1 h0.symm
      have h3 : radialCutoff p ρ x = 1 := radialCutoff_eq_one hρ (by
        rw [hx0, zero_sub, norm_neg, hp]
        exact hρ1)
      rw [h3, sub_self, zero_mul, sub_zero]
      exact one_pos
    · exact h0.trans_le h2
  have hmem : ∀ x : Disk k,
      (1 - (1 - radialCutoff p ρ (x : 𝔼 k)) * (1 - ‖(x : 𝔼 k)‖))⁻¹ • (x : 𝔼 k) ∈
        closedBall (0 : 𝔼 k) 1 := by
    intro x
    have h1 := hd0 x x.2
    rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg h1.1.le,
      inv_mul_le_iff₀ h1.1, mul_one]
    exact h1.2
  have hcut : Continuous fun x : Disk k => radialCutoff p ρ (x : 𝔼 k) :=
    (contDiff_radialCutoff (p := p) hρ (n := 1)).continuous.comp continuous_subtype_val
  have hn : Continuous fun x : Disk k => ‖(x : 𝔼 k)‖ := continuous_norm.comp continuous_subtype_val
  have hdc : Continuous fun x : Disk k =>
      1 - (1 - radialCutoff p ρ (x : 𝔼 k)) * (1 - ‖(x : 𝔼 k)‖) :=
    continuous_const.sub ((continuous_const.sub hcut).mul (continuous_const.sub hn))
  have hc : Continuous fun x : Disk k =>
      (1 - (1 - radialCutoff p ρ (x : 𝔼 k)) * (1 - ‖(x : 𝔼 k)‖))⁻¹ • (x : 𝔼 k) :=
    (hdc.inv₀ fun x => (hd0 x x.2).1.ne').smul continuous_subtype_val
  refine ⟨⟨fun x => ⟨_, hmem x⟩, hc.subtype_mk _⟩, fun x => ?_, fun x hx => ?_⟩
  · refine Subtype.ext ?_
    change (1 - (1 - radialCutoff p ρ (x : 𝔼 k)) * (1 - ‖(x : 𝔼 k)‖))⁻¹ • (x : 𝔼 k) = x
    rw [mem_sphere_zero_iff_norm.1 x.2, sub_self, mul_zero, sub_zero, inv_one, one_smul]
  · have h1 : radialCutoff p ρ (x : 𝔼 k) = 0 := radialCutoff_eq_zero hρ hx.le
    have hx0 : (x : 𝔼 k) ≠ 0 := by
      intro h
      rw [h, zero_sub, norm_neg, hp] at hx
      linarith
    have h2 : (1 - (1 - radialCutoff p ρ (x : 𝔼 k)) * (1 - ‖(x : 𝔼 k)‖))⁻¹ • (x : 𝔼 k) =
        ‖(x : 𝔼 k)‖⁻¹ • (x : 𝔼 k) := by
      rw [h1, sub_zero, one_mul, sub_sub_cancel]
    have h3 : ‖‖(x : 𝔼 k)‖⁻¹ • (x : 𝔼 k) - x‖ ≤ ‖(x : 𝔼 k) - p‖ := by
      have hxn : 0 < ‖(x : 𝔼 k)‖ := norm_pos_iff.2 hx0
      have h4 : 1 ≤ ‖(x : 𝔼 k)‖⁻¹ := (one_le_inv₀ hxn).2 (mem_closedBall_zero_iff.1 x.2)
      have h5 : ‖(x : 𝔼 k)‖⁻¹ • (x : 𝔼 k) - x = (‖(x : 𝔼 k)‖⁻¹ - 1) • (x : 𝔼 k) := by
        rw [sub_smul, one_smul]
      have h6 := norm_sub_norm_le p (x : 𝔼 k)
      rw [hp, norm_sub_rev] at h6
      rw [h5, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h4), sub_mul,
        inv_mul_cancel₀ hxn.ne', one_mul]
      exact h6
    refine ⟨h2, ?_, ?_⟩
    · change (1 - (1 - radialCutoff p ρ (x : 𝔼 k)) * (1 - ‖(x : 𝔼 k)‖))⁻¹ • (x : 𝔼 k) ∈
        sphere (0 : 𝔼 k) 1
      rw [h2]
      exact mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (𝕜 := ℝ) hx0)
    · change ‖(1 - (1 - radialCutoff p ρ (x : 𝔼 k)) * (1 - ‖(x : 𝔼 k)‖))⁻¹ • (x : 𝔼 k) - p‖ < ρ
      rw [h2]
      have h7 := norm_sub_le_norm_sub_add_norm_sub (‖(x : 𝔼 k)‖⁻¹ • (x : 𝔼 k)) (x : 𝔼 k) p
      linarith

theorem joined_of_normalized {j : ℕ} (hjn : j + 1 < n) (hjq : j + 1 < q)
    {F : 𝔼 (j + 1) → 𝔼 n} {Ω : Set (𝔼 (j + 1))} (hΩ : IsOpen Ω)
    (hSΩ : sphere (0 : 𝔼 (j + 1)) 1 ⊆ Ω) (hF : ContDiffOn ℝ ∞ F Ω)
    (ψ : C(Sphere (j + 1), 𝔼 q →L[ℝ] 𝔼 n)) (hψ : ∀ x, Injective (ψ x))
    (hd : ∀ (x : Sphere (j + 1)) w, fderiv ℝ F x w = ψ x (coordinateInclusion (j + 1) q w))
    {J : 𝔼 q →L[ℝ] 𝔼 n} (hJi : Injective J)
    (hJι : J ∘L coordinateInclusion (j + 1) q = coordinateInclusion (j + 1) n)
    {ρ : ℝ} (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hFρ : ∀ x : 𝔼 (j + 1), ‖x - pole j‖ < ρ → F x = coordinateInclusion (j + 1) n x)
    (hψρ : ∀ x : Sphere (j + 1), ‖(x : 𝔼 (j + 1)) - pole j‖ < ρ → ψ x = J)
    (Ψ : C(Disk (j + 1), 𝔼 q →L[ℝ] 𝔼 n)) (hΨ : ∀ x, Injective (Ψ x))
    (hΨψ : ∀ x, Ψ (sphereToDisk x) = ψ x)
    (Y₀ : TransversalSphere (j + 1) q n) (hY₀g : Y₀.1.1.g = fun x : Sphere (j + 1) => F x)
    (hY₀ψ : ∀ x, Y₀.1.2.1 x = ψ x) :
    ∃ z : TransversalDisk (j + 1) q n, Joined Y₀ (transversalRestriction z) := by
  classical
  have hkn : j + 1 < n := hjn
  have hFat : ∀ x ∈ sphere (0 : 𝔼 (j + 1)) 1, ContDiffAt ℝ ∞ F x := fun x hx =>
    hF.contDiffAt (hΩ.mem_nhds (hSΩ hx))
  set R : ℝ := 6 / ρ with hRdef
  have hR : R ≠ 0 := by positivity
  have hRρ : R * ρ = 6 := div_mul_cancel₀ 6 hρ.ne'
  set a : 𝔼 j → 𝔼 (j + 1) := stereo j R with ha
  have haS : ∀ y, a y ∈ sphere (0 : 𝔼 (j + 1)) 1 := fun y =>
    mem_sphere_zero_iff_norm.2 (norm_stereo j R y)
  have has : ContDiff ℝ ∞ a := contDiff_stereo j R
  have hnear : ∀ y : 𝔼 j, 1 / 2 ≤ ‖y‖ → ‖a y - pole j‖ < 2 * ρ / 3 := by
    intro y hy
    have h1 : 9 ≤ R ^ 2 * ‖y‖ ^ 2 * ρ ^ 2 := by
      rw [show R ^ 2 * ‖y‖ ^ 2 * ρ ^ 2 = (R * ρ) ^ 2 * ‖y‖ ^ 2 by ring, hRρ]
      nlinarith
    have h2 : ‖a y - pole j‖ ^ 2 < (2 * ρ / 3) ^ 2 := by
      rw [ha, norm_stereo_sub_pole, div_lt_iff₀ (by positivity)]
      nlinarith [sq_pos_of_pos hρ]
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
  have hrim : ∀ y : 𝔼 j, ‖y‖ = 1 → ‖a y - pole j‖ < ρ / 3 := by
    intro y hy
    have h2 : ‖a y - pole j‖ ^ 2 < (ρ / 3) ^ 2 := by
      rw [ha, norm_stereo_sub_pole, hy, one_pow, mul_one, div_lt_iff₀ (by positivity)]
      have h3 : R ^ 2 * ρ ^ 2 = 36 := by rw [← mul_pow, hRρ]; norm_num
      nlinarith [sq_pos_of_pos hρ]
    exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2
  have hFa : ∀ y : 𝔼 j, 1 / 2 ≤ ‖y‖ → F (a y) = coordinateInclusion (j + 1) n (a y) :=
    fun y hy => hFρ _ ((hnear y hy).trans (by linarith))
  have hψa : ∀ y : 𝔼 j, 1 / 2 ≤ ‖y‖ → ψ ⟨a y, haS y⟩ = J :=
    fun y hy => hψρ _ ((hnear y hy).trans (by linarith : 2 * ρ / 3 < ρ))
  set g : 𝔼 j → 𝔼 n := fun y => F (a y) with hg
  set f : 𝔼 j → 𝔼 n := fun y => coordinateInclusion (j + 1) n (a y) with hf
  have hgs : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun y =>
    (hFat _ (haS y)).comp y has.contDiffAt
  have hfs : ContDiff ℝ ∞ f := (coordinateInclusion (j + 1) n).contDiff.comp has
  have had : ∀ y, DifferentiableAt ℝ a y := fun y => has.differentiable (by simp) y
  have hDg : ∀ y u, fderiv ℝ g y u =
      ψ ⟨a y, haS y⟩ (coordinateInclusion (j + 1) q (fderiv ℝ a y u)) := by
    intro y u
    have h1 := fderiv_comp y ((hFat _ (haS y)).differentiableAt (by simp)) (had y)
    change fderiv ℝ (F ∘ a) y u = _
    rw [h1, ContinuousLinearMap.comp_apply]
    exact hd ⟨a y, haS y⟩ _
  have hDf : ∀ y u, fderiv ℝ f y u = coordinateInclusion (j + 1) n (fderiv ℝ a y u) := by
    intro y u
    have h1 := (coordinateInclusion (j + 1) n).hasFDerivAt.comp y (had y).hasFDerivAt
    change fderiv ℝ (coordinateInclusion (j + 1) n ∘ a) y u = _
    rw [h1.fderiv, ContinuousLinearMap.comp_apply]
  have hDai : ∀ y, Injective (fderiv ℝ a y) := by
    intro y u v huv
    have h1 : ∀ w, stereoFrame j R y (coordinateInclusion j (j + 1) w) = fderiv ℝ a y w :=
      fun w => DFunLike.congr_fun (adjoinColumn_comp _ _) w
    refine coordinateInclusion_injective (Nat.lt_succ_self j) (injective_stereoFrame j hR y ?_)
    rw [h1, h1, huv]
  have hgi : ∀ y, Injective (fderiv ℝ g y) := fun y u v huv => by
    rw [hDg, hDg] at huv
    exact hDai y (coordinateInclusion_injective hjq (hψ _ huv))
  have hfi : ∀ y, Injective (fderiv ℝ f y) := fun y u v huv => by
    rw [hDf, hDf] at huv
    exact hDai y (coordinateInclusion_injective hjn huv)
  have hjn' : j < n := by omega
  let gD : DiskImm j n := ⟨fun y => g y, g, hgs, fun _ => rfl, fun y _ => hgi y⟩
  let fD : DiskImm j n := ⟨fun y => f y, f, hfs, fun _ => rfl, fun y _ => hfi y⟩
  have hgD : ∀ y : Disk j, gD.deriv y = fderiv ℝ g y :=
    gD.deriv_eq_fderiv hgs fun _ => rfl
  have hfD : ∀ y : Disk j, fD.deriv y = fderiv ℝ f y :=
    fD.deriv_eq_fderiv hfs fun _ => rfl
  have hgf : ∀ y ∈ sphere (0 : 𝔼 j) 1, g =ᶠ[𝓝 y] f := by
    intro y hy
    have h1 : 1 / 2 < ‖y‖ := by
      rw [mem_sphere_zero_iff_norm.1 hy]
      norm_num
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h1] with z hz
    exact hFa z (le_of_lt hz)
  have hjq1 : j + 1 ≤ q := hjq.le
  set A : 𝔼 j → 𝔼 q →L[ℝ] 𝔼 q := stereoColumns j q hjq1 R with hA
  have hAi : ∀ y, Injective (A y) := injective_stereoColumns j hjq hR
  have hAu : ∀ y, IsUnit (A y) := fun y => ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨hAi y, (LinearMap.injective_iff_surjective (f := (A y : 𝔼 q →ₗ[ℝ] 𝔼 q))).1 (hAi y)⟩
  have hAc : Continuous A := continuous_stereoColumns j q hjq1 R
  have hAinv : ∀ y v, A y (Ring.inverse (A y) v) = v := fun y v =>
    DFunLike.congr_fun (Ring.mul_inverse_cancel _ (hAu y)) v
  have hinvA : ∀ y v, Ring.inverse (A y) (A y v) = v := fun y v =>
    DFunLike.congr_fun (Ring.inverse_mul_cancel _ (hAu y)) v
  have hAic : Continuous fun y => Ring.inverse (A y) := by
    refine continuous_iff_continuousAt.2 fun y => ?_
    obtain ⟨u, hu⟩ := hAu y
    have h1 := NormedRing.inverse_continuousAt u
    rw [hu] at h1
    exact h1.comp_of_eq hAc.continuousAt rfl
  obtain ⟨ρm, hρS, hρm⟩ := exists_capRetraction (norm_pole j) hρ hρ1
  have hρJ : ∀ x : Disk (j + 1), ‖(x : 𝔼 (j + 1)) - pole j‖ < ρ / 3 → Ψ (ρm x) = J := by
    intro x hx
    obtain ⟨-, hmem, hclose⟩ := hρm x hx
    have h2 : ρm x = sphereToDisk ⟨(ρm x : 𝔼 (j + 1)), hmem⟩ := rfl
    rw [h2, hΨψ]
    exact hψρ _ hclose
  have hchord : ∀ (s : I) (y : 𝔼 j), (1 - (s : ℝ)) • a y + (s : ℝ) • pole j ∈
      closedBall (0 : 𝔼 (j + 1)) 1 := fun s y =>
    convex_closedBall (0 : 𝔼 (j + 1)) 1 (sphere_subset_closedBall (haS y))
      (mem_closedBall_zero_iff.2 (norm_pole j).le) (sub_nonneg.2 s.2.2) s.2.1 (sub_add_cancel 1 _)
  set c : C(I × Disk j, Disk (j + 1)) := ⟨fun w => ⟨_, hchord w.1 w.2⟩, Continuous.subtype_mk
    (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
      (has.continuous.comp (continuous_subtype_val.comp continuous_snd))).add
      ((continuous_subtype_val.comp continuous_fst).smul continuous_const)) _⟩ with hcd
  set Φ : C(I × Disk j, 𝔼 q →L[ℝ] 𝔼 n) := ⟨fun w => Ψ (ρm (c w)) ∘L A w.2,
    (Ψ.continuous.comp (ρm.continuous.comp c.continuous)).clm_comp
      (hAc.comp (continuous_subtype_val.comp continuous_snd))⟩ with hΦd
  have hΦi : ∀ w, Injective (Φ w) := fun w => (hΨ _).comp (hAi _)
  have hc0 : ∀ y : Disk j, ρm (c (0, y)) = sphereToDisk ⟨a y, haS y⟩ := by
    intro y
    have h1 : c (0, y) = sphereToDisk ⟨a y, haS y⟩ := by
      refine Subtype.ext ?_
      change (1 - ((0 : I) : ℝ)) • a y + ((0 : I) : ℝ) • pole j = a y
      rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
    rw [h1, hρS]
  have hΦ0 : ∀ y : Disk j, Φ (0, y) = ψ ⟨a y, haS y⟩ ∘L A y := fun y => by
    change Ψ (ρm (c (0, y))) ∘L A y = _
    rw [hc0, hΨψ]
  have hpoleS : pole j ∈ sphere (0 : 𝔼 (j + 1)) 1 := mem_sphere_zero_iff_norm.2 (norm_pole j)
  have hΦ1 : ∀ y : Disk j, Φ (1, y) = J ∘L A y := fun y => by
    change Ψ (ρm (c (1, y))) ∘L A y = _
    rw [hρJ _ (by
      change ‖(1 - ((1 : I) : ℝ)) • a y + ((1 : I) : ℝ) • pole j - pole j‖ < ρ / 3
      rw [Set.Icc.coe_one, sub_self, zero_smul, one_smul, zero_add, sub_self, norm_zero]
      positivity)]
  have hΦS : ∀ s (y : Disk j), (y : 𝔼 j) ∈ sphere (0 : 𝔼 j) 1 → Φ (s, y) = Φ (1, y) := by
    intro s y hy
    rw [hΦ1]
    change Ψ (ρm (c (s, y))) ∘L A y = _
    rw [hρJ]
    change ‖(1 - (s : ℝ)) • a y + (s : ℝ) • pole j - pole j‖ < ρ / 3
    have h1 : (1 - (s : ℝ)) • a y + (s : ℝ) • pole j - pole j =
        (1 - (s : ℝ)) • (a y - pole j) := by module
    rw [h1, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 s.2.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ s.2.1)).trans_lt
      (hrim y (mem_sphere_zero_iff_norm.1 hy))
  have hAι : ∀ y u, A y (coordinateInclusion j q u) =
      coordinateInclusion (j + 1) q (fderiv ℝ a y u) := fun y u =>
    stereoColumns_coordinateInclusion j hjq1 R y u
  obtain ⟨h, φ, hφi, hh0, hh1, hφ0, hφ1, hφι, hhS, hφS⟩ := exists_disk_path hjn hjq gD fD
    (fun y hy => by
      have h1 := hgf y hy
      exact ⟨h1.eq_of_nhds, by rw [hgD, hfD]; exact h1.fderiv_eq⟩)
    Φ hΦi
    (fun y => by
      ext1 u
      change Φ (0, y) (coordinateInclusion j q u) = gD.deriv y u
      rw [hΦ0, hgD, hDg, ContinuousLinearMap.comp_apply, hAι])
    (fun y => by
      ext1 u
      change Φ (1, y) (coordinateInclusion j q u) = fD.deriv y u
      rw [hΦ1, hfD, hDf, ContinuousLinearMap.comp_apply, hAι]
      exact DFunLike.congr_fun hJι _)
    hΦS
  obtain ⟨η, H, D, hη0, hη1, hHs, hHf, hH0, hH1, hDi, hD0, hD1, hDc0, hDc1, hDS⟩ :=
    exists_relative_smoothing h (g := g) (f := f) hfs (fun y _ => hfi y)
      (fun y => by rw [hh0]) hgs (fun y => by rw [hh1]) hgf
      (fun s y hy => by
        have h1 := hhS s y hy
        exact ⟨h1.1, h1.2.trans (hfD y)⟩)
  have : CompactSpace (Disk j) := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  obtain ⟨U, hUc, hUi, hUA, hU0, hUconst⟩ := exists_frameTransport
    (Z := I × Disk j) (fun w => D (w.2, w.1.1, w.1.2))
    (D.continuous.comp (continuous_snd.prodMk ((continuous_fst.comp continuous_fst).prodMk
      (continuous_snd.comp continuous_fst)))) fun w => hDi _
  set φ' : I → Disk j → 𝔼 q →L[ℝ] 𝔼 n := fun s y => U ((s, y), 1) ∘L φ (s, y) with hφ'
  have hφ'c : Continuous fun w : I × Disk j => φ' w.1 w.2 :=
    (hUc.comp (continuous_id.prodMk continuous_const)).clm_comp φ.continuous
  have hφ'i : ∀ s y, Injective (φ' s y) := fun s y => (hUi _).comp (hφi _)
  have hφ'ι : ∀ s (y : Disk j), φ' s y ∘L coordinateInclusion j q = fderiv ℝ (H 1 s) y := by
    intro s y
    change (U ((s, y), 1) ∘L φ (s, y)) ∘L coordinateInclusion j q = _
    rw [ContinuousLinearMap.comp_assoc, hφι, ← hD0, hUA (s, y) 1, hD1]
  have hφ'const : ∀ s (y : Disk j), (∀ t, D (t, s, y) = D (0, s, y)) → φ' s y = φ (s, y) := by
    intro s y hc'
    change U ((s, y), 1) ∘L φ (s, y) = φ (s, y)
    rw [hUconst (s, y) 1 hc', ContinuousLinearMap.id_comp]
  have hφ'0 : ∀ y : Disk j, φ' 0 y = ψ ⟨a y, haS y⟩ ∘L A y := fun y => by
    rw [hφ'const 0 y fun t => hDc0 t y, hφ0, hΦ0]
  have hφ'1 : ∀ y : Disk j, φ' 1 y = J ∘L A y := fun y => by
    rw [hφ'const 1 y fun t => hDc1 t y, hφ1, hΦ1]
  have hφ'S : ∀ s (y : Disk j), (y : 𝔼 j) ∈ sphere (0 : 𝔼 j) 1 → φ' s y = J ∘L A y := by
    intro s y hy
    rw [hφ'const s y fun t => by rw [hDS t s y hy, hDS 0 s y hy], hφS s y hy, hΦ1]
  set e : 𝔼 q := coordinateInclusion (j + 1) q (pole j) with he
  have hAe : ∀ y, A y e = coordinateInclusion (j + 1) q (a y) := fun y =>
    stereoColumns_pole j hjq1 R y
  have hJa : ∀ x, J (coordinateInclusion (j + 1) q x) = coordinateInclusion (j + 1) n x :=
    fun x => DFunLike.congr_fun hJι x
  set v : C(I × Disk j, 𝔼 n) := ⟨fun w => φ' w.1 w.2 e - f w.2,
    (hφ'c.clm_apply continuous_const).sub
      (hfs.continuous.comp (continuous_subtype_val.comp continuous_snd))⟩ with hv
  set v₀ : 𝔼 j → 𝔼 n := fun y => fderiv ℝ F (a y) (a y) - f y with hv₀
  have hv₀s : ContDiff ℝ ∞ v₀ := by
    refine (contDiff_iff_contDiffAt.2 fun y => ?_).sub hfs
    have h1 : ContDiffAt ℝ ∞ (fun y => fderiv ℝ F (a y)) y :=
      ((hFat _ (haS y)).fderiv_right (m := ∞) (mod_cast le_rfl)).comp y has.contDiffAt
    exact h1.clm_apply has.contDiffAt
  have hv₀ψ : ∀ y, v₀ y = ψ ⟨a y, haS y⟩ (coordinateInclusion (j + 1) q (a y)) - f y := by
    intro y
    simp only [hv₀]
    rw [hd ⟨a y, haS y⟩]
  obtain ⟨ε, hε, hεi⟩ : ∃ ε : ℝ, 0 < ε ∧ ∀ (w : I × Disk j) (z : 𝔼 n), ‖z‖ < ε →
      Injective ⇑(φ' w.1 w.2 +
        ContinuousLinearMap.smulRight (lastCoord j ∘L prCoords hjq1) z : 𝔼 q →L[ℝ] 𝔼 n) := by
    have h1 : ∀ᶠ z in 𝓝 (0 : 𝔼 n), ∀ w ∈ (univ : Set (I × Disk j)),
        Injective ⇑(φ' w.1 w.2 +
          ContinuousLinearMap.smulRight (lastCoord j ∘L prCoords hjq1) z : 𝔼 q →L[ℝ] 𝔼 n) := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun w _ => ?_
      have hc' : Continuous fun p : 𝔼 n × (I × Disk j) =>
          φ' p.2.1 p.2.2 + (lastCoord j ∘L prCoords hjq1).smulRight p.1 :=
        (hφ'c.comp continuous_snd).add (((ContinuousLinearMap.smulRightL ℝ (𝔼 q) (𝔼 n))
          (lastCoord j ∘L prCoords hjq1)).continuous.comp continuous_fst)
      refine hc'.continuousAt.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
      change Injective (φ' w.1 w.2 + (lastCoord j ∘L prCoords hjq1).smulRight (0 : 𝔼 n))
      have h2 : (lastCoord j ∘L prCoords hjq1).smulRight (0 : 𝔼 n) = 0 := by
        ext1 x
        simp
      rw [h2, add_zero]
      exact hφ'i _ _
    obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 h1
    exact ⟨ε, hε, fun w z hz => hb (by rwa [dist_zero_right]) w (mem_univ _)⟩
  obtain ⟨η', wc, hη'0, hη'1, hws, hw0, hw1, hwz, hwv⟩ := exists_smooth_column v hv₀s
    (fun y => by
      change φ' 0 y e - f y = v₀ y
      rw [hφ'0, hv₀ψ, ContinuousLinearMap.comp_apply, hAe])
    (fun y => by
      change φ' 1 y e - f y = 0
      rw [hφ'1, ContinuousLinearMap.comp_apply, hAe, hJa, sub_self])
    (fun s y hy => by
      change φ' s y e - f y = 0
      rw [hφ'S s y hy, ContinuousLinearMap.comp_apply, hAe, hJa, sub_self])
    (η := 1 / 2) (by norm_num) (fun y hy => by
      have h1 : 1 / 2 ≤ ‖y‖ := by linarith
      rw [hv₀ψ, hψa y h1, hJa, sub_self]) hε
  set Δ : I → Disk j → 𝔼 n := fun s y => wc s y - v (s, y) with hΔ
  set φ'' : I → Disk j → 𝔼 q →L[ℝ] 𝔼 n := fun s y =>
    φ' s y + (lastCoord j ∘L prCoords hjq1).smulRight (Δ s y) with hφ''
  have hΔc : Continuous fun w : I × Disk j => Δ w.1 w.2 :=
    (hws.continuousOn_eval.comp_continuous
      (f := fun w : I × Disk j => (w.1, (w.2 : 𝔼 j))) (by fun_prop)
      fun _ => ⟨mem_univ _, mem_univ _⟩).sub v.continuous
  have hφ''c : Continuous fun w : I × Disk j => φ'' w.1 w.2 :=
    hφ'c.add (((ContinuousLinearMap.smulRightL ℝ (𝔼 q) (𝔼 n))
      (lastCoord j ∘L prCoords hjq1)).continuous.comp hΔc)
  have hφ''i : ∀ s y, Injective (φ'' s y) := fun s y => hεi (s, y) _ (hwv s y)
  have hcoe : (lastCoord j ∘L prCoords hjq1) e = 1 := by
    change lastCoord j (prCoords hjq1 (coordinateInclusion (j + 1) q (pole j))) = 1
    rw [prCoords_coordinateInclusion, lastCoord_single]
  have hcoι : ∀ u, (lastCoord j ∘L prCoords hjq1) (coordinateInclusion j q u) = 0 := by
    intro u
    have h1 : coordinateInclusion j q u =
        coordinateInclusion (j + 1) q (coordinateInclusion j (j + 1) u) :=
      (DFunLike.congr_fun (coordinateInclusion_comp (c := q) (Nat.le_succ j)) u).symm
    change lastCoord j (prCoords hjq1 (coordinateInclusion j q u)) = 0
    rw [h1, prCoords_coordinateInclusion, lastCoord_coordinateInclusion]
  have hφ''ι : ∀ s y u, φ'' s y (coordinateInclusion j q u) = fderiv ℝ (H 1 s) y u := by
    intro s y u
    change φ' s y (coordinateInclusion j q u) +
      (lastCoord j ∘L prCoords hjq1) (coordinateInclusion j q u) • Δ s y = _
    rw [hcoι, zero_smul, add_zero]
    exact DFunLike.congr_fun (hφ'ι s y) u
  set u : I → 𝔼 j → 𝔼 n := fun s y => f y + wc s y with hu
  have hφ''e : ∀ s (y : Disk j), φ'' s y e = u s y := by
    intro s y
    change φ' s y e + (lastCoord j ∘L prCoords hjq1) e • (wc s y - (φ' s y e - f y)) = f y + wc s y
    rw [hcoe, one_smul]
    abel
  have hφ''eq : ∀ s y, Δ s y = 0 → φ'' s y = φ' s y := by
    intro s y h0
    ext1 z
    change φ' s y z + (lastCoord j ∘L prCoords hjq1) z • Δ s y = φ' s y z
    rw [h0, smul_zero, add_zero]
  have hφ''S : ∀ s (y : Disk j), (y : 𝔼 j) ∈ sphere (0 : 𝔼 j) 1 → φ'' s y = J ∘L A y := by
    intro s y hy
    rw [hφ''eq s y, hφ'S s y hy]
    have h1 : wc s y = 0 := hwz s y (by rw [mem_sphere_zero_iff_norm.1 hy]; linarith)
    change wc s y - (φ' s y e - f y) = 0
    rw [h1, hφ'S s y hy, ContinuousLinearMap.comp_apply, hAe, hJa, sub_self, sub_zero]
  have hus : SmoothFamily u univ := (SmoothFamily.of_contDiff hfs).add hws
  set η₂ : ℝ := min η η' with hη₂
  have hη₂0 : 0 < η₂ := lt_min hη0 hη'0
  have hHf₂ : ∀ s y, 1 - η₂ ≤ ‖y‖ → H 1 s y = f y := fun s y hy =>
    hHf s y (by have := min_le_left η η'; linarith)
  have huf : ∀ s y, 1 - η₂ ≤ ‖y‖ → u s y = f y := fun s y hy => by
    have h1 : wc s y = 0 := hwz s y (by have := min_le_right η η'; linarith)
    simp only [hu, h1, add_zero]
  exact joined_of_diskData hjn hjq ψ hJi hJι hρ hR hRρ hFρ hψρ (H 1) hHs u hus φ'' hφ''c hφ''i
    hη₂0 hHf₂ huf hφ''ι hφ''e (fun y => hH0 1 y) (fun y => hH1 1 y)
    (fun y => by
      have h1 : Δ 0 y = 0 := by
        change wc 0 y - (φ' 0 y e - f y) = 0
        rw [hw0, hv₀ψ, hφ'0, ContinuousLinearMap.comp_apply, hAe, sub_self]
      rw [hφ''eq 0 y h1, hφ'0])
    (fun y => by
      have h1 : Δ 1 y = 0 := by
        change wc 1 y - (φ' 1 y e - f y) = 0
        rw [hw1, hφ'1, ContinuousLinearMap.comp_apply, hAe, hJa]
        simp [hf]
      rw [hφ''eq 1 y h1, hφ'1])
    hφ''S Y₀ hY₀g hY₀ψ


theorem fderiv_radial_apply_self {k n : ℕ} (g : Sphere k → 𝔼 n) (x : Sphere k)
    (hg : DifferentiableAt ℝ (radial g) x) : fderiv ℝ (radial g) x x = 0 := by
  have hx := Sphere.ne_zero x
  have h2 : (radial g) =ᶠ[𝓝 (x : 𝔼 k)] radial g ∘ retraction := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hx] with y hy
    exact (radial_retraction g hy).symm
  have h3 : DifferentiableAt ℝ (radial g) (retraction (x : 𝔼 k)) := by
    rwa [retraction_of_mem x.2]
  have h1 : inner ℝ (x : 𝔼 k) x = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 x.2, one_pow]
  rw [h2.fderiv_eq, fderiv_comp _ h3 ((contDiffAt_retraction hx).differentiableAt (by simp)),
    ContinuousLinearMap.comp_apply, fderiv_retraction x.2, h1, one_smul, sub_self, map_zero]

theorem joined_of_serreLift {E B : Type*} [TopologicalSpace E] [TopologicalSpace B]
    {p : C(E, B)} (hp : IsSerreFibration p) {e : E} {b : B} (h : Joined (p e) b) :
    ∃ e' : E, p e' = b := by
  obtain ⟨γ⟩ := h
  obtain ⟨G, hG, -⟩ := hp 0 (ContinuousMap.const _ e)
    (γ.toContinuousMap.comp ContinuousMap.snd) fun _ => γ.source
  exact ⟨G (default, 1), (hG _).trans γ.target⟩

theorem exists_transversalDisk (hk : 1 ≤ k) (hkq : k < q) (hqn : q ≤ n) (hkn : k < n)
    (y : TransversalSphere k q n) (Ψ : C(Disk k, 𝔼 q →L[ℝ] 𝔼 n)) (hΨ : ∀ x, Injective (Ψ x))
    (hΨy : ∀ x, Ψ (sphereToDisk x) = y.1.2.1 x) :
    ∃ z : TransversalDisk k q n, transversalRestriction z = y := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  suffices h : ∃ z : TransversalDisk (j + 1) q n, Joined y (transversalRestriction z) by
    obtain ⟨z, hz⟩ := h
    exact joined_of_serreLift (isSerreFibration_transversalRestriction hkn) hz.symm
  set p : Sphere (j + 1) := ⟨pole j, mem_sphere_zero_iff_norm.2 (norm_pole j)⟩ with hp
  set g := y.1.1.g with hg
  set g' := y.1.1.g' with hg'
  set ψ : C(Sphere (j + 1), 𝔼 q →L[ℝ] 𝔼 n) := y.1.2.1 with hψ
  have hψi : ∀ x, Injective (ψ x) := y.1.2.2
  have hgr : ∀ x : 𝔼 (j + 1), x ≠ 0 → ContDiffAt ℝ ∞ (radial g) x := fun x hx =>
    y.1.1.contDiffOn_g.contDiffAt (isOpen_compl_singleton.mem_nhds hx)
  have hgr' : ∀ x : 𝔼 (j + 1), x ≠ 0 → ContDiffAt ℝ ∞ (radial g') x := fun x hx =>
    y.1.1.contDiffOn_g'.contDiffAt (isOpen_compl_singleton.mem_nhds hx)
  set F₀ : 𝔼 (j + 1) → 𝔼 n := fun x => radial g x + (‖x‖ - 1) • radial g' x with hF₀
  have hF₀s : ∀ x : 𝔼 (j + 1), x ≠ 0 → ContDiffAt ℝ ∞ F₀ x := fun x hx =>
    (hgr x hx).add (((contDiffAt_id.norm ℝ hx).sub contDiffAt_const).smul (hgr' x hx))
  have hSne : sphere (0 : 𝔼 (j + 1)) 1 ⊆ {0}ᶜ := fun x hx => Sphere.ne_zero ⟨x, hx⟩
  have hrv : ∀ (h : Sphere (j + 1) → 𝔼 n) (x : Sphere (j + 1)), radial h x = h x := by
    intro h x
    change extend Subtype.val h 0 (retraction (x : 𝔼 (j + 1))) = h x
    rw [retraction_of_mem x.2]
    exact Subtype.val_injective.extend_apply h 0 x
  have hF₀v : ∀ x : Sphere (j + 1), F₀ x = g x := by
    intro x
    simp only [hF₀, mem_sphere_zero_iff_norm.1 x.2, sub_self, zero_smul, add_zero, hrv]
  have hF₀d : ∀ (x : Sphere (j + 1)) w,
      fderiv ℝ F₀ x w = ψ x (coordinateInclusion (j + 1) q w) := by
    intro x w
    have hx := Sphere.ne_zero x
    have hn1 : ‖(x : 𝔼 (j + 1))‖ = 1 := mem_sphere_zero_iff_norm.1 x.2
    have hnd : HasFDerivAt (fun z : 𝔼 (j + 1) => ‖z‖ - 1)
        (fderiv ℝ (fun z : 𝔼 (j + 1) => ‖z‖) x) x :=
      ((contDiffAt_norm ℝ hx : ContDiffAt ℝ ∞ _ (x : 𝔼 (j + 1))).differentiableAt
        (by simp)).hasFDerivAt.sub_const 1
    have h1 := ((hgr x hx).differentiableAt (by simp)).hasFDerivAt.add
      (hnd.smul ((hgr' x hx).differentiableAt (by simp)).hasFDerivAt)
    have hndv : fderiv ℝ (fun z : 𝔼 (j + 1) => ‖z‖) x w = inner ℝ (x : 𝔼 (j + 1)) w := by
      have h2 := ((hasStrictFDerivAt_norm_sq (x : 𝔼 (j + 1))).hasFDerivAt.sqrt
        (pow_ne_zero 2 (norm_ne_zero_iff.2 hx)))
      have h3 : (fun z : 𝔼 (j + 1) => √(‖z‖ ^ 2)) = fun z => ‖z‖ :=
        funext fun z => Real.sqrt_sq (norm_nonneg z)
      rw [h3] at h2
      rw [h2.fderiv]
      simp [hn1]
    have h4 : fderiv ℝ F₀ x w = fderiv ℝ (radial g) x w +
        inner ℝ (x : 𝔼 (j + 1)) w • g' x := by
      rw [show F₀ = fun z => radial g z + (‖z‖ - 1) • radial g' z from rfl]
      rw [show (fun z => radial g z + (‖z‖ - 1) • radial g' z) =
        radial g + (fun z : 𝔼 (j + 1) => ‖z‖ - 1) • radial g' from rfl, h1.fderiv]
      simp only [add_apply, ContinuousLinearMap.smulRight_apply, hn1, sub_self,
        zero_smul, zero_add, hndv, hrv]
    have h5 := DFunLike.congr_fun (y.2 x) w
    rw [boundaryDerivative_apply] at h5
    change ψ x (coordinateInclusion (j + 1) q w) =
      fderiv ℝ (radial g) x (w - inner ℝ (x : 𝔼 (j + 1)) w • (x : 𝔼 (j + 1))) +
        inner ℝ (x : 𝔼 (j + 1)) w • g' x at h5
    rw [h4, h5, map_sub, map_smul,
      fderiv_radial_apply_self g x ((hgr x hx).differentiableAt (by simp)), smul_zero, sub_zero]
  obtain ⟨J, A, hA, hA0, hAi, hAL, hJi, hJι⟩ := exists_standardFrame hkq hqn hkn (hψi p)
  set ι := coordinateInclusion (j + 1) n with hι
  set Ft : I → 𝔼 (j + 1) → 𝔼 n := fun t x =>
    A t (F₀ x - (t : ℝ) • F₀ p) + (t : ℝ) • ι p with hFt
  set ψt : I → Sphere (j + 1) → 𝔼 q →L[ℝ] 𝔼 n := fun t x => A t ∘L ψ x with hψt
  have hF₀f : SmoothFamily (fun _ : I => F₀) ({0}ᶜ : Set (𝔼 (j + 1))) :=
    SmoothFamily.of_contDiffAt hF₀s
  have hFtf : SmoothFamily Ft ({0}ᶜ : Set (𝔼 (j + 1))) := by
    have hAf : SmoothFamily (fun (t : I) (_ : 𝔼 (j + 1)) => A t) ({0}ᶜ : Set (𝔼 (j + 1))) :=
      SmoothFamily.param (hA.comp continuous_subtype_val)
    exact (hAf.clm_apply (hF₀f.sub (SmoothFamily.param
      (continuous_subtype_val.smul continuous_const)))).add
      (SmoothFamily.param (continuous_subtype_val.smul continuous_const))
  have hFtd : ∀ t x, x ≠ 0 → ∀ w, fderiv ℝ (Ft t) x w = A t (fderiv ℝ F₀ x w) := by
    intro t x hx w
    have h1 := ((A t).hasFDerivAt.comp x ((((hF₀s x hx).differentiableAt
      (by simp)).hasFDerivAt).sub_const ((t : ℝ) • F₀ p))).add_const ((t : ℝ) • ι p)
    change fderiv ℝ (fun x => A t (F₀ x - (t : ℝ) • F₀ p) + (t : ℝ) • ι p) x w = _
    exact DFunLike.congr_fun h1.fderiv w
  obtain ⟨Y₁, hY₁⟩ := exists_germData Ft hSne hFtf ψt hkq
    (((hA.comp continuous_subtype_val).comp continuous_fst).clm_comp
      (ψ.continuous.comp continuous_snd))
    (fun t x => (hAi t).comp (hψi x)) fun t x w => by
      rw [hFtd t x (Sphere.ne_zero x), hF₀d]
      rfl
  have hY₁0 : Y₁ 0 = y := by
    refine TransversalSphere.ext_of_data _ _ ?_ fun x => ?_
    · rw [(hY₁ 0).1]
      funext x
      change A ((0 : I) : ℝ) (F₀ x - ((0 : I) : ℝ) • F₀ p) + ((0 : I) : ℝ) • ι p = g x
      rw [Set.Icc.coe_zero, hA0, zero_smul, sub_zero, zero_smul, add_zero]
      exact hF₀v x
    · rw [(hY₁ 0).2]
      change A ((0 : I) : ℝ) ∘L ψ x = ψ x
      rw [Set.Icc.coe_zero, hA0]
      rfl
  set F₁ : 𝔼 (j + 1) → 𝔼 n := Ft 1 with hF₁
  set ψ₁ : C(Sphere (j + 1), 𝔼 q →L[ℝ] 𝔼 n) := ⟨fun x => A 1 ∘L ψ x,
    continuous_const.clm_comp ψ.continuous⟩ with hψ₁
  have hψ₁i : ∀ x, Injective (ψ₁ x) := fun x => (hAi 1).comp (hψi x)
  have hF₁s : ∀ x : 𝔼 (j + 1), x ≠ 0 → ContDiffAt ℝ ∞ F₁ x := fun x hx =>
    hFtf.contDiffAt 1 x hx
  have hF₁d : ∀ (x : Sphere (j + 1)) w,
      fderiv ℝ F₁ x w = ψ₁ x (coordinateInclusion (j + 1) q w) := fun x w => by
    rw [hF₁, hFtd 1 x (Sphere.ne_zero x), hF₀d]
    rfl
  have hF₁p : F₁ p = ι p := by
    change A ((1 : I) : ℝ) (F₀ p - ((1 : I) : ℝ) • F₀ p) + ((1 : I) : ℝ) • ι p = ι p
    rw [Set.Icc.coe_one, one_smul, sub_self, map_zero, zero_add, one_smul]
  have hψ₁p : ψ₁ p = J := hAL
  have hcomp : ∀ x : Sphere (j + 1), J = ψ₁ x → ψ₁ x ∘L coordinateInclusion (j + 1) q = ι :=
    fun x h => by rw [← h, hJι]
  set Ψ₁ : C(Disk (j + 1), 𝔼 q →L[ℝ] 𝔼 n) := ⟨fun x => A 1 ∘L Ψ x,
    continuous_const.clm_comp Ψ.continuous⟩ with hΨ₁
  have hΨ₁i : ∀ x, Injective (Ψ₁ x) := fun x => (hAi 1).comp (hΨ x)
  have hΨ₁ψ : ∀ x, Ψ₁ (sphereToDisk x) = ψ₁ x := fun x =>
    congrArg (fun L => A 1 ∘L L) (hΨy x)
  have hF₁c : ContinuousOn (fderiv ℝ F₁) ({0}ᶜ : Set (𝔼 (j + 1))) :=
    fun x hx => ((hF₁s x hx).fderiv_right (m := 0) (mod_cast le_top)).continuousAt.continuousWithinAt
  set Ω : Set (𝔼 (j + 1)) := {0}ᶜ ∩ fderiv ℝ F₁ ⁻¹' {L | Injective L} with hΩ
  have hΩo : IsOpen Ω := hF₁c.isOpen_inter_preimage isOpen_compl_singleton
    ContinuousLinearMap.isOpen_injective
  have hDF₁ : ∀ x : Sphere (j + 1), fderiv ℝ F₁ x = ψ₁ x ∘L coordinateInclusion (j + 1) q :=
    fun x => ContinuousLinearMap.ext (hF₁d x)
  have hSΩ : sphere (0 : 𝔼 (j + 1)) 1 ⊆ Ω := by
    intro x hx
    refine ⟨hSne hx, ?_⟩
    change Injective (fderiv ℝ F₁ x)
    rw [hDF₁ ⟨x, hx⟩]
    exact (hψ₁i _).comp (coordinateInclusion_injective hkq)
  have hFfam : ImmersionFamily ⊤ (fun _ : Unit => ⇑ι) Ω := by
    refine ⟨fun _ => ι.contDiff.contDiffOn, fun _ x _ => ?_,
      (ι.continuous.comp continuous_snd).continuousOn, ?_⟩
    · rw [ι.fderiv]
      exact coordinateInclusion_injective hkn
    · simp only [ι.fderiv]
      exact continuousOn_const
  have hF₁Ω : ContDiffOn ℝ ∞ F₁ Ω := fun x hx => (hF₁s x hx.1).contDiffWithinAt
  have hGfam : ImmersionFamily ⊤ (fun _ : Unit => F₁) Ω :=
    ⟨fun _ => hF₁Ω, fun _ x hx => hx.2, hF₁Ω.continuousOn.comp continuousOn_snd fun q hq => hq.2,
      (hF₁c.mono inter_subset_left).comp continuousOn_snd fun q hq => hq.2⟩
  have hpΩ : (p : 𝔼 (j + 1)) ∈ Ω := hSΩ p.2
  have hdp : fderiv ℝ ι p = fderiv ℝ F₁ p := by
    rw [ι.fderiv, hDF₁, hcomp p hψ₁p.symm]
  obtain ⟨H, hH⟩ := exists_pinch_face hFfam hGfam le_top hΩo
    (ContinuousLinearMap.id ℝ (𝔼 (j + 1))) (fun _ => rfl) (fun _ => le_rfl) (p : 𝔼 (j + 1))
    (K := {(p : 𝔼 (j + 1))}) (W := Ω) (U := ∅) isCompact_singleton
    (fun x hx => by
      rw [mem_singleton_iff.1 hx, sub_self, map_zero])
    (singleton_subset_iff.2 hpΩ) hΩo (singleton_subset_iff.2 hpΩ) isOpen_empty
    (fun _ => eqOn_empty _ _)
    (fun x _ hx => by
      have : {z : 𝔼 (j + 1) | (ContinuousLinearMap.id ℝ (𝔼 (j + 1))) (z - p) = 0 ∧
          z ∉ ({(p : 𝔼 (j + 1))} : Set (𝔼 (j + 1)))} = ∅ := by
        ext z
        simp [sub_eq_zero]
      rw [this, closure_empty] at hx
      exact hx.elim)
    (fun _ x hx => by rw [mem_singleton_iff.1 hx, hF₁p])
    (fun _ x hx => by rw [mem_singleton_iff.1 hx, hdp])
  have hHf : SmoothFamily (fun t : I => H t ()) Ω := by
    have := hH.smoothFamily (SmoothFamily.of_contDiff ι.contDiff)
      (SmoothFamily.of_contDiffAt fun x hx => hF₁s x hx.1)
    exact this.reindex (φ := fun t : I => (t, ())) (continuous_id.prodMk continuous_const)
  set A₂ : Sphere (j + 1) × I → 𝔼 (j + 1) →L[ℝ] 𝔼 n := fun w => fderiv ℝ (H w.2 ()) w.1 with hA₂
  have hA₂c : Continuous A₂ :=
    hH.family.continuousOn_fderiv.comp_continuous
      (f := fun w : Sphere (j + 1) × I => ((w.2, ()), (w.1 : 𝔼 (j + 1))))
      ((continuous_snd.prodMk continuous_const).prodMk
        (continuous_subtype_val.comp continuous_fst))
      fun w => ⟨mem_univ _, hSΩ w.1.2⟩
  have : CompactSpace (Sphere (j + 1)) := isCompact_iff_compactSpace.1 (isCompact_sphere _ _)
  obtain ⟨U, hUc, hUi, hUA, hU0, hUconst⟩ := exists_frameTransport A₂ hA₂c fun w =>
    hH.family.injective_fderiv (w.2, ()) _ (hSΩ w.1.2)
  set ψ₂t : I → Sphere (j + 1) → 𝔼 q →L[ℝ] 𝔼 n := fun t x => U (x, t) ∘L ψ₁ x with hψ₂t
  have hψ₂c : Continuous fun w : I × Sphere (j + 1) => ψ₂t w.1 w.2 :=
    (hUc.comp (continuous_snd.prodMk continuous_fst)).clm_comp (ψ₁.continuous.comp continuous_snd)
  have hψ₂i : ∀ t x, Injective (ψ₂t t x) := fun t x => (hUi _).comp (hψ₁i x)
  have hA₂0 : ∀ x : Sphere (j + 1), A₂ (x, 0) = fderiv ℝ F₁ x := fun x => by
    change fderiv ℝ (H 0 ()) x = _
    rw [hH.zero ()]
  have hH₂d : ∀ t (x : Sphere (j + 1)) w,
      fderiv ℝ (H t ()) x w = ψ₂t t x (coordinateInclusion (j + 1) q w) := by
    intro t x w
    change A₂ (x, t) w = U (x, t) (ψ₁ x (coordinateInclusion (j + 1) q w))
    rw [← hUA x t, ContinuousLinearMap.comp_apply, hA₂0, hF₁d]
  obtain ⟨Y₂, hY₂⟩ := exists_germData (fun t : I => H t ()) hSΩ hHf ψ₂t hkq hψ₂c hψ₂i hH₂d
  have h12 : Y₂ 0 = Y₁ 1 := by
    refine TransversalSphere.ext_of_data _ _ ?_ fun x => ?_
    · rw [(hY₂ 0).1, (hY₁ 1).1]
      funext x
      change H 0 () x = F₁ x
      rw [hH.zero ()]
    · rw [(hY₂ 0).2, (hY₁ 1).2]
      change U (x, 0) ∘L ψ₁ x = ψ₁ x
      rw [hU0, ContinuousLinearMap.id_comp]
  set F₂ : 𝔼 (j + 1) → 𝔼 n := H 1 () with hF₂
  set ψ₂ : C(Sphere (j + 1), 𝔼 q →L[ℝ] 𝔼 n) := ⟨ψ₂t 1,
    hψ₂c.comp (Continuous.prodMk_right 1)⟩ with hψ₂
  have hψ₂p : ψ₂ p = J := by
    change U (p, 1) ∘L ψ₁ p = J
    have h1 : ∀ t : I, A₂ (p, t) = A₂ (p, 0) := by
      intro t
      have h2 := (hH.agree t () p hpΩ (by rw [hF₁p]) hdp.symm).2
      change fderiv ℝ (H t ()) p = fderiv ℝ (H 0 ()) p
      rw [h2, hH.zero ()]
    rw [hUconst p 1 h1, ContinuousLinearMap.id_comp, hψ₁p]
  obtain ⟨Ψ₂, hΨ₂i, hΨ₂ψ⟩ := sphereExtends_homotopy (fun L : 𝔼 q →L[ℝ] 𝔼 n => Injective L) Ψ₁ hΨ₁i
    ⟨fun w => ψ₂t w.1 w.2, hψ₂c⟩ (fun w => hψ₂i w.1 w.2) fun x => by
      change U (x, 0) ∘L ψ₁ x = Ψ₁ (sphereToDisk x)
      rw [hU0, ContinuousLinearMap.id_comp, hΨ₁ψ]
  obtain ⟨O, hO, hpO, -, hOΩ, hOF⟩ := hH.near
  have hF₂s : ContDiffOn ℝ ∞ F₂ Ω := hH.family.contDiffOn (1, ())
  have hgood : ∀ᶠ x : Sphere (j + 1) in 𝓝 p, (x : 𝔼 (j + 1)) ∈ O ∧ ∀ s : I,
      Injective ⇑((1 - (s : ℝ)) • ψ₂ x + (s : ℝ) • J : 𝔼 q →L[ℝ] 𝔼 n) := by
    refine Filter.Eventually.and (continuous_subtype_val.continuousAt.preimage_mem_nhds
      (hO.mem_nhds (hpO rfl))) ?_
    have h1 : ∀ᶠ x : Sphere (j + 1) in 𝓝 p, ∀ s ∈ (univ : Set I),
        Injective ⇑((1 - (s : ℝ)) • ψ₂ x + (s : ℝ) • J : 𝔼 q →L[ℝ] 𝔼 n) := by
      refine isCompact_univ.eventually_forall_of_forall_eventually fun s _ => ?_
      have hc : Continuous fun w : Sphere (j + 1) × I =>
          ((1 - (w.2 : ℝ)) • ψ₂ w.1 + (w.2 : ℝ) • J : 𝔼 q →L[ℝ] 𝔼 n) :=
        ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
          (ψ₂.continuous.comp continuous_fst)).add
          ((continuous_subtype_val.comp continuous_snd).smul continuous_const)
      refine hc.continuousAt.preimage_mem_nhds (ContinuousLinearMap.isOpen_injective.mem_nhds ?_)
      have h2 : ((1 - (s : ℝ)) • ψ₂ p + (s : ℝ) • J : 𝔼 q →L[ℝ] 𝔼 n) = J := by
        rw [hψ₂p]
        module
      change Injective ⇑((1 - (s : ℝ)) • ψ₂ p + (s : ℝ) • J : 𝔼 q →L[ℝ] 𝔼 n)
      rw [h2]
      exact hJi
    exact h1.mono fun x hx s => hx s (mem_univ _)
  obtain ⟨δ₁, hδ₁, hδ₁g⟩ := Metric.eventually_nhds_iff.1 hgood
  obtain ⟨δ₂, hδ₂, hδ₂O⟩ := Metric.isOpen_iff.1 hO (p : 𝔼 (j + 1)) (hpO rfl)
  set δ₀ : ℝ := min (min δ₁ δ₂) 1 with hδ₀
  have hδ₀0 : 0 < δ₀ := lt_min (lt_min hδ₁ hδ₂) one_pos
  have hδ₀1 : δ₀ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ₀2 : δ₀ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hδ₀3 : δ₀ ≤ 1 := min_le_right _ _
  have hinO : ∀ x : 𝔼 (j + 1), ‖x - pole j‖ < δ₀ → x ∈ O := fun x hx =>
    hδ₂O (mem_ball_iff_norm.2 (hx.trans_le hδ₀2))
  set χ : 𝔼 (j + 1) → ℝ := fun x => 1 - radialCutoff (pole j) δ₀ x with hχ
  have hχc : Continuous χ := continuous_const.sub
    (contDiff_radialCutoff (p := pole j) hδ₀0 (n := 1)).continuous
  have hχ01 : ∀ x, χ x ∈ Icc (0 : ℝ) 1 := fun x => by
    have := radialStep_mem_Icc (‖x - pole j‖ / δ₀)
    exact ⟨sub_nonneg.2 this.2, sub_le_self _ this.1⟩
  have hχ0 : ∀ x : 𝔼 (j + 1), χ x ≠ 0 → ‖x - pole j‖ < δ₀ := fun x hx => by
    refine not_le.1 fun h => hx ?_
    simp only [hχ, radialCutoff_eq_one hδ₀0 h, sub_self]
  set ψ₃t : I → Sphere (j + 1) → 𝔼 q →L[ℝ] 𝔼 n := fun s x =>
    ψ₂ x + ((s : ℝ) * χ x) • (J - ψ₂ x) with hψ₃t
  have hψ₃c : Continuous fun w : I × Sphere (j + 1) => ψ₃t w.1 w.2 :=
    (ψ₂.continuous.comp continuous_snd).add (((continuous_subtype_val.comp continuous_fst).mul
      (hχc.comp (continuous_subtype_val.comp continuous_snd))).smul
        (continuous_const.sub (ψ₂.continuous.comp continuous_snd)))
  have hψ₃i : ∀ s x, Injective (ψ₃t s x) := by
    intro s x
    by_cases h : χ x = 0
    · have h1 : ψ₃t s x = ψ₂ x := by
        change ψ₂ x + ((s : ℝ) * χ x) • (J - ψ₂ x) = ψ₂ x
        rw [h]
        module
      rw [h1]
      exact hψ₂i 1 x
    have hx := hχ0 x h
    have h1 : dist x p < δ₁ := by
      rw [Subtype.dist_eq, dist_eq_norm]
      exact hx.trans_le hδ₀1
    have hu : (s : ℝ) * χ x ∈ Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg s.2.1 (hχ01 _).1,
        (mul_le_mul s.2.2 (hχ01 _).2 (hχ01 _).1 zero_le_one).trans_eq (one_mul 1)⟩
    have h2 : ψ₃t s x = (1 - (s : ℝ) * χ x) • ψ₂ x + ((s : ℝ) * χ x) • J := by
      change ψ₂ x + ((s : ℝ) * χ x) • (J - ψ₂ x) = _
      module
    rw [h2]
    exact (hδ₁g h1).2 ⟨_, hu⟩
  have hF₂d : ∀ (x : Sphere (j + 1)) w,
      fderiv ℝ F₂ x w = ψ₂ x (coordinateInclusion (j + 1) q w) := fun x w => hH₂d 1 x w
  have hF₂ι : ∀ x : 𝔼 (j + 1), x ∈ O → fderiv ℝ F₂ x = ι := fun x hx => by
    have h1 : F₂ =ᶠ[𝓝 x] ι := Filter.eventually_of_mem (hO.mem_nhds hx) (hOF ())
    rw [h1.fderiv_eq, ι.fderiv]
  have hH₃d : ∀ (s : I) (x : Sphere (j + 1)) w,
      fderiv ℝ F₂ x w = ψ₃t s x (coordinateInclusion (j + 1) q w) := by
    intro s x w
    change _ = ψ₂ x (coordinateInclusion (j + 1) q w) + ((s : ℝ) * χ x) •
      (J (coordinateInclusion (j + 1) q w) - ψ₂ x (coordinateInclusion (j + 1) q w))
    rw [← hF₂d]
    by_cases h : χ x = 0
    · rw [h, mul_zero, zero_smul, add_zero]
    have h1 : J (coordinateInclusion (j + 1) q w) = fderiv ℝ F₂ x w := by
      rw [hF₂ι x (hinO _ (hχ0 x h))]
      exact DFunLike.congr_fun hJι w
    rw [h1, sub_self, smul_zero, add_zero]
  obtain ⟨Y₃, hY₃⟩ := exists_germData (fun _ : I => F₂) hSΩ
    (SmoothFamily.of_contDiffAt fun x hx => hF₂s.contDiffAt (hΩo.mem_nhds hx)) ψ₃t hkq hψ₃c hψ₃i
    hH₃d
  have h23 : Y₃ 0 = Y₂ 1 := by
    refine TransversalSphere.ext_of_data _ _ ((hY₃ 0).1.trans (hY₂ 1).1.symm) fun x => ?_
    rw [(hY₃ 0).2, (hY₂ 1).2]
    change ψ₂ x + (((0 : I) : ℝ) * χ x) • (J - ψ₂ x) = ψ₂ x
    rw [Set.Icc.coe_zero]
    module
  obtain ⟨Ψ₃, hΨ₃i, hΨ₃ψ⟩ := sphereExtends_homotopy (fun L : 𝔼 q →L[ℝ] 𝔼 n => Injective L) Ψ₂ hΨ₂i
    ⟨fun w => ψ₃t w.1 w.2, hψ₃c⟩ (fun w => hψ₃i w.1 w.2) fun x => by
      change ψ₂ x + (((0 : I) : ℝ) * χ x) • (J - ψ₂ x) = Ψ₂ (sphereToDisk x)
      rw [Set.Icc.coe_zero, hΨ₂ψ x]
      change ψ₂ x + (0 * χ x) • (J - ψ₂ x) = ψ₂ x
      module
  set ψ₃ : C(Sphere (j + 1), 𝔼 q →L[ℝ] 𝔼 n) := ⟨ψ₃t 1, hψ₃c.comp (Continuous.prodMk_right 1)⟩
    with hψ₃
  set ρ : ℝ := δ₀ / 3 with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := by
    rw [hρ]
    linarith
  have hρδ : ρ ≤ δ₀ := by
    rw [hρ]
    linarith
  obtain ⟨z, hz⟩ := joined_of_normalized hkn hkq hΩo hSΩ hF₂s ψ₃ (fun x => hψ₃i 1 x)
    (hH₃d 1) hJi hJι hρ0 hρ1
    (fun x hx => hOF () (hinO x (hx.trans_le hρδ)))
    (fun x hx => by
      have h1 : χ x = 1 := by
        have : radialCutoff (pole j) δ₀ x = 0 := radialCutoff_eq_zero hδ₀0 hx.le
        simp only [hχ, this, sub_zero]
      change ψ₂ x + (((1 : I) : ℝ) * χ x) • (J - ψ₂ x) = J
      rw [h1, Set.Icc.coe_one, one_mul, one_smul, add_sub_cancel])
    Ψ₃ hΨ₃i hΨ₃ψ (Y₃ 1) (hY₃ 1).1 (hY₃ 1).2
  have j1 : Joined y (Y₁ 1) := ⟨⟨Y₁, hY₁0, rfl⟩⟩
  have j2 : Joined (Y₁ 1) (Y₂ 1) := ⟨⟨Y₂, h12, rfl⟩⟩
  have j3 : Joined (Y₂ 1) (Y₃ 1) := ⟨⟨Y₃, h23, rfl⟩⟩
  exact ⟨z, j1.trans (j2.trans (j3.trans hz))⟩

theorem exists_transversalDisk_homotopic (hk : 1 ≤ k) (hkq : k < q) (hqn : q ≤ n) (hkn : k < n)
    (y : TransversalSphere k q n) (Ψ : C(Disk k, 𝔼 q →L[ℝ] 𝔼 n)) (hΨ : ∀ x, Injective (Ψ x))
    (hΨy : ∀ x, Ψ (sphereToDisk x) = y.1.2.1 x) :
    ∃ z : TransversalDisk k q n, transversalRestriction z = y ∧
      ∃ Φ : C(I × Disk k, 𝔼 q →L[ℝ] 𝔼 n), (∀ w, Injective (Φ w)) ∧ (∀ x, Φ (0, x) = z.1.2.1 x) ∧
        (∀ x, Φ (1, x) = Ψ x) ∧ ∀ s x, Φ (s, sphereToDisk x) = y.1.2.1 x := by
  obtain ⟨z, hz⟩ := exists_transversalDisk hk hkq hqn hkn y Ψ hΨ hΨy
  have h₀ : ∀ x : Disk k, (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 →
      z.1.2.1 x ∘L coordinateInclusion k q = z.1.1.deriv x := fun x _ => z.2 x
  have hzψ : ∀ x : Sphere k, z.1.2.1 (sphereToDisk x) = y.1.2.1 x := fun x =>
    congrArg (fun w : TransversalSphere k q n => w.1.2.1 x) hz
  have hΨS : ∀ x : Disk k, (x : 𝔼 k) ∈ sphere (0 : 𝔼 k) 1 → Ψ x = z.1.2.1 x := fun x hx =>
    (hΨy ⟨x, hx⟩).trans (hzψ ⟨x, hx⟩).symm
  let E : ExtendedFrame z.1.2.1 := ⟨Ψ, hΨ, hΨS⟩
  obtain ⟨a, ha⟩ := (isWeakHomotopyEquivalence_transversal (q := q) hkn hkq
    h₀).bijective_components.2 ⟦E⟧
  induction a using Quotient.inductionOn with
  | h w =>
    obtain ⟨γ⟩ := (Quotient.exact ha : Joined w.1.2 E)
    have hw : ∀ x : Disk k, w.1.2.1 x ∘L coordinateInclusion k q = w.1.1.1.deriv x := fun x =>
      (congrArg (fun a : RelativeFrame z.1.1 => a.1 x) w.2).symm
    let z' : TransversalDisk k q n := ⟨(w.1.1.1, ⟨w.1.2.1, w.1.2.2.1⟩), hw⟩
    refine ⟨z', ?_, ⟨fun v => (γ v.1).1 v.2, ?_⟩, fun v => (γ v.1).2.1 v.2, fun x => ?_,
      fun x => ?_, fun s x => ?_⟩
    · refine TransversalSphere.ext_of_data _ _ ?_ fun x => ?_
      · have h1 : w.1.1.1.boundaryData = z.1.1.boundaryData :=
          (boundaryData_eq_iff z.1.1 w.1.1.1).2 w.1.1.2
        exact (congrArg BoundaryData.g h1).trans
          (congrArg (fun w : TransversalSphere k q n => w.1.1.g) hz)
      · exact (w.1.2.2.2 (sphereToDisk x) x.2).trans (hzψ x)
    · exact (continuous_subtype_val.comp (γ.continuous.comp continuous_fst)).eval continuous_snd
    · change (γ 0).1 x = w.1.2.1 x
      rw [γ.source]
      rfl
    · change (γ 1).1 x = Ψ x
      rw [γ.target]
    · exact ((γ s).2.2 (sphereToDisk x) x.2).trans (hzψ x)

end Novikov.WallSurgery
