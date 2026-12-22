module

public import Novikov.WallSurgery.Odd.Defs
public import Novikov.StableHomeomorphism.End.Cut.Level
public import Novikov.SmoothCobordism.Slide.Interior

@[expose] public section

noncomputable section

open Set Function Metric Topology
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.SmoothCobordism.Slide (ManifoldInterior)
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover Orientation sphereSign)
open scoped Manifold ContDiff unitInterval RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

universe u v

theorem isLocalDiffeomorph_of_bijective_mfderiv {E₁ H₁ N E H M : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] [TopologicalSpace N] [ChartedSpace H₁ N]
    [IsManifold I₁ ∞ N] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold J ∞ M] {f : N → M} (hf : ContMDiff I₁ J ∞ f)
    (hb : ∀ x, Bijective (mfderiv I₁ J f x)) (hi : ∀ x, J.IsInteriorPoint (f x)) :
    IsLocalDiffeomorph I₁ J ∞ f := by
  intro x
  set F : N → ManifoldInterior J M := fun y => ManifoldInterior.mk (f y) (hi y)
  have hF : ContMDiff I₁ 𝓘(ℝ, E) ∞ F := fun y =>
    ManifoldInterior.contMDiffAt_iff_val.mpr (hf y)
  set D : E₁ →L[ℝ] E := mfderiv I₁ J f x with hD
  have hDb : Bijective D := hb x
  set A : E₁ ≃L[ℝ] E := (LinearEquiv.ofBijective D.toLinearMap hDb).toContinuousLinearEquiv
  have hA : HasMFDerivAt I₁ 𝓘(ℝ, E) F x (A : E₁ →L[ℝ] E) := by
    have h := ((hF x).mdifferentiableAt (by simp)).hasMFDerivAt
    have e : (show E₁ →L[ℝ] E from mfderiv I₁ 𝓘(ℝ, E) F x) = (A : E₁ →L[ℝ] E) :=
      ManifoldInterior.mfderiv_eq_val (K := I₁) F x
    exact e ▸ h
  exact IsLocalDiffeomorphAt.comp
    (hg := ManifoldInterior.isLocalDiffeomorphAt_val (F x))
    (hf := Novikov.EndCollar.isLocalDiffeomorphAt_of_hasMFDerivAt isOpen_univ hF.contMDiffOn
      (mem_univ x) A hA)

theorem norm_inv_norm_smul {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : V}
    (hx : x ≠ 0) : ‖‖x‖⁻¹ • x‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

def sphereRetract (k : ℕ) (x : EuclideanSpace ℝ (Fin (k + 1))) : HandleSphere (k + 1) :=
  if h : x = 0 then basePoint k else
    ⟨‖x‖⁻¹ • x, by rw [mem_sphere_zero_iff_norm, norm_inv_norm_smul h]⟩

theorem sphereRetract_smul {k : ℕ} (z : HandleSphere (k + 1)) {r : ℝ} (hr : 0 < r) :
    sphereRetract k (r • (z : EuclideanSpace ℝ (Fin (k + 1)))) = z := by
  have hz : ‖(z : EuclideanSpace ℝ (Fin (k + 1)))‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
  have h : r • (z : EuclideanSpace ℝ (Fin (k + 1))) ≠ 0 :=
    smul_ne_zero hr.ne' (norm_ne_zero_iff.1 (by rw [hz]; exact one_ne_zero))
  rw [sphereRetract, dite_eq_right h]
  refine Subtype.ext ?_
  change ‖r • (z : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ • r • (z : EuclideanSpace ℝ (Fin (k + 1))) = _
  rw [norm_smul, Real.norm_of_nonneg hr.le, hz, mul_one, inv_smul_smul₀ hr.ne']

theorem sphereRetract_coe {k : ℕ} (z : HandleSphere (k + 1)) :
    sphereRetract k (z : EuclideanSpace ℝ (Fin (k + 1))) = z := by
  simpa using sphereRetract_smul z one_pos

theorem contMDiffAt_sphereRetract {k : ℕ} {x : EuclideanSpace ℝ (Fin (k + 1))} (hx : x ≠ 0) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) (𝓡 (k + 1 - 1)) ∞ (sphereRetract k) x := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  let O : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin (k + 1))) :=
    ⟨{0}ᶜ, isOpen_compl_singleton⟩
  have hn : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
      ∞ fun y : O => ‖(y : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ •
        (y : EuclideanSpace ℝ (Fin (k + 1))) := by
    intro y
    have hy : (y : EuclideanSpace ℝ (Fin (k + 1))) ≠ 0 := y.2
    have h : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (k + 1)) => ‖y‖⁻¹ • y) y.1 :=
      ((contDiffAt_norm ℝ hy).inv (norm_ne_zero_iff.2 hy)).smul contDiffAt_id
    exact h.contMDiffAt.comp y contMDiff_subtype_val.contMDiffAt
  have hm : ∀ y : O, ‖(y : EuclideanSpace ℝ (Fin (k + 1)))‖⁻¹ •
      (y : EuclideanSpace ℝ (Fin (k + 1))) ∈ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
    fun y => by rw [mem_sphere_zero_iff_norm, norm_inv_norm_smul y.2]
  have h : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) (𝓡 (k + 1 - 1)) ∞
      fun y : O => sphereRetract k y := by
    refine (hn.codRestrict_sphere (n := k) hm).congr fun y => ?_
    exact dite_eq_right y.2
  exact (contMDiffAt_subtype_iff (U := O) (x := ⟨x, hx⟩)).1 (h _)

theorem mfderiv_sphereRetract_coe {k : ℕ} (z : HandleSphere (k + 1))
    (v : EuclideanSpace ℝ (Fin (k + 1 - 1))) (r : ℝ) :
    (show EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1 - 1)) from
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) (𝓡 (k + 1 - 1)) (sphereRetract k) z.1)
      ((show EuclideanSpace ℝ (Fin (k + 1)) from
          mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
            ((↑) : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) z v) + r • z.1) =
      v := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hz : (z : EuclideanSpace ℝ (Fin (k + 1))) ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [mem_sphere_zero_iff_norm.1 z.2]; exact one_ne_zero)
  have hR := (contMDiffAt_sphereRetract (k := k) hz).mdifferentiableAt (by simp)
  set D : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1 - 1)) :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) (𝓡 (k + 1 - 1)) (sphereRetract k) z.1 with hD
  have htan : D (show EuclideanSpace ℝ (Fin (k + 1)) from
      mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
        ((↑) : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) z v) = v := by
    have hi : MDifferentiableAt (𝓡 (k + 1 - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
        ((↑) : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) z :=
      (contMDiff_coe_sphere (m := ∞) (n := k) z).mdifferentiableAt (by simp)
    have h := mfderiv_comp z hR hi
    have e : sphereRetract k ∘ ((↑) : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) =
        id := funext sphereRetract_coe
    rw [e, mfderiv_id] at h
    exact (DFunLike.congr_fun h v).symm
  have hrad : D z.1 = 0 := by
    set c : ℝ → EuclideanSpace ℝ (Fin (k + 1)) := fun t => z.1 + t • z.1 with hc
    have hc0 : c 0 = z.1 := by rw [hc]; simp
    have hcd : HasFDerivAt c (ContinuousLinearMap.toSpanSingleton ℝ (z : EuclideanSpace ℝ
        (Fin (k + 1)))) 0 := by
      have h := ((hasDerivAt_id (0 : ℝ)).smul_const
        (z : EuclideanSpace ℝ (Fin (k + 1)))).const_add (z : EuclideanSpace ℝ (Fin (k + 1)))
      rw [one_smul] at h
      exact h.hasFDerivAt
    have hcm := hcd.hasMFDerivAt
    have hconst : sphereRetract k ∘ c =ᶠ[𝓝 0] fun _ => z := by
      filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with t ht
      have h : c t = (1 + t) • (z : EuclideanSpace ℝ (Fin (k + 1))) := by
        rw [hc, add_smul, one_smul]
      change sphereRetract k (c t) = z
      rw [h]
      exact sphereRetract_smul z (by linarith [mem_Ioi.1 ht])
    have hR' : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) (𝓡 (k + 1 - 1))
        (sphereRetract k) (c 0) := by rw [hc0]; exact hR
    have h := mfderiv_comp (0 : ℝ) hR' hcm.mdifferentiableAt
    rw [hconst.mfderiv_eq, mfderiv_const, hcm.mfderiv, hc0] at h
    have h₁ := DFunLike.congr_fun h (1 : ℝ)
    change (0 : EuclideanSpace ℝ (Fin (k + 1 - 1))) =
      D ((1 : ℝ) • (z : EuclideanSpace ℝ (Fin (k + 1)))) at h₁
    rw [one_smul] at h₁
    exact h₁.symm
  rw [map_add, map_smul, htan, hrad, smul_zero, add_zero]

theorem range_mfderiv_val_handleSphere {k : ℕ} (z : HandleSphere (k + 1)) :
    (show EuclideanSpace ℝ (Fin (k + 1 - 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) from
      mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
        ((↑) : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) z).range =
      (ℝ ∙ (z : EuclideanSpace ℝ (Fin (k + 1))))ᗮ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  convert! range_mvfderiv_subtypeVal (n := k) z

theorem inner_mfderiv_coe_sphere {k : ℕ} (z : HandleSphere (k + 1))
    (v : EuclideanSpace ℝ (Fin (k + 1 - 1))) :
    ⟪(z : EuclideanSpace ℝ (Fin (k + 1))), (show EuclideanSpace ℝ (Fin (k + 1)) from
      mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
        ((↑) : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) z v)⟫ = 0 := by
  refine Submodule.mem_orthogonal_singleton_iff_inner_right.1 ?_
  rw [← range_mfderiv_val_handleSphere z]
  exact ⟨v, rfl⟩

theorem mfderiv_val_sphereRetract_add {k : ℕ} (z : HandleSphere (k + 1))
    (a : EuclideanSpace ℝ (Fin (k + 1))) :
    (show EuclideanSpace ℝ (Fin (k + 1)) from
      mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
        ((↑) : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) z
        ((show EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1 - 1)) from
          mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) (𝓡 (k + 1 - 1)) (sphereRetract k) z.1) a)) +
      ⟪(z : EuclideanSpace ℝ (Fin (k + 1))), a⟫ • z.1 = a := by
  set r : ℝ := ⟪(z : EuclideanSpace ℝ (Fin (k + 1))), a⟫ with hr
  have hmem : a - r • (z : EuclideanSpace ℝ (Fin (k + 1))) ∈
      (ℝ ∙ (z : EuclideanSpace ℝ (Fin (k + 1))))ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 z.2, one_pow, mul_one, ← hr, sub_self]
  rw [← range_mfderiv_val_handleSphere z] at hmem
  obtain ⟨v, hv⟩ := hmem
  set v' : EuclideanSpace ℝ (Fin (k + 1 - 1)) := v with hv'
  have ha : (show EuclideanSpace ℝ (Fin (k + 1)) from
      mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
        ((↑) : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) z v') + r • z.1 = a := by
    have hv₁ : (show EuclideanSpace ℝ (Fin (k + 1)) from
        mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
          ((↑) : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) z v') =
        a - r • (z : EuclideanSpace ℝ (Fin (k + 1))) := hv
    rw [hv₁, sub_add_cancel]
  have hD := mfderiv_sphereRetract_coe z v' r
  rw [ha] at hD
  rw [hD]
  exact ha

def polarTube (k : ℕ)
    (p : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) :
    HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) :=
  (sphereRetract k p.1, p.2)

theorem contMDiffAt_polarTube {k : ℕ}
    {p : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))} (hp : p.1 ≠ 0) :
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1)))
      (tubeModel (k + 1) k) ∞ (polarTube k) p :=
  ((contMDiffAt_sphereRetract hp).comp p contDiff_fst.contMDiff.contMDiffAt).prodMk
    contDiff_snd.contMDiff.contMDiffAt

theorem mfderiv_polarTube {k : ℕ} (z : HandleSphere (k + 1))
    (q : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) :
    (show EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1)) from
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1)))
        (tubeModel (k + 1) k) (polarTube k) (z.1, 0) q) =
      ((show EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1 - 1)) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) (𝓡 (k + 1 - 1)) (sphereRetract k) z.1) q.1,
        q.2) := by
  have hz : (z : EuclideanSpace ℝ (Fin (k + 1))) ≠ 0 :=
    norm_ne_zero_iff.1 (by rw [mem_sphere_zero_iff_norm.1 z.2]; exact one_ne_zero)
  have hR := (contMDiffAt_sphereRetract (k := k) hz).mdifferentiableAt (by simp)
  have h₁ := (hasFDerivAt_fst (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (k + 1)))
    (F := EuclideanSpace ℝ (Fin (k + 1))) (p := (z.1, 0))).hasMFDerivAt
  have h₂ := (hasFDerivAt_snd (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin (k + 1)))
    (F := EuclideanSpace ℝ (Fin (k + 1))) (p := (z.1, 0))).hasMFDerivAt
  have h := (hR.hasMFDerivAt.comp ((z : EuclideanSpace ℝ (Fin (k + 1))),
    (0 : EuclideanSpace ℝ (Fin (k + 1)))) h₁).prodMk h₂
  exact DFunLike.congr_fun h.mfderiv q

def collarGlue {k : ℕ} {X : Type*}
    (a : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → X)
    (b : I × HandleSphere (k + 1) → X)
    (x : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) : X :=
  if hx : ‖x.1‖ ≤ 1 / 2 then
    a ⟨(2 : ℝ) • x.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_two]
      linarith⟩
  else
    b (⟨2 * ‖x.1‖ - 1, by
        have h₁ : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
        constructor <;> linarith [not_le.1 hx]⟩,
      ⟨‖x.1‖⁻¹ • x.1, by
        refine mem_sphere_zero_iff_norm.2 (norm_inv_norm_smul ?_)
        exact norm_ne_zero_iff.1 (by linarith [not_le.1 hx])⟩)

theorem continuous_collarGlue {k : ℕ} {X : Type*} [TopologicalSpace X]
    {a : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → X}
    {b : I × HandleSphere (k + 1) → X} (ha : Continuous a) (hb : Continuous b)
    (hab : ∀ z, a (sphereToBall z) = b (0, z)) : Continuous (collarGlue a b) := by
  set A : Set (closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) := {x | ‖x.1‖ ≤ 1 / 2} with hA
  set B : Set (closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) := {x | 1 / 2 ≤ ‖x.1‖} with hB
  have hAc : IsClosed A := isClosed_le (continuous_norm.comp continuous_subtype_val)
    continuous_const
  have hBc : IsClosed B := isClosed_le continuous_const
    (continuous_norm.comp continuous_subtype_val)
  have h₁ : ContinuousOn (collarGlue a b) A := by
    rw [continuousOn_iff_continuous_domRestrict]
    have e : A.domRestrict (collarGlue a b) = fun x : A => a ⟨(2 : ℝ) • x.1.1, by
        have h : ‖x.1.1‖ ≤ 1 / 2 := x.2
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_two]
        linarith⟩ := funext fun x => dite_eq_left x.2
    rw [e]
    exact ha.comp (((continuous_subtype_val.comp continuous_subtype_val).const_smul
      (2 : ℝ)).subtype_mk _)
  have h₂ : ContinuousOn (collarGlue a b) B := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hn : ∀ x : B, ‖x.1.1‖ ≠ 0 := fun x => by
      have h : 1 / 2 ≤ ‖x.1.1‖ := x.2
      linarith
    have ht : ∀ x : B, 2 * ‖x.1.1‖ - 1 ∈ unitInterval := fun x => by
      have h : 1 / 2 ≤ ‖x.1.1‖ := x.2
      have h' : ‖x.1.1‖ ≤ 1 := mem_closedBall_zero_iff.1 x.1.2
      constructor <;> linarith
    have hs : ∀ x : B, ‖x.1.1‖⁻¹ • x.1.1 ∈ sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
      fun x => by rw [mem_sphere_zero_iff_norm, norm_inv_norm_smul (norm_ne_zero_iff.1 (hn x))]
    have e : B.domRestrict (collarGlue a b) =
        fun x : B => b (⟨_, ht x⟩, ⟨_, hs x⟩) := by
      funext x
      change collarGlue a b x.1 = _
      by_cases hx : ‖x.1.1‖ ≤ 1 / 2
      · have h : ‖x.1.1‖ = 1 / 2 := le_antisymm hx x.2
        have e₁ : (⟨_, ht x⟩ : I) = 0 := Subtype.ext (by
          change 2 * ‖x.1.1‖ - 1 = 0
          rw [h]
          norm_num)
        rw [collarGlue, dite_eq_left hx, e₁, ← hab]
        refine congrArg a (Subtype.ext ?_)
        change (2 : ℝ) • x.1.1 = ‖x.1.1‖⁻¹ • x.1.1
        rw [h, one_div, inv_inv]
      · rw [collarGlue, dite_eq_right hx]
    rw [e]
    have hc : Continuous fun x : B => x.1.1 :=
      continuous_subtype_val.comp continuous_subtype_val
    exact hb.comp ((((hc.norm.const_mul 2).sub continuous_const).subtype_mk ht).prodMk
      (((hc.norm.inv₀ hn).smul hc).subtype_mk hs))
  have hu : A ∪ B = univ := eq_univ_of_forall fun x => le_total (‖x.1‖) (1 / 2)
  rw [← continuousOn_univ, ← hu]
  exact h₁.union_of_isClosed h₂ hAc hBc

theorem collarGlue_rel {k : ℕ} {X Z : Type*} (P : X → Z → Prop)
    {a : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → X}
    {b : I × HandleSphere (k + 1) → X}
    {c : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → Z}
    {d : I × HandleSphere (k + 1) → Z} (h₁ : ∀ x, P (a x) (c x)) (h₂ : ∀ p, P (b p) (d p))
    (x : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    P (collarGlue a b x) (collarGlue c d x) := by
  unfold collarGlue
  split_ifs
  · exact h₁ _
  · exact h₂ _

theorem collarGlue_sphereToBall {k : ℕ} {X : Type*}
    (a : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → X)
    (b : I × HandleSphere (k + 1) → X) (z : HandleSphere (k + 1)) :
    collarGlue a b (sphereToBall z) = b (1, z) := by
  have hz : ‖(sphereToBall z).1‖ = 1 := mem_sphere_zero_iff_norm.1 z.2
  have h : ¬‖(sphereToBall z).1‖ ≤ 1 / 2 := by rw [hz]; norm_num
  rw [collarGlue, dite_eq_right h]
  refine congrArg b (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
  · change 2 * ‖(sphereToBall z).1‖ - 1 = 1
    rw [hz]
    norm_num
  · change ‖(sphereToBall z).1‖⁻¹ • (sphereToBall z).1 = z.1
    rw [hz, inv_one, one_smul]
    rfl

def collarOutput (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (n s j : ℕ) :
    ((E × (Fin n → ℝ) × (Fin s → ℝ)) × ℝ × (Fin j → ℝ)) →L[ℝ]
      E × (Fin n → ℝ) × (Fin (s + 1 + j) → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q => (q.1.1, q.1.2.1,
        appendStab (s + 1) j (Fin.snoc (α := fun _ => ℝ) q.1.2.2 q.2.1, q.2.2))
      map_add' := fun p q => by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        change appendStab (s + 1) j (Fin.snoc (α := fun _ => ℝ) (p.1.2.2 + q.1.2.2)
          (p.2.1 + q.2.1), p.2.2 + q.2.2) =
            appendStab (s + 1) j (_, p.2.2) + appendStab (s + 1) j (_, q.2.2)
        rw [← map_add]
        refine congrArg _ (Prod.ext (funext fun i => ?_) rfl)
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      map_smul' := fun c p => by
        refine Prod.ext rfl (Prod.ext rfl ?_)
        change appendStab (s + 1) j (Fin.snoc (α := fun _ => ℝ) (c • p.1.2.2) (c • p.2.1),
          c • p.2.2) = c • appendStab (s + 1) j (_, p.2.2)
        rw [← map_smul]
        refine congrArg _ (Prod.ext (funext fun i => ?_) rfl)
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp }

theorem collarOutput_injective (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n s j : ℕ) : Injective (collarOutput E n s j) := by
  intro p q h
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  obtain ⟨h₂, h₃⟩ := Prod.ext_iff.1 h₂
  obtain ⟨h₃, h₄⟩ := Prod.ext_iff.1 ((appendStab (s + 1) j).injective h₃)
  obtain ⟨h₅, h₆⟩ := Fin.snoc_injective2 (show Fin.snoc (α := fun _ => ℝ) p.1.2.2 p.2.1 =
    Fin.snoc (α := fun _ => ℝ) q.1.2.2 q.2.1 from h₃)
  exact Prod.ext (Prod.ext h₁ (Prod.ext h₂ h₅)) (Prod.ext h₆ h₄)

theorem collarOutput_surjective (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (n s j : ℕ) : Surjective (collarOutput E n s j) := by
  intro y
  set p := (appendStab (s + 1) j).symm y.2.2 with hp
  refine ⟨((y.1, y.2.1, Fin.init p.1), p.1 (Fin.last s), p.2), ?_⟩
  change (y.1, y.2.1, appendStab (s + 1) j
    (Fin.snoc (α := fun _ => ℝ) (Fin.init p.1) (p.1 (Fin.last s)), p.2)) = y
  rw [Fin.snoc_init_self, Prod.mk.eta, hp, ContinuousLinearEquiv.apply_symm_apply]

section FramedHomotopy

variable {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y] {M : Type u}
  [TopologicalSpace M] {U : UniversalCover π Y} {φ : C(M, Y)} {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold J ∞ M] {k s : ℕ} {ξ : ProjectionBundle Y}

theorem framingExtendsIn_of_regularHomotopy [FiniteDimensional ℝ E]
    (F : StableFraming J (ξ.pullback φ) s)
    (h : I → HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → M)
    (hhc : Continuous fun q : I × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
      h q.1 q.2)
    (hb : ∀ t p, Bijective (mfderiv (tubeModel (k + 1) k) J (h t) p))
    (hc : Continuous fun q : I × TangentBundle (tubeModel (k + 1) k)
      (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
        tangentMap (tubeModel (k + 1) k) J (h q.1) q.2)
    (β : C(closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, Y))
    (hβ : ∀ z, β (sphereToBall z) = φ (h 0 (z, 0)))
    (hF : Even.FramingExtendsIn F (h 0) β) :
    ∃ γ : SphereDatum φ (k + 1), (∀ z, γ.sphere z = h 1 (z, 0)) ∧
      Even.FramingExtendsIn F (h 1) γ.disc := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨j, Φ, hΦc, hΦp, hΦb, hΦ⟩ := hF
  have hne : ∀ z : HandleSphere (k + 1), (z : EuclideanSpace ℝ (Fin (k + 1))) ≠ 0 := fun z =>
    norm_ne_zero_iff.1 (by rw [mem_sphere_zero_iff_norm.1 z.2]; exact one_ne_zero)
  have hQ : ∀ z : HandleSphere (k + 1), polarTube k (z.1, 0) = (z, 0) := fun z =>
    Prod.ext (sphereRetract_coe z) rfl
  set Q := polarTube k with hQdef
  set castC : (Fin (s + j) → ℝ) →L[ℝ] (Fin s → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.castAdd j i) with hcastC
  set lastC : (Fin (s + j) → ℝ) →L[ℝ] (Fin j → ℝ) :=
    ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj (Fin.natAdd s i) with hlastC
  set D := (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) ×
    (Fin ξ.amb → ℝ) × (Fin (s + j) → ℝ) with hD
  set base : I × HandleSphere (k + 1) → M := fun p => h p.1 (Q (p.2.1, 0)) with hbase
  set A : (p : I × HandleSphere (k + 1)) →
      (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ] E := fun p =>
    (show (EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ] E from
      mfderiv (tubeModel (k + 1) k) J (h p.1) (Q (p.2.1, 0))).comp
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1)))
        (tubeModel (k + 1) k) Q (p.2.1, 0)) with hA
  set inner' : I × HandleSphere (k + 1) → D →L[ℝ] E × (Fin ξ.amb → ℝ) × (Fin s → ℝ) := fun p =>
    ((A p).comp (ContinuousLinearMap.fst ℝ _ _)).prod
      (((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)).prod
        (castC.comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _))))
    with hinner
  set side : I × HandleSphere (k + 1) → D →L[ℝ] ℝ × (Fin j → ℝ) := fun p =>
    ((innerSL ℝ (p.2 : EuclideanSpace ℝ (Fin (k + 1)))).comp
      ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))).prod
      (lastC.comp ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)))
    with hside
  set Ψ : I × HandleSphere (k + 1) → D →L[ℝ] E × (Fin ξ.rank → ℝ) × (Fin (s + 1 + j) → ℝ) :=
    fun p => (collarOutput E ξ.rank s j).comp
      (((show (E × (Fin ξ.amb → ℝ) × (Fin s → ℝ)) →L[ℝ] E × (Fin ξ.rank → ℝ) × (Fin s → ℝ) from
        F.toFun (base p)).comp (inner' p)).prod (side p)) with hΨ
  have hΨa : ∀ p (q : D), Ψ p q = collarOutput E ξ.rank s j
      (F.toFun (base p) (inner' p q), side p q) := fun p q => rfl
  have h0 : ∀ z, Φ (sphereToBall z) = Ψ (0, z) := by
    intro z
    refine ContinuousLinearMap.ext fun q => ?_
    obtain ⟨⟨a, e⟩, w, c⟩ := q
    set r : ℝ := ⟪(z : EuclideanSpace ℝ (Fin (k + 1))), a⟫
    set v' : EuclideanSpace ℝ (Fin (k + 1 - 1)) :=
      (show EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1 - 1)) from
        mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) (𝓡 (k + 1 - 1)) (sphereRetract k) z.1) a
      with hv'
    have key := hΦ z v' r e w c
    rw [mfderiv_val_sphereRetract_add z a] at key
    have hAv : A (0, z) (a, e) = (show (EuclideanSpace ℝ (Fin (k + 1 - 1)) ×
        EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ] E from
          mfderiv (tubeModel (k + 1) k) J (h 0) (Q (z.1, 0))) (v', e) := by
      exact congrArg _ (mfderiv_polarTube z (a, e))
    have hy : F.toFun (base (0, z)) (inner' (0, z) ((a, e), w, c)) =
        F.toFun (h 0 (z, 0)) (mfderiv (tubeModel (k + 1) k) J (h 0) (z, 0) (v', e), w,
          fun i => c (Fin.castAdd j i)) := by
      change F.toFun (h 0 (Q (z.1, 0))) (A (0, z) (a, e), w, fun i => c (Fin.castAdd j i)) = _
      rw [hAv]
      exact congrArg (fun x => (show E × (Fin ξ.rank → ℝ) × (Fin s → ℝ) from
        F.toFun (h 0 x) (mfderiv (tubeModel (k + 1) k) J (h 0) x (v', e), w,
          fun i => c (Fin.castAdd j i)))) (hQ z)
    rw [key, hΨa, hy]
    rfl
  have hbase' : Continuous fun p : I × HandleSphere (k + 1) => base p := by
    have e : base = fun p => h p.1 (p.2, 0) := funext fun p => congrArg (h p.1) (hQ p.2)
    rw [e]
    exact hhc.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hΨc : Continuous Ψ := by
    refine continuous_clm_apply.2 fun q => ?_
    set O : Set (EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1))) :=
      {p | p.1 ≠ 0} with hO
    have hOo : IsOpen O := isOpen_ne.preimage continuous_fst
    have hQon : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1)))
        (tubeModel (k + 1) k) ∞ Q O := fun p hp => (contMDiffAt_polarTube hp).contMDiffWithinAt
    have hpt : Continuous fun z : HandleSphere (k + 1) =>
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) ×
          EuclideanSpace ℝ (Fin (k + 1)))).symm ((z.1, 0), q.1) :=
      (tangentBundleModelSpaceHomeomorph _).symm.continuous.comp
        ((continuous_subtype_val.prodMk continuous_const).prodMk continuous_const)
    have htQ : Continuous fun z : HandleSphere (k + 1) =>
        tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1)))
          (tubeModel (k + 1) k) Q ⟨(z.1, 0), q.1⟩ := by
      have h₁ := (hQon.continuousOn_tangentMapWithin (by simp) hOo.uniqueMDiffOn).comp_continuous
        hpt fun z => hne z
      refine h₁.congr fun z => ?_
      exact tangentMapWithin_eq_tangentMap (hOo.uniqueMDiffWithinAt (hne z))
        ((contMDiffAt_polarTube (hne z)).mdifferentiableAt (by simp))
    have hT : Continuous fun p : I × HandleSphere (k + 1) =>
        tangentMap (tubeModel (k + 1) k) J (h p.1)
          (tangentMap 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1)))
            (tubeModel (k + 1) k) Q ⟨(p.2.1, 0), q.1⟩) :=
      hc.comp (continuous_fst.prodMk (htQ.comp continuous_snd))
    have hy : Continuous fun p => (show E × (Fin ξ.rank → ℝ) × (Fin s → ℝ) from
        F.toFun (base p) (inner' p q)) :=
      F.continuous.comp (hT.prodMk (continuous_const (y := (q.2.1, castC q.2.2))))
    have hsd : Continuous fun p => side p q := by
      refine Continuous.prodMk ?_ continuous_const
      exact (continuous_subtype_val.comp continuous_snd).inner (𝕜 := ℝ) continuous_const
    exact (collarOutput E ξ.rank s j).continuous.comp (hy.prodMk hsd)
  set d : I × HandleSphere (k + 1) → Y := fun p => φ (base p) with hd
  have hdc : Continuous d := φ.continuous.comp hbase'
  have hd0 : ∀ z, β (sphereToBall z) = d (0, z) := fun z =>
    (hβ z).trans (congrArg (fun x => φ (h 0 x)) (hQ z).symm)
  set γd : C(closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, Y) :=
    ⟨collarGlue β d, continuous_collarGlue β.continuous hdc hd0⟩ with hγd
  have hsph : Continuous fun z : HandleSphere (k + 1) => h 1 (z, 0) :=
    hhc.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
  refine ⟨⟨⟨fun z => h 1 (z, 0), hsph⟩, γd, fun z => ?_⟩, fun z => rfl,
    j, collarGlue Φ Ψ, continuous_collarGlue hΦc hΨc h0, ?_, ?_, ?_⟩
  · change collarGlue β d (sphereToBall z) = φ (h 1 (z, 0))
    rw [collarGlue_sphereToBall]
    exact congrArg (fun x => φ (h 1 x)) (hQ z)
  · exact collarGlue_rel (fun y (L : D →L[ℝ] E × (Fin ξ.rank → ℝ) × (Fin (s + 1 + j) → ℝ)) =>
        ∀ (h' : EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1)))
          (w : Fin ξ.amb → ℝ) (c : Fin (s + j) → ℝ), L (h', ξ.proj y w, c) = L (h', w, c))
      hΦp (fun p h' w c => by
        rw [hΨa, hΨa]
        exact congrArg (fun y => collarOutput E ξ.rank s j (y, side p (h', w, c)))
          (F.apply_proj (base p) (A p h') w (castC c)))
  · refine collarGlue_rel (fun y (L : D →L[ℝ] E × (Fin ξ.rank → ℝ) × (Fin (s + 1 + j) → ℝ)) =>
        BijOn L {q | ξ.proj y q.2.1 = q.2.1} univ) hΦb (fun p => ?_)
    set z : HandleSphere (k + 1) := p.2 with hz
    set DN : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1 - 1)) :=
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) (𝓡 (k + 1 - 1)) (sphereRetract k) z.1 with hDN
    set dh : (EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ] E :=
      mfderiv (tubeModel (k + 1) k) J (h p.1) (Q (z.1, 0)) with hdh
    have hdhb : Bijective dh := hb p.1 (Q (z.1, 0))
    have hAa : ∀ a e, A p (a, e) = dh (DN a, e) := fun a e =>
      congrArg dh (mfderiv_polarTube z (a, e))
    have hFb := F.bijOn (base p)
    refine ⟨fun _ _ => mem_univ _, fun a ha b hb' hab => ?_, fun t _ => ?_⟩
    · rw [hΨa, hΨa] at hab
      obtain ⟨hy, hsd⟩ := Prod.ext_iff.1 (collarOutput_injective E ξ.rank s j hab)
      have h₁ := hFb.injOn (show inner' p a ∈ _ from ha) (show inner' p b ∈ _ from hb') hy
      obtain ⟨⟨a₁, e₁⟩, w₁, c₁⟩ := a
      obtain ⟨⟨a₂, e₂⟩, w₂, c₂⟩ := b
      obtain ⟨hu, h₂⟩ := Prod.ext_iff.1 h₁
      obtain ⟨hw, hc₁⟩ := Prod.ext_iff.1 h₂
      obtain ⟨hr, hc₂⟩ := Prod.ext_iff.1 hsd
      change A p (a₁, e₁) = A p (a₂, e₂) at hu
      rw [hAa, hAa] at hu
      obtain ⟨hv, he⟩ := Prod.ext_iff.1 (hdhb.injective hu)
      change DN a₁ = DN a₂ at hv
      change ⟪(z : EuclideanSpace ℝ (Fin (k + 1))), a₁⟫ =
        ⟪(z : EuclideanSpace ℝ (Fin (k + 1))), a₂⟫ at hr
      have haa : a₁ = a₂ := by
        rw [← mfderiv_val_sphereRetract_add z a₁, ← mfderiv_val_sphereRetract_add z a₂, ← hDN, hv, hr]
      have hcc : c₁ = c₂ := by
        funext i
        refine Fin.addCases (fun i => ?_) (fun i => ?_) i
        · exact congrFun hc₁ i
        · exact congrFun hc₂ i
      exact Prod.ext (Prod.ext haa he) (Prod.ext hw hcc)
    · obtain ⟨⟨y, r, tail⟩, ht⟩ := collarOutput_surjective E ξ.rank s j t
      obtain ⟨⟨u, w, c₀⟩, hm, hFm⟩ := hFb.surjOn (mem_univ
        (show E × (Fin ξ.rank → ℝ) × (Fin s → ℝ) from y))
      obtain ⟨⟨v, e⟩, hve⟩ := hdhb.surjective u
      set a : EuclideanSpace ℝ (Fin (k + 1)) := (show EuclideanSpace ℝ (Fin (k + 1)) from
        mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
          ((↑) : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) z v) + r • z.1 with ha
      have hDa : DN a = v := mfderiv_sphereRetract_coe z v r
      have hra : ⟪(z : EuclideanSpace ℝ (Fin (k + 1))), a⟫ = r := by
        rw [ha, inner_add_right, inner_mfderiv_coe_sphere, real_inner_smul_right,
          real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 z.2, one_pow, mul_one, zero_add]
      have hcast : castC (Fin.append c₀ tail) = c₀ := funext fun i => Fin.append_left c₀ tail i
      have hlast : lastC (Fin.append c₀ tail) = tail := funext fun i => Fin.append_right c₀ tail i
      have hin : inner' p ((a, e), w, Fin.append c₀ tail) = (u, w, c₀) := by
        refine Prod.ext ?_ (Prod.ext rfl hcast)
        change A p (a, e) = u
        rw [hAa, hDa]
        exact hve
      refine ⟨((a, e), w, Fin.append c₀ tail), hm, ?_⟩
      rw [hΨa, hin, ← ht]
      exact congrArg _ (Prod.ext hFm (Prod.ext hra hlast))
  · intro z v r e w c
    have key : A (1, z) ((show EuclideanSpace ℝ (Fin (k + 1)) from
        mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
          ((↑) : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) z v) + r • z.1, e) =
        (show (EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ] E from
          mfderiv (tubeModel (k + 1) k) J (h 1) (Q (z.1, 0))) (v, e) := by
      change (show (EuclideanSpace ℝ (Fin (k + 1 - 1)) ×
            EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ] E from
          mfderiv (tubeModel (k + 1) k) J (h 1) (Q (z.1, 0)))
          (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)) × EuclideanSpace ℝ (Fin (k + 1)))
            (tubeModel (k + 1) k) Q (z.1, 0) _) = _
      exact congrArg _ ((mfderiv_polarTube z _).trans
        (Prod.ext (mfderiv_sphereRetract_coe z v r) rfl))
    have hr : ⟪(z : EuclideanSpace ℝ (Fin (k + 1))), (show EuclideanSpace ℝ (Fin (k + 1)) from
        mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
          ((↑) : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) z v) + r • z.1⟫ = r := by
      rw [inner_add_right, inner_mfderiv_coe_sphere, real_inner_smul_right,
        real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 z.2, one_pow, mul_one, zero_add]
    have hy : F.toFun (base (1, z)) (inner' (1, z) (((show EuclideanSpace ℝ (Fin (k + 1)) from
          mfderiv (𝓡 (k + 1 - 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
            ((↑) : HandleSphere (k + 1) → EuclideanSpace ℝ (Fin (k + 1))) z v) + r • z.1, e),
          w, c)) =
        F.toFun (h 1 (z, 0)) (mfderiv (tubeModel (k + 1) k) J (h 1) (z, 0) (v, e), w,
          fun i => c (Fin.castAdd j i)) := by
      change F.toFun (h 1 (Q (z.1, 0))) (A (1, z) (_, e), w, fun i => c (Fin.castAdd j i)) = _
      rw [key]
      exact congrArg (fun x => (show E × (Fin ξ.rank → ℝ) × (Fin s → ℝ) from
        F.toFun (h 1 x) (mfderiv (tubeModel (k + 1) k) J (h 1) x (v, e), w,
          fun i => c (Fin.castAdd j i)))) (hQ z)
    intro y
    rw [collarGlue_sphereToBall, hΨa, hy]
    change _ = collarOutput E ξ.rank s j (y, (r, fun i => c (Fin.natAdd s i)))
    exact congrArg (fun q => collarOutput E ξ.rank s j (y, q)) (Prod.ext hr rfl)

theorem mfderiv_chart_eq_trivializationAt {x y : M} (hy : y ∈ (chartAt H x).source)
    (v : TangentSpace J y) :
    (show E →L[ℝ] E from mfderiv J J (chartAt H x) y) v =
      (trivializationAt E (TangentSpace J) x ⟨y, v⟩).2 := by
  have h : MDifferentiableAt J J (chartAt H x) y :=
    mdifferentiableAt_atlas (chart_mem_atlas H x) hy
  rw [h.mfderiv, TangentBundle.trivializationAt_apply]
  rfl

theorem sign_mfderiv_of_regularHomotopy [FiniteDimensional ℝ E] (o : Orientation J w U φ)
    {N : Type*} [NormedAddCommGroup N] [NormedSpace ℝ N] [FiniteDimensional ℝ N]
    (S : E ≃L[ℝ] N) (h : I → HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → M)
    (hb : ∀ t p, Bijective (mfderiv (tubeModel (k + 1) k) J (h t) p))
    (hc : Continuous fun q : I × TangentBundle (tubeModel (k + 1) k)
      (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
        tangentMap (tubeModel (k + 1) k) J (h q.1) q.2)
    (γ : C(I, Cover U φ)) (p : HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)))
    (hγ : ∀ t, (γ t).1.1 = h t p)
    (T : N ≃L[ℝ] EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1)))
    (D : I → (EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ] E)
    (hD : ∀ t, D t = mfderiv (tubeModel (k + 1) k) J (h t) p) :
    (o.sign (γ 0) : ℤ) * (SignType.sign (LinearMap.det
        (T.toContinuousLinearMap.toLinearMap ∘ₗ S.toContinuousLinearMap.toLinearMap ∘ₗ
          (D 0).toLinearMap)) : ℤ) =
      (o.sign (γ 1) : ℤ) * (SignType.sign (LinearMap.det
        (T.toContinuousLinearMap.toLinearMap ∘ₗ S.toContinuousLinearMap.toLinearMap ∘ₗ
          (D 1).toLinearMap)) : ℤ) := by
  set R : E →L[ℝ] EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1)) :=
    T.toContinuousLinearMap.comp S.toContinuousLinearMap with hR
  set L : E ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1)) :=
    S.toLinearEquiv.trans T.toLinearEquiv with hL
  set c : I → ℤ := fun t => (o.sign (γ t) : ℤ) *
    (SignType.sign ((R.comp (D t)).det) : ℤ) with hc'
  suffices hlc : IsLocallyConstant c from hlc.apply_eq_of_preconnectedSpace 0 1
  refine (IsLocallyConstant.iff_eventually_eq c).2 fun t₀ => ?_
  set x := γ t₀ with hx
  set χ := chartAt H x.1.1 with hχ
  set B : I → (EuclideanSpace ℝ (Fin (k + 1 - 1)) × EuclideanSpace ℝ (Fin (k + 1))) →L[ℝ] E :=
    fun t => (show E →L[ℝ] E from mfderiv J J χ (h t p)).comp (D t) with hB
  have hsource : ∀ᶠ t in 𝓝 t₀, h t p ∈ χ.source := by
    have hcont : Continuous fun t => h t p := by
      have e : (fun t => h t p) = fun t => (γ t).1.1 := funext fun t => (hγ t).symm
      rw [e]
      exact continuous_fst.comp (continuous_subtype_val.comp γ.continuous)
    refine hcont.continuousAt.preimage_mem_nhds (χ.open_source.mem_nhds ?_)
    rw [← hγ]
    exact mem_chart_source _ _
  have hBc : ContinuousAt B t₀ := by
    refine continuousAt_clm_apply.2 fun u => ?_
    have hT : Continuous fun t => tangentMap (tubeModel (k + 1) k) J (h t) ⟨p, u⟩ :=
      hc.comp (continuous_id.prodMk continuous_const)
    have hbase : tangentMap (tubeModel (k + 1) k) J (h t₀) ⟨p, u⟩ ∈
        (trivializationAt E (TangentSpace J) x.1.1).source := by
      rw [Bundle.Trivialization.mem_source, TangentBundle.trivializationAt_baseSet]
      change h t₀ p ∈ χ.source
      rw [← hγ]
      exact mem_chart_source _ _
    have h₁ : ContinuousAt (fun t => (trivializationAt E (TangentSpace J) x.1.1
        (tangentMap (tubeModel (k + 1) k) J (h t) ⟨p, u⟩)).2) t₀ :=
      continuous_snd.continuousAt.comp
        (ContinuousAt.comp (x := t₀) (f := fun t => tangentMap (tubeModel (k + 1) k) J (h t) ⟨p, u⟩)
          ((trivializationAt E (TangentSpace J) x.1.1).continuousAt hbase) hT.continuousAt)
    refine h₁.congr ?_
    filter_upwards [hsource] with t ht
    change _ = (show E →L[ℝ] E from mfderiv J J χ (h t p)) (D t u)
    rw [hD]
    exact (mfderiv_chart_eq_trivializationAt ht _).symm
  have hcompat : ∀ᶠ t in 𝓝 t₀, (o.sign (γ t) : ℤ) = o.sign x *
      (SignType.sign (show E →L[ℝ] E from mfderiv J J χ (h t p)).det : ℤ) := by
    refine (γ.continuous.continuousAt.eventually (o.compatible x)).mono fun t ht => ?_
    rw [← hγ]
    exact ht
  have hDne : ∀ t, (R.comp (D t)).det ≠ 0 := by
    intro t
    have h₁ : Bijective (R.comp (D t)) := by
      have h₂ : Bijective (D t) := by
        rw [hD]
        exact hb t p
      exact L.bijective.comp h₂
    exact (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective (R.comp (D t)).toLinearMap h₁)).ne_zero
  have hmul : ∀ t, (R.comp (B t)).det =
      (show E →L[ℝ] E from mfderiv J J χ (h t p)).det * (R.comp (D t)).det := by
    intro t
    set A : E →L[ℝ] E := mfderiv J J χ (h t p) with hA
    have e : (R.comp (B t)).toLinearMap =
        (L.toLinearMap ∘ₗ A.toLinearMap ∘ₗ L.symm.toLinearMap) ∘ₗ (R.comp (D t)).toLinearMap := by
      refine LinearMap.ext fun u => ?_
      change L (A (D t u)) = L (A (L.symm (L (D t u))))
      rw [L.symm_apply_apply]
    change LinearMap.det (R.comp (B t)).toLinearMap = _
    rw [e, LinearMap.det_comp, LinearMap.det_conj]
  have hkey : ∀ᶠ t in 𝓝 t₀, c t = o.sign x * (SignType.sign ((R.comp (B t)).det) : ℤ) := by
    filter_upwards [hcompat] with t ht
    change (o.sign (γ t) : ℤ) * (SignType.sign ((R.comp (D t)).det) : ℤ) = _
    rw [ht, hmul, sign_mul, SignType.coe_mul, mul_assoc]
  have hne : (R.comp (B t₀)).det ≠ 0 := by
    rw [hmul]
    refine mul_ne_zero (fun h0 => ?_) (hDne t₀)
    have h₁ := hcompat.self_of_nhds
    rw [h0, sign_zero, SignType.coe_zero, mul_zero] at h₁
    exact (o.sign (γ t₀)).ne_zero h₁
  have hdet : ContinuousAt (fun t => (R.comp (B t)).det) t₀ :=
    ContinuousLinearMap.continuous_det.continuousAt.comp (continuousAt_const.clm_comp hBc)
  have hsign : ∀ᶠ t in 𝓝 t₀,
      SignType.sign ((R.comp (B t)).det) = SignType.sign ((R.comp (B t₀)).det) := by
    have h₁ := (continuousAt_sign_of_ne_zero hne).tendsto.comp hdet.tendsto
    rw [nhds_discrete SignType, Filter.tendsto_pure] at h₁
    exact h₁
  filter_upwards [hkey, hsign] with t ht hs
  rw [ht, hkey.self_of_nhds, hs]

end FramedHomotopy

def tubeSplitEquiv (k : ℕ) : (Fin (k + (k + 1)) → ℝ) ≃L[ℝ]
    EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (k + 1)) :=
  (LinearEquiv.ofBijective (tubeSplit k) (by
    constructor
    · intro a b h
      obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · exact congrFun (WithLp.toLp_injective 2 h₁) i
      · exact congrFun (WithLp.toLp_injective 2 h₂) i
    · rintro ⟨x, y⟩
      refine ⟨Fin.append x.ofLp y.ofLp, Prod.ext ?_ ?_⟩
      · exact congrArg (WithLp.toLp 2) (funext fun i => Fin.append_left x.ofLp y.ofLp i)
      · exact congrArg (WithLp.toLp 2) (funext fun i =>
          Fin.append_right x.ofLp y.ofLp i))).toContinuousLinearEquiv

section FramedTube

variable {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y] {M : Type u}
  [TopologicalSpace M] {U : UniversalCover π Y} {φ : C(M, Y)} {E H : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [ChartedSpace H M] [IsManifold J ∞ M] {k s : ℕ} {ξ : ProjectionBundle Y}

theorem isFramedTube_of_regularHomotopy [FiniteDimensional ℝ E]
    (F : StableFraming J (ξ.pullback φ) s) (o : Orientation J w U φ)
    (e : (Fin (k + (k + 1)) → ℝ) ≃L[ℝ] E) (f g : FramedTube U φ k) (hf : IsFramedTube F o e f)
    (h : I → HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1)) → M)
    (hs : ∀ t, ContMDiff (tubeModel (k + 1) k) J ∞ (h t))
    (hb : ∀ t p, Bijective (mfderiv (tubeModel (k + 1) k) J (h t) p))
    (hc : Continuous fun q : I × TangentBundle (tubeModel (k + 1) k)
      (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
        tangentMap (tubeModel (k + 1) k) J (h q.1) q.2)
    (Γ : C(I × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))), Cover U φ))
    (hΓ : ∀ t p, (Γ (t, p)).1.1 = h t p) (h0 : ∀ p, Γ (0, p) = f p) (h1 : ∀ p, Γ (1, p) = g p)
    (hg : IsOpenEmbedding fun p => (g p).1.1) (hi : ∀ t p, J.IsInteriorPoint (h t p)) :
    IsFramedTube F o e g := by
  have e₀ : (fun p => (f p).1.1) = h 0 := funext fun p => by rw [← h0, hΓ]
  have e₁ : (fun p => (g p).1.1) = h 1 := funext fun p => by rw [← h1, hΓ]
  have hhc : Continuous fun q : I × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
      h q.1 q.2 := by
    have e' : (fun q : I × (HandleSphere (k + 1) × EuclideanSpace ℝ (Fin (k + 1))) =>
        h q.1 q.2) = fun q => (Γ q).1.1 := funext fun q => (hΓ q.1 q.2).symm
    rw [e']
    exact continuous_fst.comp (continuous_subtype_val.comp Γ.continuous)
  refine ⟨⟨hg, ?_⟩, fun p => ?_, ?_, fun a => ?_⟩
  · rw [e₁]
    exact isLocalDiffeomorph_of_bijective_mfderiv (hs 1) (hb 1) (hi 1)
  · rw [congrFun e₁ p]
    exact hi 1 p
  · obtain ⟨β, hβ, hF⟩ := hf.framed
    rw [e₀] at hF
    obtain ⟨γ, hγ, hG⟩ := framingExtendsIn_of_regularHomotopy F h hhc hb hc β.disc
      (fun z => by rw [β.disc_sphere, hβ, congrFun e₀]) hF
    exact ⟨γ, fun z => by rw [hγ, congrFun e₁], e₁ ▸ hG⟩
  · have hsign := sign_mfderiv_of_regularHomotopy o e.symm h hb hc
      (Γ.comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I (a, 0)))) (a, 0)
      (fun t => hΓ t (a, 0)) (tubeSplitEquiv k)
      (fun t => mfderiv (tubeModel (k + 1) k) J (h t) (a, 0)) (fun _ => rfl)
    change (o.sign (Γ (0, (a, 0))) : ℤ) * _ = (o.sign (Γ (1, (a, 0))) : ℤ) * _ at hsign
    rw [h0, h1, ← e₀, ← e₁] at hsign
    have hfa := hf.tubeSign_eq a
    unfold tubeSign at hfa ⊢
    rw [mul_right_comm] at hfa ⊢
    exact (congrArg (· * sphereSign k a) hsign).symm.trans hfa

end FramedTube

end Novikov.WallSurgery.Odd
