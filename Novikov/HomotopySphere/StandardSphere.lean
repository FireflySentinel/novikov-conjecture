module

public import Novikov.HomotopySphere.SumDefinition
public import Novikov.HomotopySphere.Framed.Universe
public import Novikov.ClosedFundamentalClass
public import Mathlib.Geometry.Manifold.Instances.Sphere

@[expose] public section

noncomputable section

open Set Function Metric Topology Module Matrix
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel HandleSphere)

variable {n : ℕ}

def inversionFour (y : Fin n → ℝ) : Fin n → ℝ :=
  (4 / ∑ i, y i ^ 2) • y

def flipCoordinate (j : Fin n) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun y => update y j (-y j)
      map_add' := fun a b => by
        ext i
        by_cases h : i = j
        · subst h
          simp [add_comm]
        · simp [h]
      map_smul' := fun c a => by
        ext i
        by_cases h : i = j
        · subst h
          simp
        · simp [h]
      invFun := fun y => update y j (-y j)
      left_inv := fun y => by
        ext i
        by_cases h : i = j
        · subst h
          simp
        · simp [h]
      right_inv := fun y => by
        ext i
        by_cases h : i = j
        · subst h
          simp
        · simp [h] }

theorem flipCoordinate_apply (j : Fin n) (y : Fin n → ℝ) :
    flipCoordinate j y = update y j (-y j) :=
  rfl

theorem det_flipCoordinate (j : Fin n) :
    (flipCoordinate j : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).det = -1 := by
  have h : LinearMap.toMatrix' (flipCoordinate j).toLinearEquiv.toLinearMap =
      diagonal fun i => if i = j then (-1 : ℝ) else 1 := by
    ext a b
    rw [LinearMap.toMatrix'_apply]
    change update (Pi.single b (1 : ℝ) : Fin n → ℝ) j
      (-((Pi.single b (1 : ℝ) : Fin n → ℝ) j)) a = _
    by_cases ha : a = j
    · subst ha
      by_cases hb : a = b
      · subst hb
        simp
      · simp [hb]
    · by_cases hb : a = b
      · subst hb
        simp [ha]
      · simp [ha, hb]
  change LinearMap.det (flipCoordinate j).toLinearEquiv.toLinearMap = -1
  rw [← LinearMap.det_toMatrix', h, det_diagonal, Finset.prod_ite_eq' Finset.univ j]
  simp

theorem sum_sq_pos {y : Fin n → ℝ} (hy : y ≠ 0) : 0 < ∑ i, y i ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨i, Finset.mem_univ _, sq_pos_of_ne_zero (by simpa using hi)⟩

theorem det_fderiv_flip_inversionFour (j : Fin n) {y : Fin n → ℝ} (hy : y ≠ 0) :
    0 < (fderiv ℝ (fun z => flipCoordinate j (inversionFour z)) y).det := by
  set s := ∑ i, y i ^ 2 with hs
  have hs0 : 0 < s := sum_sq_pos hy
  set ds : (Fin n → ℝ) →L[ℝ] ℝ := ∑ i, (2 * y i) • ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin n => ℝ) i with hds
  have h₁ : HasFDerivAt (fun z : Fin n → ℝ => ∑ i, z i ^ 2) ds y := by
    refine HasFDerivAt.fun_sum fun i _ => ?_
    have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) i).hasFDerivAt
      (x := y)).pow 2
    simpa using h
  set dc : (Fin n → ℝ) →L[ℝ] ℝ := (-4 / s ^ 2) • ds with hdc
  have h₂ : HasFDerivAt (fun z : Fin n → ℝ => 4 / ∑ i, z i ^ 2) dc y := by
    have hinv := (hasDerivAt_inv hs0.ne').const_mul 4
    have h := hinv.comp_hasFDerivAt y h₁
    have e : dc = (4 * -(s ^ 2)⁻¹) • ds := by
      rw [hdc]
      congr 1
      ring
    rw [e]
    exact h
  set A := (4 / s) • ContinuousLinearMap.id ℝ (Fin n → ℝ) + dc.smulRight y with hA
  have h₃ : HasFDerivAt inversionFour A y := h₂.smul (hasFDerivAt_id y)
  have h₄ : HasFDerivAt (fun z => flipCoordinate j (inversionFour z))
      ((flipCoordinate j : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).comp A) y :=
    (flipCoordinate j).hasFDerivAt.comp y h₃
  rw [h₄.fderiv]
  have hdet : A.det = -(4 / s) ^ n := by
    have hm : LinearMap.toMatrix' A.toLinearMap =
        (4 / s) • (1 + vecMulVec ((-2 / s) • y) y) := by
      ext a b
      rw [LinearMap.toMatrix'_apply]
      change (4 / s) * (Pi.single b 1 : Fin n → ℝ) a + dc (Pi.single b 1) * y a = _
      have hb : ds (Pi.single b 1) = 2 * y b := by
        rw [hds, _root_.sum_apply, Finset.sum_eq_single b]
        · simp
        · intro i _ hi
          simp [hi]
        · simp
      rw [hdc, _root_.smul_apply, hb]
      simp only [Matrix.smul_apply, Matrix.add_apply, vecMulVec_apply, Pi.smul_apply,
        smul_eq_mul, one_apply, Pi.single_apply]
      split_ifs <;> field_simp
    change LinearMap.det A.toLinearMap = _
    rw [← LinearMap.det_toMatrix', hm, det_smul, Fintype.card_fin, vecMulVec_eq (Fin 1),
      det_one_add_replicateCol_mul_replicateRow]
    have e : y ⬝ᵥ ((-2 / s) • y) = -2 := by
      rw [dotProduct_smul, smul_eq_mul, show y ⬝ᵥ y = s by
        simp only [dotProduct, hs, pow_two]]
      field_simp
    rw [e]
    ring
  change 0 < LinearMap.det ((flipCoordinate j).toLinearEquiv.toLinearMap ∘ₗ A.toLinearMap)
  rw [LinearMap.det_comp]
  change 0 < (flipCoordinate j : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)).det * A.det
  rw [det_flipCoordinate, hdet, neg_one_mul, neg_neg]
  positivity

abbrev RoundSphere (n : ℕ) : Type :=
  sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

def northPole (n : ℕ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  EuclideanSpace.single 0 1

theorem norm_northPole : ‖northPole n‖ = 1 := by
  simp [northPole]

theorem norm_neg_northPole : ‖-northPole n‖ = 1 := by
  rw [norm_neg, norm_northPole]

theorem northPole_ne_zero : northPole n ≠ 0 := by
  rw [← norm_ne_zero_iff, norm_northPole]
  exact one_ne_zero

theorem finrank_euclidean_fact (n : ℕ) :
    Fact (finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

attribute [local instance] finrank_euclidean_fact

def equatorIsometry (n : ℕ) : (ℝ ∙ northPole n)ᗮ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (OrthonormalBasis.fromOrthogonalSpanSingleton n northPole_ne_zero).repr

def antipodalIsometry (n : ℕ) : (ℝ ∙ -northPole n)ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ northPole n)ᗮ :=
  LinearIsometryEquiv.ofEq _ _ (by rw [← Set.neg_singleton, Submodule.span_neg])

def equatorCoordinates (n : ℕ) : (ℝ ∙ northPole n)ᗮ ≃ₜ (Fin n → ℝ) :=
  (equatorIsometry n).toHomeomorph.trans
    (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ).toHomeomorph

theorem sum_sq_equatorCoordinates (w : (ℝ ∙ northPole n)ᗮ) :
    ∑ i, equatorCoordinates n w i ^ 2 = ‖(w : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 := by
  change ∑ i, (equatorIsometry n w) i ^ 2 = ‖w‖ ^ 2
  rw [← (equatorIsometry n).norm_map w, EuclideanSpace.real_norm_sq_eq]

def northChart (n : ℕ) : OpenPartialHomeomorph (RoundSphere n) (Fin n → ℝ) :=
  (stereographic norm_northPole).transHomeomorph (equatorCoordinates n)

def southChart (n : ℕ) (j : Fin n) : OpenPartialHomeomorph (RoundSphere n) (Fin n → ℝ) :=
  (stereographic norm_neg_northPole).transHomeomorph
    (((antipodalIsometry n).toHomeomorph.trans (equatorCoordinates n)).trans
      (flipCoordinate j).toHomeomorph)

theorem stereographic_neg_stereographic_symm {v : EuclideanSpace ℝ (Fin (n + 1))}
    (hv : ‖v‖ = 1) (hv' : ‖-v‖ = 1) (w : (ℝ ∙ v)ᗮ) :
    ((stereographic hv' ((stereographic hv).symm w) : (ℝ ∙ -v)ᗮ) :
      EuclideanSpace ℝ (Fin (n + 1))) =
      (4 / ‖(w : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2) • (w : EuclideanSpace ℝ (Fin (n + 1))) := by
  have hvx : ⟪v, (w : EuclideanSpace ℝ (Fin (n + 1)))⟫ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.1 w.2
  have hvv : ⟪v, v⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hv, one_pow]
  have hyv : (((stereographic hv).symm w : RoundSphere n) : EuclideanSpace ℝ (Fin (n + 1))) =
      (‖(w : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 + 4)⁻¹ •
        ((4 : ℝ) • (w : EuclideanSpace ℝ (Fin (n + 1))) +
          (‖(w : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 - 4) • v) := rfl
  have hinner : ⟪v, (((stereographic hv).symm w : RoundSphere n) :
      EuclideanSpace ℝ (Fin (n + 1)))⟫ =
      (‖(w : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 + 4)⁻¹ *
        (‖(w : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 - 4) := by
    rw [hyv, inner_smul_right, inner_add_right, inner_smul_right, inner_smul_right, hvx, hvv,
      mul_zero, zero_add, mul_one]
  have hproj : (((ℝ ∙ -v)ᗮ.orthogonalProjectionOnto
      (((stereographic hv).symm w : RoundSphere n) : EuclideanSpace ℝ (Fin (n + 1))) :
        (ℝ ∙ -v)ᗮ) : EuclideanSpace ℝ (Fin (n + 1))) =
      (‖(w : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 + 4)⁻¹ •
        ((4 : ℝ) • (w : EuclideanSpace ℝ (Fin (n + 1)))) := by
    have e : (ℝ ∙ -v)ᗮ = (ℝ ∙ v)ᗮ := by rw [← Set.neg_singleton, Submodule.span_neg]
    have hxm : (w : EuclideanSpace ℝ (Fin (n + 1))) ∈ (ℝ ∙ -v)ᗮ := by
      rw [e]
      exact w.2
    have hvm : v ∈ (ℝ ∙ -v)ᗮᗮ := by
      rw [e, Submodule.orthogonal_orthogonal]
      exact Submodule.mem_span_singleton_self v
    rw [← Submodule.starProjection_apply, hyv, map_smul, map_add, map_smul, map_smul,
      Submodule.starProjection_eq_self_iff.2 hxm,
      Submodule.starProjection_apply_eq_zero_iff (K := (ℝ ∙ -v)ᗮ) |>.2 hvm, smul_zero, add_zero]
  rw [stereographic_apply, Submodule.coe_smul, hproj, inner_neg_left, hinner, smul_smul,
    smul_smul]
  congr 1
  by_cases h0 : ‖(w : EuclideanSpace ℝ (Fin (n + 1)))‖ = 0
  · simp [h0]
  have h2 : (1 : ℝ) - -((‖(w : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 + 4)⁻¹ *
      (‖(w : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 - 4)) =
      2 * ‖(w : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 /
        (‖(w : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 + 4) := by
    field_simp
    ring
  rw [h2]
  field_simp

theorem stereographic_antipodal (w : (ℝ ∙ northPole n)ᗮ) :
    ((antipodalIsometry n (stereographic norm_neg_northPole
        ((stereographic norm_northPole).symm w)) : (ℝ ∙ northPole n)ᗮ) :
      EuclideanSpace ℝ (Fin (n + 1))) =
      (4 / ‖(w : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2) • (w : EuclideanSpace ℝ (Fin (n + 1))) :=
  (LinearIsometryEquiv.coe_ofEq_apply _ _).trans
    (stereographic_neg_stereographic_symm norm_northPole norm_neg_northPole w)

theorem stereographic_antipode_eq_zero {v : EuclideanSpace ℝ (Fin (n + 1))} (hv : ‖v‖ = 1)
    (x : RoundSphere n) (hx : (x : EuclideanSpace ℝ (Fin (n + 1))) = -v) :
    stereographic hv x = 0 := by
  have hm : (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ (ℝ ∙ v)ᗮᗮ := by
    rw [hx, Submodule.orthogonal_orthogonal]
    exact neg_mem (Submodule.mem_span_singleton_self v)
  have h : (ℝ ∙ v)ᗮ.orthogonalProjectionOnto (x : EuclideanSpace ℝ (Fin (n + 1))) = 0 := by
    refine Subtype.ext ?_
    rw [← Submodule.starProjection_apply]
    exact (Submodule.starProjection_apply_eq_zero_iff (K := (ℝ ∙ v)ᗮ)).2 hm
  rw [stereographic_apply, h, smul_zero]

theorem equatorCoordinates_zero : equatorCoordinates n 0 = 0 := by
  change (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ) (equatorIsometry n 0) = 0
  rw [map_zero, map_zero]

def northPoint (n : ℕ) : RoundSphere n :=
  ⟨northPole n, by simp [norm_northPole]⟩

def southPoint (n : ℕ) : RoundSphere n :=
  ⟨-northPole n, by simp [norm_northPole]⟩

theorem southPoint_ne_northPoint : southPoint n ≠ northPoint n := fun h => by
  have h' : -northPole n = northPole n := congrArg Subtype.val h
  have h0 : northPole n = 0 := by
    have := neg_eq_iff_add_eq_zero.1 h'
    rw [← two_smul ℝ] at this
    exact (smul_eq_zero.1 this).resolve_left two_ne_zero
  exact northPole_ne_zero h0

theorem northChart_southPoint : northChart n (southPoint n) = 0 := by
  have h : stereographic (norm_northPole (n := n)) (southPoint n) = 0 :=
    stereographic_antipode_eq_zero _ _ rfl
  change equatorCoordinates n (stereographic norm_northPole (southPoint n)) = 0
  rw [h, equatorCoordinates_zero]

theorem southChart_northPoint (j : Fin n) : southChart n j (northPoint n) = 0 := by
  have h : stereographic (norm_neg_northPole (n := n)) (northPoint n) = 0 :=
    stereographic_antipode_eq_zero _ _ (neg_neg _).symm
  change flipCoordinate j (equatorCoordinates n (antipodalIsometry n
    (stereographic norm_neg_northPole (northPoint n)))) = 0
  rw [h, map_zero, equatorCoordinates_zero, map_zero]

theorem southPoint_mem_northChart_source : southPoint n ∈ (northChart n).source := by
  change southPoint n ∈ (stereographic (norm_northPole (n := n))).source
  rw [stereographic_source]
  exact southPoint_ne_northPoint

theorem northPoint_mem_southChart_source (j : Fin n) :
    northPoint n ∈ (southChart n j).source := by
  change northPoint n ∈ (stereographic (norm_neg_northPole (n := n))).source
  rw [stereographic_source]
  intro h
  exact southPoint_ne_northPoint (Subtype.ext (congrArg Subtype.val h).symm)

theorem northChart_symm_trans_southChart (j : Fin n) (z : Fin n → ℝ) :
    southChart n j ((northChart n).symm z) = flipCoordinate j (inversionFour z) := by
  set w : (ℝ ∙ northPole n)ᗮ := (equatorCoordinates n).symm z with hw
  have hz : equatorCoordinates n w = z := (equatorCoordinates n).apply_symm_apply z
  change flipCoordinate j (equatorCoordinates n (antipodalIsometry n
    (stereographic norm_neg_northPole ((stereographic norm_northPole).symm w)))) = _
  congr 1
  have h : antipodalIsometry n (stereographic norm_neg_northPole
      ((stereographic norm_northPole).symm w)) =
      (4 / ‖(w : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2) • w :=
    Subtype.ext (stereographic_antipodal w)
  rw [h, ← sum_sq_equatorCoordinates, hz]
  have hlin : ∀ (c : ℝ), equatorCoordinates n (c • w) = c • equatorCoordinates n w := fun c => by
    change (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ) (equatorIsometry n (c • w)) = _
    rw [map_smul, map_smul]
    rfl
  rw [hlin, hz]
  rfl

theorem flipCoordinate_inversionFour (j : Fin n) (z : Fin n → ℝ) :
    inversionFour (flipCoordinate j z) = flipCoordinate j (inversionFour z) := by
  have h : ∑ i, (flipCoordinate j z) i ^ 2 = ∑ i, z i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = j
    · subst hi
      simp [flipCoordinate_apply]
    · simp [flipCoordinate_apply, hi]
  rw [inversionFour, inversionFour, h, map_smul]

theorem southChart_symm_trans_northChart (j : Fin n) (z : Fin n → ℝ) (hz0 : z ≠ 0) :
    northChart n ((southChart n j).symm z) = flipCoordinate j (inversionFour z) := by
  have hflip : flipCoordinate j (inversionFour z) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (flipCoordinate j).injective, inversionFour, smul_eq_zero, not_or]
    exact ⟨(div_pos (by norm_num) (sum_sq_pos hz0)).ne', hz0⟩
  set t := flipCoordinate j (inversionFour z) with ht
  have hff (y : Fin n → ℝ) : flipCoordinate j (flipCoordinate j y) = y := by
    ext i
    by_cases hi : i = j
    · subst hi
      simp [flipCoordinate_apply]
    · simp [flipCoordinate_apply, hi]
  have h₁ : southChart n j ((northChart n).symm t) = z := by
    have h₂ : inversionFour (inversionFour z) = z := by
      have hs := sum_sq_pos hz0
      have e : ∑ i, (inversionFour z) i ^ 2 = 16 / ∑ i, z i ^ 2 := by
        simp only [inversionFour, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
        field_simp
        ring
      rw [inversionFour, e, inversionFour, smul_smul]
      have e' : 4 / (16 / ∑ i, z i ^ 2) * (4 / ∑ i, z i ^ 2) = 1 := by
        field_simp
        ring
      rw [e', one_smul]
    rw [northChart_symm_trans_southChart, ht, flipCoordinate_inversionFour, hff, h₂]
  have h₃ : (northChart n).symm t ∈ (southChart n j).source := by
    change (northChart n).symm t ∈ (stereographic (norm_neg_northPole (n := n))).source
    rw [stereographic_source]
    intro h
    have e : (northChart n).symm t = southPoint n :=
      Subtype.ext (congrArg Subtype.val (mem_singleton_iff.1 h))
    have h₄ : (northChart n) ((northChart n).symm t) = t := (northChart n).right_inv (mem_univ _)
    rw [e, northChart_southPoint] at h₄
    exact hflip h₄.symm
  have h₇ : (southChart n j).symm z = (northChart n).symm t := by
    rw [← h₁]
    exact (southChart n j).left_inv h₃
  rw [h₇]
  exact (northChart n).right_inv (mem_univ _)

@[implicit_reducible]
def orientedSphereCharts (n : ℕ) (j : Fin n) : ChartedSpace (Fin n → ℝ) (RoundSphere n) where
  atlas := {northChart n, southChart n j}
  chartAt x := haveI := Classical.dec ((x : EuclideanSpace ℝ (Fin (n + 1))) = northPole n)
    if (x : EuclideanSpace ℝ (Fin (n + 1))) = northPole n then southChart n j else northChart n
  mem_chart_source x := by
    split_ifs with h
    · change x ∈ (stereographic (norm_neg_northPole (n := n))).source
      rw [stereographic_source]
      intro hx
      have h' := congrArg Subtype.val (mem_singleton_iff.1 hx)
      have h'' : northPole n = -northPole n := h.symm.trans h'
      have h0 : northPole n = 0 := by
        have := eq_neg_iff_add_eq_zero.1 h''
        rw [← two_smul ℝ] at this
        exact (smul_eq_zero.1 this).resolve_left two_ne_zero
      exact northPole_ne_zero h0
    · change x ∈ (stereographic (norm_northPole (n := n))).source
      rw [stereographic_source]
      intro hx
      exact h (congrArg Subtype.val (mem_singleton_iff.1 hx))
  chart_mem_atlas x := by
    split_ifs
    exacts [Or.inr rfl, Or.inl rfl]

theorem transition_data (j : Fin n) :
    ∀ e ∈ ({northChart n, southChart n j} : Set (OpenPartialHomeomorph (RoundSphere n)
        (Fin n → ℝ))), ∀ e' ∈ ({northChart n, southChart n j} :
        Set (OpenPartialHomeomorph (RoundSphere n) (Fin n → ℝ))), ∀ z ∈ (e.symm.trans e').source,
      ContDiffAt ℝ ∞ (e.symm.trans e') z ∧ 0 < (fderiv ℝ (e.symm.trans e') z).det := by
  have hid : ∀ e : OpenPartialHomeomorph (RoundSphere n) (Fin n → ℝ),
      ∀ z ∈ (e.symm.trans e).source, ContDiffAt ℝ ∞ (e.symm.trans e) z ∧
        0 < (fderiv ℝ (e.symm.trans e) z).det := by
    intro e z hz
    have h : (e.symm.trans e) =ᶠ[𝓝 z] id := by
      filter_upwards [(e.symm.trans e).open_source.mem_nhds hz] with y hy
      exact e.right_inv hy.1
    refine ⟨contDiffAt_id.congr_of_eventuallyEq h, ?_⟩
    rw [h.fderiv_eq, fderiv_id]
    change 0 < LinearMap.det LinearMap.id
    rw [LinearMap.det_id]
    exact one_pos
  have hsmooth : ∀ y : Fin n → ℝ, y ≠ 0 →
      ContDiffAt ℝ ∞ (fun z => flipCoordinate j (inversionFour z)) y := fun y hy => by
    refine (flipCoordinate j).contDiff.contDiffAt.comp y ?_
    have hs : ContDiff ℝ ∞ fun z : Fin n → ℝ => ∑ i, z i ^ 2 :=
      ContDiff.sum fun i _ => ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ)
        i).contDiff).pow 2
    exact (contDiffAt_const.div hs.contDiffAt (sum_sq_pos hy).ne').smul contDiffAt_id
  have hcross : ∀ (e e' : OpenPartialHomeomorph (RoundSphere n) (Fin n → ℝ)),
      (∀ z ∈ (e.symm.trans e').source, z ≠ 0 ∧
        ∀ᶠ y in 𝓝 z, (e.symm.trans e') y = flipCoordinate j (inversionFour y)) →
      ∀ z ∈ (e.symm.trans e').source, ContDiffAt ℝ ∞ (e.symm.trans e') z ∧
        0 < (fderiv ℝ (e.symm.trans e') z).det := by
    intro e e' h z hz
    obtain ⟨hz0, he⟩ := h z hz
    have he' : (e.symm.trans e') =ᶠ[𝓝 z] fun y => flipCoordinate j (inversionFour y) := he
    refine ⟨(hsmooth z hz0).congr_of_eventuallyEq he', ?_⟩
    rw [he'.fderiv_eq]
    exact det_fderiv_flip_inversionFour j hz0
  have hNS : ∀ z ∈ ((northChart n).symm.trans (southChart n j)).source, z ≠ 0 ∧
      ∀ᶠ y in 𝓝 z, ((northChart n).symm.trans (southChart n j)) y =
        flipCoordinate j (inversionFour y) := by
    intro z hz
    refine ⟨fun h0 => ?_, Filter.Eventually.of_forall fun y =>
      northChart_symm_trans_southChart j y⟩
    have h₁ : (northChart n).symm z ∈ (stereographic (norm_neg_northPole (n := n))).source := hz.2
    rw [stereographic_source] at h₁
    refine h₁ ?_
    have e : (northChart n).symm z = southPoint n := by
      rw [h0, ← northChart_southPoint]
      exact (northChart n).left_inv southPoint_mem_northChart_source
    exact mem_singleton_iff.2 (Subtype.ext (congrArg Subtype.val e))
  have hSN : ∀ z ∈ ((southChart n j).symm.trans (northChart n)).source, z ≠ 0 ∧
      ∀ᶠ y in 𝓝 z, ((southChart n j).symm.trans (northChart n)) y =
        flipCoordinate j (inversionFour y) := by
    intro z hz
    have hz0 : z ≠ 0 := fun h0 => by
      have h₁ : (southChart n j).symm z ∈ (stereographic (norm_northPole (n := n))).source := hz.2
      rw [stereographic_source] at h₁
      refine h₁ ?_
      have e : (southChart n j).symm z = northPoint n := by
        rw [h0, ← southChart_northPoint j]
        exact (southChart n j).left_inv (northPoint_mem_southChart_source j)
      exact mem_singleton_iff.2 (Subtype.ext (congrArg Subtype.val e))
    refine ⟨hz0, ?_⟩
    filter_upwards [isOpen_ne.mem_nhds hz0] with y hy0
    exact southChart_symm_trans_northChart j y hy0
  rintro e he e' he'
  rcases he with rfl | rfl <;> rcases he' with rfl | rfl
  exacts [hid _, hcross _ _ hNS, hcross _ _ hSN, hid _]

theorem isManifold_orientedSphereCharts (j : Fin n) :
    letI := orientedSphereCharts n j
    IsManifold (closedModel n) ∞ (RoundSphere n) := by
  let := orientedSphereCharts n j
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  intro z hz
  have hz' : z ∈ (e.symm.trans e').source := hz.1
  exact (transition_data j e he e' he' z hz').1.contDiffWithinAt

theorem contMDiff_northChart_symm (j : Fin n) :
    letI := orientedSphereCharts n j
    ContMDiff (closedModel n) (𝓡 n) ∞ (northChart n).symm ∧
      ContMDiff (closedModel n) (𝓡 n) ∞ (southChart n j).symm := by
  let := orientedSphereCharts n j
  have hstereo : ∀ (v : EuclideanSpace ℝ (Fin (n + 1))) (hv : ‖v‖ = 1)
      (L : (ℝ ∙ v)ᗮ ≃L[ℝ] (Fin n → ℝ)),
      ContMDiff (closedModel n) (𝓡 n) ∞
        fun z : Fin n → ℝ => (stereographic hv).symm (L.symm z) := by
    intro v hv L
    have h : ContDiff ℝ ∞ fun z : Fin n → ℝ => (‖((L.symm z : (ℝ ∙ v)ᗮ) :
        EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 + 4)⁻¹ •
          ((4 : ℝ) • ((L.symm z : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin (n + 1))) +
            (‖((L.symm z : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin (n + 1)))‖ ^ 2 - 4) • v) := by
      have hc : ContDiff ℝ ∞ fun z : Fin n → ℝ =>
          ((L.symm z : (ℝ ∙ v)ᗮ) : EuclideanSpace ℝ (Fin (n + 1))) :=
        (ℝ ∙ v)ᗮ.subtypeL.contDiff.comp L.symm.contDiff
      have hn := hc.norm_sq ℝ
      exact ((hn.add contDiff_const).inv fun z => by positivity).smul
        ((hc.const_smul (4 : ℝ)).add ((hn.sub contDiff_const).smul contDiff_const))
    exact h.contMDiff.codRestrict_sphere fun z => ((stereographic hv).symm (L.symm z)).2
  set LN : (ℝ ∙ northPole n)ᗮ ≃L[ℝ] (Fin n → ℝ) :=
    (equatorIsometry n).toContinuousLinearEquiv.trans
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ) with hLN
  set LS : (ℝ ∙ -northPole n)ᗮ ≃L[ℝ] (Fin n → ℝ) :=
    ((antipodalIsometry n).toContinuousLinearEquiv.trans LN).trans (flipCoordinate j) with hLS
  exact ⟨hstereo _ norm_northPole LN, hstereo _ norm_neg_northPole LS⟩

theorem contMDiffOn_northChart (j : Fin n) :
    ContMDiffOn (𝓡 n) 𝓘(ℝ, Fin n → ℝ) ∞ (northChart n) (northChart n).source ∧
      ContMDiffOn (𝓡 n) 𝓘(ℝ, Fin n → ℝ) ∞ (southChart n j) (southChart n j).source := by
  have hstereo : ∀ (v : EuclideanSpace ℝ (Fin (n + 1))) (hv : ‖v‖ = 1)
      (L : (ℝ ∙ v)ᗮ ≃L[ℝ] (Fin n → ℝ)),
      ContMDiffOn (𝓡 n) 𝓘(ℝ, Fin n → ℝ) ∞
        (fun x : RoundSphere n => L (stereographic hv x)) (stereographic hv).source := by
    intro v hv L x hx
    have h₁ : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (n + 1)) =>
        L ((2 / ((1 : ℝ) - innerSL ℝ v y)) • (ℝ ∙ v)ᗮ.orthogonalProjectionOnto y)) x := by
      have hc : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (n + 1)) =>
          2 / ((1 : ℝ) - innerSL ℝ v y)) x := by
        refine contDiffAt_const.div (contDiffAt_const.sub (innerSL ℝ v).contDiff.contDiffAt) ?_
        intro h
        have h' : ⟪v, (x : EuclideanSpace ℝ (Fin (n + 1)))⟫ = 1 := by
          have h'' : (1 : ℝ) - ⟪v, (x : EuclideanSpace ℝ (Fin (n + 1)))⟫ = 0 := h
          linarith
        have h'' := (inner_eq_one_iff_of_norm_eq_one hv
          (mem_sphere_zero_iff_norm.1 x.2)).1 h'
        rw [stereographic_source] at hx
        exact hx (mem_singleton_iff.2 (Subtype.ext h''.symm))
      have hp : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (n + 1)) =>
          (ℝ ∙ v)ᗮ.orthogonalProjectionOnto y) x :=
        ((ℝ ∙ v)ᗮ.orthogonalProjectionOnto).contDiff.contDiffAt
      have h₂ : ContDiffAt ℝ ∞ (fun y : EuclideanSpace ℝ (Fin (n + 1)) =>
          (2 / ((1 : ℝ) - innerSL ℝ v y)) • (ℝ ∙ v)ᗮ.orthogonalProjectionOnto y) x :=
        hc.smul hp
      exact L.contDiff.contDiffAt.comp (x : EuclideanSpace ℝ (Fin (n + 1))) h₂
    exact (h₁.contMDiffAt.comp x
      (contMDiff_coe_sphere (m := ∞) (n := n) x)).contMDiffWithinAt
  set LN : (ℝ ∙ northPole n)ᗮ ≃L[ℝ] (Fin n → ℝ) :=
    (equatorIsometry n).toContinuousLinearEquiv.trans
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin n => ℝ) with hLN
  set LS : (ℝ ∙ -northPole n)ᗮ ≃L[ℝ] (Fin n → ℝ) :=
    ((antipodalIsometry n).toContinuousLinearEquiv.trans LN).trans (flipCoordinate j) with hLS
  exact ⟨hstereo _ norm_northPole LN, hstereo _ norm_neg_northPole LS⟩

theorem exists_standardSphere_data (hn : 1 ≤ n) :
    ∃ S : OrientedHomotopySphere.{u} n,
      Nonempty (S.space ≃ₘ⟮closedModel n, 𝓡 n⟯ HandleSphere (n + 1)) := by
  set j : Fin n := ⟨0, hn⟩ with hj
  let := orientedSphereCharts n j
  have := isManifold_orientedSphereCharts j
  have hpos : PositivelyOriented n (RoundSphere n) := fun e he e' he' z hz =>
    (transition_data j e he e' he' z hz).2
  obtain ⟨z, hz⟩ := exists_orientedIntegralFundamentalClass n (TopCat.of (RoundSphere n)) hpos
  set h : RoundSphere n ≃ₜ ULift.{u} (RoundSphere n) := Homeomorph.ulift.symm with hh
  let : ChartedSpace (Fin n → ℝ) (ULift.{u} (RoundSphere n)) :=
    { atlas := (fun c : OpenPartialHomeomorph (RoundSphere n) (Fin n → ℝ) =>
        h.symm.transOpenPartialHomeomorph c) '' atlas (Fin n → ℝ) (RoundSphere n)
      chartAt := fun y => h.symm.transOpenPartialHomeomorph (chartAt (Fin n → ℝ) y.down)
      mem_chart_source := fun y => mem_chart_source (Fin n → ℝ) y.down
      chart_mem_atlas := fun y => mem_image_of_mem _ (chart_mem_atlas (Fin n → ℝ) y.down) }
  have : HasGroupoid (ULift.{u} (RoundSphere n)) (contDiffGroupoid ∞ (closedModel n)) := ⟨by
    rintro _ _ ⟨c, hc, rfl⟩ ⟨c', hc', rfl⟩
    refine (contDiffGroupoid ∞ (closedModel n)).mem_of_eqOnSource
      (HasGroupoid.compatible hc hc') ⟨?_, fun x _ => ?_⟩
    · ext x
      simp [h]
    · simp [h]⟩
  have : IsManifold (closedModel n) ∞ (ULift.{u} (RoundSphere n)) := IsManifold.mk' _ _ _
  have hup : ContMDiff (closedModel n) (closedModel n) ∞ h := fun y => by
    refine contMDiffAt_iff.2 ⟨h.continuous.continuousAt, ?_⟩
    refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [extChartAt_target_mem_nhdsWithin (I := closedModel n) y] with w hw
      change chartAt (Fin n → ℝ) y ((chartAt (Fin n → ℝ) y).symm w) = w
      exact (chartAt (Fin n → ℝ) y).right_inv (by simpa using hw)
    · change chartAt (Fin n → ℝ) y ((chartAt (Fin n → ℝ) y).symm (chartAt (Fin n → ℝ) y y)) =
        chartAt (Fin n → ℝ) y y
      rw [(chartAt (Fin n → ℝ) y).left_inv (mem_chart_source _ y)]
  have hdown : ContMDiff (closedModel n) (closedModel n) ∞ h.symm := fun y => by
    refine contMDiffAt_iff.2 ⟨h.symm.continuous.continuousAt, ?_⟩
    refine contDiffWithinAt_id.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [extChartAt_target_mem_nhdsWithin (I := closedModel n) y] with w hw
      change chartAt (Fin n → ℝ) y.down ((chartAt (Fin n → ℝ) y.down).symm w) = w
      refine (chartAt (Fin n → ℝ) y.down).right_inv ?_
      simp only [extChartAt_target, modelWithCornersSelf_coe_symm, preimage_id_eq, id_eq,
        modelWithCornersSelf_coe, range_id, inter_univ] at hw
      exact hw
    · change chartAt (Fin n → ℝ) y.down ((chartAt (Fin n → ℝ) y.down).symm
        (chartAt (Fin n → ℝ) y.down y.down)) = chartAt (Fin n → ℝ) y.down y.down
      rw [(chartAt (Fin n → ℝ) y.down).left_inv (mem_chart_source _ y.down)]
  have htoRound : ContMDiff (closedModel n) (𝓡 n) ∞ (id : RoundSphere n → RoundSphere n) := by
    intro x
    have hsymm := contMDiff_northChart_symm j
    have key : ∀ c ∈ atlas (Fin n → ℝ) (RoundSphere n),
        ContMDiff (closedModel n) (𝓡 n) ∞ c.symm → x ∈ c.source →
        ContMDiffAt (closedModel n) (𝓡 n) ∞ (id : RoundSphere n → RoundSphere n) x := by
      intro c hc hcs hx
      have h₁ : ContMDiffAt (closedModel n) 𝓘(ℝ, Fin n → ℝ) ∞ c x :=
        (contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)).contMDiffAt
          (c.open_source.mem_nhds hx)
      refine (hcs.contMDiffAt.comp x h₁).congr_of_eventuallyEq ?_
      filter_upwards [c.open_source.mem_nhds hx] with y hy
      exact (c.left_inv hy).symm
    rcases chart_mem_atlas (Fin n → ℝ) x with h' | h'
    · exact key _ (Or.inl rfl) hsymm.1 (h' ▸ mem_chart_source (Fin n → ℝ) x)
    · exact key _ (Or.inr rfl) hsymm.2 (h' ▸ mem_chart_source (Fin n → ℝ) x)
  have hfromRound : ContMDiff (𝓡 n) (closedModel n) ∞ (id : RoundSphere n → RoundSphere n) := by
    intro x
    have hchart := contMDiffOn_northChart j
    have key : ∀ c ∈ atlas (Fin n → ℝ) (RoundSphere n),
        ContMDiffOn (𝓡 n) 𝓘(ℝ, Fin n → ℝ) ∞ c c.source → x ∈ c.source →
        ContMDiffAt (𝓡 n) (closedModel n) ∞ (id : RoundSphere n → RoundSphere n) x := by
      intro c hc hcs hx
      have h₁ : ContMDiffAt 𝓘(ℝ, Fin n → ℝ) (closedModel n) ∞ c.symm (c x) :=
        (contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas hc)).contMDiffAt
          (c.open_target.mem_nhds (c.map_source hx))
      refine (h₁.comp x (hcs.contMDiffAt (c.open_source.mem_nhds hx))).congr_of_eventuallyEq ?_
      filter_upwards [c.open_source.mem_nhds hx] with y hy
      exact (c.left_inv hy).symm
    rcases chart_mem_atlas (Fin n → ℝ) x with h' | h'
    · exact key _ (Or.inl rfl) hchart.1 (h' ▸ mem_chart_source (Fin n → ℝ) x)
    · exact key _ (Or.inr rfl) hchart.2 (h' ▸ mem_chart_source (Fin n → ℝ) x)
  set φ : ULift.{u} (RoundSphere n) ≃ₘ⟮closedModel n, 𝓡 n⟯ HandleSphere (n + 1) :=
    { toEquiv := Equiv.ulift
      contMDiff_toFun := htoRound.comp hdown
      contMDiff_invFun := hup.comp hfromRound } with hφ
  let S : OrientedHomotopySphere.{u} n :=
    { space := TopCat.of (ULift.{u} (RoundSphere n))
      hausdorff := inferInstanceAs (T2Space (ULift.{u} (RoundSphere n)))
      compact := inferInstanceAs (CompactSpace (ULift.{u} (RoundSphere n)))
      secondCountable := h.symm.secondCountableTopology
      charts := inferInstanceAs (ChartedSpace (Fin n → ℝ) (ULift.{u} (RoundSphere n)))
      fundamentalClass := integralHomologyCongr (X := TopCat.of (RoundSphere n))
        (Y := TopCat.of (ULift.{u} (RoundSphere n))) h n z
      localOrientation := fun y => by
        obtain ⟨e, he⟩ := hz y.down
        set l := localHomologyCongr (X := TopCat.of (RoundSphere n))
          (Y := TopCat.of (ULift.{u} (RoundSphere n))) h y.down y rfl n with hl
        refine ⟨l.symm.toIntLinearEquiv.trans e, ?_⟩
        rw [← localHomologyCongr_toLocal (X := TopCat.of (RoundSphere n))
          (Y := TopCat.of (ULift.{u} (RoundSphere n))) h y.down y rfl n z]
        change e (l.symm (l _)) = 1
        rw [l.symm_apply_apply]
        exact he
      smooth := this
      homotopyEquivSphere := ⟨(Homeomorph.ulift : ULift.{u} (RoundSphere n) ≃ₜ
        RoundSphere n).toHomotopyEquiv⟩ }
  exact ⟨S, ⟨φ⟩⟩

end Novikov.HomotopySphere
