module

public import Novikov.TopologicalBordism.TautologicalBundle
public import Novikov.TopologicalBordism.Classifying.Oriented

@[expose] public section

noncomputable section

open Set Topology Matrix Function
open scoped unitInterval

namespace Novikov

variable {q e p : ℕ}

theorem germDegree_specialOrthogonal {k : ℕ} (g : Matrix (Fin k) (Fin k) ℝ)
    (hg : g ∈ specialOrthogonalGroup (Fin k) ℝ) : germDegree (fun v : Fin k → ℝ => g *ᵥ v) = 1 := by
  have := Serre.pathConnectedSpace_specialOrthogonal k
  let γ := PathConnectedSpace.somePath (1 : Serre.SO k) ⟨g, hg⟩
  have h := germDegree_eq_of_homotopy (n := k) one_pos
    (fun z : I × (Fin k → ℝ) => (γ z.1).1 *ᵥ z.2)
    (Continuous.matrix_mulVec (continuous_subtype_val.comp (γ.continuous.comp continuous_fst))
      continuous_snd).continuousOn
    (fun t v _ w _ e => by
      have h0 : (γ t).1ᵀ * (γ t).1 = 1 := (mem_orthogonalGroup_iff' (Fin k) ℝ).mp
        (mem_specialOrthogonalGroup_iff.mp (γ t).2).1
      have e' := congrArg (fun u => (γ t).1ᵀ *ᵥ u) e
      change (γ t).1ᵀ *ᵥ ((γ t).1 *ᵥ v) = (γ t).1ᵀ *ᵥ ((γ t).1 *ᵥ w) at e'
      rwa [mulVec_mulVec, mulVec_mulVec, h0, one_mulVec, one_mulVec] at e')
    (fun t => mulVec_zero _)
  have h1 : (fun v : Fin k → ℝ => (γ 1).1 *ᵥ v) = fun v => g *ᵥ v := by
    rw [γ.target]
  have h0 : (fun v : Fin k → ℝ => (γ 0).1 *ᵥ v) = id := by
    rw [γ.source]
    exact funext fun v => one_mulVec v
  rw [h0, h1, germDegree_id] at h
  exact h.symm

def tautologicalMicrobundle (hq : q = e + p) :
    TopologicalMicrobundle (OrientedPlane q e) (TautologicalTotal q e) (Fin e → ℝ) where
  sectionMap := ⟨fun P => ⟨(P, 0), map_zero _⟩,
    (continuous_id.prodMk continuous_const).subtype_mk _⟩
  projection := ⟨fun z => z.1.1, continuous_fst.comp continuous_subtype_val⟩
  projection_section _ := rfl
  localCoordinates P := by
    have h : P ∈ planeDomain P.out := by
      have h := mem_planeDomain_self P.out
      rwa [P.out_eq] at h
    refine ⟨tautologicalChart hq P.out, h, fun _ _ => rfl, fun Q _ => Prod.ext rfl ?_⟩
    exact tautologicalVector_zero _

theorem tautologicalChart_section (hq : q = e + p) (A : Frame q e) (P : OrientedPlane q e) :
    tautologicalChart hq A ((tautologicalMicrobundle hq).sectionMap P) = (P, 0) :=
  Prod.ext rfl (tautologicalVector_zero _)

def tautologicalNeighborhood (hq : q = e + p) :
    (tautologicalMicrobundle (e := e) hq).EuclideanBundleNeighborhood where
  total := univ
  isOpen_total := isOpen_univ
  section_mem _ := mem_univ _
  locallyTrivial P := by
    have h : P ∈ planeDomain P.out := by
      have h := mem_planeDomain_self P.out
      rwa [P.out_eq] at h
    refine ⟨planeDomain P.out, (tautologicalChart hq P.out).symm, h, isOpen_planeDomain _, rfl,
      ?_, fun z hz => ?_, fun y hy => ?_⟩
    · rw [univ_inter]
      rfl
    · exact tautologicalBackward_fst hq P.out z hz.1
    · have h1 := tautologicalBackward_forward hq P.out
        ((tautologicalMicrobundle hq).sectionMap y) hy
      have h2 : tautologicalForward hq P.out ((tautologicalMicrobundle hq).sectionMap y) =
          (y, 0) := tautologicalChart_section hq P.out y
      rw [h2] at h1
      exact h1

theorem germDegree_frameChange {A B : Frame q e} (h : A ≈ B) :
    germDegree (fun v : Fin e → ℝ => tautologicalVector B (frameMap A.1 (WithLp.toLp 2 v))) =
      1 := by
  obtain ⟨g, hg, h⟩ := h
  have hg' : gᵀ ∈ specialOrthogonalGroup (Fin e) ℝ := by
    have hg0 := mem_specialOrthogonalGroup_iff.mp hg
    refine mem_specialOrthogonalGroup_iff.mpr ⟨?_, (det_transpose g).trans hg0.2⟩
    rw [mem_orthogonalGroup_iff, transpose_transpose]
    exact (mem_orthogonalGroup_iff' (Fin e) ℝ).mp hg0.1
  have e1 : (fun v : Fin e → ℝ => tautologicalVector B (frameMap A.1 (WithLp.toLp 2 v))) =
      fun v => gᵀ *ᵥ v := by
    funext v
    have h2 : (frameMap B.1ᵀ).comp (frameMap A.1) = frameMap gᵀ := by
      rw [← frameMap_mul, h, transpose_mul, Matrix.mul_assoc, A.2, Matrix.mul_one]
    have h3 := congrArg WithLp.ofLp (DFunLike.congr_fun h2 (WithLp.toLp 2 v))
    have h4 : tautologicalVector B (frameMap A.1 (WithLp.toLp 2 v)) =
        WithLp.ofLp (frameMap B.1ᵀ (frameMap A.1 (WithLp.toLp 2 v))) := by
      unfold tautologicalVector
      rfl
    exact h4.trans h3
  rw [e1]
  exact germDegree_specialOrthogonal _ hg'

def tautologicalOrientation (hq : q = e + p) :
    MicrobundleOrientation (tautologicalMicrobundle (e := e) hq) where
  Index := Frame q e
  chart := tautologicalChart hq
  projection _ _ _ := rfl
  zero A P _ := tautologicalChart_section hq A P
  cover P := ⟨P.out, by
    have h := mem_planeDomain_self P.out
    rwa [P.out_eq] at h⟩
  compatible A B P hA hB := by
    have h : planeSection hq A P ≈ planeSection hq B P :=
      Quotient.exact ((mk_planeSection hq A hA).trans (mk_planeSection hq B hB).symm)
    have e1 : (fun v => (tautologicalChart hq B ((tautologicalChart hq A).symm (P, v))).2) =
        fun v => tautologicalVector (planeSection hq B P)
          (frameMap (planeSection hq A P).1 (WithLp.toLp 2 v)) := by
      funext v
      change tautologicalVector
        (planeSection hq B (tautologicalBackward hq A (P, v)).1.1)
        (tautologicalBackward hq A (P, v)).1.2 = _
      rw [tautologicalBackward_fst hq A (P, v) hA]
      unfold tautologicalBackward
      rw [tautologicalPoint_snd]
    rw [e1]
    exact germDegree_frameChange h

end Novikov
