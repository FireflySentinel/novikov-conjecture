module

public import Novikov.TopologicalBordism.PlaneBundle
public import Novikov.TopologicalPontryagin

@[expose] public section

noncomputable section

open Set Topology Matrix Function

namespace Novikov

variable {q e p : ℕ}

abbrev TautologicalTotal (q e : ℕ) :=
  {z : OrientedPlane q e × EuclideanSpace ℝ (Fin q) // z.1.projection z.2 = z.2}

theorem projection_mk_frameMap (A : Frame q e) (w : EuclideanSpace ℝ (Fin e)) :
    OrientedPlane.projection (Quotient.mk (frameSetoid q e) A) (frameMap A.1 w) =
      frameMap A.1 w :=
  frameProjection_frameMap A.2 w

def tautologicalPoint (A : Frame q e) (w : Fin e → ℝ) : TautologicalTotal q e :=
  ⟨(Quotient.mk (frameSetoid q e) A, frameMap A.1 (WithLp.toLp 2 w)),
    projection_mk_frameMap A _⟩

def tautologicalVector (A : Frame q e) (v : EuclideanSpace ℝ (Fin q)) : Fin e → ℝ :=
  WithLp.ofLp (frameMap A.1ᵀ v)

theorem tautologicalPoint_fst (A : Frame q e) (w : Fin e → ℝ) :
    (tautologicalPoint A w).1.1 = Quotient.mk (frameSetoid q e) A := rfl

theorem tautologicalPoint_snd (A : Frame q e) (w : Fin e → ℝ) :
    (tautologicalPoint A w).1.2 = frameMap A.1 (WithLp.toLp 2 w) := rfl

theorem tautologicalVector_frameMap (A : Frame q e) (w : Fin e → ℝ) :
    tautologicalVector A (frameMap A.1 (WithLp.toLp 2 w)) = w := by
  have h : (frameMap A.1ᵀ).comp (frameMap A.1) = ContinuousLinearMap.id ℝ _ := by
    rw [← frameMap_mul, A.2, frameMap_one]
  unfold tautologicalVector
  exact congrArg WithLp.ofLp (DFunLike.congr_fun h (WithLp.toLp 2 w))

theorem tautologicalVector_zero (A : Frame q e) : tautologicalVector A 0 = 0 := by
  unfold tautologicalVector
  rw [map_zero, WithLp.ofLp_zero]

theorem tautologicalPoint_vector (A : Frame q e) (z : TautologicalTotal q e)
    (h : Quotient.mk (frameSetoid q e) A = z.1.1) :
    tautologicalPoint A (tautologicalVector A z.1.2) = z := by
  have h2 : frameProjection A.1 z.1.2 = z.1.2 := by
    have h2 := z.2
    rw [← h] at h2
    exact h2
  refine Subtype.ext (Prod.ext h ?_)
  rw [tautologicalPoint_snd]
  unfold tautologicalVector
  rw [WithLp.toLp_ofLp]
  exact h2

theorem continuous_tautologicalPoint :
    Continuous fun z : Frame q e × (Fin e → ℝ) => tautologicalPoint z.1 z.2 := by
  refine Continuous.subtype_mk (Continuous.prodMk (continuous_quotient_mk'.comp continuous_fst)
    ?_) _
  exact (continuous_frameMap.comp (continuous_subtype_val.comp continuous_fst)).clm_apply
    ((PiLp.continuous_toLp 2 _).comp continuous_snd)

theorem continuous_tautologicalVector :
    Continuous fun z : Frame q e × EuclideanSpace ℝ (Fin q) => tautologicalVector z.1 z.2 :=
  (PiLp.continuous_ofLp 2 _).comp ((continuous_frameMap.comp
    (continuous_subtype_val.comp continuous_fst).matrix_transpose).clm_apply continuous_snd)

attribute [irreducible] tautologicalPoint tautologicalVector

def tautologicalForward (hq : q = e + p) (A : Frame q e) (z : TautologicalTotal q e) :
    OrientedPlane q e × (Fin e → ℝ) :=
  (z.1.1, tautologicalVector (planeSection hq A z.1.1) z.1.2)

def tautologicalBackward (hq : q = e + p) (A : Frame q e) (y : OrientedPlane q e × (Fin e → ℝ)) :
    TautologicalTotal q e :=
  tautologicalPoint (planeSection hq A y.1) y.2

theorem tautologicalBackward_fst (hq : q = e + p) (A : Frame q e)
    (y : OrientedPlane q e × (Fin e → ℝ)) (hy : y.1 ∈ planeDomain A) :
    (tautologicalBackward hq A y).1.1 = y.1 :=
  (tautologicalPoint_fst _ _).trans (mk_planeSection hq A hy)

theorem tautologicalBackward_forward (hq : q = e + p) (A : Frame q e) (z : TautologicalTotal q e)
    (hz : z.1.1 ∈ planeDomain A) :
    tautologicalBackward hq A (tautologicalForward hq A z) = z :=
  tautologicalPoint_vector _ z (mk_planeSection hq A hz)

theorem tautologicalForward_backward (hq : q = e + p) (A : Frame q e)
    (y : OrientedPlane q e × (Fin e → ℝ)) (hy : y.1 ∈ planeDomain A) :
    tautologicalForward hq A (tautologicalBackward hq A y) = y := by
  have h1 := tautologicalBackward_fst hq A y hy
  refine Prod.ext h1 ?_
  change tautologicalVector (planeSection hq A (tautologicalBackward hq A y).1.1)
    (tautologicalBackward hq A y).1.2 = y.2
  rw [h1]
  unfold tautologicalBackward
  rw [tautologicalPoint_snd, tautologicalVector_frameMap]

theorem continuousOn_tautologicalForward (hq : q = e + p) (A : Frame q e) :
    ContinuousOn (tautologicalForward hq A) ((fun z => z.1.1) ⁻¹' planeDomain A) := by
  have h1 : Continuous fun z : TautologicalTotal q e => z.1.1 :=
    continuous_fst.comp continuous_subtype_val
  have h2 : Continuous fun z : TautologicalTotal q e => z.1.2 :=
    continuous_snd.comp continuous_subtype_val
  have h3 : ContinuousOn (fun z : TautologicalTotal q e => (planeSection hq A z.1.1, z.1.2))
      ((fun z => z.1.1) ⁻¹' planeDomain A) :=
    ((continuousOn_planeSection hq A).comp h1.continuousOn fun _ h => h).prodMk h2.continuousOn
  exact h1.continuousOn.prodMk (continuous_tautologicalVector.comp_continuousOn h3)

theorem continuousOn_tautologicalBackward (hq : q = e + p) (A : Frame q e) :
    ContinuousOn (tautologicalBackward hq A) (planeDomain A ×ˢ univ) := by
  have h3 : ContinuousOn (fun y : OrientedPlane q e × (Fin e → ℝ) =>
      (planeSection hq A y.1, y.2)) (planeDomain A ×ˢ univ) :=
    ((continuousOn_planeSection hq A).comp continuousOn_fst fun _ h => h.1).prodMk continuousOn_snd
  exact continuous_tautologicalPoint.comp_continuousOn h3

def tautologicalChart (hq : q = e + p) (A : Frame q e) :
    OpenPartialHomeomorph (TautologicalTotal q e) (OrientedPlane q e × (Fin e → ℝ)) where
  toFun := tautologicalForward hq A
  invFun := tautologicalBackward hq A
  source := (fun z => z.1.1) ⁻¹' planeDomain A
  target := planeDomain A ×ˢ univ
  map_source' _ hz := ⟨hz, mem_univ _⟩
  map_target' y hy := by
    rw [mem_preimage, tautologicalBackward_fst hq A y hy.1]
    exact hy.1
  left_inv' z hz := tautologicalBackward_forward hq A z hz
  right_inv' y hy := tautologicalForward_backward hq A y hy.1
  open_source := (isOpen_planeDomain A).preimage (continuous_fst.comp continuous_subtype_val)
  open_target := (isOpen_planeDomain A).prod isOpen_univ
  continuousOn_toFun := continuousOn_tautologicalForward hq A
  continuousOn_invFun := continuousOn_tautologicalBackward hq A

end Novikov
