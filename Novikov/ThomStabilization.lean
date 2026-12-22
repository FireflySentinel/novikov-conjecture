module

public import Novikov.ThomIsomorphism
public import Novikov.GaussMapStabilization

@[expose] public section

noncomputable section

open Set Function Matrix
open OAI.Topology.SingularHomology

namespace Novikov

variable {q k : ℕ}

def stabilizationFrame (q : ℕ) : Frame (q+1) q :=
  ⟨(fromRows (1 : Matrix (Fin q) (Fin q) ℝ) (0 : Matrix (Fin 1) (Fin q) ℝ)).submatrix
    finSumFinEquiv.symm id, by
    rw [transpose_submatrix, submatrix_mul_equiv, transpose_fromRows, fromCols_mul_fromRows,
      transpose_one, transpose_zero, Matrix.one_mul, Matrix.zero_mul, add_zero, submatrix_id_id]⟩

theorem stabilizationFrame_mul (A : Matrix (Fin q) (Fin k) ℝ) :
    (stabilizationFrame q).1 * A =
      (fromRows A (0 : Matrix (Fin 1) (Fin k) ℝ)).submatrix finSumFinEquiv.symm id := by
  have h : fromRows A (0 : Matrix (Fin 1) (Fin k) ℝ) =
      fromRows (1 : Matrix (Fin q) (Fin q) ℝ) (0 : Matrix (Fin 1) (Fin q) ℝ) * A := by
    rw [fromRows_mul, Matrix.one_mul, Matrix.zero_mul]
  rw [h]
  rfl

def stableVector (q : ℕ) : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin (q+1)) :=
  frameMap (stabilizationFrame q).1

theorem norm_stableVector (v : EuclideanSpace ℝ (Fin q)) : ‖stableVector q v‖ = ‖v‖ :=
  norm_frameMap (stabilizationFrame q).2 v

theorem stableVector_adjoint (v : EuclideanSpace ℝ (Fin q)) :
    frameMap (stabilizationFrame q).1.transpose (stableVector q v) = v := by
  refine (DFunLike.congr_fun (frameMap_mul (stabilizationFrame q).1.transpose
    (stabilizationFrame q).1) v).symm.trans ?_
  rw [(stabilizationFrame q).2, frameMap_one]
  rfl

theorem planeInclusionFrame_val (A : Frame q k) :
    (planeInclusionFrame A).1 = (stabilizationFrame q).1 * A.1 :=
  (stabilizationFrame_mul A.1).symm

theorem planeInclusion_projection (P : OrientedPlane q k) (v : EuclideanSpace ℝ (Fin q)) :
    (planeInclusion P).projection (stableVector q v) = stableVector q (P.projection v) := by
  induction P using Quotient.inductionOn with
  | h A =>
    change frameMap (planeInclusionFrame A).1
        (frameMap (planeInclusionFrame A).1.transpose (stableVector q v)) =
      stableVector q (frameMap A.1 (frameMap A.1.transpose v))
    rw [planeInclusionFrame_val, transpose_mul, frameMap_mul, frameMap_mul]
    change stableVector q (frameMap A.1 (frameMap A.1.transpose
      (frameMap (stabilizationFrame q).1.transpose (stableVector q v)))) = _
    rw [stableVector_adjoint]

def diskStabilize {B : Type} [TopologicalSpace B] (τ : C(B, OrientedPlane q k)) :
    C(PlaneDisk τ, PlaneDisk (planeInclusion.comp τ)) :=
  ⟨fun p => ⟨(p.1.1, stableVector q p.1.2), by
      change (planeInclusion (τ p.1.1)).projection (stableVector q p.1.2) =
        stableVector q p.1.2
      rw [planeInclusion_projection, p.2.1], by
      change ‖stableVector q p.1.2‖ < 1
      rw [norm_stableVector]
      exact p.2.2⟩,
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((stableVector q).continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩

theorem diskStabilize_punctured {B : Type} [TopologicalSpace B] (τ : C(B, OrientedPlane q k)) :
    MapsTo (diskStabilize τ) (PlaneDisk.punctured τ)
      (PlaneDisk.punctured (planeInclusion.comp τ)) := by
  intro p hp
  change stableVector q p.1.2 ≠ 0
  rw [ne_eq, ← norm_eq_zero, norm_stableVector, norm_eq_zero]
  exact hp

theorem push_diskStabilize_supported {B : Type} [TopologicalSpace B]
    (τ : C(B, OrientedPlane q k)) {m : ℕ} {c : Chains ℚ (PlaneDisk τ) m}
    (hc : c ∈ Chains.supportedIn ℚ (PlaneDisk.punctured τ) m) :
    Chains.push ℚ (diskStabilize τ) m c ∈
      Chains.supportedIn ℚ (PlaneDisk.punctured (planeInclusion.comp τ)) m :=
  Chains.push_supportedIn ℚ (diskStabilize τ) (diskStabilize_punctured τ) _ hc

namespace FiberClass

variable {r : ℕ} (F : FiberClass r)

def shiftedThom {B : Type} [TopologicalSpace B] (P : C(B, OrientedPlane q (r+2))) (n : ℕ) :
    Chains ℚ B n →ₗ[ℚ] Chains ℚ (PlaneDisk (planeInclusion.comp P)) (r+2+n) :=
  (Chains.push ℚ (diskStabilize P) (r+2+n)).comp (F.thom P n)

def modelTransfer {n m : ℕ}
    (K : ∀ τ : C(Simplex n, OrientedPlane q (r+2)),
      Chains ℚ (PlaneDisk (planeInclusion.comp τ)) m)
    {B : Type} [TopologicalSpace B] (P : C(B, OrientedPlane q (r+2))) :
    Chains ℚ B n →ₗ[ℚ] Chains ℚ (PlaneDisk (planeInclusion.comp P)) m :=
  Chains.linearExtend fun ρ =>
    Chains.push ℚ (PlaneDisk.lift (planeInclusion.comp P) ρ) m (K (P.comp ρ))

theorem modelTransfer_push {n m : ℕ}
    (K : ∀ τ : C(Simplex n, OrientedPlane q (r+2)),
      Chains ℚ (PlaneDisk (planeInclusion.comp τ)) m)
    {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
    (P : C(B, OrientedPlane q (r+2))) (g : C(B', B)) (c : Chains ℚ B' n) :
    modelTransfer K P (Chains.push ℚ g n c) =
      Chains.push ℚ (PlaneDisk.lift (planeInclusion.comp P) g) m
        (modelTransfer K (P.comp g) c) := by
  refine DFunLike.congr_fun (show (modelTransfer K P).comp (Chains.push ℚ g n) =
    (Chains.push ℚ (PlaneDisk.lift (planeInclusion.comp P) g) m).comp
      (modelTransfer K (P.comp g)) from Chains.hom_ext fun ρ => ?_) c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, Chains.push_generator, modelTransfer,
    modelTransfer, Chains.linearExtend_generator, Chains.linearExtend_generator,
    OAI.Topology.SingularHomology.push_comp]
  rfl

theorem modelTransfer_id {n m : ℕ}
    (K : ∀ τ : C(Simplex n, OrientedPlane q (r+2)),
      Chains ℚ (PlaneDisk (planeInclusion.comp τ)) m)
    (τ : C(Simplex n, OrientedPlane q (r+2))) :
    modelTransfer K τ (Chains.generator (ContinuousMap.id _)) = K τ := by
  rw [modelTransfer, Chains.linearExtend_generator]
  exact OAI.Topology.SingularHomology.push_id ..

theorem shiftedThom_push {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
    (P : C(B, OrientedPlane q (r+2))) (g : C(B', B)) (n : ℕ) (c : Chains ℚ B' n) :
    F.shiftedThom P n (Chains.push ℚ g n c) =
      Chains.push ℚ (PlaneDisk.lift (planeInclusion.comp P) g) (r+2+n)
        (F.shiftedThom (P.comp g) n c) := by
  change Chains.push ℚ (diskStabilize P) (r+2+n) (F.thom P n (Chains.push ℚ g n c)) =
    Chains.push ℚ (PlaneDisk.lift (planeInclusion.comp P) g) (r+2+n)
      (Chains.push ℚ (diskStabilize (P.comp g)) (r+2+n) (F.thom (P.comp g) n c))
  rw [F.thom_push]
  refine (OAI.Topology.SingularHomology.push_comp ..).trans
    (Eq.trans ?_ (OAI.Topology.SingularHomology.push_comp ..).symm)
  rfl

theorem stabilizedThom_push {B B' : Type} [TopologicalSpace B] [TopologicalSpace B']
    (P : C(B, OrientedPlane q (r+2))) (g : C(B', B)) (n : ℕ) (c : Chains ℚ B' n) :
    F.thom (planeInclusion.comp P) n (Chains.push ℚ g n c) =
      Chains.push ℚ (PlaneDisk.lift (planeInclusion.comp P) g) (r+2+n)
        (F.thom (planeInclusion.comp (P.comp g)) n c) :=
  F.thom_push (planeInclusion.comp P) g n c

theorem shiftedThom_boundary_mem {B : Type} [TopologicalSpace B]
    (P : C(B, OrientedPlane q (r+2))) (n : ℕ) (c : Chains ℚ B (n+1)) :
    (Chains.boundary ℚ (r+2+n) (F.shiftedThom P (n+1) c) -
        F.shiftedThom P n (Chains.boundary ℚ n c)) -
      (Chains.boundary ℚ (r+2+n) (F.thom (planeInclusion.comp P) (n+1) c) -
        F.thom (planeInclusion.comp P) n (Chains.boundary ℚ n c)) ∈
      Chains.supportedIn ℚ (PlaneDisk.punctured (planeInclusion.comp P)) (r+2+n) := by
  refine sub_mem ?_ (F.thom_boundary (planeInclusion.comp P) n c)
  have e : Chains.boundary ℚ (r+2+n) (F.shiftedThom P (n+1) c) -
        F.shiftedThom P n (Chains.boundary ℚ n c) =
      Chains.push ℚ (diskStabilize P) (r+2+n)
        (Chains.boundary ℚ (r+2+n) (F.thom P (n+1) c) -
          F.thom P n (Chains.boundary ℚ n c)) := by
    rw [map_sub, Chains.push_boundary]
    rfl
  rw [e]
  exact push_diskStabilize_supported P (F.thom_boundary P n c)

theorem exists_shift_base (τ : C(Simplex 0, OrientedPlane q (r+2))) :
    ∃ K : Chains ℚ (PlaneDisk (planeInclusion.comp τ)) (r+2+0+1),
      F.shiftedThom τ 0 (Chains.generator (ContinuousMap.id _)) -
        F.thom (planeInclusion.comp τ) 0 (Chains.generator (ContinuousMap.id _)) -
        Chains.boundary ℚ (r+2) K ∈
          Chains.supportedIn ℚ (PlaneDisk.punctured (planeInclusion.comp τ)) (r+2) := by
  have hk : 0 < r+2 := by omega
  let T := PlaneDisk.trivialization τ hk
  let T' := PlaneDisk.trivialization (planeInclusion.comp τ) hk
  let g : C(UnitDisk (r+2), PlaneDisk τ) :=
    T.map.comp (ContinuousMap.prodMk (.const _ (vertex 0)) (.id _))
  let g' : C(UnitDisk (r+2), PlaneDisk (planeInclusion.comp τ)) :=
    T'.map.comp (ContinuousMap.prodMk (.const _ (vertex 0)) (.id _))
  let jg := (diskStabilize τ).comp g
  have hfib : F.fiber q 0 τ = Chains.push ℚ g (r+2) F.cycle := rationalChains_push g _ F.chain
  have hfib' : F.fiber (q+1) 0 (planeInclusion.comp τ) = Chains.push ℚ g' (r+2) F.cycle :=
    rationalChains_push g' _ F.chain
  have h1 : F.shiftedThom τ 0 (Chains.generator (ContinuousMap.id _)) =
      Chains.push ℚ jg (r+2) F.cycle := by
    change Chains.push ℚ (diskStabilize τ) (r+2) (transferAt 0 (F.fiber q 0) τ
      (Chains.generator (ContinuousMap.id _))) = _
    rw [transferAt_generator]
    change Chains.push ℚ (diskStabilize τ) (r+2)
      (Chains.push ℚ (PlaneDisk.lift τ (ContinuousMap.id _)) (r+2) (F.fiber q 0 τ)) = _
    refine (congrArg _ (OAI.Topology.SingularHomology.push_id ..)).trans ?_
    rw [hfib]
    exact OAI.Topology.SingularHomology.push_comp ..
  have h2 : F.thom (planeInclusion.comp τ) 0 (Chains.generator (ContinuousMap.id _)) =
      Chains.push ℚ g' (r+2) F.cycle := by
    change transferAt 0 (F.fiber (q+1) 0) (planeInclusion.comp τ)
      (Chains.generator (ContinuousMap.id _)) = _
    rw [transferAt_generator]
    change Chains.push ℚ (PlaneDisk.lift (planeInclusion.comp τ) (ContinuousMap.id _)) (r+2)
      (F.fiber (q+1) 0 (planeInclusion.comp τ)) = _
    exact (OAI.Topology.SingularHomology.push_id ..).trans hfib'
  have hinj : Injective ((stableVector q).comp (T.frame (vertex 0))) := fun a b h => by
    refine T.injective (vertex 0) ?_
    have h' := congrArg (frameMap (stabilizationFrame q).1.transpose) h
    rwa [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, stableVector_adjoint,
      stableVector_adjoint] at h'
  let p : PlaneDisk.frames (planeInclusion.comp τ) :=
    ⟨(vertex 0, (stableVector q).comp (T.frame (vertex 0))), hinj, fun c => by
      change (planeInclusion (τ (vertex 0))).projection (stableVector q (T.frame (vertex 0) c)) =
        stableVector q (T.frame (vertex 0) c)
      rw [planeInclusion_projection, T.mem]⟩
  have hpos (A' : Frame (q+1) (r+2))
      (hA' : Quotient.mk (frameSetoid (q+1) (r+2)) A' = (planeInclusion.comp τ) (vertex 0)) :
      0 < frameOrientationSign A'.1 p.1.2 := by
    obtain ⟨A, hA⟩ := Quotient.exists_rep (τ (vertex 0))
    have e : Quotient.mk (frameSetoid (q+1) (r+2)) (planeInclusionFrame A) =
        Quotient.mk (frameSetoid (q+1) (r+2)) A' := by
      rw [hA']
      change planeInclusion (Quotient.mk _ A) = planeInclusion (τ (vertex 0))
      rw [hA]
    obtain ⟨h, hh, he⟩ := Quotient.exact e
    rw [he, frameOrientationSign_mul _ hh]
    have e'' : (frameMap (planeInclusionFrame A).1.transpose).comp p.1.2 =
        (frameMap A.1.transpose).comp (T.frame (vertex 0)) := by
      refine ContinuousLinearMap.ext fun c => ?_
      change frameMap (planeInclusionFrame A).1.transpose
        (stableVector q (T.frame (vertex 0) c)) = frameMap A.1.transpose (T.frame (vertex 0) c)
      rw [planeInclusionFrame_val, transpose_mul, frameMap_mul, ContinuousLinearMap.comp_apply,
        stableVector_adjoint]
    have e' : frameOrientationSign (planeInclusionFrame A).1 p.1.2 =
        frameOrientationSign A.1 (T.frame (vertex 0)) :=
      congrArg (fun M : EuclideanSpace ℝ (Fin (r+2)) →L[ℝ] EuclideanSpace ℝ (Fin (r+2)) =>
        M.det) e''
    rw [e']
    exact T.positive (vertex 0) A hA
  let φ : C(UnitDisk.punctured (r+2), PlaneDisk.punctured (planeInclusion.comp τ)) :=
    PlaneDisk.frameSlice p
  let ψ : C(UnitDisk.punctured (r+2), PlaneDisk.punctured (planeInclusion.comp τ)) :=
    PlaneDisk.frameSlice (T'.point (vertex 0))
  have hφ : jg.comp (Chains.inclusion (UnitDisk.punctured (r+2))) =
      (Chains.inclusion (PlaneDisk.punctured (planeInclusion.comp τ))).comp φ := by
    refine ContinuousMap.ext fun c => Subtype.ext (Prod.ext rfl ?_)
    change stableVector q (frameRadial (T.frame (vertex 0)) c.1.1) =
      frameRadial ((stableVector q).comp (T.frame (vertex 0))) c.1.1
    unfold frameRadial
    rw [map_smul, ContinuousLinearMap.comp_apply, norm_stableVector]
  have hψ : g'.comp (Chains.inclusion (UnitDisk.punctured (r+2))) =
      (Chains.inclusion (PlaneDisk.punctured (planeInclusion.comp τ))).comp ψ := rfl
  have h01 : φ.Homotopic ψ :=
    (PlaneDisk.homotopic_frameSlice
      (T'.joined_positive (vertex 0) p rfl hpos)).symm
  obtain ⟨β, hβ⟩ := exists_punctured_lift _ _ F.cycle_boundary_mem
  have hβ0 : Chains.boundary ℚ r β = 0 := by
    refine Chains.injective_push ℚ (Chains.inclusion (UnitDisk.punctured (r+2)))
      Subtype.val_injective r ?_
    rw [map_zero, Chains.push_boundary, hβ, boundary_square]
  obtain ⟨η, hη⟩ := exists_boundary_of_homotopic h01 β hβ0
  let ι' := Chains.inclusion (PlaneDisk.punctured (planeInclusion.comp τ))
  let c : Chains ℚ (PlaneDisk (planeInclusion.comp τ)) (r+2) :=
    Chains.push ℚ jg (r+2) F.cycle - Chains.push ℚ g' (r+2) F.cycle -
      Chains.push ℚ ι' (r+2) η
  have hc : Chains.boundary ℚ (r+1) c = 0 := by
    have e1 : Chains.boundary ℚ (r+1) (Chains.push ℚ jg (r+2) F.cycle) =
        Chains.push ℚ ι' (r+1) (Chains.push ℚ φ (r+1) β) := by
      rw [← Chains.push_boundary, ← hβ, OAI.Topology.SingularHomology.push_comp, hφ,
        ← OAI.Topology.SingularHomology.push_comp]
    have e2 : Chains.boundary ℚ (r+1) (Chains.push ℚ g' (r+2) F.cycle) =
        Chains.push ℚ ι' (r+1) (Chains.push ℚ ψ (r+1) β) := by
      rw [← Chains.push_boundary, ← hβ, OAI.Topology.SingularHomology.push_comp, hψ,
        ← OAI.Topology.SingularHomology.push_comp]
    have e3 : Chains.boundary ℚ (r+1) (Chains.push ℚ ι' (r+2) η) =
        Chains.push ℚ ι' (r+1) (Chains.push ℚ φ (r+1) β) -
          Chains.push ℚ ι' (r+1) (Chains.push ℚ ψ (r+1) β) := by
      rw [← Chains.push_boundary, hη, map_sub]
    change Chains.boundary ℚ (r+1) (Chains.push ℚ jg (r+2) F.cycle -
      Chains.push ℚ g' (r+2) F.cycle - Chains.push ℚ ι' (r+2) η) = 0
    rw [map_sub, map_sub, e1, e2, e3, sub_self]
  have : ContractibleSpace (PlaneDisk (planeInclusion.comp τ)) :=
    PlaneDisk.contractible hk
  have := Chains.subsingleton_of_contractible ℚ
    (X := PlaneDisk (planeInclusion.comp τ)) (r+1)
  obtain ⟨K, hK⟩ := exists_boundary_of_subsingleton (R := ℚ)
    (X := PlaneDisk (planeInclusion.comp τ)) (n := r+1) this c hc
  refine ⟨K, ?_⟩
  have hfinal : F.shiftedThom τ 0 (Chains.generator (ContinuousMap.id _)) -
      F.thom (planeInclusion.comp τ) 0 (Chains.generator (ContinuousMap.id _)) -
      Chains.boundary ℚ (r+2) K = Chains.push ℚ ι' (r+2) η := by
    rw [h1, h2]
    change _ - _ - Chains.boundary ℚ (r+2) K = _
    rw [show Chains.boundary ℚ (r+2) K = c from hK]
    exact sub_sub_cancel _ _
  rw [hfinal]
  exact Chains.push_supportedIn ℚ ι' (A := univ)
    (U := PlaneDisk.punctured (planeInclusion.comp τ)) (fun x _ => x.2) _
    (show η ∈ Chains.supportedIn ℚ univ (r+2) from
      (Chains.supported_le (R := ℚ) (S := Set.univ)
        (M := Chains.supportedIn ℚ univ (r+2)) fun _ _ =>
          Chains.generator_mem_supported fun _ => mem_univ _)
        (show η ∈ Chains.supported ℚ (univ : Set (SingularSimplex
          (PlaneDisk.punctured (planeInclusion.comp τ)) (r+2))) by
          rw [show Chains.supported ℚ (univ : Set (SingularSimplex
            (PlaneDisk.punctured (planeInclusion.comp τ)) (r+2))) = ⊤ from Finsupp.supported_univ ..]
          exact Submodule.mem_top))

def ShiftData (n : ℕ)
    (K : ∀ τ : C(Simplex n, OrientedPlane q (r+2)),
      Chains ℚ (PlaneDisk (planeInclusion.comp τ)) (r+2+n+1))
    (K' : ∀ τ : C(Simplex (n+1), OrientedPlane q (r+2)),
      Chains ℚ (PlaneDisk (planeInclusion.comp τ)) (r+2+n+2)) : Prop :=
  ∀ {B : Type} [TopologicalSpace B] (P : C(B, OrientedPlane q (r+2))) (c : Chains ℚ B (n+1)),
    F.shiftedThom P (n+1) c - F.thom (planeInclusion.comp P) (n+1) c -
      Chains.boundary ℚ (r+2+n+1) (modelTransfer K' P c) -
      modelTransfer K P (Chains.boundary ℚ n c) ∈
        Chains.supportedIn ℚ (PlaneDisk.punctured (planeInclusion.comp P)) (r+2+n+1)

theorem exists_shift_step (n : ℕ)
    (K : ∀ τ : C(Simplex n, OrientedPlane q (r+2)),
      Chains ℚ (PlaneDisk (planeInclusion.comp τ)) (r+2+n+1))
    (hK : ∀ τ : C(Simplex (n+1), OrientedPlane q (r+2)),
      Chains.boundary ℚ (r+2+n)
        (F.shiftedThom τ (n+1) (Chains.generator (ContinuousMap.id _)) -
          F.thom (planeInclusion.comp τ) (n+1) (Chains.generator (ContinuousMap.id _)) -
          modelTransfer K τ (Chains.boundary ℚ n (Chains.generator (ContinuousMap.id _)))) ∈
        Chains.supportedIn ℚ (PlaneDisk.punctured (planeInclusion.comp τ)) (r+2+n)) :
    ∃ K' : ∀ τ : C(Simplex (n+1), OrientedPlane q (r+2)),
      Chains ℚ (PlaneDisk (planeInclusion.comp τ)) (r+2+n+2), F.ShiftData n K K' := by
  have model (τ : C(Simplex (n+1), OrientedPlane q (r+2))) :
      ∃ w : Chains ℚ (PlaneDisk (planeInclusion.comp τ)) (r+2+n+2),
        F.shiftedThom τ (n+1) (Chains.generator (ContinuousMap.id _)) -
          F.thom (planeInclusion.comp τ) (n+1) (Chains.generator (ContinuousMap.id _)) -
          modelTransfer K τ (Chains.boundary ℚ n (Chains.generator (ContinuousMap.id _))) -
          Chains.boundary ℚ (r+2+n+1) w ∈
            Chains.supportedIn ℚ (PlaneDisk.punctured (planeInclusion.comp τ)) (r+2+n+1) := by
    have := subsingleton_relative (r := r) (planeInclusion.comp τ) (r+2+n+1) (by omega)
    exact exists_relative_boundary_succ _ (r+2+n) _ (hK τ)
  choose K' hK' using model
  refine ⟨K', fun {B} _ P c => ?_⟩
  refine chains_mem_of_generator
    (F.shiftedThom P (n+1) - F.thom (planeInclusion.comp P) (n+1) -
      (Chains.boundary ℚ (r+2+n+1)).comp (modelTransfer K' P) -
      (modelTransfer K P).comp (Chains.boundary ℚ n)) (fun σ₀ => ?_) c
  have e : (Chains.generator σ₀ : Chains ℚ B (n+1)) =
      Chains.push ℚ σ₀ (n+1) (Chains.generator (ContinuousMap.id _)) := by
    rw [Chains.push_generator, ContinuousMap.comp_id]
  change F.shiftedThom P (n+1) (Chains.generator σ₀) -
    F.thom (planeInclusion.comp P) (n+1) (Chains.generator σ₀) -
    Chains.boundary ℚ (r+2+n+1) (modelTransfer K' P (Chains.generator σ₀)) -
    modelTransfer K P (Chains.boundary ℚ n (Chains.generator σ₀)) ∈ _
  rw [e, F.shiftedThom_push, F.stabilizedThom_push, modelTransfer_push,
    ← Chains.push_boundary ℚ σ₀, modelTransfer_push, ← Chains.push_boundary,
    modelTransfer_id]
  have h := Chains.push_supportedIn ℚ (PlaneDisk.lift (planeInclusion.comp P) σ₀)
    (A := PlaneDisk.punctured (planeInclusion.comp (P.comp σ₀)))
    (U := PlaneDisk.punctured (planeInclusion.comp P)) (fun _ h => h) _ (hK' (P.comp σ₀))
  rw [Submodule.mem_comap, map_sub, map_sub, map_sub, sub_right_comm] at h
  exact h

theorem exists_shiftData (n : ℕ) :
    ∃ K : ∀ τ : C(Simplex n, OrientedPlane q (r+2)),
      Chains ℚ (PlaneDisk (planeInclusion.comp τ)) (r+2+n+1),
    ∃ K' : ∀ τ : C(Simplex (n+1), OrientedPlane q (r+2)),
      Chains ℚ (PlaneDisk (planeInclusion.comp τ)) (r+2+n+2), F.ShiftData n K K' := by
  induction n with
  | zero =>
    choose K hK using fun τ : C(Simplex 0, OrientedPlane q (r+2)) => F.exists_shift_base τ
    have base {B : Type} [TopologicalSpace B] (P : C(B, OrientedPlane q (r+2)))
        (c : Chains ℚ B 0) :
        F.shiftedThom P 0 c - F.thom (planeInclusion.comp P) 0 c -
          Chains.boundary ℚ (r+2) (modelTransfer K P c) ∈
            Chains.supportedIn ℚ (PlaneDisk.punctured (planeInclusion.comp P)) (r+2) := by
      refine chains_mem_of_generator
        (F.shiftedThom P 0 - F.thom (planeInclusion.comp P) 0 -
          (Chains.boundary ℚ (r+2)).comp (modelTransfer K P)) (fun σ₀ => ?_) c
      have e : (Chains.generator σ₀ : Chains ℚ B 0) =
          Chains.push ℚ σ₀ 0 (Chains.generator (ContinuousMap.id _)) := by
        rw [Chains.push_generator, ContinuousMap.comp_id]
      change F.shiftedThom P 0 (Chains.generator σ₀) -
        F.thom (planeInclusion.comp P) 0 (Chains.generator σ₀) -
        Chains.boundary ℚ (r+2) (modelTransfer K P (Chains.generator σ₀)) ∈ _
      rw [e, F.shiftedThom_push, F.stabilizedThom_push, modelTransfer_push,
        ← Chains.push_boundary, modelTransfer_id, ← map_sub, ← map_sub]
      exact Chains.push_supportedIn ℚ (PlaneDisk.lift (planeInclusion.comp P) σ₀)
        (A := PlaneDisk.punctured (planeInclusion.comp (P.comp σ₀)))
        (U := PlaneDisk.punctured (planeInclusion.comp P)) (fun _ h => h) _ (hK (P.comp σ₀))
    refine ⟨K, F.exists_shift_step 0 K fun τ => ?_⟩
    have h1 := F.shiftedThom_boundary_mem τ 0 (Chains.generator (ContinuousMap.id _))
    have h2 := base τ (Chains.boundary ℚ 0 (Chains.generator (ContinuousMap.id _)))
    have h := add_mem h1 h2
    convert h using 1
    rw [map_sub, map_sub]
    abel
  | succ n ih =>
    obtain ⟨K, K', h⟩ := ih
    refine ⟨K', F.exists_shift_step (n+1) K' fun τ => ?_⟩
    have h1 := F.shiftedThom_boundary_mem τ (n+1) (Chains.generator (ContinuousMap.id _))
    have h2 := h τ (Chains.boundary ℚ (n+1) (Chains.generator (ContinuousMap.id _)))
    rw [boundary_square, map_zero, sub_zero] at h2
    have h' := add_mem h1 h2
    convert h' using 1
    rw [map_sub, map_sub]
    abel

theorem exists_thom_stabilize {B : Type} [TopologicalSpace B]
    (P : C(B, OrientedPlane q (r+2))) (n : ℕ) (z : Chains ℚ B n)
    (hz : z ∈ (singularComplex ℚ B).cycles n) :
    ∃ w, F.shiftedThom P n z - F.thom (planeInclusion.comp P) n z -
      Chains.boundary ℚ (r+2+n) w ∈
        Chains.supportedIn ℚ (PlaneDisk.punctured (planeInclusion.comp P)) (r+2+n) := by
  cases n with
  | zero =>
    choose K hK using fun τ : C(Simplex 0, OrientedPlane q (r+2)) => F.exists_shift_base τ
    refine ⟨modelTransfer K P z, ?_⟩
    refine chains_mem_of_generator
      (F.shiftedThom P 0 - F.thom (planeInclusion.comp P) 0 -
        (Chains.boundary ℚ (r+2)).comp (modelTransfer K P)) (fun σ₀ => ?_) z
    have e : (Chains.generator σ₀ : Chains ℚ B 0) =
        Chains.push ℚ σ₀ 0 (Chains.generator (ContinuousMap.id _)) := by
      rw [Chains.push_generator, ContinuousMap.comp_id]
    change F.shiftedThom P 0 (Chains.generator σ₀) -
      F.thom (planeInclusion.comp P) 0 (Chains.generator σ₀) -
      Chains.boundary ℚ (r+2) (modelTransfer K P (Chains.generator σ₀)) ∈ _
    rw [e, F.shiftedThom_push, F.stabilizedThom_push, modelTransfer_push,
      ← Chains.push_boundary, modelTransfer_id, ← map_sub, ← map_sub]
    exact Chains.push_supportedIn ℚ (PlaneDisk.lift (planeInclusion.comp P) σ₀)
      (A := PlaneDisk.punctured (planeInclusion.comp (P.comp σ₀)))
      (U := PlaneDisk.punctured (planeInclusion.comp P)) (fun _ h => h) _ (hK (P.comp σ₀))
  | succ n =>
    obtain ⟨K, K', h⟩ := F.exists_shiftData (q := q) n
    refine ⟨modelTransfer K' P z, ?_⟩
    have h' := h P z
    rw [(Complex.mem_cycles_succ ..).mp hz |> show Chains.boundary ℚ n z = 0 →
      Chains.boundary ℚ n z = 0 from id, map_zero, sub_zero] at h'
    exact h'

end FiberClass

def ThomSpace.stabilizeRep (q k : ℕ) (Y : Type) : ThomRep q k Y → ThomRep (q+1) k Y :=
  Sum.map (fun p => (⟨((stabilizationFrame q).1 * p.1.1.1, p.1.1.2), by
    change ((stabilizationFrame q).1 * p.1.1.1).transpose *
      ((stabilizationFrame q).1 * p.1.1.1) = 1
    rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (stabilizationFrame q).1.transpose,
      (stabilizationFrame q).2, Matrix.one_mul]
    exact p.1.2.1, p.1.2.2⟩, p.2)) id

def ThomSpace.stabilize (q k : ℕ) (Y : Type) [TopologicalSpace Y] :
    C(ThomSpace q k Y, ThomSpace (q+1) k Y) where
  toFun := Quotient.map (ThomSpace.stabilizeRep q k Y) fun a b h => by
    rcases h with h | h
    · refine Or.inl ⟨?_, ?_⟩
      · rcases a with p | u
        · exact h.1
        · trivial
      · rcases b with p | u
        · exact h.2
        · trivial
    · refine Or.inr ?_
      rcases a with p | u <;> rcases b with p' | u'
      · obtain ⟨⟨g, hg, hA⟩, hv, hy⟩ := h
        refine ⟨⟨g, hg, ?_⟩, ?_, hy⟩
        · change (stabilizationFrame q).1 * p'.1.1.1 = (stabilizationFrame q).1 * p.1.1.1 * g
          rw [hA, Matrix.mul_assoc]
        · change frameMap ((stabilizationFrame q).1 * p'.1.1.1) p'.1.1.2 =
            frameMap ((stabilizationFrame q).1 * p.1.1.1) p.1.1.2
          rw [frameMap_mul, frameMap_mul, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.comp_apply, hv]
      · exact h.elim
      · exact h.elim
      · trivial
  continuous_toFun := by
    have hf : Continuous fun p : ThomFrame q k × Y =>
        (((⟨((stabilizationFrame q).1 * p.1.1.1, p.1.1.2), by
          change ((stabilizationFrame q).1 * p.1.1.1).transpose *
            ((stabilizationFrame q).1 * p.1.1.1) = 1 ∧ ‖p.1.1.2‖ ≤ 1
          refine ⟨?_, p.1.2.2⟩
          rw [transpose_mul, Matrix.mul_assoc,
            ← Matrix.mul_assoc (stabilizationFrame q).1.transpose,
            (stabilizationFrame q).2, Matrix.one_mul]
          exact p.1.2.1⟩ : ThomFrame (q+1) k)), p.2) :=
      (Continuous.subtype_mk ((continuous_const.matrix_mul
        (continuous_fst.comp (continuous_subtype_val.comp continuous_fst))).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))) _).prodMk
            continuous_snd
    have h : Continuous (ThomSpace.stabilizeRep q k Y) := hf.sumMap continuous_id
    exact h.quotient_map' _

theorem ThomSpace.stabilize_point {Y : Type} [TopologicalSpace Y] (g : OrientedPlane q k)
    (v : EuclideanSpace ℝ (Fin q)) (y : Y) :
    ThomSpace.stabilize q k Y (ThomSpace.point g v y) =
      ThomSpace.point (planeInclusion g) (stableVector q v) y := by
  induction g using Quotient.inductionOn with
  | h A =>
    change ThomSpace.mk (ThomSpace.stabilizeRep q k Y (ThomSpace.pointRep A v y)) =
      ThomSpace.mk (ThomSpace.pointRep (planeInclusionFrame A) (stableVector q v) y)
    have e : frameMap (planeInclusionFrame A).1.transpose (stableVector q v) =
        frameMap A.1.transpose v := by
      rw [planeInclusionFrame_val, transpose_mul, frameMap_mul, ContinuousLinearMap.comp_apply,
        stableVector_adjoint]
    refine congrArg ThomSpace.mk (congrArg Sum.inl (Prod.ext (Subtype.ext (Prod.ext
      (planeInclusionFrame_val A).symm ?_)) rfl))
    change clampToBall (frameMap A.1.transpose v) =
      clampToBall (frameMap (planeInclusionFrame A).1.transpose (stableVector q v))
    rw [e]

theorem ThomSpace.height_stabilize {Y : Type} [TopologicalSpace Y] (t : ThomSpace q k Y) :
    ThomSpace.height (ThomSpace.stabilize q k Y t) = ThomSpace.height t := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep t
  rcases a with p | u <;> rfl

theorem ThomSpace.stabilize_base {Y : Type} [TopologicalSpace Y] :
    ThomSpace.stabilize q k Y ThomSpace.base = ThomSpace.base := rfl

namespace FiberClass

variable {r : ℕ} (F : FiberClass r)

theorem universalDisk_stabilize (Y : Type) [TopologicalSpace Y] :
    ((ThomSpace.universalDisk (q+1) (r+2) Y).comp (PlaneDisk.lift
      (ContinuousMap.fst : C(OrientedPlane (q+1) (r+2) × Y, OrientedPlane (q+1) (r+2)))
      (planeInclusion.prodMap (ContinuousMap.id Y)))).comp
        (diskStabilize (ContinuousMap.fst : C(OrientedPlane q (r+2) × Y, OrientedPlane q (r+2)))) =
      (ThomSpace.stabilize q (r+2) Y).comp (ThomSpace.universalDisk q (r+2) Y) := by
  refine ContinuousMap.ext fun p => ?_
  exact (ThomSpace.stabilize_point p.1.1.1 p.1.2 p.1.1.2).symm

theorem push_thom_stabilize (Y : Type) [TopologicalSpace Y] (n : ℕ)
    (z : Chains ℚ (OrientedPlane q (r+2) × Y) n) :
    Chains.push ℚ (ThomSpace.universalDisk (q+1) (r+2) Y) (r+2+n)
        (F.thom ContinuousMap.fst n
          (Chains.push ℚ (planeInclusion.prodMap (ContinuousMap.id Y)) n z)) =
      Chains.push ℚ ((ThomSpace.universalDisk (q+1) (r+2) Y).comp (PlaneDisk.lift
        (ContinuousMap.fst : C(OrientedPlane (q+1) (r+2) × Y, OrientedPlane (q+1) (r+2)))
        (planeInclusion.prodMap (ContinuousMap.id Y)))) (r+2+n)
        (F.thom (planeInclusion.comp
          (ContinuousMap.fst : C(OrientedPlane q (r+2) × Y, OrientedPlane q (r+2)))) n z) := by
  rw [F.thom_push (ContinuousMap.fst : C(OrientedPlane (q+1) (r+2) × Y, OrientedPlane (q+1) (r+2)))
    (planeInclusion.prodMap (ContinuousMap.id Y)) n z]
  exact OAI.Topology.SingularHomology.push_comp ..

theorem exists_stabilized_filling (Y : Type) [TopologicalSpace Y] (n : ℕ)
    (z : Chains ℚ (OrientedPlane q (r+2) × Y) n)
    (hz : z ∈ (singularComplex ℚ (OrientedPlane q (r+2) × Y)).cycles n)
    (u : Chains ℚ (ThomSpace q (r+2) Y) (r+2+n))
    (w : Chains ℚ (ThomSpace q (r+2) Y) (r+2+n+1))
    (hw : u - Chains.push ℚ (ThomSpace.universalDisk q (r+2) Y) (r+2+n)
          (F.thom ContinuousMap.fst n z) - Chains.boundary ℚ (r+2+n) w ∈
        Chains.supportedIn ℚ {t | 0 < ThomSpace.height t} (r+2+n)) :
    ∃ w'' : Chains ℚ (ThomSpace (q+1) (r+2) Y) (r+2+n+1),
      Chains.push ℚ (ThomSpace.stabilize q (r+2) Y) (r+2+n) u -
        Chains.push ℚ (ThomSpace.universalDisk (q+1) (r+2) Y) (r+2+n)
          (F.thom ContinuousMap.fst n
            (Chains.push ℚ (planeInclusion.prodMap (ContinuousMap.id Y)) n z)) -
        Chains.boundary ℚ (r+2+n) w'' ∈
          Chains.supportedIn ℚ {t | 0 < ThomSpace.height t} (r+2+n) := by
  obtain ⟨w', hw'⟩ := F.exists_thom_stabilize
    (ContinuousMap.fst : C(OrientedPlane q (r+2) × Y, OrientedPlane q (r+2))) n z hz
  let m : C(OrientedPlane q (r+2) × Y, OrientedPlane (q+1) (r+2) × Y) :=
    planeInclusion.prodMap (ContinuousMap.id Y)
  let fst' : C(OrientedPlane (q+1) (r+2) × Y, OrientedPlane (q+1) (r+2)) := ContinuousMap.fst
  let fst : C(OrientedPlane q (r+2) × Y, OrientedPlane q (r+2)) := ContinuousMap.fst
  let V : C(PlaneDisk (planeInclusion.comp fst), ThomSpace (q+1) (r+2) Y) :=
    (ThomSpace.universalDisk (q+1) (r+2) Y).comp (PlaneDisk.lift fst' m)
  let T := ThomSpace.stabilize q (r+2) Y
  have hVsupp : ∀ t ∈ PlaneDisk.punctured (planeInclusion.comp fst),
      0 < ThomSpace.height (V t) := fun t ht =>
    ThomSpace.bundleMap_punctured (ContinuousMap.fst :
      C(OrientedPlane (q+1) (r+2) × Y, OrientedPlane (q+1) (r+2))) ContinuousMap.snd
      (show PlaneDisk.lift fst' m t ∈ PlaneDisk.punctured fst' from ht)
  have hV : V.comp (diskStabilize fst) = T.comp (ThomSpace.universalDisk q (r+2) Y) :=
    universalDisk_stabilize (q := q) (r := r) Y
  have k2 : Chains.push ℚ T (r+2+n)
        (Chains.push ℚ (ThomSpace.universalDisk q (r+2) Y) (r+2+n) (F.thom fst n z)) =
      Chains.push ℚ V (r+2+n) (F.shiftedThom fst n z) := by
    change _ = Chains.push ℚ V (r+2+n)
      (Chains.push ℚ (diskStabilize fst) (r+2+n) (F.thom fst n z))
    rw [OAI.Topology.SingularHomology.push_comp, OAI.Topology.SingularHomology.push_comp, hV]
  refine ⟨Chains.push ℚ T (r+2+n+1) w + Chains.push ℚ V (r+2+n+1) w', ?_⟩
  have h1 := Chains.push_supportedIn ℚ T
    (A := {t : ThomSpace q (r+2) Y | 0 < ThomSpace.height t})
    (U := {t : ThomSpace (q+1) (r+2) Y | 0 < ThomSpace.height t})
    (fun t ht => show 0 < ThomSpace.height (ThomSpace.stabilize q (r+2) Y t) by
      rw [ThomSpace.height_stabilize]; exact ht) (r+2+n) hw
  have h2 := Chains.push_supportedIn ℚ V
    (A := PlaneDisk.punctured (planeInclusion.comp fst))
    (U := {t : ThomSpace (q+1) (r+2) Y | 0 < ThomSpace.height t}) hVsupp (r+2+n) hw'
  have p1 : Chains.push ℚ T (r+2+n)
        (u - Chains.push ℚ (ThomSpace.universalDisk q (r+2) Y) (r+2+n) (F.thom fst n z) -
          Chains.boundary ℚ (r+2+n) w) =
      Chains.push ℚ T (r+2+n) u - Chains.push ℚ V (r+2+n) (F.shiftedThom fst n z) -
        Chains.boundary ℚ (r+2+n) (Chains.push ℚ T (r+2+n+1) w) := by
    rw [map_sub, map_sub, k2, Chains.push_boundary]
  have p2 : Chains.push ℚ V (r+2+n)
        (F.shiftedThom fst n z - F.thom (planeInclusion.comp fst) n z -
          Chains.boundary ℚ (r+2+n) w') =
      Chains.push ℚ V (r+2+n) (F.shiftedThom fst n z) -
        Chains.push ℚ V (r+2+n) (F.thom (planeInclusion.comp fst) n z) -
        Chains.boundary ℚ (r+2+n) (Chains.push ℚ V (r+2+n+1) w') := by
    rw [map_sub, map_sub, Chains.push_boundary]
  rw [Submodule.mem_comap, p1] at h1
  rw [Submodule.mem_comap, p2] at h2
  have h := add_mem h1 h2
  rw [F.push_thom_stabilize]
  change Chains.push ℚ T (r+2+n) u -
    Chains.push ℚ V (r+2+n) (F.thom (planeInclusion.comp fst) n z) -
    Chains.boundary ℚ (r+2+n) (Chains.push ℚ T (r+2+n+1) w + Chains.push ℚ V (r+2+n+1) w') ∈ _
  convert h using 1
  rw [map_add]
  abel

theorem thomEquiv_stabilize (Y : Type) [TopologicalSpace Y] (n : ℕ)
    (x : Homology ℚ (OrientedPlane q (r+2) × Y) n) :
    F.thomEquiv (q+1) Y n (Homology.map ℚ (planeInclusion.prodMap (ContinuousMap.id Y)) n x) =
      Homology.map ℚ (ThomSpace.stabilize q (r+2) Y) (r+2+n) (F.thomEquiv q Y n x) := by
  obtain ⟨z, hz, rfl⟩ := (singularComplex ℚ _).exists_representative n x
  obtain ⟨u, hu, e⟩ := (singularComplex ℚ _).exists_representative (r+2+n)
    (F.thomEquiv q Y n ((singularComplex ℚ _).cycleClass z hz))
  obtain ⟨w, hw⟩ := (F.thomEquiv_eq_iff n z hz u hu).mp e.symm
  obtain ⟨w'', h⟩ := F.exists_stabilized_filling Y n z hz u w hw
  rw [← e]
  exact (F.thomEquiv_eq_iff n _
    ((inducedMap ℚ (planeInclusion.prodMap (ContinuousMap.id Y))).maps_cycles hz) _
    ((inducedMap ℚ (ThomSpace.stabilize q (r+2) Y)).maps_cycles hu)).mpr ⟨w'', h⟩

end FiberClass

end Novikov
