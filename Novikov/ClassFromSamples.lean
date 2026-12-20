module

public import NovikovDefinitions.SampleClass
public import Novikov.InitialBlocks
public import Novikov.StageFromSamples

@[expose] public section

noncomputable section

namespace Novikov.PathCalculus

open Bost Cut Sampling Filter Matrix HermitianFormData
open scoped Matrix.Norms.Operator Topology Novikov.Cut

universe u v

variable {G X : Type u} {A : Type v} [NonUnitalCStarAlgebra A]

section

variable [Group G] {α : IsometricAction ℂ G A} [α.PreservesStar]
    {d : Type} [Fintype d] [DecidableEq d] [Fintype X] [DecidableEq X]

theorem sampleClass_empty [IsEmpty d] (v E₀ J : TransferMatrix α X d) :
    SampleClass v E₀ J 0 := by
  have hd : 4 * domNorm (v-v*v) < 1 := by
    rw [show v-v*v = 0 from Subsingleton.elim _ _,domNorm_zero]
    norm_num
  refine ⟨Subsingleton.elim _ _,Subsingleton.elim _ _,hd,Subsingleton.elim _ _,
    Subsingleton.elim _ _,Subsingleton.elim _ _,?_⟩
  rw [nsmul_zero,sub_eq_zero,correctedClass_eq_blockClass]
  congr 1
  exact Subsingleton.elim _ _

end

variable [SeminormedGroup G] {α : IsometricAction ℂ G A} [α.PreservesStar]
    (b : HermitianForm (CutAlgebra α)) (P : InitialProjection b norm)

theorem transferScalar_star : (transferScalar b)ᴴ = transferScalar b :=
  fourPairing_selfAdjoint _ freeHyperbolicPairing_star

theorem transferScalar_sq : transferScalar b * transferScalar b = 1 :=
  fourPairing_sq _ freeHyperbolicPairing_sq

variable {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    [∀ n, Fintype (RowSample G n (hδ n))] [∀ n, DecidableEq (RowSample G n (hδ n))]

abbrev TransferSample (b : HermitianForm (CutAlgebra α)) (hδ : ∀ n, 0 < δ n) (n : ℕ) :=
  TransferMatrix α (RowSample G n (hδ n)) (FourIndex (OriginalIndex b))

omit [∀ n, Fintype (RowSample G n (hδ n))] in
theorem transferPairing_eq (n : ℕ) :
    transferPairing α (sampleDegree (G:=G) hδ n) (transferScalar b) =
      Cut.pair (sampleDegree (G:=G) hδ n) (fourPairing
        (freeHyperbolicPairing (ι:=Fin b.size) (R:=CutAlgebra α))) := by
  rw [transferPairing,transferScalar,scalarLift_fourPairing,scalarLift_freePairing]

variable {T : Type*} [TopologicalSpace T] [PreconnectedSpace T]
    (κ ζ : ℝ) (E : ∀ n, T → TransferSample b hδ n) (tflat : T)

local notation "Jb" => (freeHyperbolicPairing (ι:=Fin b.size) (R:=CutAlgebra α))
local notation "deg" => sampleDegree (G:=G) hδ

def SamplePath (n : ℕ) :=
  Continuous (E n) ∧ (∀ t, 4*domNorm (E n t-E n t*E n t)<1) ∧
    (∀ t, star (E n t) * Cut.pair (deg n) (fourPairing Jb) =
      Cut.pair (deg n) (fourPairing Jb)*E n t) ∧
    rearrangeFour (E n tflat) = flatApproximation
      (RowSample.actualSampleRxy (hδ n) (RowIndex.weight κ ζ n (pathVariation dist)) Jb
        (projectionCoefficient P.p))

theorem sampleClass_of_path (hζ : 0 < ζ)
    (hball : ∀ n : ℕ, (Metric.closedBall (1:G) ((n:ℝ)^2)).Finite)
    (hE : ∀ᶠ n : ℕ in atTop, SamplePath b P hδ κ ζ E tflat n) :
    ∀ᶠ n : ℕ in atTop, ∀ t : T, SampleClass (E n t) initialRaw
      (transferPairing α (deg n) (transferScalar b)) (Witt.of b) := by
  rcases isEmpty_or_nonempty (OriginalIndex b) with he|hne
  · let : IsEmpty (Fin b.size) := ⟨fun i => he.false (Sum.inl i)⟩
    have hz : b.data = HermitianFormData.zeroForm (R:=CutAlgebra α) (Fin b.size) :=
      HermitianFormData.ext' (Subsingleton.elim _ _) (Subsingleton.elim _ _) (Subsingleton.elim _ _)
    have hb : Witt.of b = 0 := by rw [← Witt.ofData_fin,hz,Witt.ofData_zeroForm]
    rw [hb]
    exact Eventually.of_forall fun _ _ => sampleClass_empty _ _ _
  have hc := classEnd_rowSample P.p Jb P.idem freeHyperbolicPairing_star freeHyperbolicPairing_sq
    P.orthogonal hδ hball κ ζ hζ (fun n => E (n+1)) tflat ((tendsto_add_atTop_nat 1).eventually hE)
  obtain ⟨n,hn⟩ := eventually_atTop.mp hc
  refine eventually_atTop.mpr ⟨n+1,?_⟩
  rintro (_|m) hm t
  · omega
  rw [transferPairing_eq]
  obtain ⟨hd,ho,hi,hio,h⟩ := hn m (by omega) t
  refine ⟨Cut.pair_star _ (fourPairing_selfAdjoint Jb freeHyperbolicPairing_star),
    Cut.pair_sq _ (fourPairing_sq Jb freeHyperbolicPairing_sq),hd,ho,
    (by simpa only [pow_two] using hi),hio,?_⟩
  rw [← Witt.ofData_fin b,Witt.ofData_isometry _ _ P.form]
  exact h

end Novikov.PathCalculus
