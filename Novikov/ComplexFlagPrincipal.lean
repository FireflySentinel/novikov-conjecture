module

public import Novikov.ComplexFlagGeometry

@[expose] public section

noncomputable section

namespace Novikov

open Set

def complexFlagChartDomain {n : ℕ} (j : Fin n→Fin n) : Set (ComplexFlagSpace n) :=
  {p | ∀ i,p.val i∈complexProjectiveChartDomain n (j i)}

theorem complexFlagChartDomain_open {n : ℕ} (j : Fin n→Fin n) : IsOpen (complexFlagChartDomain j) := by
  have he : complexFlagChartDomain j=⋂ i : Fin n,(fun p : ComplexFlagSpace n => p.val i) ⁻¹' complexProjectiveChartDomain n (j i) := by
    ext p
    simp [complexFlagChartDomain]
  rw [he]
  exact isOpen_iInter_of_finite (fun i => (complexProjectiveChartDomain_open n _).preimage ((continuous_apply i).comp continuous_subtype_val))

theorem complexFlagChartDomain_cover (n : ℕ) (p : ComplexFlagSpace n) : ∃ j : Fin n→Fin n, p∈complexFlagChartDomain j := by
  choose j hj using fun i => complexProjectiveChartDomain_cover n (p.val i)
  exact ⟨j,hj⟩

def complexFlagChartLine {n : ℕ} (j : Fin n→Fin n) (p : complexFlagChartDomain j) (i : Fin n) :
    complexProjectiveChartDomain n (j i) := ⟨p.val.val i,p.property i⟩

def complexFlagChartColumn {n : ℕ} (j : Fin n→Fin n) (p : complexFlagChartDomain j) (i : Fin n) : UnitComplexVector n :=
  complexProjectiveChartLift (j i) (complexFlagChartLine j p i)

theorem complexFlagChartColumn_continuous {n : ℕ} (j : Fin n→Fin n) (i : Fin n) :
    Continuous (fun p => complexFlagChartColumn j p i) := by
  apply (complexProjectiveChartLift_continuous (j i)).comp
  apply Continuous.subtype_mk
  exact (continuous_apply i).comp (continuous_subtype_val.comp continuous_subtype_val)

theorem complexFlagChartColumn_projection {n : ℕ} (j : Fin n→Fin n) (p : complexFlagChartDomain j) (i : Fin n) :
    complexProjectiveProjection n (complexFlagChartColumn j p i)=p.val.val i :=
  complexProjectiveChartLift_section (j i) (complexFlagChartLine j p i)

theorem complexFlagChartColumn_inner {n : ℕ} (j : Fin n→Fin n) (p : complexFlagChartDomain j) (i k : Fin n) (hik : i≠k) :
    unitComplexVectorInner (complexFlagChartColumn j p i) (complexFlagChartColumn j p k)=0 := by
  apply (complexLineProjectionMatrix_orthogonal_iff _ _).mp
  have hi := congrArg Subtype.val (complexFlagChartColumn_projection j p i)
  have hk := congrArg Subtype.val (complexFlagChartColumn_projection j p k)
  change complexLineProjectionMatrix (complexFlagChartColumn j p i)=(p.val.val i).val at hi
  change complexLineProjectionMatrix (complexFlagChartColumn j p k)=(p.val.val k).val at hk
  rw [hi,hk]
  exact p.val.property i k hik

def complexFlagChartLift {n : ℕ} (j : Fin n→Fin n) (p : complexFlagChartDomain j) : Matrix.unitaryGroup (Fin n) ℂ :=
  unitComplexColumnsUnitary n (complexFlagChartColumn j p) (complexFlagChartColumn_inner j p)

theorem complexFlagChartLift_continuous {n : ℕ} (j : Fin n→Fin n) : Continuous (complexFlagChartLift j) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i k
  exact (continuous_apply i).comp (continuous_subtype_val.comp (complexFlagChartColumn_continuous j k))

theorem complexFlagChartLift_section {n : ℕ} (j : Fin n→Fin n) (p : complexFlagChartDomain j) :
    unitaryFlagProjection n (complexFlagChartLift j p)=p.val := by
  apply Subtype.ext
  funext i
  change complexProjectiveProjection n (unitaryColumn n (complexFlagChartLift j p) i)=p.val.val i
  rw [complexFlagChartLift,unitaryColumn_columns]
  exact complexFlagChartColumn_projection j p i

abbrev ComplexFlagLocalTotal {n : ℕ} (j : Fin n→Fin n) :=
  {A : Matrix.unitaryGroup (Fin n) ℂ // unitaryFlagProjection n A∈complexFlagChartDomain j}

def complexFlagLocalBase {n : ℕ} (j : Fin n→Fin n) (A : ComplexFlagLocalTotal j) : complexFlagChartDomain j :=
  ⟨unitaryFlagProjection n A.val,A.property⟩

theorem complexFlagLocalBase_continuous {n : ℕ} (j : Fin n→Fin n) : Continuous (complexFlagLocalBase j) :=
  ((unitaryFlagProjection_continuous n).comp continuous_subtype_val).subtype_mk _

def complexFlagLocalColumn {n : ℕ} (j : Fin n→Fin n) (A : ComplexFlagLocalTotal j) (i : Fin n) :
    ComplexProjectiveLocalTotal n (j i) := ⟨unitaryColumn n A.val i,A.property i⟩

theorem complexFlagLocalColumn_continuous {n : ℕ} (j : Fin n→Fin n) (i : Fin n) :
    Continuous (fun A => complexFlagLocalColumn j A i) :=
  ((unitaryColumn_continuous n i).comp continuous_subtype_val).subtype_mk _

def complexFlagLocalPhase {n : ℕ} (j : Fin n→Fin n) (A : ComplexFlagLocalTotal j) : Fin n→RealCircle :=
  fun i => realCircleHomeomorph.symm (complexProjectiveLocalPhase (j i) (complexFlagLocalColumn j A i))

theorem complexFlagLocalPhase_continuous {n : ℕ} (j : Fin n→Fin n) : Continuous (complexFlagLocalPhase j) := by
  apply continuous_pi
  intro i
  exact realCircleHomeomorph.symm.continuous.comp ((complexProjectiveLocalPhase_continuous (j i)).comp (complexFlagLocalColumn_continuous j i))

theorem complexFlagLocal_restore {n : ℕ} (j : Fin n→Fin n) (A : ComplexFlagLocalTotal j) :
    complexFlagChartLift j (complexFlagLocalBase j A)*torusUnitaryDiagonal n (complexFlagLocalPhase j A)=A.val := by
  apply Subtype.ext
  ext i k
  have h : unitaryColumn n (complexFlagChartLift j (complexFlagLocalBase j A)*torusUnitaryDiagonal n (complexFlagLocalPhase j A)) k=
      unitaryColumn n A.val k := by
    rw [unitaryColumn_torus,complexFlagChartLift,unitaryColumn_columns]
    have he : realCircleHomeomorph (complexFlagLocalPhase j A k)=complexProjectiveLocalPhase (j k) (complexFlagLocalColumn j A k) :=
      realCircleHomeomorph.apply_symm_apply _
    rw [he]
    exact complexProjectiveLocal_restore (j k) (complexFlagLocalColumn j A k)
  exact congrFun (congrArg Subtype.val h) i

def complexFlagLocalFromCoordinates {n : ℕ} (j : Fin n→Fin n) (a : complexFlagChartDomain j × (Fin n→RealCircle)) :
    ComplexFlagLocalTotal j :=
  ⟨complexFlagChartLift j a.1*torusUnitaryDiagonal n a.2,by
    rw [unitaryFlagProjection_torus,complexFlagChartLift_section]
    exact a.1.property⟩

theorem complexFlagLocalFromCoordinates_base {n : ℕ} (j : Fin n→Fin n) (a : complexFlagChartDomain j × (Fin n→RealCircle)) :
    complexFlagLocalBase j (complexFlagLocalFromCoordinates j a)=a.1 := by
  apply Subtype.ext
  change unitaryFlagProjection n (complexFlagChartLift j a.1*torusUnitaryDiagonal n a.2)=a.1.val
  rw [unitaryFlagProjection_torus,complexFlagChartLift_section]

theorem complexFlagLocalFromCoordinates_phase {n : ℕ} (j : Fin n→Fin n) (a : complexFlagChartDomain j × (Fin n→RealCircle)) :
    complexFlagLocalPhase j (complexFlagLocalFromCoordinates j a)=a.2 := by
  have he := complexFlagLocal_restore j (complexFlagLocalFromCoordinates j a)
  rw [complexFlagLocalFromCoordinates_base] at he
  change complexFlagChartLift j a.1*torusUnitaryDiagonal n (complexFlagLocalPhase j (complexFlagLocalFromCoordinates j a))=
    complexFlagChartLift j a.1*torusUnitaryDiagonal n a.2 at he
  exact torusUnitaryDiagonal_injective n (mul_left_cancel he)

def complexFlagLocalTrivialization {n : ℕ} (j : Fin n→Fin n) :
    ComplexFlagLocalTotal j ≃ₜ complexFlagChartDomain j × (Fin n→RealCircle) where
  toFun A := (complexFlagLocalBase j A,complexFlagLocalPhase j A)
  invFun := complexFlagLocalFromCoordinates j
  left_inv A := Subtype.ext (complexFlagLocal_restore j A)
  right_inv a := Prod.ext (complexFlagLocalFromCoordinates_base j a) (complexFlagLocalFromCoordinates_phase j a)
  continuous_toFun := (complexFlagLocalBase_continuous j).prodMk (complexFlagLocalPhase_continuous j)
  continuous_invFun := (((complexFlagChartLift_continuous j).comp continuous_fst).mul
    ((torusUnitaryDiagonal_continuous n).comp continuous_snd)).subtype_mk _

end Novikov
