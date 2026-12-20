module

public import Novikov.BottRelative
public import Novikov.BottHyperbolic
public import Novikov.WittStableContinuity
public import Novikov.BottPeriodicity

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix Matrix.Norms.Operator unitInterval

namespace Novikov.BottIndex

open HermitianFormData

section Algebra

variable {R ι κ : Type*} [Ring R] [StarRing R] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

variable (p J : Matrix ι ι R) (q K : Matrix κ κ R)
  (hp : p*p=p) (hJ : Jᴴ=J) (hJJ : J*J=1) (hpJ : pᴴ*J=J*p)
  (hq : q*q=q) (hK : Kᴴ=K) (hKK : K*K=1) (hqK : qᴴ*K=K*q)
  (e : (projectionForm p J hp hJ hJJ hpJ).Isometry (projectionForm q K hq hK hKK hqK))

theorem projectionIsometry_adjoint : e.forwardᴴ*K=J*e.backward := by
  have hw : q*e.forward=e.forward := e.projection_forward
  have hv : p*e.backward=e.backward := e.projection_backward
  have hg : e.forwardᴴ*K*e.forward=J*p := by
    have h := e.preserves_gram
    change e.forwardᴴ*(K*q)*e.forward=J*p at h
    simpa only [Matrix.mul_assoc,hw] using h
  calc
    _ = (q*e.forward)ᴴ*K := by rw [hw]
    _ = (e.forwardᴴ*K)*q := by
      rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,hqK,← Matrix.mul_assoc]
    _ = (e.forwardᴴ*K)*(e.forward*e.backward) := by rw [show e.forward*e.backward=q from e.forward_backward]
    _ = (J*p)*e.backward := by rw [← Matrix.mul_assoc,hg]
    _ = _ := by rw [Matrix.mul_assoc,hv]

theorem projectionIsometry_adjoint_backward : e.backwardᴴ*J=K*e.forward := by
  have h := congrArg Matrix.conjTranspose (projectionIsometry_adjoint p J q K hp hJ hJJ hpJ hq hK hKK hqK e)
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,hJ,hK] using h.symm

theorem projectionIsometry_exchange_sq :
    exchange e.backward e.forward*exchange e.backward e.forward=1 := by
  apply exchange_sq
  · rw [show e.backward*e.forward=p from e.backward_forward]
    exact e.projection_backward
  · rw [show e.forward*e.backward=q from e.forward_backward]
    exact e.projection_forward

theorem projectionIsometry_exchange_orthogonal :
    (exchange e.backward e.forward)ᴴ*blockPair J K=blockPair J K*exchange e.backward e.forward :=
  exchange_orthogonal e.backward e.forward J K
    (projectionIsometry_adjoint_backward p J q K hp hJ hJJ hpJ hq hK hKK hqK e)
    (projectionIsometry_adjoint p J q K hp hJ hJJ hpJ hq hK hKK hqK e)

theorem projectionIsometry_exchange_transports :
    exchange e.backward e.forward*rightBlock q=leftBlock p*exchange e.backward e.forward := by
  have h := exchange_transports e.backward e.forward
    (by rw [show e.backward*e.forward=p from e.backward_forward]; exact e.projection_backward)
    (by rw [show e.forward*e.backward=q from e.forward_backward]; exact e.projection_forward)
  rwa [show e.backward*e.forward=p from e.backward_forward,show e.forward*e.backward=q from e.forward_backward] at h

variable (H : HyperbolicWitness R)

def stabilizedProjection : Matrix (ι ⊕ (Fin H.size ⊕ Fin H.size)) (ι ⊕ (Fin H.size ⊕ Fin H.size)) R :=
  fromBlocks p 0 0 (hyperbolicProjection H.projection)

def stabilizedPairing : Matrix (ι ⊕ (Fin H.size ⊕ Fin H.size)) (ι ⊕ (Fin H.size ⊕ Fin H.size)) R :=
  fromBlocks J 0 0 freeHyperbolicPairing

omit [DecidableEq ι] in
include hp in
theorem stabilizedProjection_sq : stabilizedProjection p H*stabilizedProjection p H=stabilizedProjection p H := by
  simp [stabilizedProjection,fromBlocks_multiply,hp,hyperbolicProjection_sq H.projection H.projection_sq]

omit [Fintype ι] [DecidableEq ι] in
include hJ in
theorem stabilizedPairing_star : (stabilizedPairing J H)ᴴ=stabilizedPairing J H := by
  simp [stabilizedPairing,fromBlocks_conjTranspose,hJ]

omit [StarRing R] in
include hJJ in
theorem stabilizedPairing_sq : stabilizedPairing J H*stabilizedPairing J H=1 := by
  simp [stabilizedPairing,fromBlocks_multiply,hJJ]

omit [DecidableEq ι] in
include hpJ in
theorem stabilizedProjection_orthogonal :
    (stabilizedProjection p H)ᴴ*stabilizedPairing J H=stabilizedPairing J H*stabilizedProjection p H := by
  simp [stabilizedProjection,stabilizedPairing,fromBlocks_conjTranspose,fromBlocks_multiply,hpJ]
  simp [hyperbolicProjection,freeHyperbolicPairing,fromBlocks_conjTranspose,fromBlocks_multiply]

theorem stabilizedProjection_form :
    projectionForm (stabilizedProjection p H) (stabilizedPairing J H)
      (stabilizedProjection_sq p hp H) (stabilizedPairing_star J hJ H)
      (stabilizedPairing_sq J hJJ H) (stabilizedProjection_orthogonal p J hpJ H) =
      (projectionForm p J hp hJ hJJ hpJ).orthogonalSum H.data := by
  apply HermitianFormData.ext'
  · rfl
  · simp [stabilizedProjection,stabilizedPairing,projectionForm,orthogonalSum,HyperbolicWitness.data,
      hyperbolicProjection,hyperbolic,freeHyperbolicPairing,fromBlocks_multiply]
  · simp [stabilizedProjection,stabilizedPairing,projectionForm,orthogonalSum,HyperbolicWitness.data,
      hyperbolicProjection,hyperbolic,freeHyperbolicPairing,fromBlocks_multiply]

theorem stableEq_stabilizedProjection_isometry
    (h : StableEq (projectionForm p J hp hJ hJJ hpJ) (projectionForm q K hq hK hKK hqK)) :
    ∃ H L : HyperbolicWitness R,
      Nonempty ((projectionForm (stabilizedProjection p H) (stabilizedPairing J H)
        (stabilizedProjection_sq p hp H) (stabilizedPairing_star J hJ H)
        (stabilizedPairing_sq J hJJ H) (stabilizedProjection_orthogonal p J hpJ H)).Isometry
        (projectionForm (stabilizedProjection q L) (stabilizedPairing K L)
          (stabilizedProjection_sq q hq L) (stabilizedPairing_star K hK L)
          (stabilizedPairing_sq K hKK L) (stabilizedProjection_orthogonal q K hqK L))) := by
  obtain ⟨H,L,iso⟩ := h
  exact ⟨H,L,by rwa [stabilizedProjection_form,stabilizedProjection_form]⟩

omit [DecidableEq ι] [DecidableEq κ] in
theorem stableEq_of_ofData_eq [Algebra ℝ R] [StarModule ℝ R] (a : HermitianFormData R ι) (b : HermitianFormData R κ)
    (h : Witt.ofData a=Witt.ofData b) : StableEq a b := by
  have hs := StableWitt.stableEq_of_witt_eq (a:=a.toFin) (b:=b.toFin) h
  exact (StableEq.ofIsometry (a.reindexIsometry (Fintype.equivFin ι))).trans
    (hs.trans (StableEq.ofIsometry (b.reindexIsometry (Fintype.equivFin κ)).symm))

end Algebra

section Families

open BottPeriodicity

variable {X R ι κ : Type*} [TopologicalSpace X] [NormedRing R] [NormedAlgebra ℂ R]
    [StarRing R] [StarModule ℂ R] [ContinuousStar R] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]

def evaluateMatrixFamily {d : Type*} (M : Matrix d d C(X,R)) : C(X,Matrix d d R) where
  toFun x := M.map (evaluationStar X R x)
  continuous_toFun := continuous_matrix fun i j => (M i j).continuous

def stabilizedScalarPairing (J : Matrix ι ι R) (n : ℕ) :
    Matrix (ι ⊕ (Fin n ⊕ Fin n)) (ι ⊕ (Fin n ⊕ Fin n)) R := fromBlocks J 0 0 freeHyperbolicPairing

omit [NormedAlgebra ℂ R] [StarModule ℂ R] [Fintype ι] [DecidableEq ι] in
theorem stabilizedPairing_constant (J : Matrix ι ι R) (H : HyperbolicWitness C(X,R)) :
    stabilizedPairing (J.map (constantStar X R)) H =
      (stabilizedScalarPairing J H.size).map (constantStar X R) := by
  apply Matrix.ext
  intro i j
  rcases i with i|i <;> rcases j with j|j
  · rfl
  · rfl
  · rfl
  · rcases i with i|i <;> rcases j with j|j <;>
      simp [stabilizedPairing,stabilizedScalarPairing,freeHyperbolicPairing,Matrix.one_apply,constantStar]
    all_goals split_ifs <;> rfl

variable (p : Matrix ι ι C(X,R)) (J : Matrix ι ι R)
  (q : Matrix κ κ C(X,R)) (K : Matrix κ κ R)

variable (hp : p*p=p) (hJ : (J.map (constantStar X R))ᴴ=J.map (constantStar X R))
  (hJJ : J.map (constantStar X R)*J.map (constantStar X R)=1)
  (hpJ : pᴴ*J.map (constantStar X R)=J.map (constantStar X R)*p)
  (hq : q*q=q) (hK : (K.map (constantStar X R))ᴴ=K.map (constantStar X R))
  (hKK : K.map (constantStar X R)*K.map (constantStar X R)=1)
  (hqK : qᴴ*K.map (constantStar X R)=K.map (constantStar X R)*q)
  (e : (projectionForm p (J.map (constantStar X R)) hp hJ hJJ hpJ).Isometry
    (projectionForm q (K.map (constantStar X R)) hq hK hKK hqK))

set_option backward.isDefEq.respectTransparency false in
theorem relativeProjectionHomotopy_of_isometry (x₀ : X) :
    ∃ F : C(I × X, Matrix (ι ⊕ κ) (ι ⊕ κ) R),
      (∀ w, F w*F w=F w) ∧
      (∀ w, star (F w)*blockPair J K=blockPair J K*F w) ∧
      (∀ x, F (0,x)=rightBlock (q.map (evaluationStar X R x))) ∧
      (∀ x, F (1,x)=
        (exchange (e.backward.map (evaluationStar X R x₀)) (e.forward.map (evaluationStar X R x₀)))*
          leftBlock (p.map (evaluationStar X R x))*
        (exchange (e.backward.map (evaluationStar X R x₀)) (e.forward.map (evaluationStar X R x₀)))) ∧
      (∀ t, F (t,x₀)=rightBlock (q.map (evaluationStar X R x₀))) := by
  let J₀ := J.map (constantStar X R)
  let K₀ := K.map (constantStar X R)
  let U := exchange e.backward e.forward
  let S := evaluateMatrixFamily U
  let P := evaluateMatrixFamily (rightBlock (ι:=ι) q)
  let Jbig := blockPair J K
  have hUsq := projectionIsometry_exchange_sq p J₀ q K₀ hp hJ hJJ hpJ hq hK hKK hqK e
  have hUorth := projectionIsometry_exchange_orthogonal p J₀ q K₀ hp hJ hJJ hpJ hq hK hKK hqK e
  have hUtr := projectionIsometry_exchange_transports p J₀ q K₀ hp hJ hJJ hpJ hq hK hKK hqK e
  have hS (x : X) : S x*S x=1 := by
    change U.map (evaluationStar X R x)*U.map (evaluationStar X R x)=1
    rw [← Matrix.map_mul,hUsq,Matrix.map_one _ (map_zero _) (by rfl)]
  have hEvalPair (x : X) : (blockPair J₀ K₀).map (evaluationStar X R x)=Jbig := by
    ext (i|i) (j|j) <;> rfl
  have hSJ (x : X) : star (S x)*Jbig=Jbig*S x := by
    change (U.map (evaluationStar X R x))ᴴ*Jbig=Jbig*U.map (evaluationStar X R x)
    rw [← hEvalPair x,← map_conjTranspose,← Matrix.map_mul,← Matrix.map_mul]
    exact congrArg (fun M => M.map (evaluationStar X R x)) hUorth
  have hP (x : X) : P x*P x=P x := by
    change (rightBlock (ι:=ι) q).map (evaluationStar X R x)*
      (rightBlock (ι:=ι) q).map (evaluationStar X R x)=(rightBlock (ι:=ι) q).map (evaluationStar X R x)
    rw [← Matrix.map_mul]
    congr 1
    simp [rightBlock,fromBlocks_multiply,hq]
  have hPJ (x : X) : star (P x)*Jbig=Jbig*P x := by
    change ((rightBlock (ι:=ι) q).map (evaluationStar X R x))ᴴ*Jbig=
      Jbig*(rightBlock (ι:=ι) q).map (evaluationStar X R x)
    rw [← hEvalPair x,← map_conjTranspose,← Matrix.map_mul,← Matrix.map_mul]
    congr 1
    simp [rightBlock,blockPair,fromBlocks_conjTranspose,fromBlocks_multiply]
    exact hqK
  have hEvalP (x : X) : P x=rightBlock (q.map (evaluationStar X R x)) := by
    ext (i|i) (j|j) <;> rfl
  have hEvalU (x : X) : S x=exchange (e.backward.map (evaluationStar X R x)) (e.forward.map (evaluationStar X R x)) := by
    let f := evaluationStar X R x
    have ha : (1-e.backward*e.forward).map f=1-e.backward.map f*e.forward.map f := by
      rw [Matrix.map_sub,Matrix.map_mul,Matrix.map_one _ (map_zero _) (by rfl)]
      exact map_sub f
    have hb : (1-e.forward*e.backward).map f=1-e.forward.map f*e.backward.map f := by
      rw [Matrix.map_sub,Matrix.map_mul,Matrix.map_one _ (map_zero _) (by rfl)]
      exact map_sub f
    apply Matrix.ext
    intro i j
    rcases i with i|i <;> rcases j with j|j
    · exact congrArg (fun M => M i j) ha
    · rfl
    · rfl
    · exact congrArg (fun M => M i j) hb
  have hStrans (x : X) : S x*P x=leftBlock (p.map (evaluationStar X R x))*S x := by
    have he := congrArg (fun M => M.map (evaluationStar X R x)) hUtr
    change U.map (evaluationStar X R x)*(rightBlock (ι:=ι) q).map (evaluationStar X R x)=
      leftBlock (p.map (evaluationStar X R x))*U.map (evaluationStar X R x)
    have hleft : (leftBlock (κ:=κ) p).map (evaluationStar X R x)=leftBlock (p.map (evaluationStar X R x)) := by
      ext (i|i) (j|j) <;> rfl
    rw [← hleft,← Matrix.map_mul,← Matrix.map_mul]
    exact he
  refine ⟨relativeConjugation S P x₀,relativeConjugation_idem S P x₀ hS hP,
    relativeConjugation_orthogonal S P x₀ Jbig hS hSJ hPJ,?_,?_,?_⟩
  · intro x
    exact (relativeConjugation_zero S P x₀ x).trans (hEvalP x)
  · intro x
    calc
      _ = S x₀*S x*P x*S x*S x₀ := relativeConjugation_one S P x₀ x
      _ = S x₀*(S x*P x)*S x*S x₀ := by rw [Matrix.mul_assoc (S x₀) (S x) (P x)]
      _ = S x₀*(leftBlock (p.map (evaluationStar X R x))*S x)*S x*S x₀ := by rw [hStrans]
      _ = S x₀*leftBlock (p.map (evaluationStar X R x))*(S x*S x)*S x₀ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hS,Matrix.mul_one,hEvalU]
  · intro t
    exact (relativeConjugation_base S P x₀ t (hS x₀)).trans (hEvalP x₀)

end Families

end Novikov.BottIndex
