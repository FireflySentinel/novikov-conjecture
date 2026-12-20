module

public import Novikov.BottHyperbolic
public import Novikov.BottClutchTransport
public import Novikov.BottExchange
public import Novikov.BottLineLift
public import Novikov.BottCylinder
public import Novikov.BottClutchPath
public import Novikov.BottStableHomotopy

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix Matrix.Norms.Operator unitInterval

namespace Novikov.BottIndex

set_option backward.isDefEq.respectTransparency false

section HyperbolicTransport

variable {Z R ι : Type*} [TopologicalSpace Z] [CompactSpace Z]
  [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] [StarRing R] [StarModule ℝ R] [ContinuousStar R]
  [Fintype ι] [DecidableEq ι]

def hyperbolicProjectionFamily (f : C(I × Z,Matrix ι ι R)) : C(I × Z,Matrix (ι ⊕ ι) (ι ⊕ ι) R) where
  toFun w := hyperbolicProjection (f w)
  continuous_toFun := by
    apply continuous_matrix
    intro i j
    rcases i with i|i <;> rcases j with j|j
    · exact f.continuous.matrix_elem i j
    · exact continuous_const
    · exact continuous_const
    · exact continuous_star.comp (f.continuous.matrix_elem j i)

theorem exists_hyperbolic_projection_transport (f : C(I × Z,Matrix ι ι R))
    (hf : ∀ w,f w*f w=f w) :
    ∃ U V : C(I × Z,Matrix (ι ⊕ ι) (ι ⊕ ι) R),
      (∀ w,U w*V w=1 ∧ V w*U w=1) ∧
      (∀ w,U w*hyperbolicProjection (f (0,w.2))=hyperbolicProjection (f w)*U w) ∧
      (∀ w,star (U w)*freeHyperbolicPairing*U w=freeHyperbolicPairing) ∧
      (∀ z,U (0,z)=1) ∧
      (∀ z,(∀ t : I,f (t,z)=f (0,z)) → ∀ t : I,U (t,z)=1) ∧
      (∀ w,Commute firstBlock (U w)) ∧ (∀ w,Commute firstBlock (V w)) := by
  let : @ContinuousStar (Matrix (ι ⊕ ι) (ι ⊕ ι) R) (@UniformSpace.toTopologicalSpace _
      (@PseudoMetricSpace.toUniformSpace _ (@SeminormedRing.toPseudoMetricSpace _
        (@NormedRing.toSeminormedRing _ Matrix.linftyOpNormedRing)))) inferInstance :=
    inferInstanceAs (@ContinuousStar (Matrix (ι ⊕ ι) (ι ⊕ ι) R) instTopologicalSpaceMatrix inferInstance)
  let F := hyperbolicProjectionFamily f
  have hF (w : I × Z) : F w*F w=F w := hyperbolicProjection_sq (f w) (hf w)
  have hFJ (w : I × Z) : star (F w)*freeHyperbolicPairing=freeHyperbolicPairing*F w := by
    change (hyperbolicProjection (f w))ᴴ*freeHyperbolicPairing=freeHyperbolicPairing*hyperbolicProjection (f w)
    simp [hyperbolicProjection,freeHyperbolicPairing,fromBlocks_conjTranspose,fromBlocks_multiply]
  have hFE (w : I × Z) : Commute firstBlock (F w) := by
    change firstBlock*hyperbolicProjection (f w)=hyperbolicProjection (f w)*firstBlock
    simp [firstBlock,hyperbolicProjection,fromBlocks_multiply]
  obtain ⟨U,V,hUV,hU,hUJ,h0,hc,hUE⟩ := exists_hermitian_projection_transport_commuting F hF
    freeHyperbolicPairing hFJ firstBlock hFE
  refine ⟨U,V,hUV,hU,hUJ,h0,?_,hUE,?_⟩
  · intro z hz t
    exact hc z (fun t => congrArg hyperbolicProjection (hz t)) t
  · intro w
    have h := (hUE w).eq
    change firstBlock*V w=V w*firstBlock
    calc
      _ = (V w*U w)*firstBlock*V w := by rw [(hUV w).2,one_mul]
      _ = V w*(U w*firstBlock)*V w := by rw [mul_assoc (V w)]
      _ = V w*(firstBlock*U w)*V w := by rw [← h]
      _ = _ := by rw [← mul_assoc (V w) firstBlock (U w),mul_assoc (V w*firstBlock), (hUV w).1,mul_one]

end HyperbolicTransport

section Blocks

variable {X R ι κ : Type*} [TopologicalSpace X] [NormedRing R] [StarRing R]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def blockFamily (A : C(X,Matrix ι ι R)) (B : C(X,Matrix κ κ R)) : C(X,Matrix (ι ⊕ κ) (ι ⊕ κ) R) where
  toFun x := fromBlocks (A x) 0 0 (B x)
  continuous_toFun := by
    apply continuous_matrix
    intro i j
    rcases i with i|i <;> rcases j with j|j
    · exact A.continuous.matrix_elem i j
    · exact continuous_const
    · exact continuous_const
    · exact B.continuous.matrix_elem i j

omit [StarRing R] in
theorem blockFamily_inverse (U V : C(X,Matrix ι ι R)) (U' V' : C(X,Matrix κ κ R))
    (h : ∀ x,U x*V x=1 ∧ V x*U x=1) (h' : ∀ x,U' x*V' x=1 ∧ V' x*U' x=1) (x : X) :
    blockFamily U U' x*blockFamily V V' x=1 ∧ blockFamily V V' x*blockFamily U U' x=1 := by
  change fromBlocks (U x) 0 0 (U' x)*fromBlocks (V x) 0 0 (V' x)=1 ∧
    fromBlocks (V x) 0 0 (V' x)*fromBlocks (U x) 0 0 (U' x)=1
  simp [fromBlocks_multiply,(h x).1,(h x).2,(h' x).1,(h' x).2]

omit [DecidableEq ι] [DecidableEq κ] in
theorem blockFamily_unitary (U : C(X,Matrix ι ι R)) (U' : C(X,Matrix κ κ R))
    (J : Matrix ι ι R) (K : Matrix κ κ R)
    (h : ∀ x,star (U x)*J*U x=J) (h' : ∀ x,star (U' x)*K*U' x=K) (x : X) :
    star (blockFamily U U' x)*blockPair J K*blockFamily U U' x=blockPair J K := by
  change (fromBlocks (U x) 0 0 (U' x))ᴴ*fromBlocks J 0 0 K*fromBlocks (U x) 0 0 (U' x)=_
  have ha : (U x)ᴴ*J*U x=J := h x
  have hb : (U' x)ᴴ*K*U' x=K := h' x
  simp [fromBlocks_conjTranspose,fromBlocks_multiply,ha,hb,blockPair]

omit [StarRing R] [DecidableEq ι] [DecidableEq κ] in
theorem blockFamily_transport (U : C(X,Matrix ι ι R)) (U' : C(X,Matrix κ κ R))
    (P Q : C(X,Matrix ι ι R)) (P' Q' : C(X,Matrix κ κ R))
    (h : ∀ x,U x*P x=Q x*U x) (h' : ∀ x,U' x*P' x=Q' x*U' x) (x : X) :
    blockFamily U U' x*blockFamily P P' x=blockFamily Q Q' x*blockFamily U U' x := by
  change fromBlocks (U x) 0 0 (U' x)*fromBlocks (P x) 0 0 (P' x)=_
  change _=fromBlocks (Q x) 0 0 (Q' x)*fromBlocks (U x) 0 0 (U' x)
  simp [fromBlocks_multiply,h,h']

end Blocks

section ProjectedBlocks

variable {R ι κ : Type*} [NormedRing R] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

theorem projectedUnitary_block (u p : Matrix ι ι R) (v q : Matrix κ κ R) :
    projectedUnitary (fromBlocks u 0 0 v) (fromBlocks p 0 0 q)=
      fromBlocks (projectedUnitary u p) 0 0 (projectedUnitary v q) := by
  unfold projectedUnitary
  rw [fromBlocks_multiply,← fromBlocks_one]
  apply Matrix.ext
  intro i j
  rcases i with i|i <;> rcases j with j|j <;> simp [Matrix.one_apply]

theorem projectedUnitary_one (p : Matrix ι ι R) : projectedUnitary 1 p=1 := by
  simp [projectedUnitary]

theorem projectedUnitary_zero (u : Matrix ι ι R) : projectedUnitary u 0=1 := by
  simp [projectedUnitary]

theorem projectedUnitary_block_mul (u p : Matrix ι ι R) (v q : Matrix κ κ R) :
    projectedUnitary (fromBlocks u 0 0 v) (fromBlocks p 0 0 q)=
      fromBlocks (projectedUnitary u p) 0 0 1*fromBlocks 1 0 0 (projectedUnitary v q) := by
  rw [projectedUnitary_block]
  simp [fromBlocks_multiply]

theorem separate_blocks_commute (u : Matrix ι ι R) (v : Matrix κ κ R) :
    Commute (fromBlocks u 0 0 (1:Matrix κ κ R)) (fromBlocks (1:Matrix ι ι R) 0 0 v) := by
  change fromBlocks u 0 0 1*fromBlocks 1 0 0 v=fromBlocks 1 0 0 v*fromBlocks u 0 0 1
  simp [fromBlocks_multiply]

end ProjectedBlocks

section Conjugation

variable {D X : Type*} [NormedRing D] [TopologicalSpace X]

def fixedConjugationFamily (S : D) (F : C(X,D)) : C(X,D) :=
  ⟨fun x => S*F x*S,(continuous_const.mul F.continuous).mul continuous_const⟩

theorem fixedConjugation_mul (S : D) (hS : S*S=1) (a b : D) :
    (S*a*S)*(S*b*S)=S*(a*b)*S := by
  calc
    _=S*a*(S*S)*b*S := by noncomm_ring
    _=_ := by rw [hS,mul_one,mul_assoc S a b]

theorem fixedConjugation_one (S : D) (hS : S*S=1) : S*1*S=1 := by rw [mul_one,hS]

theorem projectedUnitary_fixedConjugation (S : D) (hS : S*S=1) (u p : D) :
    projectedUnitary (S*u*S) (S*p*S)=S*projectedUnitary u p*S := by
  rw [projectedUnitary,fixedConjugation_mul S hS,projectedUnitary]
  calc
    _ = S*(u*p)*S+S*1*S-S*p*S := by rw [mul_one,hS]
    _ = _ := by noncomm_ring

theorem fixedConjugation_commute (S : D) (hS : S*S=1) {u v : D} (h : Commute u v) :
    Commute (S*u*S) (S*v*S) := by
  change (S*u*S)*(S*v*S)=(S*v*S)*(S*u*S)
  rw [fixedConjugation_mul S hS,fixedConjugation_mul S hS,h.eq]

variable [StarRing D]

theorem fixedConjugation_unitary (S J : D) (hSJ : star S*J*S=J)
    (u : D) (hu : star u*J*u=J) : star (S*u*S)*J*(S*u*S)=J := by
  calc
    _ = star S*(star u*(star S*J*S)*u)*S := by simp only [star_mul]; noncomm_ring
    _ = _ := by rw [hSJ,hu,hSJ]

end Conjugation

section LineCylinder

variable {D : Type*} [NormedRing D] [NormedAlgebra ℂ D] [StarRing D]
  [StarModule ℂ D] [ContinuousStar D]

def cylinderOfSquare {E : Type*} [NormedAddCommGroup E] (f : C(I × I,E)) (h : ∀ t,f (t,0)=f (t,1)) :
    C(I × LoopCircle,E) :=
  ⟨fun w => closedLoopFamily f h w.1 w.2,continuous_eval.comp
    (((continuous_closedLoopFamily f h).comp continuous_fst).prodMk continuous_snd)⟩

theorem cylinderOfSquare_apply {E : Type*} [NormedAddCommGroup E] (f : C(I × I,E))
    (h : ∀ t,f (t,0)=f (t,1)) (s t : I) :
    cylinderOfSquare f h (s,(t:ℝ))=f (s,t) := closedLoopFamily_apply f h s t

omit [StarRing D] [StarModule ℂ D] [ContinuousStar D] in
theorem squareLineLiftTransport_left (p : D) {δ : ℝ} (hδ : 0<δ) (t : I) :
    squareLineLiftTransport p hδ (t,0)=1 := by
  change supportedMatrix (squareLineTransport hδ (t,0)) p=1
  rw [squareLineTransport_left,supportedMatrix_one]

omit [StarRing D] [StarModule ℂ D] [ContinuousStar D] in
theorem squareLineLiftTransport_right (p : D) {δ : ℝ} (hδ : 0<δ) (t : I) :
    squareLineLiftTransport p hδ (t,1)=1 := by
  change supportedMatrix (squareLineTransport hδ (t,1)) p=1
  rw [squareLineTransport_right,supportedMatrix_one]

omit [StarRing D] [StarModule ℂ D] [ContinuousStar D] in
theorem squareLineLiftTransportInv_closed (p : D) (hp : p*p=p) {δ : ℝ} (hδ : 0<δ) (t : I) :
    squareLineLiftTransportInv p hδ (t,0)=squareLineLiftTransportInv p hδ (t,1) := by
  have h₀ := (squareLineLiftTransport_inverse p hp hδ (t,0)).1
  have h₁ := (squareLineLiftTransport_inverse p hp hδ (t,1)).1
  rw [squareLineLiftTransport_left,one_mul] at h₀
  rw [squareLineLiftTransport_right,one_mul] at h₁
  exact h₀.trans h₁.symm

def lineLiftCylinderTransport (p : D) {δ : ℝ} (hδ : 0<δ) : C(I × LoopCircle,Matrix ScalarIndex ScalarIndex D) :=
  cylinderOfSquare (squareLineLiftTransport p hδ)
    (fun t => (squareLineLiftTransport_left p hδ t).trans (squareLineLiftTransport_right p hδ t).symm)

def lineLiftCylinderTransportInv (p : D) (hp : p*p=p) {δ : ℝ} (hδ : 0<δ) : C(I × LoopCircle,Matrix ScalarIndex ScalarIndex D) :=
  cylinderOfSquare (squareLineLiftTransportInv p hδ) (squareLineLiftTransportInv_closed p hp hδ)

omit [StarRing D] [StarModule ℂ D] [ContinuousStar D] in
theorem lineLiftCylinderTransport_apply (p : D) {δ : ℝ} (hδ : 0<δ) (s t : I) :
    lineLiftCylinderTransport p hδ (s,(t:ℝ))=squareLineLiftTransport p hδ (s,t) :=
  cylinderOfSquare_apply _ _ s t

omit [StarRing D] [StarModule ℂ D] [ContinuousStar D] in
theorem lineLiftCylinderTransportInv_apply (p : D) (hp : p*p=p) {δ : ℝ} (hδ : 0<δ) (s t : I) :
    lineLiftCylinderTransportInv p hp hδ (s,(t:ℝ))=squareLineLiftTransportInv p hδ (s,t) :=
  cylinderOfSquare_apply _ _ s t

omit [StarRing D] [StarModule ℂ D] [ContinuousStar D] in
theorem lineLiftCylinderTransport_inverse (p : D) (hp : p*p=p) {δ : ℝ} (hδ : 0<δ) (w : I × LoopCircle) :
    lineLiftCylinderTransport p hδ w*lineLiftCylinderTransportInv p hp hδ w=1 ∧
      lineLiftCylinderTransportInv p hp hδ w*lineLiftCylinderTransport p hδ w=1 := by
  rcases w with ⟨s,z⟩
  obtain ⟨t,rfl⟩ := loopCircle_surjective z
  rw [lineLiftCylinderTransport_apply p hδ s t,lineLiftCylinderTransportInv_apply p hp hδ s t]
  exact squareLineLiftTransport_inverse p hp hδ (s,t)

omit [ContinuousStar D] in
theorem lineLiftCylinderTransport_unitary (p J : D) (hp : p*p=p) (hpJ : star p*J=J*p)
    {δ : ℝ} (hδ : 0<δ) (w : I × LoopCircle) :
    star (lineLiftCylinderTransport p hδ w)*lineLiftPairing J*lineLiftCylinderTransport p hδ w=lineLiftPairing J := by
  rcases w with ⟨s,z⟩
  obtain ⟨t,rfl⟩ := loopCircle_surjective z
  rw [lineLiftCylinderTransport_apply p hδ s t]
  exact squareLineLiftTransport_unitary p J hp hpJ hδ (s,t)

omit [StarRing D] [StarModule ℂ D] [ContinuousStar D] in
theorem lineLiftCylinderTransport_transports (p : D) (hp : p*p=p) {δ : ℝ} (hδ : 0<δ) (w : I × LoopCircle) :
    lineLiftCylinderTransport p hδ w*lineLiftBase p=
      sphereCylinder (sphereLineLift p hδ) w*lineLiftCylinderTransport p hδ w := by
  rcases w with ⟨s,z⟩
  obtain ⟨t,rfl⟩ := loopCircle_surjective z
  rw [lineLiftCylinderTransport_apply p hδ s t,sphereCylinder_apply (sphereLineLift p hδ) s t]
  exact squareLineLiftTransport_transports p hp hδ (s,t)

omit [StarRing D] [StarModule ℂ D] [ContinuousStar D] in
theorem lineLiftCylinderTransport_bottom (p : D) {δ : ℝ} (hδ : 0<δ) (z : LoopCircle) :
    lineLiftCylinderTransport p hδ (0,z)=1 := by
  obtain ⟨t,rfl⟩ := loopCircle_surjective z
  rw [lineLiftCylinderTransport_apply p hδ 0 t]
  exact squareLineLiftTransport_bottom p hδ t

omit [StarRing D] [StarModule ℂ D] [ContinuousStar D] in
theorem lineLiftCylinderTransport_clutch (p : D) (hp : p*p=p) {δ : ℝ} (hδ : 0<δ) (t : I) :
    projectedUnitary (lineLiftCylinderTransport p hδ (1,(t:ℝ))) (lineLiftBase p)=
      1+(star (Cut.loop (squareX t))-1) • lineLiftBase p := by
  rw [lineLiftCylinderTransport_apply p hδ 1 t]
  exact squareLineLiftTransport_clutch p hp hδ t

end LineCylinder

section FlatLine

open Cut (Sphere)
open BottPeriodicity

variable {R d ι X : Type*} [NormedRing R] [TopologicalSpace X]
  [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]

def flatMatrixFamily (F : C(X,Matrix d d (Matrix ι ι R))) : C(X,Matrix (d×ι) (d×ι) R) where
  toFun x := Matrix.comp d d ι ι R (F x)
  continuous_toFun := continuous_matrix fun i j => (F.continuous.matrix_elem i.1 j.1).matrix_elem i.2 j.2

variable [NormedAlgebra ℂ R] [StarRing R] [StarModule ℂ R] [ContinuousStar R]

def flatLineCylinderProjection (p : Matrix ι ι R) {δ : ℝ} (hδ : 0<δ) : C(I×LoopCircle,Matrix (ScalarIndex×ι) (ScalarIndex×ι) R) :=
  flatMatrixFamily (sphereCylinder (sphereLineLift p hδ))

def flatLineCylinderTransport (p : Matrix ι ι R) {δ : ℝ} (hδ : 0<δ) : C(I×LoopCircle,Matrix (ScalarIndex×ι) (ScalarIndex×ι) R) :=
  flatMatrixFamily (lineLiftCylinderTransport p hδ)

def flatLineCylinderTransportInv (p : Matrix ι ι R) (hp : p*p=p) {δ : ℝ} (hδ : 0<δ) : C(I×LoopCircle,Matrix (ScalarIndex×ι) (ScalarIndex×ι) R) :=
  flatMatrixFamily (lineLiftCylinderTransportInv p hp hδ)

def flatLineBase (p : Matrix ι ι R) : Matrix (ScalarIndex×ι) (ScalarIndex×ι) R :=
  Matrix.comp ScalarIndex ScalarIndex ι ι R (lineLiftBase p)

omit [StarRing R] [StarModule ℂ R] [ContinuousStar R] in
theorem flatLineCylinderProjection_boundary (p : Matrix ι ι R) {δ : ℝ} (hδ : 0<δ) (z : LoopCircle) :
    flatLineCylinderProjection p hδ (0,z)=flatLineBase p ∧ flatLineCylinderProjection p hδ (1,z)=flatLineBase p := by
  constructor
  · change Matrix.comp _ _ _ _ _ (sphereCylinder (sphereLineLift p hδ) (0,z))=flatLineBase p
    rw [sphereCylinder_bottom,sphereLineLift_infty]
    rfl
  · change Matrix.comp _ _ _ _ _ (sphereCylinder (sphereLineLift p hδ) (1,z))=flatLineBase p
    rw [sphereCylinder_top,sphereLineLift_infty]
    rfl

omit [StarRing R] [StarModule ℂ R] [ContinuousStar R] in
theorem flatLineCylinderTransport_inverse (p : Matrix ι ι R) (hp : p*p=p) {δ : ℝ} (hδ : 0<δ) (w : I×LoopCircle) :
    flatLineCylinderTransport p hδ w*flatLineCylinderTransportInv p hp hδ w=1 ∧
      flatLineCylinderTransportInv p hp hδ w*flatLineCylinderTransport p hδ w=1 := by
  let e := Matrix.compRingEquiv ScalarIndex ι R
  change e (lineLiftCylinderTransport p hδ w)*e (lineLiftCylinderTransportInv p hp hδ w)=1 ∧
    e (lineLiftCylinderTransportInv p hp hδ w)*e (lineLiftCylinderTransport p hδ w)=1
  have h := lineLiftCylinderTransport_inverse p hp hδ w
  exact ⟨by simpa only [map_mul,map_one] using congrArg (Matrix.compRingEquiv ScalarIndex ι R) h.1,
    by simpa only [map_mul,map_one] using congrArg (Matrix.compRingEquiv ScalarIndex ι R) h.2⟩

omit [ContinuousStar R] in
theorem flatLineCylinderTransport_unitary (p J : Matrix ι ι R) (hp : p*p=p) (hpJ : pᴴ*J=J*p)
    {δ : ℝ} (hδ : 0<δ) (w : I×LoopCircle) :
    star (flatLineCylinderTransport p hδ w)*flatLineLiftPairing J*flatLineCylinderTransport p hδ w=flatLineLiftPairing J := by
  have h := lineLiftCylinderTransport_unitary p J hp hpJ hδ w
  change (lineLiftCylinderTransport p hδ w)ᴴ*lineLiftPairing J*lineLiftCylinderTransport p hδ w=lineLiftPairing J at h
  change (Matrix.comp ScalarIndex ScalarIndex ι ι R (lineLiftCylinderTransport p hδ w))ᴴ*
    Matrix.comp ScalarIndex ScalarIndex ι ι R (lineLiftPairing J)*Matrix.comp ScalarIndex ScalarIndex ι ι R (lineLiftCylinderTransport p hδ w)=
      Matrix.comp ScalarIndex ScalarIndex ι ι R (lineLiftPairing J)
  have he := congrArg (Matrix.comp ScalarIndex ScalarIndex ι ι R) h
  simpa only [comp_mul_rect,comp_conjTranspose_rect] using he

omit [StarRing R] [StarModule ℂ R] [ContinuousStar R] in
theorem flatLineCylinderTransport_transports (p : Matrix ι ι R) (hp : p*p=p) {δ : ℝ} (hδ : 0<δ) (w : I×LoopCircle) :
    flatLineCylinderTransport p hδ w*flatLineBase p=flatLineCylinderProjection p hδ w*flatLineCylinderTransport p hδ w := by
  change Matrix.comp ScalarIndex ScalarIndex ι ι R (lineLiftCylinderTransport p hδ w)*
    Matrix.comp ScalarIndex ScalarIndex ι ι R (lineLiftBase p)=
      Matrix.comp ScalarIndex ScalarIndex ι ι R (sphereCylinder (sphereLineLift p hδ) w)*
      Matrix.comp ScalarIndex ScalarIndex ι ι R (lineLiftCylinderTransport p hδ w)
  have h := lineLiftCylinderTransport_transports p hp hδ w
  simpa only [comp_mul_rect] using congrArg (Matrix.comp ScalarIndex ScalarIndex ι ι R) h

omit [StarRing R] [StarModule ℂ R] [ContinuousStar R] in
theorem flatLineCylinderTransport_bottom (p : Matrix ι ι R) {δ : ℝ} (hδ : 0<δ) (z : LoopCircle) :
    flatLineCylinderTransport p hδ (0,z)=1 := by
  change Matrix.compRingEquiv ScalarIndex ι R (lineLiftCylinderTransport p hδ (0,z))=1
  have h := lineLiftCylinderTransport_bottom p hδ z
  simpa only [map_one] using congrArg (Matrix.compRingEquiv ScalarIndex ι R) h

omit [StarRing R] [StarModule ℂ R] [ContinuousStar R] in
theorem flatLineCylinderTransport_clutch (p : Matrix ι ι R) (hp : p*p=p) {δ : ℝ} (hδ : 0<δ) (t : I) :
    projectedUnitary (flatLineCylinderTransport p hδ (1,(t:ℝ))) (flatLineBase p)=
      1+(star (Cut.loop (squareX t))-1) • flatLineBase p := by
  have h := congrArg (Matrix.compRingEquiv ScalarIndex ι R) (lineLiftCylinderTransport_clutch p hp hδ t)
  simp only [projectedUnitary,map_sub,map_add,map_mul,map_one] at h
  exact h

end FlatLine

section TransportData

variable {D : Type*} [NormedRing D] [StarRing D]

structure CylinderTransport (P J : D) (F : C(I×LoopCircle,D)) where
  U : C(I×LoopCircle,D)
  V : C(I×LoopCircle,D)
  inverse : ∀ w : I×LoopCircle,U w*V w=1 ∧ V w*U w=1
  transports : ∀ w : I×LoopCircle,U w*P=F w*U w
  unitary : ∀ w : I×LoopCircle,star (U w)*J*U w=J
  bottom : ∀ z : LoopCircle,U (0,z)=1

namespace CylinderTransport

def constant (P J : D) : CylinderTransport P J (ContinuousMap.const (I×LoopCircle) P) where
  U := ContinuousMap.const _ 1
  V := ContinuousMap.const _ 1
  inverse := by intro w; simp
  transports := by intro w; simp
  unitary := by intro w; simp
  bottom := by intro z; rfl

def conjugate {P J : D} {F : C(I×LoopCircle,D)} (a : CylinderTransport P J F)
    (S : D) (hS : S*S=1) (hSJ : star S*J*S=J) : CylinderTransport (S*P*S) J (fixedConjugationFamily S F) where
  U := fixedConjugationFamily S a.U
  V := fixedConjugationFamily S a.V
  inverse w := by
    constructor
    · change (S*a.U w*S)*(S*a.V w*S)=1
      rw [fixedConjugation_mul S hS,(a.inverse w).1,fixedConjugation_one S hS]
    · change (S*a.V w*S)*(S*a.U w*S)=1
      rw [fixedConjugation_mul S hS,(a.inverse w).2,fixedConjugation_one S hS]
  transports w := by
    change (S*a.U w*S)*(S*P*S)=(S*F w*S)*(S*a.U w*S)
    rw [fixedConjugation_mul S hS,fixedConjugation_mul S hS,a.transports]
  unitary w := fixedConjugation_unitary S J hSJ (a.U w) (a.unitary w)
  bottom z := by
    change S*a.U (0,z)*S=1
    rw [a.bottom,fixedConjugation_one S hS]
variable {P J : D} {F : C(I×LoopCircle,D)}

theorem top_commute (a : CylinderTransport P J F) (ht : ∀ z,F (1,z)=P) (z : LoopCircle) : Commute (a.U (1,z)) P := by
  change a.U (1,z)*P=P*a.U (1,z)
  rw [a.transports,ht]

section Clutch

variable [NormedAlgebra ℝ D] [CompleteSpace D] [StarModule ℝ D] [ContinuousStar D]

def clutch (a : CylinderTransport P J F) (hP : P*P=P) (hPJ : star P*J=J*P)
    (hJ : star J=J) (hJJ : J*J=1) (ht : ∀ z,F (1,z)=P) : RelativePair (ContinuousMap.const LoopCircle J) :=
  clutchPair P J hP hPJ a.U a.V a.inverse (a.top_commute ht) a.unitary hJ hJJ

omit [NormedAlgebra ℝ D] [CompleteSpace D] [StarModule ℝ D] in
theorem clutch_u (a : CylinderTransport P J F) (hP : P*P=P) (hPJ : star P*J=J*P)
    (hJ : star J=J) (hJJ : J*J=1) (ht : ∀ z,F (1,z)=P) (z : LoopCircle) :
    (a.clutch hP hPJ hJ hJJ ht).u z=projectedUnitary (a.U (1,z)) P := rfl

end Clutch

end CylinderTransport

section MatrixBlock

variable {R ι κ : Type*} [NormedRing R] [StarRing R] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]

variable {P J : Matrix ι ι R} {F : C(I×LoopCircle,Matrix ι ι R)}
    {Q K : Matrix κ κ R} {F' : C(I×LoopCircle,Matrix κ κ R)}

def CylinderTransport.block (a : CylinderTransport P J F) (b : CylinderTransport Q K F') :
    CylinderTransport (blockPair P Q) (blockPair J K) (blockFamily F F') where
  U := blockFamily a.U b.U
  V := blockFamily a.V b.V
  inverse := blockFamily_inverse a.U a.V b.U b.V a.inverse b.inverse
  transports w := by
    change fromBlocks (a.U w) 0 0 (b.U w)*fromBlocks P 0 0 Q=
      fromBlocks (F w) 0 0 (F' w)*fromBlocks (a.U w) 0 0 (b.U w)
    simp [fromBlocks_multiply,a.transports,b.transports]
  unitary := blockFamily_unitary a.U b.U J K a.unitary b.unitary
  bottom z := by
    change fromBlocks (a.U (0,z)) 0 0 (b.U (0,z))=1
    simp [a.bottom,b.bottom]

end MatrixBlock

end TransportData

section PairBlocks

variable {R ι κ : Type*} [NormedRing R] [StarRing R] [ContinuousStar R]
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

open RelativePair

def blockRelativePair {J : Matrix ι ι R} {K : Matrix κ κ R}
    (a : RelativePair (ContinuousMap.const LoopCircle J))
    (b : RelativePair (ContinuousMap.const LoopCircle K)) :
    RelativePair (ContinuousMap.const LoopCircle (blockPair J K)) := by
  refine ⟨(blockFamily a.u b.u,blockFamily a.v b.v),?_,?_,?_⟩
  · apply ContinuousMap.ext
    intro z
    have ha : a.u z*a.v z=1 ∧ a.v z*a.u z=1 :=
      ⟨congrArg (fun f : C(LoopCircle,Matrix ι ι R) => f z) a.uv,
       congrArg (fun f : C(LoopCircle,Matrix ι ι R) => f z) a.vu⟩
    have hb : b.u z*b.v z=1 ∧ b.v z*b.u z=1 :=
      ⟨congrArg (fun f : C(LoopCircle,Matrix κ κ R) => f z) b.uv,
       congrArg (fun f : C(LoopCircle,Matrix κ κ R) => f z) b.vu⟩
    change fromBlocks (a.u z) 0 0 (b.u z)*fromBlocks (a.v z) 0 0 (b.v z)=1
    simp [fromBlocks_multiply,ha.1,hb.1]
  · apply ContinuousMap.ext
    intro z
    have ha : a.v z*a.u z=1 := congrArg (fun f : C(LoopCircle,Matrix ι ι R) => f z) a.vu
    have hb : b.v z*b.u z=1 := congrArg (fun f : C(LoopCircle,Matrix κ κ R) => f z) b.vu
    change fromBlocks (a.v z) 0 0 (b.v z)*fromBlocks (a.u z) 0 0 (b.u z)=1
    simp [fromBlocks_multiply,ha,hb]
  · apply ContinuousMap.ext
    intro z
    have ha : (a.u z)ᴴ*J*a.u z=J := congrArg (fun f : C(LoopCircle,Matrix ι ι R) => f z) a.unitary
    have hb : (b.u z)ᴴ*K*b.u z=K := congrArg (fun f : C(LoopCircle,Matrix κ κ R) => f z) b.unitary
    change (fromBlocks (a.u z) 0 0 (b.u z))ᴴ*blockPair J K*fromBlocks (a.u z) 0 0 (b.u z)=blockPair J K
    simp [fromBlocks_conjTranspose,fromBlocks_multiply,blockPair,ha,hb]

theorem blockRelativePair_separate {J : Matrix ι ι R} {K : Matrix κ κ R}
    (a : RelativePair (ContinuousMap.const LoopCircle J)) (b : RelativePair (ContinuousMap.const LoopCircle K)) :
    blockRelativePair a b=RelativePair.mul
      (blockRelativePair a (RelativePair.one (ContinuousMap.const LoopCircle K)))
      (blockRelativePair (RelativePair.one (ContinuousMap.const LoopCircle J)) b) := by
  apply RelativePair.ext_u
  apply ContinuousMap.ext
  intro z
  change fromBlocks (a.u z) 0 0 (b.u z)=fromBlocks (a.u z) 0 0 1*fromBlocks 1 0 0 (b.u z)
  simp [fromBlocks_multiply]

end PairBlocks

section PairConjugation

variable {D : Type*} [NormedRing D] [StarRing D] [ContinuousStar D]

def conjugateRelativePair {J : D} (a : RelativePair (ContinuousMap.const LoopCircle J))
    (S : D) (hS : S*S=1) (hSJ : star S*J*S=J) : RelativePair (ContinuousMap.const LoopCircle J) := by
  refine ⟨(fixedConjugationFamily S a.u,fixedConjugationFamily S a.v),?_,?_,?_⟩
  · apply ContinuousMap.ext
    intro z
    have ha : a.u z*a.v z=1 := congrArg (fun f : C(LoopCircle,D) => f z) a.uv
    change (S*a.u z*S)*(S*a.v z*S)=1
    rw [fixedConjugation_mul S hS,ha,fixedConjugation_one S hS]
  · apply ContinuousMap.ext
    intro z
    have ha : a.v z*a.u z=1 := congrArg (fun f : C(LoopCircle,D) => f z) a.vu
    change (S*a.v z*S)*(S*a.u z*S)=1
    rw [fixedConjugation_mul S hS,ha,fixedConjugation_one S hS]
  · apply ContinuousMap.ext
    intro z
    have ha : star (a.u z)*J*a.u z=J := congrArg (fun f : C(LoopCircle,D) => f z) a.unitary
    exact fixedConjugation_unitary S J hSJ (a.u z) ha

theorem conjugateRelativePair_mul {J : D} (a b : RelativePair (ContinuousMap.const LoopCircle J))
    (S : D) (hS : S*S=1) (hSJ : star S*J*S=J) :
    conjugateRelativePair (RelativePair.mul a b) S hS hSJ =
      RelativePair.mul (conjugateRelativePair a S hS hSJ) (conjugateRelativePair b S hS hSJ) := by
  apply RelativePair.ext_u
  apply ContinuousMap.ext
  intro z
  change S*(a.u z*b.u z)*S=(S*a.u z*S)*(S*b.u z*S)
  exact (fixedConjugation_mul S hS _ _).symm

end PairConjugation

section StablePath

variable {R ι κ μ : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    [StarRing R] [StarModule ℝ R] [ContinuousStar R]
    [Fintype ι] [Fintype κ] [Fintype μ] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ]

abbrev StableClutchIndex (ι κ μ : Type*) := (ι⊕κ)⊕(ι⊕μ)

def stableClutchPairing (J : Matrix ι ι R) (K : Matrix κ κ R) (L : Matrix μ μ R) :
    Matrix (StableClutchIndex ι κ μ) (StableClutchIndex ι κ μ) R := blockPair (blockPair J K) (blockPair J L)

variable {J : Matrix ι ι R} {K : Matrix κ κ R} {L : Matrix μ μ R}

variable (S : Matrix (StableClutchIndex ι κ μ) (StableClutchIndex ι κ μ) R)
  (hS : S*S=1) (hSJ : star S*stableClutchPairing J K L*S=stableClutchPairing J K L)

def paddedLinePair (x : RelativePair (ContinuousMap.const LoopCircle J)) :
    RelativePair (ContinuousMap.const LoopCircle (stableClutchPairing J K L)) :=
  conjugateRelativePair (blockRelativePair (blockRelativePair x (RelativePair.one (ContinuousMap.const LoopCircle K)))
    (RelativePair.one (ContinuousMap.const LoopCircle (blockPair J L)))) S hS hSJ

def paddedSourceHyperbolicPair (y : RelativePair (ContinuousMap.const LoopCircle K)) :
    RelativePair (ContinuousMap.const LoopCircle (stableClutchPairing J K L)) :=
  conjugateRelativePair (blockRelativePair (blockRelativePair (RelativePair.one (ContinuousMap.const LoopCircle J)) y)
    (RelativePair.one (ContinuousMap.const LoopCircle (blockPair J L)))) S hS hSJ

def paddedTargetHyperbolicPair (z : RelativePair (ContinuousMap.const LoopCircle L)) :
    RelativePair (ContinuousMap.const LoopCircle (stableClutchPairing J K L)) :=
  blockRelativePair (RelativePair.one (ContinuousMap.const LoopCircle (blockPair J K)))
    (blockRelativePair (RelativePair.one (ContinuousMap.const LoopCircle J)) z)
variable {P : Matrix ι ι R} {Q : Matrix κ κ R} {T : Matrix μ μ R}
  {f : C(I×LoopCircle,Matrix ι ι R)} {g : C(I×LoopCircle,Matrix κ κ R)} {h : C(I×LoopCircle,Matrix μ μ R)}

def stableSourceTransport (a : CylinderTransport P J f) (b : CylinderTransport Q K g) :
    CylinderTransport (leftBlock (blockPair P Q)) (stableClutchPairing J K L)
      (blockFamily (blockFamily f g) (ContinuousMap.const (I×LoopCircle) 0)) :=
  (a.block b).block (CylinderTransport.constant (0 : Matrix (ι⊕μ) (ι⊕μ) R) (blockPair J L))

def stableTargetTransport (c : CylinderTransport T L h) :
    CylinderTransport (rightBlock (blockPair P T)) (stableClutchPairing J K L)
      (blockFamily (ContinuousMap.const (I×LoopCircle) 0) (blockFamily (ContinuousMap.const (I×LoopCircle) P) h)) :=
  (CylinderTransport.constant (0 : Matrix (ι⊕κ) (ι⊕κ) R) (blockPair J K)).block
    ((CylinderTransport.constant P J).block c)

theorem stableClutch_path (a : CylinderTransport P J f) (b : CylinderTransport Q K g) (c : CylinderTransport T L h)
    (x : RelativePair (ContinuousMap.const LoopCircle J)) (y : RelativePair (ContinuousMap.const LoopCircle K))
    (z : RelativePair (ContinuousMap.const LoopCircle L))
    (hx : ∀ t,x.u t=projectedUnitary (a.U (1,t)) P)
    (hy : ∀ t,y.u t=projectedUnitary (b.U (1,t)) Q)
    (hz : ∀ t,z.u t=projectedUnitary (c.U (1,t)) T)
    (hBase : S*leftBlock (blockPair P Q)*S=rightBlock (ι:=ι⊕κ) (blockPair P T))
    (hP : (rightBlock (ι:=ι⊕κ) (blockPair P T))*(rightBlock (ι:=ι⊕κ) (blockPair P T))=rightBlock (ι:=ι⊕κ) (blockPair P T))
    (hJ : star (stableClutchPairing J K L)=stableClutchPairing J K L)
    (hJJ : stableClutchPairing J K L*stableClutchPairing J K L=1)
    (hPJ : star (rightBlock (ι:=ι⊕κ) (blockPair P T))*stableClutchPairing J K L=
      stableClutchPairing J K L*rightBlock (ι:=ι⊕κ) (blockPair P T))
    (F : C(I×(I×LoopCircle),Matrix (StableClutchIndex ι κ μ) (StableClutchIndex ι κ μ) R))
    (hF : ∀ w,F w*F w=F w) (hFJ : ∀ w,star (F w)*stableClutchPairing J K L=stableClutchPairing J K L*F w)
    (hbottom : ∀ s t,F (s,0,t)=rightBlock (ι:=ι⊕κ) (blockPair P T))
    (htop : ∀ s t,F (s,1,t)=rightBlock (ι:=ι⊕κ) (blockPair P T))
    (hF0 : ∀ w,F (0,w)=blockFamily (ContinuousMap.const (I×LoopCircle) 0) (blockFamily (ContinuousMap.const (I×LoopCircle) P) h) w)
    (hF1 : ∀ w,F (1,w)=S*blockFamily (blockFamily f g) (ContinuousMap.const (I×LoopCircle) 0) w*S) :
    Nonempty (Path (RelativePair.mul (paddedLinePair (K:=K) (L:=L) S hS hSJ x)
      (paddedSourceHyperbolicPair (J:=J) (L:=L) S hS hSJ y)) (paddedTargetHyperbolicPair (J:=J) (K:=K) z)) := by
  let D := Matrix (StableClutchIndex ι κ μ) (StableClutchIndex ι κ μ) R
  let : @ContinuousStar D (@UniformSpace.toTopologicalSpace _
      (@PseudoMetricSpace.toUniformSpace _ (@SeminormedRing.toPseudoMetricSpace _
        (@NormedRing.toSeminormedRing _ Matrix.linftyOpNormedRing)))) inferInstance :=
    inferInstanceAs (@ContinuousStar D instTopologicalSpaceMatrix inferInstance)
  let A := (stableSourceTransport (L:=L) a b).conjugate S hS hSJ
  let B := stableTargetTransport (P:=P) (J:=J) (K:=K) c
  let P₀ := rightBlock (ι:=ι⊕κ) (blockPair P T)
  let J₀ := stableClutchPairing J K L
  have hU₀ (w : I×LoopCircle) : B.U w*P₀=F (0,w)*B.U w := by
    rw [hF0]; exact B.transports w
  have hU₁ (w : I×LoopCircle) : A.U w*P₀=F (1,w)*A.U w := by
    change A.U w*rightBlock (ι:=ι⊕κ) (blockPair P T)=F (1,w)*A.U w
    rw [← hBase,hF1]; exact A.transports w
  have hUP₀ (t : LoopCircle) : Commute (B.U (1,t)) P₀ := by
    change B.U (1,t)*P₀=P₀*B.U (1,t)
    rw [hU₀,htop]
  have hUP₁ (t : LoopCircle) : Commute (A.U (1,t)) P₀ := by
    change A.U (1,t)*P₀=P₀*A.U (1,t)
    rw [hU₁,htop]
  obtain ⟨path⟩ := clutchPair_path_compare P₀ hP J₀ hJ hJJ hPJ F hF hFJ hbottom htop
    B.U B.V A.U A.V B.inverse A.inverse hU₀ hU₁ B.unitary A.unitary B.bottom A.bottom hUP₀ hUP₁
  have hA : clutchPair P₀ J₀ hP hPJ A.U A.V A.inverse hUP₁ A.unitary hJ hJJ =
      RelativePair.mul (paddedLinePair (K:=K) (L:=L) S hS hSJ x)
        (paddedSourceHyperbolicPair (J:=J) (L:=L) S hS hSJ y) := by
    apply RelativePair.ext_u
    apply ContinuousMap.ext
    intro t
    rw [clutchPair_u]
    change projectedUnitary
      (S*fromBlocks (fromBlocks (a.U (1,t)) 0 0 (b.U (1,t))) 0 0 (1 : Matrix (ι⊕μ) (ι⊕μ) R)*S)
      (rightBlock (ι:=ι⊕κ) (blockPair P T))=_
    rw [← hBase,projectedUnitary_fixedConjugation S hS]
    change S*projectedUnitary (fromBlocks (fromBlocks (a.U (1,t)) 0 0 (b.U (1,t))) 0 0 (1:Matrix (ι⊕μ) (ι⊕μ) R))
      (fromBlocks (fromBlocks P 0 0 Q) 0 0 (0:Matrix (ι⊕μ) (ι⊕μ) R))*S=_
    rw [projectedUnitary_block,projectedUnitary_block,projectedUnitary_zero,← hx,← hy]
    change S*fromBlocks (fromBlocks (x.u t) 0 0 (y.u t)) 0 0 (1 : Matrix (ι⊕μ) (ι⊕μ) R)*S=
      (S*fromBlocks (fromBlocks (x.u t) 0 0 (1 : Matrix κ κ R)) 0 0 1*S)*
      (S*fromBlocks (fromBlocks (1 : Matrix ι ι R) 0 0 (y.u t)) 0 0 1*S)
    rw [fixedConjugation_mul S hS]
    simp [fromBlocks_multiply]
  have hB : clutchPair P₀ J₀ hP hPJ B.U B.V B.inverse hUP₀ B.unitary hJ hJJ =
      paddedTargetHyperbolicPair (J:=J) (K:=K) z := by
    apply RelativePair.ext_u
    apply ContinuousMap.ext
    intro t
    rw [clutchPair_u]
    change projectedUnitary (fromBlocks (1:Matrix (ι⊕κ) (ι⊕κ) R) 0 0
      (fromBlocks (1:Matrix ι ι R) 0 0 (c.U (1,t)))) (fromBlocks (0:Matrix (ι⊕κ) (ι⊕κ) R) 0 0 (fromBlocks P 0 0 T))=_
    rw [projectedUnitary_block,projectedUnitary_block,projectedUnitary_zero,projectedUnitary_one,← hz]
    rfl
  exact ⟨by rwa [← hA,← hB]⟩

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] in
theorem paddedLine_source_commute (x : RelativePair (ContinuousMap.const LoopCircle J))
    (y : RelativePair (ContinuousMap.const LoopCircle K)) :
    Commute (paddedLinePair (K:=K) (L:=L) S hS hSJ x).u (paddedSourceHyperbolicPair (J:=J) (L:=L) S hS hSJ y).u ∧
    Commute (paddedLinePair (K:=K) (L:=L) S hS hSJ x).v (paddedSourceHyperbolicPair (J:=J) (L:=L) S hS hSJ y).v := by
  constructor
  · apply ContinuousMap.ext
    intro t
    change (S*fromBlocks (fromBlocks (x.u t) 0 0 (1:Matrix κ κ R)) 0 0 (1:Matrix (ι⊕μ) (ι⊕μ) R)*S)*
      (S*fromBlocks (fromBlocks (1:Matrix ι ι R) 0 0 (y.u t)) 0 0 1*S)=
      (S*fromBlocks (fromBlocks (1:Matrix ι ι R) 0 0 (y.u t)) 0 0 1*S)*
      (S*fromBlocks (fromBlocks (x.u t) 0 0 (1:Matrix κ κ R)) 0 0 (1:Matrix (ι⊕μ) (ι⊕μ) R)*S)
    rw [fixedConjugation_mul S hS,fixedConjugation_mul S hS]
    simp [fromBlocks_multiply]
  · apply ContinuousMap.ext
    intro t
    change (S*fromBlocks (fromBlocks (x.v t) 0 0 (1:Matrix κ κ R)) 0 0 (1:Matrix (ι⊕μ) (ι⊕μ) R)*S)*
      (S*fromBlocks (fromBlocks (1:Matrix ι ι R) 0 0 (y.v t)) 0 0 1*S)=
      (S*fromBlocks (fromBlocks (1:Matrix ι ι R) 0 0 (y.v t)) 0 0 1*S)*
      (S*fromBlocks (fromBlocks (x.v t) 0 0 (1:Matrix κ κ R)) 0 0 (1:Matrix (ι⊕μ) (ι⊕μ) R)*S)
    rw [fixedConjugation_mul S hS,fixedConjugation_mul S hS]
    simp [fromBlocks_multiply]

def stableClutchFlip (A : Matrix ι ι R) (B : Matrix κ κ R) (C : Matrix μ μ R) :
    Matrix (StableClutchIndex ι κ μ) (StableClutchIndex ι κ μ) R := blockPair (blockPair A B) (blockPair A C)

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarRing R] [StarModule ℝ R] [ContinuousStar R] in
theorem stableClutchFlip_sq (A : Matrix ι ι R) (B : Matrix κ κ R) (C : Matrix μ μ R)
    (hA : A*A=1) (hB : B*B=1) (hC : C*C=1) : stableClutchFlip A B C*stableClutchFlip A B C=1 := by
  simp [stableClutchFlip,blockPair,fromBlocks_multiply,hA,hB,hC]

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] [ContinuousStar R] [DecidableEq ι] [DecidableEq κ] [DecidableEq μ] in
theorem stableClutchFlip_antiunitary (A : Matrix ι ι R) (B : Matrix κ κ R) (C : Matrix μ μ R)
    (hA : Aᴴ*J*A= -J) (hB : Bᴴ*K*B= -K) (hC : Cᴴ*L*C= -L) :
    star (stableClutchFlip A B C)*stableClutchPairing J K L*stableClutchFlip A B C= -stableClutchPairing J K L := by
  change (stableClutchFlip A B C)ᴴ*stableClutchPairing J K L*stableClutchFlip A B C= _
  simp [stableClutchFlip,stableClutchPairing,blockPair,fromBlocks_conjTranspose,fromBlocks_multiply,hA,hB,hC,Matrix.fromBlocks_neg]
omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] in
theorem paddedSourceFlip_commute (A : Matrix ι ι R) (B : Matrix κ κ R) (C : Matrix μ μ R)
    (y : RelativePair (ContinuousMap.const LoopCircle K))
    (hyu : ∀ t,Commute B (y.u t)) (hyv : ∀ t,Commute B (y.v t)) :
    Commute (ContinuousMap.const LoopCircle (S*stableClutchFlip A B C*S))
        (paddedSourceHyperbolicPair (J:=J) (L:=L) S hS hSJ y).u ∧
    Commute (ContinuousMap.const LoopCircle (S*stableClutchFlip A B C*S))
        (paddedSourceHyperbolicPair (J:=J) (L:=L) S hS hSJ y).v := by
  constructor
  · apply ContinuousMap.ext
    intro t
    have hc : Commute (stableClutchFlip A B C)
      (fromBlocks (fromBlocks (1:Matrix ι ι R) 0 0 (y.u t)) 0 0 (1:Matrix (ι⊕μ) (ι⊕μ) R)) := by
      change stableClutchFlip A B C*_= _*stableClutchFlip A B C
      simp [stableClutchFlip,blockPair,fromBlocks_multiply,(hyu t).eq]
    exact (fixedConjugation_commute S hS hc).eq
  · apply ContinuousMap.ext
    intro t
    have hc : Commute (stableClutchFlip A B C)
      (fromBlocks (fromBlocks (1:Matrix ι ι R) 0 0 (y.v t)) 0 0 (1:Matrix (ι⊕μ) (ι⊕μ) R)) := by
      change stableClutchFlip A B C*_= _*stableClutchFlip A B C
      simp [stableClutchFlip,blockPair,fromBlocks_multiply,(hyv t).eq]
    exact (fixedConjugation_commute S hS hc).eq

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] in
theorem paddedTargetFlip_commute (A : Matrix ι ι R) (B : Matrix κ κ R) (C : Matrix μ μ R)
    (z : RelativePair (ContinuousMap.const LoopCircle L))
    (hzu : ∀ t,Commute C (z.u t)) (hzv : ∀ t,Commute C (z.v t)) :
    Commute (ContinuousMap.const LoopCircle (stableClutchFlip A B C))
        (paddedTargetHyperbolicPair (J:=J) (K:=K) z).u ∧
    Commute (ContinuousMap.const LoopCircle (stableClutchFlip A B C))
        (paddedTargetHyperbolicPair (J:=J) (K:=K) z).v := by
  constructor
  · apply ContinuousMap.ext
    intro t
    change stableClutchFlip A B C*fromBlocks (1:Matrix (ι⊕κ) (ι⊕κ) R) 0 0 (fromBlocks 1 0 0 (z.u t))=
      fromBlocks (1:Matrix (ι⊕κ) (ι⊕κ) R) 0 0 (fromBlocks 1 0 0 (z.u t))*stableClutchFlip A B C
    simp [stableClutchFlip,blockPair,fromBlocks_multiply,(hzu t).eq]
  · apply ContinuousMap.ext
    intro t
    change stableClutchFlip A B C*fromBlocks (1:Matrix (ι⊕κ) (ι⊕κ) R) 0 0 (fromBlocks 1 0 0 (z.v t))=
      fromBlocks (1:Matrix (ι⊕κ) (ι⊕κ) R) 0 0 (fromBlocks 1 0 0 (z.v t))*stableClutchFlip A B C
    simp [stableClutchFlip,blockPair,fromBlocks_multiply,(hzv t).eq]

omit [NormedAlgebra ℝ R] [CompleteSpace R] [StarModule ℝ R] in
theorem paddedLinePair_v_phase [NormedAlgebra ℂ R]
    (P : Matrix ι ι R) (x : RelativePair (ContinuousMap.const LoopCircle J))
    (hx : ∀ t : I,x.v ((t:ℝ):LoopCircle)=1-P+Cut.loop (squareX t) • P) (t : I) :
    (paddedLinePair (K:=K) (L:=L) S hS hSJ x).v ((t:ℝ):LoopCircle)=
      1-(S*leftBlock (κ:=ι⊕μ) (leftBlock (κ:=κ) P)*S)+Cut.loop (squareX t) •
        (S*leftBlock (κ:=ι⊕μ) (leftBlock (κ:=κ) P)*S) := by
  change S*fromBlocks (fromBlocks (x.v ((t:ℝ):LoopCircle)) 0 0 (1:Matrix κ κ R)) 0 0 (1:Matrix (ι⊕μ) (ι⊕μ) R)*S=_
  rw [hx]
  let A := leftBlock (κ:=ι⊕μ) (leftBlock (κ:=κ) P)
  let c := Cut.loop (squareX t)
  have he : fromBlocks (fromBlocks (1-P+c•P) 0 0 (1:Matrix κ κ R)) 0 0 (1:Matrix (ι⊕μ) (ι⊕μ) R)=
      1-A+c•A := by
    apply Matrix.ext
    intro i j
    rcases i with (i|i)|i <;> rcases j with (j|j)|j <;> simp [A,leftBlock,Matrix.one_apply]
  rw [he]
  change S*(1-A+c•A)*S=1-S*A*S+c•(S*A*S)
  simp [Matrix.mul_add,Matrix.add_mul,Matrix.mul_sub,Matrix.sub_mul,hS]

end StablePath

section PhaseInverse

variable {D : Type*} [NormedRing D] [NormedAlgebra ℂ D] [StarRing D] [StarModule ℂ D] [ContinuousStar D]

theorem relativePair_inverse_phase (P J : D) (hJJ : J*J=1) (hPJ : star P*J=J*P)
    (x : RelativePair (ContinuousMap.const LoopCircle J))
    (hx : ∀ t : I,x.u ((t:ℝ):LoopCircle)=1+(star (Cut.loop (squareX t))-1)•P) (t : I) :
    x.v ((t:ℝ):LoopCircle)=1-P+Cut.loop (squareX t)•P := by
  let z : LoopCircle := (t:ℝ)
  have hUV : x.u z*x.v z=1 := congrArg (fun f : C(LoopCircle,D) => f z) x.uv
  have hU : star (x.u z)*J*x.u z=J := congrArg (fun f : C(LoopCircle,D) => f z) x.unitary
  have hV : x.v z=J*star (x.u z)*J := by
    calc
      _ = J*J*x.v z := by rw [hJJ,one_mul]
      _ = J*(star (x.u z)*J*x.u z)*x.v z := by rw [hU]
      _ = J*star (x.u z)*J*(x.u z*x.v z) := by noncomm_ring
      _ = _ := by rw [hUV,mul_one]
  have hP : J*star P*J=P := by rw [mul_assoc,hPJ,← mul_assoc,hJJ,one_mul]
  change x.v z=1-P+Cut.loop (squareX t)•P
  rw [hV,show x.u z=_ from hx t,star_add,star_one,star_smul,star_sub,star_star,star_one]
  rw [mul_add,add_mul,mul_one,mul_smul_comm,smul_mul_assoc,hJJ,hP,sub_smul,one_smul]
  abel

end PhaseInverse

end Novikov.BottIndex

