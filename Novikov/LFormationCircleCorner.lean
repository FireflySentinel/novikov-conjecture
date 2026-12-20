module

public import Novikov.LFormationCircleStableCompare
public import Novikov.LFormationWittAlgebra
public import Novikov.MatrixSections
public import Novikov.WittMorita

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator
open Matrix

namespace Novikov.BottIndex

variable {A : Type*} [NormedRing A] [StarRing A] [ContinuousStar A]

local notation "M" => Matrix (Fin 2) (Fin 2) A
local notation "D" => C(LoopCircle,A)
local notation "E" => C(LoopCircle,M)

local instance matrixCornerNormTopology : TopologicalSpace M :=
  (@UniformSpace.toTopologicalSpace _ (@PseudoMetricSpace.toUniformSpace _
    (@SeminormedRing.toPseudoMetricSpace _ (@NormedRing.toSeminormedRing _ (Matrix.linftyOpNormedRing : NormedRing M)))))

local instance matrixCornerContinuousStar : ContinuousStar M := by
  constructor
  apply continuous_matrix
  intro i j
  exact continuous_star.comp (continuous_id.matrix_elem j i)

def circleCornerStar (k : Fin 2) : D →⋆ₙ+* E :=
  (Cut.sectionMatrixEquiv (Y:=LoopCircle) (R:=A) (d:=Fin 2)).toNonUnitalStarRingHom.comp (cornerHom k)

theorem circleCornerStar_apply (k : Fin 2) (p : D) (t : LoopCircle) :
    circleCornerStar k p t=Matrix.single k k (p t) := by
  ext i j
  change (Matrix.single k k p i j) t=Matrix.single k k (p t) i j
  simp only [Matrix.single_apply]
  split_ifs <;> rfl

theorem circleCornerStar_zero_apply (p : D) (t : LoopCircle) :
    circleCornerStar 0 p t=blockTwo (p t) 0 0 0 := by
  rw [circleCornerStar_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockTwo]

theorem circleCornerStar_one_apply (p : D) (t : LoopCircle) :
    circleCornerStar 1 p t=blockTwo 0 0 0 (p t) := by
  rw [circleCornerStar_apply]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blockTwo]

private theorem wittMapStarEquiv_bijective {R S : Type*} [Ring R] [StarRing R] [Ring S] [StarRing S]
    (e : R ≃⋆+* S) : Function.Bijective (Witt.map e.toNonUnitalStarRingHom) := by
  let f := Witt.map e.toNonUnitalStarRingHom
  let g := Witt.map e.symm.toNonUnitalStarRingHom
  have hL : e.symm.toNonUnitalStarRingHom.comp e.toNonUnitalStarRingHom=NonUnitalStarRingHom.id R :=
    NonUnitalStarRingHom.ext (fun x=>e.symm_apply_apply x)
  have hR : e.toNonUnitalStarRingHom.comp e.symm.toNonUnitalStarRingHom=NonUnitalStarRingHom.id S :=
    NonUnitalStarRingHom.ext (fun x=>e.apply_symm_apply x)
  have hl (x : Witt R) : g (f x)=x := by
    dsimp only [f,g]
    rw [← AddMonoidHom.comp_apply,← Witt.map_comp,hL,Witt.map_id,AddMonoidHom.id_apply]
  have hr (x : Witt S) : f (g x)=x := by
    dsimp only [f,g]
    rw [← AddMonoidHom.comp_apply,← Witt.map_comp,hR,Witt.map_id,AddMonoidHom.id_apply]
  exact ⟨Function.LeftInverse.injective hl,Function.RightInverse.surjective hr⟩

set_option backward.isDefEq.respectTransparency false in
theorem circleCornerStar_witt_bijective (k : Fin 2) :
    Function.Bijective (Witt.map (circleCornerStar (A:=A) k)) := by
  rw [circleCornerStar,Witt.map_comp]
  let f := Witt.map (cornerHom (R:=D) k)
  let g := Witt.flatten D (Fin 2)
  have hL : ∀ x,g (f x)=x := DFunLike.congr_fun (Witt.flatten_comp_corner (R:=D) k)
  have hR : ∀ x,f (g x)=x := DFunLike.congr_fun (Witt.corner_comp_flatten (R:=D) k)
  exact (wittMapStarEquiv_bijective (Cut.sectionMatrixEquiv (Y:=LoopCircle) (R:=A) (d:=Fin 2))).comp
    ⟨Function.LeftInverse.injective hL,Function.RightInverse.surjective hR⟩

set_option backward.isDefEq.respectTransparency false in
theorem circleCornerProjection_idem (p : D) (hp : p*p=p) (k : Fin 2) :
    circleCornerStar k p*circleCornerStar k p=circleCornerStar k p := by
  rw [← map_mul,hp]

set_option backward.isDefEq.respectTransparency false in
theorem circleCornerProjection_orthogonal (p : D) (J : A)
    (hpJ : ∀ t,star (p t)*J=J*p t) (k : Fin 2) (t : LoopCircle) :
    star (circleCornerStar k p t)*circleClutchPairing J=circleClutchPairing J*circleCornerStar k p t := by
  have hk : k=0 ∨ k=1 := by omega
  rcases hk with rfl|rfl
  · rw [circleCornerStar_zero_apply]
    simp [blockTwo_star,blockTwo_mul,hpJ]
  · rw [circleCornerStar_one_apply]
    simp [blockTwo_star,blockTwo_mul,hpJ]

variable (p : D) (J : A) (hp : p*p=p) (hJ : star J=J) (hJJ : J*J=1)
  (hpJ : ∀ t,star (p t)*J=J*p t)

omit [ContinuousStar A] in
theorem circleCornerPairing_star (J : A) (hJ : star J=J) :
    star (circleClutchPairing J)=circleClutchPairing J := by simp [blockTwo_star,hJ]

omit [StarRing A] [ContinuousStar A] in
theorem circleCornerPairing_square (J : A) (hJJ : J*J=1) :
    circleClutchPairing J*circleClutchPairing J=1 := by simp [blockTwo_mul,blockTwo_one,hJJ]

def circleCornerPairingConstant (J : A) : E := ContinuousMap.const LoopCircle (circleClutchPairing J)

theorem circleCorner_gram_at (J : A) (p : D) (k : Fin 2) (t : LoopCircle) :
    circleCornerStar k (ContinuousMap.const LoopCircle J*p) t=
      circleClutchPairing J*circleCornerStar k p t := by
  have hk : k=0 ∨ k=1 := by omega
  rcases hk with rfl|rfl
  · rw [circleCornerStar_zero_apply,circleCornerStar_zero_apply]
    simp [blockTwo_mul]
  · rw [circleCornerStar_one_apply,circleCornerStar_one_apply]
    simp [blockTwo_mul]

theorem circleCorner_inverse_at (J : A) (p : D) (k : Fin 2) (t : LoopCircle) :
    circleCornerStar k (p*ContinuousMap.const LoopCircle J) t=
      circleCornerStar k p t*circleClutchPairing J := by
  have hk : k=0 ∨ k=1 := by omega
  rcases hk with rfl|rfl
  · rw [circleCornerStar_zero_apply,circleCornerStar_zero_apply]
    simp [blockTwo_mul]
  · rw [circleCornerStar_one_apply,circleCornerStar_one_apply]
    simp [blockTwo_mul]

theorem circleCorner_gram (J : A) (p : D) (k : Fin 2) :
    circleCornerStar k (ContinuousMap.const LoopCircle J*p)=
      (circleCornerPairingConstant J : E)*circleCornerStar k p :=
  ContinuousMap.ext (circleCorner_gram_at J p k)

theorem circleCorner_inverse (J : A) (p : D) (k : Fin 2) :
    circleCornerStar k (p*ContinuousMap.const LoopCircle J)=
      circleCornerStar k p*(circleCornerPairingConstant J : E) :=
  ContinuousMap.ext (circleCorner_inverse_at J p k)

def circleCornerWittMap (k : Fin 2) : Witt D →+ Witt E := Witt.map (circleCornerStar k)

def circleCornerOneDim (P K : E) (hP : P*P=P) (hK : star K=K) (hKK : K*K=1)
    (hPK : star P*K=K*P) : Witt E :=
  Witt.ofData (oneDimForm (A:=E) P K hP hK hKK hPK)

set_option backward.isDefEq.respectTransparency false in
theorem circleCornerProjectionForm_class (p₀ : D) (J₀ : A)
    (hp₀ : p₀*p₀=p₀) (hJ₀ : star J₀=J₀) (hJJ₀ : J₀*J₀=1)
    (hpJ₀ : ∀ t,star (p₀ t)*J₀=J₀*p₀ t)
    (k : Fin 2) (P K : E)
    (heP : circleCornerStar k p₀=P) (heK : circleCornerPairingConstant J₀=K)
    (hP : P*P=P) (hK : star K=K) (hKK : K*K=1) (hPK : star P*K=K*P) :
    circleCornerWittMap k (Witt.ofData (circleProjectionForm p₀ J₀ hp₀ hJ₀ hJJ₀ hpJ₀))=
      circleCornerOneDim P K hP hK hKK hPK := by
  have hg : circleCornerStar k (ContinuousMap.const LoopCircle J₀*p₀)=K*P :=
    (circleCorner_gram J₀ p₀ k).trans (congrArg₂ (fun (a b : E)=>a*b) heK heP)
  have hi : circleCornerStar k (p₀*ContinuousMap.const LoopCircle J₀)=P*K :=
    (circleCorner_inverse J₀ p₀ k).trans (congrArg₂ (fun (a b : E)=>a*b) heP heK)
  have h : star (ContinuousMap.const LoopCircle J₀) = (ContinuousMap.const LoopCircle J₀ : D) :=
    ContinuousMap.ext fun _=>hJ₀
  have h₁ : ContinuousMap.const LoopCircle J₀*ContinuousMap.const LoopCircle J₀=(1 : D) :=
    ContinuousMap.ext fun _=>hJJ₀
  have h₂ : star p₀*ContinuousMap.const LoopCircle J₀=ContinuousMap.const LoopCircle J₀*p₀ :=
    ContinuousMap.ext hpJ₀
  exact oneDimForm_map_class_of_products (R:=D) (S:=E) (circleCornerStar k) p₀
    (ContinuousMap.const LoopCircle J₀) P K hp₀ h h₁ h₂ hP hK hKK hPK heP hg hi

end Novikov.BottIndex
