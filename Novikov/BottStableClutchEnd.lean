module

public import Novikov.BottStableClutch
public import Novikov.BottStableIndex

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix Matrix.Norms.Operator TensorProduct unitInterval

namespace Novikov.BottIndex

open Cut BottPeriodicity HermitianFormData

set_option backward.isDefEq.respectTransparency false

section Map

variable {A B ι κ : Type*} [Ring A] [Ring B] [StarRing A] [StarRing B] [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]

theorem map_exchange (f : A →⋆ₙ+* B) (h1 : f 1=1) (v : Matrix ι κ A) (w : Matrix κ ι A) :
    (exchange v w).map f=exchange (v.map f) (w.map f) := by
  have ha : (1-v*w).map f=1-v.map f*w.map f := by
    rw [Matrix.map_sub,Matrix.map_mul,Matrix.map_one _ (map_zero _) h1]
    exact map_sub f
  have hb : (1-w*v).map f=1-w.map f*v.map f := by
    rw [Matrix.map_sub,Matrix.map_mul,Matrix.map_one _ (map_zero _) h1]
    exact map_sub f
  apply Matrix.ext
  intro i j
  rcases i with i|i <;> rcases j with j|j
  · exact congrArg (fun M => M i j) ha
  · rfl
  · rfl
  · exact congrArg (fun M => M i j) hb

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem map_blockPair (f : A →⋆ₙ+* B) (J : Matrix ι ι A) (K : Matrix κ κ A) :
    (blockPair J K).map f=blockPair (J.map f) (K.map f) := by
  simp [blockPair,fromBlocks_map]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem map_leftBlock (f : A →⋆ₙ+* B) (p : Matrix ι ι A) :
    (leftBlock (κ:=κ) p).map f=leftBlock (p.map f) := by simp [leftBlock,fromBlocks_map]

omit [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] in
theorem map_rightBlock (f : A →⋆ₙ+* B) (q : Matrix κ κ A) :
    (rightBlock (ι:=ι) q).map f=rightBlock (q.map f) := by simp [rightBlock,fromBlocks_map]

end Map

section Flip

variable {R ι : Type*} [NormedRing R] [NormedAlgebra ℂ R] [StarRing R]
    [StarModule ℂ R] [ContinuousStar R] [Fintype ι] [DecidableEq ι]

def flatLineFlip (A : Matrix ι ι R) : Matrix (ScalarIndex×ι) (ScalarIndex×ι) R :=
  Matrix.comp ScalarIndex ScalarIndex ι ι R (coefficientMatrix (1:ScalarAmbient) A)

omit [StarRing R] [StarModule ℂ R] [ContinuousStar R] in
theorem flatLineFlip_sq (A : Matrix ι ι R) (hA : A*A=1) : flatLineFlip A*flatLineFlip A=1 := by
  change Matrix.compRingEquiv ScalarIndex ι R (coefficientMatrix (1:ScalarAmbient) A)*
    Matrix.compRingEquiv ScalarIndex ι R (coefficientMatrix (1:ScalarAmbient) A)=1
  rw [← map_mul,← coefficientMatrix_mul,Matrix.one_mul,hA,coefficientMatrix_one,map_one]

omit [ContinuousStar R] in
theorem flatLineFlip_antiunitary (A J : Matrix ι ι R) (hA : Aᴴ*J*A= -J) :
    (flatLineFlip A)ᴴ*flatLineLiftPairing J*flatLineFlip A= -flatLineLiftPairing J := by
  have he : (coefficientMatrix (1:ScalarAmbient) A)ᴴ*lineLiftPairing J*coefficientMatrix (1:ScalarAmbient) A= -lineLiftPairing J := by
    rw [lineLiftPairing,coefficientMatrix_star,Matrix.conjTranspose_one,← coefficientMatrix_mul,← coefficientMatrix_mul,
      Matrix.one_mul,Matrix.mul_one]
    change coefficientMatrix linePairing (Aᴴ*J*A)= -coefficientMatrix linePairing J
    rw [hA]
    ext i j
    simp [coefficientMatrix,smul_neg]
  have h := congrArg (Matrix.comp ScalarIndex ScalarIndex ι ι R) he
  change (Matrix.comp ScalarIndex ScalarIndex ι ι R (coefficientMatrix (1:ScalarAmbient) A))ᴴ*
      Matrix.comp ScalarIndex ScalarIndex ι ι R (lineLiftPairing J)*
      Matrix.comp ScalarIndex ScalarIndex ι ι R (coefficientMatrix (1:ScalarAmbient) A)=_
  rw [comp_mul_rect,comp_mul_rect,comp_conjTranspose_rect] at h
  exact h

end Flip

section SphericalClutch

variable {R d e f : Type*} [NormedRing R] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R]
    [CompleteSpace R] [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R]
    [Fintype d] [DecidableEq d] [Fintype e] [DecidableEq e] [Fintype f] [DecidableEq f]

local notation "ι₀" => ScalarIndex×(d⊕d)
local notation "ι₁" => e⊕e
local notation "ι₂" => f⊕f
local notation "D" => Matrix (StableClutchIndex ι₀ ι₁ ι₂) (StableClutchIndex ι₀ ι₁ ι₂) R
local instance stableIndexDecEq : DecidableEq (StableClutchIndex ι₀ ι₁ ι₂) :=
  @instDecidableEqSum (ι₀⊕ι₁) (ι₀⊕ι₂)
    (@instDecidableEqSum ι₀ ι₁ inferInstance inferInstance)
    (@instDecidableEqSum ι₀ ι₂ inferInstance inferInstance)

theorem clutchIndex_vanish
    (p : Matrix (d⊕d) (d⊕d) R) (hp : p*p=p)
    (hpJ : pᴴ*freeHyperbolicPairing=freeHyperbolicPairing*p)
    (S : D) (hS : S*S=1)
    (hSJ : Sᴴ*stableClutchPairing (flatLineLiftPairing (freeHyperbolicPairing : Matrix (d⊕d) (d⊕d) R))
      (freeHyperbolicPairing : Matrix ι₁ ι₁ R) (freeHyperbolicPairing : Matrix ι₂ ι₂ R)=
      stableClutchPairing (flatLineLiftPairing (freeHyperbolicPairing : Matrix (d⊕d) (d⊕d) R))
      (freeHyperbolicPairing : Matrix ι₁ ι₁ R) (freeHyperbolicPairing : Matrix ι₂ ι₂ R)*S)
    (hSunitary : star S*stableClutchPairing (flatLineLiftPairing (freeHyperbolicPairing : Matrix (d⊕d) (d⊕d) R))
       (freeHyperbolicPairing : Matrix ι₁ ι₁ R) (freeHyperbolicPairing : Matrix ι₂ ι₂ R)*S=
       stableClutchPairing (flatLineLiftPairing (freeHyperbolicPairing : Matrix (d⊕d) (d⊕d) R))
       (freeHyperbolicPairing : Matrix ι₁ ι₁ R) (freeHyperbolicPairing : Matrix ι₂ ι₂ R))
    (x : RelativePair (ContinuousMap.const LoopCircle (flatLineLiftPairing (freeHyperbolicPairing : Matrix (d⊕d) (d⊕d) R))))
    (y : RelativePair (ContinuousMap.const LoopCircle (freeHyperbolicPairing : Matrix ι₁ ι₁ R)))
    (z : RelativePair (ContinuousMap.const LoopCircle (freeHyperbolicPairing : Matrix ι₂ ι₂ R)))
    (hxv : ∀ t : I, x.v ((t:ℝ):LoopCircle)=1-flatLineBase p+Cut.loop (squareX t)•flatLineBase p)
    (hyu : ∀ t,Commute (hyperbolicFlip (A:=R) (ι:=e)) (y.u t))
    (hyv : ∀ t,Commute (hyperbolicFlip (A:=R) (ι:=e)) (y.v t))
    (hzu : ∀ t,Commute (hyperbolicFlip (A:=R) (ι:=f)) (z.u t))
    (hzv : ∀ t,Commute (hyperbolicFlip (A:=R) (ι:=f)) (z.v t))
    (path : Path (RelativePair.mul (paddedLinePair (K:=(freeHyperbolicPairing : Matrix ι₁ ι₁ R))
      (L:=(freeHyperbolicPairing : Matrix ι₂ ι₂ R)) S hS hSunitary x)
      (paddedSourceHyperbolicPair (J:=(flatLineLiftPairing (freeHyperbolicPairing : Matrix (d⊕d) (d⊕d) R)))
        (L:=(freeHyperbolicPairing : Matrix ι₂ ι₂ R)) S hS hSunitary y))
      (paddedTargetHyperbolicPair (J:=(flatLineLiftPairing (freeHyperbolicPairing : Matrix (d⊕d) (d⊕d) R)))
        (K:=(freeHyperbolicPairing : Matrix ι₁ ι₁ R)) z)) :
    (1:ℚ) ⊗ₜ[ℤ] Witt.ofData (projectionForm p freeHyperbolicPairing hp
      freeHyperbolicPairing_star freeHyperbolicPairing_sq hpJ)=0 := by
  let J : Matrix (d⊕d) (d⊕d) R := freeHyperbolicPairing
  have hJ : Jᴴ=J := freeHyperbolicPairing_star
  have hJJ : J*J=1 := freeHyperbolicPairing_sq
  let Jline := flatLineLiftPairing J
  let K : Matrix ι₁ ι₁ R := freeHyperbolicPairing
  let M : Matrix ι₂ ι₂ R := freeHyperbolicPairing
  let J₂ := blockPair Jline M
  let Jbig := stableClutchPairing Jline K M
  let P := flatLineBase p
  have hSunitary' : star S*Jbig*S=Jbig := hSunitary
  have hP : P*P=P := flatLineBase_sq p hp
  have hPJ : Pᴴ*Jline=Jline*P := flatLineBase_orthogonal p J hpJ
  have hJline' : Jlineᴴ=Jline := flatLineLiftPairing_star J hJ
  have hJJline : Jline*Jline=1 := flatLineLiftPairing_sq J hJJ
  have hK : Kᴴ=K := freeHyperbolicPairing_star
  have hKK : K*K=1 := freeHyperbolicPairing_sq
  have hM' : Mᴴ=M := freeHyperbolicPairing_star
  have hMM : M*M=1 := freeHyperbolicPairing_sq
  let X := paddedLinePair (K:=K) (L:=M) S hS hSunitary x
  let Y := paddedSourceHyperbolicPair (J:=Jline) (L:=M) S hS hSunitary y
  let Z := paddedTargetHyperbolicPair (J:=Jline) (K:=K) z
  have hX := paddedLinePair_v_phase S hS hSunitary P x hxv
  obtain ⟨hXYu,hXYv⟩ := paddedLine_source_commute S hS hSunitary x y
  let A := flatLineFlip (hyperbolicFlip (A:=R) (ι:=d))
  let B := hyperbolicFlip (A:=R) (ι:=e)
  let C := hyperbolicFlip (A:=R) (ι:=f)
  let G₀ := stableClutchFlip A B C
  have hAflip : (hyperbolicFlip (A:=R) (ι:=d))*hyperbolicFlip=1 := by
    refine (hyperbolicFlip_sq (A:=R) (ι:=d)).trans ?_
    ext i j
    simp [Matrix.one_apply]
  have hBflip : B*B=1 := by
    refine (hyperbolicFlip_sq (A:=R) (ι:=e)).trans ?_
    ext i j
    simp [Matrix.one_apply]
  have hCflip : C*C=1 := by
    refine (hyperbolicFlip_sq (A:=R) (ι:=f)).trans ?_
    ext i j
    simp [Matrix.one_apply]
  have hG₀ : G₀*G₀=1 := stableClutchFlip_sq A B C
    (flatLineFlip_sq _ hAflip) hBflip hCflip
  have hAflipJ : (hyperbolicFlip (A:=R) (ι:=d))ᴴ*J*hyperbolicFlip= -J := by
    change (hyperbolicFlip (A:=R) (ι:=d))ᴴ*freeHyperbolicPairing*hyperbolicFlip= -freeHyperbolicPairing
    simp [hyperbolicFlip,freeHyperbolicPairing,fromBlocks_conjTranspose,fromBlocks_multiply,Matrix.fromBlocks_neg]
    ext i j
    simp [Matrix.one_apply]
  have hAanti : Aᴴ*Jline*A= -Jline := flatLineFlip_antiunitary _ J hAflipJ
  have hBanti : Bᴴ*K*B= -K := by
    change (hyperbolicFlip (A:=R) (ι:=e))ᴴ*freeHyperbolicPairing*hyperbolicFlip= -freeHyperbolicPairing
    simp [hyperbolicFlip,freeHyperbolicPairing,fromBlocks_conjTranspose,fromBlocks_multiply,Matrix.fromBlocks_neg]
    ext i j
    simp [Matrix.one_apply]
  have hCanti : Cᴴ*M*C= -M := by
    change (hyperbolicFlip (A:=R) (ι:=f))ᴴ*freeHyperbolicPairing*hyperbolicFlip= -freeHyperbolicPairing
    simp [hyperbolicFlip,freeHyperbolicPairing,fromBlocks_conjTranspose,fromBlocks_multiply,Matrix.fromBlocks_neg]
    ext i j
    simp [Matrix.one_apply]
  have hG₀J : star G₀*Jbig*G₀= -Jbig := by
    change (stableClutchFlip A B C)ᴴ*stableClutchPairing Jline K M*stableClutchFlip A B C= -stableClutchPairing Jline K M
    simp [stableClutchFlip,stableClutchPairing,blockPair,fromBlocks_conjTranspose,fromBlocks_multiply,hAanti,hBanti,hCanti,Matrix.fromBlocks_neg]
  let : @ContinuousStar D (@UniformSpace.toTopologicalSpace _
      (@PseudoMetricSpace.toUniformSpace _ (@SeminormedRing.toPseudoMetricSpace _
        (@NormedRing.toSeminormedRing _ Matrix.linftyOpNormedRing)))) inferInstance :=
    inferInstanceAs (@ContinuousStar D instTopologicalSpaceMatrix inferInstance)
  let Gconst : C(LoopCircle,D) := ContinuousMap.const LoopCircle G₀
  let Fconst : C(LoopCircle,D) := ContinuousMap.const LoopCircle (S*G₀*S)
  have hFconst : Fconst*Fconst=1 := by
    apply ContinuousMap.ext
    intro t
    change (S*G₀*S)*(S*G₀*S)=1
    rw [fixedConjugation_mul S hS,hG₀,fixedConjugation_one S hS]
  have hGconst : Gconst*Gconst=1 := by
    apply ContinuousMap.ext
    intro t
    exact hG₀
  have hFconstJ : star Fconst*ContinuousMap.const LoopCircle Jbig*Fconst= -ContinuousMap.const LoopCircle Jbig := by
    apply ContinuousMap.ext
    intro t
    change star (S*G₀*S)*Jbig*(S*G₀*S)= -Jbig
    calc
      _ = star S*star G₀*(star S*Jbig*S)*G₀*S := by simp only [star_mul,mul_assoc]
      _ = star S*(star G₀*Jbig*G₀)*S := by rw [hSunitary']; simp only [mul_assoc]
      _ = -Jbig := by rw [hG₀J,mul_neg,neg_mul,hSunitary']
  have hGconstJ : star Gconst*ContinuousMap.const LoopCircle Jbig*Gconst= -ContinuousMap.const LoopCircle Jbig := by
    apply ContinuousMap.ext
    intro t
    exact hG₀J
  obtain ⟨hFYU,hFYV⟩ := paddedSourceFlip_commute S hS hSunitary A B C y hyu hyv
  obtain ⟨hGZU,hGZV⟩ := paddedTargetFlip_commute (J:=Jline) (K:=K) A B C z hzu hzv
  have hJL : J₂ᴴ=J₂ := by simp [J₂,blockPair,fromBlocks_conjTranspose,hJline',hM']
  have hJJL : J₂*J₂=1 := by simp [J₂,blockPair,fromBlocks_multiply,hJJline,hMM]
  let Ptilde := paddedLineBase p S
  let Pleft := leftBlock (κ:= (ScalarIndex×(d⊕d))⊕(f⊕f))
    (leftBlock (κ:=e⊕e) P)
  have hPleft : Pleft*Pleft=Pleft := by simp [Pleft,leftBlock,fromBlocks_multiply,hP]
  have hPleftJ : Pleftᴴ*Jbig=Jbig*Pleft := by
    simp [Pleft,Jbig,stableClutchPairing,leftBlock,blockPair,fromBlocks_multiply,fromBlocks_conjTranspose,show Pᴴ*Jline=Jline*P from hPJ]
  have hPtilde : Ptilde*Ptilde=Ptilde := by
    change (S*Pleft*S)*(S*Pleft*S)=S*Pleft*S
    rw [fixedConjugation_mul S hS,hPleft]
  have hPtildeJ : Ptildeᴴ*Jbig=Jbig*Ptilde := by
    change (S*Pleft*S)ᴴ*Jbig=Jbig*(S*Pleft*S)
    rw [conjTranspose_mul,conjTranspose_mul]
    rw [← mul_assoc Sᴴ Pleftᴴ Sᴴ]
    calc
      _ = Sᴴ*Pleftᴴ*(Sᴴ*Jbig) := by simp only [mul_assoc]
      _ = Sᴴ*(Pleftᴴ*Jbig)*S := by rw [show Sᴴ*Jbig=Jbig*S from hSJ]; simp only [mul_assoc]
      _ = (Sᴴ*Jbig)*Pleft*S := by rw [hPleftJ]; simp only [mul_assoc]
      _ = _ := by rw [show Sᴴ*Jbig=Jbig*S from hSJ]; simp only [mul_assoc]
  exact paddedLine_clutch_path_vanish p J K J₂ S hp hJ hJJ hpJ hK hKK hJL hJJL hS hSJ
    hPtilde hPtildeJ X Y Z hX hXYu hXYv Fconst Gconst hFconst hFconstJ hFYU hFYV hGconst hGconstJ hGZU hGZV path

theorem sphericalClutch_vanish
    (p : Matrix (d⊕d) (d⊕d) R) (hp : p*p=p)
    (hpJ : pᴴ*freeHyperbolicPairing=freeHyperbolicPairing*p) {δ : ℝ} (hδ : 0<δ)
    (PH : C(Sphere,Matrix e e R)) (PL : C(Sphere,Matrix f f R))
    (hPH : ∀ x, PH x*PH x=PH x) (hPL : ∀ x, PL x*PL x=PL x)
    (S : D) (hS : S*S=1)
    (hSJ : Sᴴ*stableClutchPairing (flatLineLiftPairing (freeHyperbolicPairing : Matrix (d⊕d) (d⊕d) R))
      (freeHyperbolicPairing : Matrix ι₁ ι₁ R) (freeHyperbolicPairing : Matrix ι₂ ι₂ R)=
      stableClutchPairing (flatLineLiftPairing (freeHyperbolicPairing : Matrix (d⊕d) (d⊕d) R))
      (freeHyperbolicPairing : Matrix ι₁ ι₁ R) (freeHyperbolicPairing : Matrix ι₂ ι₂ R)*S)
    (hBase : S*leftBlock (blockPair (flatLineBase p) (hyperbolicProjection (PH OnePoint.infty)))*S=
      rightBlock (blockPair (flatLineBase p) (hyperbolicProjection (PL OnePoint.infty))))
    (F : C(I×Sphere,D)) (hF : ∀ w, F w*F w=F w)
    (hFJ : ∀ w, star (F w)*stableClutchPairing (flatLineLiftPairing (freeHyperbolicPairing : Matrix (d⊕d) (d⊕d) R))
      (freeHyperbolicPairing : Matrix ι₁ ι₁ R) (freeHyperbolicPairing : Matrix ι₂ ι₂ R)=
      stableClutchPairing (flatLineLiftPairing (freeHyperbolicPairing : Matrix (d⊕d) (d⊕d) R))
      (freeHyperbolicPairing : Matrix ι₁ ι₁ R) (freeHyperbolicPairing : Matrix ι₂ ι₂ R)*F w)
    (hF0 : ∀ x, F (0,x)=rightBlock (blockPair (flatLineBase p) (hyperbolicProjection (PL x))))
    (hF1 : ∀ x, F (1,x)=S*leftBlock (blockPair
      (Matrix.comp ScalarIndex ScalarIndex (d⊕d) (d⊕d) R (sphereLineLift p hδ x))
      (hyperbolicProjection (PH x)))*S)
    (hFb : ∀ t, F (t,OnePoint.infty)=rightBlock (blockPair (flatLineBase p) (hyperbolicProjection (PL OnePoint.infty)))) :
    (1:ℚ) ⊗ₜ[ℤ] Witt.ofData (projectionForm p freeHyperbolicPairing hp
      freeHyperbolicPairing_star freeHyperbolicPairing_sq hpJ)=0 := by
  let J : Matrix (d⊕d) (d⊕d) R := freeHyperbolicPairing
  have hJ : Jᴴ=J := freeHyperbolicPairing_star
  have hJJ : J*J=1 := freeHyperbolicPairing_sq
  let Jline := flatLineLiftPairing J
  let K : Matrix ι₁ ι₁ R := freeHyperbolicPairing
  let M : Matrix ι₂ ι₂ R := freeHyperbolicPairing
  let J₁ := blockPair Jline K
  let J₂ := blockPair Jline M
  let P := flatLineBase p
  let Q := hyperbolicProjection (PH OnePoint.infty)
  let T := hyperbolicProjection (PL OnePoint.infty)
  let g₀ := sphereCylinder PH
  let h₀ := sphereCylinder PL
  have hg₀ (w : I×LoopCircle) : g₀ w*g₀ w=g₀ w := by
    obtain ⟨s,z⟩ := w
    obtain ⟨t,rfl⟩ := loopCircle_surjective z
    change sphereCylinder PH (s,(t:ℝ))*sphereCylinder PH (s,(t:ℝ))=_
    rw [sphereCylinder_apply]
    exact hPH _
  have hh₀ (w : I×LoopCircle) : h₀ w*h₀ w=h₀ w := by
    obtain ⟨s,z⟩ := w
    obtain ⟨t,rfl⟩ := loopCircle_surjective z
    change sphereCylinder PL (s,(t:ℝ))*sphereCylinder PL (s,(t:ℝ))=_
    rw [sphereCylinder_apply]
    exact hPL _
  obtain ⟨U,V,hUV,hU,hUJ,hU0,_,hUE,hVE⟩ := exists_hyperbolic_projection_transport g₀ hg₀
  obtain ⟨U',V',hUV',hU',hUJ',hU0',_,hUE',hVE'⟩ := exists_hyperbolic_projection_transport h₀ hh₀
  let g := hyperbolicProjectionFamily g₀
  let h := hyperbolicProjectionFamily h₀
  let bT : CylinderTransport Q K g :=
    { U := U, V := V, inverse := hUV, unitary := hUJ, bottom := hU0
      transports := fun w => by
        have he := hU w
        change U w*hyperbolicProjection (sphereCylinder PH (0,w.2))=g w*U w at he
        rw [sphereCylinder_bottom] at he
        exact he }
  let cT : CylinderTransport T M h :=
    { U := U', V := V', inverse := hUV', unitary := hUJ', bottom := hU0'
      transports := fun w => by
        have he := hU' w
        change U' w*hyperbolicProjection (sphereCylinder PL (0,w.2))=h w*U' w at he
        rw [sphereCylinder_bottom] at he
        exact he }
  let aT : CylinderTransport P Jline (flatLineCylinderProjection p hδ) :=
    { U := flatLineCylinderTransport p hδ, V := flatLineCylinderTransportInv p hp hδ
      inverse := flatLineCylinderTransport_inverse p hp hδ
      transports := flatLineCylinderTransport_transports p hp hδ
      unitary := flatLineCylinderTransport_unitary p J hp hpJ hδ
      bottom := flatLineCylinderTransport_bottom p hδ }
  have hP : P*P=P := flatLineBase_sq p hp
  have hPJ : star P*Jline=Jline*P := flatLineBase_orthogonal p J hpJ
  have hJline : star Jline=Jline := flatLineLiftPairing_star J hJ
  have hJJline : Jline*Jline=1 := flatLineLiftPairing_sq J hJJ
  have hQ : Q*Q=Q := hyperbolicProjection_sq _ (hPH _)
  have hT : T*T=T := hyperbolicProjection_sq _ (hPL _)
  have hQK : star Q*K=K*Q := by
    change (hyperbolicProjection (PH OnePoint.infty))ᴴ*freeHyperbolicPairing=freeHyperbolicPairing*hyperbolicProjection (PH OnePoint.infty)
    simp [hyperbolicProjection,freeHyperbolicPairing,fromBlocks_conjTranspose,fromBlocks_multiply]
  have hTM : star T*M=M*T := by
    change (hyperbolicProjection (PL OnePoint.infty))ᴴ*freeHyperbolicPairing=freeHyperbolicPairing*hyperbolicProjection (PL OnePoint.infty)
    simp [hyperbolicProjection,freeHyperbolicPairing,fromBlocks_conjTranspose,fromBlocks_multiply]
  have hK : star K=K := freeHyperbolicPairing_star
  have hKK : K*K=1 := freeHyperbolicPairing_sq
  have hM : star M=M := freeHyperbolicPairing_star
  have hMM : M*M=1 := freeHyperbolicPairing_sq
  have htA (z : LoopCircle) : flatLineCylinderProjection p hδ (1,z)=P :=
    (flatLineCylinderProjection_boundary p hδ z).2
  have htB (z : LoopCircle) : g (1,z)=Q := by
    change hyperbolicProjection (sphereCylinder PH (1,z))=Q
    rw [sphereCylinder_top]
  have htC (z : LoopCircle) : h (1,z)=T := by
    change hyperbolicProjection (sphereCylinder PL (1,z))=T
    rw [sphereCylinder_top]
  let x := aT.clutch hP hPJ hJline hJJline htA
  let y := bT.clutch hQ hQK hK hKK htB
  let z := cT.clutch hT hTM hM hMM htC
  have hx := aT.clutch_u hP hPJ hJline hJJline htA
  have hy := bT.clutch_u hQ hQK hK hKK htB
  have hz := cT.clutch_u hT hTM hM hMM htC
  have hxv := relativePair_inverse_phase P Jline hJJline hPJ x
    (fun t => flatLineCylinderTransport_clutch p hp hδ t)
  have hyu (t : LoopCircle) : Commute hyperbolicFlip (y.u t) := by
    change Commute hyperbolicFlip (projectedUnitary (U (1,t)) Q)
    apply hyperbolicFlip_commute
    exact ((hUE (1,t)).mul_right (hyperbolicProjection_commute _)).add_right (Commute.one_right _) |>.sub_right (hyperbolicProjection_commute _)
  have hyv (t : LoopCircle) : Commute hyperbolicFlip (y.v t) := by
    change Commute hyperbolicFlip (projectedUnitary (V (1,t)) Q)
    apply hyperbolicFlip_commute
    exact ((hVE (1,t)).mul_right (hyperbolicProjection_commute _)).add_right (Commute.one_right _) |>.sub_right (hyperbolicProjection_commute _)
  have hzu (t : LoopCircle) : Commute hyperbolicFlip (z.u t) := by
    change Commute hyperbolicFlip (projectedUnitary (U' (1,t)) T)
    apply hyperbolicFlip_commute
    exact ((hUE' (1,t)).mul_right (hyperbolicProjection_commute _)).add_right (Commute.one_right _) |>.sub_right (hyperbolicProjection_commute _)
  have hzv (t : LoopCircle) : Commute hyperbolicFlip (z.v t) := by
    change Commute hyperbolicFlip (projectedUnitary (V' (1,t)) T)
    apply hyperbolicFlip_commute
    exact ((hVE' (1,t)).mul_right (hyperbolicProjection_commute _)).add_right (Commute.one_right _) |>.sub_right (hyperbolicProjection_commute _)
  let Jbig := stableClutchPairing Jline K M
  have hJline' : Jlineᴴ=Jline := hJline
  have hK' : Kᴴ=K := hK
  have hM' : Mᴴ=M := hM
  have hJbig : star Jbig=Jbig := by
    change (stableClutchPairing Jline K M)ᴴ=_
    simp [Jbig,stableClutchPairing,blockPair,fromBlocks_conjTranspose,hJline',hK',hM']
  have hJJbig : Jbig*Jbig=1 := by
    simp [Jbig,stableClutchPairing,blockPair,fromBlocks_multiply,hJJline,hKK,hMM]

  have hSunitary : star S*Jbig*S=Jbig := by
    change Sᴴ*blockPair J₁ J₂*S=blockPair J₁ J₂
    have hh : Sᴴ*blockPair J₁ J₂=blockPair J₁ J₂*S := hSJ
    rw [hh,mul_assoc,hS,mul_one]
  let Pbig := rightBlock (ι:=(ScalarIndex×(d⊕d))⊕(e⊕e)) (blockPair P T)
  have hPbig : Pbig*Pbig=Pbig := by
    simp [Pbig,rightBlock,blockPair,fromBlocks_multiply,hP,hT]
  have hPJbig : star Pbig*Jbig=Jbig*Pbig := by
    change Pbigᴴ*Jbig=Jbig*Pbig
    have hp : Pᴴ*Jline=Jline*P := hPJ
    have ht : Tᴴ*M=M*T := hTM
    simp [Pbig,Jbig,rightBlock,stableClutchPairing,blockPair,fromBlocks_conjTranspose,fromBlocks_multiply,hp,ht]
  let Fcy := sphereCylinderFamily F
  have hFc (w : I×(I×LoopCircle)) : Fcy w*Fcy w=Fcy w := by
    rcases w with ⟨r,s,z⟩
    obtain ⟨t,rfl⟩ := loopCircle_surjective z
    change sphereCylinderFamily F (r,s,(t:ℝ))*sphereCylinderFamily F (r,s,(t:ℝ))=_
    rw [sphereCylinderFamily_apply]
    exact hF _
  have hFcJ (w : I×(I×LoopCircle)) : star (Fcy w)*Jbig=Jbig*Fcy w := by
    rcases w with ⟨r,s,z⟩
    obtain ⟨t,rfl⟩ := loopCircle_surjective z
    change star (sphereCylinderFamily F (r,s,(t:ℝ)))*Jbig=Jbig*sphereCylinderFamily F (r,s,(t:ℝ))
    rw [sphereCylinderFamily_apply]
    exact hFJ _
  have hFcb (r : I) (z : LoopCircle) : Fcy (r,0,z)=Pbig := by
    change sphereCylinderFamily F (r,0,z)=_
    rw [sphereCylinderFamily_bottom,hFb]
  have hFct (r : I) (z : LoopCircle) : Fcy (r,1,z)=Pbig := by
    change sphereCylinderFamily F (r,1,z)=_
    rw [sphereCylinderFamily_top,hFb]
  have hFc0 (w : I×LoopCircle) : Fcy (0,w)=blockFamily (ContinuousMap.const (I×LoopCircle) 0)
      (blockFamily (ContinuousMap.const (I×LoopCircle) P) h) w := by
    rcases w with ⟨s,z⟩
    obtain ⟨t,rfl⟩ := loopCircle_surjective z
    change sphereCylinderFamily F (0,s,(t:ℝ))=_
    rw [sphereCylinderFamily_apply,hF0]
    change rightBlock (blockPair P (hyperbolicProjection (PL (squareToSphere (t,s)))))=
      rightBlock (blockPair P (hyperbolicProjection (sphereCylinder PL (s,(t:ℝ)))))
    rw [sphereCylinder_apply]
  have hFc1 (w : I×LoopCircle) : Fcy (1,w)=S*blockFamily (blockFamily (flatLineCylinderProjection p hδ) g)
      (ContinuousMap.const (I×LoopCircle) 0) w*S := by
    rcases w with ⟨s,z⟩
    obtain ⟨t,rfl⟩ := loopCircle_surjective z
    change sphereCylinderFamily F (1,s,(t:ℝ))=_
    rw [sphereCylinderFamily_apply,hF1]
    change S*leftBlock (blockPair (Matrix.comp ScalarIndex ScalarIndex (d⊕d) (d⊕d) R
      (sphereLineLift p hδ (squareToSphere (t,s)))) (hyperbolicProjection (PH (squareToSphere (t,s)))))*S=
      S*leftBlock (blockPair (Matrix.comp ScalarIndex ScalarIndex (d⊕d) (d⊕d) R
      (sphereCylinder (sphereLineLift p hδ) (s,(t:ℝ)))) (hyperbolicProjection (sphereCylinder PH (s,(t:ℝ)))))*S
    rw [sphereCylinder_apply,sphereCylinder_apply]
  obtain ⟨path⟩ := stableClutch_path S hS hSunitary aT bT cT x y z hx hy hz hBase hPbig hJbig hJJbig hPJbig
    Fcy hFc hFcJ hFcb hFct hFc0 hFc1
  exact clutchIndex_vanish p hp hpJ S hS hSJ hSunitary x y z hxv hyu hyv hzu hzv path

end SphericalClutch

section Final

variable {R d : Type*} [NormedRing R] [NormedAlgebra ℂ R] [NormedAlgebra ℝ R]
    [CompleteSpace R] [StarRing R] [StarModule ℂ R] [StarModule ℝ R] [ContinuousStar R]
    [Fintype d] [DecidableEq d]

theorem freeHyperbolic_beta_integral_zero (p : Matrix (d⊕d) (d⊕d) R) (hp : p*p=p)
    (hpJ : pᴴ*freeHyperbolicPairing=freeHyperbolicPairing*p) {δ : ℝ} (hδ : 0 < δ)
    (hb : betaExterior R hδ (Witt.ofData (projectionForm p freeHyperbolicPairing hp
      freeHyperbolicPairing_star freeHyperbolicPairing_sq hpJ))=0) :
    (1:ℚ) ⊗ₜ[ℤ] Witt.ofData (projectionForm p freeHyperbolicPairing hp
      freeHyperbolicPairing_star freeHyperbolicPairing_sq hpJ)=0 := by
  let J : Matrix (d⊕d) (d⊕d) R := freeHyperbolicPairing
  have hJ : Jᴴ=J := freeHyperbolicPairing_star
  have hJJ : J*J=1 := freeHyperbolicPairing_sq
  let a := sphereLineLiftData p J hp hJ hJJ hpJ hδ
  let b := lineLiftReferenceData p J hp hJ hJJ hpJ
  let Jline := flatLineLiftPairing J
  have he := betaExterior_lifted_class p J hp hJ hJJ hpJ hδ
  rw [hb] at he
  have hs : StableEq a b := stableEq_of_ofData_eq a b (sub_eq_zero.mp he.symm)
  obtain ⟨hLa,hLLa,hpa,ha⟩ := sphereLineLiftData_is_projectionForm p J hp hJ hJJ hpJ hδ
  obtain ⟨hLb,hLLb,hpb,hb'⟩ := lineLiftReferenceData_is_projectionForm p J hp hJ hJJ hpJ
  change StableEq (sphereLineLiftData p J hp hJ hJJ hpJ hδ) (lineLiftReferenceData p J hp hJ hJJ hpJ) at hs
  rw [ha,hb'] at hs
  obtain ⟨H,L,⟨e⟩⟩ := stableEq_stabilizedProjection_isometry a.projection
    (Jline.map (constantStar Sphere R)) b.projection (Jline.map (constantStar Sphere R))
    a.projection_sq hLa hLLa hpa b.projection_sq hLb hLLb hpb hs
  let p₁ := stabilizedProjection a.projection H
  let p₂ := stabilizedProjection b.projection L
  let K : Matrix (Fin H.size⊕Fin H.size) (Fin H.size⊕Fin H.size) R := freeHyperbolicPairing
  let M : Matrix (Fin L.size⊕Fin L.size) (Fin L.size⊕Fin L.size) R := freeHyperbolicPairing
  let J₁ := blockPair Jline K
  let J₂ := blockPair Jline M
  have he₁ : stabilizedPairing (Jline.map (constantStar Sphere R)) H=J₁.map (constantStar Sphere R) :=
    stabilizedPairing_constant Jline H
  have he₂ : stabilizedPairing (Jline.map (constantStar Sphere R)) L=J₂.map (constantStar Sphere R) :=
    stabilizedPairing_constant Jline L
  have hp₁ : p₁*p₁=p₁ := stabilizedProjection_sq a.projection a.projection_sq H
  have hp₂ : p₂*p₂=p₂ := stabilizedProjection_sq b.projection b.projection_sq L
  have hJ₁ : (J₁.map (constantStar Sphere R))ᴴ=J₁.map (constantStar Sphere R) := by
    rw [← he₁]; exact stabilizedPairing_star _ hLa H
  have hJJ₁ : J₁.map (constantStar Sphere R)*J₁.map (constantStar Sphere R)=1 := by
    rw [← he₁]; exact stabilizedPairing_sq _ hLLa H
  have hpJ₁ : p₁ᴴ*J₁.map (constantStar Sphere R)=J₁.map (constantStar Sphere R)*p₁ := by
    rw [← he₁]; exact stabilizedProjection_orthogonal a.projection _ hpa H
  have hJ₂ : (J₂.map (constantStar Sphere R))ᴴ=J₂.map (constantStar Sphere R) := by
    rw [← he₂]; exact stabilizedPairing_star _ hLb L
  have hJJ₂ : J₂.map (constantStar Sphere R)*J₂.map (constantStar Sphere R)=1 := by
    rw [← he₂]; exact stabilizedPairing_sq _ hLLb L
  have hpJ₂ : p₂ᴴ*J₂.map (constantStar Sphere R)=J₂.map (constantStar Sphere R)*p₂ := by
    rw [← he₂]; exact stabilizedProjection_orthogonal b.projection _ hpb L
  have ha₁ : projectionForm p₁ (J₁.map (constantStar Sphere R)) hp₁ hJ₁ hJJ₁ hpJ₁ =
      projectionForm p₁ (stabilizedPairing (Jline.map (constantStar Sphere R)) H) hp₁
        (stabilizedPairing_star _ hLa H) (stabilizedPairing_sq _ hLLa H)
        (stabilizedProjection_orthogonal a.projection _ hpa H) := by
    apply HermitianFormData.ext'
    · rfl
    · change J₁.map (constantStar Sphere R)*p₁=_
      rw [← he₁]; rfl
    · change p₁*J₁.map (constantStar Sphere R)=_
      rw [← he₁]; rfl
  have ha₂ : projectionForm p₂ (J₂.map (constantStar Sphere R)) hp₂ hJ₂ hJJ₂ hpJ₂ =
      projectionForm p₂ (stabilizedPairing (Jline.map (constantStar Sphere R)) L) hp₂
        (stabilizedPairing_star _ hLb L) (stabilizedPairing_sq _ hLLb L)
        (stabilizedProjection_orthogonal b.projection _ hpb L) := by
    apply HermitianFormData.ext'
    · rfl
    · change J₂.map (constantStar Sphere R)*p₂=_
      rw [← he₂]; rfl
    · change p₂*J₂.map (constantStar Sphere R)=_
      rw [← he₂]; rfl
  let e' : (projectionForm p₁ (J₁.map (constantStar Sphere R)) hp₁ hJ₁ hJJ₁ hpJ₁).Isometry
      (projectionForm p₂ (J₂.map (constantStar Sphere R)) hp₂ hJ₂ hJJ₂ hpJ₂) := by
    rw [ha₁,ha₂]; exact e
  obtain ⟨F,hF,hFJ,hF0,hF1,hFb⟩ := relativeProjectionHomotopy_of_isometry p₁ J₁ p₂ J₂ hp₁ hJ₁ hJJ₁ hpJ₁
    hp₂ hJ₂ hJJ₂ hpJ₂ e' OnePoint.infty
  let ev := evaluationStar Sphere R (OnePoint.infty : Sphere)
  let : DecidableEq (StableClutchIndex (ScalarIndex×(d⊕d)) (Fin H.size⊕Fin H.size) (Fin L.size⊕Fin L.size)) :=
    @instDecidableEqSum _ _ (@instDecidableEqSum _ _ inferInstance inferInstance) (@instDecidableEqSum _ _ inferInstance inferInstance)
  let S : Matrix (StableClutchIndex (ScalarIndex×(d⊕d)) (Fin H.size⊕Fin H.size) (Fin L.size⊕Fin L.size))
      (StableClutchIndex (ScalarIndex×(d⊕d)) (Fin H.size⊕Fin H.size) (Fin L.size⊕Fin L.size)) R :=
    exchange (e'.backward.map ev) (e'.forward.map ev)
  have hS : S*S=1 := by
    have he := congrArg (fun M => M.map ev) (projectionIsometry_exchange_sq p₁ (J₁.map (constantStar Sphere R))
      p₂ (J₂.map (constantStar Sphere R)) hp₁ hJ₁ hJJ₁ hpJ₁ hp₂ hJ₂ hJJ₂ hpJ₂ e')
    rw [Matrix.map_mul,map_exchange ev (by rfl)] at he
    refine he.trans ?_
    ext i j
    by_cases hij : i=j <;> simp [Matrix.one_apply,hij,ev,evaluationStar]
    rfl
  have hSJ : Sᴴ*blockPair J₁ J₂=blockPair J₁ J₂*S := by
    have he := congrArg (fun M => M.map ev) (projectionIsometry_exchange_orthogonal p₁ (J₁.map (constantStar Sphere R))
      p₂ (J₂.map (constantStar Sphere R)) hp₁ hJ₁ hJJ₁ hpJ₁ hp₂ hJ₂ hJJ₂ hpJ₂ e')
    rw [Matrix.map_mul,Matrix.map_mul,map_conjTranspose,map_exchange ev (by rfl)] at he
    have hEval : (blockPair (J₁.map (constantStar Sphere R)) (J₂.map (constantStar Sphere R))).map ev=blockPair J₁ J₂ := by
      ext (i|i) (j|j) <;> rfl
    simpa only [hEval] using he
  have hTransport : S*rightBlock (p₂.map ev)=leftBlock (p₁.map ev)*S := by
    have he := congrArg (fun M => M.map ev) (projectionIsometry_exchange_transports p₁ (J₁.map (constantStar Sphere R))
      p₂ (J₂.map (constantStar Sphere R)) hp₁ hJ₁ hJJ₁ hpJ₁ hp₂ hJ₂ hJJ₂ hpJ₂ e')
    rw [Matrix.map_mul,Matrix.map_mul,map_exchange ev (by rfl),map_rightBlock,map_leftBlock] at he
    exact he
  let P := flatLineBase p
  let PH := evaluateMatrixFamily H.projection
  let PL := evaluateMatrixFamily L.projection
  let Q := hyperbolicProjection (PH OnePoint.infty)
  let T := hyperbolicProjection (PL OnePoint.infty)
  have hP₁eval (x : Sphere) : p₁.map (evaluationStar Sphere R x)=
      blockPair (Matrix.comp ScalarIndex ScalarIndex (d⊕d) (d⊕d) R (sphereLineLift p hδ x))
        (hyperbolicProjection (PH x)) := by
    change (blockPair a.projection (hyperbolicProjection H.projection)).map (evaluationStar Sphere R x)=_
    rw [map_blockPair,sphereLineLiftData_eval]
    congr 1
    simp [hyperbolicProjection,fromBlocks_map,map_conjTranspose,PH,evaluateMatrixFamily]
  have hP₂eval (x : Sphere) : p₂.map (evaluationStar Sphere R x)=blockPair P (hyperbolicProjection (PL x)) := by
    change (blockPair b.projection (hyperbolicProjection L.projection)).map (evaluationStar Sphere R x)=_
    rw [map_blockPair,lineLiftReferenceData_eval]
    congr 1
    simp [hyperbolicProjection,fromBlocks_map,map_conjTranspose,PL,evaluateMatrixFamily]
  have hp₁base : p₁.map ev=blockPair P Q := by
    rw [show p₁.map ev=p₁.map (evaluationStar Sphere R OnePoint.infty) from rfl,hP₁eval,sphereLineLift_infty]
    rfl
  have hp₂base : p₂.map ev=blockPair P T := hP₂eval _
  rw [hp₁base,hp₂base] at hTransport
  have hBase : S*leftBlock (blockPair P Q)*S=rightBlock (blockPair P T) := by
    rw [mul_assoc,← hTransport,← mul_assoc,hS,one_mul]
  have hPH (x : Sphere) : PH x*PH x=PH x := by
    change H.projection.map (evaluationStar Sphere R x)*H.projection.map (evaluationStar Sphere R x)=_
    rw [← Matrix.map_mul,H.projection_sq]
    rfl
  have hPL (x : Sphere) : PL x*PL x=PL x := by
    change L.projection.map (evaluationStar Sphere R x)*L.projection.map (evaluationStar Sphere R x)=_
    rw [← Matrix.map_mul,L.projection_sq]
    rfl
  exact sphericalClutch_vanish p hp hpJ hδ PH PL hPH hPL S hS hSJ hBase F hF hFJ
    (fun x => by rw [hF0,hP₂eval]) (fun x => by rw [hF1,hP₁eval])
    (fun t => by rw [hFb,hP₂eval])

end Final

end Novikov.BottIndex
