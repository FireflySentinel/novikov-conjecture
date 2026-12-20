module

public import Novikov.ProjectionWords
public import Novikov.OperatorTimeIdeal
public import Novikov.OperatorParityExtension
public import Novikov.OperatorTestMul
public import Novikov.FlatConnection

@[expose] public section

noncomputable section

namespace Novikov

open IntegratedWords PathCalculus

section Algebra

variable {A : Type*} [Ring A] [Algebra ℝ A]

def correctedHomotopy (P hStar hx hy Rx Ry : A) : A :=
  let R := Ry * Rx
  (P-R) * (hStar + (1/2:ℝ) • (Ry*hx+hy*Rx)) * (P-R)

def correctedQ (P d hStar hx hy Rx Ry : A) : A :=
  let h := correctedHomotopy P hStar hx hy Rx Ry
  d + h*d*h

theorem correctedHomotopy_flat (P hx hy Rx Ry : A) :
    correctedHomotopy P ((1/2:ℝ) • (hx+hy)) hx hy Rx Ry =
      FlatConnection.homotopyAtFlat P Rx Ry hx hy := rfl

theorem correctedQ_flat (P d hx hy Rx Ry : A) :
    correctedQ P d ((1/2:ℝ) • (hx+hy)) hx hy Rx Ry =
      FlatConnection.QAtFlat P d Rx Ry hx hy := rfl

def correctedDefectTerm (d h u c : A) : A :=
  let l := c*d-h*u
  let z := c*h*d-h*l
  show A from -(c + (u + (l*h + (h*l + h*z*h))))

omit [Algebra ℝ A] in
theorem correctedDefectTerm_eq (P d h : A) (hPd : P*d=d) (hPh : P*h=h) :
    P-(d+h*d*h)*(d+h*d*h) = correctedDefectTerm d h (d*d) (d*h+h*d-P) := by
  let c := d*h+h*d-P
  have hL : c*d-h*(d*d)=d*h*d-d := by
    unfold c
    rw [sub_mul,add_mul,hPd]
    noncomm_ring
  have hZ : c*h*d-h*(d*h*d-d)=d*h*h*d := by
    unfold c
    rw [sub_mul,add_mul,hPh]
    noncomm_ring
  change P-(d+h*d*h)*(d+h*d*h) = correctedDefectTerm d h (d*d) c
  unfold correctedDefectTerm
  dsimp only
  rw [hL,hZ]
  unfold c
  noncomm_ring

omit [Algebra ℝ A] in
theorem correctedDefectTerm_add (d h u v c e : A) :
    correctedDefectTerm d h (u+v) (c+e) =
      correctedDefectTerm d h u c + correctedDefectTerm d h v e := by
  unfold correctedDefectTerm
  dsimp only
  noncomm_ring

theorem correctedHomotopy_decomposition (P hStar hx hy Rx Ry : A)
    (hPh : P*hStar=hStar) (hhP : hStar*P=hStar)
    (hPRS : P*(Ry*hx)=Ry*hx) (hRSP : (Ry*hx)*P=Ry*hx)
    (hPHS : P*(hy*Rx)=hy*Rx) (hHSP : (hy*Rx)*P=hy*Rx) :
    let R := Ry*Rx
    let Sx := (1/2:ℝ) • (hy*Rx)
    let Sy := (1/2:ℝ) • (Ry*hx)
    let B := hStar + (Sy+Sx)
    correctedHomotopy P hStar hx hy Rx Ry-hStar =
      (Sx - (R*B + (P-R)*B*R)) + Sy := by
  intro R Sx Sy B
  have hPB : P*B=B := by
    dsimp only [B,Sy,Sx]
    rw [mul_add,hPh,mul_add,mul_smul_comm,mul_smul_comm,hPRS,hPHS]
  have hBP : B*P=B := by
    dsimp only [B,Sy,Sx]
    rw [add_mul,hhP,add_mul,smul_mul_assoc,smul_mul_assoc,hRSP,hHSP]
  have h : correctedHomotopy P hStar hx hy Rx Ry=(P-R)*B*(P-R) := by
    unfold correctedHomotopy
    rw [smul_add]
  rw [h]
  calc
    _ = (P*B)*P-R*(B*P)-(P-R)*B*R-hStar := by noncomm_ring
    _ = _ := by rw [hPB,hBP]; unfold B; abel

theorem correctedProjection_defect (P d hStar hx hy Rx Ry ux uy cx cy : A)
    (hPd : P*d=d) (hPhStar : P*hStar=hStar) (hhStarP : hStar*P=hStar)
    (hPR : P*(Ry*Rx)=Ry*Rx) (hP : P*P=P)
    (hPRS : P*(Ry*hx)=Ry*hx) (hRSP : (Ry*hx)*P=Ry*hx)
    (hPHS : P*(hy*Rx)=hy*Rx) (hHSP : (hy*Rx)*P=hy*Rx)
    (hu : d*d=ux+uy) (hc : d*hStar+hStar*d-P=cx+cy) :
    let R := Ry*Rx
    let Sx := (1/2:ℝ) • (hy*Rx)
    let Sy := (1/2:ℝ) • (Ry*hx)
    let B := hStar + (Sy+Sx)
    let tx := Sx-(R*B+(P-R)*B*R)
    let ty := Sy
    let h := correctedHomotopy P hStar hx hy Rx Ry
    let Q := correctedQ P d hStar hx hy Rx Ry
    P-Q*Q = correctedDefectTerm d h ux (cx+(d*tx+tx*d)) +
      correctedDefectTerm d h uy (cy+(d*ty+ty*d)) := by
  intro R Sx Sy B tx ty h Q
  have hPh : P*h=h := by
    let E := P-R
    let B0 := hStar+(1/2:ℝ) • (Ry*hx+hy*Rx)
    have he : P*E=E := by unfold E; rw [mul_sub,hP,hPR]
    change P*(E*B0*E)=E*B0*E
    rw [← mul_assoc,← mul_assoc,he]
  have ht : h-hStar=tx+ty := correctedHomotopy_decomposition _ _ _ _ _ _ hPhStar hhStarP hPRS hRSP hPHS hHSP
  have hh : h=hStar+(tx+ty) := by rw [← ht]; abel
  have hc' : d*h+h*d-P = (cx+(d*tx+tx*d))+(cy+(d*ty+ty*d)) := by
    rw [hh]
    calc
      _ = (d*hStar+hStar*d-P)+(d*tx+tx*d)+(d*ty+ty*d) := by noncomm_ring
      _ = _ := by rw [hc]; abel
  change P-(d+h*d*h)*(d+h*d*h) = _
  rw [correctedDefectTerm_eq P d h hPd hPh,hu,hc',correctedDefectTerm_add]

variable [StarRing A] [StarModule ℝ A]

theorem correctedHomotopy_star (P hStar hx hy Rx Ry : A)
    (hP : star P=P) (hh : star hStar=hStar) (hR : star Rx=Ry) (hH : star hx=hy) :
    star (correctedHomotopy P hStar hx hy Rx Ry)=correctedHomotopy P hStar hx hy Rx Ry := by
  have hRy : star Ry=Rx := by rw [← hR,star_star]
  have hHy : star hy=hx := by rw [← hH,star_star]
  unfold correctedHomotopy
  simp only [star_mul,star_sub,star_add,star_smul,star_trivial,hP,hh,hR,hRy,hH,hHy]
  rw [add_comm (hy*Rx) (Ry*hx),mul_assoc]

theorem correctedQ_star (P d hStar hx hy Rx Ry : A)
    (hP : star P=P) (hd : star d=d) (hh : star hStar=hStar) (hR : star Rx=Ry) (hH : star hx=hy) :
    star (correctedQ P d hStar hx hy Rx Ry)=correctedQ P d hStar hx hy Rx Ry := by
  dsimp only [correctedQ]
  simp only [star_add,star_mul,hd,correctedHomotopy_star _ _ _ _ _ _ hP hh hR hH,mul_assoc]

omit [StarRing A] [StarModule ℝ A] in
theorem correctedHomotopy_odd (P hStar hx hy Rx Ry g : A)
    (hP : g*P=P*g) (hh : g*hStar= -(hStar*g))
    (hgRx : g*Rx=Rx*g) (hgRy : g*Ry=Ry*g) (hgHx : g*hx= -(hx*g)) (hgHy : g*hy= -(hy*g)) :
    g*correctedHomotopy P hStar hx hy Rx Ry= -(correctedHomotopy P hStar hx hy Rx Ry*g) := by
  let R := P-Ry*Rx
  let B := hStar+(1/2:ℝ) • (Ry*hx+hy*Rx)
  have hR : g*R=R*g := by
    unfold R
    rw [mul_sub,sub_mul,hP,← mul_assoc g Ry Rx,hgRy,mul_assoc Ry g Rx,hgRx,← mul_assoc]
  have hB : g*B= -(B*g) := by
    unfold B
    simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,hh]
    have h1 : g*(Ry*hx)= -(Ry*hx*g) := by
      rw [← mul_assoc g Ry hx,hgRy,mul_assoc Ry g hx,hgHx,mul_neg,← mul_assoc]
    have h2 : g*(hy*Rx)= -(hy*Rx*g) := by
      rw [← mul_assoc g hy Rx,hgHy,neg_mul,mul_assoc hy g Rx,hgRx,← mul_assoc]
    rw [h1,h2]
    module
  change g*(R*B*R)= -(R*B*R*g)
  calc
    _ = (g*R)*B*R := by noncomm_ring
    _ = R*(g*B)*R := by rw [hR,mul_assoc R g B]
    _ = _ := by rw [hB]; noncomm_ring [hR]

omit [StarRing A] [StarModule ℝ A] in
theorem correctedQ_odd (P d hStar hx hy Rx Ry g : A)
    (hP : g*P=P*g) (hd : g*d= -(d*g)) (hh : g*hStar= -(hStar*g))
    (hgRx : g*Rx=Rx*g) (hgRy : g*Ry=Ry*g) (hgHx : g*hx= -(hx*g)) (hgHy : g*hy= -(hy*g)) :
    g*correctedQ P d hStar hx hy Rx Ry= -(correctedQ P d hStar hx hy Rx Ry*g) := by
  let h := correctedHomotopy P hStar hx hy Rx Ry
  have hH : g*h= -(h*g) := correctedHomotopy_odd _ _ _ _ _ _ _ hP hh hgRx hgRy hgHx hgHy
  change g*(d+h*d*h)= -((d+h*d*h)*g)
  have he : g*(h*d*h)= -(h*d*h*g) := by
    calc
      _ = (g*h)*d*h := by noncomm_ring
      _ = -(h*(g*d)*h) := by rw [hH]; noncomm_ring
      _ = (h*d)*(g*h) := by rw [hd]; noncomm_ring
      _ = _ := by rw [hH]; noncomm_ring
  rw [mul_add,add_mul,hd,he,neg_add]

end Algebra

end Novikov

namespace Novikov.PathCalculus

open IntegratedWords

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {R : RegularPathConnection G} {τ : Set.Icc (0:ℝ) 1}
    {α : Bost.IsometricAction ℂ G A} {p : Bost.CrossedProduct α}

local instance : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

omit [Countable G] in
theorem ofSeries_sub (a b : AdmissibleSeries) :
    ofSeries R τ α p (a.sub b) = ofSeries R τ α p a - ofSeries R τ α p b := by
  rw [AdmissibleSeries.sub,ofSeries_add,ofSeries_neg,sub_eq_add_neg]

theorem projectionDefect_decompose (hc : TestMulCongruence R τ α p) (hp : p*p=p) :
    letI := operatorRing hc
    1 - ofSeries R τ α p projectionQ * ofSeries R τ α p projectionQ =
      ofSeries R τ α p (projectionDefectSide .x).1 + ofSeries R τ α p (projectionDefectSide .y).1 := by
  let instRing := operatorRing hc
  let instAlgebra := operatorRealAlgebra hc
  let F := ofSeries R τ α p
  let d := F projectionDifferential
  let k := F Ak
  let hx := F (projectionSideHomotopy .x)
  let hy := F (projectionSideHomotopy .y)
  let rx := F (projectionSideRemainder .x).1
  let ry := F (projectionSideRemainder .y).1
  let R' := ry*rx
  let sx := (1/2:ℝ) • (hy*rx)
  let sy := (1/2:ℝ) • (ry*hx)
  let b := k+(sy+sx)
  let tx := sx-(R'*b+(1-R')*b*R')
  let h := correctedHomotopy 1 k hx hy rx ry
  let ux := F (projectionSquareError .x).1
  let uy := F (projectionSquareError .y).1
  let cx := F ⟨contractionError .x,(contractionError_representative .x).1⟩
  let cy := F ⟨contractionError .y,(contractionError_representative .y).1⟩
  have hd : d*d=ux+uy := by
    unfold d ux uy F
    rw [← ofSeries_mul hc,← ofSeries_add]
    apply (ofSeries_eq_iff _ _ _ _ _ _).2
    intro x y g
    exact (defectSquare_evaluation R τ α p hp x y g).trans
      (evaluateSeries_add R τ α p (projectionSquareError .x).1 (projectionSquareError .y).1 x y g).symm
  have hk : d*k+k*d-1=cx+cy := by
    unfold d k cx cy F
    rw [← ofSeries_mul hc,← ofSeries_mul hc,← ofSeries_add,← ofSeries_one,← ofSeries_sub,← ofSeries_add]
    apply (ofSeries_eq_iff _ _ _ _ _ _).2
    intro x y g
    let ab := (projectionDifferential.mul Ak).add (Ak.mul projectionDifferential)
    let I := AdmissibleSeries.one
    change evaluateSeries (R.connection τ) α p (sumRaw ab.1 I.neg.1) x y g =
      evaluateSeries (R.connection τ) α p (sumRaw (contractionError .x) (contractionError .y)) x y g
    rw [evaluateSeries_add R τ α p ab I.neg,show I.neg.1=negRaw I.1 from rfl,evaluateSeries_negRaw,← sub_eq_add_neg]
    exact (defectContraction_evaluation R τ α p hp x y g).trans
      (evaluateSeries_add R τ α p ⟨contractionError .x,(contractionError_representative .x).1⟩
        ⟨contractionError .y,(contractionError_representative .y).1⟩ x y g).symm
  have hR : F projectionRemainder = R' :=
    ofSeries_mul hc (projectionSideRemainder .y).1 (projectionSideRemainder .x).1
  have hmX : F projectionMiddleX.1=sx := by
    change ofSeries R τ α p (((projectionSideHomotopy .y).mul (projectionSideRemainder .x).1).smul (1/2)) = _
    rw [ofSeries_smul,ofSeries_mul hc]
  have hmY : F projectionMiddleY.1=sy := by
    unfold F sy hx ry projectionMiddleY
    change ofSeries R τ α p (((projectionSideRemainder .y).1.mul (projectionSideHomotopy .x)).smul (1/2)) = _
    rw [ofSeries_smul,ofSeries_mul hc]
  have hm : F projectionMiddle=b := by
    simp only [projectionMiddle,F,ofSeries_add]
    change k+(F projectionMiddleY.1+F projectionMiddleX.1)=_
    rw [hmX,hmY]
  have hE : F projectionCorner=1-R' := by
    unfold projectionCorner F
    rw [ofSeries_sub,ofSeries_one]
    exact congrArg (1-·) hR
  have hh : F projectionHomotopy=h := by
    simp only [projectionHomotopy,F,ofSeries_mul hc]
    change (F projectionCorner * F projectionMiddle)*F projectionCorner=h
    rw [hE,hm]
    unfold h correctedHomotopy b sy sx
    rw [smul_add]
  have hQ : F projectionQ=correctedQ 1 d k hx hy rx ry := by
    simp only [projectionQ,F,ofSeries_mul hc,ofSeries_add]
    change d+F projectionHomotopy*d*F projectionHomotopy=_
    rw [hh]
    rfl
  have htX : F projectionHomotopyChangeX.1=tx := by
    change F (projectionMiddleX.1.sub ((projectionRemainder.mul projectionMiddle).add
      ((projectionCorner.mul projectionMiddle).mul projectionRemainder)))=_
    simp only [F,ofSeries_sub,ofSeries_add,ofSeries_mul hc]
    change F projectionMiddleX.1-(F projectionRemainder * F projectionMiddle+
      F projectionCorner*F projectionMiddle*F projectionRemainder)=_
    rw [hmX,hR,hm,hE]
  have htY : F projectionHomotopyChangeY.1=sy := hmY
  have hcX : F (projectionContractionError .x).1=cx+(d*tx+tx*d) := by
    change F (AdmissibleSeries.add _ ((projectionDifferential.mul projectionHomotopyChangeX.1).add
      (projectionHomotopyChangeX.1.mul projectionDifferential)))=_
    simp only [F,ofSeries_add,ofSeries_mul hc]
    change cx+(d*F projectionHomotopyChangeX.1+F projectionHomotopyChangeX.1*d)=_
    rw [htX]
  have hcY : F (projectionContractionError .y).1=cy+(d*sy+sy*d) := by
    change F (AdmissibleSeries.add _ ((projectionDifferential.mul projectionHomotopyChangeY.1).add
      (projectionHomotopyChangeY.1.mul projectionDifferential)))=_
    simp only [F,ofSeries_add,ofSeries_mul hc]
    change cy+(d*F projectionHomotopyChangeY.1+F projectionHomotopyChangeY.1*d)=_
    rw [htY]
  have hz (s : Side) :
      F (projectionDefectSide s).1=correctedDefectTerm d h (F (projectionSquareError s).1)
        (F (projectionContractionError s).1) := by
    simp only [projectionDefectSide,SideSeries.add,SideSeries.neg,SideSeries.sub,SideSeries.mulLeft,
      SideSeries.mulRight,F,ofSeries_neg,ofSeries_add,ofSeries_mul hc]
    have he : ofSeries R τ α p projectionHomotopy=h := hh
    simp only [correctedDefectTerm,sub_eq_add_neg,he]
    rfl
  change 1-F projectionQ*F projectionQ = F (projectionDefectSide .x).1 + F (projectionDefectSide .y).1
  rw [hQ,hz,hz,hcX,hcY]
  exact correctedProjection_defect _ _ _ _ _ _ _ _ _ _ _ (one_mul _) (one_mul _) (mul_one _)
    (one_mul _) (one_mul _) (one_mul _) (mul_one _) (one_mul _) (mul_one _) hd hk

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords Novikov.Formal

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {R : RegularPathConnection G} {τ : Set.Icc (0:ℝ) 1}
    {α : Bost.IsometricAction ℂ G A} {p : Bost.CrossedProduct α}

local instance : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

theorem projectionQ_formula (hc : TestMulCongruence R τ α p) :
    letI := operatorRing hc
    letI := operatorRealAlgebra hc
    let F := ofSeries R τ α p
    F projectionQ = correctedQ 1 (F projectionDifferential) (F Ak)
      (F (projectionSideHomotopy .x)) (F (projectionSideHomotopy .y))
      (F (projectionSideRemainder .x).1) (F (projectionSideRemainder .y).1) := by
  let instRing := operatorRing hc
  let instAlgebra := operatorRealAlgebra hc
  intro F
  have hR : F projectionRemainder=F (projectionSideRemainder .y).1 * F (projectionSideRemainder .x).1 :=
    ofSeries_mul hc (projectionSideRemainder .y).1 (projectionSideRemainder .x).1
  have hX : F projectionMiddleX.1=(1/2:ℝ) • (F (projectionSideHomotopy .y)*F (projectionSideRemainder .x).1) :=
    (ofSeries_smul R τ α p _ _).trans (congrArg ((1/2:ℝ) • ·) (ofSeries_mul hc _ _))
  have hY : F projectionMiddleY.1=(1/2:ℝ) • (F (projectionSideRemainder .y).1*F (projectionSideHomotopy .x)) :=
    (ofSeries_smul R τ α p _ _).trans (congrArg ((1/2:ℝ) • ·) (ofSeries_mul hc _ _))
  have hE : F projectionCorner=1-F (projectionSideRemainder .y).1 * F (projectionSideRemainder .x).1 :=
    (ofSeries_sub _ _).trans (congrArg₂ (·-·) (ofSeries_one R τ α p) hR)
  simp only [projectionQ,projectionHomotopy,projectionMiddle,F,ofSeries_add,ofSeries_mul hc]
  have he : ofSeries R τ α p projectionCorner = _ := hE
  have hx : ofSeries R τ α p projectionMiddleX.1 = _ := hX
  have hy : ofSeries R τ α p projectionMiddleY.1 = _ := hY
  rw [he,hx,hy]
  simp only [correctedQ,correctedHomotopy,smul_add,F]

theorem operatorParity_ofSeries (a : AdmissibleSeries) :
    operatorSideParity .x (operatorSideParity .y (ofSeries R τ α p a)) =
      ofSeries R τ α p ⟨parityRaw a.1,parityRaw_admissible a.2⟩ := by
  rw [← ofSeries_sideParity,← ofSeries_sideParity]
  exact congrArg (ofSeries R τ α p) (Subtype.ext (rawSideParity_total _))

theorem ofSeries_AW_star (hs : TestStarCongruence R τ α p) :
    star (ofSeries R τ α p AW) = ofSeries R τ α p AW := by
  rw [← ofSeries_star hs]
  apply (ofSeries_eq_iff _ _ _ _ _ _).2
  intro x y g
  exact actual_Achi_selfAdjoint R τ α p Ser.W (SeriesBound_weaken Ser.W_bound (by decide)) Ser.W_sa x y g

theorem ofSeries_Ak_star (hs : TestStarCongruence R τ α p) :
    star (ofSeries R τ α p Ak) = ofSeries R τ α p Ak := by
  rw [← ofSeries_star hs]
  apply (ofSeries_eq_iff _ _ _ _ _ _).2
  intro x y g
  exact actual_Achi_selfAdjoint R τ α p Ser.k (SeriesBound_weaken Ser.k_bound (by decide)) Ser.k_sa x y g

theorem ofSeries_projectionDifferential_star (hs : TestStarCongruence R τ α p) :
    star (ofSeries R τ α p projectionDifferential) = ofSeries R τ α p projectionDifferential := by
  rw [← ofSeries_star hs]
  let D : AdmissibleSeries := ⟨differentialRaw,zeroTimeRaw_admissible _⟩
  have he : projectionDifferential = D.add AW := rfl
  have h : (D.add AW).star=D.star.add AW.star := by
    apply Subtype.ext
    funext m
    exact List.map_append
  rw [he,h,ofSeries_add,ofSeries_add]
  exact congrArg₂ (·+·) (ofSeries_rawPerm _ _ _ _ D.star D differentialRaw_star)
    ((ofSeries_star hs AW).trans (ofSeries_AW_star hs))

theorem ofSeries_projectionSideHomotopy_star (hs : TestStarCongruence R τ α p) (s : Side) :
    star (ofSeries R τ α p (projectionSideHomotopy s)) = ofSeries R τ α p (projectionSideHomotopy s.other) := by
  rw [← ofSeries_star hs]
  exact congrArg (ofSeries R τ α p) (Subtype.ext (starRaw_homotopySide s))

theorem ofSeries_projectionSideRemainder_star (hs : TestStarCongruence R τ α p) (s : Side) :
    star (ofSeries R τ α p (projectionSideRemainder s).1) = ofSeries R τ α p (projectionSideRemainder s.other).1 := by
  rw [← ofSeries_star hs]
  exact congrArg (ofSeries R τ α p) (Subtype.ext (starRaw_remainderSide s))

theorem ofSeries_projectionQ_star (hc : TestMulCongruence R τ α p) (hs : TestStarCongruence R τ α p) :
    star (ofSeries R τ α p projectionQ) = ofSeries R τ α p projectionQ := by
  let instRing := operatorRing hc
  let instAlgebra := operatorRealAlgebra hc
  let instStar := operatorStarRing hc hs
  let instStarModule := projectionOperator_starModule hc hs
  rw [projectionQ_formula hc]
  exact correctedQ_star _ _ _ _ _ _ _ (star_one _) (ofSeries_projectionDifferential_star hs)
    (ofSeries_Ak_star hs) (ofSeries_projectionSideRemainder_star hs .x) (ofSeries_projectionSideHomotopy_star hs .x)

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords Formal

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {R : RegularPathConnection G} {τ : Set.Icc (0:ℝ) 1}
    {α : Bost.IsometricAction ℂ G A} {p : Bost.CrossedProduct α}

local instance : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

def operatorTotalParity (a : OperatorAlgebra R τ α p) :=
  operatorSideParity .x (operatorSideParity .y a)

theorem operatorTotalParity_add (a b : OperatorAlgebra R τ α p) :
    operatorTotalParity (a+b) = operatorTotalParity a+operatorTotalParity b := by
  simp only [operatorTotalParity,operatorSideParity_add]

theorem operatorTotalParity_AW :
    operatorTotalParity (ofSeries R τ α p AW) = -ofSeries R τ α p AW := by
  unfold operatorTotalParity
  rw [operatorParity_ofSeries,← ofSeries_neg]
  apply (ofSeries_eq_iff _ _ _ _ _ _).2
  intro x y g
  rw [show (AW.neg).1=negRaw AW.1 from rfl,evaluateSeries_negRaw]
  exact actual_Achi_odd R τ α p Ser.W (SeriesBound_weaken Ser.W_bound (by decide)) Ser.W_odd x y g

theorem operatorTotalParity_Ak :
    operatorTotalParity (ofSeries R τ α p Ak) = -ofSeries R τ α p Ak := by
  unfold operatorTotalParity
  rw [operatorParity_ofSeries,← ofSeries_neg]
  apply (ofSeries_eq_iff _ _ _ _ _ _).2
  intro x y g
  rw [show (Ak.neg).1=negRaw Ak.1 from rfl,evaluateSeries_negRaw]
  exact actual_Achi_odd R τ α p Ser.k (SeriesBound_weaken Ser.k_bound (by decide)) Ser.k_odd x y g

theorem operatorTotalParity_projectionDifferential :
    operatorTotalParity (ofSeries R τ α p projectionDifferential) =
      -ofSeries R τ α p projectionDifferential := by
  let D : AdmissibleSeries := ⟨differentialRaw,zeroTimeRaw_admissible _⟩
  have he : projectionDifferential = D.add AW := rfl
  have hD : operatorTotalParity (ofSeries R τ α p D) = -ofSeries R τ α p D := by
    unfold operatorTotalParity
    rw [operatorParity_ofSeries,← ofSeries_neg]
    exact congrArg (ofSeries R τ α p) (Subtype.ext differentialRaw_parity)
  rw [he,ofSeries_add,operatorTotalParity_add,hD,operatorTotalParity_AW,neg_add]

theorem operatorTotalParity_homotopySide (s : Side) :
    operatorTotalParity (ofSeries R τ α p (projectionSideHomotopy s)) =
      -ofSeries R τ α p (projectionSideHomotopy s) := by
  unfold operatorTotalParity
  rw [operatorParity_ofSeries,← ofSeries_neg]
  exact congrArg (ofSeries R τ α p) (Subtype.ext (parityRaw_homotopySide s))

theorem operatorTotalParity_remainderSide (s : Side) :
    operatorTotalParity (ofSeries R τ α p (projectionSideRemainder s).1) =
      ofSeries R τ α p (projectionSideRemainder s).1 := by
  unfold operatorTotalParity
  rw [operatorParity_ofSeries]
  exact congrArg (ofSeries R τ α p) (Subtype.ext (parityRaw_remainderSide s))

theorem projectionOperatorAction_total (hc : TestMulCongruence R τ α p)
    (a : OperatorAlgebra R τ α p) :
    letI := operatorRing hc
    letI := projectionOperatorAction hc
    (parityX*parityY) • ((0,a) : ℝ × OperatorAlgebra R τ α p) = (0,operatorTotalParity a) := by
  let instRing := operatorRing hc
  let instAction := projectionOperatorAction hc
  rw [mul_smul]
  change parityApply _ _ parityX (parityApply _ _ parityY (0,a)) = _
  simp only [parityApply_x,parityApply_y]
  rfl

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords SkewMonoidAlgebra

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {R : RegularPathConnection G} {τ : Set.Icc (0:ℝ) 1}
    {α : Bost.IsometricAction ℂ G A} {p : Bost.CrossedProduct α}

local instance : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

theorem operatorTotalParity_projectionQ (hc : TestMulCongruence R τ α p) :
    operatorTotalParity (ofSeries R τ α p projectionQ) = -ofSeries R τ α p projectionQ := by
  let instRing := operatorRing hc
  let instAlgebra := operatorRealAlgebra hc
  let ψ := (operatorSideParityRing hc .x).comp (operatorSideParityRing hc .y)
  let F := ofSeries R τ α p
  let hx := F (projectionSideHomotopy .x)
  let hy := F (projectionSideHomotopy .y)
  let rx := F (projectionSideRemainder .x).1
  let ry := F (projectionSideRemainder .y).1
  let d := F projectionDifferential
  let k := F Ak
  have hs (r : ℝ) (a : OperatorAlgebra R τ α p) : ψ (r • a) = r • ψ a := by
    change operatorSideParity .x (operatorSideParity .y (r • a)) = _
    rw [operatorSideParity_scale,operatorSideParity_scale]
    rfl
  have hd : ψ d = -d := operatorTotalParity_projectionDifferential
  have hk : ψ k = -k := operatorTotalParity_Ak
  have hX : ψ hx = -hx := operatorTotalParity_homotopySide .x
  have hY : ψ hy = -hy := operatorTotalParity_homotopySide .y
  have hRx : ψ rx = rx := operatorTotalParity_remainderSide .x
  have hRy : ψ ry = ry := operatorTotalParity_remainderSide .y
  rw [projectionQ_formula hc]
  change ψ (correctedQ 1 d k hx hy rx ry) = -(correctedQ 1 d k hx hy rx ry)
  simp only [correctedQ,correctedHomotopy,map_add,map_one,map_mul,map_sub,hs,hd,hk,hX,hY,hRx,hRy,
    mul_neg,neg_mul,← neg_add,smul_neg,neg_neg]

structure ProjectionOperatorTerms (B : Type*) where
  P : B
  Q : B
  grading : B
  parityX : B
  defectX : B
  defectY : B

def ProjectionOperatorTerms.matrix {B : Type*} [Ring B] [Algebra ℝ B] [StarRing B]
    (t : ProjectionOperatorTerms B) : Matrix (Fin 4) (Fin 4) B :=
  projectionConstruct t.P t.Q t.grading t.parityX t.defectX t.defectY

structure ProjectionOperatorRelations {B : Type*} [Ring B] [StarRing B] (t : ProjectionOperatorTerms B)
    (Ix Iy : Ideal B) : Prop where
  twoSidedX : Ix.IsTwoSided
  twoSidedY : Iy.IsTwoSided
  swap : ∀ a : B, star a∈Ix ↔ a∈Iy
  projection : t.P*t.P=t.P
  corner : t.Q=t.P*t.Q*t.P
  grading_square : t.grading*t.grading=1
  projection_star : star t.P=t.P
  corrected_star : star t.Q=t.Q
  grading_star : star t.grading=t.grading
  grading_commute : t.grading*t.P=t.P*t.grading
  grading_odd : t.grading*t.Q= -(t.Q*t.grading)
  parity_square : t.parityX*t.parityX=1
  parity_gram : star t.parityX*t.parityX=t.grading
  defectX_mem : t.defectX∈Ix
  defectY_mem : t.defectY∈Iy
  defect : t.P-t.Q*t.Q=t.defectX+t.defectY

theorem ProjectionOperatorRelations.valid {B : Type*} [Ring B] [StarRing B]
    {t : ProjectionOperatorTerms B} {Ix Iy : Ideal B} (h : ProjectionOperatorRelations t Ix Iy)
    [Algebra ℝ B] [StarModule ℝ B] :
    letI := h.twoSidedX
    letI := h.twoSidedY
    isProjection t.matrix ∧ projectionCongruent (projectionIdeal Ix Iy) t.matrix := by
  let instIx := h.twoSidedX
  let instIy := h.twoSidedY
  exact projectionConstruct_valid Ix Iy h.swap t.P t.Q t.grading t.parityX t.defectX t.defectY h.projection
    h.corner h.grading_square h.projection_star h.corrected_star h.grading_star h.grading_commute
    h.grading_odd h.parity_square h.parity_gram h.defectX_mem h.defectY_mem h.defect

def actualProjectionTerms (hc : TestMulCongruence R τ α p) :
    ProjectionOperatorTerms (ProjectionOperatorAlgebra R τ α p) := by
  letI := operatorRing hc
  exact ⟨parityCorner (1 : OperatorAlgebra R τ α p),parityCorner (ofSeries R τ α p projectionQ),
    outerParity (parityX*parityY),outerParity parityX,
    parityCorner (ofSeries R τ α p (projectionDefectSide .x).1),
    parityCorner (ofSeries R τ α p (projectionDefectSide .y).1)⟩

def actualProjection (hc : TestMulCongruence R τ α p) (hs : TestStarCongruence R τ α p) :
    Matrix (Fin 4) (Fin 4) (ProjectionOperatorAlgebra R τ α p) := by
  letI := projectionOperatorRing hc
  letI := projectionOperatorAlgebra hc
  letI := projectionOperatorStar hc hs
  exact (actualProjectionTerms hc).matrix

variable [Countable G]

theorem actualProjection_relations (hc : TestMulCongruence R τ α p) (hs : TestStarCongruence R τ α p)
    (hp : p*p=p) :
    letI := projectionOperatorRing hc
    letI := projectionOperatorStar hc hs
    ProjectionOperatorRelations (actualProjectionTerms hc) (projectionOperatorIdeal hc {.x})
      (projectionOperatorIdeal hc {.y}) := by
  let instRing := operatorRing hc
  let instStar := operatorStarRing hc hs
  let instAction := projectionOperatorAction hc
  let instOuterRing := projectionOperatorRing hc
  let instOuterStar := projectionOperatorStar hc hs
  let B := ProjectionOperatorAlgebra R τ α p
  let F := ofSeries R τ α p
  let P : B := parityCorner (1 : OperatorAlgebra R τ α p)
  let Q : B := parityCorner (F projectionQ)
  let g : B := outerParity (parityX*parityY)
  let u : B := outerParity parityX
  let zx : B := parityCorner (F (projectionDefectSide .x).1)
  let zy : B := parityCorner (F (projectionDefectSide .y).1)
  have hP : P*P=P := by unfold P; rw [← parityCorner_mul,one_mul]
  have hQ : Q=P*Q*P := by unfold Q P; rw [← parityCorner_mul,← parityCorner_mul,one_mul,mul_one]
  have hg : g*g=1 := outerParity_square _
  have hu : u*u=1 := outerParity_square _
  have hsP : star P=P := by
    change parityExtensionStar P=P
    unfold P
    rw [parityCorner_star,star_one]
  have hsQ : star Q=Q := by
    change parityExtensionStar Q=Q
    unfold Q
    rw [parityCorner_star,ofSeries_projectionQ_star hc hs]
  have hsg : star g=g := by
    change parityExtensionStar g=g
    unfold g
    rw [outerParity_star,map_mul,paritySwap_x,paritySwap_y,mul_comm parityY parityX]
  have hsu : star u*u=g := by
    change parityExtensionStar u*u=g
    unfold u g
    rw [outerParity_star,paritySwap_x,outerParity_mul,mul_comm parityY parityX]
  have hgP : g*P=P*g := by
    unfold g P
    rw [outerParity_corner,parityCorner_outerParity,projectionOperatorAction_total hc]
    have h1 : operatorTotalParity (1 : OperatorAlgebra R τ α p)=1 :=
      ((operatorSideParityRing hc .x).comp (operatorSideParityRing hc .y)).map_one
    rw [h1]
  have hgQ : g*Q= -(Q*g) := by
    unfold g Q
    rw [outerParity_corner,parityCorner_outerParity,projectionOperatorAction_total hc,
      operatorTotalParity_projectionQ hc,← single_neg]
    simp only [Prod.neg_mk,neg_zero]
    rfl
  have hzx : zx∈projectionOperatorIdeal hc {.x} :=
    parityCorner_mem_projectionOperatorIdeal hc _ ((mem_timeIdeal_singleton hc _ _).2
      ⟨_,(projectionDefectSide .x).2,rfl⟩)
  have hzy : zy∈projectionOperatorIdeal hc {.y} :=
    parityCorner_mem_projectionOperatorIdeal hc _ ((mem_timeIdeal_singleton hc _ _).2
      ⟨_,(projectionDefectSide .y).2,rfl⟩)
  have hZ : P-Q*Q=zx+zy := by
    unfold P Q zx zy
    rw [← parityCorner_mul,← parityCorner_sub,← parityCorner_add]
    exact congrArg parityCorner (projectionDefect_decompose hc hp)
  have hsI (a : B) : star a∈projectionOperatorIdeal hc {.x} ↔ a∈projectionOperatorIdeal hc {.y} :=
    projectionOperatorIdeal_star_iff hc hs a
  exact ⟨projectionOperatorIdeal_isTwoSided hc _,projectionOperatorIdeal_isTwoSided hc _,
    hsI,hP,hQ,hg,hsP,hsQ,hsg,hgP,hgQ,hu,hsu,hzx,hzy,hZ⟩

theorem actualProjection_productIdeal (hc : TestMulCongruence R τ α p) (hs : TestStarCongruence R τ α p)
    (hp : p*p=p) :
    letI := projectionOperatorRing (R:=R) (τ:=τ) (α:=α) (p:=p) hc
    letI := projectionOperatorStar (R:=R) (τ:=τ) (α:=α) (p:=p) hc hs
    isProjection (actualProjection hc hs) ∧
      projectionCongruent (projectionIdeal (projectionOperatorIdeal hc {.x}) (projectionOperatorIdeal hc {.y}))
        (actualProjection hc hs) := by
  let instRing := projectionOperatorRing (R:=R) (τ:=τ) (α:=α) (p:=p) hc
  let instAlgebra := projectionOperatorAlgebra (R:=R) (τ:=τ) (α:=α) (p:=p) hc
  let instStar := projectionOperatorStar (R:=R) (τ:=τ) (α:=α) (p:=p) hc hs
  let instStarModule := projectionOperatorStarModule (R:=R) (τ:=τ) (α:=α) (p:=p) hc hs
  have h := actualProjection_relations (R:=R) (τ:=τ) (α:=α) (p:=p) hc hs hp
  exact ProjectionOperatorRelations.valid h

theorem actualProjection_valid (hc : TestMulCongruence R τ α p) (hs : TestStarCongruence R τ α p)
    (hp : p*p=p) :
    letI := projectionOperatorRing (R:=R) (τ:=τ) (α:=α) (p:=p) hc
    letI := projectionOperatorStar (R:=R) (τ:=τ) (α:=α) (p:=p) hc hs
    isProjection (actualProjection hc hs) ∧
      projectionCongruent (projectionOperatorIdeal (R:=R) (τ:=τ) (α:=α) (p:=p) hc Set.univ) (actualProjection hc hs) := by
  let instRing := projectionOperatorRing (R:=R) (τ:=τ) (α:=α) (p:=p) hc
  let instStar := projectionOperatorStar (R:=R) (τ:=τ) (α:=α) (p:=p) hc hs
  have he := actualProjection_productIdeal (R:=R) (τ:=τ) (α:=α) (p:=p) hc hs hp
  exact ⟨he.1,fun i j => projectionOperatorIdeal_both (R:=R) (τ:=τ) (α:=α) (p:=p) hc (he.2 i j)⟩

end Novikov.PathCalculus

namespace Novikov.PathCalculus

open IntegratedWords

variable {G A : Type*} [Group G] [Countable G] [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {R : RegularPathConnection G} {τ : Set.Icc (0:ℝ) 1}
    {α : Bost.IsometricAction ℂ G A} {p : Bost.CrossedProduct α}

theorem actualProjection_hasDoubleTimeRepresentatives (hc : TestMulCongruence R τ α p)
    (hs : TestStarCongruence R τ α p) (hp : p*p=p) (i j : Fin 4) (g : ParityIndex) :
    letI := operatorRing hc
    letI := projectionOperatorAction hc
    let a := ((actualProjection hc hs i j)-(projectionZero : Matrix (Fin 4) (Fin 4) (ProjectionOperatorAlgebra R τ α p)) i j).coeff g
    a.1=0 ∧ ∃ b : AdmissibleSeries, (∀ s, HasSideSupport b.1 s 2) ∧
      ofSeries R τ α p b=a.2 := by
  let instRing := operatorRing hc
  let instAction := projectionOperatorAction hc
  let a := ((actualProjection hc hs i j)-(projectionZero : Matrix (Fin 4) (Fin 4) (ProjectionOperatorAlgebra R τ α p)) i j).coeff g
  have hb := (actualProjection_valid hc hs hp).2 i j
  have h' : a.1=0 ∧ a.2 ∈ timeIdeal hc Set.univ :=
    (mem_projectionOperatorIdeal hc _ _).mp hb g
  obtain ⟨b,hsupport,he⟩ := h'.2
  exact ⟨h'.1,b,fun s => hsupport s (Set.mem_univ _),he⟩

end Novikov.PathCalculus

namespace Novikov.Cut

open Bost PathCalculus
open scoped Matrix Matrix.Norms.Operator

variable {G A : Type*} [Group G] [Countable G] [NonUnitalCStarAlgebra A]
    {α : IsometricAction ℂ G A} [α.PreservesStar] {d : Type} [Fintype d] [DecidableEq d]

def actualProjection (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (p : Matrix d d (CutAlgebra α)) (J : Matrix d d ℂ) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hp : pᴴ*Moment.scalarPairing J=Moment.scalarPairing J*p) (hidem : p*p=p) :
    Matrix (Fin 4) (Fin 4) (ProjectionOperatorAlgebra R τ (wordAction α d) (coefficientLift α d p)) :=
  PathCalculus.actualProjection (operator_test_mul p J hJ hJJ hp hidem R τ)
    (operator_test_star p J hJ hJJ hp R τ)

theorem actualProjection_valid (R : RegularPathConnection G) (τ : Set.Icc (0:ℝ) 1)
    (p : Matrix d d (CutAlgebra α)) (J : Matrix d d ℂ) (hJ : Jᴴ=J) (hJJ : J*J=1)
    (hp : pᴴ*Moment.scalarPairing J=Moment.scalarPairing J*p) (hidem : p*p=p) :
    let hc := operator_test_mul p J hJ hJJ hp hidem R τ
    let hs := operator_test_star p J hJ hJJ hp R τ
    letI := projectionOperatorRing hc
    letI := projectionOperatorStar hc hs
    isProjection (actualProjection R τ p J hJ hJJ hp hidem) ∧
      projectionCongruent (projectionIdeal (projectionOperatorIdeal hc {.x}) (projectionOperatorIdeal hc {.y}))
        (actualProjection R τ p J hJ hJJ hp hidem) := by
  have hlift : coefficientLift α d p * coefficientLift α d p = coefficientLift α d p := by
    rw [← map_mul,hidem]
  exact PathCalculus.actualProjection_productIdeal (operator_test_mul p J hJ hJJ hp hidem R τ)
    (operator_test_star p J hJ hJJ hp R τ) hlift

end Novikov.Cut
