module

public import Novikov.WittLagrangian

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix

namespace Novikov.HermitianFormData

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

theorem witt_zero_of_transport_split (a : HermitianFormData R ι)
    (q : Matrix κ κ R) (hq : q*q=q)
    (F : Matrix κ ι R) (I S : Matrix ι κ R) (K : Matrix κ ι R)
    (u v : Matrix ι ι R)
    (hF : q*F*a.projection=F) (hS : a.projection*S*q=S)
    (hFS : F*S=q) (hFI : F*I=0) (hIK : I*K+S*F=a.projection)
    (hup : u*a.projection=u) (hpu : a.projection*u=u)
    (hvp : v*a.projection=v)
    (hvu : v*u=a.projection) (huv : u*v=a.projection)
    (hform : u*I=a.inverse*(F*v)ᴴ) : Witt.ofData a=0 := by
  have hqF : q*F=F := by
    calc
      q*F=q*(q*F*a.projection) := congrArg (q*·) hF.symm
      _=q*F*a.projection := by simp only [← Matrix.mul_assoc,hq]
      _=F := hF
  have hFp : F*a.projection=F := by
    calc
      F*a.projection=(q*F*a.projection)*a.projection := congrArg (·*a.projection) hF.symm
      _=q*F*a.projection := by rw [Matrix.mul_assoc (q*F),a.projection_sq]
      _=F := hF
  have hFV : q*(F*v)*a.projection=F*v := by
    rw [← Matrix.mul_assoc q F v,hqF,Matrix.mul_assoc F v a.projection,hvp]
  have hUS : a.projection*(u*S)*q=u*S := by
    calc
      _=u*(a.projection*S*q) := by
        rw [← Matrix.mul_assoc a.projection u S,hpu,
          ← Matrix.mul_assoc u (a.projection*S) q,← Matrix.mul_assoc u a.projection S,hup]
      _=u*S := by rw [hS]
  have hfs : (F*v)*(u*S)=q := by
    calc
      _=F*(v*u)*S := by simp only [Matrix.mul_assoc]
      _=q := by rw [hvu,hFp,hFS]
  have hfi : (F*v)*a.inverse*(F*v)ᴴ=0 := by
    calc
      _=(F*v)*(u*I) := by rw [Matrix.mul_assoc,← hform]
      _=F*(v*u)*I := by simp only [Matrix.mul_assoc]
      _=0 := by rw [hvu,hFp,hFI]
  have hspan : a.inverse*(F*v)ᴴ*(K*v)+(u*S)*(F*v)=a.projection := by
    calc
      _=(u*I)*(K*v)+(u*S)*(F*v) := by rw [← hform]
      _=u*(I*K+S*F)*v := by simp only [Matrix.mul_assoc,Matrix.mul_add,Matrix.add_mul]
      _=a.projection := by rw [hIK,hup,huv]
  let H := a.splitLagrangianIsometry q hq (F*v) (u*S) (K*v) hFV hUS hfs hfi hspan
  exact (Witt.ofData_isometry _ _ H).symm.trans (Witt.ofData_hyperbolic _ hq)

variable {ν : Type*} [Fintype ν]

section Corner

omit [StarRing R] [Algebra ℝ R] [StarModule ℝ R] in
private theorem matrixCorner_components (l : Matrix κ κ R) (r : Matrix ι ι R)
    (a : Matrix κ ι R) (hl : l*l=l) (hr : r*r=r) (h : l*a*r=a) :
    l*a=a ∧ a*r=a := by
  constructor
  · calc
      l*a=l*(l*a*r) := congrArg (l*·) h.symm
      _=l*a*r := by rw [← Matrix.mul_assoc l (l*a) r,← Matrix.mul_assoc l l a,hl]
      _=a := h
  · calc
      a*r=(l*a*r)*r := congrArg (·*r) h.symm
      _=l*a*r := by rw [Matrix.mul_assoc (l*a) r r,hr]
      _=a := h

end Corner

theorem witt_zero_of_middle_blocks
    (a : HermitianFormData R ι)
    (q : Matrix κ κ R) (hq : q*q=q) (r : Matrix ν ν R) (hr : r*r=r)
    (f : Matrix ν ι R) (dy η : Matrix ν κ R) (θ : Matrix κ ν R)
    (T : Matrix κ κ R)
    (hf : r*f*a.projection=f) (hd : r*dy*q=dy) (hη : r*η*qᴴ=η)
    (hθ : q*θ=θ) (hT : q*T*qᴴ=T)
    (hcorrect : θ+T*dyᴴ=(η-dy*T)ᴴ)
    (S : Matrix (ι ⊕ (κ ⊕ κ)) ν R) (K : Matrix ν (ι ⊕ (κ ⊕ κ)) R)
    (s : (a.negative.orthogonalSum (hyperbolic q hq)).projection*S*r=S)
    (hS : fromCols f (fromCols dy η)*S=r)
    (hfI : fromCols f (fromCols dy η) * fromRows (-(a.inverse*fᴴ)) (fromRows θ dyᴴ)=0)
    (hk : fromRows (-(a.inverse*fᴴ)) (fromRows θ dyᴴ)*K +
        S*fromCols f (fromCols dy η)=(a.negative.orthogonalSum (hyperbolic q hq)).projection) :
    Witt.ofData a=0 := by
  let b := a.negative.orthogonalSum (hyperbolic q hq)
  let p := b.projection
  let N : Matrix (ι⊕(κ⊕κ)) (ι⊕(κ⊕κ)) R := fromBlocks 0 0 0 (fromBlocks 0 T 0 0)
  let F : Matrix ν (ι⊕(κ⊕κ)) R := fromCols f (fromCols dy η)
  let I : Matrix (ι⊕(κ⊕κ)) ν R := fromRows (-(a.inverse*fᴴ)) (fromRows θ dyᴴ)
  let u := p+N
  let v := p-N
  have hq' : qᴴ*qᴴ=qᴴ := by rw [← conjTranspose_mul,hq]
  obtain ⟨hrf,hfp⟩ := matrixCorner_components r a.projection f hr a.projection_sq hf
  obtain ⟨hrd,hdq⟩ := matrixCorner_components r q dy hr hq hd
  obtain ⟨hrη,hηq⟩ := matrixCorner_components r qᴴ η hr hq' hη
  obtain ⟨hqT,hTq⟩ := matrixCorner_components q qᴴ T hq hq' hT
  have hqd' : qᴴ*dyᴴ=dyᴴ := by
    simpa only [conjTranspose_mul] using congrArg conjTranspose hdq
  have hqη' : q*ηᴴ=ηᴴ := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using congrArg conjTranspose hηq
  have hqT' : q*Tᴴ=Tᴴ := by
    simpa only [conjTranspose_mul,conjTranspose_conjTranspose] using congrArg conjTranspose hTq
  have hp : p=fromBlocks a.projection 0 0 (fromBlocks q 0 0 qᴴ) := rfl
  have hpN : p*N=N := by
    simp [hp,N,fromBlocks_multiply,hqT]
  have hNp : N*p=N := by
    simp [hp,N,fromBlocks_multiply,hTq]
  have hNN : N*N=0 := by
    simp [N,fromBlocks_multiply,fromBlocks_zero]
  have hpp : p*p=p := b.projection_sq
  have hup : u*p=u := by simp only [u,Matrix.add_mul,hpp,hNp]
  have hpu : p*u=u := by simp only [u,Matrix.mul_add,hpp,hpN]
  have hvp : v*p=v := by simp only [v,Matrix.sub_mul,hpp,hNp]
  have hvu : v*u=p := by simp only [v,u,Matrix.mul_add,Matrix.sub_mul,hpp,hpN,hNp,hNN,sub_zero,sub_add_cancel]
  have huv : u*v=p := by simp only [v,u,Matrix.mul_sub,Matrix.add_mul,hpp,hpN,hNp,hNN,add_zero,add_sub_cancel_right]
  have hFp : F*p=F := by
    simp [F,hp,fromCols_mul_fromBlocks,hfp,hdq,hηq]
  have hF : r*F*p=F := by
    simp only [F,mul_fromCols,hrf,hrd,hrη]
    exact hFp
  have hFN : F*N=fromCols 0 (fromCols 0 (dy*T)) := by
    simp [F,N,fromCols_mul_fromBlocks]
  have hFI' : F*v=fromCols f (fromCols dy (η-dy*T)) := by
    change F*(p-N)=_
    rw [Matrix.mul_sub,hFp,hFN]
    apply Matrix.ext
    intro i j
    rcases j with j | (j | j)
    · change f i j-0=f i j
      exact sub_zero _
    · change dy i j-0=dy i j
      exact sub_zero _
    · rfl
  have hpI : p*I=I := by
    simp [hp,I,fromBlocks_mul_fromRows,← Matrix.mul_assoc,a.projection_inverse,hθ,hqd']
  have hNI : N*I=fromRows 0 (fromRows (T*dyᴴ) 0) := by
    simp [N,I,fromBlocks_mul_fromRows]
  have hqδ : q*(η-dy*T)ᴴ=(η-dy*T)ᴴ := by
    simp only [conjTranspose_sub,conjTranspose_mul,Matrix.mul_sub,hqη',
      ← Matrix.mul_assoc q Tᴴ dyᴴ,hqT']
  have hform : u*I=b.inverse*(F*v)ᴴ := by
    change (p+N)*I=_
    rw [Matrix.add_mul,hpI,hNI,hFI']
    change I+fromRows 0 (fromRows (T*dyᴴ) 0)=
      fromBlocks (-a.inverse) 0 0 (fromBlocks 0 q qᴴ 0) * (fromCols f (fromCols dy (η-dy*T)))ᴴ
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose,
      conjTranspose_fromCols_eq_fromRows_conjTranspose]
    simp only [fromBlocks_mul_fromRows,Matrix.zero_mul,zero_add,add_zero,hqδ,hqd']
    rw [← hcorrect]
    apply Matrix.ext
    intro i j
    rcases i with i | (i | i)
    · change (-(a.inverse*fᴴ)) i j+0=((-a.inverse)*fᴴ) i j
      rw [add_zero]
      exact congrFun (congrFun (Matrix.neg_mul a.inverse fᴴ).symm i) j
    · rfl
    · exact add_zero _
  have hb : Witt.ofData b=0 :=
    b.witt_zero_of_transport_split r hr F I S K u v hF s hS hfI hk hup hpu hvp hvu huv hform
  rw [show Witt.ofData b=Witt.ofData a.negative+Witt.ofData (hyperbolic q hq) from Witt.ofData_sum _ _,
    Witt.ofData_negative,Witt.ofData_hyperbolic,add_zero,neg_eq_zero] at hb
  exact hb

omit [StarRing R] [Algebra ℝ R] [StarModule ℝ R] in
theorem transport_middle_splitting {μ : Type*} [Fintype μ]
    (P : Matrix μ μ R) (p : Matrix ι ι R) (r : Matrix ν ν R)
    (U : Matrix μ ι R) (V : Matrix ι μ R) (hUV : U*V=P) (hVU : V*U=p)
    (hUp : U*p=U) (hVP : V*P=V)
    (F : Matrix ν μ R) (I S : Matrix μ ν R) (K : Matrix ν μ R)
    (hFP : F*P=F) (hPSr : P*S*r=S)
    (hFS : F*S=r) (hFI : F*I=0) (hIK : I*K+S*F=P) :
    p*(V*S)*r=V*S ∧ (F*U)*(V*S)=r ∧ (F*U)*(V*I)=0 ∧
      (V*I)*(K*U)+(V*S)*(F*U)=p := by
  have hpV : p*V=V := by rw [← hVU,Matrix.mul_assoc,hUV,hVP]
  have hPP : P*P=P := by
    calc
      _=(U*V)*(U*V) := by rw [hUV]
      _=U*(V*U)*V := by simp only [Matrix.mul_assoc]
      _=P := by rw [hVU,hUp,hUV]
  have hPS : P*S=S := by
    calc
      _ = P*(P*S*r) := congrArg (P*·) hPSr.symm
      _ = P*S*r := by rw [← Matrix.mul_assoc P (P*S) r,← Matrix.mul_assoc P P S,hPP]
      _ = S := hPSr
  have hSr : S*r=S :=
    (congrArg (·*r) hPS).symm.trans hPSr
  refine ⟨?_,?_,?_,?_⟩
  · rw [← Matrix.mul_assoc p V S,hpV,Matrix.mul_assoc V S r,hSr]
  · calc
      _=F*(U*V)*S := by simp only [Matrix.mul_assoc]
      _=r := by rw [hUV,hFP,hFS]
  · calc
      _=F*(U*V)*I := by simp only [Matrix.mul_assoc]
      _=0 := by rw [hUV,hFP,hFI]
  · calc
      _=V*(I*K+S*F)*U := by simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_assoc]
      _=p := by rw [hIK,hVP,hVU]

end Novikov.HermitianFormData
