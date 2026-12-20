module

public import Novikov.WittStable

@[expose] public section

noncomputable section

open Matrix
open scoped Matrix

namespace Novikov.HermitianFormData

variable {R : Type*} [Ring R] [StarRing R] [Algebra ℝ R] [StarModule ℝ R]
  {ι κ : Type*} [Fintype ι] [Fintype κ]

def splitLagrangianIsometry (a : HermitianFormData R ι)
    (q : Matrix κ κ R) (hq : q*q=q)
    (f : Matrix κ ι R) (s : Matrix ι κ R) (k : Matrix κ ι R)
    (hf : q*f*a.projection=f) (hs : a.projection*s*q=s)
    (hfs : f*s=q) (hiso : f*a.inverse*fᴴ=0)
    (hspan : a.inverse*fᴴ*k+s*f=a.projection) :
    (hyperbolic q hq).Isometry a := by
  let p := a.projection
  let g := a.gram
  let i := a.inverse*fᴴ
  let B := sᴴ*g*s
  let t := s-(1/2 : ℝ) • (i*B)
  let b := tᴴ*g
  have hp : p*p=p := a.projection_sq
  have hqf : q*f=f := by
    calc
      q*f = q*(q*f*p) := congrArg (q*·) hf.symm
      _ = q*f*p := by rw [← Matrix.mul_assoc q (q*f) p,← Matrix.mul_assoc q q f,hq]
      _ = f := hf
  have hfp : f*p=f := by
    calc
      f*p = (q*f*p)*p := congrArg (·*p) hf.symm
      _ = q*f*p := by rw [Matrix.mul_assoc (q*f) p p,hp]
      _ = f := hf
  have hps : p*s=s := by
    calc
      p*s = p*(p*s*q) := congrArg (p*·) hs.symm
      _ = p*s*q := by rw [← Matrix.mul_assoc p (p*s) q,← Matrix.mul_assoc p p s,hp]
      _ = s := hs
  have hsq : s*q=s := by
    calc
      s*q = (p*s*q)*q := congrArg (·*q) hs.symm
      _ = p*s*q := by rw [Matrix.mul_assoc (p*s) q q,hq]
      _ = s := hs
  have hpif : p*i=i := by
    change p*(a.inverse*fᴴ)=i
    rw [← Matrix.mul_assoc, a.projection_inverse]
  have hiq : i*qᴴ=i := by
    have h := congrArg conjTranspose hqf
    rw [conjTranspose_mul] at h
    change (a.inverse*fᴴ)*qᴴ=i
    rw [Matrix.mul_assoc,h]
  have hfi : f*i=0 := by
    change f*(a.inverse*fᴴ)=0
    rw [← Matrix.mul_assoc,hiso]
  have hgi : g*i=fᴴ := by
    have h := congrArg conjTranspose hfp
    rw [conjTranspose_mul] at h
    change g*(a.inverse*fᴴ)=fᴴ
    rw [← Matrix.mul_assoc,a.gram_inverse,h]
  have hig : iᴴ*g=f := by
    have h := congrArg conjTranspose hgi
    rwa [conjTranspose_mul,a.gram_selfAdjoint,conjTranspose_conjTranspose] at h
  have higs : iᴴ*g*s=q := by rw [hig,hfs]
  have hsgi : sᴴ*g*i=qᴴ := by
    have h := congrArg conjTranspose higs
    rw [conjTranspose_mul,conjTranspose_mul,a.gram_selfAdjoint,conjTranspose_conjTranspose] at h
    simpa only [Matrix.mul_assoc] using h
  have hBs : Bᴴ=B := by
    have hg : gᴴ=g := a.gram_selfAdjoint
    simp only [B,conjTranspose_mul,hg,conjTranspose_conjTranspose,Matrix.mul_assoc]
  have hBq : B*q=B := by
    change (sᴴ*g*s)*q=sᴴ*g*s
    rw [Matrix.mul_assoc (sᴴ*g) s q,hsq]
  have hqB : qᴴ*B=B := by
    have h := congrArg conjTranspose hBq
    rwa [conjTranspose_mul,hBs] at h
  have hpt : p*t=t := by
    simp only [t,Matrix.mul_sub,Matrix.mul_smul,hps,← Matrix.mul_assoc p i B,hpif]
  have htq : t*q=t := by
    simp only [t,Matrix.sub_mul,Matrix.smul_mul,hsq,Matrix.mul_assoc i B q,hBq]
  have hft : f*t=q := by
    simp only [t,Matrix.mul_sub,Matrix.mul_smul,hfs,← Matrix.mul_assoc f i B,hfi,
      Matrix.zero_mul,smul_zero,sub_zero]
  have hbp : b*p=b := by
    change (tᴴ*g)*p=b
    rw [Matrix.mul_assoc,a.gram_projection]
  have hqb : qᴴ*b=b := by
    have h := congrArg conjTranspose htq
    rw [conjTranspose_mul] at h
    change qᴴ*(tᴴ*g)=b
    rw [← Matrix.mul_assoc,h]
  have hbFormula : b=sᴴ*g-(1/2 : ℝ) • (B*f) := by
    simp only [b,t,conjTranspose_sub,conjTranspose_smul,star_trivial,conjTranspose_mul,
      hBs,Matrix.sub_mul,Matrix.smul_mul,Matrix.mul_assoc B iᴴ g,hig]
  have hbi : b*i=qᴴ := by
    simp only [hbFormula,Matrix.sub_mul,Matrix.smul_mul,hsgi,Matrix.mul_assoc B f i,hfi,
      Matrix.mul_zero,smul_zero,sub_zero]
  have hbt : b*t=0 := by
    have hsgt : sᴴ*g*t=B-(1/2 : ℝ) • B := by
      simp only [t,Matrix.mul_sub,Matrix.mul_smul,← Matrix.mul_assoc (sᴴ*g) i B,hsgi,hqB,B]
    rw [hbFormula,Matrix.sub_mul,Matrix.smul_mul,hsgt,Matrix.mul_assoc B f t,hft,hBq]
    module
  let E := t*f+i*b
  have hEi : E*i=i := by
    simp only [E,Matrix.add_mul,Matrix.mul_assoc t f i,Matrix.mul_assoc i b i,hfi,hbi,hiq,
      Matrix.mul_zero,zero_add]
  have hEt : E*t=t := by
    simp only [E,Matrix.add_mul,Matrix.mul_assoc t f t,Matrix.mul_assoc i b t,hft,hbt,htq,
      Matrix.mul_zero,add_zero]
  have hs' : s=t+(1/2 : ℝ) • (i*B) := (sub_add_cancel _ _).symm
  have hEs : E*s=s := by
    conv_lhs => rw [hs']
    rw [Matrix.mul_add, Matrix.mul_smul,hEt,← Matrix.mul_assoc E i B,hEi,← hs']
  have hEp : E*p=E := by
    simp only [E,Matrix.add_mul,Matrix.mul_assoc t f p,Matrix.mul_assoc i b p,hfp,hbp]
  have hE : E=p := by
    calc
      E = E*p := hEp.symm
      _ = E*(i*k+s*f) := congrArg (E*·) hspan.symm
      _ = p := by
        rw [Matrix.mul_add,← Matrix.mul_assoc E i k,← Matrix.mul_assoc E s f,hEi,hEs]
        exact hspan
  refine ⟨fromCols t i,fromRows f b,?_,?_,?_,?_,?_⟩
  · change p*fromCols t i*fromBlocks q 0 0 qᴴ=fromCols t i
    simp only [mul_fromCols,hpt,hpif,fromCols_mul_fromBlocks,Matrix.mul_zero,
      htq,hiq,add_zero,zero_add]
  · change fromBlocks q 0 0 qᴴ*fromRows f b*p=fromRows f b
    simp only [fromBlocks_mul_fromRows,Matrix.zero_mul,add_zero,zero_add,
      hqf,hqb,fromRows_mul,hfp,hbp]
  · simp only [fromRows_mul_fromCols,hft,hfi,hbt,hbi,hyperbolic]
  · simpa only [fromCols_mul_fromRows] using hE
  · change (fromCols t i)ᴴ*g*fromCols t i=fromBlocks 0 qᴴ q 0
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose,fromRows_mul,fromRows_mul_fromCols]
    change fromBlocks (b*t) (b*i) ((iᴴ*g)*t) ((iᴴ*g)*i)=_
    rw [hbt,hbi,hig,hft,hfi]

end Novikov.HermitianFormData
