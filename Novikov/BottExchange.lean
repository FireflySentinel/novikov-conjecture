module

public import Novikov.BottClutchTransport

@[expose] public section

noncomputable section

open Matrix
open scoped Classical Matrix Matrix.Norms.Operator unitInterval

namespace Novikov.BottIndex

section Exchange

variable {R ι κ : Type*} [Ring R] [StarRing R] [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def exchange (v : Matrix ι κ R) (w : Matrix κ ι R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
  fromBlocks (1-v*w) v w (1-w*v)

def leftBlock (p : Matrix ι ι R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
  fromBlocks p 0 0 0

def rightBlock (q : Matrix κ κ R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
  fromBlocks 0 0 0 q

def blockPair (J : Matrix ι ι R) (K : Matrix κ κ R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R :=
  fromBlocks J 0 0 K

omit [StarRing R] in
theorem exchange_sq (v : Matrix ι κ R) (w : Matrix κ ι R)
    (hvw : v*w*v=v) (hwv : w*v*w=w) :
    exchange v w * exchange v w=1 := by
  have hp : (v*w)*(v*w)=v*w := by rw [← Matrix.mul_assoc,hvw]
  have hq : (w*v)*(w*v)=w*v := by rw [← Matrix.mul_assoc,hwv]
  have hvw' : v*(w*v)=v := by rw [← Matrix.mul_assoc,hvw]
  have hwv' : w*(v*w)=w := by rw [← Matrix.mul_assoc,hwv]
  rw [exchange,fromBlocks_multiply,← fromBlocks_one]
  congr 1
  · simp [Matrix.sub_mul,Matrix.mul_sub,hp]
  · simp [Matrix.sub_mul,Matrix.mul_sub,hvw,hvw']
  · simp [Matrix.sub_mul,Matrix.mul_sub,hwv,hwv']
  · simp [Matrix.sub_mul,Matrix.mul_sub,hq]

omit [StarRing R] in
theorem exchange_transports (v : Matrix ι κ R) (w : Matrix κ ι R)
    (hvw : v*w*v=v) (hwv : w*v*w=w) :
    exchange v w * rightBlock (w*v)=leftBlock (v*w)*exchange v w := by
  have hp : (v*w)*(v*w)=v*w := by rw [← Matrix.mul_assoc,hvw]
  have hq : (w*v)*(w*v)=w*v := by rw [← Matrix.mul_assoc,hwv]
  have hvw' : v*(w*v)=v := by rw [← Matrix.mul_assoc,hvw]
  simp [exchange,rightBlock,leftBlock,fromBlocks_multiply,Matrix.sub_mul,Matrix.mul_sub,hp,hq,hvw,hvw']

theorem exchange_orthogonal (v : Matrix ι κ R) (w : Matrix κ ι R)
    (J : Matrix ι ι R) (K : Matrix κ κ R)
    (hv : vᴴ*J=K*w) (hw : wᴴ*K=J*v) :
    (exchange v w)ᴴ*blockPair J K=blockPair J K*exchange v w := by
  have hp : (v*w)ᴴ*J=J*(v*w) := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,hv,← Matrix.mul_assoc,hw,Matrix.mul_assoc]
  have hq : (w*v)ᴴ*K=K*(w*v) := by
    rw [Matrix.conjTranspose_mul,Matrix.mul_assoc,hw,← Matrix.mul_assoc,hv,Matrix.mul_assoc]
  rw [exchange,blockPair,Matrix.fromBlocks_conjTranspose,fromBlocks_multiply,fromBlocks_multiply]
  simp only [Matrix.conjTranspose_sub,Matrix.conjTranspose_one,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.one_mul,Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul,sub_self,add_zero,zero_add,hp,hq,hv,hw]

theorem exchange_unitary (v : Matrix ι κ R) (w : Matrix κ ι R)
    (J : Matrix ι ι R) (K : Matrix κ κ R)
    (hvw : v*w*v=v) (hwv : w*v*w=w)
    (hv : vᴴ*J=K*w) (hw : wᴴ*K=J*v) :
    (exchange v w)ᴴ*blockPair J K*exchange v w=blockPair J K := by
  rw [exchange_orthogonal v w J K hv hw,Matrix.mul_assoc,exchange_sq v w hvw hwv,Matrix.mul_one]

end Exchange

abbrev ScalarAmbient := Matrix (Fin 3 ⊕ Fin 1) (Fin 3 ⊕ Fin 1) ℂ

def lineColumn (a : ℂ) : Matrix (Fin 3) (Fin 1) ℂ :=
  fun i _ => Column.col a (star a) i

def lineRow (a : ℂ) : Matrix (Fin 1) (Fin 3) ℂ :=
  fun _ j => Column.row a (star a) j

theorem lineRow_mul_lineColumn (a : ℂ) : lineRow a*lineColumn a=1 := by
  ext i j
  fin_cases i
  fin_cases j
  exact Column.inner a (star a)

theorem lineColumn_mul_lineRow (a : ℂ) : lineColumn a*lineRow a=Column.proj a (star a) := by
  ext i j
  simp [lineColumn,lineRow,Matrix.mul_apply,Column.proj,Matrix.vecMulVec_apply]

theorem lineColumn_adjoint (a : ℂ) :
    (lineColumn a)ᴴ*Cut.signedPairing (1:ℂ)=(1 : Matrix (Fin 1) (Fin 1) ℂ)*lineRow a := by
  ext i j
  rw [Matrix.one_mul,Cut.signedPairing,Matrix.mul_diagonal,Matrix.conjTranspose_apply]
  simpa [lineColumn,lineRow] using Cut.columnAdjoint_row a (star a) (1:ℂ) (by simp) (by simp) j

theorem lineRow_adjoint (a : ℂ) :
    (lineRow a)ᴴ*(1 : Matrix (Fin 1) (Fin 1) ℂ)=Cut.signedPairing (1:ℂ)*lineColumn a := by
  have h := congrArg Matrix.conjTranspose (lineColumn_adjoint a)
  have hJ : (Cut.signedPairing (1:ℂ))ᴴ=Cut.signedPairing (1:ℂ) := Cut.signedPairing_star _ (by simp)
  simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_one,hJ] using h.symm

def lineExchange (a : ℂ) : ScalarAmbient := exchange (lineColumn a) (lineRow a)

def linePairing : ScalarAmbient := blockPair (Cut.signedPairing (1:ℂ)) 1

def lineProjection (a : ℂ) : ScalarAmbient := leftBlock (Column.proj a (star a))

theorem lineExchange_sq (a : ℂ) : lineExchange a*lineExchange a=1 :=
  exchange_sq (lineColumn a) (lineRow a) (by rw [Matrix.mul_assoc,lineRow_mul_lineColumn,Matrix.mul_one])
    (by rw [lineRow_mul_lineColumn,Matrix.one_mul])

theorem lineExchange_unitary (a : ℂ) :
    (lineExchange a)ᴴ*linePairing*lineExchange a=linePairing :=
  exchange_unitary _ _ _ _ (by rw [Matrix.mul_assoc,lineRow_mul_lineColumn,Matrix.mul_one])
    (by rw [lineRow_mul_lineColumn,Matrix.one_mul]) (lineColumn_adjoint a) (lineRow_adjoint a)

theorem lineExchange_transports (a : ℂ) :
    lineExchange a*rightBlock (1 : Matrix (Fin 1) (Fin 1) ℂ)=lineProjection a*lineExchange a := by
  have h := exchange_transports (lineColumn a) (lineRow a)
    (by rw [Matrix.mul_assoc,lineRow_mul_lineColumn,Matrix.mul_one]) (by rw [lineRow_mul_lineColumn,Matrix.one_mul])
  rw [lineRow_mul_lineColumn,lineColumn_mul_lineRow] at h
  exact h

theorem lineExchange_transports' (a : ℂ) :
    lineExchange a*lineProjection a=rightBlock (1 : Matrix (Fin 1) (Fin 1) ℂ)*lineExchange a := by
  calc
    _ = lineExchange a*lineProjection a*(lineExchange a*lineExchange a) := by rw [lineExchange_sq,Matrix.mul_one]
    _ = lineExchange a*(lineProjection a*lineExchange a)*lineExchange a := by noncomm_ring
    _ = lineExchange a*(lineExchange a*rightBlock (1 : Matrix (Fin 1) (Fin 1) ℂ))*lineExchange a := by
      rw [lineExchange_transports]
    _ = (lineExchange a*lineExchange a)*rightBlock (1 : Matrix (Fin 1) (Fin 1) ℂ)*lineExchange a := by noncomm_ring
    _ = _ := by rw [lineExchange_sq,Matrix.one_mul]

def lineTransport (a b : ℂ) : ScalarAmbient := lineExchange a*lineExchange b

theorem lineTransport_inverse (a b : ℂ) :
    lineTransport a b*lineTransport b a=1 := by
  unfold lineTransport
  calc
    _ = lineExchange a*(lineExchange b*lineExchange b)*lineExchange a := by noncomm_ring
    _ = _ := by rw [lineExchange_sq,Matrix.mul_one,lineExchange_sq]

theorem lineTransport_transports (a b : ℂ) :
    lineTransport a b*lineProjection b=lineProjection a*lineTransport a b := by
  unfold lineTransport
  rw [Matrix.mul_assoc,lineExchange_transports',← Matrix.mul_assoc,lineExchange_transports,Matrix.mul_assoc]

theorem lineTransport_unitary (a b : ℂ) :
    (lineTransport a b)ᴴ*linePairing*lineTransport a b=linePairing := by
  unfold lineTransport
  rw [Matrix.conjTranspose_mul]
  calc
    _ = (lineExchange b)ᴴ*((lineExchange a)ᴴ*linePairing*lineExchange a)*lineExchange b := by noncomm_ring
    _ = _ := by rw [lineExchange_unitary,lineExchange_unitary]

theorem lineColumn_of_unitary {a : ℂ} (ha : star a*a=1) :
    lineColumn a=fun i _ => (if i=2 then a else 0) := by
  ext i j
  change Column.col a (star a) i = _
  unfold Column.col
  rw [ha]
  fin_cases i <;> simp

theorem lineRow_of_unitary {a : ℂ} (ha : star a*a=1) :
    lineRow a=fun _ j => (if j=2 then star a else 0) := by
  ext i j
  change Column.row a (star a) j = _
  unfold Column.row
  rw [ha]
  fin_cases j <;> simp

theorem lineProjection_of_unitary {a : ℂ} (ha : star a*a=1) :
    lineProjection a=leftBlock (Column.third ℂ) := by
  unfold lineProjection
  exact congrArg leftBlock (Cut.columnProj_of_inverse a (star a) (by rwa [mul_comm]) ha)

theorem lineTransport_clutch {a : ℂ} (ha : star a*a=1) :
    projectedUnitary (lineTransport 1 a) (leftBlock (κ := Fin 1) (Column.third ℂ))=
      1+(star a-1) • leftBlock (κ := Fin 1) (Column.third ℂ) := by
  let E := Column.third ℂ
  have h1 : star (1:ℂ)*1=1 := by simp
  have hE₁ : lineColumn 1*lineRow 1=E := by
    rw [lineColumn_mul_lineRow,star_one,Cut.columnProj_of_inverse (1:ℂ) 1 (by simp) (by simp)]
  have hEₐ : lineColumn a*lineRow a=E := by
    rw [lineColumn_mul_lineRow,Cut.columnProj_of_inverse a (star a) (by rwa [mul_comm]) ha]
  have hE : E*E=E := by rw [← hE₁,Matrix.mul_assoc,← Matrix.mul_assoc (lineRow 1),lineRow_mul_lineColumn,Matrix.one_mul]
  have hra : lineRow a*E=lineRow a := by rw [← hEₐ,← Matrix.mul_assoc,lineRow_mul_lineColumn,Matrix.one_mul]
  have hc : lineColumn 1*lineRow a=(star a) • E := by
    rw [lineColumn_of_unitary h1,lineRow_of_unitary ha]
    ext i j
    change (∑ k : Fin 1, (if i=2 then (1:ℂ) else 0)*(if j=2 then star a else 0))=(star a • E) i j
    rw [Fin.sum_univ_one]
    fin_cases i <;> fin_cases j <;> simp [E,Column.third,Matrix.single]
  have hU : lineTransport 1 a*leftBlock (κ := Fin 1) E=leftBlock (κ := Fin 1) (lineColumn 1*lineRow a) := by
    unfold lineTransport lineExchange exchange leftBlock
    rw [hE₁,hEₐ,lineRow_mul_lineColumn,lineRow_mul_lineColumn]
    rw [fromBlocks_multiply,fromBlocks_multiply]
    simp [Matrix.sub_mul,Matrix.mul_sub,hE]
    constructor
    · rw [Matrix.add_mul,Matrix.sub_mul,Matrix.one_mul,hE,sub_self,zero_add,Matrix.mul_assoc,hra]
    · rw [Matrix.mul_assoc,hE,sub_self]
  unfold projectedUnitary
  rw [hU,hc]
  ext i j
  rcases i with i|i <;> rcases j with j|j <;>
    simp [leftBlock,sub_smul]; ring

end Novikov.BottIndex
