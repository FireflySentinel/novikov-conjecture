module

public import Novikov.BottExchange
public import Novikov.BottSquare
public import Novikov.BottPhase
public import Novikov.BottClutchCompare

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator unitInterval
open Matrix

namespace Novikov.BottIndex


theorem continuous_lineColumn : Continuous lineColumn := by
  have hr : Continuous (fun a : ℂ => 1-star a*a) :=
    continuous_const.sub (continuous_star.mul continuous_id)
  have h : Continuous (fun a : ℂ => (1/2:ℝ) • (a*(1-star a*a))) :=
    (continuous_const : Continuous (fun _ : ℂ => (1/2:ℝ))).smul (continuous_id.mul hr)
  apply continuous_matrix
  intro i j
  fin_cases i
  · exact hr
  · exact h
  · exact continuous_id.add h

theorem continuous_lineRow : Continuous lineRow := by
  have hr : Continuous (fun a : ℂ => 1-star a*a) :=
    continuous_const.sub (continuous_star.mul continuous_id)
  have h : Continuous (fun a : ℂ => (1/2:ℝ) • ((1-star a*a)*star a)) :=
    (continuous_const : Continuous (fun _ : ℂ => (1/2:ℝ))).smul (hr.mul continuous_star)
  apply continuous_matrix
  intro i j
  fin_cases j
  · exact hr
  · exact h.neg
  · exact continuous_star.add h

theorem continuous_lineExchange : Continuous lineExchange := by
  have hc := continuous_lineColumn
  have hr := continuous_lineRow
  have h₁ : Continuous (fun a => 1-lineColumn a*lineRow a) :=
    continuous_const.sub (hc.matrix_mul hr)
  have h₂ : Continuous (fun a => 1-lineRow a*lineColumn a) :=
    continuous_const.sub (hr.matrix_mul hc)
  apply continuous_matrix
  intro i j
  rcases i with i|i <;> rcases j with j|j
  · exact h₁.matrix_elem i j
  · exact hc.matrix_elem i j
  · exact hr.matrix_elem i j
  · exact h₂.matrix_elem i j

theorem lineProjection_idem (a : ℂ) : lineProjection a*lineProjection a=lineProjection a := by
  simp [lineProjection,leftBlock,fromBlocks_multiply,Column.proj_mul_self]

theorem lineProjection_orthogonal (a : ℂ) :
    star (lineProjection a)*linePairing=linePairing*lineProjection a := by
  have h : (Column.proj a (star a))ᴴ*Cut.signedPairing (1:ℂ)=Cut.signedPairing (1:ℂ)*Column.proj a (star a) :=
    Cut.columnProj_orthogonal a (star a) (1:ℂ) (by simp) (by simp) (by simp)
  change (lineProjection a)ᴴ*linePairing=linePairing*lineProjection a
  simp only [lineProjection,linePairing,leftBlock,blockPair,Matrix.fromBlocks_conjTranspose,fromBlocks_multiply,
    Matrix.conjTranspose_zero,Matrix.zero_mul,Matrix.mul_zero,add_zero,h]

def lineBaseProjection : ScalarAmbient := leftBlock (Column.third ℂ)

theorem lineBaseProjection_idem : lineBaseProjection*lineBaseProjection=lineBaseProjection := by
  have h : star (1:ℂ)*1=1 := by simp
  rw [lineBaseProjection,← lineProjection_of_unitary h]
  exact lineProjection_idem 1

theorem lineBaseProjection_orthogonal : star lineBaseProjection*linePairing=linePairing*lineBaseProjection := by
  have h : star (1:ℂ)*1=1 := by simp
  rw [lineBaseProjection,← lineProjection_of_unitary h]
  exact lineProjection_orthogonal 1

theorem linePairing_star : star linePairing=linePairing := by
  change linePairingᴴ=linePairing
  have h : (Cut.signedPairing (1:ℂ))ᴴ=Cut.signedPairing (1:ℂ) :=
    Cut.signedPairing_star _ (by simp)
  simp [linePairing,blockPair,Matrix.fromBlocks_conjTranspose,h]

theorem linePairing_sq : linePairing*linePairing=1 := by
  have h := Cut.signedPairing_sq (1:ℂ) (by simp)
  simp [linePairing,blockPair,fromBlocks_multiply,h]

theorem squareArgumentFlip_continuous {δ : ℝ} (hδ : 0<δ) :
    Continuous (fun w : I × I => squareArgument hδ w.2 w.1) := by
  exact continuous_const.add
    (((Complex.continuous_ofReal.comp (Cut.continuous_chi.comp (squareY_continuous hδ))).comp continuous_fst).mul
      (((Cut.continuous_loop.comp squareX_continuous).comp continuous_snd).sub continuous_const))

theorem squareArgumentBottom_continuous {δ : ℝ} (hδ : 0<δ) :
    Continuous (fun w : I × I => squareArgument hδ w.2 0) := by
  have h : (fun w : I × I => squareArgument hδ w.2 0) = (fun w => Cut.loop (squareX w.2)) :=
    funext fun w => squareArgument_bottom hδ w.2
  rw [h]
  exact (Cut.continuous_loop.comp squareX_continuous).comp continuous_snd

def squareLineProj {δ : ℝ} (hδ : 0<δ) : C(I × I,ScalarAmbient) :=
  ⟨fun w => lineProjection (squareArgument hδ w.2 w.1),by
    have ha := squareArgumentFlip_continuous hδ
    have hp : Continuous (fun w : I × I => lineColumn (squareArgument hδ w.2 w.1)*lineRow (squareArgument hδ w.2 w.1)) :=
      (continuous_lineColumn.comp ha).matrix_mul (continuous_lineRow.comp ha)
    apply continuous_matrix
    intro i j
    rcases i with i|i <;> rcases j with j|j
    · simpa only [lineProjection,leftBlock,← lineColumn_mul_lineRow,Matrix.fromBlocks_apply₁₁] using hp.matrix_elem i j
    · exact continuous_const
    · exact continuous_const
    · exact continuous_const⟩

theorem squareLineProj_pullback {δ : ℝ} (hδ : 0<δ) (s t : I) :
    squareLineProj hδ (t,s)=leftBlock (Cut.scalarLineAt δ (squareToSphere (s,t))) := by
  change lineProjection (squareArgument hδ s t)=_
  rw [scalarLine_pullback_col]
  rfl

def squareLineTransport {δ : ℝ} (hδ : 0<δ) : C(I × I,ScalarAmbient) :=
  ⟨fun w => lineTransport (squareArgument hδ w.2 w.1) (squareArgument hδ w.2 0),by
    have ha := squareArgumentFlip_continuous hδ
    have hb := squareArgumentBottom_continuous hδ
    exact (continuous_lineExchange.comp ha).mul (continuous_lineExchange.comp hb)⟩

def squareLineTransportInv {δ : ℝ} (hδ : 0<δ) : C(I × I,ScalarAmbient) :=
  ⟨fun w => lineTransport (squareArgument hδ w.2 0) (squareArgument hδ w.2 w.1),by
    have ha := squareArgumentFlip_continuous hδ
    have hb := squareArgumentBottom_continuous hδ
    exact (continuous_lineExchange.comp hb).mul (continuous_lineExchange.comp ha)⟩

theorem squareLineTransport_inverse {δ : ℝ} (hδ : 0<δ) (w : I × I) :
    squareLineTransport hδ w*squareLineTransportInv hδ w=1 ∧
      squareLineTransportInv hδ w*squareLineTransport hδ w=1 :=
  ⟨lineTransport_inverse _ _,lineTransport_inverse _ _⟩

theorem squareLineTransport_unitary {δ : ℝ} (hδ : 0<δ) (w : I × I) :
    star (squareLineTransport hδ w)*linePairing*squareLineTransport hδ w=linePairing :=
  lineTransport_unitary _ _

theorem squareLineTransport_transports {δ : ℝ} (hδ : 0<δ) (w : I × I) :
    squareLineTransport hδ w*lineBaseProjection=squareLineProj hδ w*squareLineTransport hδ w := by
  have h : lineProjection (squareArgument hδ w.2 0)=lineBaseProjection := by
    rw [squareArgument_bottom]
    exact lineProjection_of_unitary (Cut.loop_unitary (squareX w.2)).2
  rw [← h]
  exact lineTransport_transports _ _

@[simp] theorem squareLineTransport_bottom {δ : ℝ} (hδ : 0<δ) (s : I) :
    squareLineTransport hδ (0,s)=1 := lineExchange_sq _

@[simp] theorem squareLineTransport_left {δ : ℝ} (hδ : 0<δ) (t : I) :
    squareLineTransport hδ (t,0)=1 := by
  change lineTransport (squareArgument hδ 0 t) (squareArgument hδ 0 0)=1
  rw [squareArgument_left,squareArgument_left]
  exact lineExchange_sq _

@[simp] theorem squareLineTransport_right {δ : ℝ} (hδ : 0<δ) (t : I) :
    squareLineTransport hδ (t,1)=1 := by
  change lineTransport (squareArgument hδ 1 t) (squareArgument hδ 1 0)=1
  rw [squareArgument_right,squareArgument_right]
  exact lineExchange_sq _

theorem squareLineTransport_clutch {δ : ℝ} (hδ : 0<δ) (s : I) :
    projectedUnitary (squareLineTransport hδ (1,s)) lineBaseProjection =
      1+(star (Cut.loop (squareX s))-1) • lineBaseProjection := by
  change projectedUnitary (lineTransport (squareArgument hδ s 1) (squareArgument hδ s 0)) _=_
  rw [squareArgument_top,squareArgument_bottom]
  exact lineTransport_clutch (Cut.loop_unitary (squareX s)).2

end Novikov.BottIndex
