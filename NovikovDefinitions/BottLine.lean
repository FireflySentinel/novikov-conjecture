module

public import Mathlib
public import NovikovDefinitions.Column
public import NovikovDefinitions.Witt

@[expose] public section

noncomputable section

open scoped Classical Matrix
open Matrix Filter Topology

namespace Novikov.Cut

def ramp (x : ℝ) : ℝ := max 0 (min 1 x)

def chi (δ t : ℝ) : ℝ := ramp ((δ - t) / (2 * δ))

def loop (x : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * ramp ((x + 1) / 2) : ℝ) * Complex.I)

@[reducible] def IndexCopies (ι : Type*) : ℕ → Type _
  | 0 => ι
  | n+1 => Fin 3 × IndexCopies ι n

section Copies

variable {R : Type*} [Ring R]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

instance indexCopiesFintype : (n : ℕ) → Fintype (IndexCopies ι n)
  | 0 => inferInstanceAs (Fintype ι)
  | n+1 => @instFintypeProd (Fin 3) (IndexCopies ι n) _ (indexCopiesFintype n)

instance indexCopiesDecidableEq : (n : ℕ) → DecidableEq (IndexCopies ι n)
  | 0 => inferInstanceAs (DecidableEq ι)
  | n+1 => @instDecidableEqProd (Fin 3) (IndexCopies ι n) _ (indexCopiesDecidableEq n)

def original : (n : ℕ) → IndexCopies ι n → ι
  | 0, i => i
  | n+1, i => original n i.2

def blockPairing (J : Matrix ι ι R) :
    (n : ℕ) → Matrix (IndexCopies ι n) (IndexCopies ι n) R
  | 0 => J
  | n+1 => Matrix.comp _ _ _ _ _
      (Matrix.diagonal ![blockPairing J n,-blockPairing J n,blockPairing J n])

end Copies

def scalarLine (δ ξ t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let a := 1 + (chi δ t : ℂ)*(loop ξ-1)
  Column.proj a (star a)

section Pairing

variable {D : Type*} [Ring D]

def signedPairing (J : D) : Matrix (Fin 3) (Fin 3) D :=
  Matrix.diagonal ![J,-J,J]

end Pairing

abbrev Sphere := OnePoint (ℝ × ℝ)

def scalarLineAt (δ : ℝ) (x : Sphere) : Matrix (Fin 3) (Fin 3) ℂ :=
  x.elim (Column.third ℂ) fun p => scalarLine δ p.1 p.2

def scalarLineFamily {δ : ℝ} (hδ : 0 < δ) : Matrix (Fin 3) (Fin 3) C(Sphere,ℂ) := by
  have ramp_eq_zero {x : ℝ} (hx : x ≤ 0) : ramp x = 0 :=
    max_eq_left ((min_le_right _ _).trans hx)
  have ramp_eq_one {x : ℝ} (hx : 1 ≤ x) : ramp x = 1 := by
    unfold ramp
    rw [min_eq_left hx, max_eq_right zero_le_one]
  have chi_of_ge {δ t : ℝ} (hδ : 0 < δ) (ht : δ ≤ t) : chi δ t = 0 :=
    ramp_eq_zero (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht) (by positivity))
  have chi_of_le {δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ -δ) : chi δ t = 1 :=
    ramp_eq_one (by rw [le_div_iff₀ (by positivity)]; linarith)
  have continuous_ramp : Continuous ramp :=
    continuous_const.max (continuous_const.min continuous_id)
  have continuous_chi {δ : ℝ} : Continuous (chi δ) :=
    continuous_ramp.comp ((continuous_const.sub continuous_id).div_const _)
  have continuous_loop : Continuous loop := by
    unfold loop
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul
        (continuous_ramp.comp ((continuous_id.add continuous_const).div_const _)))).mul continuous_const)
  have loop_norm (x : ℝ) : ‖loop x‖ = 1 := by
    simp [loop,Complex.norm_exp,Complex.mul_re]
  have loop_of_le {x : ℝ} (hx : x ≤ -1) : loop x = 1 := by
    unfold loop
    rw [ramp_eq_zero (by linarith : (x+1)/2 ≤ 0)]
    simp
  have loop_of_ge {x : ℝ} (hx : 1 ≤ x) : loop x = 1 := by
    unfold loop
    rw [ramp_eq_one (by linarith : 1 ≤ (x+1)/2)]
    push_cast
    simp only [mul_one]
    rw [show (2:ℂ) * (Real.pi : ℂ) * Complex.I = 2 * (Real.pi : ℂ) * Complex.I by rfl]
    exact Complex.exp_two_pi_mul_I
  have scalarLine_continuous (δ : ℝ) :
      Continuous fun x : ℝ × ℝ => scalarLine δ x.1 x.2 := by
    let a : ℝ × ℝ → ℂ := fun x => 1 + (chi δ x.2 : ℂ)*(loop x.1-1)
    have ha : Continuous a := continuous_const.add
      ((Complex.continuous_ofReal.comp (continuous_chi.comp continuous_snd)).mul
        ((continuous_loop.comp continuous_fst).sub continuous_const))
    have hd : Continuous fun x => star (a x) := continuous_star.comp ha
    have hr : Continuous fun x => 1 - star (a x)*a x := continuous_const.sub (hd.mul ha)
    have hcol (s : Fin 3) : Continuous fun x => Column.col (a x) (star (a x)) s := by
      fin_cases s
      · exact hr
      · exact (ha.mul hr).const_smul (1/2:ℝ)
      · exact ha.add ((ha.mul hr).const_smul (1/2:ℝ))
    have hrow (s : Fin 3) : Continuous fun x => Column.row (a x) (star (a x)) s := by
      fin_cases s
      · exact hr
      · exact ((hr.mul hd).const_smul (1/2:ℝ)).neg
      · exact hd.add ((hr.mul hd).const_smul (1/2:ℝ))
    exact continuous_matrix fun s q => (hcol s).mul (hrow q)
  have columnProj_of_inverse (a d : ℂ) (had : a*d=1) (hda : d*a=1) :
      Column.proj a d = Column.third ℂ := by
    ext s q
    fin_cases s <;> fin_cases q <;>
      simp [Column.proj,Column.col,Column.row,Column.third,Matrix.single,Matrix.vecMulVec,had,hda]
  have loop_unitary (ξ : ℝ) : loop ξ * star (loop ξ) = 1 ∧ star (loop ξ) * loop ξ = 1 := by
    have he : loop ξ * star (loop ξ) = (‖loop ξ‖ : ℂ)^2 := Complex.mul_conj' _
    rw [loop_norm] at he
    have h : loop ξ * star (loop ξ) = 1 := by simpa using he
    exact ⟨h, by rw [mul_comm]; exact h⟩
  have scalarLine_of_chi (δ ξ t : ℝ) (hc : chi δ t = 0 ∨ chi δ t = 1) :
      scalarLine δ ξ t = Column.third ℂ := by
    rcases hc with hc | hc
    · have ha : (1 + (chi δ t : ℂ)*(loop ξ-1)) = 1 := by simp [hc]
      change Column.proj (1+(chi δ t:ℂ)*(loop ξ-1))
        (star (1+(chi δ t:ℂ)*(loop ξ-1))) = _
      rw [ha,star_one]
      exact columnProj_of_inverse 1 1 (by simp) (by simp)
    · have ha : (1 + (chi δ t : ℂ)*(loop ξ-1)) = loop ξ := by simp [hc]
      change Column.proj (1+(chi δ t:ℂ)*(loop ξ-1))
        (star (1+(chi δ t:ℂ)*(loop ξ-1))) = _
      rw [ha]
      exact columnProj_of_inverse _ _ (loop_unitary ξ).1 (loop_unitary ξ).2
  have scalarLine_outside_t {δ t : ℝ} (hδ : 0 < δ) (ξ : ℝ) (ht : δ ≤ |t|) :
      scalarLine δ ξ t = Column.third ℂ := by
    apply scalarLine_of_chi
    rcases le_abs.mp ht with ht | ht
    · exact Or.inl (chi_of_ge hδ ht)
    · exact Or.inr (chi_of_le hδ (by linarith))
  have scalarLine_outside_x {δ ξ t : ℝ} (h : 1 ≤ |ξ|) :
      scalarLine δ ξ t = Column.third ℂ := by
    have hloop : loop ξ = 1 := (le_abs.mp h).elim loop_of_ge (fun h => loop_of_le (by linarith))
    have ha : (1+(chi δ t:ℂ)*(loop ξ-1))=1 := by simp [hloop]
    change Column.proj (1+(chi δ t:ℂ)*(loop ξ-1))
      (star (1+(chi δ t:ℂ)*(loop ξ-1))) = _
    rw [ha,star_one]
    exact columnProj_of_inverse 1 1 (by simp) (by simp)
  have scalarLineAt_continuous {δ : ℝ} (hδ : 0 < δ) :
      Continuous (scalarLineAt δ) := by
    rw [OnePoint.continuous_iff]
    refine ⟨?_,scalarLine_continuous δ⟩
    apply (OnePoint.continuousAt_infty' (f := scalarLineAt δ)).mp
    rw [OnePoint.continuousAt_infty]
    intro s hs
    let K : Set (ℝ×ℝ) := Set.Icc (-1) 1 ×ˢ Set.Icc (-δ) δ
    refine ⟨K,isClosed_Icc.prod isClosed_Icc,isCompact_Icc.prod isCompact_Icc,?_⟩
    intro p hp
    have h : scalarLine δ p.1 p.2 = Column.third ℂ := by
      by_cases hx : |p.1| < 1
      · have hy : δ ≤ |p.2| := by
          by_contra! hy
          exact hp ⟨⟨(abs_lt.mp hx).1.le,(abs_lt.mp hx).2.le⟩,
            ⟨(abs_lt.mp hy).1.le,(abs_lt.mp hy).2.le⟩⟩
        exact scalarLine_outside_t hδ _ hy
      · exact scalarLine_outside_x (not_lt.mp hx)
    change scalarLine δ p.1 p.2 ∈ s
    rw [h]
    exact mem_of_mem_nhds hs
  exact fun i k => ⟨fun x => scalarLineAt δ x i k,(scalarLineAt_continuous hδ).matrix_elem i k⟩

def scalarPairingFamily : Matrix (Fin 3) (Fin 3) C(Sphere,ℂ) :=
  signedPairing 1

def lineForm {δ : ℝ} (hδ : 0 < δ) : HermitianFormData C(Sphere,ℂ) (Fin 3) := by
  have inner (a d : ℂ) : Column.row a d ⬝ᵥ Column.col a d = 1 := by
    simp only [Column.row, Column.col, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sub_eq_add_neg, add_mul, mul_add, mul_assoc,
      one_mul, mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul, mul_neg,
      neg_mul, neg_neg, smul_neg]
    module
  have proj_mul_self (a d : ℂ) : Column.proj a d * Column.proj a d = Column.proj a d := by
    rw [Column.proj, vecMulVec_mul_vecMulVec, inner]
    simp
  have scalarLine_idem (δ ξ t : ℝ) :
      scalarLine δ ξ t * scalarLine δ ξ t = scalarLine δ ξ t :=
    proj_mul_self _ _
  have columnAdjoint_row (a d J : ℂ) (had : star a * J = J*d)
      (hda : star d * J = J*a) (s : Fin 3) :
      star (Column.col a d s) * ![J,-J,J] s = J * Column.row a d s := by
    have hr : star (1-d*a) * J = J*(1-d*a) := by
      rw [star_sub,star_one,star_mul,sub_mul,one_mul,mul_assoc,hda,← mul_assoc,had,mul_assoc,mul_sub,mul_one]
    have h₁ : star (a*(1-d*a)) * J = J*((1-d*a)*d) := by
      rw [star_mul,mul_assoc,had,← mul_assoc,hr,mul_assoc]
    fin_cases s
    · exact hr
    · change star ((1/2:ℝ) • (a*(1-d*a))) * (-J) = J * (-((1/2:ℝ) • ((1-d*a)*d)))
      simp only [star_smul,star_trivial,smul_mul_assoc,mul_smul_comm,mul_neg,h₁]
    · change star (a + (1/2:ℝ) • (a*(1-d*a))) * J =
        J * (d + (1/2:ℝ) • ((1-d*a)*d))
      simp only [star_add,star_smul,star_trivial,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,had,h₁]
  have columnProj_orthogonal (a d J : ℂ) (hJ : star J = J)
      (had : star a * J = J*d) (hda : star d * J = J*a) :
      star (Column.proj a d) * signedPairing J = signedPairing J * Column.proj a d := by
    let j : Fin 3 → ℂ := ![J,-J,J]
    have hj (s : Fin 3) : star (j s) = j s := by
      fin_cases s <;> simp [j,hJ]
    have hc (s : Fin 3) : star (Column.col a d s) * j s = J * Column.row a d s :=
      columnAdjoint_row a d J had hda s
    have hc' (s : Fin 3) : star (Column.row a d s) * J = j s * Column.col a d s := by
      have he := congrArg star (hc s)
      simpa only [star_mul,star_star,hj,hJ] using he.symm
    ext s q
    change (Matrix.conjTranspose (Column.proj a d) * Matrix.diagonal j) s q =
      (Matrix.diagonal j * Column.proj a d) s q
    rw [Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.conjTranspose_apply,
      Column.proj,Matrix.vecMulVec_apply,Matrix.vecMulVec_apply,star_mul,mul_assoc,hc,
      ← mul_assoc,hc',mul_assoc]
  have third_orthogonal (J : ℂ) :
      star (Column.third ℂ) * signedPairing J = signedPairing J * Column.third ℂ := by
    ext i k
    fin_cases i <;> fin_cases k <;>
      simp [Column.third,signedPairing,Matrix.single,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.star_apply]
  have scalarLineFamily_idem {δ : ℝ} (hδ : 0 < δ) :
      scalarLineFamily hδ * scalarLineFamily hδ = scalarLineFamily hδ := by
    ext i k x
    change (∑ j : Fin 3, scalarLineAt δ x i j * scalarLineAt δ x j k) = scalarLineAt δ x i k
    cases x using OnePoint.rec with
    | infty => fin_cases i <;> fin_cases k <;> simp [scalarLineAt,Column.third,Matrix.single]
    | coe x => exact congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i k) (scalarLine_idem δ x.1 x.2)
  have scalarPairingFamily_star : scalarPairingFamilyᴴ = scalarPairingFamily :=
    by
      ext i j x
      fin_cases i <;> fin_cases j <;> simp [scalarPairingFamily,signedPairing]
  have scalarPairingFamily_sq : scalarPairingFamily*scalarPairingFamily=1 :=
    by
      unfold scalarPairingFamily signedPairing
      rw [Matrix.diagonal_mul_diagonal]
      ext i j x
      fin_cases i <;> fin_cases j <;> simp
  have scalarLine_orthogonal (δ ξ t : ℝ) :
      (scalarLine δ ξ t)ᴴ * signedPairing (1:ℂ) = signedPairing (1:ℂ) * scalarLine δ ξ t := by
    exact columnProj_orthogonal _ _ 1 (by simp) (by simp) (by simp)
  have scalarLineAt_orthogonal (δ : ℝ) (x : Sphere) :
      (scalarLineAt δ x)ᴴ * signedPairing (1:ℂ) = signedPairing (1:ℂ) * scalarLineAt δ x := by
    cases x using OnePoint.rec with
    | infty => exact third_orthogonal 1
    | coe x => exact scalarLine_orthogonal δ x.1 x.2
  have scalarLineFamily_orthogonal {δ : ℝ} (hδ : 0 < δ) :
      (scalarLineFamily hδ)ᴴ * scalarPairingFamily = scalarPairingFamily * scalarLineFamily hδ := by
    ext i k x
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i k) (scalarLineAt_orthogonal δ x)
    have hP (i k : Fin 3) : (scalarPairingFamily i k) x = signedPairing (1:ℂ) i k := by
      fin_cases i <;> fin_cases k <;> rfl
    change (∑ j : Fin 3, star (scalarLineAt δ x j i) * scalarPairingFamily j k x) =
      ∑ j : Fin 3, scalarPairingFamily i j x * scalarLineAt δ x j k
    simp only [hP]
    exact h
  exact HermitianFormData.projectionForm (scalarLineFamily hδ) scalarPairingFamily (scalarLineFamily_idem hδ)
    scalarPairingFamily_star scalarPairingFamily_sq (scalarLineFamily_orthogonal hδ)

def scalarReferenceForm : HermitianFormData C(Sphere,ℂ) (Fin 3) :=
  HermitianFormData.projectionForm (Column.third _) scalarPairingFamily
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Column.third,Matrix.single,Matrix.mul_apply])
    (by ext i j x; fin_cases i <;> fin_cases j <;> simp [scalarPairingFamily,signedPairing])
    (by unfold scalarPairingFamily signedPairing; rw [Matrix.diagonal_mul_diagonal];
        ext i j x; fin_cases i <;> fin_cases j <;> simp)
    (by ext i k; fin_cases i <;> fin_cases k <;>
        simp [Column.third,scalarPairingFamily,signedPairing,Matrix.single,Matrix.mul_diagonal,Matrix.diagonal_mul])

end Novikov.Cut
