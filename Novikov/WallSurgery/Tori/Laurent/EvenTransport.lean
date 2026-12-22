module

public import Novikov.WallSurgery.Tori.Laurent.EvenLagrangian

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori.EvenResidue

open _root_.Novikov.Wall
open Matrix
open scoped Matrix

variable {n k : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]

local notation "A" => LaurentCoeff n

local notation "R" => LaurentCoeff (n + 1)

local notation "W" => (1 : FreeAbelian n →* ℤˣ)

def shiftLin (Q : Matrix ι ι (LaurentCoeff (n + 1))) (M N N' : ℕ) :
    (ι × Fin N → LaurentCoeff n) →ₗ[LaurentCoeff n] (ι × Fin N' → LaurentCoeff n) where
  toFun a := coords N' (Q *ᵥ (zMon n M • poly N a))
  map_add' a b := by rw [poly_add, smul_add, mulVec_add, coords_add]
  map_smul' c a := by
    rw [poly_smul, smul_comm, mulVec_smul, coords_smul, RingHom.id_apply]

def windowLin (P : Matrix ι ι (LaurentCoeff (n + 1))) (M N N' : ℕ) :
    (ι × Fin N' → LaurentCoeff n) →ₗ[LaurentCoeff n] (ι × Fin N → LaurentCoeff n) where
  toFun b p := coef n (M + p.2) ((P *ᵥ poly N' b) p.1)
  map_add' a b := by
    funext p
    rw [poly_add, mulVec_add, Pi.add_apply, map_add]
    rfl
  map_smul' c a := by
    funext p
    rw [poly_smul, mulVec_smul, Pi.smul_apply, smul_eq_mul, coef_incl_mul]
    rfl

def upperLin (P Q : Matrix ι ι (LaurentCoeff (n + 1))) (m : ℤ) (N' : ℕ) :
    (ι × Fin N' → LaurentCoeff n) →ₗ[LaurentCoeff n] (ι × Fin N' → LaurentCoeff n) where
  toFun b := coords N' (Q *ᵥ tr m (P *ᵥ poly N' b))
  map_add' a b := by rw [poly_add, mulVec_add, tr_add, mulVec_add, coords_add]
  map_smul' c a := by
    rw [poly_smul, mulVec_smul, tr_smul, mulVec_smul, coords_smul, RingHom.id_apply]

structure ChangeData (N M N' : ℕ) (Φ Ψ P Q : Matrix ι ι (LaurentCoeff (n + 1))) : Prop where
  inverse : IsBoundedInverse N Φ Ψ
  change : IsBoundedInverse M P Q
  large : N + 2 * M ≤ N'

namespace ChangeData

variable {N M N' : ℕ} {Φ Ψ P Q : Matrix ι ι (LaurentCoeff (n + 1))}
  (h : ChangeData N M N' Φ Ψ P Q)

include h

theorem QP (x : ι → R) : Q *ᵥ (P *ᵥ x) = x := by
  rw [mulVec_mulVec, h.change.right, one_mulVec]

theorem PQ (x : ι → R) : P *ᵥ (Q *ᵥ x) = x := by
  rw [mulVec_mulVec, h.change.left, one_mulVec]

theorem shift_deg {x : ι → R} (h0 : HasDegreeGE 0 x) (hN : HasDegreeLT (N : ℤ) x) :
    HasDegreeGE 0 (Q *ᵥ (zMon n M • x)) ∧ HasDegreeLT (N' : ℤ) (Q *ᵥ (zMon n M • x)) := by
  have := h.large
  exact ⟨degGE_mulVec h.change.boundInv (degGE_zMon_smul h0 M) (by omega),
    degLT_mulVec h.change.boundInv (degLT_zMon_smul hN M) (by omega)⟩

theorem window_coords {x : ι → R} (h0 : HasDegreeGE 0 x) (d : ℤ) (hd : d < M + N) (i : ι) :
    coef n d ((P *ᵥ poly N' (coords N' x)) i) = coef n d ((P *ᵥ x) i) := by
  have := h.large
  rw [poly_coords, tr_of_degGE h0, mulVec_sub, Pi.sub_apply, map_sub]
  have e : HasDegreeGE ((M : ℤ) + N) (P *ᵥ tr (N' : ℤ) x) :=
    degGE_mulVec h.change.bound (degGE_tr _ _) (by omega)
  rw [e i d hd, sub_zero]

theorem window_shift (a : ι × Fin N → A) :
    windowLin P M N N' (shiftLin Q M N N' a) = a := by
  obtain ⟨hge, hlt⟩ := h.shift_deg (degGE_poly N a) (degLT_poly N a)
  funext p
  change coef n (M + p.2) ((P *ᵥ poly N' (coords N' (Q *ᵥ (zMon n M • poly N a)))) p.1) = a p
  rw [poly_coords_of_deg hge hlt, h.PQ, Pi.smul_apply, smul_eq_mul, coef_zMon_mul,
    add_sub_cancel_left]
  exact congrFun (coords_poly N a) p

theorem upper_upper (b : ι × Fin N' → A) :
    upperLin P Q (M + N) N' (upperLin P Q (M + N) N' b) = upperLin P Q (M + N) N' b := by
  have := h.large
  set w := P *ᵥ poly N' b with hw
  set u := Q *ᵥ tr (M + N : ℤ) w with hu
  have u0 : HasDegreeGE 0 u :=
    degGE_mulVec h.change.boundInv (degGE_tr _ _) (by omega)
  have e : tr (M + N : ℤ) (P *ᵥ poly N' (coords N' u)) =
      P *ᵥ poly N' (coords N' u) := by
    refine tr_of_degGE ?_
    rw [poly_coords, tr_of_degGE u0, mulVec_sub]
    refine degGE_sub ?_ (degGE_mulVec h.change.bound (degGE_tr _ _) (by omega))
    rw [hu, h.PQ]
    exact degGE_tr _ _
  change coords N' (Q *ᵥ tr (M + N : ℤ) (P *ᵥ poly N' (coords N' u))) = coords N' u
  rw [e, h.QP, poly_coords, tr_of_degGE u0]
  exact coords_eq_of_degGE (by
    rw [sub_sub_cancel_left]
    intro i j hj
    rw [Pi.neg_apply, map_neg, degGE_tr _ u i j hj, neg_zero])

theorem window_upper (b : ι × Fin N' → A) :
    windowLin P M N N' (upperLin P Q (M + N) N' b) = 0 := by
  have := h.large
  set w := P *ᵥ poly N' b with hw
  set u := Q *ᵥ tr (M + N : ℤ) w with hu
  have u0 : HasDegreeGE 0 u :=
    degGE_mulVec h.change.boundInv (degGE_tr _ _) (by omega)
  funext p
  have := p.2.isLt
  change coef n (M + p.2) ((P *ᵥ poly N' (coords N' u)) p.1) = 0
  rw [h.window_coords u0 _ (by omega), hu, h.PQ]
  exact degGE_tr _ _ p.1 _ (by omega)

theorem upper_shift (a : ι × Fin N → A) :
    upperLin P Q (M + N) N' (shiftLin Q M N N' a) = 0 := by
  obtain ⟨hge, hlt⟩ := h.shift_deg (degGE_poly N a) (degLT_poly N a)
  change coords N' (Q *ᵥ tr (M + N : ℤ)
    (P *ᵥ poly N' (coords N' (Q *ᵥ (zMon n M • poly N a))))) = 0
  rw [poly_coords_of_deg hge hlt, h.PQ, tr_of_degLT, mulVec_zero, coords_zero]
  exact degLT_mono (degLT_zMon_smul (degLT_poly N a) M) (by omega)

def shiftMatrix (_ : ChangeData N M N' Φ Ψ P Q) : Matrix (ι × Fin N') (ι × Fin N) A :=
  LinearMap.toMatrix' (shiftLin Q M N N')

def windowMatrix (_ : ChangeData N M N' Φ Ψ P Q) : Matrix (ι × Fin N) (ι × Fin N') A :=
  LinearMap.toMatrix' (windowLin P M N N')

def upperMatrix (_ : ChangeData N M N' Φ Ψ P Q) : Matrix (ι × Fin N') (ι × Fin N') A :=
  LinearMap.toMatrix' (upperLin P Q (M + N) N')

theorem shiftMatrix_mulVec (a : ι × Fin N → A) : h.shiftMatrix *ᵥ a = shiftLin Q M N N' a :=
  LinearMap.toMatrix'_mulVec _ _

theorem windowMatrix_mulVec (b : ι × Fin N' → A) :
    h.windowMatrix *ᵥ b = windowLin P M N N' b :=
  LinearMap.toMatrix'_mulVec _ _

theorem upperMatrix_mulVec (b : ι × Fin N' → A) :
    h.upperMatrix *ᵥ b = upperLin P Q (M + N) N' b :=
  LinearMap.toMatrix'_mulVec _ _

theorem splitData : SplitData h.shiftMatrix h.windowMatrix h.upperMatrix where
  retract := matrix_eq_of_mulVec fun a => by
    rw [← mulVec_mulVec, h.shiftMatrix_mulVec, h.windowMatrix_mulVec, h.window_shift,
      one_mulVec]
  idem := matrix_eq_of_mulVec fun b => by
    rw [← mulVec_mulVec, h.upperMatrix_mulVec, h.upperMatrix_mulVec, h.upper_upper]
  left := matrix_eq_of_mulVec fun b => by
    rw [← mulVec_mulVec, h.upperMatrix_mulVec, h.windowMatrix_mulVec, h.window_upper,
      zero_mulVec]
  right := matrix_eq_of_mulVec fun a => by
    rw [← mulVec_mulVec, h.shiftMatrix_mulVec, h.upperMatrix_mulVec, h.upper_shift,
      zero_mulVec]

omit [DecidableEq ι] h in
theorem lower_add (b : ι × Fin N' → A) :
    shiftLin Q M N N' (windowLin P M N N' b) + upperLin P Q (M + N) N' b =
      coords N' (Q *ᵥ tr (M : ℤ) (P *ᵥ poly N' b)) := by
  set w := P *ᵥ poly N' b with hw
  have e : zMon n M • poly N (windowLin P M N N' b) = tr (M : ℤ) w - tr (M + N : ℤ) w := by
    funext i
    refine laurent_ext fun d => ?_
    rw [Pi.smul_apply, smul_eq_mul, coef_zMon_mul, Pi.sub_apply, map_sub, coef_tr, coef_tr]
    have e := congrFun (poly_coords N (zMon n (-(M : ℤ)) • w)) i
    have e' : coords N (zMon n (-(M : ℤ)) • w) = windowLin P M N N' b := by
      funext p
      change coef n p.2 (zMon n (-(M : ℤ)) * w p.1) = coef n (M + p.2) (w p.1)
      rw [coef_zMon_mul, sub_neg_eq_add, add_comm (p.2 : ℤ)]
    rw [e'] at e
    rw [e, Pi.sub_apply, map_sub, coef_tr, coef_tr, Pi.smul_apply, smul_eq_mul, coef_zMon_mul,
      sub_neg_eq_add, sub_add_cancel]
    have h₁ : (0 ≤ d - (M : ℤ)) ↔ (M : ℤ) ≤ d := by omega
    have h₂ : ((N : ℤ) ≤ d - M) ↔ (M + N : ℤ) ≤ d := by omega
    simp only [h₁, h₂]
  change coords N' (Q *ᵥ (zMon n M • poly N (windowLin P M N N' b))) +
    coords N' (Q *ᵥ tr (M + N : ℤ) w) = coords N' (Q *ᵥ tr (M : ℤ) w)
  rw [e, ← coords_add, mulVec_sub, sub_add_cancel]

def complement (b : ι × Fin N' → A) : ι × Fin N' → A :=
  b - shiftLin Q M N N' (windowLin P M N N' b) - upperLin P Q (M + N) N' b

theorem complement_eq (b : ι × Fin N' → A) :
    complement (N := N) (M := M) (P := P) (Q := Q) b =
      (1 - h.shiftMatrix * h.windowMatrix - h.upperMatrix) *ᵥ b := by
  rw [sub_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, h.windowMatrix_mulVec,
    h.shiftMatrix_mulVec, h.upperMatrix_mulVec]
  rfl

theorem complement_coords (b : ι × Fin N' → A) :
    complement (N := N) (M := M) (P := P) (Q := Q) b =
      coords N' (Q *ᵥ (P *ᵥ poly N' b - tr (M : ℤ) (P *ᵥ poly N' b))) := by
  rw [complement, sub_sub, lower_add, mulVec_sub, h.QP, coords_sub, coords_poly]

theorem complement_eq_zero {v : ι → R} (h0 : HasDegreeGE 0 v)
    (hv : HasDegreeGE (M : ℤ) (P *ᵥ v)) :
    complement (N := N) (M := M) (P := P) (Q := Q) (coords N' v) = 0 := by
  have := h.large
  rw [h.complement_coords]
  have e : tr (M : ℤ) (P *ᵥ poly N' (coords N' v)) = P *ᵥ poly N' (coords N' v) := by
    refine tr_of_degGE ?_
    rw [poly_coords, tr_of_degGE h0, mulVec_sub]
    exact degGE_sub hv (degGE_mulVec h.change.bound (degGE_tr _ _) (by omega))
  rw [e, sub_self, mulVec_zero, coords_zero]

theorem transport {ψ : Matrix ι ι R} (hψ : IsHermitianLift k Φ ψ) {θ : OddLGroup W k}
    (hθ : IsStableClass k (lagL Φ N) θ) : IsStableClass k (lagL (Pᴴ * Φ * P) N') θ := by
  have hlarge := h.large
  set Φ' := Pᴴ * Φ * P with hΦ'
  have herm' : IsHermitianLift k Φ' (Pᴴ * ψ * P) := ⟨by
    rw [hΦ', hψ.eq, Matrix.mul_add, Matrix.add_mul, conjTranspose_mul, conjTranspose_mul,
      conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc Pᴴ ψᴴ P]⟩
  have bΦ : Bounded (N : ℤ) Φ := h.inverse.bound
  have bΨ : Bounded (N : ℤ) Ψ := h.inverse.boundInv
  have bP : Bounded (M : ℤ) P := h.change.bound
  have bQ : Bounded (M : ℤ) Q := h.change.boundInv
  have bPH : Bounded (M : ℤ) Pᴴ := bP.conjTranspose
  have sup : lagL Φ N ⊔ lagK Φ N = ⊤ := by
    rw [sup_comm]
    exact lagK_sup_lagL h.inverse le_rfl
  have hK : IsStableClass k (lagK Φ N) θ :=
    hθ.of_complement (isIsotropic_lagK hψ N) (isIsotropic_lagL hψ N) sup
  set I := h.shiftMatrix with hI
  set Rm := h.windowMatrix with hRm
  set p := h.upperMatrix with hp
  have data : SplitData I Rm p := h.splitData
  have hKhat : IsStableClass k (splitLag (lagK Φ N) I Rm p) θ := hK.split data
  refine hKhat.of_complement (isIsotropic_lagL herm' N')
    ((isIsotropic_lagK hψ N).split data) (eq_top_iff.2 fun g _ => ?_)
  have ΦΨ (z : ι → R) : Φ *ᵥ (Ψ *ᵥ z) = z := by
    rw [mulVec_mulVec, h.inverse.left, one_mulVec]
  have QPH (z : ι → R) : Pᴴ *ᵥ (Qᴴ *ᵥ z) = z := by
    rw [mulVec_mulVec, ← conjTranspose_mul, h.change.right, conjTranspose_one, one_mulVec]
  have Φ'Q (z : ι → R) : Φ' *ᵥ (Q *ᵥ z) = Pᴴ *ᵥ (Φ *ᵥ z) := by
    rw [hΦ', ← mulVec_mulVec, ← mulVec_mulVec, h.PQ]
  have starQ (z z' : ι → R) : star (Q *ᵥ z) ⬝ᵥ (Pᴴ *ᵥ z') = star z ⬝ᵥ z' := by
    rw [dot_conjTranspose_mulVec, h.PQ]
  set b := g ∘ Sum.inl with hb
  set g₂ := g ∘ Sum.inr with hg₂
  set wb := P *ᵥ poly N' b with hwb
  set x₂ := Q *ᵥ (wb - tr (M : ℤ) wb) with hx₂
  set g' := g₂ - coords N' (Φ' *ᵥ x₂) with hg'
  set f := Qᴴ *ᵥ poly N' g' with hf
  set w₁ := tr (M + N : ℤ) f with hw₁
  set x₁ := Q *ᵥ (Ψ *ᵥ w₁) with hx₁
  have x₂ge : HasDegreeGE 0 x₂ := by
    have e : x₂ = poly N' b - Q *ᵥ tr (M : ℤ) wb := by rw [hx₂, mulVec_sub, hwb, h.QP]
    rw [e]
    exact degGE_sub (degGE_poly _ _) (degGE_mulVec bQ (degGE_tr _ _) (by omega))
  have x₂L : InL Φ' N' x₂ := by
    refine ⟨x₂ge, ?_⟩
    rw [hx₂, Φ'Q]
    exact degLT_mulVec bPH (degLT_mulVec bΦ (degLT_sub_tr (M : ℤ) wb) le_rfl) (by omega)
  have Φ'x₁ : Φ' *ᵥ x₁ = Pᴴ *ᵥ w₁ := by rw [hx₁, Φ'Q, ΦΨ]
  have x₁ge : HasDegreeGE 0 x₁ :=
    degGE_mulVec (a := (M : ℤ)) bQ (degGE_mulVec bΨ (degGE_tr _ _) (by omega)) (by omega)
  have x₁L : InL Φ' N' x₁ := by
    refine ⟨x₁ge, ?_⟩
    have e : Pᴴ *ᵥ w₁ = poly N' g' - Pᴴ *ᵥ (f - w₁) := by
      rw [mulVec_sub, hf, QPH, sub_sub_cancel]
    rw [Φ'x₁, e]
    exact degLT_sub (degLT_poly _ _)
      (degLT_mulVec bPH (degLT_sub_tr (M + N : ℤ) f) (by omega))
  set x₀ := x₁ + x₂ with hx₀
  set a₀ := windowLin P M N N' (b - coords N' x₀) with ha₀
  set f₀ := Iᴴ *ᵥ (g₂ - coords N' (Φ' *ᵥ x₀)) with hf₀
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.1 (sup ▸ Submodule.mem_top :
    Sum.elim a₀ f₀ ∈ lagL Φ N ⊔ lagK Φ N)
  obtain ⟨x, hx, rfl⟩ := hu
  obtain ⟨y, hy, rfl⟩ := hv
  set x₃ := Q *ᵥ (zMon n M • x) with hx₃
  have x₃ge : HasDegreeGE 0 x₃ :=
    degGE_mulVec bQ (degGE_zMon_smul hx.ge M) (by omega)
  have Φ'x₃ : Φ' *ᵥ x₃ = Pᴴ *ᵥ (zMon n M • (Φ *ᵥ x)) := by rw [hx₃, Φ'Q, mulVec_smul]
  have x₃L : InL Φ' N' x₃ := by
    refine ⟨x₃ge, ?_⟩
    rw [Φ'x₃]
    exact degLT_mulVec bPH (degLT_zMon_smul hx.lt M) (by omega)
  set xh := x₀ + x₃ with hxh
  have xhL : InL Φ' N' xh := by
    refine ⟨degGE_add (degGE_add x₁ge x₂ge) x₃ge, ?_⟩
    rw [hxh, hx₀, mulVec_add, mulVec_add]
    exact degLT_add (degLT_add x₁L.lt x₂L.lt) x₃L.lt
  have hPx₃ : P *ᵥ x₃ = zMon n M • x := by rw [hx₃, h.PQ]
  have hPx₃ge : HasDegreeGE (M : ℤ) (P *ᵥ x₃) := by
    rw [hPx₃]
    exact degGE_mono (degGE_zMon_smul hx.ge M) (by omega)
  have Rx₃ : windowLin P M N N' (coords N' x₃) = coords N x := by
    funext q
    have := q.2.isLt
    change coef n (M + q.2) ((P *ᵥ poly N' (coords N' x₃)) q.1) = coef n q.2 (x q.1)
    rw [h.window_coords x₃ge _ (by omega), hPx₃, Pi.smul_apply, smul_eq_mul, coef_zMon_mul,
      add_sub_cancel_left]
  have first : a₀ = coords N x + -coords N y := funext fun q =>
    (congrFun huv (Sum.inl q)).symm
  have second : f₀ = coords N (Φ *ᵥ x) + coords N (Φ *ᵥ (y - tr 0 y)) := funext fun q =>
    (congrFun huv (Sum.inr q)).symm
  have qb : complement (N := N) (M := M) (P := P) (Q := Q) b = coords N' x₂ := by
    rw [h.complement_coords]
  have qq (z : ι × Fin N' → A) :
      complement (N := N) (M := M) (P := P) (Q := Q)
        (complement (N := N) (M := M) (P := P) (Q := Q) z) =
        complement (N := N) (M := M) (P := P) (Q := Q) z := by
    rw [h.complement_eq, h.complement_eq, mulVec_mulVec, data.facts.2.2.2.2]
  have qsub (z z' : ι × Fin N' → A) :
      complement (N := N) (M := M) (P := P) (Q := Q) (z - z') =
        complement (N := N) (M := M) (P := P) (Q := Q) z -
          complement (N := N) (M := M) (P := P) (Q := Q) z' := by
    rw [h.complement_eq, h.complement_eq, h.complement_eq, mulVec_sub]
  have qx₁ : complement (N := N) (M := M) (P := P) (Q := Q) (coords N' x₁) = 0 := by
    refine h.complement_eq_zero x₁ge ?_
    rw [hx₁, h.PQ]
    exact degGE_mulVec (a := (M + N : ℤ)) bΨ (degGE_tr _ _) (by omega)
  set e := b - coords N' xh with he
  have qe : complement (N := N) (M := M) (P := P) (Q := Q) e = 0 := by
    have e' : coords N' xh = coords N' x₁ + coords N' x₂ + coords N' x₃ := by
      rw [hxh, hx₀, coords_add, coords_add]
    have q₂ : complement (N := N) (M := M) (P := P) (Q := Q) (coords N' x₂) = coords N' x₂ := by
      rw [← qb, qq]
    have q₃ := h.complement_eq_zero (N' := N') x₃ge hPx₃ge
    have qadd (z z' : ι × Fin N' → A) :
        complement (N := N) (M := M) (P := P) (Q := Q) (z + z') =
          complement (N := N) (M := M) (P := P) (Q := Q) z +
            complement (N := N) (M := M) (P := P) (Q := Q) z' := by
      rw [h.complement_eq, h.complement_eq, h.complement_eq, mulVec_add]
    rw [he, qsub, e', qadd, qadd, qx₁, q₂, q₃, qb, zero_add, add_zero, sub_self]
  have Re : windowLin P M N N' e = -coords N y := by
    have e' : e = (b - coords N' x₀) - coords N' x₃ := by
      rw [he, hxh, coords_add, sub_add_eq_sub_sub]
    rw [e', map_sub, ← ha₀, first, Rx₃, add_sub_cancel_left]
  set hh := g₂ - coords N' (Φ' *ᵥ xh) with hhh
  have shift_dot (c : ι × Fin N → A) (z : ι → R) (hz : HasDegreeLT (N' : ℤ) z) :
      star (shiftLin Q M N N' c) ⬝ᵥ coords N' z =
        coef n 0 (star (Q *ᵥ (zMon n M • poly N c)) ⬝ᵥ z) := by
    obtain ⟨hge, hlt⟩ := h.shift_deg (degGE_poly N c) (degLT_poly N c)
    change star (coords N' (Q *ᵥ (zMon n M • poly N c))) ⬝ᵥ coords N' z = _
    rw [dot_coords, poly_coords_of_deg hge hlt]
  have Ih₃ : Iᴴ *ᵥ coords N' (Φ' *ᵥ x₃) = coords N (Φ *ᵥ x) := by
    refine eq_of_dot_eq fun c => ?_
    rw [dot_conjTranspose_mulVec, h.shiftMatrix_mulVec, shift_dot c _ x₃L.lt, Φ'x₃, starQ,
      dot_coords]
    refine congrArg _ ?_
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_smul, star_zMon,
      mul_comm (zMon n (-(M : ℤ))), zMon_mul_neg, one_smul]
  have upper_dot (c : ι × Fin N' → A) (z : ι → R) (hz : HasDegreeLT (N' : ℤ) z) :
      star (upperLin P Q (M + N) N' c) ⬝ᵥ coords N' z =
        coef n 0 (star (Q *ᵥ tr (M + N : ℤ) (P *ᵥ poly N' c)) ⬝ᵥ z) := by
    set u := Q *ᵥ tr (M + N : ℤ) (P *ᵥ poly N' c) with hu
    have u0 : HasDegreeGE 0 u := degGE_mulVec bQ (degGE_tr _ _) (by omega)
    change star (coords N' u) ⬝ᵥ coords N' z = _
    rw [dot_coords, poly_coords, tr_of_degGE u0, star_sub, sub_dotProduct, map_sub,
      coef_zero_dot_eq_zero (u := tr (N' : ℤ) u) (v := z) (Or.inr ⟨degGE_tr _ _, hz⟩), sub_zero]
  have ph₃ : pᴴ *ᵥ coords N' (Φ' *ᵥ x₃) = 0 := by
    refine eq_of_dot_eq fun c => ?_
    rw [dot_conjTranspose_mulVec, h.upperMatrix_mulVec, upper_dot c _ x₃L.lt, Φ'x₃, starQ,
      dotProduct_zero]
    exact coef_zero_dot_eq_zero (a := (M + N : ℤ)) (Or.inr ⟨degGE_tr _ _,
      degLT_mono (degLT_zMon_smul hx.lt M) (by omega)⟩)
  have ph₁ : pᴴ *ᵥ coords N' (Φ' *ᵥ x₁) = pᴴ *ᵥ g' := by
    refine eq_of_dot_eq fun c => ?_
    rw [dot_conjTranspose_mulVec, dot_conjTranspose_mulVec, h.upperMatrix_mulVec,
      upper_dot c _ x₁L.lt]
    conv_rhs => rw [← coords_poly N' g']
    rw [upper_dot c _ (degLT_poly _ _), Φ'x₁, starQ]
    have e' : poly N' g' = Pᴴ *ᵥ f := by rw [hf, QPH]
    rw [e', starQ]
    have e'' : f = w₁ + (f - w₁) := (add_sub_cancel _ _).symm
    conv_rhs => rw [e'']
    rw [dotProduct_add, map_add, coef_zero_dot_eq_zero (a := (M + N : ℤ)) (v := f - w₁)
      (Or.inr ⟨degGE_tr _ _, degLT_sub_tr _ _⟩), add_zero]
  have Ih : Iᴴ *ᵥ hh = coords N (Φ *ᵥ (y - tr 0 y)) := by
    have e' : hh = (g₂ - coords N' (Φ' *ᵥ x₀)) - coords N' (Φ' *ᵥ x₃) := by
      rw [hhh, hxh, mulVec_add, coords_add, sub_add_eq_sub_sub]
    rw [e', mulVec_sub, ← hf₀, second, Ih₃, add_sub_cancel_left]
  have ph : pᴴ *ᵥ hh = 0 := by
    have e' : hh = g' - coords N' (Φ' *ᵥ x₁) - coords N' (Φ' *ᵥ x₃) := by
      rw [hhh, hg', hxh, hx₀, mulVec_add, mulVec_add, coords_add, coords_add]
      abel
    rw [e', mulVec_sub, mulVec_sub, ph₁, sub_self, ph₃, sub_zero]
  have eq₁ : I *ᵥ (-coords N y) + p *ᵥ e = e := by
    have e' : (1 - I * Rm - p) *ᵥ e = 0 := by rw [← h.complement_eq, qe]
    rw [sub_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, sub_sub, sub_eq_zero] at e'
    have e'' : Rm *ᵥ e = -coords N y := by rw [hRm, h.windowMatrix_mulVec, Re]
    rw [e''] at e'
    exact e'.symm
  have eq₂ : Rmᴴ *ᵥ coords N (Φ *ᵥ (y - tr 0 y)) + (1 - I * Rm - p)ᴴ *ᵥ hh = hh := by
    rw [← Ih, conjTranspose_sub, conjTranspose_sub, conjTranspose_one, conjTranspose_mul,
      sub_mulVec, sub_mulVec, one_mulVec, ← mulVec_mulVec, ph, sub_zero, add_sub_cancel]
  refine Submodule.mem_sup.2 ⟨Sum.elim (I *ᵥ (-coords N y) + p *ᵥ e)
    (Rmᴴ *ᵥ coords N (Φ *ᵥ (y - tr 0 y)) + (1 - I * Rm - p)ᴴ *ᵥ hh),
    mem_splitLag.2 ⟨gamma Φ N y, ⟨y, hy, rfl⟩, e, hh, rfl⟩,
    beta Φ' N' xh, ⟨xh, xhL, rfl⟩, ?_⟩
  rw [eq₁, eq₂, beta, ← Sum.elim_add_add, he, hhh, sub_add_cancel, sub_add_cancel, hb, hg₂,
    Sum.elim_comp_inl_inr]

end ChangeData

end Novikov.WallSurgery.Tori.EvenResidue
