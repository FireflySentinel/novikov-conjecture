module

public import Novikov.VanishingCutWitt
public import Novikov.VanishingScalarClass

@[expose] public section

noncomputable section

open Bost WithLp Matrix Filter
open scoped Classical TensorProduct Matrix Matrix.Norms.Operator Pointwise

namespace Novikov.Cut

theorem rational_two_nsmul_tmul_zero {W : Type*} [AddCommGroup W] (x : W)
    (h : (1 : ℚ) ⊗ₜ[ℤ] (2 • x)=0) : (1 : ℚ) ⊗ₜ[ℤ] x=0 := by
  rw [two_nsmul,TensorProduct.tmul_add,← TensorProduct.add_tmul] at h
  have he := congrArg (TensorProduct.map ((1/2 : ℚ) • (LinearMap.id : ℚ →ₗ[ℤ] ℚ))
    (LinearMap.id : W →ₗ[ℤ] W)) h
  rw [map_zero,TensorProduct.map_tmul,LinearMap.smul_apply,LinearMap.id_apply,LinearMap.id_apply] at he
  norm_num [smul_eq_mul] at he
  exact he

variable {G A : Type*} [Group G] [NonUnitalCStarAlgebra A]
  {α : IsometricAction ℂ G A} [α.PreservesStar]
  {d : Type} [Fintype d] [DecidableEq d]

set_option backward.isDefEq.respectTransparency false in
theorem transferStage_beta_difference (s : TransferStage α d) (Jc : Matrix d d ℂ)
    (hJ : Jcᴴ=Jc) (hJJ : Jc*Jc=1) (m : ℕ) (hm : 0 < m) (b : HermitianForm (CutAlgebra α))
    (hs : s.hasClass Jc m b)
    (hd : 4*domNorm (s.w-s.w*s.w)<1)
    (ho : star s.w*transferPairing α s.degree Jc=transferPairing α s.degree Jc*s.w)
    (data : CutProjectionData α ((s.X×s.X)×d) (2*m) (atPairs s.μ) (flatPairing (α:=α) s.degree Jc))
    (hClass : (1:ℚ) ⊗ₜ[ℤ] fullyReduced (2*m) (Witt.ofData data.form) =
      (1:ℚ) ⊗ₜ[ℤ] betaIteration (show 0<delta (2*m) by unfold delta; positivity) (2*m)
        (correctedClass s.w (transferPairing α s.degree Jc) hd
          (transferPairing_star s.degree hJ) (transferPairing_sq s.degree hJJ) ho))
    (hIdeal : Subsingleton (ReducedRationalWitt (matchingSectionIdeal α
      (cutLabels (fun i : IndexCopies ((s.X×s.X)×d) (2*m) => atPairs s.μ (original (2*m) i))) (cutZeroSet (2*m))))) :
    (1 : ℚ) ⊗ₜ[ℤ] betaIteration (show 0<delta (2*m) by unfold delta; positivity) (2*m)
      (Witt.of b-Witt.map (NonUnitalStarRingHom.ofClass (cutScalarCoefficient (α:=α))) (Witt.of b))=0 := by
  have he := cutClass_beta_scalar_of_vanishing data (flatPairing_isolated s.μ s.degree Jc)
    (flatPairing_star s.degree Jc hJ) (flatPairing_sq s.degree Jc hJJ)
    (show 0<delta (2*m) by unfold delta; positivity) _ hClass hIdeal
  rw [transferStage_scalar_difference s Jc hJ hJJ m b hs hd ho,map_nsmul] at he
  exact rational_two_nsmul_tmul_zero _ he

end Novikov.Cut
