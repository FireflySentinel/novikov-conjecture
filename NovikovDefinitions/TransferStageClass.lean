module

public import NovikovDefinitions.Cut

@[expose] public section

noncomputable section

open Filter Asymptotics Bost
open scoped Classical Matrix Matrix.Norms.Operator Topology TensorProduct

namespace Novikov

open Cut

variable {G A : Type*} {d : Type} [Group G] [NonUnitalCStarAlgebra A]
  {α : IsometricAction ℂ G A} [α.PreservesStar] [Fintype d] [DecidableEq d]

def Cut.TransferStage.correctedTransferClass (z : TransferStage α d) (Jc : Matrix d d ℂ)
    (hJ : Jcᴴ=Jc) (hJJ : Jc*Jc=1) (hd : 4*domNorm (z.w-z.w*z.w)<1)
    (horth : star z.w * transferPairing α z.degree Jc = transferPairing α z.degree Jc * z.w) :
    Witt (CutAlgebra α) :=
  let J := transferPairing α z.degree Jc
  correctedClass z.w J hd (by
    let J₀ := scalarLift α Jc
    have hJ₀ : star J₀ = J₀ := by
      ext i j
      change star (algebraMap ℂ (CutAlgebra α) (Jc j i)) = algebraMap ℂ _ (Jc i j)
      have hij : star (Jc j i) = Jc i j := congrFun (congrFun hJ i) j
      rw [Algebra.algebraMap_eq_smul_one, star_smul, star_one, hij, Algebra.algebraMap_eq_smul_one]
    let deg := z.degree
    have hswap (i : z.X × z.X) : signed deg i.swap J₀ = signed deg i J₀ := by
      have h : oddPair deg i.swap ↔ oddPair deg i := and_comm
      by_cases hi : oddPair deg i <;> simp [signed, h, hi]
    change star (pair deg J₀) = pair deg J₀
    apply Matrix.ext
    intro i j
    change star (pair deg J₀ j i) = pair deg J₀ i j
    by_cases h : i.swap = j
    · subst j
      simp only [pair, Matrix.of_apply, Prod.swap_swap, ite_true, hswap]
      unfold signed
      split <;> simp [hJ₀]
    · have h' : j.swap ≠ i := fun he => h (by rw [← he, Prod.swap_swap])
      simp [pair,h,h']) (by
    let J₀ := scalarLift α Jc
    have hJ₀ : J₀ * J₀ = 1 := by
      dsimp only [J₀]
      rw [scalarLift, ← map_mul, hJJ, map_one]
    let deg := z.degree
    have hswap (i : z.X × z.X) : signed deg i.swap J₀ = signed deg i J₀ := by
      have h : oddPair deg i.swap ↔ oddPair deg i := and_comm
      by_cases hi : oddPair deg i <;> simp [signed, h, hi]
    change pair deg J₀ * pair deg J₀ = 1
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_apply, Finset.sum_eq_single i.swap]
    · simp only [pair, Matrix.of_apply, Prod.swap_swap, ite_true, hswap, Matrix.one_apply]
      split
      · unfold signed
        split <;> simp [hJ₀]
      · simp
    · intro k _ hk
      simp [pair, Ne.symm hk]
    · simp) horth

end Novikov
