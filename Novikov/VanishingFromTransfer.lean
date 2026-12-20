module

public import Novikov.VanishingTransferReduction
public import Novikov.CutIdealVanishing
public import Novikov.BottIterationRational
public import Novikov.VanishingReducedClass

@[expose] public section

noncomputable section

open Bost WithLp Matrix Filter
open scoped Classical TensorProduct Matrix Matrix.Norms.Operator Topology Pointwise

namespace Novikov.Cut

variable {G A : Type*} [Group G] [NonUnitalCStarAlgebra A]
  {α : IsometricAction ℂ G A} [α.PreservesStar]

set_option backward.isDefEq.respectTransparency false in
theorem hermitianTransfer_beta_zero (b : HermitianForm (CutAlgebra α))
    (hT : HermitianTransfer b)
    (hFinite : ∀ (n : ℕ) (H : Subgroup G), Finite H → Subsingleton (ReducedRationalWitt
      (onePointVanishing (Fin n→ℝ) (CrossedProduct (α.restrict H.subtype))))) :
    ∃ (m : ℕ) (hm : 0 < m), betaIterationRational (show 0<delta m by unfold delta; positivity) m
      (RationalWitt.of b-RationalWitt.map (NonUnitalStarRingHom.ofClass (cutScalarCoefficient (α:=α)))
        (RationalWitt.of b))=0 := by
  obtain ⟨d,hdF,hdD,Jc,hJ,hJJ,m,s,hs,hp,hV,hE⟩ := hT
  let : Fintype d := hdF
  let : DecidableEq d := hdD
  let m0 := max 1 m
  have hm0 : 0 < m0 := by exact lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hs0 : ∀ᶠ n in atTop, (s n).hasClass Jc m0 b := by
    filter_upwards [hs] with n hn
    obtain ⟨hm,hScalar,hProp,hOrth,hP,hE0,hEOrth,hClass⟩ := hn
    exact ⟨fun i => (hm i).trans (le_max_right _ _),hScalar,hProp,hOrth,hP,hE0,hEOrth,hClass⟩
  have hmass : ∀ᶠ n in atTop, ∀ i, ((s n).μ i).val.support.ncard ≤ m0 := hs0.mono fun _ hn => hn.1
  have hself : ∀ᶠ n in atTop, star (s n).w*transferPairing α (s n).degree Jc=
      transferPairing α (s n).degree Jc*(s n).w := by
    filter_upwards [hs0] with n hn
    obtain ⟨_,_,_,ho,_,_,_,_⟩ := hn
    exact ho
  obtain ⟨C,_,hC⟩ := stageDom_controlled s hV
  have hv : ∃ C : ℝ, ∀ᶠ n in atTop, stageDom s n ≤ Real.exp (C*n) := ⟨C,hC.mono fun _ hn => hn.2⟩
  have hc := lem_cut s Jc hJ hJJ hm0 hmass hself hp hv (stageDomError_small s hE)
  obtain ⟨n,hn,hdata⟩ := (hs0.and hc).exists
  obtain ⟨hd,ho,data,hClass⟩ := hdata
  have hIdeal := cutIdeal_vanish_of_finite_stabilizer_suspensions (α:=α) (m:=2*m0)
    (fun i : IndexCopies (((s n).X×(s n).X)×d) (2*m0) => atPairs (s n).μ (original (2*m0) i)) hFinite
  have he := transferStage_beta_difference (s n) Jc hJ hJJ m0 hm0 b hn hd ho data hClass hIdeal
  refine ⟨2*m0,by omega,?_⟩
  simp only [RationalWitt.of,RationalWitt.map_tmul,← TensorProduct.tmul_sub,betaIterationRational_tmul] 
  exact he

end Novikov.Cut
