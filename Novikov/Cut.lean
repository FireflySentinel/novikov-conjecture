module

public import NovikovDefinitions.TransferStageClass
public import Novikov.BottExistence

@[expose] public section

noncomputable section

open Filter Asymptotics Bost
open scoped Classical Matrix Matrix.Norms.Operator Topology TensorProduct

namespace Novikov

open Cut

variable {G A : Type*} {d : Type} [Group G] [NonUnitalCStarAlgebra A]
  {α : IsometricAction ℂ G A} [α.PreservesStar] [Fintype d] [DecidableEq d]

theorem cut (s : ℕ→TransferStage α d) (Jc : Matrix d d ℂ)
    (hJ : Jcᴴ=Jc) (hJJ : Jc*Jc=1) {m0 : ℕ} (hm0 : 0 < m0)
    (hmass : ∀ᶠ n in atTop, ∀ i, ((s n).μ i).val.support.ncard ≤ m0)
    (hself : ∀ᶠ n in atTop, star (s n).w * transferPairing α (s n).degree Jc =
      transferPairing α (s n).degree Jc * (s n).w)
    (hp : Tendsto (fun n=>(s n).prop) atTop (𝓝 0))
    (hv : ∃ a : ℝ, ∀ᶠ n in atTop, (s n).norm ≤ Real.exp (a*n))
    (hE : ∀ c : ℝ, 0 < c → (fun n => (s n).error) =o[atTop] fun n=>Real.exp (-c*n)) :
    ∀ᶠ n in atTop,
      let J := transferPairing α (s n).degree Jc
      ∃ (hd : 4*domNorm ((s n).w-(s n).w*(s n).w)<1) (horth : star (s n).w*J=J*(s n).w)
        (data : CutProjectionData α (((s n).X×(s n).X)×d) (2*m0) (atPairs (s n).μ)
          (flatPairing (α:=α) (s n).degree Jc)),
        (1:ℚ) ⊗ₜ[ℤ] fullyReduced (2*m0) (Witt.ofData data.form) =
          (1:ℚ) ⊗ₜ[ℤ] betaIteration (show 0 < delta (2*m0) by unfold delta; positivity) (2*m0)
            ((s n).correctedTransferClass Jc hJ hJJ hd horth) := by
  obtain ⟨a,_,ha⟩ := stageDom_controlled s hv
  exact lem_cut s Jc hJ hJJ hm0 hmass hself hp ⟨a,ha.mono fun n hn => hn.2⟩
    (stageDomError_small s hE)

end Novikov
