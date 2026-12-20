module

public import Novikov.BottCoordinateReduction

@[expose] public section

noncomputable section

namespace Novikov.Cut

open BottPeriodicity

variable {R S : Type*} [NormedRing R] [StarRing R] [ContinuousStar R]
  [NormedRing S] [StarRing S] [ContinuousStar S]

theorem functionStarMap_collapse {n : ℕ} (j : Fin n) (f : R →⋆ₙ+* S) (hf : Continuous f) :
    (functionStarMap (Sigma n) f hf).comp (collapseStar j) =
      (collapseStar j).comp (functionStarMap (Sigma n) f hf) := by
  ext a x
  rfl

theorem reducePartial_natural (n : ℕ) (f : R →⋆ₙ+* S) (hf : Continuous f)
    (x : Witt C(Sigma n,R)) (k : ℕ) :
    Witt.map (functionStarMap (Sigma n) f hf) (reducePartial n k x) =
      reducePartial n k (Witt.map (functionStarMap (Sigma n) f hf) x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [reducePartial,reducePartial]
    split
    · rename_i hk
      simp only [AddMonoidHom.comp_apply,reduceCoord,AddMonoidHom.sub_apply,AddMonoidHom.id_apply,map_sub]
      have hComm : Witt.map (functionStarMap (Sigma n) f hf)
          (Witt.map (collapseStar (⟨k,hk⟩:Fin n)) (reducePartial n k x)) =
          Witt.map (collapseStar (⟨k,hk⟩:Fin n))
            (Witt.map (functionStarMap (Sigma n) f hf) (reducePartial n k x)) := by
        rw [← AddMonoidHom.comp_apply,← Witt.map_comp,functionStarMap_collapse,Witt.map_comp]
        rfl
      rw [hComm,ih]
    · exact ih

theorem fullyReduced_natural (n : ℕ) (f : R →⋆ₙ+* S) (hf : Continuous f) (x : Witt C(Sigma n,R)) :
    Witt.map (functionStarMap (Sigma n) f hf) (fullyReduced n x) =
      fullyReduced n (Witt.map (functionStarMap (Sigma n) f hf) x) :=
  reducePartial_natural n f hf x n

end Novikov.Cut
