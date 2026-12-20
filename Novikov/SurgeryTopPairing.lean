module

public import Novikov.SurgeryCorrection

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Idempotents CategoryTheory.Limits CategoryTheory.Preadditive

namespace Novikov.AdditiveAdjoint

universe u v

variable {C : Type u} [Category.{v} C] [Preadditive C] (d : AdditiveAdjoint C)

set_option backward.isDefEq.respectTransparency false in
theorem topPairingCorrection_zero {X : ProjectiveChain (C:=C)} {n t j k : ℤ}
    (h₁ : t+j=n-1) (h₂ : j+1=k) (hTop : n<2*t)
    (b : GradedPairing d X (n-1))
    (f : projectiveDualObj d (X.X t) ⟶ X.X k)
    (hf : b ⟨(t,j),h₁⟩=orientationSign t • (f≫X.d k j)) :
    (b-pairingBoundary d X n
      (symmetrizePairing d (sparsePairing d X (show t+k=n by omega) f))) ⟨(t,j),h₁⟩=0 := by
  let u := sparsePairing d X (show t+k=n by omega) f
  let a : GradingIndex (n-1) := ⟨(t,j),by dsimp; omega⟩
  let a' : GradingIndex (n-1) := ⟨(j,t),by dsimp; omega⟩
  have hu : u ⟨(t,j+1),by dsimp; omega⟩ ≫ X.d (j+1) j=f≫X.d k j := by
    subst k
    dsimp only [u]
    rw [sparsePairing_entry]
  have ha : pairingBoundary d X n u a=orientationSign t • (f≫X.d k j) := by
    change projectiveAdjoint d (X.d (t+1) t) ≫
      u ⟨(t+1,j),by dsimp; omega⟩ + orientationSign t •
        (u ⟨(t,j+1),by dsimp; omega⟩ ≫ X.d (j+1) j) = _
    have hz : u ⟨(t+1,j),by dsimp; omega⟩ = 0 :=
      sparsePairing_off d (show t+k=n by omega) f ⟨(t+1,j),by dsimp; omega⟩ (by dsimp; omega)
    rw [hz, comp_zero, zero_add, hu]
  have ha' : pairingBoundary d X n u a'=0 :=
    sparsePairing_boundary_zero d (show t+k=n by omega) f a'
      (show j+1≠t by omega) (show j≠t by omega)
  have ht : pairingBoundary d X n (gradedTranspose d X n u) a=0 := by
    rw [pairingBoundary_transpose]
    change orientationSign (t*j) • pairingTranspose d (pairingBoundary d X n u a')=0
    rw [ha',pairingTranspose_zero,smul_zero]
  change b ⟨(t,j),h₁⟩ -
    pairingBoundary d X n (u+gradedTranspose d X n u) a=0
  rw [map_add]
  change b ⟨(t,j),h₁⟩ -
    (pairingBoundary d X n u a+pairingBoundary d X n (gradedTranspose d X n u) a)=0
  rw [ha,ht,add_zero,hf,sub_self]

set_option backward.isDefEq.respectTransparency false in
theorem topPairingCorrection_support {X : ProjectiveChain (C:=C)} {n t j k : ℤ}
    (h₁ : t+j=n-1) (h₂ : j+1=k) (hTop : n<2*t)
    (b : GradedPairing d X (n-1)) (hb : gradedTranspose d X (n-1) b=b)
    (f : projectiveDualObj d (X.X t) ⟶ X.X k)
    (hf : b ⟨(t,j),h₁⟩=orientationSign t • (f≫X.d k j))
    (q : GradingIndex (n-1)) (hq : q.val.1=t ∨ q.val.2=t) :
    (b-pairingBoundary d X n
      (symmetrizePairing d (sparsePairing d X (show t+k=n by omega) f))) q=0 := by
  let c : GradedPairing d X (n-1) := b-pairingBoundary d X n
    (symmetrizePairing d (sparsePairing d X (show t+k=n by omega) f))
  have hc : gradedTranspose d X (n-1) c=c := correctedPairing_symmetric d (n:=n) b hb _
  have hq₁ : c ⟨(t,j),h₁⟩=0 := topPairingCorrection_zero d h₁ h₂ hTop b f hf
  have hq₂ : c ⟨(j,t),by omega⟩=0 := by
    have h := congrFun hc ⟨(j,t),by omega⟩
    change orientationSign (j*t) • pairingTranspose d (c ⟨(t,j),h₁⟩)=c ⟨(j,t),by omega⟩ at h
    rw [hq₁,pairingTranspose_zero,smul_zero] at h
    exact h.symm
  obtain ⟨⟨u,w⟩,he⟩ := q
  change u+w=n-1 at he
  change u=t ∨ w=t at hq
  rcases hq with rfl|rfl
  · have hj : w=j := by omega
    subst w
    exact hq₁
  · have hj : u=j := by omega
    subst u
    exact hq₂

end Novikov.AdditiveAdjoint
