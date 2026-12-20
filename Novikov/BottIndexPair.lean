module

public import Novikov.BottFiniteIndexMap
public import Novikov.LTheoryAlgebra

@[expose] public section

noncomputable section

open scoped Classical Matrix Matrix.Norms.Operator TensorProduct
open Matrix Bost

namespace Novikov.BottIndex

variable {A B : Type*} [NormedRing A] [CompleteSpace A]
    [NormedRing B] [CompleteSpace B]

def pairLaurent (a : Laurent A) (b : Laurent B) : Laurent (A×B) :=
  Ell1.mk (fun g => (a g,b g)) (by
    apply (a.summable_norm.add b.summable_norm).of_nonneg_of_le (fun _ => norm_nonneg _)
    intro g
    change max ‖a g‖ ‖b g‖ ≤ ‖a g‖+‖b g‖
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))

omit [CompleteSpace A] [CompleteSpace B] in
@[simp] theorem pairLaurent_apply (a : Laurent A) (b : Laurent B) (g : Multiplicative ℤ) :
    pairLaurent a b g=(a g,b g) := rfl

omit [CompleteSpace A] [CompleteSpace B] in
theorem fstBound : ∃ C : ℝ,∀ x : A×B, ‖(RingHom.fst A B) x‖ ≤ C*‖x‖ :=
  ⟨1,fun x => by change ‖x.1‖ ≤ (1:ℝ)*max ‖x.1‖ ‖x.2‖; rw [one_mul]; exact le_max_left _ _⟩

omit [CompleteSpace A] [CompleteSpace B] in
theorem sndBound : ∃ C : ℝ,∀ x : A×B, ‖(RingHom.snd A B) x‖ ≤ C*‖x‖ :=
  ⟨1,fun x => by change ‖x.2‖ ≤ (1:ℝ)*max ‖x.1‖ ‖x.2‖; rw [one_mul]; exact le_max_right _ _⟩

@[simp] theorem pairLaurent_fst (a : Laurent A) (b : Laurent B) :
    ringLaurentMap (RingHom.fst A B) fstBound (pairLaurent a b)=a := by ext g; rfl

@[simp] theorem pairLaurent_snd (a : Laurent A) (b : Laurent B) :
    ringLaurentMap (RingHom.snd A B) sndBound (pairLaurent a b)=b := by ext g; rfl

theorem pairLaurent_eta (a : Laurent (A×B)) :
    pairLaurent (ringLaurentMap (RingHom.fst A B) fstBound a) (ringLaurentMap (RingHom.snd A B) sndBound a)=a := by
  apply Ell1.ext
  intro g
  change ((a g).1,(a g).2)=a g
  exact Prod.mk.eta

variable [NormedAlgebra ℂ A] [NormedAlgebra ℝ A] [StarRing A] [StarModule ℂ A] [StarModule ℝ A] [ContinuousStar A]
    [NormedAlgebra ℂ B] [NormedAlgebra ℝ B] [StarRing B] [StarModule ℂ B] [StarModule ℝ B] [ContinuousStar B]

set_option backward.isDefEq.respectTransparency false in
theorem finiteIndexClass_pair (m : ℕ) (J : A) (K : B)
    (hJ : star J=J) (hJJ : J*J=1) (hK : star K=K) (hKK : K*K=1)
    (a : Laurent A) (b : Laurent B) (ha : indexAdmissible m J a) (hb : indexAdmissible m K b)
    (h : indexAdmissible m (J,K) (pairLaurent a b)) :
    finiteIndexClass m (J,K) (Prod.ext hJ hK) (Prod.ext hJJ hKK) (pairLaurent a b) h =
      Witt.map (LTheory.intoFirstStar A B) (finiteIndexClass m J hJ hJJ a ha)+
      Witt.map (LTheory.intoSecondStar A B) (finiteIndexClass m K hK hKK b hb) := by
  let x := finiteIndexClass m (J,K) (Prod.ext hJ hK) (Prod.ext hJJ hKK) (pairLaurent a b) h
  have h₁ : Witt.map (LTheory.firstStar A B) x=finiteIndexClass m J hJ hJJ a ha := by
    have ha' : indexAdmissible m ((RingHom.fst A B) (J,K))
        (ringLaurentMap (RingHom.fst A B) fstBound (pairLaurent a b)) := by
      change indexAdmissible m J _
      simpa only [pairLaurent_fst] using ha
    have he := finiteIndexClass_map (RingHom.fst A B) (fun _ => rfl) fstBound (fun _ _ => rfl)
      m (J,K) (Prod.ext hJ hK) (Prod.ext hJJ hKK) hJ hJJ (pairLaurent a b) h ha'
    have he₀ : ringStarHom (RingHom.fst A B) (fun _ => rfl)=LTheory.firstStar A B := by ext; rfl
    rw [he₀] at he
    change Witt.map (LTheory.firstStar A B) x=finiteIndexClass m J hJ hJJ _ _ at he
    simpa only [pairLaurent_fst] using he
  have h₂ : Witt.map (LTheory.secondStar A B) x=finiteIndexClass m K hK hKK b hb := by
    have hb' : indexAdmissible m ((RingHom.snd A B) (J,K))
        (ringLaurentMap (RingHom.snd A B) sndBound (pairLaurent a b)) := by
      change indexAdmissible m K _
      simpa only [pairLaurent_snd] using hb
    have he := finiteIndexClass_map (RingHom.snd A B) (fun _ => rfl) sndBound (fun _ _ => rfl)
      m (J,K) (Prod.ext hJ hK) (Prod.ext hJJ hKK) hK hKK (pairLaurent a b) h hb'
    have he₀ : ringStarHom (RingHom.snd A B) (fun _ => rfl)=LTheory.secondStar A B := by ext; rfl
    rw [he₀] at he
    change Witt.map (LTheory.secondStar A B) x=finiteIndexClass m K hK hKK _ _ at he
    simpa only [pairLaurent_snd] using he
  have he := (LTheory.witt_map_first_add_second x).symm
  rw [h₁,h₂] at he
  exact he

end Novikov.BottIndex
