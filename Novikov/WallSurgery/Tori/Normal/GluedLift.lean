module

public import Novikov.WallSurgery.Normal.Glue

@[expose] public section

open Set Function Topology
open _root_.Novikov.WallSurgery.Normal (Glued glueInl glueInr IsPartialMatching IsOpenMatching
  isOpenEmbedding_glueInl isOpenEmbedding_glueInr glueSetoid)

namespace Novikov.WallSurgery.Tori

variable {A B Z T : Type*} {R : A → B → Prop} (h : IsPartialMatching R)

def glueLift (f : A → Z) (g : B → Z) (c : ∀ a b, R a b → f a = g b) : Glued h → Z :=
  Quotient.lift (s := glueSetoid h) (Sum.elim f g) fun p q e => by
    rcases p with a | b <;> rcases q with a' | b'
    · have e' : a = a' := e
      rw [e']
    · exact c a b' e
    · exact (c a' b e).symm
    · have e' : b = b' := e
      rw [e']

theorem glueLift_inl (f : A → Z) (g : B → Z) (c : ∀ a b, R a b → f a = g b) (a : A) :
    glueLift h f g c (glueInl h a) = f a := rfl

theorem glueLift_inr (f : A → Z) (g : B → Z) (c : ∀ a b, R a b → f a = g b) (b : B) :
    glueLift h f g c (glueInr h b) = g b := rfl

theorem glued_cases (z : Glued h) : (∃ a, glueInl h a = z) ∨ ∃ b, glueInr h b = z := by
  induction z using Quotient.inductionOn with
  | h p =>
    rcases p with a | b
    · exact Or.inl ⟨a, rfl⟩
    · exact Or.inr ⟨b, rfl⟩

theorem continuous_prod_glued [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace T]
    [TopologicalSpace Z] (ho : IsOpenMatching R) {f : T × Glued h → Z}
    (h1 : Continuous fun p : T × A => f (p.1, glueInl h p.2))
    (h2 : Continuous fun p : T × B => f (p.1, glueInr h p.2)) : Continuous f := by
  have o1 : IsOpenEmbedding (Prod.map (id : T → T) (glueInl h)) :=
    IsOpenEmbedding.id.prodMap (isOpenEmbedding_glueInl h ho)
  have o2 : IsOpenEmbedding (Prod.map (id : T → T) (glueInr h)) :=
    IsOpenEmbedding.id.prodMap (isOpenEmbedding_glueInr h ho)
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨t, z⟩ := p
  rcases glued_cases h z with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · exact (o1.continuousAt_iff (x := (t, a))).1 h1.continuousAt
  · exact (o2.continuousAt_iff (x := (t, b))).1 h2.continuousAt

end Novikov.WallSurgery.Tori
