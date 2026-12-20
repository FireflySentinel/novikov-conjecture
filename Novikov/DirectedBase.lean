module

public import Mathlib.Algebra.Colimit.Module

@[expose] public section

noncomputable section

namespace Novikov

section DirectedBase

variable {I U V : Type*} [Preorder I] [DecidableEq I] [Nonempty I] [IsDirectedOrder I]
  [AddCommGroup U] [AddCommGroup V] (F : I → Type*) [∀ i, AddCommGroup (F i)]
  (t : ∀ i j, i ≤ j → F i →+ F j) [DirectedSystem F (fun i j h => t i j h)]

theorem directedBase_bijective (i₀ : I) (g : ∀ i, i₀ ≤ i → U →+ F i)
    (hg : ∀ i h, Function.Bijective (g i h))
    (htrans : ∀ i h, (t i₀ i h).comp (g i₀ le_rfl) = g i h)
    (e : AddCommGroup.DirectLimit F t ≃+ V) (f : U →+ V)
    (hf : ∀ i h a, e (AddCommGroup.DirectLimit.of F t i (g i h a)) = f a) : Function.Bijective f := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    have hz : AddCommGroup.DirectLimit.of F t i₀ (g i₀ le_rfl a) = 0 := by
      apply e.injective
      rw [hf, ha, map_zero]
    obtain ⟨i,hi,hz'⟩ := AddCommGroup.DirectLimit.of.zero_exact i₀ (g i₀ le_rfl a) hz
    have hx := DFunLike.congr_fun (htrans i hi) a
    change t i₀ i hi (g i₀ le_rfl a) = g i hi a at hx
    exact (hg i hi).injective (hx.symm.trans (hz'.trans (map_zero _).symm))
  · intro b
    obtain ⟨v,hv⟩ := e.surjective b
    induction v using AddCommGroup.DirectLimit.induction_on with
    | ih i x =>
      obtain ⟨j,hij,h0j⟩ := exists_ge_ge i i₀
      obtain ⟨a,ha⟩ := (hg j h0j).surjective (t i j hij x)
      refine ⟨a, ?_⟩
      rw [← hf j h0j a, ha, AddCommGroup.DirectLimit.of_f]
      exact hv

end DirectedBase

end Novikov
