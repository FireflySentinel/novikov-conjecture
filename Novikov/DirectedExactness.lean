module

public import Mathlib.Algebra.Colimit.Module
public import Mathlib.Algebra.Exact.Basic

@[expose] public section

noncomputable section

open scoped Classical

namespace Novikov

universe u v w x

variable {ι : Type u} [Preorder ι] [IsDirectedOrder ι]
variable {A : ι → Type v} {B : ι → Type w} {C : ι → Type x}
variable [∀ i, AddCommGroup (A i)] [∀ i, Module ℚ (A i)]
variable [∀ i, AddCommGroup (B i)] [∀ i, Module ℚ (B i)]
variable [∀ i, AddCommGroup (C i)] [∀ i, Module ℚ (C i)]

theorem directedLimit_exact
    {F : ∀ i j, i ≤ j → A i →ₗ[ℚ] A j} {G : ∀ i j, i ≤ j → B i →ₗ[ℚ] B j} {H : ∀ i j, i ≤ j → C i →ₗ[ℚ] C j}
    [DirectedSystem C (H · · ·)]
    (f : ∀ i, A i →ₗ[ℚ] B i) (g : ∀ i, B i →ₗ[ℚ] C i)
    (hf : ∀ i j h, (f j).comp (F i j h) = (G i j h).comp (f i))
    (hg : ∀ i j h, (g j).comp (G i j h) = (H i j h).comp (g i)) (hex : ∀ i, Function.Exact (f i) (g i)) :
    Function.Exact (Module.DirectLimit.map (R := ℚ) (f := F) (f' := G) f hf)
      (Module.DirectLimit.map (R := ℚ) (f := G) (f' := H) g hg) := by
  cases isEmpty_or_nonempty ι with
  | inl hi =>
    intro b
    exact ⟨fun _ => ⟨0,Subsingleton.elim _ _⟩,fun _ => Subsingleton.elim _ _⟩
  | inr hi =>
    intro b
    constructor
    · intro hb
      obtain ⟨i,b,rfl⟩ := Module.DirectLimit.exists_of (G := B) (f := G) b
      rw [Module.DirectLimit.map_apply_of,←map_zero (Module.DirectLimit.of ℚ ι C H i)] at hb
      obtain ⟨j,hij,hj⟩ := Module.DirectLimit.exists_eq_of_of_eq hb
      have hn := LinearMap.congr_fun (hg i j hij) b
      change g j (G i j hij b) = H i j hij (g i b) at hn
      rw [hj,map_zero] at hn
      obtain ⟨a,ha⟩ := (hex j _).mp hn
      refine ⟨Module.DirectLimit.of ℚ ι A F j a,?_⟩
      rw [Module.DirectLimit.map_apply_of,ha,Module.DirectLimit.of_f]
    · rintro ⟨a,rfl⟩
      obtain ⟨i,a,rfl⟩ := Module.DirectLimit.exists_of (G := A) (f := F) a
      rw [Module.DirectLimit.map_apply_of,Module.DirectLimit.map_apply_of,(hex i).apply_apply_eq_zero,map_zero]

end Novikov
