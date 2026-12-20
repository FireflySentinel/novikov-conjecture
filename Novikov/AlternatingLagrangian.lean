module

public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.Preorder.Finite

@[expose] public section

noncomputable section

open LinearMap Module
open scoped Classical

namespace Novikov

universe u

variable {V : Type u} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

theorem alternating_lagrangian_exists (B : LinearMap.BilinForm ℚ V) (hB : B.IsAlt) :
    ∃ L : Submodule ℚ V, B.orthogonal L=L := by
  let S : Set (Submodule ℚ V) := {L | L≤B.orthogonal L}
  have hf : Set.Finite ((fun L : Submodule ℚ V => finrank ℚ L) '' S) := by
    apply (Set.finite_le_nat (finrank ℚ V)).subset
    rintro _ ⟨L,_,rfl⟩
    exact Submodule.finrank_le L
  have hs : S.Nonempty := ⟨⊥,by change (⊥ : Submodule ℚ V) ≤ B.orthogonal ⊥; exact bot_le⟩
  obtain ⟨L,hL,hmax⟩ := Set.Finite.exists_maximalFor' (fun L : Submodule ℚ V => finrank ℚ L) S hf hs
  refine ⟨L,le_antisymm ?_ hL⟩
  intro y hy
  by_contra hy'
  let L' := L ⊔ ℚ ∙ y
  have hLL' : L ≤ L' := le_sup_left
  have hyL' : y∈L' := Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)
  have hL' : L'∈S := by
    change L'≤B.orthogonal L'
    intro b hb
    apply LinearMap.BilinForm.mem_orthogonal_iff.mpr
    intro a ha
    obtain ⟨a₀,ha₀,a₁,ha₁,rfl⟩ := Submodule.mem_sup.mp ha
    obtain ⟨b₀,hb₀,b₁,hb₁,rfl⟩ := Submodule.mem_sup.mp hb
    obtain ⟨r,rfl⟩ := Submodule.mem_span_singleton.mp ha₁
    obtain ⟨s,rfl⟩ := Submodule.mem_span_singleton.mp hb₁
    have h₀ : B a₀ b₀=0 := LinearMap.BilinForm.mem_orthogonal_iff.mp (hL hb₀) a₀ ha₀
    have h₁ : B a₀ y=0 := LinearMap.BilinForm.mem_orthogonal_iff.mp hy a₀ ha₀
    have h₂ : B y b₀=0 := (hB.eq_iff).mpr (LinearMap.BilinForm.mem_orthogonal_iff.mp hy b₀ hb₀)
    simp [map_add,map_smul,h₀,h₁,h₂,hB.self_eq_zero]
  have hfin : finrank ℚ L' ≤ finrank ℚ L := hmax hL' (Submodule.finrank_mono hLL')
  have he : L=L' := Submodule.eq_of_le_of_finrank_le hLL' hfin
  exact hy' (he.symm ▸ hyL')

end Novikov
