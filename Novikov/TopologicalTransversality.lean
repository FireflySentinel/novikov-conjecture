module

public import Novikov.Transversality.Boundary

@[expose] public section

noncomputable section

open Set Topology

namespace Novikov

theorem kirbySiebenmann_transversality (m n : ℕ) {M Y : Type} [TopologicalSpace M]
    [TopologicalSpace.MetrizableSpace M] [ChartedSpace (ManifoldHalfSpace m) M]
    [TopologicalSpace Y] {X : Set Y} (hX : IsClosed X) (ξ : NormalMicrobundle X n)
    (f : C(M, Y)) {C D U V : Set M} (hC : IsClosed C) (hD : IsClosed D) (hV : IsOpen V)
    (hCU : C ⊆ U) (hDV : D ⊆ V) (ν₀ : NormalMicrobundle (U ∩ f ⁻¹' X) n)
    (h₀ : IsMicrobundleTransverse m f ξ U ν₀) (hmn : n + 5 ≤ m)
    (hboundary : manifoldBoundary m M ⊆ C) :
    ∃ (g : C(M, Y)) (F : f.Homotopy g), IsTransversalityHomotopy m F ξ C D U V ν₀ :=
  Transversality.step_five_of_boundary_subset (Transversality.step_one hmn) hX ξ f hC hD hV hCU
    hDV ν₀ h₀ hboundary

end Novikov
