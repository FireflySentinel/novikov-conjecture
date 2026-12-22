module

public import Novikov.HomotopySphere.Framed.Cobordant.MainBase

@[expose] public section

noncomputable section

open Set Function Metric Topology Filter Module
open scoped Manifold ContDiff RealInnerProductSpace
open CategoryTheory AlgebraicTopology
open OAI.Topology.SingularHomology
open OAI.AlgebraicGeometry.CycleClass.Geometric

namespace Novikov.HomotopySphere

universe u


open SmoothCobordism (closedModel CompactManifold IsSmoothOpenEmbedding)

namespace CobordantStep

set_option maxHeartbeats 40000000

theorem hcls {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁)
    (F : FramedEmbedding M₀ (n + 2)) :
    haveI : NeZero (n + (n + 2)) := ⟨by omega⟩;
    let i₀ : M₀.space → c.total := (⇑c.inl);
    let i₁ : M₁.space → c.total := (⇑c.inr);
    let j₀ : M₀.space → Fin (n + (n + 2)) → ℝ := (fun x => F.cubeTube (x, 0));
    ∀ (E : Framed.CollaredEmbedding n (n + (n + 2)) i₀ i₁ j₀),
    let T : ((Fin (n + (n + 2)) → ℝ) × ℝ) ≃L[ℝ] (AmbientSpace (n + (n + 2))) := (ambientEquiv (n + (n + 2)));
    let f : c.total → (AmbientSpace (n + (n + 2))) := (fun w => T (E.embed w));
    ∀ (_ : ∀ x (s : EuclideanHalfSpace 1), s.1 0 < E.δ →
      E.embed (E.collar₀ (x, s)) = (j₀ x, s.1 0)),
    ∀ (_ : ∀ x (s : EuclideanHalfSpace 1), s.1 0 < E.δ →
      E.embed (E.collar₁ (x, s)) = (E.j₁ x, 1 - s.1 0)),
    ∀ (_ : (halfLine 0 le_rfl).1 0 < E.δ),
    ∀ (_ : ∀ x, f (i₀ x) = T (j₀ x, 0)),
    ∀ (_ : ∀ x, f (i₁ x) = T (E.j₁ x, 1)),
    ∀ (b' : M₁.space → (Fin (n + 2) → ℝ) →L[ℝ] (Fin (n + (n + 2)) → ℝ)),
    ∀ (ρ : ℝ),
    let Ψ : M₁.space × (Fin (n + 2) → ℝ) → Fin (n + (n + 2)) → ℝ := (fun p =>
    E.j₁ p.1 + b' p.1 (Framed.cubeBox (n + 2) 0 ρ p.2));
    let cc := ((isOpenEmbedding_cubeCoords (n + (n + 2))).toOpenPartialHomeomorph
    (cubeCoords (n + (n + 2))));
    let tube : M₁.space × (Fin (n + 2) → ℝ) → Fin (n + (n + 2)) → ℝ := (fun p => cc.symm (Ψ p));
    ∀ (htubee : IsOpenEmbedding tube),
    ∀ (htubeld : IsLocalDiffeomorph ((closedModel n).prod 𝓘(ℝ, Fin (n + 2) → ℝ))
      𝓘(ℝ, Fin (n + (n + 2)) → ℝ) ∞ tube),
    ∀ (hpositive : ∀ x : M₁.space, ∃ φ ∈ IsManifold.maximalAtlas (closedModel n) ∞ M₁.space,
      x ∈ φ.source ∧ IsPositiveChart M₁ φ ∧
        0 < (fderiv ℝ (tubeInChart tube φ) (Fin.append (φ x) 0)).det),
    let G : FramedEmbedding M₁ (n + 2) := (⟨tube, ⟨htubee, htubeld⟩, hpositive⟩);
    ∀ (_ : G.cubeTube = Ψ),
    ∀ (ηs : ℝ),
    ∀ (U : Set (AmbientSpace (n + (n + 2)))),
    ∀ (Γ : (AmbientSpace (n + (n + 2))) → Fin (n + 2) → ℝ),
    let W' : Set ((Fin (n + (n + 2)) → ℝ) × ℝ) := (T ⁻¹' (U ∩ thickening ηs (range f)));
    ∀ (_ : IsOpen W'),
    let G' : (Fin (n + (n + 2)) → ℝ) × ℝ → Fin (n + 2) → ℝ := (fun p => Γ (T p));
    ∀ (_ : ContinuousOn G' W'),
    ∀ (_ : ∀ w, f w ∈ U ∩ thickening ηs (range f)),
    ∀ (_ : ∀ w, Γ (f w) = 0),
    ∀ (_ : ∀ p ∈ W', p.2 ∈ Icc (0 : ℝ) 1 → G' p = 0 → ∃ w, T p = f w),
    ∀ (_ : ∀ (p : (Fin (n + (n + 2)) → ℝ) × ℝ) (w : c.total), T p = f w →
      p = E.embed w),
    ∀ (_ : ∀ y : Fin (n + (n + 2)) → ℝ, (y, (0 : ℝ)) ∈ W' →
      G' (y, 0) = F.datum.map y ∧ y ∈ F.datum.dom),
    ∀ (_ : ∀ y : Fin (n + (n + 2)) → ℝ, (y, (1 : ℝ)) ∈ W' →
      G' (y, 1) = G.datum.map y ∧ y ∈ G.datum.dom),
    F.datum.cls = G.datum.cls := by
  have : NeZero (n + (n + 2)) := ⟨by omega⟩
  intro i₀ i₁ j₀ E T f hcoll₀ hcoll₁ hz₀ hf₀ hf₁ b' ρ _ _ _ _ _ _ G hGcube ηs U Γ W' hW'o G' hG'c
    hfmem hΓf hZmem hsnd honly₀ honly₁
  refine Framed.Datum.cls_eq_of_family F.datum G.datum W' hW'o G' hG'c ?_ ?_ ?_ ?_
    (fun y _ hy => (honly₀ y hy).1) (fun y _ hy => (honly₁ y hy).1)
  · have h : {p | p ∈ W' ∧ p.2 ∈ Icc (0 : ℝ) 1 ∧ G' p = 0} = range E.embed := by
      ext p
      constructor
      · rintro ⟨hp, hpt, h0⟩
        obtain ⟨w, hw⟩ := hZmem p hp hpt h0
        exact ⟨w, (hsnd p w hw).symm⟩
      · rintro ⟨w, rfl⟩
        exact ⟨hfmem w, E.snd_mem w, hΓf w⟩
    rw [h]
    exact isCompact_range E.contMDiff_embed.continuous
  · intro p hp hpt h0
    obtain ⟨w, hw⟩ := hZmem p hp hpt h0
    rw [hsnd p w hw]
    exact E.mem_cube w
  · intro y
    constructor
    · rintro ⟨hp, h0⟩
      obtain ⟨w, hw⟩ := hZmem (y, 0) hp (left_mem_Icc.2 zero_le_one) h0
      have h1 := hsnd _ w hw
      obtain ⟨x, hx⟩ := E.mem_range_of_snd_eq_zero w (congrArg Prod.snd h1).symm
      rw [F.datum_zeros]
      refine ⟨x, ?_⟩
      rw [← hx, ← E.collar₀_zero x, hcoll₀ x _ hz₀] at h1
      exact (Prod.mk.inj h1).1.symm
    · intro hy
      rw [F.datum_zeros] at hy
      obtain ⟨x, rfl⟩ := hy
      have h1 : T (j₀ x, 0) = f (i₀ x) := (hf₀ x).symm
      refine ⟨?_, ?_⟩
      · change T (j₀ x, 0) ∈ U ∩ thickening ηs (range f)
        rw [h1]
        exact hfmem _
      · change Γ (T (j₀ x, 0)) = 0
        rw [h1]
        exact hΓf _
  · intro y
    have hz1 : G.datum.zeros = range E.j₁ := by
      rw [G.datum_zeros]
      refine congrArg range (funext fun x => ?_)
      rw [hGcube]
      change E.j₁ x + b' x (Framed.cubeBox (n + 2) 0 ρ 0) = E.j₁ x
      rw [Framed.cubeBox_zero, map_zero, add_zero]
    rw [hz1]
    constructor
    · rintro ⟨hp, h0⟩
      obtain ⟨w, hw⟩ := hZmem (y, 1) hp (right_mem_Icc.2 zero_le_one) h0
      have h1 := hsnd _ w hw
      obtain ⟨x, hx⟩ := E.mem_range_of_snd_eq_one w (congrArg Prod.snd h1).symm
      refine ⟨x, ?_⟩
      rw [← hx, ← E.collar₁_zero x, hcoll₁ x _ hz₀] at h1
      exact (Prod.mk.inj h1).1.symm
    · rintro ⟨x, rfl⟩
      have h1 : T (E.j₁ x, 1) = f (i₁ x) := (hf₁ x).symm
      refine ⟨?_, ?_⟩
      · change T (E.j₁ x, 1) ∈ U ∩ thickening ηs (range f)
        rw [h1]
        exact hfmem _
      · change Γ (T (E.j₁ x, 1)) = 0
        rw [h1]
        exact hΓf _

end CobordantStep

end Novikov.HomotopySphere
