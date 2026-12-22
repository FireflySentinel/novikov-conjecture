module

public import Novikov.WallSurgery.Tori.InteriorPasteSpace
public import Novikov.WallSurgery.Tori.InteriorPasteGlue

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Bundle
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.SmoothCobordism (CompactManifold closedModel cobordismModel SurgeryTube
  Surgery RelativeCobordism)
open _root_.Novikov.WallSurgery.Normal

universe u v

theorem exists_pasteMap {X : Type v} [TopologicalSpace X] {N q r : ℕ}
    {V V' W V₁ : CompactManifold.{u} (manifoldModel (N + 1))}
    {B : CompactManifold.{u} (closedModel N)} {T : SurgeryTube V q r} {s : Surgery T V'}
    {c : RelativeCobordism V V' B} {τ : SurgeryTrace T s c} {ι : V → W} {TR : SurgeryTube W q r}
    {sR : Surgery TR V₁} (tp : TracePaste τ ι sR) (hι : Injective ι)
    (hTR : ∀ p, TR.toFun p = ι (T.toFun p)) (F : C(c.total, X)) (Pm : V → X) (Rm : C(W, X))
    (fold : C(X, X)) (map_incl : ∀ w, Rm (ι w) = fold (Pm w))
    (mapFar : ∀ a : τ.tube.complement, a.1.1 ∉ range T.toFun → F (τ.handle.old a) = Pm a.1.1) :
    ∃ ψ : C(tp.total.total, X), (∀ w ∈ tp.good, ψ (tp.map w) = fold (F w)) ∧
      ∀ b : tp.trace.tube.complement, b.1.1 ∉ range TR.toFun →
        ψ (tp.trace.handle.old b) = Rm b.1.1 := by
  classical
  have rangeTR : range TR.toFun = ι '' range T.toFun := by
    rw [← range_comp]
    exact congrArg range (funext hTR)
  have TRopen : IsOpen (range TR.toFun) := TR.isSmoothOpenEmbedding.isOpenEmbedding.isOpen_range
  have so' := tp.trace.handle.old_isSmoothOpenEmbedding
  have memR : ∀ (a : W), a ∉ range TR.toFun → ∀ t : unitInterval,
      (show (cylinder W).carrier from (a, t)) ∈ tp.trace.tube.complement := by
    rintro a ha t ⟨p, hp⟩
    have h : tp.trace.tube.toFun (p, SmoothCobordism.halfSpaceOrigin (r + 1 + 1)) = (a, t) := hp
    rw [tp.trace.tube_apply] at h
    exact ha ⟨_, (Prod.ext_iff.1 h).1⟩
  set C₁ : Set tp.total.total := tp.map '' tp.core with hC₁
  set far₂ : Set (W.carrier × unitInterval) := {b | b.1 ∉ range TR.toFun} with hfar₂
  have far₂c : IsCompact far₂ := (TRopen.isClosed_compl.preimage continuous_fst).isCompact
  set o₂ : far₂ → tp.total.total := fun b => tp.trace.handle.old ⟨b.1, memR _ b.2 _⟩ with ho₂
  have o₂c : Continuous o₂ := so'.isOpenEmbedding.continuous.comp
    (Continuous.subtype_mk continuous_subtype_val _)
  have C₁c : IsClosed C₁ := (tp.isCompact_core.image tp.continuous_map).isClosed
  have : CompactSpace far₂ := isCompact_iff_compactSpace.1 far₂c
  have C₂c : IsClosed (range o₂) := (isCompact_range o₂c).isClosed
  have cover : C₁ ∪ range o₂ = univ := by
    refine eq_univ_of_forall fun z => ?_
    rcases tp.cover z with h | ⟨b, hb, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨⟨b.1, hb⟩, rfl⟩
  have inC₂ : ∀ z ∉ C₁, ∃ b : far₂, o₂ b = z := fun z hz =>
    ((cover ▸ mem_univ z : z ∈ C₁ ∪ range o₂)).resolve_left hz
  set ψf : tp.total.total → X := fun z => if h : z ∈ C₁ then
      fold (F (show ∃ w ∈ tp.core, tp.map w = z from h).choose)
    else Rm (inC₂ z h).choose.1.1 with hψf
  have M1 : ∀ w ∈ tp.core, ψf (tp.map w) = fold (F w) := by
    intro w hw
    have h : tp.map w ∈ C₁ := mem_image_of_mem _ hw
    have e : (show ∃ w' ∈ tp.core, tp.map w' = tp.map w from h).choose = w :=
      tp.injective_map (show ∃ w' ∈ tp.core, tp.map w' = tp.map w from h).choose_spec.2
    simp only [hψf, dite_eq_left h, e]
  have M2 : ∀ (b : tp.trace.tube.complement), b.1.1 ∉ range TR.toFun →
      ψf (tp.trace.handle.old b) = Rm b.1.1 := by
    intro b hb
    by_cases h : tp.trace.handle.old b ∈ C₁
    · obtain ⟨w, hw, e⟩ := (show ∃ w ∈ tp.core, tp.map w = tp.trace.handle.old b from h)
      obtain ⟨a, rfl, far, j₁, -⟩ := tp.overlap b hb w e
      rw [← e, M1 _ hw, mapFar a far, ← map_incl, j₁]
    · have e : (inC₂ _ h).choose.1.1 = b.1.1 := by
        have k := so'.isOpenEmbedding.injective (inC₂ _ h).choose_spec
        exact congrArg (fun z : (cylinder W).carrier => (show W.carrier × unitInterval from z).1)
          (congrArg Subtype.val k)
      simp only [hψf, dite_eq_right h]
      exact congrArg Rm e
  have ψc : Continuous ψf := by
    refine continuous_of_isClosed_cover C₁c C₂c cover ?_ ?_
    · refine continuousOn_image_of_isCompact tp.isCompact_core tp.continuous_map ?_
      exact (fold.continuous.comp F.continuous).continuousOn.congr fun w hw => M1 w hw
    · rw [← image_univ]
      refine continuousOn_image_of_isCompact isCompact_univ o₂c (Continuous.continuousOn ?_)
      have e : ψf ∘ o₂ = fun b : far₂ => Rm b.1.1 := funext fun b => M2 _ b.2
      rw [e]
      exact Rm.continuous.comp (continuous_fst.comp continuous_subtype_val)
  refine ⟨⟨ψf, ψc⟩, fun w hw => ?_, M2⟩
  change ψf (tp.map w) = _
  by_cases hk : w ∈ tp.core
  · exact M1 w hk
  rcases tp.good_cases w hw with ⟨d, rfl⟩ | ⟨d, rfl⟩ | ⟨a, -, rfl⟩
  · exact (hk (tp.disc_core d)).elim
  · exact (hk (tp.rim_core d)).elim
  have far : a.1.1 ∉ range T.toFun := fun h => hk (tp.old_core a h)
  obtain ⟨h', k⟩ := tp.map_old a
  have nT : ι a.1.1 ∉ range TR.toFun := by
    rw [rangeTR]
    rintro ⟨y, hy, e⟩
    exact far (hι e ▸ hy)
  rw [k, M2 _ nT, mapFar a far]
  exact map_incl _

end Novikov.WallSurgery.Tori
