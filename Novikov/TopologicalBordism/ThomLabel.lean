module

public import Novikov.TopologicalBordism.Thom.Suspension
public import Novikov.TopologicalBordism.ThomSpace

@[expose] public section

noncomputable section

open Set Topology Function

namespace Novikov

open MicrobundleThomSpace

variable {B E H : Type*} [TopologicalSpace B] [TopologicalSpace E] [TopologicalSpace H] [Zero H]
  (ξ : TopologicalMicrobundle B E H) {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

def thomLabelValue (f : C(Y, X)) :
    MicrobundleThomSpace (ξ.prodSpace Y) → MicrobundleThomSpace (ξ.prodSpace X) :=
  Option.map fun q => (q.1, f q.2)

theorem continuous_thomLabelValue (f : C(Y, X)) (hf : IsClosed {p : X × Y | p.1 = f p.2}) :
    Continuous (thomLabelValue ξ f) := by
  refine continuous_def.mpr fun U hU => ?_
  have hφ : Continuous fun q : E × Y => (q.1, f q.2) :=
    continuous_fst.prodMk (f.continuous.comp continuous_snd)
  refine ⟨hU.1.preimage hφ, fun h => ?_⟩
  change infinity (ξ.prodSpace X) ∈ U at h
  let D : Set (E × X) := (of (ξ.prodSpace X) ⁻¹' U)ᶜ
  have hD : IsProperMap (D.domRestrict (ξ.prodSpace X).projection) := hU.2 h
  change ProperOver (ξ.prodSpace Y) ((fun q : E × Y => (q.1, f q.2)) ⁻¹' D)
  let D' : Set (E × Y) := (fun q : E × Y => (q.1, f q.2)) ⁻¹' D
  let Z : Set (D × Y) := {z | z.1.1.2 = f z.2}
  have hZ : IsClosed Z :=
    hf.preimage (((continuous_snd.comp continuous_subtype_val).comp continuous_fst).prodMk
      continuous_snd)
  have hj : IsProperMap fun z : Z => (D.domRestrict (ξ.prodSpace X).projection z.1.1, z.1.2) :=
    (hD.prodMap isProperMap_id).comp hZ.isClosedEmbedding_subtypeVal.isProperMap
  let e : D' → Z := fun q => ⟨(⟨(q.1.1, f q.1.2), q.2⟩, q.1.2), rfl⟩
  have he : IsProperMap e := by
    let ei : Z → D' := fun z => ⟨(z.1.1.1.1, z.1.2), by
      have h1 : (z.1.1.1.1, f z.1.2) = z.1.1.1 := Prod.ext rfl z.2.symm
      change (z.1.1.1.1, f z.1.2) ∈ D
      rw [h1]
      exact z.1.1.2⟩
    have h : D' ≃ₜ Z :=
      { toFun := e
        invFun := ei
        left_inv := fun _ => rfl
        right_inv := fun z => Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl z.2.symm)) rfl)
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk
            (hφ.comp continuous_subtype_val) _) (continuous_snd.comp continuous_subtype_val)) _
        continuous_invFun := by
          refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
          · exact continuous_fst.comp (continuous_subtype_val.comp
              (continuous_fst.comp continuous_subtype_val))
          · exact continuous_snd.comp continuous_subtype_val }
    let h' : D' ≃ₜ Z :=
      { toFun := e
        invFun := ei
        left_inv := fun _ => rfl
        right_inv := fun z => Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl z.2.symm)) rfl)
        continuous_toFun := by
          refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk
            (hφ.comp continuous_subtype_val) _) (continuous_snd.comp continuous_subtype_val)) _
        continuous_invFun := by
          refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
          · exact continuous_fst.comp (continuous_subtype_val.comp
              (continuous_fst.comp continuous_subtype_val))
          · exact continuous_snd.comp continuous_subtype_val }
    exact h'.isProperMap
  let m : B × Y → (B × X) × Y := fun p => ((p.1, f p.2), p.2)
  have hm : Continuous m :=
    (continuous_fst.prodMk (f.continuous.comp continuous_snd)).prodMk continuous_snd
  have hmi : Injective m := fun a b h =>
    Prod.ext (congrArg (fun z => z.1.1) h) (congrArg (fun z => z.2) h)
  have hcomp : m ∘ D'.domRestrict (ξ.prodSpace Y).projection =
      (fun z : Z => (D.domRestrict (ξ.prodSpace X).projection z.1.1, z.1.2)) ∘ e := rfl
  exact isProperMap_of_comp_of_inj (continuous_restrict_projection (ξ.prodSpace Y) D') hm
    (hcomp ▸ hj.comp he) hmi

def thomLabelMap (f : C(Y, X)) (hf : IsClosed {p : X × Y | p.1 = f p.2}) :
    C(MicrobundleThomSpace (ξ.prodSpace Y), MicrobundleThomSpace (ξ.prodSpace X)) :=
  ⟨thomLabelValue ξ f, continuous_thomLabelValue ξ f hf⟩

theorem isClosed_graph_of_t2 [T2Space X] (f : C(Y, X)) : IsClosed {p : X × Y | p.1 = f p.2} :=
  isClosed_eq continuous_fst (f.continuous.comp continuous_snd)

end Novikov
