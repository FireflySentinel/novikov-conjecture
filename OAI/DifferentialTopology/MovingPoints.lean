module

public import OAI.DifferentialTopology.GeneralPosition
public import OAI.DifferentialTopology.IsotopyExtension
public import OAI.DifferentialTopology.Homotopies

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X : Type}
 [TopologicalSpace X] [SmoothRetract X]

variable {K U : Set X}

lemma isAmbientIsotopyEnd_local (x : X) (u : U ∈ 𝓝 x) :
   ∀ᶠy in 𝓝 x, ∃e:X≃ₜX,IsAmbientIsotopyEnd e U∧ e x=y:=by
 have p : EmbeddingOn (fun _ : Fin 0 → ℝ => x) {0} :=
    ⟨fun _ _ => ⟨SmoothAt.const _ _, fun _ _ _ => Subsingleton.elim ..⟩, injOn_singleton ..⟩
 have b := extend_isotopy (f := Prod.fst) p (fun _ _ => SmoothAt.fst _) isCompact_singleton
     (U := U) (by rw [image_singleton, nhdsSet_singleton]; exact u)
 filter_upwards[b] with y t
 obtain ⟨e, h, _, r⟩ := t
 exact ⟨e, h, r.self_of_nhdsSet (mem_singleton 0)⟩

lemma isAmbientIsotopyEnd_point (c : IsPreconnected K) (u : U ∈ 𝓝ˢ K)
   {x y : X} (v : x ∈ K) (w : y ∈ K) :
   ∃e:X≃ₜX, IsAmbientIsotopyEnd e U ∧ e x=y:=by
 refine c.induction₂' (fun x y =>∃ e, IsAmbientIsotopyEnd e U ∧ e x = y) ?_ ?_ v w
 · intro p m
   exact ((isAmbientIsotopyEnd_local p (nhds_le_nhdsSet m u)).filter_mono nhdsWithin_le_nhds).mono (by
      rintro z ⟨e, v, w⟩; exact ⟨⟨e, v, w⟩, _, v.symm, e.symm_apply_eq.mpr w.symm⟩)
 rintro _ _ _ _ _ _ ⟨e, m, r⟩ ⟨d, n, l⟩
 exact ⟨_, m.trans n, (congrArg d r).trans l⟩

end DifferentialTopology

end

end

end OAI
