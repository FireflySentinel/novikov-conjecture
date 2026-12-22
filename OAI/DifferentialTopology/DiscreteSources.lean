module

public import OAI.DifferentialTopology.LocalDiffeomorphisms

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {I X Y : Type}
 [TopologicalSpace I] [SmoothRetract I] [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]

lemma exists_smoothRetract_discrete (I : Type)[TopologicalSpace I][DiscreteTopology I][Countable I] :
   Nonempty (SmoothRetract I) := by
 obtain ⟨f, h⟩ := Countable.exists_injective_nat I
 let q {a : Nonempty I} : ℝ → I := fun x => invFun f ⌊x+1/2⌋₊
 have j (i:I)(a:Nonempty I) : ∀ᶠt in 𝓝 (f i:ℝ), @q a t=i:=by
   filter_upwards[Ioo_mem_nhds (by linarith : (f i : ℝ)-1/2<f i) (by linarith : (f i : ℝ)<f i+1/2)]
      with t m
   rcases m with ⟨m, n⟩
   have e :⌊t+1/2⌋₊= f i := (Nat.floor_eq_iff (by linarith)).2 ⟨by linarith, by linarith⟩
   unfold q; rw[e, Function.leftInverse_invFun h]
 refine ⟨{Ambient := ℝ, embed := fun i => f i, retract :=@q,
          retract_embed := fun i => (j i ⟨i⟩).self_of_nhds, isEmbedding :=?_, smoothProjection :=?_}⟩
 · exact Nat.isClosedEmbedding_coe_real.isEmbedding.comp
       (IsOpenEmbedding.of_continuous_injective_isOpenMap continuous_of_discreteTopology h
          (fun _ _ => isOpen_discrete _)).isEmbedding
 · intro i; apply smoothAt_iff.mp
   exact (SmoothAt.const _ (f i : ℝ)).congrOfEqOnNhd ((j i ⟨i⟩).mono fun _ d => congrArg (fun k => (f k : ℝ)) d)

variable [DiscreteTopology I]

lemma inverseGerms_prod_discrete (i : I) (x : X) : InverseGerms (fun x => (i, x)) Prod.snd x := by
 refine ⟨⟨(SmoothAt.const ..).mk (SmoothAt.id _), SmoothAt.snd _, Filter.Eventually.of_forall fun _ => rfl⟩,?_⟩
 exact (continuousAt_fst.eventually (show ∀ᶠj in 𝓝 i,j=i by simp)).mono fun _ e=>Prod.ext e.symm rfl

@[implicit_reducible] def discreteRetract (I : Type)[TopologicalSpace I][DiscreteTopology I][Countable I] : SmoothRetract I :=
   Classical.choice (exists_smoothRetract_discrete I)

end DifferentialTopology

end

end

end OAI
