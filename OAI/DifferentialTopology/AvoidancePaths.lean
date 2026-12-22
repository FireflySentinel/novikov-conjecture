module

public import OAI.DifferentialTopology.MovingPoints

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]

variable {K L : Set X} {U R : Set Y} {t m n : ℕ} {f g : X → Y}

lemma avoid_position (k : IsCompact K) (l : IsCompact L)
    (c:ContinuousOn f K)(w:∀x∈L,SmoothAt g x)(q:EqOn g f (L∩K))
    (h : CountablyParametrized t R) (dx : HasDimension X n) (dy : HasDimension Y m) (v : n+t<m) :
    ∃ᶠa in compactOpenNhds K f,
       (∀ x ∈ K, SmoothAt a x) ∧ FixedFirstJet a g L ∧ ∀ x ∈ K, x ∉ L → a x ∉ R := by
 obtain ⟨A, u, p⟩ := h
 exact (generalPosition_position k l u c w q).mono fun _ z =>
    ⟨z.2.smoothAt, z.1, fun x i j => z.2.off p i j (by rw[dx, dy]; exact v)⟩

lemma exists_smooth_path_avoiding (h : CountablyParametrized t R) (dy : HasDimension Y m) (v : 1+t<m)
    (o : IsOpen U)
    {f : ℝ → Y} (c : ContinuousOn f timeInterval) (j : MapsTo f timeInterval U)
    (q : f 0 ∉ R) (r : f 1 ∉ R) :
    ∃ᶠa in compactOpenNhds timeInterval f, (∀x∈timeInterval,SmoothAt a x) ∧
         a 0 = f 0 ∧ a 1 = f 1 ∧ MapsTo a timeInterval (U\R) := by
 obtain ⟨g, c0, c1⟩ := glue_germs (f := fun _ : ℝ => f 0) (g := fun _ => f 1)
       (isCompact_singleton (x := (0 : ℝ))) (isCompact_singleton (x := 1))
         (by rintro _ ⟨rfl, m⟩; simp at m)
 simp only[nhdsSet_singleton] at c0 c1
 let K := ({0, 1} : Set ℝ)
 have b :∀ x ∈ K, SmoothAt g x := by
    rintro _ (rfl|m)
    · exact (SmoothAt.const _ _).congrOfEqOnNhd c0
    obtain rfl := mem_singleton_iff.mp m; exact (SmoothAt.const _ _).congrOfEqOnNhd c1
 have k : IsCompact timeInterval := isCompact_Icc
 have d : EqOn g f (K ∩ timeInterval) := by
   intro x m
   rcases show x = 0 ∨ x = 1 from m.1 with rfl|rfl
   exacts [c0.eq_of_nhds, c1.eq_of_nhds]
 refine ((avoid_position k (isCompact_singleton.insert _) c b d h (fun _ => (localDim_eq_finrank _).trans (finrank_self _)) dy v).and_eventually
         (compactOpenNhds_open k Subset.rfl o j)).mono ?_
 rintro a ⟨⟨p, e, z⟩, l⟩
 have u : a 0 = f 0 := (e.eqOn (.inl rfl)).trans c0.eq_of_nhds
 have w : a 1 = f 1 := (e.eqOn (.inr rfl)).trans c1.eq_of_nhds
 refine ⟨p, u, w, fun x m => ⟨l m,?_⟩⟩
 by_cases i : x ∈ K
 · rcases show x = 0 ∨ x = 1 from i with rfl|rfl
   · rwa [u]
   · rwa [w]
 exact z x m i

end DifferentialTopology

end

end

end OAI
