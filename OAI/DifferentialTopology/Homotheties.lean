module

public import OAI.DifferentialTopology.MatchGerms

namespace OAI

@[expose] public section

open Set Function Filter Topology TopologicalSpace Metric Module
open scoped ContDiff
open GeometricTopology.SmoothEmbedding
set_option autoImplicit false
noncomputable section
namespace DifferentialTopology

variable {X Y E F : Type}
 [TopologicalSpace X] [SmoothRetract X] [TopologicalSpace Y] [SmoothRetract Y]
 [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
 [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

def homothety (x : E) (t : ℝ) (y : E) : E := (1-t) • x+t • y

variable {x : E} {t : ℝ} {K : Set E}
omit [FiniteDimensional ℝ E] in
lemma homothety_alt (x : E) (t : ℝ) (y : E) : homothety x t y = x+t •
    (y-x) := by simp[homothety, sub_smul, smul_sub]; abel

section
omit [FiniteDimensional ℝ E]
@[fun_prop] lemma continuous_homothety (x : E) : Continuous (fun z : ℝ×E => homothety x z.1 z.2) := by unfold homothety; fun_prop
@[simp] lemma homothety_zero (x y : E) : homothety x 0 y = x := by simp[homothety]
@[simp] lemma homothety_one (x : E) : homothety x 1 = id := by ext; simp [homothety]

lemma homothety_trans (x : E) (t s : ℝ) : homothety x t ∘ homothety x s = homothety x (t*s) := by
 ext v; rw[comp_apply]; simp [homothety_alt, smul_smul]

lemma homothety_maps (a : StarConvex ℝ x K) (m : t ∈ timeInterval) : MapsTo (homothety x t) K K :=
 fun _ i => a i (sub_nonneg.2 m.2) m.1 (sub_add_cancel ..)
end

lemma smoothAt_homothety (x : E) (t : ℝ) (y : E) : SmoothAt (fun z : ℝ×E => homothety x z.1 z.2)
    (t, y) := by unfold homothety; fun_prop
lemma diffeo_homothety (x : E) (d : t ≠ 0) : IsDiffeomorphism (homothety x t) := by
 have i : LeftInverse (homothety x t⁻¹) (homothety x t) := congr_fun (show homothety x t⁻¹ ∘ homothety x t = id by rw[homothety_trans, inv_mul_cancel₀ d, homothety_one])
 have j : LeftInverse (homothety x t) (homothety x t⁻¹) := congr_fun (show homothety x t ∘ homothety x t⁻¹ = id by rw[homothety_trans, mul_inv_cancel₀ d, homothety_one])
 refine {localDiffeoAt := fun y => (?_ : InverseGerms _ (homothety x t⁻¹) _).localDiffeoAt, bijective := ⟨i.injective, j.surjective⟩}
 exact ⟨⟨(smoothAt_homothety ..).right, (smoothAt_homothety ..).right, Filter.Eventually.of_forall i⟩,
          Filter.Eventually.of_forall j⟩

variable {f g : E → Y} {U : Set Y}
lemma EmbeddingOn.isotopic_to_shrink (a : EmbeddingOn f K) (k : IsCompact K) (q : StarConvex ℝ x K)
    (u : U ∈ 𝓝ˢ (f '' K)) (d : t ∈ Ioc 0 1) : AmbientIsotopicOn f (f ∘ homothety x t) K U ∅ := by
 have m : (1 : ℝ) ∈ Ioc (0 : ℝ) 1 := right_mem_Ioc.2 zero_lt_one
 have s := fun i (c : i ∈ Ioc (0 : ℝ) 1) => homothety_maps q ⟨c.1.le, c.2⟩
 let p : ℝ×E → Y := fun z => f (homothety x z.1 z.2)
 have r (i) (c : i ∈ Ioc (0 : ℝ) 1) : EmbeddingFamily p i K :=
   ⟨(((diffeo_homothety x c.1.ne').diffeoOn K).embeddingOn.join a (s i c)),
     fun y n => (smoothAt_homothety x i y).thenComp (a.smoothAt _ (s i c n))⟩
 have z (i) (c : i ∈ Ioc (0 : ℝ) 1) : U ∈ 𝓝ˢ ((fun y => p (i, y)) '' K) := by
    refine nhdsSet_mono ?_ u
    exact image_subset_iff.2 (fun _ n => mem_image_of_mem f (s i c n))
 have y := orbit_embeddingFamily isPreconnected_Ioc r k z m d
 simp only[p, homothety_one] at y
 exact y

omit [FiniteDimensional ℝ E] in
lemma homothety_small (k:IsCompact K) {p:E→Prop} (m:∀ᶠy in 𝓝 x,p y):
    ∀ᶠt in 𝓝 (0:ℝ),∀ᶠy in 𝓝ˢ K,p (homothety x t y):=
 k.eventually_uniform_on_nhdsSet fun y _ => (continuous_homothety x).continuousAt.eventually <|
    show ∀ᶠz in 𝓝 (homothety x 0 y),p z from by simpa [homothety_zero] using m

lemma of_germ_starConvex (k : IsCompact K) (q : StarConvex ℝ x K) (a : EmbeddingOn f K)
    (b : EmbeddingOn g K)
    (u : U ∈ 𝓝ˢ (f '' K)) (v : U ∈ 𝓝ˢ (g '' K))
    (e : AmbientIsotopicOn f g {x} U ∅) : AmbientIsotopicOn f g K U ∅ := by
 obtain ⟨h, d, w, s⟩ := e
 rw[nhdsSet_singleton] at s
 obtain ⟨t, i, j⟩ := (((homothety_small k s).filter_mono nhdsWithin_le_nhds).and
     (show ∀ᶠt:ℝ in 𝓝[>] 0,t∈Ioc 0 1 from Ioc_mem_nhdsGT zero_lt_one)).exists
 exact (a.isotopic_to_shrink k q u j).trans (AmbientIsotopicOn.trans ⟨h, d, w, i⟩ (b.isotopic_to_shrink k q v j).swap)

end DifferentialTopology

end

end

end OAI
