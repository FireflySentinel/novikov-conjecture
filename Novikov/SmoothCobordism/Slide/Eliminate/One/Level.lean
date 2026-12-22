module

public import Novikov.SmoothCobordism.Slide.Eliminate.One.Perturb
public import Novikov.SmoothCobordism.Slide.Eliminate.One.Hands
public import Novikov.SmoothCobordism.Slide.Eliminate.One.Interior
public import Novikov.SmoothCobordism.Slide.Separation
public import Novikov.SmoothCobordism.Slide.Interior

@[expose] public section

noncomputable section

open Set Function Filter Metric Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

open RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField Rearrange Level LevelGroup Whitney

universe u

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {f : c.MorseFunction}

theorem exists_level_family (ξ : f.GradientLikeField) {b : ℝ} (hb : b ∈ Ioo (0 : ℝ) 1)
    (hreg : ∀ r ∈ f.criticalPoints, f r ≠ b) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : finrank ℝ E < k + 2)
    (hlow : ∀ r (hr : r ∈ f.criticalPoints), f r < b → finrank ℝ E + ξ.index r hr < k + 2)
    (hhigh : ∀ r (hr : r ∈ f.criticalPoints), b < f r →
      finrank ℝ E + (k + 2 - ξ.index r hr) < k + 2)
    {K L : Set E} (hK : IsCompact K) (hL : IsCompact L) {α g : E → c.total}
    (hα : ContinuousOn α K) (hαi : ∀ x, α x ∈ (cobordismModel (k + 1)).interior c.total)
    {U : Set E} (hU : IsOpen U) (hLU : L ⊆ U)
    (hg : ContMDiffOn 𝓘(ℝ, E) (cobordismModel (k + 1)) ∞ g U)
    (hgi : ∀ x, g x ∈ (cobordismModel (k + 1)).interior c.total)
    (hgl : ∀ x ∈ L, g x ∈ levelSet f b) (hgα : EqOn g α (L ∩ K)) :
    ∃ h : E → c.total,
      (∀ x ∈ K, ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℝ, E) (cobordismModel (k + 1)) ∞ h z) ∧
      (∀ x ∈ K, h x ∈ (cobordismModel (k + 1)).interior c.total ∧ h x ∈ hitSet ξ b) ∧
      EqOn h g L := by
  classical
  set I := cobordismModel (k + 1) with hI
  set M := ManifoldInterior I c.total with hM
  have hne : Nonempty M := ⟨ManifoldInterior.mk (g 0) (hgi 0)⟩
  obtain ⟨A⟩ := nonempty_ambient ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) M
  set α' : E → M := fun x => ManifoldInterior.mk (α x) (hαi x) with hα'
  set g' : E → M := fun x => ManifoldInterior.mk (g x) (hgi x) with hg'
  have hα'c : ContinuousOn α' K := by
    rw [ManifoldInterior.isOpenEmbedding_val.isInducing.continuousOn_iff]
    exact hα
  have hg's : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ∞ g' U :=
    fun x hx => (ManifoldInterior.contMDiffAt_iff_val.2
      (hg.contMDiffAt (hU.mem_nhds hx))).contMDiffWithinAt
  set t : ℕ := k + 1 - finrank ℝ E with ht
  obtain ⟨n, d, F, W, hd, hWo, hFs, hcover⟩ := exists_hand_cover ξ b t
    (fun r hr h => by have := hlow r hr h; omega) (fun r hr h => by have := hhigh r hr h; omega)
  set r : ∀ i : Fin n, EuclideanSpace ℝ (Fin (d i)) → M := fun i v =>
    if h : F i v ∈ I.interior c.total then ManifoldInterior.mk _ h else g' 0 with hr
  set W' : ∀ i : Fin n, Set (EuclideanSpace ℝ (Fin (d i))) := fun i =>
    W i ∩ F i ⁻¹' I.interior c.total with hW'
  have hio : IsOpen (I.interior c.total) := I.isOpen_interior (M := c.total) (n := ∞) (by simp)
  have hW'o : ∀ i, IsOpen (W' i) := fun i =>
    (hFs i).continuousOn.isOpen_inter_preimage (hWo i) hio
  have hrv : ∀ i, ∀ v ∈ W' i, (r i v).val = F i v := fun i v hv => by
    have h : F i v ∈ I.interior c.total := hv.2
    simp only [hr, dite_eq_left h]
    rfl
  have hrs : ∀ i, ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (d i)))
      𝓘(ℝ, (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) ∞ (r i) (W' i) := by
    intro i v hv
    refine (ManifoldInterior.contMDiffAt_iff_val.2 ?_).contMDiffWithinAt
    refine ((hFs i).contMDiffAt ((hWo i).mem_nhds hv.1)).congr_of_eventuallyEq ?_
    filter_upwards [(hW'o i).mem_nhds hv] with w hw
    exact hrv i w hw
  have hdimM : finrank ℝ ((Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) = k + 2 := by
    rw [finrank_prod, finrank_fin_fun, finrank_euclideanSpace_fin]
  have hfg : EqOn g' α' (L ∩ K) := fun x hx =>
    ManifoldInterior.val_injective (hgα hx)
  obtain ⟨h, hsm, heq, -, havoid, -⟩ := exists_perturbation A hK hL hα'c hU hLU hg's hfg
    (ι := Fin n) (d := d) r W' hW'o hrs (t := t) hd
    (by rw [hdimM]; omega)
  have hval : ∀ x ∈ L, (h x).val = g x := fun x hx => by
    rw [heq hx]
    rfl
  refine ⟨fun x => (h x).val, fun x hx => ?_, fun x hx => ?_, hval⟩
  · filter_upwards [hsm x hx] with z hz
    exact ManifoldInterior.contMDiff_val.contMDiffAt.comp z hz
  refine ⟨ManifoldInterior.val_mem _, ?_⟩
  by_cases hxL : x ∈ L
  · change (h x).val ∈ hitSet ξ b
    rw [hval x hxL]
    exact (hitPoint_eq_self ξ hb hreg (hgl x hxL).1).1
  have hwi : (h x).val ∈ I.interior c.total := ManifoldInterior.val_mem _
  have hmiss : ¬((h x).val ∈ f.criticalPoints ∨
      (∃ r ∈ f.criticalPoints, f r < b ∧ Tendsto (fun s => flow ξ s (h x).val) atTop (𝓝 r)) ∨
      ∃ r ∈ f.criticalPoints, b < f r ∧ Tendsto (fun s => flow ξ s (h x).val) atBot (𝓝 r)) := by
    intro hbad
    obtain ⟨i, v, hv, e⟩ := hcover _ hwi hbad
    have hv' : v ∈ W' i := ⟨hv, show F i v ∈ I.interior c.total from e ▸ hwi⟩
    exact havoid x hx hxL i ⟨v, hv', ManifoldInterior.val_injective ((hrv i v hv').trans e)⟩
  have h01 := value_mem_Ioo_of_isInteriorPoint f hwi
  have hnc : (h x).val ∉ f.criticalPoints := fun hc => hmiss (Or.inl hc)
  refine mem_hitSet_of_regular (η := ξ) hb hreg h01 hnc (fun p hp hpb hm => ?_)
    fun p hp hpb hm => ?_
  · exact hmiss (Or.inr (Or.inl ⟨p, hp, hpb, (mem_leftHandSet_iff ξ h01 hp).1 hm⟩))
  · exact hmiss (Or.inr (Or.inr ⟨p, hp, hpb, (mem_rightHandSet_iff ξ h01 hp).1 hm⟩))

end Novikov.SmoothCobordism.Slide
