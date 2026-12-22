module

public import Novikov.SmoothCobordism.Trajectory
public import Novikov.SmoothCobordism.Whitney.Defs
import Novikov.SmoothCobordism.Cancel.Straighten
import Novikov.SmoothCobordism.Cancel.Product
import Novikov.SmoothCobordism.Rearrange.Orbits
import Novikov.SmoothCobordism.Flow

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism

universe u

namespace RelativeCobordism

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}

namespace MorseFunction

namespace GradientLikeField

variable {f : c.MorseFunction}

theorem range_mfderiv_le {E H M E' H' N E'' H'' V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
    [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
    {J : ModelWithCorners ℝ E'' H''} [TopologicalSpace V] [ChartedSpace H'' V] [IsManifold J ∞ V]
    {i : M → V} {j : N → V} (hi : ContMDiff I J ∞ i) (hj : Manifold.IsSmoothEmbedding I' J ∞ j)
    (h : range i ⊆ range j) {y : M} {z : N} (hyz : i y = j z) :
    LinearMap.range (show E →L[ℝ] E'' from mfderiv I J i y).toLinearMap ≤
      LinearMap.range (show E' →L[ℝ] E'' from mfderiv I' J j z).toLinearMap := by
  choose φ hφ using fun y => h (mem_range_self y)
  have hc : j ∘ φ = i := funext hφ
  have hs : ContMDiff I I' ∞ φ :=
    UnitField.contMDiff_of_comp_isSmoothEmbedding hj (by rw [hc]; exact hi)
  have hz : φ y = z := hj.isEmbedding.injective ((hφ y).trans hyz)
  have hd := mfderiv_comp y ((hj.contMDiff (φ y)).mdifferentiableAt (by simp))
    ((hs y).mdifferentiableAt (by simp))
  rw [hc, hz] at hd
  rintro _ ⟨w, rfl⟩
  exact ⟨(show E →L[ℝ] E' from mfderiv I I' φ y) w, (DFunLike.congr_fun hd w).symm⟩

theorem notMem_side_of_mem_trajectory (ξ : f.GradientLikeField) {p q x : c.total}
    (hp : p ∈ f.criticalPoints) (hq : q ∈ f.criticalPoints) (hx : x ∈ ξ.trajectory p q) :
    x ∉ range c.side := by
  have hint : ∀ r ∈ f.criticalPoints, r ∉ range c.side := by
    intro r hr h
    refine (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).mp
      (f.isInteriorPoint_of_isCriticalPoint r hr) ?_
    change r ∈ (cobordismModel (k + 1)).boundary c.total
    rw [c.boundary_total]
    exact Or.inl (Or.inr h)
  rcases hx with rfl | rfl | ⟨hx₁, hx₂⟩
  · exact hint _ hp
  · exact hint _ hq
  · rintro ⟨⟨b, t⟩, rfl⟩
    have hv : f (c.side (b, t)) ∈ Ioo (0 : ℝ) 1 :=
      ⟨(Rearrange.mem_Ioo_of_mem_criticalPoints hp).1.trans_le
          (Cancel.le_value_of_mem_rightHandSet ξ hx₁),
        (Cancel.value_le_of_mem_leftHandSet ξ hx₂).trans_lt
          (Rearrange.mem_Ioo_of_mem_criticalPoints hq).2⟩
    have hl := (Rearrange.mem_leftHandSet_iff ξ hv hq).mp hx₂
    have hcl : IsClosed (range c.side) :=
      (isCompact_range c.side_isSmoothEmbedding.contMDiff.continuous).isClosed
    exact hint q hq (hcl.mem_of_tendsto hl
      (Eventually.of_forall fun s => Rearrange.flow_side ξ b t s))

theorem exists_cancel (ξ : f.GradientLikeField) {p q : c.total} {l : ℕ}
    (hp : p ∈ ξ.criticalOfIndex l) (hq : q ∈ ξ.criticalOfIndex (l + 1)) {a b₀ b₁ : ℝ}
    (L : f.Level a) (hb₀ : 0 < b₀) (hpa : b₀ < f p ∧ f p < a) (hqa : a < f q ∧ f q < b₁)
    (hb₁ : b₁ < 1) (honly : ∀ r ∈ f.criticalPoints, f r ∈ Icc b₀ b₁ → r = p ∨ r = q)
    (S : HandleSphere (k + 2 - l) → L.manifold) (T : HandleSphere (l + 1) → L.manifold)
    (hS : Manifold.IsSmoothEmbedding (𝓡 (k + 2 - l - 1)) (manifoldModel (k + 1)) ∞ S)
    (hT : Manifold.IsSmoothEmbedding (𝓡 (l + 1 - 1)) (manifoldModel (k + 1)) ∞ T)
    (hSr : range S = L.incl ⁻¹' ξ.rightHandSet p)
    (hTr : range T = L.incl ⁻¹' ξ.leftHandSet q) (hone : ∃! y, T y ∈ range S)
    (htransverse : Whitney.IsTransverse (EuclideanSpace ℝ (Fin (l + 1 - 1)))
      (EuclideanSpace ℝ (Fin (k + 2 - l - 1))) (manifoldModel (k + 1)) T S)
    {U : Set c.total} (hU : IsOpen U) (htraj : ξ.trajectory p q ⊆ U) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField),
      g.criticalPoints = f.criticalPoints \ {p, q} ∧
      (∀ n, η.criticalOfIndex n = ξ.criticalOfIndex n \ {p, q}) ∧
      EqOn g.toFun f.toFun (f ⁻¹' Ioo b₀ b₁)ᶜ ∧
      EqOn (fun x => (η.toFun x : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)))
        (fun x => ξ.toFun x) Uᶜ := by
  obtain ⟨hpc, hip⟩ := id hp
  obtain ⟨hqc, hiq⟩ := id hq
  have hfc : Continuous f := f.contMDiff.continuous
  have hcl : IsClosed (range c.side) :=
    (isCompact_range c.side_isSmoothEmbedding.contMDiff.continuous).isClosed
  set W : Set c.total := U ∩ f ⁻¹' Ioo b₀ b₁ ∩ (range c.side)ᶜ
  have hW : IsOpen W := (hU.inter (isOpen_Ioo.preimage hfc)).inter hcl.isOpen_compl
  have hpq : f p < f q := hpa.2.trans hqa.1
  have hWt : ξ.trajectory p q ⊆ W := by
    intro x hx
    refine ⟨⟨htraj hx, ?_⟩, notMem_side_of_mem_trajectory ξ hpc hqc hx⟩
    rcases hx with rfl | rfl | ⟨h₁, h₂⟩
    · exact ⟨hpa.1, hpq.trans hqa.2⟩
    · exact ⟨hpa.1.trans hpq, hqa.2⟩
    · exact ⟨hpa.1.trans_le (Cancel.le_value_of_mem_rightHandSet ξ h₁),
        (Cancel.value_le_of_mem_leftHandSet ξ h₂).trans_lt hqa.2⟩
  obtain ⟨y₀, hy₀, huniq⟩ := hone
  obtain ⟨ξ₁, hidx, hoff, l', m, ⟨S'⟩⟩ := Cancel.exists_straightening ξ hp hq L hb₀ hpa hqa hb₁
    honly ⟨T y₀, by
      rw [← hSr, ← hTr]
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hy₀, mem_range_self y₀⟩)
      rintro _ ⟨h₁, y, rfl⟩
      rw [huniq y h₁]
      rfl⟩ (by
      intro x _ _ i j hi hj hir hjr y z hy hz
      obtain ⟨y', hy'⟩ : x ∈ range S := by
        rw [hSr, ← hir, ← hy]
        exact mem_range_self y
      obtain ⟨z', hz'⟩ : x ∈ range T := by
        rw [hTr, ← hjr, ← hz]
        exact mem_range_self z
      have h₁ := range_mfderiv_le hS.contMDiff hi (by rw [hSr, hir]) (hy'.trans hy.symm)
      have h₂ := range_mfderiv_le hT.contMDiff hj (by rw [hTr, hjr]) (hz'.trans hz.symm)
      refine top_unique fun v _ => ?_
      obtain ⟨w, hw⟩ := htransverse z' y' (hz'.trans hy'.symm) v
      rw [← hw]
      exact IsConcreteLE.le_iff.mp (sup_comm _ _).le
        (Submodule.add_mem_sup (h₂ ⟨w.1, rfl⟩) (h₁ ⟨w.2, rfl⟩))) hW hWt
      (disjoint_left.mpr fun x hx => hx.2)
  obtain ⟨g, η, hg, hη, hgf, hηf⟩ := Cancel.exists_cancel_of_straightening S' hpc hqc hb₀ hb₁
    (fun x hx => hx.1.2) (disjoint_left.mpr fun x hx => hx.2) hpq honly
  refine ⟨g, η, hg, fun n => (hη n).trans (by rw [hidx n]), hgf, fun x hx => ?_⟩
  have hx' : x ∉ W := fun h => hx h.1.1
  exact (hηf hx').trans (hoff x hx')

end GradientLikeField

end MorseFunction

end RelativeCobordism

end Novikov.SmoothCobordism
