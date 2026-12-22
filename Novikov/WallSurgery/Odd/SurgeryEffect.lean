module

public import Novikov.WallSurgery.Odd.SphereSurgery
public import Novikov.WallSurgery.Odd.Obstruction
public import Novikov.WallSurgery.Odd.SwapPlanes
public import Novikov.WallSurgery.Odd.SurgeryTubeSystem
public import Novikov.WallSurgery.Odd.DualTubes
public import Novikov.WallSurgery.Normal.CanSurger
public import Novikov.WallSurgery.Normal.BelowMiddle.Trace

@[expose] public section

noncomputable section

open Set Function Topology Matrix MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel IsPoincarePair)
open Novikov.SmoothCobordism (CompactManifold closedModel RelativeCobordism SurgeryTube Surgery)

universe u

section SurgeryEffect

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y]
  [T2Space Y] [CWComplex (univ : Set Y)] [RelCWComplex.Finite (univ : Set Y)]
  {A : RelCWComplex.Subcomplex (univ : Set Y)} {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y}

local notation "w" => (1 : Multiplicative (Fin d → ℤ) →* ℤˣ)

theorem span_range_units_zsmul {R M ι : Type*} [Ring R] [AddCommGroup M] [Module R M]
    (c : ι → ℤˣ) (u v : ι → M) (h : ∀ i, v i = (c i : ℤ) • u i) :
    Submodule.span R (range u) = Submodule.span R (range v) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨i, rfl⟩
    have e : u i = (c i : ℤ) • v i := by
      rw [h, smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]
    rw [e]
    exact zsmul_mem (Submodule.subset_span (mem_range_self i)) _
  · rintro _ ⟨i, rfl⟩
    rw [h]
    exact zsmul_mem (Submodule.subset_span (mem_range_self i)) _

theorem IsMiddleSurgery.exists_dual_tubes (hk : 2 ≤ k)
    (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    {P Q : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z} (h : IsMiddleSurgery P Q) :
    ∃ (r : ℕ) (f : Fin (r + 1) → FramedTube U P.map k) (hf : P.IsTubeSystem f)
      (g : Fin (r + 1) → FramedTube U Q.map k) (hg : Q.IsTubeSystem g),
      surgeryKernel w U P.map k =
          Submodule.span (OrientedGroupRing w)ᵐᵒᵖ (range (coreClass f)) ∧
        surgeryKernel w U Q.map k =
          Submodule.span (OrientedGroupRing w)ᵐᵒᵖ (range (coreClass g)) ∧
        hg.relations = hf.relations.comap (swapPlanes k w {0}) := by
  obtain ⟨hP, -, T, s, B, c, τ, ⟨G⟩⟩ := h
  have hcont : Continuous τ.coreDisc := τ.continuous_coreDisc
  let β : SphereDatum P.map (k + 1) :=
    { sphere := ⟨fun a => T.toFun (a, 0), T.isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
        (continuous_id.prodMk continuous_const)⟩
      disc := G.map.comp ⟨τ.coreDisc, hcont⟩
      disc_sphere := fun a => by
        have hn : ‖(sphereToBall a).1‖ = 1 := mem_sphere_zero_iff_norm.1 a.2
        have h : ¬‖(sphereToBall a).1‖ ≤ 1 / 2 := by
          rw [hn]
          norm_num
        have ht : (5 / 6 * (2 - 2 * ‖(sphereToBall a).1‖) : ℝ) = 0 := by
          rw [hn]
          norm_num
        have hz : (‖(sphereToBall a).1‖⁻¹ • (sphereToBall a).1) = a.1 := by
          rw [hn, inv_one, one_smul]
          rfl
        have key : τ.coreDisc (sphereToBall a) = c.lower (T.toFun (a, 0)) := by
          rw [SurgeryTrace.coreDisc, dite_eq_right h,
            τ.lower_eq (T.toFun (a, 0)) (τ.mem_complement _ 0 (by simp))]
          exact congrArg τ.handle.old (Subtype.ext (Prod.ext
            (congrArg (fun s => T.toFun (s, 0)) (Subtype.ext hz)) (Subtype.ext ht)))
        change G.map (τ.coreDisc (sphereToBall a)) = P.map (T.toFun (a, 0))
        rw [key, G.map_lower] }
  have hT : InImmersionClass P.framing β T.toFun :=
    inImmersionClass_of_canSurger P.toNormalMap β T
      ⟨Q.toNormalMap, B, s, c, τ, G, β,
        ⟨β.sphere.comp ContinuousMap.snd, β.disc.comp ContinuousMap.snd, fun _ => rfl,
          fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ z => β.disc_sphere z⟩,
        fun _ => rfl, fun _ => rfl⟩
  have := finite_surgeryKernel_odd P
  obtain ⟨r, f, hf, hfs, a, ha, R, h0⟩ :=
    exists_tubeSystem_surgeryTube hk P hP T β (fun _ => rfl) hT
  obtain ⟨g, hg, hgs, δ, hrel⟩ := exists_dual_tubeSystem hk hX τ G f hf hfs ha R h0
  obtain ⟨f', hf', hc', hr'⟩ := exists_reverse_tubes (by omega : 1 ≤ k)
    (Pi.mulSingle 0 δ : Fin (r + 1) → ℤˣ) f hf
  refine ⟨r, f', hf', g, hg, ?_, hgs, Submodule.ext fun x => ?_⟩
  · exact hfs.trans (span_range_units_zsmul _ _ _ hc')
  · have e : swapPlanes k w {0} x =
        Sum.elim (fun i => if i = 0 then x (.inr i) else x (.inl i))
          (fun i => if i = 0 then (((sign k : ℤ)) : OrientedGroupRing w) * x (.inl i)
            else x (.inr i)) := by
      funext t
      rcases t with i | i <;> exact if_congr mem_singleton_iff rfl rfl
    rw [hrel, Submodule.mem_comap, hr', e]

theorem IsMiddleSurgery.exists_common_invariant (hk : 2 ≤ k)
    (hX : IsPoincarePair w U (A : Set Y) (2 * k) z)
    {P Q : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z} (h : IsMiddleSurgery P Q) :
    ∃ θ, P.HasInvariant θ ∧ Q.HasInvariant θ := by
  obtain ⟨r, f, hf, g, hg, hfs, hgs, hfg⟩ := h.exists_dual_tubes hk hX
  have hP := h.1
  have hQ := h.2.1
  obtain ⟨θ, s, f', hf', hc, hθ⟩ := exists_hasStableClass hk hX hP (coreClass f) hfs
  obtain ⟨f₁, hf₁, hc₁, hr₁⟩ := exists_adjoin_trivial hk P hP f hf s
  obtain ⟨g₁, hg₁, hd₁, hs₁⟩ := exists_adjoin_trivial hk Q hQ g hg s
  have hθ₁ : IsClassOf k hf₁.relations θ :=
    isClassOf_of_coreClass_eq hk hX P hP f' f₁ hf' hf₁ (hc.trans hc₁.symm) hθ
  have hθ₂ : IsClassOf k hg₁.relations θ := by
    classical
    rw [hs₁, hfg, adjoinPlanes_comap_swapPlanes]
    rw [hr₁] at hθ₁
    exact hθ₁.comap_swapPlanes _
  have span : ∀ {R : DegreeOneNormalMap.{u} w U (A : Set Y) ξ k z}
      {v : Fin (r + 1) → Homology ℤ (Cover U R.map) k},
      surgeryKernel w U R.map k = Submodule.span (OrientedGroupRing w)ᵐᵒᵖ (range v) →
        surgeryKernel w U R.map k =
          Submodule.span (OrientedGroupRing w)ᵐᵒᵖ (range (Sum.elim v (0 : Fin s → _))) := by
    intro R v hv
    rw [Set.Sum.elim_range, Submodule.span_union, ← hv]
    refine (sup_eq_left.2 (Submodule.span_le.2 ?_)).symm
    rintro _ ⟨i, rfl⟩
    exact zero_mem _
  exact ⟨θ, HasClass.hasInvariant hP (span hfs) ⟨f₁, hf₁, hc₁, hθ₁⟩,
    HasClass.hasInvariant hQ (span hgs) ⟨g₁, hg₁, hd₁, hθ₂⟩⟩

end SurgeryEffect

end Novikov.WallSurgery.Odd
