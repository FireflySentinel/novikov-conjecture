module

public import Novikov.SmoothCobordism.Slide.Moves
public import Novikov.SmoothCobordism.Uniqueness

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Module
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism.Slide

universe u

open Whitney RelativeCobordism RelativeCobordism.MorseFunction
  RelativeCobordism.MorseFunction.GradientLikeField

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B} {q s : ℕ} {x : c.total}

theorem Marking.exists_disjoint_of_entry_eq_zero {α β : ℕ} {f : c.MorseFunction}
    {ξ : f.GradientLikeField} (m : Marking ξ q s α β x)
    [PathConnectedSpace m.LevelInterior]
    (hinj : ∀ v, Injective (FundamentalGroup.map m.interiorInclusion v))
    (hcompl : q = 0 → ∀ v : ↥(⋃ b, range (m.beltInterior b))ᶜ,
      Injective (FundamentalGroup.map (complementInclusion (⋃ b, range (m.beltInterior b))) v))
    (i : Fin α) (hrow : ∀ b, m.entry i b = 0) :
    ∃ (F : Isotopy m.level.manifold m.level.manifold)
      (Φ : m.level.manifold ≃ₘ⟮manifoldModel (k + 1), manifoldModel (k + 1)⟯ m.level.manifold),
      F.IsSmooth (DiffStructure.ofChartedSpace (manifoldModel (k + 1)) m.level.manifold)
        (DiffStructure.ofChartedSpace (manifoldModel (k + 1)) m.level.manifold) ∧
      F.slice 0 = Homeomorph.refl m.level.manifold ∧
      F.support ⊆ (manifoldModel (k + 1)).interior m.level.manifold ∧
      F.slice 1 = Φ.toHomeomorph ∧
      ∀ b, Disjoint (range (Φ ∘ m.sphere i)) (range (m.belt b)) := by
  cases α with
  | zero => exact i.elim0
  | succ α =>
    set base := m.sphereInterior i m.spherePoint with hbase
    let δ' : ∀ b, Path (m.beltInterior b m.beltPoint) base := fun b =>
      PathConnectedSpace.somePath _ _
    let ι : C(m.LevelInterior, c.total) := m.interiorInclusion
    have hS : ∀ a, Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2)))
        𝓘(ℝ, Fin (k + 1) → ℝ) ∞ (m.sphereInterior a) := fun a =>
      ManifoldInterior.isSmoothEmbedding_mk (m.isSmoothEmbedding_sphere a) _
    have hT : ∀ b, Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3)))
        𝓘(ℝ, Fin (k + 1) → ℝ) ∞ (m.beltInterior b) := fun b =>
      ManifoldInterior.isSmoothEmbedding_mk (m.isSmoothEmbedding_belt b) _
    let φ : FundamentalGroup m.LevelInterior base →* FundamentalGroup c.total x :=
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (m.arc i).symm).toMonoidHom.comp
        (FundamentalGroup.map ι base)
    have hφ : Injective φ :=
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (m.arc i).symm).injective.comp
        (hinj base)
    let ℓ : Fin β → FundamentalGroup c.total x := fun b =>
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((m.arc i).trans (((δ' b).map ι.continuous).symm.trans (m.arc' b))))
    let ψ : Fin β → FundamentalGroup m.LevelInterior base → FundamentalGroup c.total x :=
      fun b g => φ g⁻¹ * (ℓ b)⁻¹
    have hψ : ∀ b, Injective (ψ b) := fun b g g' h => inv_injective (hφ (mul_right_cancel h))
    let e : Fin β → MonoidAlgebra ℤ (FundamentalGroup m.LevelInterior base) := fun b =>
      intersectionElement m.model (m.orient i) (m.normalInterior b)
        (hS i).isEmbedding.continuous
        (hT b).isEmbedding.continuous (v₀ := base)
        (m₀ := m.spherePoint) (n₀ := m.beltPoint) (Path.refl base) (δ' b)
    have hmap : ∀ b, MonoidAlgebra.mapDomain (ψ b) (e b) = m.entry i b := by
      intro b
      let D : MonoidAlgebra ℤ (FundamentalGroup m.LevelInterior base) →+
          MonoidAlgebra ℤ (FundamentalGroup c.total x) :=
        { toFun := MonoidAlgebra.mapDomain (ψ b)
          map_zero' := MonoidAlgebra.mapDomain_zero _
          map_add' := MonoidAlgebra.mapDomain_add _ }
      have hD : Injective D := MonoidAlgebra.mapDomain_injective (hψ b)
      change D (e b) = _
      unfold Marking.entry
      simp only [e, intersectionElement]
      rw [D.map_finsum_of_injective hD]
      refine finsum_congr fun p => ?_
      rw [D.map_finsum_of_injective hD]
      have hiff : m.sphereInterior i p.1 = m.beltInterior b p.2 ↔
          m.sphere i p.1 = m.belt b p.2 :=
        ⟨fun h => congrArg ManifoldInterior.val h, fun h => ManifoldInterior.val_injective h⟩
      refine finsum_congr_Prop (propext hiff) fun hp => ?_
      change MonoidAlgebra.mapDomain (ψ b) (MonoidAlgebra.single _ _) = _
      rw [MonoidAlgebra.mapDomain_single]
      have hsign : intersectionSign m.model (m.orient i) (m.normalInterior b)
            (m.sphereInterior i) p.1 p.2 =
          intersectionSign m.model (m.orient i) (m.normal b) (m.sphere i) p.1 p.2 := by
        unfold intersectionSign
        rw [m.crossingDerivative_interior]
        rfl
      rw [hsign]
      refine congrArg (fun g => MonoidAlgebra.single g _) ?_
      have hp' : m.sphereInterior i p.1 = m.beltInterior b p.2 := hiff.mpr hp
      have h : m.crossing i b p.1 p.2 hp =
          ℓ b * φ (crossingElement (hS i).isEmbedding.continuous
            (hT b).isEmbedding.continuous (v₀ := base)
            (m₀ := m.spherePoint) (n₀ := m.beltPoint) (Path.refl base) (δ' b) p.1 p.2 hp') := by
        let A := (PathConnectedSpace.somePath m.spherePoint p.1).map
          (hS i).isEmbedding.continuous
        let B := ((PathConnectedSpace.somePath p.2 m.beltPoint).map
          (hT b).isEmbedding.continuous).cast (y := m.beltInterior b m.beltPoint)
            hp' rfl
        have h₁ : m.crossing i b p.1 p.2 hp = FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk ((m.arc i).trans ((A.map ι.continuous).trans
              ((B.map ι.continuous).trans (m.arc' b))))) := rfl
        have h₂ := conj_map_crossingElement ι (m.arc i) (hS i).isEmbedding.continuous
          (hT b).isEmbedding.continuous (Path.refl base) (δ' b) p.1 p.2 hp'
        rw [h₁]
        refine Eq.trans ?_ (congrArg (ℓ b * ·) h₂.symm)
        have h₃ := fromPath_crossing (m.arc i) (A.map ι.continuous) (B.map ι.continuous)
          ((δ' b).map ι.continuous) (m.arc' b) (Path.refl _)
        have h₄ : Path.Homotopic.Quotient.mk (((Path.refl base).trans
            (A.trans (B.trans (δ' b)))).map ι.continuous) =
            Path.Homotopic.Quotient.mk ((A.map ι.continuous).trans
              ((B.map ι.continuous).trans ((δ' b).map ι.continuous))) := by
          rw [Path.map_trans, Path.map_trans, Path.map_trans]
          exact Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.refl_trans _)
        have h₅ : Path.Homotopic.Quotient.mk ((m.arc i).trans ((A.map ι.continuous).trans
              ((B.map ι.continuous).trans ((Path.refl _).trans (m.arc' b))))) =
            Path.Homotopic.Quotient.mk ((m.arc i).trans ((A.map ι.continuous).trans
              ((B.map ι.continuous).trans (m.arc' b)))) :=
          Path.Homotopic.Quotient.eq.mpr ((Path.Homotopic.refl _).hcomp
            ((Path.Homotopic.refl _).hcomp ((Path.Homotopic.refl _).hcomp
              ⟨Path.Homotopy.reflTrans _⟩)))
        have h₆ : Path.Homotopic.Quotient.mk ((m.arc i).trans
              (((δ' b).map ι.continuous).symm.trans ((Path.refl _).trans (m.arc' b)))) =
            Path.Homotopic.Quotient.mk ((m.arc i).trans
              (((δ' b).map ι.continuous).symm.trans (m.arc' b))) :=
          Path.Homotopic.Quotient.eq.mpr ((Path.Homotopic.refl _).hcomp
            ((Path.Homotopic.refl _).hcomp ⟨Path.Homotopy.reflTrans _⟩))
        refine (congrArg FundamentalGroup.fromPath h₅).symm.trans (h₃.trans
          (congrArg₂ (· * ·) (congrArg FundamentalGroup.fromPath h₆)
            (congrArg FundamentalGroup.fromPath ?_)))
        exact Path.Homotopic.Quotient.eq.mpr ((Path.Homotopic.refl _).hcomp
          ((Path.Homotopic.Quotient.eq.mp h₄.symm).hcomp (Path.Homotopic.refl _)))
      rw [h]
      simp only [ψ, _root_.mul_inv_rev, map_inv]
    have hzero : ∀ b, e b = 0 := by
      intro b
      apply MonoidAlgebra.mapDomain_injective (R := ℤ) (hψ b)
      rw [hmap, hrow, MonoidAlgebra.mapDomain_zero]
    have hdisj : Pairwise (Disjoint on fun a => range (m.sphereInterior a)) := by
      intro a a' h
      refine Set.disjoint_left.mpr fun y ⟨z, hz⟩ ⟨z', hz'⟩ => ?_
      have h₁ : y.val ∈ range (m.sphere a) := ⟨z, congrArg ManifoldInterior.val hz⟩
      have h₂ : y.val ∈ range (m.sphere a') := ⟨z', congrArg ManifoldInterior.val hz'⟩
      rw [m.range_sphere] at h₁ h₂
      exact (ξ.disjoint_leftHandSet (m.high_injective.ne h)).le_bot ⟨h₁, h₂⟩
    have hbelt : Pairwise (Disjoint on fun b => range (m.beltInterior b)) := by
      intro b b' h
      refine Set.disjoint_left.mpr fun y ⟨z, hz⟩ ⟨z', hz'⟩ => ?_
      have h₁ : y.val ∈ range (m.belt b) := ⟨z, congrArg ManifoldInterior.val hz⟩
      have h₂ : y.val ∈ range (m.belt b') := ⟨z', congrArg ManifoldInterior.val hz'⟩
      rw [m.range_belt] at h₁ h₂
      exact (ξ.disjoint_rightHandSet (m.low_injective.ne h)).le_bot ⟨h₁, h₂⟩
    obtain ⟨F, hF, hF0, hFc, -, -, hmiss⟩ :=
      exists_isotopy_disjoint_of_intersectionElement_eq_zero
        (V := m.LevelInterior) (q := q) (s := s) (α := β) (β := α)
        (by
          rw [Module.finrank_fin_fun]
          have := m.dim_eq
          omega)
        (hS i) hT hbelt
        (fun b => (m.isTransverse_interior_iff (m.sphereInterior i) b).mpr (m.isTransverse i b))
        (fun hq v => hcompl hq v)
        (g := fun a => m.sphereInterior (i.succAbove a))
        (fun a => hS _)
        (fun a => hdisj (Fin.succAbove_ne i a).symm)
        (fun a b => (m.isTransverse_interior_iff (m.sphereInterior (i.succAbove a)) b).mpr
          (m.isTransverse (i.succAbove a) b))
        m.model (m.orient i) m.normalInterior (v₀ := base) (m₀ := m.spherePoint)
        (n₀ := m.beltPoint) (Path.refl base) δ' hzero
    obtain ⟨G, hG, hG0, hGsupp, hGF⟩ := exists_isotopy_extend F hF hF0 hFc
    obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_slice G hG 1
    have hΦ1 : ∀ y : m.LevelInterior, Φ y.val = (F.slice 1 y).val := fun y =>
      (congrFun (congrArg DFunLike.coe hΦ) y.val).trans (hGF 1 y)
    refine ⟨G, Φ, hG, hG0, hGsupp, hΦ.symm, fun b => ?_⟩
    refine Set.disjoint_left.mpr fun y ⟨z, hz⟩ ⟨w, hw⟩ => ?_
    refine Set.disjoint_left.mp (hmiss b) (mem_range_self z)
      ⟨w, ManifoldInterior.val_injective ?_⟩
    exact hw.trans (hz.symm.trans (hΦ1 (m.sphereInterior i z)))

end Novikov.SmoothCobordism.Slide
