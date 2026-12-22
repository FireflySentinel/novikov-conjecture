module

public import Novikov.WallSurgery.Tori.CornerCobordismAssembly
public import Novikov.WallSurgery.Tori.CornerData

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Metric
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.SmoothCobordism (closedModel cobordismModel CompactManifold
  BoundaryParametrization RelativeCobordism)
open _root_.Novikov.WallSurgery.Normal (NormalMap NormalBordant)

variable {k n : ℕ} {y y' : StructureRep k n}

theorem Cobordism.exists_hCobordism_of_normalBordant (c : Cobordism y y')
    {m : ℕ} (hm : k + 1 + n = m + 1) (Q : NormalMap.{0} c.data.1.bundle (m + 1))
    (hb : NormalBordant (hm ▸ c.normalMap : NormalMap.{0} c.data.1.bundle (m + 1)) Q)
    (e : ContinuousMap.HomotopyEquiv Q.manifold (Target (k + 1) n)) (he : ⇑e.toFun = Q.map)
    {p : ℕ} (hp : k + n = p + 1) :
    ∃ (V V' : CompactManifold.{0} (manifoldModel (p + 1)))
      (d : y.manifold ≃ₘ⟮manifoldModel (k + n), manifoldModel (p + 1)⟯ V)
      (d' : y'.manifold ≃ₘ⟮manifoldModel (k + n), manifoldModel (p + 1)⟯ V')
      (B : CompactManifold.{0} (closedModel p)) (rc : RelativeCobordism V V' B)
      (F : C(rc.total, Target k n)), rc.IsHCobordism ∧
        (∀ x, F (rc.lower (d x)) = y.map x) ∧ (∀ x, F (rc.upper (d' x)) = y'.map x) ∧
        (∀ b t, F (rc.side (b, t)) = F (rc.lower (rc.boundary₀ b))) ∧
        ∀ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) = 0 →
          ∃ b, rc.boundary₀ b = d (y.collar.toFun a) ∧ rc.boundary₁ b = d' (y'.collar.toFun a) := by
  obtain rfl : m = p + 1 := by omega
  have mk : Nonempty c.Marking := by
    obtain ⟨i, hi, hr, hm⟩ := c.lower
    obtain ⟨i', hi', hr', hm'⟩ := c.upper
    exact ⟨⟨i, i', hi, hi', hr, hr', hm, hm'⟩⟩
  obtain ⟨mk⟩ := mk
  obtain ⟨V, d, hd⟩ := exists_castManifold hp y.manifold
  obtain ⟨V', d', hd'⟩ := exists_castManifold hp y'.manifold
  obtain ⟨φ, hmap, hφ⟩ := exists_castNormalMap hm c.normalMap
  obtain ⟨B₁, bc, ⟨G⟩⟩ := hb
  obtain ⟨B, κ, κ', Φ, jl, ju, κl, κ'l, κi, κ'i, κb, κ'b, κe, κ'e, Φl, Φi, jlc, juc, jli, jui,
    jll, jul, jlκ, juκ, cover, meet, hjl, hju, base, onto⟩ :=
    exists_cornerData c mk B₁ _ φ hφ bc.boundary₀ V V' d d' hd hd'
  let D : CornerData p :=
    { B := B, B₁ := B₁, Q := Q.manifold, β := bc.boundary₁, V := V, V' := V', κ := κ, κ' := κ',
      κ_local := κl, κ'_local := κ'l, κ_inj := κi, κ'_inj := κ'i, κ_boundary := κb,
      κ'_boundary := κ'b, κ_embedding := κe, κ'_embedding := κ'e, Φ := Φ, Φ_local := Φl,
      Φ_inj := Φi, jl := jl, ju := ju, jl_continuous := jlc, ju_continuous := juc,
      jl_inj := jli, ju_inj := jui, jl_local := jll, ju_local := jul, jl_κ := jlκ,
      ju_κ := juκ, cover := cover, meet := meet }
  have hq : ∀ b, Q.map (bc.boundary₁ b) = c.data.2.map (φ.symm (bc.boundary₀ b)) := fun b => by
    have h₁ : G.map (bc.upper (bc.boundary₁ b)) = Q.map (bc.boundary₁ b) := G.map_upper _
    rw [← h₁, ← bc.side_one, G.map_side]
    have h₂ := hmap (φ.symm (bc.boundary₀ b))
    rw [φ.apply_symm_apply] at h₂
    exact h₂
  exact exists_hCobordism_of_cornerData c mk D Q.map e he _ φ bc.boundary₀ hq d d' hjl hju base
    onto

end Novikov.WallSurgery.Tori
