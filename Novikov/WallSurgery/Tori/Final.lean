module

public import Novikov.WallSurgery.Tori.CobordismOps
public import Novikov.WallSurgery.Tori.CobordismObstruction
public import Novikov.WallSurgery.Tori.NormalCobordism
public import Novikov.WallSurgery.Tori.CobordismCover
public import Novikov.WallSurgery.Tori.Signature.Realise
public import Novikov.WallSurgery.Tori.Laurent.Chain
public import Novikov.WallSurgery.Tori.Cover
public import Novikov.WallSurgery.Tori.Model

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Filter
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open SmoothCobordism (CompactManifold HandleSphere openUnitBall)
open StableSmoothing (standardTorusStructure latticeScaling)

variable {k n : ℕ}

theorem sEquiv_symm {y y' : StructureRep k n} (h : SEquiv y y') : SEquiv y' y := by
  obtain ⟨G, hG, ⟨H⟩⟩ := h
  have hG' : ∀ a : collarDomain k n ⊤, (a.1.2.2 : ℝ) ≤ 1 / 2 →
      G.symm (y'.collar.toFun a) = y.collar.toFun a := fun a ha => by
    rw [← hG a ha, G.symm_apply_apply]
  refine ⟨G.symm, hG', ⟨?_⟩⟩
  have key : ∀ p ∈ y'.collar.toFun '' {a | (a.1.2.2 : ℝ) ≤ 1 / 2},
      G.symm p ∈ y.collar.toFun '' {a | (a.1.2.2 : ℝ) ≤ 1 / 2} := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha, (hG' a ha).symm⟩
  exact
    { toFun := fun x => H (unitInterval.symm x.1, G.symm x.2)
      continuous_toFun := H.continuous.comp
        ((unitInterval.continuous_symm.comp continuous_fst).prodMk
          (G.symm.continuous.comp continuous_snd))
      map_zero_left := fun p => by
        change H (unitInterval.symm 0, G.symm p) = y.map (G.symm p)
        rw [unitInterval.symm_zero, H.apply_one]
      map_one_left := fun p => by
        change H (unitInterval.symm 1, G.symm p) = y'.map p
        rw [unitInterval.symm_one, H.apply_zero]
        exact congrArg y'.map (G.apply_symm_apply p)
      prop' := fun t p hp => by
        change H (unitInterval.symm t, G.symm p) = y.map (G.symm p)
        rw [H.eq_snd _ (key p hp)] }

theorem sEquiv_of_selfCobordism (h : 5 ≤ k + n) {r y z : StructureRep k n}
    {θ θ' : WallL (FreeAbelian n) (k + n + 1)} (c : Cobordism r y) (hc : c.HasObstruction θ)
    (c' : Cobordism r z) (hc' : c'.HasObstruction θ') (d : Cobordism r r)
    (hd : d.HasObstruction (θ' - θ)) : SEquiv z y := by
  obtain ⟨e, he'⟩ := c'.symm h hc'
  obtain ⟨e₁, h₁⟩ := Cobordism.trans h e d he' hd
  obtain ⟨e₂, h₂⟩ := Cobordism.trans h e₁ c h₁ hc
  rw [show -θ' + (θ' - θ) + θ = 0 by abel] at h₂
  exact e₂.sEquiv_of_zero h h₂

theorem exists_finite_sEquiv_representatives (h : k + n = 6) (hk : 1 ≤ k) (hk' : k ≤ 4) :
    ∃ (ι : Type) (_ : Finite ι) (s : ι → StructureRep k n),
      ∀ y : StructureRep k n, IsCoveringInvariant y → ∃ i, SEquiv (s i) y := by
  classical
  have h5 : 5 ≤ k + n := by omega
  have ev : Even (k + n) := h ▸ by decide
  obtain ⟨ι, fin, r, hr⟩ := exists_finite_cobordism_representatives h hk hk'
  choose I hI hself using fun i => Cobordism.finite_index h5 ev (r i) (Or.inl (by omega))
  have (i : ι) := hI i
  let Good (p : Σ i, WallL (FreeAbelian n) (k + n + 1) ⧸ I i) (z : StructureRep k n) : Prop :=
    ∃ (c : Cobordism (r p.1) z) (θ : WallL (FreeAbelian n) (k + n + 1)),
      c.HasObstruction θ ∧ QuotientAddGroup.mk θ = p.2
  refine ⟨Σ i, WallL (FreeAbelian n) (k + n + 1) ⧸ I i, inferInstance,
    fun p => if hp : ∃ z, Good p z then hp.choose else r p.1, fun y hy => ?_⟩
  obtain ⟨i, ⟨c⟩⟩ := hr y hy
  obtain ⟨θ, hθ⟩ := c.exists_obstruction h5 ev
  have ex : ∃ z, Good ⟨i, QuotientAddGroup.mk θ⟩ z := ⟨y, c, θ, hθ, rfl⟩
  refine ⟨⟨i, QuotientAddGroup.mk θ⟩, ?_⟩
  dsimp only
  rw [dite_eq_left ex]
  obtain ⟨c', θ', hθ', hq⟩ := ex.choose_spec
  obtain ⟨d, hd⟩ := hself i _ (QuotientAddGroup.eq_iff_sub_mem.1 hq)
  exact sEquiv_of_selfCobordism h5 c hθ c' hθ' d hd

theorem exists_cover_sEquiv_standard (hn : 6 ≤ n) (he : Even n) (y y₀ : StructureRep 0 n)
    (hstd : IsStandard y₀) (hmod : IsModelOf (standardTorusStructure 0 n) y₀) :
    ∃ l : ℕ, l ≠ 0 ∧ ∃ y', IsStructureCover (fun _ => l) y' y ∧ SEquiv y' y₀ := by
  have h5 : 5 ≤ 0 + n := by omega
  have ev : Even (0 + n) := by rwa [Nat.zero_add]
  have self : ∀ m : ℕ, m ≠ 0 → IsStructureCover (fun _ => m) y₀ y₀ := by
    intro m hm
    have h : IsModelOf ((standardTorusStructure 0 n).comap (latticeScaling (k := 0) m hm)
        (latticeScaling m hm).isOpenEmbedding) y₀ := by
      rw [comap_scaling_standard m hm]
      exact hmod
    exact isStructureCover_of_isModelOf m hm hmod h
  obtain ⟨l₁, hl₁, y₁, hy₁, ⟨c⟩⟩ := exists_cover_cobordism_standard hn y₀ hstd y
  obtain ⟨θ, hθ⟩ := c.exists_obstruction h5 ev
  obtain ⟨I, hI, hself⟩ := Cobordism.finite_index h5 ev y₀ (Or.inr hstd)
  obtain ⟨-, -, F, f, hf⟩ := exists_transferFiltration n (0 + n + 1) (by omega)
  have F1 : F.M 1 = ⊤ := by
    have : Subsingleton (WallL PUnit (0 + n + 1 - n)) := by
      rw [show 0 + n + 1 - n = 1 by omega]
      exact inferInstanceAs (Subsingleton (Wall.OddLGroup (1 : PUnit →* ℤˣ) 0))
    rw [← hf]
    exact eq_top_iff.2 fun x _ => Subsingleton.elim (f x) 0
  obtain ⟨⟨l₂, hl₂⟩, r, hr⟩ := F.exists_iterate_mem F1 I
  have tower : ∀ j : ℕ, ∃ m : ℕ, m ≠ 0 ∧ ∃ z : StructureRep 0 n,
      IsStructureCover (fun _ => m) z y ∧ ∃ c : Cobordism y₀ z,
        c.HasObstruction ((transfer (fun _ : Fin n => l₂) (fun _ => hl₂) (0 + n + 1))^[j] θ) := by
    intro j
    induction j with
    | zero => exact ⟨l₁, hl₁, y₁, hy₁, c, hθ⟩
    | succ j ih =>
      obtain ⟨m, hm, z, hz, cj, hcj⟩ := ih
      obtain ⟨z', hz'⟩ := exists_isStructureCover_general z (fun _ => l₂) fun _ => hl₂
      obtain ⟨c', hc'⟩ := Cobordism.cover h5 (fun _ => l₂) (fun _ => hl₂) (self l₂ hl₂) hz' cj hcj
      refine ⟨m * l₂, mul_ne_zero hm hl₂, z', isStructureCover_mul hz' hz, c', ?_⟩
      rwa [Function.iterate_succ_apply']
  obtain ⟨m, hm, z, hz, cr, hcr⟩ := tower r
  obtain ⟨d, hd⟩ := hself _ (hr θ)
  obtain ⟨c₀, h₀⟩ := Cobordism.of_sEquiv h5 ev (sEquiv_refl y₀)
  refine ⟨m, hm, z, hz, sEquiv_of_selfCobordism h5 c₀ h₀ cr hcr d ?_⟩
  rwa [sub_zero]

theorem sEquiv_standard_of_coveringInvariant (hn : 6 ≤ n) (he : Even n) (y y₀ : StructureRep 0 n)
    (hy : IsCoveringInvariant y) (hstd : IsStandard y₀)
    (hmod : IsModelOf (standardTorusStructure 0 n) y₀) : SEquiv y y₀ := by
  obtain ⟨l, hl, y', hc, e⟩ := exists_cover_sEquiv_standard hn he y y₀ hstd hmod
  obtain ⟨y'', hc'', e''⟩ := hy l hl
  exact sEquiv_trans (sEquiv_symm e'')
    (sEquiv_trans (sEquiv_of_isStructureCover (fun _ => hl) hc'' hc) e)

end Novikov.WallSurgery.Tori
