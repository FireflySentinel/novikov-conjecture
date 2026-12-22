module

public import Novikov.StableHomeomorphism.Torus
public import Novikov.WallSurgery.Tori.Tools
public import Novikov.StableHomeomorphism.Pullback
public import Novikov.StableHomeomorphism.End.Region
public import Novikov.SmoothCobordism.SCobordism
public import Novikov.WhiteheadGroup.BassHellerSwan
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

noncomputable section

open Set Function Filter Topology
open Novikov.SmoothCobordism Novikov.EndCollar
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

section Lift

variable {E E' E'' H H' H'' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {K : ModelWithCorners ℝ E'' H''}
  {M N P : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]
  [TopologicalSpace P] [ChartedSpace H'' P]

theorem contMDiff_of_comp_isLocalDiffeomorph {p : N → P} {g : M → N}
    (hp : IsLocalDiffeomorph J K ∞ p) (hg : Continuous g) (h : ContMDiff I K ∞ (p ∘ g)) :
    ContMDiff I J ∞ g := by
  intro x
  have s := hp (g x)
  refine (s.contMDiffAt_localInverse.comp x (h x)).congr_of_eventuallyEq ?_
  filter_upwards [hg.continuousAt.eventually s.localInverse_eventuallyEq_left] with y hy
  exact hy.symm

theorem contMDiff_of_comp_surjective_isLocalDiffeomorph {p : M → N} {g : N → P}
    (hp : IsLocalDiffeomorph I J ∞ p) (hs : Surjective p) (h : ContMDiff I K ∞ (g ∘ p)) :
    ContMDiff J K ∞ g := by
  intro y
  obtain ⟨x, rfl⟩ := hs y
  have s := hp x
  have e : s.localInverse (p x) = x :=
    s.localInverse_left_inv s.localInverse_mem_target
  refine (ContMDiffAt.comp (p x) (e.symm ▸ h x) s.contMDiffAt_localInverse).congr_of_eventuallyEq ?_
  filter_upwards [s.localInverse_eventuallyEq_right] with z hz
  change g z = g (p (s.localInverse z))
  exact congrArg g hz.symm

end Lift

theorem isLocalDiffeomorph_torusProjection (n : ℕ) :
    IsLocalDiffeomorph 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ (torusProjection n) := by
  intro x
  set c := _root_.Novikov.torusChart (n := n) (fun i => x i - 1 / 2) with hc
  have cmax : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin n → ℝ) ∞ (UnitAddTorus (Fin n)) :=
    IsManifold.subset_maximalAtlas ⟨_, rfl⟩
  let Φ : PartialDiffeomorph 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) (Fin n → ℝ)
      (UnitAddTorus (Fin n)) ∞ :=
    { toPartialEquiv := c.toPartialEquiv.symm
      open_source := c.open_target
      open_target := c.open_source
      contMDiffOn_toFun := contMDiffOn_symm_of_mem_maximalAtlas cmax
      contMDiffOn_invFun := contMDiffOn_of_mem_maximalAtlas cmax }
  refine isLocalDiffeomorphAt_congr (Φ.isLocalDiffeomorphAt _ _ _ (x := x) ?_)
    (Eventually.of_forall fun _ => rfl)
  intro i _
  change x i ∈ Ioo (x i - 1 / 2) (x i - 1 / 2 + 1)
  constructor <;> linarith

theorem isLocalDiffeomorph_torusCovering (n : ℕ) {k : ℕ} (hk : k ≠ 0) :
    IsLocalDiffeomorph 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ (torusCovering n k) := by
  intro t
  obtain ⟨x, rfl⟩ : ∃ x : Fin n → ℝ, torusProjection n x = t := by
    choose x hx using fun i => QuotientAddGroup.mk_surjective (t i)
    exact ⟨x, funext hx⟩
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
  let L : (Fin n → ℝ) ≃ₘ⟮𝓘(ℝ, Fin n → ℝ), 𝓘(ℝ, Fin n → ℝ)⟯ (Fin n → ℝ) :=
    (ContinuousLinearEquiv.smulLeft (R₁ := ℝ) (M₁ := Fin n → ℝ)
      (Units.mk0 (k : ℝ) hk')).toDiffeomorph
  have s := isLocalDiffeomorph_torusProjection n x
  have h₁ := IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ, Fin n → ℝ)) (P := Fin n → ℝ)
    (s.localInverse_isLocalDiffeomorphAt) (L.isLocalDiffeomorph _)
  have h₂ := IsLocalDiffeomorphAt.comp (K := 𝓘(ℝ, Fin n → ℝ)) (P := UnitAddTorus (Fin n)) h₁
    (isLocalDiffeomorph_torusProjection n (L (s.localInverse (torusProjection n x))))
  refine isLocalDiffeomorphAt_congr h₂ ?_
  filter_upwards [s.localInverse_eventuallyEq_right] with y hy
  change k • y = torusProjection n ((k : ℝ) • s.localInverse y)
  rw [show torusProjection n ((k : ℝ) • s.localInverse y) =
      k • torusProjection n (s.localInverse y) from funext fun i => by
    change (((k : ℝ) * s.localInverse y i : ℝ) : UnitAddCircle) = k • _
    rw [← nsmul_eq_mul]
    rfl]
  exact congrArg (k • ·) hy.symm

theorem nonempty_fundamentalGroup_torus (r : ℕ) (x : UnitAddTorus (Fin r)) :
    Nonempty (FundamentalGroup (UnitAddTorus (Fin r)) x ≃* Multiplicative (Fin r → ℤ)) := by
  let f : (Fin r → ℝ) →+ UnitAddTorus (Fin r) :=
    AddMonoidHom.mk' (torusProjection r) fun _ _ => funext fun _ => rfl
  have surj : Surjective f := fun t => by
    choose y hy using fun i => QuotientAddGroup.mk_surjective (t i)
    exact ⟨y, funext hy⟩
  have quot : IsQuotientMap f :=
    (isLocalDiffeomorph_torusProjection r).isLocalHomeomorph.isOpenMap.isQuotientMap
      (isLocalDiffeomorph_torusProjection r).isLocalHomeomorph.continuous surj
  have mem : ∀ y : Fin r → ℝ, y ∈ f.ker ↔ ∀ i, ∃ m : ℤ, (m : ℝ) = y i := by
    intro y
    rw [AddMonoidHom.mem_ker, funext_iff]
    refine forall_congr' fun i => ?_
    change ((y i : ℝ) : UnitAddCircle) = 0 ↔ _
    rw [AddCircle.coe_eq_zero_iff]
    exact exists_congr fun m => by rw [zsmul_eq_mul, mul_one]
  have disc : IsDiscrete (f.ker : Set (Fin r → ℝ)) := by
    have : DiscreteTopology f.ker := by
      refine discreteTopology_iff_isOpen_singleton.2 fun a => ?_
      refine Metric.isOpen_singleton_iff.2 ⟨1, one_pos, fun b hb => ?_⟩
      refine Subtype.ext (funext fun i => ?_)
      obtain ⟨m, hm⟩ := (mem a.1).1 a.2 i
      obtain ⟨l, hl⟩ := (mem b.1).1 b.2 i
      have h : |(l : ℝ) - m| < 1 := by
        rw [hl, hm, ← Real.dist_eq]
        exact (dist_le_pi_dist b.1 a.1 i).trans_lt hb
      have h' : |l - m| < 1 := by exact_mod_cast h
      rw [← hm, ← hl, show l = m by
        have := Int.abs_lt_one_iff.1 h'
        omega]
    exact isDiscrete_iff_discreteTopology.2 this
  let φ : (Fin r → ℤ) →+ f.ker :=
    AddMonoidHom.mk' (fun m => ⟨fun i => (m i : ℝ), (mem _).2 fun i => ⟨m i, rfl⟩⟩) fun a b =>
      Subtype.ext (funext fun i => Int.cast_add (a i) (b i))
  have bij : Bijective φ := by
    refine ⟨fun a b h => funext fun i => ?_, fun y => ?_⟩
    · exact Int.cast_injective (α := ℝ) (congrFun (congrArg Subtype.val h) i)
    · choose m hm using (mem y.1).1 y.2
      exact ⟨m, Subtype.ext (funext hm)⟩
  obtain ⟨y, hy⟩ := surj x
  let e := (quot.isAddQuotientCoveringMap_of_isDiscrete_ker_addMonoidHom disc).fundamentalGroupEquiv
    (x := x) ⟨y, hy⟩
  let u : (Multiplicative f.ker)ᵐᵒᵖ ≃* Multiplicative f.ker :=
    { MulOpposite.opEquiv.symm with
      map_mul' := fun a b => by
        change b.unop * a.unop = a.unop * b.unop
        exact mul_comm _ _ }
  exact ⟨(e.trans u).trans (AddEquiv.toMultiplicative (AddEquiv.ofBijective φ bij).symm)⟩

def ProductModel {E₁ E₂ F : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F] (_L : (E₁ × E₂) ≃L[ℝ] F)
    (M₁ M₂ : Type) : Type :=
  M₁ × M₂

section ProductModel

variable {E₁ E₂ F : Type} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : (E₁ × E₂) ≃L[ℝ] F)
  (M₁ M₂ : Type) [TopologicalSpace M₁] [TopologicalSpace M₂]

instance : TopologicalSpace (ProductModel L M₁ M₂) := inferInstanceAs (TopologicalSpace (M₁ × M₂))

instance [T2Space M₁] [T2Space M₂] : T2Space (ProductModel L M₁ M₂) :=
  inferInstanceAs (T2Space (M₁ × M₂))

instance [CompactSpace M₁] [CompactSpace M₂] : CompactSpace (ProductModel L M₁ M₂) :=
  inferInstanceAs (CompactSpace (M₁ × M₂))

instance [SecondCountableTopology M₁] [SecondCountableTopology M₂] :
    SecondCountableTopology (ProductModel L M₁ M₂) :=
  inferInstanceAs (SecondCountableTopology (M₁ × M₂))

variable [ChartedSpace E₁ M₁] [ChartedSpace E₂ M₂]

instance : ChartedSpace F (ProductModel L M₁ M₂) where
  atlas := image2 (fun c₁ c₂ => (c₁.prod c₂).transHomeomorph L.toHomeomorph)
    (atlas E₁ M₁) (atlas E₂ M₂)
  chartAt x := ((chartAt E₁ (x : M₁ × M₂).1).prod (chartAt E₂ (x : M₁ × M₂).2)).transHomeomorph
    L.toHomeomorph
  mem_chart_source _ := ⟨mem_chart_source E₁ _, mem_chart_source E₂ _⟩
  chart_mem_atlas _ := mem_image2_of_mem (chart_mem_atlas E₁ _) (chart_mem_atlas E₂ _)

variable [IsManifold 𝓘(ℝ, E₁) ∞ M₁] [IsManifold 𝓘(ℝ, E₂) ∞ M₂]

instance : IsManifold 𝓘(ℝ, F) ∞ (ProductModel L M₁ M₂) := by
  refine isManifold_of_contDiffOn _ _ _ fun e e' he he' => ?_
  obtain ⟨c₁, hc₁, c₂, hc₂, rfl⟩ := he
  obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := he'
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
    Function.comp_id, preimage_id_eq, id_eq, range_id, inter_univ]
  have h₁ : ContDiffOn ℝ ∞ (c₁.symm.trans d₁) (c₁.symm.trans d₁).source := by
    simpa [contDiffPregroupoid] using ((contDiffGroupoid ∞ 𝓘(ℝ, E₁)).compatible hc₁ hd₁).1
  have h₂ : ContDiffOn ℝ ∞ (c₂.symm.trans d₂) (c₂.symm.trans d₂).source := by
    simpa [contDiffPregroupoid] using ((contDiffGroupoid ∞ 𝓘(ℝ, E₂)).compatible hc₂ hd₂).1
  have h : ContDiffOn ℝ ∞ (Prod.map (c₁.symm.trans d₁) (c₂.symm.trans d₂))
      ((c₁.symm.trans d₁).source ×ˢ (c₂.symm.trans d₂).source) :=
    (h₁.comp contDiffOn_fst fun _ hz => hz.1).prodMk (h₂.comp contDiffOn_snd fun _ hz => hz.2)
  refine (L.contDiff.comp_contDiffOn (h.comp L.symm.contDiff.contDiffOn fun z hz => ?_))
  exact ⟨⟨hz.1.1, hz.2.1⟩, hz.1.2, hz.2.2⟩

def productModelDiffeomorph :
    Diffeomorph (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, F) (M₁ × M₂) (ProductModel L M₁ M₂) ∞ where
  toEquiv := Equiv.refl _
  contMDiff_toFun := by
    intro x
    set c₁ := chartAt E₁ x.1 with hc₁
    set c₂ := chartAt E₂ x.2 with hc₂
    set d := (c₁.prod c₂).transHomeomorph L.toHomeomorph with hd
    have dmax : d ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ (ProductModel L M₁ M₂) :=
      IsManifold.subset_maximalAtlas
        (mem_image2_of_mem (chart_mem_atlas E₁ _) (chart_mem_atlas E₂ _))
    have s : c₁.source ×ˢ c₂.source ∈ 𝓝 x :=
      (c₁.open_source.prod c₂.open_source).mem_nhds
        ⟨mem_chart_source E₁ _, mem_chart_source E₂ _⟩
    have h₁ : ContMDiffOn (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, F) ∞
        (fun y : M₁ × M₂ => L (c₁ y.1, c₂ y.2)) (c₁.source ×ˢ c₂.source) :=
      L.contDiff.contMDiff.comp_contMDiffOn
        (((contMDiffOn_chart (I := 𝓘(ℝ, E₁))).comp contMDiffOn_fst fun _ hy => hy.1).prodMk_space
          ((contMDiffOn_chart (I := 𝓘(ℝ, E₂))).comp contMDiffOn_snd fun _ hy => hy.2))
    have h₂ := (contMDiffOn_symm_of_mem_maximalAtlas dmax).comp h₁ fun y hy =>
      d.map_source (show y ∈ d.source from hy)
    exact (h₂.congr fun y hy => (d.left_inv (show y ∈ d.source from hy)).symm).contMDiffAt s
  contMDiff_invFun := by
    intro x
    set c₁ := chartAt E₁ (x : M₁ × M₂).1 with hc₁
    set c₂ := chartAt E₂ (x : M₁ × M₂).2 with hc₂
    set d := (c₁.prod c₂).transHomeomorph L.toHomeomorph with hd
    have dmax : d ∈ IsManifold.maximalAtlas 𝓘(ℝ, F) ∞ (ProductModel L M₁ M₂) :=
      IsManifold.subset_maximalAtlas
        (mem_image2_of_mem (chart_mem_atlas E₁ _) (chart_mem_atlas E₂ _))
    have s : d.source ∈ 𝓝 x :=
      d.open_source.mem_nhds ⟨mem_chart_source E₁ _, mem_chart_source E₂ _⟩
    have h₁ : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E₁ × E₂) ∞ (fun y : ProductModel L M₁ M₂ => L.symm (d y)) d.source :=
      L.symm.contDiff.contMDiff.comp_contMDiffOn (contMDiffOn_of_mem_maximalAtlas dmax)
    have e : ∀ y ∈ d.source, L.symm (d y) = (c₁ (y : M₁ × M₂).1, c₂ (y : M₁ × M₂).2) :=
      fun y _ => L.symm_apply_apply _
    have f₁ : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E₁) ∞
        (fun y : ProductModel L M₁ M₂ => c₁.symm (L.symm (d y)).1) d.source :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, E₁))).comp
        ((contDiff_fst.contMDiff).comp_contMDiffOn h₁) fun y hy => by
          change (L.symm (d y)).1 ∈ c₁.target
          rw [e y hy]
          exact c₁.map_source hy.1
    have f₂ : ContMDiffOn 𝓘(ℝ, F) 𝓘(ℝ, E₂) ∞
        (fun y : ProductModel L M₁ M₂ => c₂.symm (L.symm (d y)).2) d.source :=
      (contMDiffOn_chart_symm (I := 𝓘(ℝ, E₂))).comp
        ((contDiff_snd.contMDiff).comp_contMDiffOn h₁) fun y hy => by
          change (L.symm (d y)).2 ∈ c₂.target
          rw [e y hy]
          exact c₂.map_source hy.2
    refine ((f₁.prodMk f₂).congr fun y hy => ?_).contMDiffAt s
    change (y : M₁ × M₂) = (c₁.symm (L.symm (d y)).1, c₂.symm (L.symm (d y)).2)
    rw [e y hy]
    exact Prod.ext (c₁.left_inv hy.1).symm (c₂.left_inv hy.2).symm

end ProductModel

section Cuts

variable {m : ℕ} {W : Type} [TopologicalSpace W] [ChartedSpace (Fin (m + 2) → ℝ) W]

def productCut (S : CompactManifold.{0} (closedModel (m + 1)))
    (Φ : Diffeomorph ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) (closedModel (m + 2)) (S × ℝ) W ∞) :
    Cut m W where
  S := S
  map := Φ
  smooth := ⟨Φ.toHomeomorph.isOpenEmbedding, Φ.isLocalDiffeomorph⟩
  side := Φ '' (univ ×ˢ Ici 0)
  isClosed := Φ.toHomeomorph.isClosed_image.2 (isClosed_univ.prod isClosed_Ici)
  preimage_side := Φ.injective.preimage_image _
  frontier_side := by
    change frontier (Φ.toHomeomorph '' (univ ×ˢ Ici 0)) = _
    rw [← Φ.toHomeomorph.image_frontier, frontier_univ_prod_eq, frontier_Ici]
    ext y
    constructor
    · rintro ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      obtain rfl : t = 0 := ht
      exact ⟨s, rfl⟩
    · rintro ⟨s, rfl⟩
      exact ⟨(s, 0), ⟨mem_univ _, rfl⟩, rfl⟩

theorem isHomotopyCut_of_surjective (c : Cut m W) (hc : Surjective c.map) : c.IsHomotopyCut := by
  set h : c.S × ℝ ≃ₜ W :=
    c.smooth.isOpenEmbedding.isEmbedding.toHomeomorphOfSurjective hc with hh
  have hv : ∀ z, h z = c.map z := fun _ => rfl
  have key : ∀ (A : Set W) (J : Set ℝ), (∀ s t, c.map (s, t) ∈ A ↔ t ∈ J) → (0 : ℝ) ∈ J →
      (∀ t ∈ J, ∀ u : unitInterval, (u : ℝ) * t ∈ J) → ∀ i : C(c.S, A),
      (∀ s, (i s : W) = c.map (s, 0)) →
      ∃ e : ContinuousMap.HomotopyEquiv c.S A, e.toFun = i := by
    intro A J hA h0 hJ i hi
    let r : C(A, c.S) := ⟨fun a => (h.symm a).1,
      continuous_fst.comp (h.symm.continuous.comp continuous_subtype_val)⟩
    have mem : ∀ a : A, (h.symm a).2 ∈ J := fun a => by
      have e : c.map ((h.symm a).1, (h.symm a).2) = a := h.apply_symm_apply a.1
      exact (hA _ _).1 (e ▸ a.2)
    have li : r.comp i = ContinuousMap.id c.S := ContinuousMap.ext fun s => by
      change (h.symm (i s)).1 = s
      rw [hi, ← hv, h.symm_apply_apply]
    let H : ContinuousMap.Homotopy (i.comp r) (ContinuousMap.id A) :=
      { toFun := fun z => ⟨c.map ((h.symm z.2).1, (z.1 : ℝ) * (h.symm z.2).2),
          (hA _ _).2 (hJ _ (mem z.2) z.1)⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (c.smooth.isOpenEmbedding.continuous.comp ?_) _
          have q : Continuous fun z : unitInterval × A => h.symm z.2 :=
            h.symm.continuous.comp (continuous_subtype_val.comp continuous_snd)
          exact q.fst.prodMk ((continuous_subtype_val.comp continuous_fst).mul q.snd)
        map_zero_left := fun a => Subtype.ext (by
          change c.map ((h.symm a).1, ((0 : unitInterval) : ℝ) * (h.symm a).2) = i (r a)
          rw [Set.Icc.coe_zero, zero_mul, hi]
          rfl)
        map_one_left := fun a => Subtype.ext (by
          change c.map ((h.symm a).1, ((1 : unitInterval) : ℝ) * (h.symm a).2) = a
          rw [Set.Icc.coe_one, one_mul]
          exact h.apply_symm_apply a.1) }
    exact ⟨⟨i, r, li ▸ ContinuousMap.Homotopic.refl _, ⟨H⟩⟩, rfl⟩
  refine ⟨key c.side (Ici 0) c.mem_side self_mem_Ici (fun t ht u => mul_nonneg u.2.1 ht)
      c.toSide fun _ => rfl,
    key c.coside (Iic 0) c.mem_coside self_mem_Iic (fun t ht u =>
      mul_nonpos_of_nonneg_of_nonpos u.2.1 ht) c.toCoside fun _ => rfl⟩

theorem nonempty_diffeomorph_of_cuts [IsManifold (closedModel (m + 2)) ∞ W] [T2Space W]
    [SecondCountableTopology W] (hm : 4 ≤ m) (c₀ c₁ : Cut m W) (hsub : c₁.side ⊆ interior c₀.side)
    (hc : IsCompact (region c₀ c₁)) (h₀ : c₀.IsHomotopyCut) (h₁ : c₁.IsHomotopyCut) {r : ℕ}
    (t : ContinuousMap.HomotopyEquiv c₁.S (UnitAddTorus (Fin r))) :
    Nonempty (Diffeomorph (closedModel (m + 1)) (closedModel (m + 1)) c₀.S c₁.S ∞) := by
  have hh := isHCobordism_regionCobordism c₀ c₁ hsub hc h₀ h₁
  have prod : (regionCobordism c₀ c₁ hsub hc).IsProduct := by
    generalize hg : regionCobordism c₀ c₁ hsub hc = c at hh ⊢
    have q : Nonempty (ContinuousMap.HomotopyEquiv c.total (UnitAddTorus (Fin r))) := by
      obtain ⟨e, -⟩ := hh.upper
      let q₁ : thicken c₁.S ≃ₜ c₁.S := Homeomorph.Set.univ c₁.S
      exact ⟨e.symm.trans (q₁.toHomotopyEquiv.trans t)⟩
    obtain ⟨q⟩ := q
    have : PathConnectedSpace c.total := by
      refine ⟨⟨q.invFun 0⟩, fun a b => ?_⟩
      have j : ∀ z, Joined (q.invFun (q.toFun z)) z := fun z => by
        obtain ⟨H⟩ := q.left_inv
        exact ⟨H.evalAt z⟩
      exact ((j a).symm.trans ((PathConnectedSpace.joined (q.toFun a) (q.toFun b)).map
        q.invFun.continuous)).trans (j b)
    have : ConnectedSpace c.total := inferInstance
    obtain ⟨x⟩ : Nonempty c.total := PathConnectedSpace.nonempty
    let E := FundamentalGroupoidFunctor.equivOfHomotopyEquiv q
    have e₁ : FundamentalGroup c.total x ≃* FundamentalGroup (UnitAddTorus (Fin r)) (q.toFun x) :=
      E.fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk x)
    obtain ⟨e₂⟩ := nonempty_fundamentalGroup_torus r (q.toFun x)
    have hWh : Subsingleton (WhiteheadGroup (FundamentalGroup c.total x)) := by
      let ψ := e₁.trans e₂
      have h0 : ∀ y : WhiteheadGroup (FundamentalGroup c.total x), y = 0 := fun y => by
        have h1 : WhiteheadGroup.map ψ.symm.toMonoidHom
            (WhiteheadGroup.map ψ.toMonoidHom y) = y := by
          rw [WhiteheadGroup.map_map, show ψ.symm.toMonoidHom.comp ψ.toMonoidHom =
            MonoidHom.id _ from MonoidHom.ext fun a => ψ.symm_apply_apply a,
            WhiteheadGroup.map_id]
        rw [← h1, WhiteheadGroup.freeAbelian_eq_zero r (WhiteheadGroup.map ψ.toMonoidHom y),
          map_zero]
      exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩
    exact SmoothCobordism.sCobordism hm c hh x hWh
  obtain ⟨Φ, -, -, h1⟩ := prod
  let := Novikov.EndCollar.chartedSpace (regionChart c₀ c₁) (mem_regionChart_source c₀ c₁ hsub)
  let Ψ : Diffeomorph (cobordismModel (m + 1)) (cobordismModel (m + 1))
    (thicken c₀.S × unitInterval) (region c₀ c₁) ∞ := Φ
  set ι : c₀.S → thicken c₀.S := fun p => (⟨p, mem_univ _⟩ : (univ : Set c₀.S)) with hι
  have hιs : ContMDiff (closedModel (m + 1)) (manifoldModel (m + 1)) ∞ ι :=
    contMDiffOn_univ.1 (contMDiffOn_of_val (fun x : (univ : Set c₀.S) => sliceChart c₀.S x.1)
      (fun x => mem_sliceChart_source c₀.S x.1) (g := ι) contMDiffOn_id)
  have hF : ∀ p, ∃ q : c₁.S, (Ψ (ι p, 1) : W) = c₁.map (q, 0) := fun p => by
    have h : Ψ (ι p, 1) ∈ range (regionCobordism c₀ c₁ hsub hc).upper :=
      h1 ▸ mem_range_self (ι p)
    obtain ⟨q, hq⟩ := h
    exact ⟨q.1, (congrArg Subtype.val hq).symm⟩
  choose F hF using hF
  have hH : ∀ q : c₁.S, ∃ p : c₀.S, (Ψ (ι p, 1) : W) = c₁.map (q, 0) := fun q => by
    have h : (regionCobordism c₀ c₁ hsub hc).upper (⟨q, mem_univ _⟩ : (univ : Set c₁.S)) ∈
        range fun x => Φ (x, 1) :=
      h1.symm ▸ mem_range_self _
    obtain ⟨p, hp⟩ := h
    exact ⟨(p : (univ : Set c₀.S)).1, congrArg Subtype.val hp⟩
  choose H hH using hH
  have inj : ∀ p p' : c₀.S, (Ψ (ι p, 1) : W) = Ψ (ι p', 1) → p = p' := fun p p' h =>
    congrArg (fun z : thicken c₀.S × unitInterval => (z.1 : (univ : Set c₀.S)).1)
      (Ψ.injective (Subtype.ext h))
  have HFid : ∀ p, H (F p) = p := fun p => inj _ _ ((hH (F p)).trans (hF p).symm)
  have FHid : ∀ q, F (H q) = q := fun q =>
    c₁.injective_level ((hF (H q)).symm.trans (hH q))
  have Gs : ContMDiff (closedModel (m + 1)) (closedModel (m + 2)) ∞
      fun p => (Ψ (ι p, 1) : W) :=
    (contMDiff_val (regionChart c₀ c₁) (mem_regionChart_source c₀ c₁ hsub)).comp
      (Ψ.contMDiff.comp (hιs.prodMk contMDiff_const))
  have Fc : Continuous F := by
    refine (c₁.smooth.isOpenEmbedding.isEmbedding.comp
      (isEmbedding_prodMkLeft (0 : ℝ))).continuous_iff.2 ?_
    exact Gs.continuous.congr hF
  have Fs : ContMDiff (closedModel (m + 1)) (closedModel (m + 1)) ∞ F := by
    have h : ContMDiff (closedModel (m + 1)) ((closedModel (m + 1)).prod 𝓘(ℝ, ℝ)) ∞
        fun p => (F p, (0 : ℝ)) :=
      contMDiff_of_comp_isLocalDiffeomorph c₁.smooth.isLocalDiffeomorph
        (Fc.prodMk continuous_const) (Gs.congr fun p => (hF p).symm)
    exact contMDiff_fst.comp h
  have Hs : ContMDiff (closedModel (m + 1)) (closedModel (m + 1)) ∞ H := by
    have val : ContMDiff (closedModel (m + 1)) (closedModel (m + 2)) ∞
        fun q => c₁.map (q, 0) :=
      c₁.smooth.isLocalDiffeomorph.contMDiff.comp (contMDiff_id.prodMk contMDiff_const)
    have mem : ∀ q, c₁.map (q, 0) ∈ region c₀ c₁ := fun q => level_upper_mem c₀ c₁ hsub q
    let ρ : c₁.S → region c₀ c₁ := fun q => ⟨c₁.map (q, 0), mem q⟩
    have ρs : ContMDiff (closedModel (m + 1)) (cobordismModel (m + 1)) ∞ ρ :=
      contMDiffOn_univ.1 (contMDiffOn_of_val (regionChart c₀ c₁)
        (mem_regionChart_source c₀ c₁ hsub) (g := ρ) val.contMDiffOn)
    have e : H = fun q => ((Ψ.symm (ρ q)).1 : (univ : Set c₀.S)).1 := by
      funext q
      have h : Ψ (ι (H q), 1) = ρ q := Subtype.ext (hH q)
      rw [← h, Ψ.symm_apply_apply]
    rw [e]
    exact (contMDiff_thicken_val c₀.S).comp (contMDiff_fst.comp (Ψ.symm.contMDiff.comp ρs))
  let ed : c₀.S ≃ c₁.S := ⟨F, H, HFid, FHid⟩
  exact ⟨{ toEquiv := ed, contMDiff_toFun := Fs, contMDiff_invFun := Hs }⟩

end Cuts

theorem isLocalDiffeomorphAt_of_pullbackCharts {E M X : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [TopologicalSpace X] {f : X → M} (hf : IsLocalHomeomorph f) (x : X) :
    letI := pullbackChartedSpace (H := E) hf
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f x := by
  let _ := pullbackChartedSpace (H := E) hf
  have : HasGroupoid X (contDiffGroupoid ∞ 𝓘(ℝ, E)) :=
    hasGroupoid_pullback (H := E) hf _
  have := IsManifold.mk' 𝓘(ℝ, E) ∞ X
  set s := localSheet hf x with hs
  set c := chartAt E (f x) with hc
  have hsf : ⇑s = f := localSheet_coe hf x
  set e := s.trans c with he
  have hmax : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ X :=
    IsManifold.subset_maximalAtlas ⟨x, rfl⟩
  have cmax : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, E) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (f x)
  have h₁ := contMDiffOn_of_mem_maximalAtlas hmax
  have h₂ := contMDiffOn_symm_of_mem_maximalAtlas hmax
  have h₃ := contMDiffOn_of_mem_maximalAtlas cmax
  have h₄ := contMDiffOn_symm_of_mem_maximalAtlas cmax
  have src : ∀ w ∈ e.source, w ∈ s.source ∧ f w ∈ c.source := fun w hw =>
    ⟨hw.1, hsf ▸ hw.2⟩
  have ev : ∀ w, e w = c (f w) := fun w => by
    change c (s w) = c (f w)
    rw [hsf]
  let Φ : PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) X M ∞ :=
    { toFun := f
      invFun := s.symm
      source := e.source
      target := s.target ∩ c.source
      map_source' := fun w hw => ⟨hsf ▸ s.map_source (src w hw).1, (src w hw).2⟩
      map_target' := fun b hb => by
        have h : f (s.symm b) = b := by
          rw [← hsf]
          exact s.right_inv hb.1
        refine ⟨s.map_target hb.1, ?_⟩
        change s (s.symm b) ∈ c.source
        rw [s.right_inv hb.1]
        exact hb.2
      left_inv' := fun w hw => by
        rw [← hsf]
        exact s.left_inv (src w hw).1
      right_inv' := fun b hb => by
        rw [← hsf]
        exact s.right_inv hb.1
      open_source := e.open_source
      open_target := s.open_target.inter c.open_source
      contMDiffOn_toFun := by
        refine (h₄.comp h₁ fun w hw => ?_).congr fun w hw => ?_
        · change e w ∈ c.target
          rw [ev]
          exact c.map_source (src w hw).2
        · change f w = c.symm (e w)
          rw [ev, c.left_inv (src w hw).2]
      contMDiffOn_invFun := by
        refine (h₂.comp (h₃.mono fun b (hb : b ∈ s.target ∩ c.source) => hb.2)
          fun b hb => ?_).congr fun b hb => ?_
        · change c b ∈ e.target
          refine ⟨c.map_source hb.2, ?_⟩
          change c.symm (c b) ∈ s.target
          rw [c.left_inv hb.2]
          exact hb.1
        · change s.symm b = s.symm (c.symm (c b))
          rw [c.left_inv hb.2] }
  refine Φ.isLocalDiffeomorphAt _ _ _ ⟨mem_localSheet_source hf x, ?_⟩
  change s x ∈ c.source
  rw [hsf]
  exact mem_chart_source E (f x)

theorem exists_linearEquiv_apply_eq_last {n : ℕ} (δ : (Fin (n + 1) → ℤ) →ₗ[ℤ] ℤ)
    (w : Fin (n + 1) → ℤ) (hw : δ w = 1) :
    ∃ M : (Fin (n + 1) → ℤ) ≃ₗ[ℤ] (Fin (n + 1) → ℤ), ∀ v, δ (M v) = v (Fin.last n) := by
  have mem : ∀ v, v - δ v • w ∈ LinearMap.ker δ := fun v => by
    rw [LinearMap.mem_ker, map_sub, map_smul, hw, smul_eq_mul, mul_one, sub_self]
  have key : ∀ (a : LinearMap.ker δ) (t : ℤ), δ ((a : Fin (n + 1) → ℤ) + t • w) = t :=
    fun a t => by
      rw [map_add, map_smul, hw, LinearMap.mem_ker.1 a.2, zero_add, smul_eq_mul, mul_one]
  let e : (LinearMap.ker δ × ℤ) ≃ₗ[ℤ] (Fin (n + 1) → ℤ) :=
    { toFun := fun p => (p.1 : Fin (n + 1) → ℤ) + p.2 • w
      map_add' := fun p q => by
        simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
        abel
      map_smul' := fun c p => by
        simp only [Prod.smul_fst, Prod.smul_snd, Submodule.coe_smul, smul_eq_mul, mul_smul,
          RingHom.id_apply, smul_add]
      invFun := fun v => (⟨v - δ v • w, mem v⟩, δ v)
      left_inv := fun p => Prod.ext (Subtype.ext (by
        change (p.1 : Fin (n + 1) → ℤ) + p.2 • w - δ ((p.1 : Fin (n + 1) → ℤ) + p.2 • w) • w = p.1
        rw [key, add_sub_cancel_right])) (key p.1 p.2)
      right_inv := fun v => sub_add_cancel v (δ v • w) }
  have rank : Module.finrank ℤ (LinearMap.ker δ) = n := by
    have h := e.finrank_eq
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun] at h
    omega
  let b := Module.finBasisOfFinrankEq ℤ (LinearMap.ker δ) rank
  let split : (Fin (n + 1) → ℤ) ≃ₗ[ℤ] (Fin n → ℤ) × ℤ :=
    { toFun := fun v => (Fin.init v, v (Fin.last n))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := Fin.snoc_init_self
      right_inv := fun p => Prod.ext (Fin.init_snoc (α := fun _ => ℤ) _ _)
        (Fin.snoc_last (α := fun _ => ℤ) _ _) }
  exact ⟨split.trans ((b.equivFun.symm.prodCongr (LinearEquiv.refl ℤ ℤ)).trans e), fun v =>
    key _ _⟩

def torusLinear {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) (z : UnitAddTorus (Fin b)) :
    UnitAddTorus (Fin a) :=
  fun i => ∑ j, A i j • z j

theorem torusLinear_projection {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) (x : Fin b → ℝ) :
    torusLinear A (torusProjection b x) =
      torusProjection a ((A.map (Int.cast : ℤ → ℝ)).mulVec x) := by
  funext i
  change ∑ j, A i j • (x j : UnitAddCircle) = ((∑ j, (A i j : ℝ) * x j : ℝ) : UnitAddCircle)
  rw [← QuotientAddGroup.mk'_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← zsmul_eq_mul, map_zsmul]
  rfl

theorem torusLinear_leftInverse {a : ℕ} {A B : Matrix (Fin a) (Fin a) ℤ} (h : A * B = 1)
    (z : UnitAddTorus (Fin a)) : torusLinear A (torusLinear B z) = z := by
  obtain ⟨x, rfl⟩ : ∃ x : Fin a → ℝ, torusProjection a x = z := by
    choose x hx using fun i => QuotientAddGroup.mk_surjective (z i)
    exact ⟨x, funext hx⟩
  rw [torusLinear_projection, torusLinear_projection, Matrix.mulVec_mulVec]
  have e : A.map (Int.cast : ℤ → ℝ) * B.map (Int.cast : ℤ → ℝ) = 1 := by
    change A.map (Int.castRingHom ℝ) * B.map (Int.castRingHom ℝ) = 1
    rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [e, Matrix.one_mulVec]

theorem torusProjection_surjective (n : ℕ) : Surjective (torusProjection n) := fun z => by
  choose x hx using fun i => QuotientAddGroup.mk_surjective (z i)
  exact ⟨x, funext hx⟩

theorem contMDiff_torusLinear {a b : ℕ} (A : Matrix (Fin a) (Fin b) ℤ) :
    ContMDiff 𝓘(ℝ, Fin b → ℝ) 𝓘(ℝ, Fin a → ℝ) ∞ (torusLinear A) := by
  refine contMDiff_of_comp_surjective_isLocalDiffeomorph (isLocalDiffeomorph_torusProjection b)
    (torusProjection_surjective b) ?_
  have l : ContDiff ℝ ∞ fun x : Fin b → ℝ => (A.map (Int.cast : ℤ → ℝ)).mulVec x :=
    (Matrix.mulVecLin (A.map (Int.cast : ℤ → ℝ))).toContinuousLinearMap.contDiff
  exact ((isLocalDiffeomorph_torusProjection a).contMDiff.comp l.contMDiff).congr fun x =>
    torusLinear_projection A x

def torusLinearDiffeomorph {a : ℕ} (M : (Fin a → ℤ) ≃ₗ[ℤ] (Fin a → ℤ)) :
    Diffeomorph 𝓘(ℝ, Fin a → ℝ) 𝓘(ℝ, Fin a → ℝ) (UnitAddTorus (Fin a)) (UnitAddTorus (Fin a))
      ∞ where
  toFun := torusLinear (LinearMap.toMatrix' M.toLinearMap)
  invFun := torusLinear (LinearMap.toMatrix' M.symm.toLinearMap)
  left_inv := torusLinear_leftInverse (by
    rw [← LinearMap.toMatrix'_comp, M.symm_comp, LinearMap.toMatrix'_id])
  right_inv := torusLinear_leftInverse (by
    rw [← LinearMap.toMatrix'_comp, M.comp_symm, LinearMap.toMatrix'_id])
  contMDiff_toFun := contMDiff_torusLinear _
  contMDiff_invFun := contMDiff_torusLinear _

def torusSnoc (n : ℕ) :
    UnitAddTorus (Fin n) × UnitAddTorus (Fin 1) ≃ₜ UnitAddTorus (Fin (n + 1)) where
  toFun p := Fin.snoc (α := fun _ => UnitAddCircle) p.1 (p.2 0)
  invFun w := (Fin.init w, fun _ => w (Fin.last n))
  left_inv p := Prod.ext (Fin.init_snoc (α := fun _ => UnitAddCircle) _ _) (funext fun i => by
    rw [Subsingleton.elim i 0]
    exact Fin.snoc_last (α := fun _ => UnitAddCircle) _ _)
  right_inv w := Fin.snoc_init_self w
  continuous_toFun := continuous_pi fun i => by
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]
      exact (continuous_apply 0).comp continuous_snd
    · simp only [Fin.snoc_castSucc]
      exact (continuous_apply j).comp continuous_fst
  continuous_invFun := (continuous_pi fun i => continuous_apply i.castSucc).prodMk
    (continuous_pi fun _ => continuous_apply _)

def torusAppendModel (n : ℕ) : ((Fin n → ℝ) × (Fin 1 → ℝ)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
  ((LinearEquiv.sumArrowLequivProdArrow (Fin n) (Fin 1) ℝ ℝ).symm.trans
    (LinearEquiv.funCongrLeft ℝ ℝ finSumFinEquiv.symm)).toContinuousLinearEquiv

def torusLineModel (n : ℕ) : ((Fin n → ℝ) × ℝ) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
  ((ContinuousLinearEquiv.refl ℝ (Fin n → ℝ)).prodCongr
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm).trans (torusAppendModel n)

theorem eq_of_coe_eq_zero {X : Type*} [TopologicalSpace X] [PreconnectedSpace X] {f : X → ℝ}
    (hf : Continuous f) (h : ∀ x, (f x : UnitAddCircle) = 0) (x y : X) : f x = f y := by
  have e := (AddCircle.isCoveringMap_coe (1 : ℝ)).eq_of_comp_eq hf
    (continuous_const (y := f y)) (funext fun z => (h z).trans (h y).symm) y rfl
  exact congrFun e x

theorem exists_lift_unitAddCircle {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]
    [LocallyPathConnectedSpace X] (f : C(X, UnitAddCircle)) :
    ∃ g : C(X, ℝ), ∀ x, (g x : UnitAddCircle) = f x := by
  obtain ⟨x⟩ : Nonempty X := PathConnectedSpace.nonempty
  obtain ⟨e, he⟩ := QuotientAddGroup.mk_surjective (f x)
  obtain ⟨g, ⟨-, hg⟩, -⟩ :=
    (AddCircle.isCoveringMap_coe (1 : ℝ)).existsUnique_continuousMap_lifts f x e he
  exact ⟨g, congrFun hg⟩

theorem exists_diffeomorph_torus_cover_of_succ (n : ℕ) (hn : 6 ≤ n)
    (H : ∀ (σ : Type) [TopologicalSpace σ] [T2Space σ] [SecondCountableTopology σ]
      [CompactSpace σ] [ChartedSpace (Fin (n + 1) → ℝ) σ]
      [IsManifold 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ σ]
      (h : ContinuousMap.HomotopyEquiv σ (UnitAddTorus (Fin (n + 1)))),
      ∃ (k : ℕ) (hk : k ≠ 0),
        letI := pullbackChartedSpace (H := Fin (n + 1) → ℝ)
          (isLocalHomeomorph_pullback_fst (f := ⇑h.toFun) h.toFun.continuous
            (isLocalHomeomorph_torusCovering (n + 1) hk))
        Nonempty (UnitAddTorus (Fin (n + 1)) ≃ₘ⟮𝓘(ℝ, Fin (n + 1) → ℝ),
          𝓘(ℝ, Fin (n + 1) → ℝ)⟯ Function.Pullback h.toFun (torusCovering (n + 1) k)))
    (τ : Type) [TopologicalSpace τ] [T2Space τ] [SecondCountableTopology τ] [CompactSpace τ]
    [ChartedSpace (Fin n → ℝ) τ] [IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ τ]
    (h : ContinuousMap.HomotopyEquiv τ (UnitAddTorus (Fin n))) :
    ∃ (k : ℕ) (hk : k ≠ 0),
      letI := pullbackChartedSpace (H := Fin n → ℝ)
        (isLocalHomeomorph_pullback_fst (f := ⇑h.toFun) h.toFun.continuous
          (isLocalHomeomorph_torusCovering n hk))
      Nonempty (UnitAddTorus (Fin n) ≃ₘ⟮𝓘(ℝ, Fin n → ℝ), 𝓘(ℝ, Fin n → ℝ)⟯
        Function.Pullback h.toFun (torusCovering n k)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  let σ := ProductModel (torusAppendModel (m + 1)) τ (UnitAddTorus (Fin 1))
  let hσ : ContinuousMap.HomotopyEquiv σ (UnitAddTorus (Fin (m + 2))) :=
    (h.prodCongr (ContinuousMap.HomotopyEquiv.refl (UnitAddTorus (Fin 1)))).trans
      (torusSnoc (m + 1)).toHomotopyEquiv
  obtain ⟨k, hk, hD⟩ := H σ hσ
  refine ⟨k, hk, ?_⟩
  let lP := isLocalHomeomorph_pullback_fst (f := ⇑hσ.toFun) hσ.toFun.continuous
    (isLocalHomeomorph_torusCovering (m + 2) hk)
  let lT := isLocalHomeomorph_pullback_fst (f := ⇑h.toFun) h.toFun.continuous
    (isLocalHomeomorph_torusCovering (m + 1) hk)
  let := pullbackChartedSpace (H := Fin (m + 2) → ℝ) lP
  let := pullbackChartedSpace (H := Fin (m + 1) → ℝ) lT
  obtain ⟨D⟩ := hD
  set P := Function.Pullback hσ.toFun (torusCovering (m + 2) k) with hP
  set T := Function.Pullback h.toFun (torusCovering (m + 1) k) with hT
  have : HasGroupoid P (contDiffGroupoid ∞ 𝓘(ℝ, Fin (m + 2) → ℝ)) := hasGroupoid_pullback lP _
  have : IsManifold 𝓘(ℝ, Fin (m + 2) → ℝ) ∞ P := IsManifold.mk' _ _ _
  have : HasGroupoid T (contDiffGroupoid ∞ 𝓘(ℝ, Fin (m + 1) → ℝ)) := hasGroupoid_pullback lT _
  have : IsManifold 𝓘(ℝ, Fin (m + 1) → ℝ) ∞ T := IsManifold.mk' _ _ _
  have : CompactSpace T := isCompact_iff_compactSpace.1 (isClosed_eq
    (h.toFun.continuous.comp continuous_fst)
    ((continuous_nsmul k).comp continuous_snd)).isCompact
  have : SecondCountableTopology T :=
    (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding (fun w : T => w.1)).secondCountableTopology
  have prP : IsLocalDiffeomorph 𝓘(ℝ, Fin (m + 2) → ℝ) 𝓘(ℝ, Fin (m + 2) → ℝ) ∞
      (Function.Pullback.fst : P → σ) := fun x =>
    isLocalDiffeomorphAt_of_pullbackCharts (E := Fin (m + 2) → ℝ) lP x
  have prT : IsLocalDiffeomorph 𝓘(ℝ, Fin (m + 1) → ℝ) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞
      (Function.Pullback.fst : T → τ) := fun x =>
    isLocalDiffeomorphAt_of_pullbackCharts (E := Fin (m + 1) → ℝ) lT x
  have prPc : Continuous (Function.Pullback.fst : P → σ) := prP.contMDiff.continuous
  have prTc : Continuous (Function.Pullback.fst : T → τ) := prT.contMDiff.continuous
  have sndP : Continuous fun w : P => w.1.2 := continuous_snd.comp continuous_subtype_val
  have sndT : Continuous fun w : T => w.1.2 := continuous_snd.comp continuous_subtype_val
  have hover : ∀ (t : T) (φ : UnitAddTorus (Fin 1)),
      hσ (t.fst, k • φ) = torusCovering (m + 2) k (torusSnoc (m + 1) (t.1.2, φ)) := by
    intro t φ
    change Fin.snoc (α := fun _ => UnitAddCircle) (h t.fst) ((k • φ) 0) =
      k • Fin.snoc (α := fun _ => UnitAddCircle) t.1.2 (φ 0)
    rw [show h t.fst = k • t.1.2 from t.2]
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Pi.smul_apply, Fin.snoc_last]
    · simp only [Pi.smul_apply, Fin.snoc_castSucc]
  have hunder : ∀ w : P, h w.fst.1 = torusCovering (m + 1) k (Fin.init w.1.2) ∧
      w.fst.2 = torusCovering 1 k fun _ => w.1.2 (Fin.last (m + 1)) := by
    intro w
    have e : Fin.snoc (α := fun _ => UnitAddCircle) (h w.fst.1) (w.fst.2 0) = k • w.1.2 := w.2
    refine ⟨funext fun j => ?_, funext fun i => ?_⟩
    · have := congrFun e j.castSucc
      rwa [Fin.snoc_castSucc] at this
    · have := congrFun e (Fin.last (m + 1))
      rw [Fin.snoc_last] at this
      rw [Subsingleton.elim i 0]
      exact this
  let Θ : (T × UnitAddTorus (Fin 1)) ≃ P :=
    { toFun := fun q => ⟨((q.1.fst, k • q.2), torusSnoc (m + 1) (q.1.1.2, q.2)), hover q.1 q.2⟩
      invFun := fun w => (⟨(w.fst.1, Fin.init w.1.2), (hunder w).1⟩,
        fun _ => w.1.2 (Fin.last (m + 1)))
      left_inv := fun q => by
        refine Prod.ext (Subtype.ext (Prod.ext rfl ?_)) (funext fun i => ?_)
        · exact Fin.init_snoc (α := fun _ => UnitAddCircle) _ _
        · rw [Subsingleton.elim i 0]
          exact Fin.snoc_last (α := fun _ => UnitAddCircle) _ _
      right_inv := fun w => by
        refine Subtype.ext (Prod.ext (Prod.ext rfl (hunder w).2.symm) ?_)
        exact Fin.snoc_init_self (α := fun _ => UnitAddCircle) w.1.2 }
  let j := productModelDiffeomorph (torusAppendModel (m + 1)) τ (UnitAddTorus (Fin 1))
  have Θs : ContMDiff ((𝓘(ℝ, Fin (m + 1) → ℝ)).prod 𝓘(ℝ, Fin 1 → ℝ))
      𝓘(ℝ, Fin (m + 2) → ℝ) ∞ Θ := by
    refine contMDiff_of_comp_isLocalDiffeomorph prP ?_ ?_
    · refine Continuous.subtype_mk ?_ _
      exact ((prTc.comp continuous_fst).prodMk ((continuous_nsmul k).comp continuous_snd)).prodMk
        ((torusSnoc (m + 1)).continuous.comp ((sndT.comp continuous_fst).prodMk continuous_snd))
    · exact j.contMDiff.comp ((prT.contMDiff.comp contMDiff_fst).prodMk
        ((isLocalDiffeomorph_torusCovering 1 hk).contMDiff.comp contMDiff_snd))
  have Θi : ContMDiff 𝓘(ℝ, Fin (m + 2) → ℝ)
      ((𝓘(ℝ, Fin (m + 1) → ℝ)).prod 𝓘(ℝ, Fin 1 → ℝ)) ∞ Θ.symm := by
    have b : ContMDiff 𝓘(ℝ, Fin (m + 2) → ℝ)
        ((𝓘(ℝ, Fin (m + 1) → ℝ)).prod 𝓘(ℝ, Fin 1 → ℝ)) ∞
        fun w : P => j.symm w.fst := j.symm.contMDiff.comp prP.contMDiff
    refine ContMDiff.prodMk ?_ ?_
    · have b₁ : ContMDiff 𝓘(ℝ, Fin (m + 2) → ℝ) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞
          fun w : P => (j.symm w.fst).1 := contMDiff_fst.comp b
      refine contMDiff_of_comp_isLocalDiffeomorph prT ?_ b₁
      exact Continuous.subtype_mk ((continuous_fst.comp prPc).prodMk
        (continuous_pi fun i : Fin (m + 1) => (continuous_apply i.castSucc).comp sndP)) _
    · exact contMDiff_of_comp_isLocalDiffeomorph (isLocalDiffeomorph_torusCovering 1 hk)
        (continuous_pi fun _ => (continuous_apply _).comp sndP)
        ((contMDiff_snd.comp b).congr fun w => (hunder w).2.symm)
  let Θd : Diffeomorph ((𝓘(ℝ, Fin (m + 1) → ℝ)).prod 𝓘(ℝ, Fin 1 → ℝ))
      𝓘(ℝ, Fin (m + 2) → ℝ) (T × UnitAddTorus (Fin 1)) P ∞ :=
    { toEquiv := Θ
      contMDiff_toFun := Θs
      contMDiff_invFun := Θi }
  let D₁ := D.trans Θd.symm
  have π₂ := isLocalDiffeomorph_torusProjection (m + 2)
  have π₁ := isLocalDiffeomorph_torusProjection 1
  obtain ⟨g, hg⟩ := exists_lift_unitAddCircle
    ⟨fun x : Fin (m + 2) → ℝ => (D₁ (torusProjection (m + 2) x)).2 0,
      (continuous_apply 0).comp (continuous_snd.comp
        (D₁.continuous.comp π₂.contMDiff.continuous))⟩
  have gs : ContDiff ℝ ∞ g := by
    have G : ContMDiff 𝓘(ℝ, Fin (m + 2) → ℝ) 𝓘(ℝ, Fin 1 → ℝ) ∞
        fun (x : Fin (m + 2) → ℝ) (_ : Fin 1) => g x := by
      refine contMDiff_of_comp_isLocalDiffeomorph π₁ (continuous_pi fun _ => g.continuous) ?_
      refine (contMDiff_snd.comp (D₁.contMDiff.comp π₂.contMDiff)).congr fun x => ?_
      funext i
      rw [Subsingleton.elim i 0]
      exact hg x
    exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 => ℝ) 0).contDiff.comp G.contDiff
  have period : ∀ (v : Fin (m + 2) → ℤ) (x : Fin (m + 2) → ℝ),
      torusProjection (m + 2) (x + fun i => (v i : ℝ)) = torusProjection (m + 2) x := by
    intro v x
    funext i
    change ((x i + v i : ℝ) : UnitAddCircle) = (x i : UnitAddCircle)
    rw [AddCircle.coe_add, add_eq_left, AddCircle.coe_eq_zero_iff]
    exact ⟨v i, by rw [zsmul_eq_mul, mul_one]⟩
  have shift : ∀ (v : Fin (m + 2) → ℤ) (x : Fin (m + 2) → ℝ),
      g (x + fun i => (v i : ℝ)) - g x = g (0 + fun i => (v i : ℝ)) - g 0 := by
    intro v x
    refine eq_of_coe_eq_zero (f := fun x => g (x + fun i => (v i : ℝ)) - g x)
      ((g.continuous.comp (continuous_id.add continuous_const)).sub g.continuous)
      (fun y => ?_) x 0
    rw [AddCircle.coe_sub, hg, hg]
    change (D₁ (torusProjection (m + 2) (y + fun i => (v i : ℝ)))).2 0 -
      (D₁ (torusProjection (m + 2) y)).2 0 = 0
    rw [period, sub_self]
  have integral : ∀ v : Fin (m + 2) → ℤ, ∃ d : ℤ,
      (d : ℝ) = g (0 + fun i => (v i : ℝ)) - g 0 := by
    intro v
    have e : ((g (0 + fun i => (v i : ℝ)) - g 0 : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub, hg, hg]
      change (D₁ (torusProjection (m + 2) (0 + fun i => (v i : ℝ)))).2 0 -
        (D₁ (torusProjection (m + 2) 0)).2 0 = 0
      rw [period, sub_self]
    obtain ⟨d, hd⟩ := (AddCircle.coe_eq_zero_iff 1).1 e
    exact ⟨d, by rw [← hd, zsmul_eq_mul, mul_one]⟩
  choose δ₀ hδ₀ using integral
  have move : ∀ (v : Fin (m + 2) → ℤ) (x : Fin (m + 2) → ℝ),
      g (x + fun i => (v i : ℝ)) = g x + δ₀ v := by
    intro v x
    rw [hδ₀, ← shift v x]
    ring
  have addδ : ∀ v v', δ₀ (v + v') = δ₀ v + δ₀ v' := by
    intro v v'
    have e : (0 + fun i => ((v + v') i : ℝ)) =
        ((0 + fun i => (v i : ℝ)) + fun i => (v' i : ℝ) : Fin (m + 2) → ℝ) := by
      funext i
      simp only [Pi.add_apply, Pi.zero_apply, Int.cast_add]
      ring
    have c : (δ₀ (v + v') : ℝ) = δ₀ v + δ₀ v' := by
      rw [hδ₀ (v + v'), e, move, move]
      ring
    exact_mod_cast c
  let δ : (Fin (m + 2) → ℤ) →ₗ[ℤ] ℤ := (AddMonoidHom.mk' δ₀ addδ).toIntLinearMap
  obtain ⟨w, hw⟩ : ∃ w, δ w = 1 := by
    let t₀ : T := (D₁ 0).1
    let line : C(ℝ, UnitAddTorus (Fin (m + 2))) :=
      ⟨fun u => D₁.symm (t₀, fun _ => (u : UnitAddCircle)), D₁.symm.continuous.comp
        (continuous_const.prodMk (continuous_pi fun _ => AddCircle.continuous_mk' 1))⟩
    choose s hs using fun i => exists_lift_unitAddCircle
      ⟨fun u => line u i, (continuous_apply i).comp line.continuous⟩
    let S : ℝ → Fin (m + 2) → ℝ := fun u i => s i u
    have Sc : Continuous S := continuous_pi fun i => (s i).continuous
    have πS : ∀ u, torusProjection (m + 2) (S u) = line u := fun u => funext fun i => hs i u
    have ends : ∀ i, ∃ d : ℤ, (d : ℝ) = S 1 i - S 0 i := by
      intro i
      have e : ((S 1 i - S 0 i : ℝ) : UnitAddCircle) = 0 := by
        have l : line 1 = line 0 := by
          change D₁.symm (t₀, fun _ => ((1 : ℝ) : UnitAddCircle)) =
            D₁.symm (t₀, fun _ => ((0 : ℝ) : UnitAddCircle))
          rw [AddCircle.coe_period, AddCircle.coe_zero]
        rw [AddCircle.coe_sub, sub_eq_zero]
        exact (hs i 1).trans ((congrFun l i).trans (hs i 0).symm)
      obtain ⟨d, hd⟩ := (AddCircle.coe_eq_zero_iff 1).1 e
      exact ⟨d, by rw [← hd, zsmul_eq_mul, mul_one]⟩
    choose w hw using ends
    have e₁ : S 1 = S 0 + fun i => (w i : ℝ) := funext fun i => by
      rw [Pi.add_apply, hw]
      ring
    have c : ∀ u, ((g (S u) - u : ℝ) : UnitAddCircle) = 0 := by
      intro u
      rw [AddCircle.coe_sub, hg]
      change (D₁ (torusProjection (m + 2) (S u))).2 0 - (u : UnitAddCircle) = 0
      rw [πS]
      change (D₁ (D₁.symm (t₀, fun _ => (u : UnitAddCircle)))).2 0 - (u : UnitAddCircle) = 0
      rw [D₁.apply_symm_apply, sub_self]
    have one := eq_of_coe_eq_zero (f := fun u => g (S u) - u)
      ((g.continuous.comp Sc).sub continuous_id) c 1 0
    rw [e₁, move] at one
    refine ⟨w, ?_⟩
    change δ₀ w = 1
    have r : (δ₀ w : ℝ) = 1 := by linarith
    exact_mod_cast r
  obtain ⟨M, hM⟩ := exists_linearEquiv_apply_eq_last δ w hw
  let A := torusLinearDiffeomorph M
  let D₂ := A.trans D₁
  let N : Matrix (Fin (m + 2)) (Fin (m + 2)) ℝ :=
    (LinearMap.toMatrix' M.toLinearMap).map (Int.cast : ℤ → ℝ)
  have Nint : ∀ v : Fin (m + 2) → ℤ,
      N.mulVec (fun i => (v i : ℝ)) = fun i => (M v i : ℝ) := by
    intro v
    have e := RingHom.map_mulVec (Int.castRingHom ℝ) (LinearMap.toMatrix' M.toLinearMap) v
    funext i
    refine (e i).symm.trans ?_
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  have A_proj : ∀ x, A (torusProjection (m + 2) x) = torusProjection (m + 2) (N.mulVec x) :=
    fun x => torusLinear_projection _ x
  let u₀ : (Fin (m + 2) → ℝ) → ℝ := fun x => g (N.mulVec x) - x (Fin.last (m + 1))
  have u₀s : ContDiff ℝ ∞ u₀ :=
    (gs.comp (Matrix.mulVecLin N).toContinuousLinearMap.contDiff).sub
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 2) => ℝ) (Fin.last (m + 1))).contDiff)
  have u₀per : ∀ (v : Fin (m + 2) → ℤ) (x : Fin (m + 2) → ℝ),
      u₀ (x + fun i => (v i : ℝ)) = u₀ x := by
    intro v x
    have d : δ₀ (M v) = v (Fin.last (m + 1)) := hM v
    change g (N.mulVec (x + fun i => (v i : ℝ))) - (x (Fin.last (m + 1)) + v (Fin.last (m + 1))) =
      g (N.mulVec x) - x (Fin.last (m + 1))
    rw [Matrix.mulVec_add, Nint, move, d]
    ring
  let u : UnitAddTorus (Fin (m + 2)) → ℝ := fun z =>
    u₀ (surjInv (torusProjection_surjective (m + 2)) z)
  have uπ : ∀ x, u (torusProjection (m + 2) x) = u₀ x := by
    intro x
    set y := surjInv (torusProjection_surjective (m + 2)) (torusProjection (m + 2) x) with hy
    have e : torusProjection (m + 2) y = torusProjection (m + 2) x :=
      surjInv_eq (torusProjection_surjective (m + 2)) _
    have d : ∀ i, ∃ d : ℤ, (d : ℝ) = y i - x i := by
      intro i
      have c : ((y i - x i : ℝ) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_sub, sub_eq_zero]
        exact congrFun e i
      obtain ⟨d, hd⟩ := (AddCircle.coe_eq_zero_iff 1).1 c
      exact ⟨d, by rw [← hd, zsmul_eq_mul, mul_one]⟩
    choose d hd using d
    have ey : y = x + fun i => (d i : ℝ) := funext fun i => by
      rw [Pi.add_apply, hd]
      ring
    change u₀ y = u₀ x
    rw [ey, u₀per]
  have us : ContMDiff 𝓘(ℝ, Fin (m + 2) → ℝ) 𝓘(ℝ, ℝ) ∞ u :=
    contMDiff_of_comp_surjective_isLocalDiffeomorph π₂ (torusProjection_surjective _)
      (u₀s.contMDiff.congr uπ)
  have second : ∀ z, (D₂ z).2 = fun _ => (u z : UnitAddCircle) + z (Fin.last (m + 1)) := by
    intro z
    obtain ⟨x, rfl⟩ := torusProjection_surjective (m + 2) z
    funext i
    rw [Subsingleton.elim i 0, uπ]
    change (D₁ (A (torusProjection (m + 2) x))).2 0 =
      ((g (N.mulVec x) - x (Fin.last (m + 1)) : ℝ) : UnitAddCircle) +
        (x (Fin.last (m + 1)) : UnitAddCircle)
    rw [A_proj, ← AddCircle.coe_add, sub_add_cancel, hg]
    rfl
  let J : UnitAddTorus (Fin (m + 1)) × ℝ → UnitAddTorus (Fin (m + 2)) := fun p =>
    torusSnoc (m + 1) (p.1, fun _ => (p.2 : UnitAddCircle))
  have Js : ContMDiff ((𝓘(ℝ, Fin (m + 1) → ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin (m + 2) → ℝ) ∞ J := by
    intro p
    set c := _root_.Novikov.torusChart (n := m + 1) (_root_.Novikov.torusChartCenter p.1) with hc
    have cmax : c ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin (m + 1) → ℝ) ∞
        (UnitAddTorus (Fin (m + 1))) := IsManifold.subset_maximalAtlas ⟨_, rfl⟩
    have src : p.1 ∈ c.source := _root_.Novikov.mem_torusChart_source p.1
    have nhds : ∀ᶠ q : UnitAddTorus (Fin (m + 1)) × ℝ in 𝓝 p, q.1 ∈ c.source :=
      continuous_fst.continuousAt.eventually (c.open_source.mem_nhds src)
    have l : ContDiff ℝ ∞ fun a : (Fin (m + 1) → ℝ) × ℝ =>
        (Fin.snoc (α := fun _ => ℝ) a.1 a.2 : Fin (m + 2) → ℝ) := by
      refine contDiff_pi.2 fun i => ?_
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp only [Fin.snoc_last]
        exact contDiff_snd
      · simp only [Fin.snoc_castSucc]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => ℝ) j).contDiff.comp
          contDiff_fst
    have s₁ : ContMDiffAt ((𝓘(ℝ, Fin (m + 1) → ℝ)).prod 𝓘(ℝ, ℝ))
        𝓘(ℝ, Fin (m + 1) → ℝ) ∞ (fun q : UnitAddTorus (Fin (m + 1)) × ℝ => c q.1) p :=
      ((contMDiffOn_of_mem_maximalAtlas cmax).contMDiffAt (c.open_source.mem_nhds src)).comp p
        contMDiffAt_fst
    have s₂ := (π₂.contMDiff.comp l.contMDiff).contMDiffAt.comp p
      (s₁.prodMk_space contMDiffAt_snd)
    refine s₂.congr_of_eventuallyEq ?_
    filter_upwards [nhds] with q hq
    change Fin.snoc (α := fun _ => UnitAddCircle) q.1 (q.2 : UnitAddCircle) =
      torusProjection (m + 2) (Fin.snoc (α := fun _ => ℝ) (c q.1) q.2)
    have e : torusProjection (m + 1) (c q.1) = q.1 := c.left_inv hq
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [torusProjection, Fin.snoc_last]
    · simp only [torusProjection, Fin.snoc_castSucc]
      exact (congrFun e j).symm
  have inits : ContMDiff 𝓘(ℝ, Fin (m + 2) → ℝ) 𝓘(ℝ, Fin (m + 1) → ℝ) ∞
      fun z : UnitAddTorus (Fin (m + 2)) => (Fin.init z : UnitAddTorus (Fin (m + 1))) := by
    refine contMDiff_of_comp_surjective_isLocalDiffeomorph π₂ (torusProjection_surjective _) ?_
    have l : ContDiff ℝ ∞ fun x : Fin (m + 2) → ℝ => (Fin.init x : Fin (m + 1) → ℝ) :=
      contDiff_pi.2 fun i =>
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 2) => ℝ) i.castSucc).contDiff
    exact ((isLocalDiffeomorph_torusProjection (m + 1)).contMDiff.comp l.contMDiff).congr
      fun x => rfl
  have circle : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin 1 → ℝ) ∞
      fun r : ℝ => (fun _ => (r : UnitAddCircle) : UnitAddTorus (Fin 1)) := by
    have l : ContDiff ℝ ∞ fun r : ℝ => (fun _ => r : Fin 1 → ℝ) := contDiff_pi.2 fun _ => contDiff_id
    exact (π₁.contMDiff.comp l.contMDiff).congr fun r => rfl
  let E : (UnitAddTorus (Fin (m + 1)) × ℝ) ≃ (T × ℝ) :=
    { toFun := fun p => ((D₂ (J p)).1, p.2 + u (J p))
      invFun := fun q => (Fin.init (D₂.symm (q.1, fun _ => (q.2 : UnitAddCircle))),
        q.2 - u (D₂.symm (q.1, fun _ => (q.2 : UnitAddCircle))))
      left_inv := fun p => by
        have e : D₂.symm ((D₂ (J p)).1, fun _ => ((p.2 + u (J p) : ℝ) : UnitAddCircle)) = J p := by
          have s : (D₂ (J p)).2 = fun _ => ((p.2 + u (J p) : ℝ) : UnitAddCircle) := by
            rw [second]
            funext i
            rw [AddCircle.coe_add, add_comm]
            exact congrArg (· + (u (J p) : UnitAddCircle))
              (Fin.snoc_last (α := fun _ => UnitAddCircle) _ _)
          rw [← s, Prod.mk.eta, D₂.symm_apply_apply]
        dsimp only
        rw [e]
        exact Prod.ext (Fin.init_snoc (α := fun _ => UnitAddCircle) _ _) (add_sub_cancel_right _ _)
      right_inv := fun q => by
        set z := D₂.symm (q.1, fun _ => (q.2 : UnitAddCircle)) with hz
        have D : D₂ z = (q.1, fun _ => (q.2 : UnitAddCircle)) := D₂.apply_symm_apply _
        have l : z (Fin.last (m + 1)) = ((q.2 - u z : ℝ) : UnitAddCircle) := by
          have s : (u z : UnitAddCircle) + z (Fin.last (m + 1)) = (q.2 : UnitAddCircle) :=
            congrFun ((second z).symm.trans (congrArg Prod.snd D)) 0
          rw [AddCircle.coe_sub, ← s, add_sub_cancel_left]
        have e : J (Fin.init z, q.2 - u z) = z := by
          change Fin.snoc (α := fun _ => UnitAddCircle) (Fin.init z)
            ((q.2 - u z : ℝ) : UnitAddCircle) = z
          rw [← l]
          exact Fin.snoc_init_self (α := fun _ => UnitAddCircle) z
        dsimp only
        rw [e, D]
        exact Prod.ext rfl (sub_add_cancel _ _) }
  have Es : ContMDiff ((𝓘(ℝ, Fin (m + 1) → ℝ)).prod 𝓘(ℝ, ℝ))
      ((𝓘(ℝ, Fin (m + 1) → ℝ)).prod 𝓘(ℝ, ℝ)) ∞ E := by
    refine (contMDiff_fst.comp (D₂.contMDiff.comp Js)).prodMk ?_
    exact contMDiff_snd.add (us.comp Js)
  have Ei : ContMDiff ((𝓘(ℝ, Fin (m + 1) → ℝ)).prod 𝓘(ℝ, ℝ))
      ((𝓘(ℝ, Fin (m + 1) → ℝ)).prod 𝓘(ℝ, ℝ)) ∞ E.symm := by
    have z : ContMDiff ((𝓘(ℝ, Fin (m + 1) → ℝ)).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Fin (m + 2) → ℝ) ∞
        fun q : T × ℝ => D₂.symm (q.1, fun _ => (q.2 : UnitAddCircle)) :=
      D₂.symm.contMDiff.comp (contMDiff_fst.prodMk (circle.comp contMDiff_snd))
    exact (inits.comp z).prodMk (contMDiff_snd.sub (us.comp z))
  let Ed : Diffeomorph ((𝓘(ℝ, Fin (m + 1) → ℝ)).prod 𝓘(ℝ, ℝ))
      ((𝓘(ℝ, Fin (m + 1) → ℝ)).prod 𝓘(ℝ, ℝ)) (UnitAddTorus (Fin (m + 1)) × ℝ) (T × ℝ) ∞ :=
    { toEquiv := E
      contMDiff_toFun := Es
      contMDiff_invFun := Ei }
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ z, |u z| < C := by
    obtain ⟨C, hC⟩ := (isCompact_range (continuous_abs.comp us.continuous)).bddAbove
    exact ⟨C + 1, fun z => lt_of_le_of_lt (hC (mem_range_self z)) (lt_add_one C)⟩
  let add : Diffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ℝ ℝ ∞ :=
    { toEquiv := Equiv.addRight C
      contMDiff_toFun := (contDiff_id.add contDiff_const).contMDiff
      contMDiff_invFun := (contDiff_id.add contDiff_const).contMDiff }
  let Φ₀ := productModelDiffeomorph (torusLineModel (m + 1)) T ℝ
  let Φ₁ := (((Diffeomorph.refl 𝓘(ℝ, Fin (m + 1) → ℝ) (UnitAddTorus (Fin (m + 1))) ∞).prodCongr
    add).trans Ed).trans Φ₀
  let MT : CompactManifold.{0} (closedModel (m + 1)) := { carrier := T }
  let MU : CompactManifold.{0} (closedModel (m + 1)) := { carrier := UnitAddTorus (Fin (m + 1)) }
  let c₀ := productCut (W := ProductModel (torusLineModel (m + 1)) T ℝ) MT Φ₀
  let c₁ := productCut (W := ProductModel (torusLineModel (m + 1)) T ℝ) MU Φ₁
  have hsub : c₁.side ⊆ interior c₀.side := by
    rintro _ ⟨⟨y, t⟩, ⟨-, ht⟩, rfl⟩
    refine (c₀.mem_interior_side (D₂ (J (y, t + C))).1 (t + C + u (J (y, t + C)))).2 ?_
    have := (abs_lt.1 (hC (J (y, t + C)))).1
    have : (0 : ℝ) ≤ t := ht
    linarith
  have hc : IsCompact (region c₀ c₁) := by
    refine ((isCompact_univ.prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * C))).image
      Φ₀.continuous).of_isClosed_subset (c₀.isClosed.inter c₁.isClosed_coside) ?_
    rintro _ ⟨⟨⟨t, r⟩, ⟨-, hr⟩, rfl⟩, out⟩
    refine ⟨(t, r), ⟨mem_univ _, hr, le_of_not_gt fun big => out ?_⟩, rfl⟩
    set p := E.symm (t, r) with hp
    have ep : E p = (t, r) := E.apply_symm_apply _
    have pos : C < p.2 := by
      have s : p.2 + u (J p) = r := congrArg Prod.snd ep
      have := (abs_lt.1 (hC (J p))).2
      linarith
    have e : c₁.map (p.1, p.2 - C) = Φ₀ (t, r) := by
      change Φ₀ (E (p.1, p.2 - C + C)) = Φ₀ (t, r)
      rw [sub_add_cancel, Prod.mk.eta, ep]
    change Φ₀ (t, r) ∈ interior c₁.side
    rw [← e]
    exact (c₁.mem_interior_side p.1 (p.2 - C)).2 (sub_pos.2 pos)
  obtain ⟨F⟩ := nonempty_diffeomorph_of_cuts (by omega : 4 ≤ m) c₀ c₁ hsub hc
    (isHomotopyCut_of_surjective c₀ Φ₀.surjective) (isHomotopyCut_of_surjective c₁ Φ₁.surjective)
    (ContinuousMap.HomotopyEquiv.refl (UnitAddTorus (Fin (m + 1))))
  exact ⟨F.symm⟩

end Novikov.WallSurgery.Tori
