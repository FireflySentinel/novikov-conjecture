module

public import Novikov.WallSurgery.Odd.HandleFloor

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace MulOpposite
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff RealInnerProductSpace

namespace Novikov.WallSurgery.Odd

open Novikov.Wall
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover sphereClass deckAction
  op_single_smul_coverHomology)
open Novikov.SmoothCobordism (HandleSphere)

universe u v

section Linear

variable {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y] {M M' : Type u}
  [TopologicalSpace M] [TopologicalSpace M'] {U : UniversalCover π Y} {φ : C(M, Y)}
  {φ' : C(M', Y)} {k : ℕ}

theorem homologyMap_smul_cover (f : C(Cover U φ, Cover U φ')) (hf : ∀ (g : π) x, f (g • x) = g • f x)
    (a : (OrientedGroupRing w)ᵐᵒᵖ) (x : Homology ℤ (Cover U φ) k) :
    Homology.map ℤ f k (a • x) = a • Homology.map ℤ f k x := by
  have key : ∀ (b : MonoidAlgebra ℤ π) (x : Homology ℤ (Cover U φ) k),
      Homology.map ℤ f k (op (OrientedGroupRing.toGroupRing.symm b : OrientedGroupRing w) • x) =
        op (OrientedGroupRing.toGroupRing.symm b : OrientedGroupRing w) •
          Homology.map ℤ f k x := by
    intro b
    induction b using MonoidAlgebra.induction_linear with
    | zero => intro x; rw [map_zero, op_zero, zero_smul, zero_smul, map_zero]
    | add a b ha hb =>
      intro x
      rw [map_add, op_add, add_smul, add_smul, map_add, ha, hb]
    | single g n =>
      intro x
      have e : (MonoidAlgebra.single g n : MonoidAlgebra ℤ π) =
          n • MonoidAlgebra.single g 1 := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      have h : ∀ {X : Type u} [TopologicalSpace X] (ψ : C(X, Y))
          (y : Homology ℤ (Cover U ψ) k),
          op (OrientedGroupRing.toGroupRing.symm (MonoidAlgebra.single g n) :
            OrientedGroupRing w) • y = n • deckAction U ψ k g⁻¹ y := by
        intro X _ ψ y
        rw [e, map_zsmul, op_smul, smul_assoc, op_single_smul_coverHomology]
      rw [h φ, h φ', map_zsmul]
      refine congrArg (n • ·) ?_
      have hc : f.comp (Novikov.LefschetzDuality.translate π g⁻¹) =
          (Novikov.LefschetzDuality.translate π g⁻¹).comp f :=
        ContinuousMap.ext fun y => hf g⁻¹ y
      exact (homologyMap_map_comp f (Novikov.LefschetzDuality.translate π g⁻¹) k x).symm.trans
        ((congrArg (fun q : C(Cover U φ, Cover U φ') => Homology.map ℤ q k x) hc).trans
          (homologyMap_map_comp (Novikov.LefschetzDuality.translate π g⁻¹) f k x))
  have h := key (OrientedGroupRing.toGroupRing a.unop) x
  rwa [RingEquiv.symm_apply_apply, MulOpposite.op_unop] at h

end Linear

section Chart

variable {π : Type} [Group π] {w : π →* ℤˣ} {Y : Type v} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover π Y} {ξ : ProjectionBundle Y} {k : ℕ} {z : Chains ℤ U.space (2 * k + 1)}
  {ι : Type} {P : DegreeOneNormalMap.{u} w U A ξ k z} {f : ι → FramedTube U P.map k} {i j : ι}

local notation "F₁" => EuclideanSpace ℝ (Fin (k + 1))

local notation "F₂" => EuclideanSpace ℝ (Fin k)

def floorPoint (p : handleDomain k) : HandleFloor k :=
  ⟨⟨p.1.1, mem_ball_zero_iff.2 p.2.1⟩, p.2.2.1, by
    change 1 / 2 < ‖p.1.1 - -handleCenter k‖
    rw [sub_neg_eq_add]
    exact p.2.2.2⟩

theorem sliceDomain_mem {K : Set (HandleFloor k)} (q : offSlice K k) :
    (q.1.1.1.1, WithLp.toLp 2 q.1.2) ∈ handleDomain k := by
  refine ⟨mem_ball_zero_iff.1 q.1.1.1.2, q.1.1.2.1, ?_⟩
  have h : 1 / 2 < ‖q.1.1.1.1 - -handleCenter k‖ := q.1.1.2.2
  rwa [sub_neg_eq_add] at h

def sliceDomain (K : Set (HandleFloor k)) : C(offSlice K k, handleDomain k) :=
  ⟨fun q => ⟨(q.1.1.1.1, WithLp.toLp 2 q.1.2), sliceDomain_mem q⟩,
    (((continuous_subtype_val.comp (continuous_subtype_val.comp (continuous_fst.comp
      continuous_subtype_val))).prodMk ((PiLp.continuous_toLp 2 _).comp
        (continuous_snd.comp continuous_subtype_val))).subtype_mk _)⟩

def HandleChart.lift (c : HandleChart P f i j) (K : Set (HandleFloor k)) (S : Set P.manifold)
    (h : ∀ q : offSlice K k, (c.chart (sliceDomain K q)).1.1 ∉ S) :
    C(offSlice K k, Cover U (offMap P.map S)) :=
  ⟨fun q => ⟨(⟨(c.chart (sliceDomain K q)).1.1, h q⟩, (c.chart (sliceDomain K q)).1.2),
      (c.chart (sliceDomain K q)).2⟩,
    ((((continuous_fst.comp (continuous_subtype_val.comp (c.chart.continuous.comp
      (sliceDomain K).continuous))).subtype_mk _).prodMk (continuous_snd.comp
        (continuous_subtype_val.comp (c.chart.continuous.comp
          (sliceDomain K).continuous)))).subtype_mk _)⟩

def coverInclusion {C N : Set P.manifold} (h : C ⊆ N) :
    C(Cover U (offMap P.map N), Cover U (offMap P.map C)) :=
  ⟨fun x => ⟨(⟨x.1.1.1, fun hx => x.1.1.2 (h hx)⟩, x.1.2), x.2⟩,
    ((((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk
      _).prodMk (continuous_snd.comp continuous_subtype_val)).subtype_mk _)⟩

theorem HandleChart.injective_coverInclusion (c : HandleChart P f i j) {C N : Set P.manifold}
    (hCN : C ⊆ N) (hN : IsClosed N) {K K' : Set (HandleFloor k)}
    (hC : ∀ p, (c.chart p).1.1 ∈ C ↔ p.1.2 = 0 ∧ floorPoint p ∈ K)
    (hN' : ∀ p, (c.chart p).1.1 ∈ N ↔ p.1.2 = 0 ∧ floorPoint p ∈ K')
    (hsub : ∀ m ∈ N, m ∉ C → m ∈ range fun p => (c.chart p).1.1) (hK : K ⊆ K')
    (hinj : Injective (Homology.map ℤ (sliceInclusion hK k) k)) :
    Injective (Homology.map ℤ (coverInclusion (U := U) hCN) k) := by
  classical
  let _ : TopologicalSpace π := ⊥
  have : DiscreteTopology π := ⟨rfl⟩
  have he := c.isSmoothOpenEmbedding.isOpenEmbedding
  set h := he.isEmbedding.toHomeomorph with hh
  set As : Set (Cover U (offMap P.map C)) := {x | x.1.1.1 ∉ N} with hAs
  set Bs : Set (Cover U (offMap P.map C)) := {x | x.1.1.1 ∈ range fun p => (c.chart p).1.1}
    with hBs
  have hbase : Continuous fun x : Cover U (offMap P.map C) => x.1.1.1 :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
  have hsheet : Continuous fun x : Cover U (offMap P.map C) => x.1.2 :=
    continuous_snd.comp continuous_subtype_val
  have hAo : IsOpen As := hN.isOpen_compl.preimage hbase
  have hBo : IsOpen Bs := he.isOpen_range.preimage hbase
  have hcov : As ∪ Bs = univ := by
    refine eq_univ_of_forall fun x => ?_
    by_cases hx : x.1.1.1 ∈ N
    · exact Or.inr (hsub _ hx x.1.1.2)
    · exact Or.inl hx
  set pt : Bs → handleDomain k := fun x => h.symm ⟨x.1.1.1.1, x.2⟩ with hpt
  have hptc : Continuous pt :=
    h.symm.continuous.comp ((hbase.comp continuous_subtype_val).subtype_mk _)
  have hpt_base : ∀ x : Bs, (c.chart (pt x)).1.1 = x.1.1.1.1 := fun x =>
    congrArg Subtype.val (h.apply_symm_apply ⟨x.1.1.1.1, x.2⟩)
  have free : ∀ (g g' : π) (e : U.space), g • e = g' • e → g = g' := by
    intro g g' e hg
    obtain ⟨W, hW, hd⟩ := U.isQuotientCoveringMap.disjoint e
    have h₁ : (g'⁻¹ * g) • e = e := by rw [mul_smul, hg, inv_smul_smul]
    have h₂ := hd (g'⁻¹ * g) ⟨e, ⟨e, mem_of_mem_nhds hW, h₁⟩, mem_of_mem_nhds hW⟩
    exact (inv_mul_eq_one.1 h₂).symm
  have ex : ∀ x : Bs, ∃ g : π, g • (c.chart (pt x)).1.2 = x.1.1.2 := by
    intro x
    have h₁ : U.proj x.1.1.2 = U.proj (c.chart (pt x)).1.2 := by
      rw [← (c.chart (pt x)).2, ← x.1.2]
      change P.map x.1.1.1.1 = P.map (c.chart (pt x)).1.1
      rw [hpt_base]
    exact MulAction.mem_orbit_iff.1 (U.isQuotientCoveringMap.apply_eq_iff_mem_orbit.1 h₁)
  choose deck hdeck using ex
  have hdc : Continuous deck := by
    refine IsLocallyConstant.continuous ((IsLocallyConstant.iff_eventually_eq _).2 fun x₀ => ?_)
    obtain ⟨W, hW, hd⟩ := U.isQuotientCoveringMap.disjoint x₀.1.1.2
    have h₁ : Continuous fun x : Bs => x.1.1.2 := hsheet.comp continuous_subtype_val
    have h₂ : Continuous fun x : Bs => deck x₀ • (c.chart (pt x)).1.2 := by
      have := U.continuousConstSMul
      exact (continuous_snd.comp (continuous_subtype_val.comp
        (c.chart.continuous.comp hptc))).const_smul _
    have e₁ : ∀ᶠ x in 𝓝 x₀, x.1.1.2 ∈ W := h₁.continuousAt.preimage_mem_nhds hW
    have e₂ : ∀ᶠ x in 𝓝 x₀, deck x₀ • (c.chart (pt x)).1.2 ∈ W :=
      h₂.continuousAt.preimage_mem_nhds (by rwa [hdeck])
    filter_upwards [e₁, e₂] with x hx₁ hx₂
    have h₃ : (deck x * (deck x₀)⁻¹) • (deck x₀ • (c.chart (pt x)).1.2) = x.1.1.2 := by
      rw [mul_smul, inv_smul_smul, hdeck]
    have h₄ := hd (deck x * (deck x₀)⁻¹) ⟨x.1.1.2, ⟨_, hx₂, h₃⟩, hx₁⟩
    exact mul_inv_eq_one.1 h₄
  have hy : Continuous fun x : Bs => WithLp.ofLp (pt x).1.2 :=
    (PiLp.continuous_ofLp 2 _).comp (continuous_snd.comp (continuous_subtype_val.comp hptc))
  have hfl : Continuous fun x : Bs => floorPoint (pt x) :=
    ((continuous_fst.comp (continuous_subtype_val.comp hptc)).subtype_mk _).subtype_mk _
  have off : ∀ (x : Bs) (L : Set (HandleFloor k)) (S : Set P.manifold),
      (∀ p, (c.chart p).1.1 ∈ S ↔ p.1.2 = 0 ∧ floorPoint p ∈ L) → x.1.1.1.1 ∉ S →
        (floorPoint (pt x), WithLp.ofLp (pt x).1.2) ∈ offSlice L k := by
    intro x L S hS hx hL hz
    refine hx (hpt_base x ▸ (hS (pt x)).2 ⟨?_, hL⟩)
    exact (WithLp.ofLp_eq_zero 2).1 hz
  have dom : ∀ (x : Bs) (L : Set (HandleFloor k))
      (hq : (floorPoint (pt x), WithLp.ofLp (pt x).1.2) ∈ offSlice L k),
      sliceDomain L ⟨_, hq⟩ = pt x := fun x L hq =>
    Subtype.ext (Prod.ext rfl (WithLp.toLp_ofLp 2 _))
  let γ : C(Bs, π × offSlice K k) :=
    ⟨fun x => (deck x, ⟨_, off x K C hC x.1.1.1.2⟩),
      hdc.prodMk ((hfl.prodMk hy).subtype_mk _)⟩
  set toB : C(↥(As ∩ Bs), Bs) := handleCoverInterInclusionRight As Bs with htoB
  let γ' : C(↥(As ∩ Bs), π × offSlice K' k) :=
    ⟨fun x => (deck (toB x), ⟨_, off (toB x) K' N hN' x.2.1⟩),
      (hdc.comp toB.continuous).prodMk
        (((hfl.comp toB.continuous).prodMk (hy.comp toB.continuous)).subtype_mk _)⟩
  have δmem : ∀ (g : π) (q : offSlice K' k),
      (c.chart (sliceDomain K' q)).1.1 ∉ N := by
    intro g q hq
    have h₁ := (hN' _).1 hq
    have h₂ : q.1.2 = 0 := (WithLp.toLp_eq_zero 2).1 h₁.1
    exact q.2 h₁.2 h₂
  have δpr : ∀ (g : π) (q : offSlice K' k), P.map (c.chart (sliceDomain K' q)).1.1 =
      U.proj (g • (c.chart (sliceDomain K' q)).1.2) := fun g q => by
    rw [U.proj_smul]
    exact (c.chart (sliceDomain K' q)).2
  have hδc : Continuous fun a : π × offSlice K' k =>
      (c.chart (sliceDomain K' a.2)).1 :=
    continuous_subtype_val.comp (c.chart.continuous.comp
      ((sliceDomain K').continuous.comp continuous_snd))
  have hsm : Continuous fun a : π × offSlice K' k => a.1 • (c.chart (sliceDomain K' a.2)).1.2 := by
    have := U.continuousConstSMul
    have h₁ : Continuous fun a : π × U.space => a.1 • a.2 :=
      continuous_prod_of_discrete_left.2 fun g => continuous_const_smul g
    exact h₁.comp (continuous_fst.prodMk (continuous_snd.comp hδc))
  let δ : C(π × offSlice K' k, ↥(As ∩ Bs)) :=
    ⟨fun a => ⟨⟨(⟨(c.chart (sliceDomain K' a.2)).1.1, fun h => δmem a.1 a.2 (hCN h)⟩,
        a.1 • (c.chart (sliceDomain K' a.2)).1.2), δpr a.1 a.2⟩,
        δmem a.1 a.2, ⟨_, rfl⟩⟩,
      ((((continuous_fst.comp hδc).subtype_mk _).prodMk hsm).subtype_mk _).subtype_mk _⟩
  let α : C(Cover U (offMap P.map N), As) :=
    ⟨fun x => ⟨coverInclusion hCN x, x.1.1.2⟩, (coverInclusion hCN).continuous.subtype_mk _⟩
  let α' : C(As, Cover U (offMap P.map N)) :=
    ⟨fun x => ⟨(⟨x.1.1.1.1, x.2⟩, x.1.1.2), x.1.2⟩,
      ((((hbase.comp continuous_subtype_val).subtype_mk _).prodMk
        (hsheet.comp continuous_subtype_val)).subtype_mk _)⟩
  refine (injective_iff_map_eq_zero _).2 fun t ht => ?_
  have h₁ : Homology.map ℤ (⟨Subtype.val, continuous_subtype_val⟩ :
      C(As, Cover U (offMap P.map C))) k (Homology.map ℤ α k t) = 0 := by
    rw [← homologyMap_map_comp]
    exact ht
  obtain ⟨v, hv₁, hv₂⟩ := exists_of_mayerVietoris As Bs hAo hBo hcov k _ h₁
  have h₂ : Homology.map ℤ γ' k v = 0 := by
    have c₁ : ((ContinuousMap.id π).prodMap (sliceInclusion hK k)).comp γ' = γ.comp toB := rfl
    refine injective_homology_prod_discrete (D := π) (sliceInclusion hK k) k hinj ?_
    rw [← homologyMap_map_comp, c₁, homologyMap_map_comp, map_zero]
    change Homology.map ℤ γ k (Homology.map ℤ (handleCoverInterInclusionRight As Bs) k v) = 0
    rw [hv₂, map_zero]
  have h₃ : v = 0 := by
    have c₂ : δ.comp γ' = ContinuousMap.id _ := by
      refine ContinuousMap.ext fun x => Subtype.ext (Subtype.ext (Prod.ext (Subtype.ext ?_) ?_))
      · change (c.chart (sliceDomain K' (γ' x).2)).1.1 = x.1.1.1.1
        rw [show sliceDomain K' (γ' x).2 = pt (toB x) from dom _ _ _]
        exact hpt_base _
      · change deck (toB x) • (c.chart (sliceDomain K' (γ' x).2)).1.2 = x.1.1.2
        rw [show sliceDomain K' (γ' x).2 = pt (toB x) from dom _ _ _]
        exact hdeck _
    rw [← homologyMap_map_id k v, ← c₂, homologyMap_map_comp, h₂, map_zero]
  have h₄ : Homology.map ℤ α k t = 0 := by rw [← hv₁, h₃, map_zero]
  have c₃ : α'.comp α = ContinuousMap.id _ := rfl
  rw [← homologyMap_map_id k t, ← c₃, homologyMap_map_comp, h₄, map_zero]

end Chart

end Novikov.WallSurgery.Odd
