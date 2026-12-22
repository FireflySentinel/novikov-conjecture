module

public import Novikov.WallSurgery.Tori.Signature.ClosureDef
public import Novikov.WallSurgery.Tori.Signature.Chain
public import Novikov.WallSurgery.Tori.Signature.PinchSum
public import Novikov.WallSurgery.Tori.Signature.Reversal

@[expose] public section

noncomputable section

open CategoryTheory Set Function Metric Topology TopologicalSpace
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff unitInterval

namespace Novikov.CollarPinch

theorem exists_homeomorph_of_ker {X Y Z : Type} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] [T2Space Z] (f : C(X, Y)) (g : C(X, Z))
    (hf : Surjective f) (hg : Surjective g) (h : ∀ a b, f a = f b ↔ g a = g b) :
    ∃ e : Y ≃ₜ Z, ∀ a, e (f a) = g a := by
  have hq : IsQuotientMap f := f.continuous.isClosedMap.isQuotientMap f.continuous hf
  have : CompactSpace Y := hf.compactSpace f.continuous
  have fac : FactorsThrough g f := fun a b e => (h a b).mp e
  let l : C(Y, Z) := hq.lift g fac
  have hl (a : X) : l (f a) = g a := DFunLike.congr_fun (hq.lift_comp g fac) a
  have hb : Bijective l := by
    constructor
    · intro u v e
      obtain ⟨a, rfl⟩ := hf u
      obtain ⟨b, rfl⟩ := hf v
      rw [hl, hl] at e
      exact (h a b).mpr e
    · intro z
      obtain ⟨a, rfl⟩ := hg z
      exact ⟨f a, hl a⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective l hb) l.continuous, hl⟩

theorem push_mem_sup {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (S : Set X) (T : Set Y) (hf : MapsTo f S T) (n : ℕ) (u : Chains ℤ X n)
    (hu : u ∈ LinearMap.range (boundary ℤ n) ⊔ supportedIn ℤ S n) :
    push ℤ f n u ∈ LinearMap.range (boundary ℤ n) ⊔ supportedIn ℤ T n := by
  obtain ⟨_, ⟨a, rfl⟩, s, hs, rfl⟩ := Submodule.mem_sup.mp hu
  rw [map_add, push_boundary]
  exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (push_supportedIn ℤ f hf n hs)

end Novikov.CollarPinch

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.CollarPinch PontryaginDef

variable {k n : ℕ} {y : StructureRep k n}

theorem Cobordism.Marking.boundarySet_eq {c : Cobordism y y} (m : c.Marking) :
    c.boundarySet = range m.lower ∪ range m.upper := by
  rw [m.range_lower, m.range_upper]
  refine Subset.antisymm (fun p hp => ?_) (union_subset (fun _ h => h.1) fun _ h => h.1)
  have h1 := c.data.2.norm_map p hp
  rcases le_total (((c.data.2.map p).1 : EuclideanSpace ℝ (Fin (k + 1))) (Fin.last k)) 0 with h | h
  · exact Or.inl ⟨hp, h1, h⟩
  · exact Or.inr ⟨hp, h1, h⟩

theorem Cobordism.Marking.lower_mem {c : Cobordism y y} (m : c.Marking) (q : y.manifold) :
    m.lower q ∈ c.boundarySet :=
  m.boundarySet_eq ▸ Or.inl (mem_range_self q)

theorem Cobordism.Marking.upper_mem {c : Cobordism y y} (m : c.Marking) (q : y.manifold) :
    m.upper q ∈ c.boundarySet :=
  m.boundarySet_eq ▸ Or.inr (mem_range_self q)

theorem Cobordism.Marking.mem_boundarySet_of_foldRel {c : Cobordism y y} (m : c.Marking)
    {p p' : c.data.2.manifold} (h : Cobordism.FoldRel m p p') :
    p = p' ∨ p ∈ c.boundarySet ∧ p' ∈ c.boundarySet := by
  rcases h with h | ⟨q, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  exacts [Or.inl h, Or.inr ⟨m.lower_mem q, m.upper_mem q⟩,
    Or.inr ⟨m.upper_mem q, m.lower_mem q⟩]

theorem Cobordism.isClosed_boundarySet (c : Cobordism y y) : IsClosed c.boundarySet :=
  (manifoldModel (k + 1 + n)).isClosed_boundary (M := c.data.2.manifold) (n := ∞) (by simp)

theorem Cobordism.nonempty_boundaryCollar (c : Cobordism y y) :
    Nonempty (LefschetzDuality.Collar c.boundarySet) :=
  (LefschetzDuality.IsCollaredManifold.exists_collar
    (isCollaredManifold_boundary_of_eq (by omega : k + 1 + n = k + n + 1) c.data.2.manifold)).1

def Cobordism.Closure.sheet {c : Cobordism y y} {m : c.Marking} (C : Cobordism.Closure m)
    (κ : LefschetzDuality.Collar c.boundarySet) {A : Type} [TopologicalSpace A]
    (τ : A ≃ₜ c.boundarySet) : Sheet A where
  N := c.data.2.manifold
  M := C.manifold.space
  hausdorffM := C.manifold.hausdorff
  compactM := C.manifold.compact
  collar := ⟨fun z => κ.map (τ z.1, z.2), κ.closedEmbedding.continuous.comp
    ((τ.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  injective_collar a b e := by
    have h := Prod.ext_iff.mp (κ.closedEmbedding.injective e)
    exact Prod.ext (τ.injective h.1) h.2
  isOpen_collar := by
    have e : (fun z : A × I => κ.map (τ z.1, z.2)) '' {z | z.2 < 1} =
        κ.map '' {p | (p.2 : ℝ) < 1} := by
      ext x
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨(τ z.1, z.2), hz, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨(τ.symm p.1, p.2), hp, by
          change κ.map (τ (τ.symm p.1), p.2) = κ.map p
          rw [τ.apply_symm_apply]⟩
    exact e ▸ κ.open_initial
  glue := C.glue
  surjective_glue := C.surjective
  of_glue_eq p q e := by
    rcases m.mem_boundarySet_of_foldRel ((C.glue_eq_iff p q).mp e) with h | ⟨hp, hq⟩
    · exact Or.inl h
    · have key (r : c.data.2.manifold) (hr : r ∈ c.boundarySet) :
          ∃ a, r = κ.map (τ a, 0) := ⟨τ.symm ⟨r, hr⟩, by
        rw [τ.apply_symm_apply, κ.zero]⟩
      exact Or.inr ⟨key p hp, key q hq⟩

theorem Cobordism.Closure.sheet_lam {c : Cobordism y y} {m : c.Marking} (C : Cobordism.Closure m)
    (κ : LefschetzDuality.Collar c.boundarySet) {A : Type} [TopologicalSpace A] [CompactSpace A]
    (τ : A ≃ₜ c.boundarySet) (a : A) : (C.sheet κ τ).lam (a, 0) = C.glue (τ a).1 :=
  congrArg C.glue (κ.zero (τ a))

theorem Cobordism.Closure.nonempty_space {c : Cobordism y y} {m : c.Marking}
    (C : Cobordism.Closure m) : Nonempty C.manifold.space := by
  obtain ⟨h, -⟩ := y.isHomotopyEquiv
  have : Nonempty (Target k n) := ⟨(⟨0, mem_closedBall_self zero_le_one⟩, 0)⟩
  exact ⟨C.glue (m.lower (h.invFun (Classical.choice this)))⟩

theorem Cobordism.Closure.sub_glue_mem {c : Cobordism y y} {m : c.Marking}
    (C : Cobordism.Closure m) {z : Chains ℤ c.data.2.manifold (k + n + 1)}
    (hz : c.IsFundamentalChain z) :
    ∃ (w : Chains ℤ C.manifold.space (k + n + 1)) (hw : boundary ℤ (k + n) w = 0),
      integralAbsoluteHomologyEquiv C.manifold.space (k + n + 1) C.manifold.fundamentalClass =
        (singularComplex ℤ C.manifold.space).cycleClass w
          (((singularComplex ℤ C.manifold.space).mem_cycles_succ (k + n) w).mpr hw) ∧
      w - push ℤ C.glue (k + n + 1) z ∈ LinearMap.range (boundary ℤ (k + n + 1)) ⊔
        supportedIn ℤ (C.glue '' c.boundarySet) (k + n + 1) := by
  obtain ⟨z₀, w, hw, hz₀, hc, hr⟩ := C.fundamental
  refine ⟨w, ((singularComplex ℤ C.manifold.space).mem_cycles_succ (k + n) w).mp hw, hc, ?_⟩
  have h := push_mem_sup C.glue c.boundarySet (C.glue '' c.boundarySet) (mapsTo_image _ _)
    (k + n + 1) _ (hz₀.sub_mem hz)
  have e := Submodule.add_mem _ hr h
  rwa [map_sub, sub_add_sub_cancel] at e

theorem Cobordism.Closure.cup_reversed {c d : Cobordism y y} {m : c.Marking} {md : d.Marking}
    (r : Cobordism.IsReversed m md) (C : Cobordism.Closure m) (D : Cobordism.Closure md)
    (p j : ℕ) (hj : 0 < j) (hp : p + 4 * j = k + n + 1)
    (x : rationalCohomology (TopCat.of (Torus n)) p)
    (LD : rationalCohomology D.manifold.space (4 * j))
    (LC : rationalCohomology C.manifold.space (4 * j))
    (hLD : IsSmoothHirzebruchLClass D.manifold j LD)
    (hLC : IsSmoothHirzebruchLClass C.manifold j LC) :
    rationalCupProduct D.manifold.space p (4 * j) (k + n + 1) hp
        (rationalCohomologyMap (TopCat.ofHom D.torus) p x) LD D.manifold.rationalFundamentalClass =
      -rationalCupProduct C.manifold.space p (4 * j) (k + n + 1) hp
        (rationalCohomologyMap (TopCat.ofHom C.torus) p x) LC
          C.manifold.rationalFundamentalClass := by
  have := C.manifold.hausdorff
  have := C.manifold.compact
  have := D.manifold.hausdorff
  have := D.manifold.compact
  let := C.manifold.charts
  have := C.nonempty_space
  have := D.nonempty_space
  let q : C(d.data.2.manifold, C.manifold.space) :=
    C.glue.comp (r.equiv : C(d.data.2.manifold, c.data.2.manifold))
  have hrel (a b : d.data.2.manifold) :
      Cobordism.FoldRel md a b ↔ Cobordism.FoldRel m (r.equiv a) (r.equiv b) := by
    have hl (v : y.manifold) (a : d.data.2.manifold) : r.equiv a = m.upper v ↔ a = md.lower v := by
      rw [← r.equiv_lower, r.equiv.injective.eq_iff]
    have hu (v : y.manifold) (a : d.data.2.manifold) : r.equiv a = m.lower v ↔ a = md.upper v := by
      rw [← r.equiv_upper, r.equiv.injective.eq_iff]
    unfold Cobordism.FoldRel
    rw [r.equiv.injective.eq_iff]
    refine or_congr_right (exists_congr fun v => ?_)
    rw [hl, hl, hu, hu, or_comm]
  obtain ⟨e, he⟩ := exists_homeomorph_of_ker D.glue q D.surjective
    (C.surjective.comp r.equiv.surjective) fun a b => by
      change _ ↔ C.glue (r.equiv a) = C.glue (r.equiv b)
      rw [D.glue_eq_iff, C.glue_eq_iff, hrel]
  obtain ⟨z, zd, hz, hzd, hs⟩ := r.chain
  obtain ⟨wC, hwC, hfC, hrC⟩ := C.sub_glue_mem hz
  obtain ⟨wD, hwD, hfD, hrD⟩ := D.sub_glue_mem hzd
  have hbd : MapsTo r.equiv d.boundarySet c.boundarySet := fun a ha => by
    rw [md.boundarySet_eq] at ha
    rcases ha with ⟨v, rfl⟩ | ⟨v, rfl⟩
    · rw [r.equiv_lower]
      exact m.upper_mem v
    · rw [r.equiv_upper]
      exact m.lower_mem v
  have hsum : push ℤ (e : C(D.manifold.space, C.manifold.space)) (k + n + 1) wD + wC ∈
      LinearMap.range (boundary ℤ (k + n + 1)) := by
    have h1 := push_mem_sup (e : C(D.manifold.space, C.manifold.space))
      (D.glue '' d.boundarySet) (C.glue '' c.boundarySet) (by
        rintro _ ⟨a, ha, rfl⟩
        exact ⟨r.equiv a, hbd ha, (he a).symm⟩) (k + n + 1) _ hrD
    have eq : (e : C(D.manifold.space, C.manifold.space)).comp D.glue = q :=
      ContinuousMap.ext he
    rw [map_sub, push_comp, eq] at h1
    have h2 := push_mem_sup C.glue c.boundarySet (C.glue '' c.boundarySet) (mapsTo_image _ _)
      (k + n + 1) _ hs
    rw [map_add, push_comp] at h2
    have h3 := Submodule.add_mem _ (Submodule.add_mem _ h1 h2) hrC
    have h4 : push ℤ (e : C(D.manifold.space, C.manifold.space)) (k + n + 1) wD + wC ∈
        LinearMap.range (boundary ℤ (k + n + 1)) ⊔
          supportedIn ℤ (C.glue '' c.boundarySet) (k + n + 1) := by
      refine (congrArg (· ∈ _) ?_).mp h3
      change _ - push ℤ q (k + n + 1) zd + (push ℤ q (k + n + 1) zd +
        push ℤ C.glue (k + n + 1) z) + (wC - push ℤ C.glue (k + n + 1) z) = _
      abel
    have hcyc : boundary ℤ (k + n)
        (push ℤ (e : C(D.manifold.space, C.manifold.space)) (k + n + 1) wD + wC) = 0 := by
      rw [map_add, ← push_boundary, hwD, map_zero, zero_add, hwC]
    refine mem_range_boundary_of_mem_sup (C.glue '' c.boundarySet) ?_ _ hcyc h4
    obtain ⟨κ⟩ := c.nonempty_boundaryCollar
    have : CompactSpace c.boundarySet :=
      isCompact_iff_compactSpace.mp c.isClosed_boundarySet.isCompact
    exact (C.sheet κ (Homeomorph.refl _)).dense_compl_range_lam.mono (compl_subset_compl.mpr (by
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨⟨a, ha⟩, C.sheet_lam κ (Homeomorph.refl _) ⟨a, ha⟩⟩))
  have htorus : (C.torus.comp (e : C(D.manifold.space, C.manifold.space))) = D.torus := by
    refine ContinuousMap.ext fun a => ?_
    obtain ⟨b, rfl⟩ := D.surjective a
    change C.torus (e (D.glue b)) = D.torus (D.glue b)
    rw [he, D.torus_glue]
    change C.torus (C.glue (r.equiv b)) = _
    rw [C.torus_glue, r.torus]
  have key := torus_neg_eq D.manifold C.manifold e wD wC hwD hwC hfD hfC hsum C.torus D.smooth
    C.smooth p j hj hp x LD LC hLD hLC
  rwa [htorus] at key

theorem Cobordism.Closure.cup_glued {c c' d : Cobordism y y} {m : c.Marking} {m' : c'.Marking}
    {md : d.Marking} (g : Cobordism.IsGlued m m' md) (C : Cobordism.Closure m)
    (C' : Cobordism.Closure m') (D : Cobordism.Closure md) (p j : ℕ) (hj : 0 < j)
    (hp : p + 4 * j = k + n + 1) (x : rationalCohomology (TopCat.of (Torus n)) p)
    (LD : rationalCohomology D.manifold.space (4 * j))
    (LC : rationalCohomology C.manifold.space (4 * j))
    (LC' : rationalCohomology C'.manifold.space (4 * j))
    (hLD : IsSmoothHirzebruchLClass D.manifold j LD)
    (hLC : IsSmoothHirzebruchLClass C.manifold j LC)
    (hLC' : IsSmoothHirzebruchLClass C'.manifold j LC') :
    rationalCupProduct D.manifold.space p (4 * j) (k + n + 1) hp
        (rationalCohomologyMap (TopCat.ofHom D.torus) p x) LD D.manifold.rationalFundamentalClass =
      rationalCupProduct C.manifold.space p (4 * j) (k + n + 1) hp
          (rationalCohomologyMap (TopCat.ofHom C.torus) p x) LC
            C.manifold.rationalFundamentalClass +
        rationalCupProduct C'.manifold.space p (4 * j) (k + n + 1) hp
          (rationalCohomologyMap (TopCat.ofHom C'.torus) p x) LC'
            C'.manifold.rationalFundamentalClass := by
  have := C.manifold.hausdorff
  have := C.manifold.compact
  have := C'.manifold.hausdorff
  have := C'.manifold.compact
  have := D.manifold.hausdorff
  have := D.manifold.compact
  let := C.manifold.charts
  let := C'.manifold.charts
  have := C.manifold.secondCountable
  have := C'.manifold.secondCountable
  have := C.nonempty_space
  have := C'.nonempty_space
  have := D.nonempty_space
  have : CompactSpace c.boundarySet :=
    isCompact_iff_compactSpace.mp c.isClosed_boundarySet.isCompact
  have : CompactSpace c'.boundarySet :=
    isCompact_iff_compactSpace.mp c'.isClosed_boundarySet.isCompact
  have hlc := m.isSmoothEmbedding_lower.isEmbedding.continuous
  have huc := m.isSmoothEmbedding_upper.isEmbedding.continuous
  have hlc' := m'.isSmoothEmbedding_lower.isEmbedding.continuous
  have huc' := m'.isSmoothEmbedding_upper.isEmbedding.continuous
  let s : C(y.manifold ⊕ y.manifold, c.boundarySet) :=
    ⟨Sum.elim (fun q => ⟨m.lower q, m.lower_mem q⟩) fun q => ⟨m.upper q, m.upper_mem q⟩,
      (hlc.subtype_mk _).sumElim (huc.subtype_mk _)⟩
  let s' : C(y.manifold ⊕ y.manifold, c'.boundarySet) :=
    ⟨Sum.elim (fun q => ⟨m'.upper q, m'.upper_mem q⟩) fun q => ⟨m'.lower q, m'.lower_mem q⟩,
      (huc'.subtype_mk _).sumElim (hlc'.subtype_mk _)⟩
  have hs : Surjective s := fun a => by
    have ha : a.1 ∈ range m.lower ∪ range m.upper := (Set.ext_iff.mp m.boundarySet_eq a.1).mp a.2
    rcases ha with ⟨q, hq⟩ | ⟨q, hq⟩
    exacts [⟨Sum.inl q, Subtype.ext hq⟩, ⟨Sum.inr q, Subtype.ext hq⟩]
  have hs' : Surjective s' := fun a => by
    have ha : a.1 ∈ range m'.lower ∪ range m'.upper :=
      (Set.ext_iff.mp m'.boundarySet_eq a.1).mp a.2
    rcases ha with ⟨q, hq⟩ | ⟨q, hq⟩
    exacts [⟨Sum.inr q, Subtype.ext hq⟩, ⟨Sum.inl q, Subtype.ext hq⟩]
  have il := m.isSmoothEmbedding_lower.isEmbedding.injective
  have iu := m.isSmoothEmbedding_upper.isEmbedding.injective
  have il' := m'.isSmoothEmbedding_lower.isEmbedding.injective
  have iu' := m'.isSmoothEmbedding_upper.isEmbedding.injective
  have hker (a b : y.manifold ⊕ y.manifold) : s a = s b ↔ s' a = s' b := by
    rcases a with a | a <;> rcases b with b | b <;>
      simp only [s, s', ContinuousMap.coe_mk, Sum.elim_inl, Sum.elim_inr, Subtype.mk.injEq]
    · rw [il.eq_iff, iu'.eq_iff]
    · have swap : a = b ∧ ‖((y.map a).1 : EuclideanSpace ℝ (Fin k))‖ = 1 ↔
          b = a ∧ ‖((y.map b).1 : EuclideanSpace ℝ (Fin k))‖ = 1 :=
        ⟨fun h => ⟨h.1.symm, h.1 ▸ h.2⟩, fun h => ⟨h.1.symm, h.1 ▸ h.2⟩⟩
      exact (m.lower_eq_upper_iff a b).trans
        (swap.trans (eq_comm.trans (m'.lower_eq_upper_iff b a)).symm)
    · have swap : b = a ∧ ‖((y.map b).1 : EuclideanSpace ℝ (Fin k))‖ = 1 ↔
          a = b ∧ ‖((y.map a).1 : EuclideanSpace ℝ (Fin k))‖ = 1 :=
        ⟨fun h => ⟨h.1.symm, h.1 ▸ h.2⟩, fun h => ⟨h.1.symm, h.1 ▸ h.2⟩⟩
      exact (eq_comm.trans (m.lower_eq_upper_iff b a)).trans
        (swap.trans (m'.lower_eq_upper_iff a b).symm)
    · rw [iu.eq_iff, il'.eq_iff]
  obtain ⟨τ, hτ⟩ := exists_homeomorph_of_ker s s' hs hs' hker
  have τl (q : y.manifold) : (τ ⟨m.lower q, m.lower_mem q⟩).1 = m'.upper q :=
    congrArg Subtype.val (hτ (Sum.inl q))
  have τu (q : y.manifold) : (τ ⟨m.upper q, m.upper_mem q⟩).1 = m'.lower q :=
    congrArg Subtype.val (hτ (Sum.inr q))
  have hfold (a b : c.boundarySet) :
      Cobordism.FoldRel m a.1 b.1 ↔ Cobordism.FoldRel m' (τ a).1 (τ b).1 := by
    have hl (a : c.boundarySet) (q : y.manifold) : (τ a).1 = m'.upper q ↔ a.1 = m.lower q := by
      rw [← τl, Subtype.val_inj, τ.injective.eq_iff, Subtype.ext_iff]
    have hu (a : c.boundarySet) (q : y.manifold) : (τ a).1 = m'.lower q ↔ a.1 = m.upper q := by
      rw [← τu, Subtype.val_inj, τ.injective.eq_iff, Subtype.ext_iff]
    unfold Cobordism.FoldRel
    rw [Subtype.val_inj, Subtype.val_inj, τ.injective.eq_iff]
    refine or_congr_right (exists_congr fun q => ?_)
    rw [hu a, hl b, hl a, hu b, or_comm]
  obtain ⟨κ⟩ := c.nonempty_boundaryCollar
  obtain ⟨κ'⟩ := c'.nonempty_boundaryCollar
  let S : Sheet c.boundarySet := C.sheet κ (Homeomorph.refl _)
  let S' : Sheet c.boundarySet := C'.sheet κ' τ
  have hS (a : c.boundarySet) : S.lam (a, 0) = C.glue a.1 := C.sheet_lam κ (Homeomorph.refl _) a
  have hS' (a : c.boundarySet) : S'.lam (a, 0) = C'.glue (τ a).1 := C'.sheet_lam κ' τ a
  have hm : Matched S S' := fun a b => by
    rw [hS, hS, hS', hS']
    exact (C.glue_eq_iff _ _).trans ((hfold a b).trans (C'.glue_eq_iff _ _).symm)
  have hD (a b : d.data.2.manifold) : D.glue a = D.glue b ↔ Cobordism.FoldRel md a b :=
    D.glue_eq_iff a b
  have lr (q : y.manifold) : D.glue (g.left (m.lower q)) = D.glue (g.right (m'.upper q)) :=
    (hD _ _).mpr (Or.inr ⟨q, Or.inl ⟨(g.lower_eq q).symm, (g.upper_eq q).symm⟩⟩)
  have ul (q : y.manifold) : D.glue (g.left (m.upper q)) = D.glue (g.right (m'.lower q)) :=
    congrArg D.glue ((g.eq_iff _ _).mpr ⟨q, rfl, rfl⟩)
  have cross (a : c.data.2.manifold) (b : c'.data.2.manifold) (q : y.manifold)
      (ha : g.left a = md.lower q) (hb : g.right b = md.upper q) :
      a = m.lower q ∧ b = m'.upper q :=
    ⟨g.injective_left (ha.trans (g.lower_eq q)), g.injective_right (hb.trans (g.upper_eq q))⟩
  have turned (a : c.data.2.manifold) (b : c'.data.2.manifold) (q : y.manifold)
      (ha : g.left a = md.upper q) (hb : g.right b = md.lower q) :
      a = m.upper q ∧ b = m'.lower q := by
    rw [g.upper_eq] at ha
    rw [g.lower_eq] at hb
    obtain ⟨v, rfl, hv⟩ := (g.eq_iff _ _).mp ha
    obtain ⟨w, hw, rfl⟩ := (g.eq_iff _ _).mp hb.symm
    obtain ⟨rfl, h1⟩ := (m'.lower_eq_upper_iff v q).mp hv.symm
    obtain ⟨rfl, -⟩ := (m.lower_eq_upper_iff v w).mp hw
    exact ⟨rfl, rfl⟩
  let Q : Seam S S' :=
    { P := D.manifold.space
      compact := D.manifold.compact
      hausdorff := D.manifold.hausdorff
      i := D.glue.comp g.left
      i' := D.glue.comp g.right
      cover := fun z => by
        obtain ⟨a, rfl⟩ := D.surjective z
        have ha : a ∈ range g.left ∪ range g.right := g.range_union ▸ mem_univ a
        rcases ha with ⟨b, rfl⟩ | ⟨b, rfl⟩
        exacts [Or.inl ⟨b, rfl⟩, Or.inr ⟨b, rfl⟩]
      injective_i := fun a b e => by
        rcases (hD _ _).mp e with h | ⟨q, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
        · exact g.injective_left h
        · rw [g.upper_eq] at hb
          rw [g.lower_eq] at ha
          obtain ⟨w, rfl, hw⟩ := (g.eq_iff _ _).mp hb
          obtain ⟨rfl, h1⟩ := (m'.lower_eq_upper_iff w q).mp hw.symm
          rw [g.injective_left ha]
          exact (m.lower_eq_upper_iff w w).mpr ⟨rfl, h1⟩
        · rw [g.upper_eq] at ha
          rw [g.lower_eq] at hb
          obtain ⟨w, rfl, hw⟩ := (g.eq_iff _ _).mp ha
          obtain ⟨rfl, h1⟩ := (m'.lower_eq_upper_iff w q).mp hw.symm
          rw [g.injective_left hb]
          exact ((m.lower_eq_upper_iff w w).mpr ⟨rfl, h1⟩).symm
      injective_i' := fun a b e => by
        rcases (hD _ _).mp e with h | ⟨q, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
        · exact g.injective_right h
        · rw [g.lower_eq] at ha
          rw [g.upper_eq] at hb
          obtain ⟨w, hw, rfl⟩ := (g.eq_iff _ _).mp ha.symm
          obtain ⟨rfl, h1⟩ := (m.lower_eq_upper_iff q w).mp hw
          rw [g.injective_right hb]
          exact (m'.lower_eq_upper_iff q q).mpr ⟨rfl, h1⟩
        · rw [g.upper_eq] at ha
          rw [g.lower_eq] at hb
          obtain ⟨w, hw, rfl⟩ := (g.eq_iff _ _).mp hb.symm
          obtain ⟨rfl, h1⟩ := (m.lower_eq_upper_iff q w).mp hw
          rw [g.injective_right ha]
          exact ((m'.lower_eq_upper_iff q q).mpr ⟨rfl, h1⟩).symm
      eq_iff := fun a b => by
        have zero (p : c.data.2.manifold) (p' : c'.data.2.manifold) :
            (∃ t : c.boundarySet, p = S.collar (t, 0) ∧ p' = S'.collar (t, 0)) ↔
              ∃ t : c.boundarySet, p = t.1 ∧ p' = (τ t).1 :=
          exists_congr fun t => by
            rw [show S.collar (t, 0) = t.1 from κ.zero t,
              show S'.collar (t, 0) = (τ t).1 from κ'.zero (τ t)]
        refine Iff.trans ?_ (zero a b).symm
        constructor
        · intro e
          rcases (hD _ _).mp e with h | ⟨q, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩
          · obtain ⟨q, rfl, rfl⟩ := (g.eq_iff _ _).mp h
            exact ⟨⟨_, m.upper_mem q⟩, rfl, (τu q).symm⟩
          · obtain ⟨rfl, rfl⟩ := cross _ _ q ha hb
            exact ⟨⟨_, m.lower_mem q⟩, rfl, (τl q).symm⟩
          · obtain ⟨rfl, rfl⟩ := turned _ _ q ha hb
            exact ⟨⟨_, m.upper_mem q⟩, rfl, (τu q).symm⟩
        · rintro ⟨t, rfl, rfl⟩
          obtain ⟨u, rfl⟩ := hs t
          rcases u with q | q
          · rw [show (τ (s (Sum.inl q))).1 = m'.upper q from τl q]
            exact lr q
          · rw [show (τ (s (Sum.inr q))).1 = m'.lower q from τu q]
            exact ul q }
  obtain ⟨z, z', zd, hz, hz', hzd, hch⟩ := g.chain
  obtain ⟨wC, hwC, hfC, hrC⟩ := C.sub_glue_mem hz
  obtain ⟨wC', hwC', hfC', hrC'⟩ := C'.sub_glue_mem hz'
  obtain ⟨wD, hwD, hfD, hrD⟩ := D.sub_glue_mem hzd
  have hB : C.glue '' c.boundarySet ⊆ range fun a => S.lam (a, 0) := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨⟨a, ha⟩, hS ⟨a, ha⟩⟩
  have hB' : C'.glue '' c'.boundarySet ⊆ range fun a => S'.lam (a, 0) := by
    rintro _ ⟨a, ha, rfl⟩
    refine ⟨τ.symm ⟨a, ha⟩, (hS' _).trans ?_⟩
    rw [τ.apply_symm_apply]
  have hBD (a : c.boundarySet) : D.glue (g.left a.1) ∈ range fun t => Q.i (S.collar (t, 0)) :=
    ⟨a, congrArg (fun p => D.glue (g.left p)) (κ.zero a)⟩
  have weaken {X : Type} [TopologicalSpace X] {U V : Set X} (h : U ⊆ V) (N : ℕ) :
      LinearMap.range (boundary ℤ N) ⊔ supportedIn ℤ U N ≤
        LinearMap.range (boundary ℤ N) ⊔ supportedIn ℤ V N :=
    sup_le_sup_left (Finsupp.supported_mono (show simplicesIn U N ⊆ simplicesIn V N from
      fun _ hf t => h (hf t))) _
  have hcur : push ℤ ((Homeomorph.refl D.manifold.space : D.manifold.space ≃ₜ Q.P) :
        C(D.manifold.space, Q.P)) (k + n + 1) wD -
        (push ℤ Q.i (k + n + 1) z + push ℤ Q.i' (k + n + 1) z') ∈
      LinearMap.range (boundary ℤ (k + n + 1)) ⊔
        supportedIn ℤ (range fun a => Q.i (S.collar (a, 0))) (k + n + 1) := by
    have e0 : push ℤ ((Homeomorph.refl D.manifold.space : D.manifold.space ≃ₜ Q.P) :
        C(D.manifold.space, Q.P)) (k + n + 1) wD = wD := by
      change push ℤ (ContinuousMap.id D.manifold.space) (k + n + 1) wD = wD
      rw [push_id]
    have h1 : wD - push ℤ D.glue (k + n + 1) zd ∈
        LinearMap.range (boundary ℤ (k + n + 1)) ⊔
          supportedIn ℤ (range fun a => Q.i (S.collar (a, 0))) (k + n + 1) := by
      refine weaken ?_ _ hrD
      rintro _ ⟨a, ha, rfl⟩
      rw [md.boundarySet_eq] at ha
      rcases ha with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · rw [g.lower_eq]
        exact hBD ⟨_, m.lower_mem q⟩
      · rw [g.upper_eq, ← lr]
        exact hBD ⟨_, m.lower_mem q⟩
    have h2 := push_mem_sup D.glue (d.boundarySet ∪ g.left '' c.boundarySet)
      (range fun a => Q.i (S.collar (a, 0))) (by
        rintro a (ha | ⟨b, hb, rfl⟩)
        · rw [md.boundarySet_eq] at ha
          rcases ha with ⟨q, rfl⟩ | ⟨q, rfl⟩
          · rw [g.lower_eq]
            exact hBD ⟨_, m.lower_mem q⟩
          · rw [g.upper_eq, ← lr]
            exact hBD ⟨_, m.lower_mem q⟩
        · exact hBD ⟨b, hb⟩) (k + n + 1) _ hch
    have h3 := Submodule.add_mem _ h1 h2
    rw [map_sub, map_add, push_comp, push_comp, sub_add_sub_cancel] at h3
    rw [e0]
    exact h3
  have side {c₀ : Cobordism y y} {m₀ : c₀.Marking} (C₀ : Cobordism.Closure m₀)
      (w : Chains ℤ C₀.manifold.space (k + n + 1))
      (u : Chains ℤ c₀.data.2.manifold (k + n + 1)) (B : Set C₀.manifold.space)
      (hB : C₀.glue '' c₀.boundarySet ⊆ B)
      (hr : w - push ℤ C₀.glue (k + n + 1) u ∈ LinearMap.range (boundary ℤ (k + n + 1)) ⊔
        supportedIn ℤ (C₀.glue '' c₀.boundarySet) (k + n + 1)) :
      push ℤ ((Homeomorph.refl C₀.manifold.space : _ ≃ₜ C₀.manifold.space) :
          C(C₀.manifold.space, C₀.manifold.space)) (k + n + 1) w -
          push ℤ C₀.glue (k + n + 1) u ∈
        LinearMap.range (boundary ℤ (k + n + 1)) ⊔ supportedIn ℤ B (k + n + 1) := by
    have e0 : push ℤ ((Homeomorph.refl C₀.manifold.space : _ ≃ₜ C₀.manifold.space) :
        C(C₀.manifold.space, C₀.manifold.space)) (k + n + 1) w = w := by
      change push ℤ (ContinuousMap.id C₀.manifold.space) (k + n + 1) w = w
      rw [push_id]
    rw [e0]
    exact weaken hB _ hr
  let : ChartedSpace (Fin (k + n + 1) → ℝ) S.M := C.manifold.charts
  let : ChartedSpace (Fin (k + n + 1) → ℝ) S'.M := C'.manifold.charts
  have : SecondCountableTopology S.M := C.manifold.secondCountable
  have : SecondCountableTopology S'.M := C'.manifold.secondCountable
  exact torus_sum_eq (S := S) (S' := S') hm Q D.manifold C.manifold C'.manifold
    (Homeomorph.refl _) (Homeomorph.refl _) (Homeomorph.refl _) wD wC wC' hwD hwC hwC' hfD hfC
    hfC' z z' (side C wC z _ hB hrC) (side C' wC' z' _ hB' hrC') hcur D.torus C.torus C'.torus
    (fun a => by
      rw [hS, hS']
      refine (C.torus_glue a.1).trans (Eq.trans ?_ (C'.torus_glue (τ a).1).symm)
      obtain ⟨u, rfl⟩ := hs a
      rcases u with q | q
      · rw [show (τ (s (Sum.inl q))).1 = m'.upper q from τl q]
        exact (m.map_lower q).2.trans (m'.map_upper q).2.symm
      · rw [show (τ (s (Sum.inr q))).1 = m'.lower q from τu q]
        exact (m.map_upper q).2.trans (m'.map_lower q).2.symm)
    (fun a => by
      exact (D.torus_glue (g.left a)).trans ((g.torus_left a).trans (C.torus_glue a).symm))
    (fun a => by
      exact (D.torus_glue (g.right a)).trans ((g.torus_right a).trans (C'.torus_glue a).symm))
    D.smooth C.smooth C'.smooth p j hj hp x LD LC LC' hLD hLC hLC'

end Novikov.WallSurgery.Tori
