module

public import Novikov.WallSurgery.Tori.NormalPasting
public import Novikov.WallSurgery.Normal.Surgery
public import Novikov.WallSurgery.Tori.Signature.TraceLocal
public import Novikov.WallSurgery.Tori.Signature.SurgeryPull

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.SmoothCobordism (CompactManifold SurgeryTube Surgery HandleSphere openUnitBall)
open _root_.Novikov.WallSurgery.Normal (NormalMap ProjectionBundle)

variable {k n q r : ℕ} {y' : StructureRep k n} {ξ ξ' η : ProjectionBundle (Target (k + 1) n)}
  {P : NormalMap.{0} ξ (k + 1 + n)} {P' : NormalMap.{0} ξ' (k + 1 + n)}
  {R : NormalMap.{0} η (k + 1 + n)}

structure NormalPasting.Surgered (G : NormalPasting P P' R y') (T : SurgeryTube P.manifold q r)
    {W : CompactManifold.{0} (manifoldModel (k + 1 + n))} (s : Surgery T W) where
  total : CompactManifold.{0} (manifoldModel (k + 1 + n))
  tube : SurgeryTube R.manifold q r
  tube_apply : ∀ p, tube.toFun p = G.left.incl (T.toFun p)
  surgery : Surgery tube total
  left : C(W, total)
  right : C(P'.manifold, total)
  isLocalDiffeomorphAt_incl_tube : ∀ p, IsLocalDiffeomorphAt (manifoldModel (k + 1 + n))
    (manifoldModel (k + 1 + n)) ∞ G.left.incl (T.toFun p)
  mem_left : ∀ a : T.complement, G.left.incl a.1 ∈ tube.complement
  left_old : ∀ a : T.complement, left (s.old a) = surgery.old ⟨G.left.incl a.1, mem_left a⟩
  left_new : ∀ z, left (s.new z) = surgery.new z
  mem_right : ∀ w, G.right.incl w ∈ tube.complement
  right_old : ∀ w, right w = surgery.old ⟨G.right.incl w, mem_right w⟩
  face_mem : ∀ x, G.face x ∈ T.complement
  injective_left : Injective left
  injective_right : Injective right
  range_union : range left ∪ range right = univ
  eq_iff : ∀ p p', left p = right p' ↔
    ∃ x, p = s.old ⟨G.face x, face_mem x⟩ ∧ p' = G.face' x
  isLocalDiffeomorphAt_left : ∀ w ∉ (manifoldModel (k + 1 + n)).boundary W,
    IsLocalDiffeomorphAt (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) ∞ left w
  isLocalDiffeomorphAt_right : ∀ w ∉ (manifoldModel (k + 1 + n)).boundary P'.manifold,
    IsLocalDiffeomorphAt (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) ∞ right w

theorem exists_surgery_of_succ {N M q r : ℕ} (e : N = M + 1)
    (V : CompactManifold.{0} (manifoldModel N)) (T : SurgeryTube V q r) :
    ∃ W : CompactManifold.{0} (manifoldModel N), Nonempty (Surgery T W) := by
  subst e
  exact Normal.exists_surgery T

theorem NormalPasting.nonempty_surgered (G : NormalPasting P P' R y')
    (T : SurgeryTube P.manifold q r)
    {W : CompactManifold.{0} (manifoldModel (k + 1 + n))} (s : Surgery T W) :
    Nonempty (G.Surgered T s) := by
  have h1 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have interior (p) : T.toFun p ∉ (manifoldModel (k + 1 + n)).boundary P.manifold := fun h =>
    (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 h
      (((T.isSmoothOpenEmbedding.isLocalDiffeomorph p).isInteriorPoint_iff h1).1
        BoundarylessManifold.isInteriorPoint)
  have inclT (p) := G.left.isLocalDiffeomorphAt_incl (T.toFun p) (interior p)
  have tubeDiff : IsLocalDiffeomorph ((𝓡 (q - 1)).prod (𝓡 (r + 1))) (manifoldModel (k + 1 + n)) ∞
      (G.left.incl ∘ T.toFun) := fun p =>
    (T.isSmoothOpenEmbedding.isLocalDiffeomorph p).comp (manifoldModel (k + 1 + n)) _ (inclT p)
  let Td : SurgeryTube R.manifold q r :=
    { dim_eq := T.dim_eq
      toFun := G.left.incl ∘ T.toFun
      isSmoothOpenEmbedding :=
        ⟨IsOpenEmbedding.of_continuous_injective_isOpenMap
          (G.left.incl.continuous.comp T.isSmoothOpenEmbedding.isOpenEmbedding.continuous)
          (G.injective_left.comp T.isSmoothOpenEmbedding.isOpenEmbedding.injective)
          tubeDiff.isOpenMap, tubeDiff⟩ }
  have memLeft (a : T.complement) : G.left.incl a.1 ∈ Td.complement := by
    rintro ⟨z, hz⟩
    exact a.2 ⟨z, G.injective_left hz⟩
  have notRight (p) (w : P'.manifold) : G.left.incl (T.toFun p) ≠ G.right.incl w := by
    intro h
    obtain ⟨x, hx, -⟩ := (G.eq_iff _ _).1 h
    exact interior p (hx ▸ G.face_mem x)
  have memRight (w) : G.right.incl w ∈ Td.complement := by
    rintro ⟨z, hz⟩
    exact notRight _ w hz
  have faceMem (x) : G.face x ∈ T.complement := by
    rintro ⟨z, hz⟩
    exact interior (z, 0) (by
      rw [show T.toFun (z, 0) = G.face x from hz]
      exact G.face_mem x)
  obtain ⟨E, ⟨sd⟩⟩ := exists_surgery_of_succ (M := k + n) (by omega) R.manifold Td
  have glue (a : T.complement) (z : openUnitBall q × HandleSphere (r + 1))
      (h : s.old a = s.new z) : sd.old ⟨G.left.incl a.1, memLeft a⟩ = sd.new z := by
    obtain ⟨hx, t, ht, ha⟩ := (s.old_eq_new a z.1 z.2).1 h
    exact (sd.old_eq_new _ z.1 z.2).2 ⟨hx, t, ht, congrArg G.left.incl ha⟩
  have cover (w : W) : w ∈ range s.old ∨ w ∈ range s.new := by
    have : w ∈ range s.old ∪ range s.new := s.covers ▸ mem_univ w
    exact this
  have so := s.old_isSmoothOpenEmbedding
  have sn := s.new_isSmoothOpenEmbedding
  classical
  let f : W → E := fun w =>
    if h : w ∈ range s.old then sd.old ⟨G.left.incl h.choose.1, memLeft h.choose⟩
    else sd.new ((cover w).resolve_left h).choose
  have fold (a : T.complement) : f (s.old a) = sd.old ⟨G.left.incl a.1, memLeft a⟩ := by
    have h : s.old a ∈ range s.old := mem_range_self a
    have e : h.choose = a := so.isOpenEmbedding.injective h.choose_spec
    simp only [f, dite_eq_left h, e]
  have fnew (z) : f (s.new z) = sd.new z := by
    by_cases h : s.new z ∈ range s.old
    · obtain ⟨a, ha⟩ := h
      rw [← ha, fold]
      exact glue a z ha
    · have hz := ((cover (s.new z)).resolve_left h).choose_spec
      have e : ((cover (s.new z)).resolve_left h).choose = z :=
        sn.isOpenEmbedding.injective hz
      simp only [f, dite_eq_right h, e]
  let H : T.complement → E := fun a => sd.old ⟨G.left.incl a.1, memLeft a⟩
  have Gdiff (a : T.complement) (ha : a.1 ∉ (manifoldModel (k + 1 + n)).boundary P.manifold) :
      IsLocalDiffeomorphAt (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) ∞ H a := by
    have h2 := (isLocalDiffeomorphAt_opensVal T.complement a).comp
      (manifoldModel (k + 1 + n)) _ (G.left.isLocalDiffeomorphAt_incl a.1 ha)
    have h3 := isLocalDiffeomorphAt_opens_codRestrict h2 Td.complement memLeft
    exact h3.comp (manifoldModel (k + 1 + n)) _
      (sd.old_isSmoothOpenEmbedding.isLocalDiffeomorph _)
  have localOld (a : T.complement) (ha : a.1 ∉ (manifoldModel (k + 1 + n)).boundary P.manifold) :
      IsLocalDiffeomorphAt (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) ∞ f
        (s.old a) := by
    refine SurgeryTrace.isLocalDiffeomorphAt_of_comp (so.isLocalDiffeomorph a) ?_
    rw [show f ∘ s.old = H from funext fold]
    exact Gdiff a ha
  have localNew (z) :
      IsLocalDiffeomorphAt (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) ∞ f
        (s.new z) := by
    refine SurgeryTrace.isLocalDiffeomorphAt_of_comp (sn.isLocalDiffeomorph z) ?_
    rw [show f ∘ s.new = sd.new from funext fnew]
    exact sd.new_isSmoothOpenEmbedding.isLocalDiffeomorph z
  have fc : Continuous f := by
    refine continuous_iff_continuousAt.2 fun w => ?_
    rcases cover w with ⟨a, rfl⟩ | ⟨z, rfl⟩
    · refine so.isOpenEmbedding.continuousAt_iff.1 ?_
      rw [show f ∘ s.old = H from funext fold]
      exact (sd.old_isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
        ((G.left.incl.continuous.comp continuous_subtype_val).subtype_mk _)).continuousAt
    · exact (localNew z).contMDiffAt.continuousAt
  let g : P'.manifold → E := fun w => sd.old ⟨G.right.incl w, memRight w⟩
  have gc : Continuous g := sd.old_isSmoothOpenEmbedding.isOpenEmbedding.continuous.comp
    (G.right.incl.continuous.subtype_mk _)
  have finj : Injective f := by
    intro w w' h
    rcases cover w with ⟨a, rfl⟩ | ⟨z, rfl⟩ <;> rcases cover w' with ⟨a', rfl⟩ | ⟨z', rfl⟩
    · rw [fold, fold] at h
      have e := congrArg Subtype.val (sd.old_isSmoothOpenEmbedding.isOpenEmbedding.injective h)
      rw [Subtype.ext (G.injective_left e)]
    · rw [fold, fnew] at h
      obtain ⟨hx, t, ht, ha⟩ := (sd.old_eq_new _ z'.1 z'.2).1 h
      exact (s.old_eq_new a z'.1 z'.2).2 ⟨hx, t, ht, G.injective_left ha⟩
    · rw [fnew, fold] at h
      obtain ⟨hx, t, ht, ha⟩ := (sd.old_eq_new _ z.1 z.2).1 h.symm
      exact ((s.old_eq_new a' z.1 z.2).2 ⟨hx, t, ht, G.injective_left ha⟩).symm
    · rw [fnew, fnew] at h
      rw [sd.new_isSmoothOpenEmbedding.isOpenEmbedding.injective h]
  refine ⟨
    { total := E
      tube := Td
      tube_apply := fun _ => rfl
      surgery := sd
      left := ⟨f, fc⟩
      right := ⟨g, gc⟩
      isLocalDiffeomorphAt_incl_tube := inclT
      mem_left := memLeft
      left_old := fold
      left_new := fnew
      mem_right := memRight
      right_old := fun _ => rfl
      face_mem := faceMem
      injective_left := finj
      injective_right := fun w w' h => G.injective_right (congrArg Subtype.val
        (sd.old_isSmoothOpenEmbedding.isOpenEmbedding.injective h))
      range_union := ?_
      eq_iff := fun p p' => ?_
      isLocalDiffeomorphAt_left := fun w hw => ?_
      isLocalDiffeomorphAt_right := fun w hw => ?_ }⟩
  · refine eq_univ_of_forall fun z => ?_
    have hz : z ∈ range sd.old ∪ range sd.new := sd.covers ▸ mem_univ z
    rcases hz with ⟨b, rfl⟩ | ⟨w, rfl⟩
    · have hb : b.1 ∈ range G.left.incl ∪ range G.right.incl := G.range_union ▸ mem_univ _
      rcases hb with ⟨a, ha⟩ | ⟨w, hw⟩
      · have ac : a ∈ T.complement := by
          rintro ⟨t, ht⟩
          exact b.2 ⟨t, (congrArg G.left.incl ht).trans ha⟩
        exact Or.inl ⟨s.old ⟨a, ac⟩, (fold _).trans (congrArg sd.old (Subtype.ext ha))⟩
      · exact Or.inr ⟨w, congrArg sd.old (Subtype.ext hw)⟩
    · exact Or.inl ⟨s.new w, fnew w⟩
  · change f p = g p' ↔ _
    constructor
    · intro h
      rcases cover p with ⟨a, rfl⟩ | ⟨z, rfl⟩
      · rw [fold] at h
        have e := congrArg Subtype.val (sd.old_isSmoothOpenEmbedding.isOpenEmbedding.injective h)
        obtain ⟨x, hx, hx'⟩ := (G.eq_iff _ _).1 e
        exact ⟨x, congrArg s.old (Subtype.ext hx), hx'⟩
      · rw [fnew] at h
        obtain ⟨-, t, -, ha⟩ := (sd.old_eq_new _ z.1 z.2).1 h.symm
        exact (notRight _ p' ha.symm).elim
    · rintro ⟨x, rfl, rfl⟩
      rw [fold]
      exact congrArg sd.old (Subtype.ext ((G.eq_iff _ _).2 ⟨x, rfl, rfl⟩))
  · change IsLocalDiffeomorphAt (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) ∞ f w
    rcases cover w with ⟨a, rfl⟩ | ⟨z, rfl⟩
    · refine localOld a fun ha => ?_
      have hi : (manifoldModel (k + 1 + n)).IsInteriorPoint (s.old a) :=
        ((manifoldModel (k + 1 + n)).isInteriorPoint_iff_not_isBoundaryPoint _).2 hw
      have ha' : (manifoldModel (k + 1 + n)).IsInteriorPoint a :=
        ((so.isLocalDiffeomorph a).isInteriorPoint_iff h1).2 hi
      have hv := ((isLocalDiffeomorphAt_opensVal T.complement a).isInteriorPoint_iff h1).1 ha'
      exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 ha hv
    · exact localNew z
  · change IsLocalDiffeomorphAt (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) ∞ g w
    have h3 := isLocalDiffeomorphAt_opens_codRestrict
      (G.right.isLocalDiffeomorphAt_incl w hw) Td.complement memRight
    exact h3.comp (manifoldModel (k + 1 + n)) _
      (sd.old_isSmoothOpenEmbedding.isLocalDiffeomorph _)

end Novikov.WallSurgery.Tori
