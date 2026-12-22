module

public import Novikov.WallSurgery.Tori.CobordismPaste
public import Novikov.WallSurgery.Tori.CobordismFaceCollar
public import Novikov.WallSurgery.Tori.FaceRetract
public import Novikov.WallSurgery.Tori.PastingCompatible

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Normal (NormalMap ProjectionBundle StableFraming appendStab)
open _root_.Novikov.WallSurgery.Even (BundleOrientation)

variable {k n : ℕ} {y y' y'' : StructureRep k n} {ξ ξ' η : ProjectionBundle (Target (k + 1) n)}

structure NormalPastedSide (P : NormalMap.{0} ξ (k + 1 + n)) (R : NormalMap.{0} η (k + 1 + n))
    where
  incl : C(P.manifold, R.manifold)
  isLocalDiffeomorphAt_incl : ∀ w ∉ (manifoldModel (k + 1 + n)).boundary P.manifold,
    IsLocalDiffeomorphAt (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) ∞ incl w
  fold : C(Target (k + 1) n, Target (k + 1) n)
  homotopic_fold : fold.Homotopic (ContinuousMap.id _)
  map_incl : ∀ w, R.map (incl w) = fold (P.map w)
  torus_fold : ∀ z, (fold z).2 = z.2
  coefficient : ProjectionBundle (Target (k + 1) n)
  stab : ℕ
  framing : StableFraming (manifoldModel (k + 1 + n)) (coefficient.pullback P.map) stab
  framingIso : FramingIso P.framing framing
  stab_eq : R.stab = stab
  amb_eq : η.amb = coefficient.amb
  rank_eq : η.rank = coefficient.rank
  frame : unitInterval × P.manifold →
    (Fin (k + 1 + n) → ℝ) →L[ℝ] (Fin (k + 1 + n) → ℝ)
  continuousOn_frame : ContinuousOn frame
    {p | p.2 ∉ (manifoldModel (k + 1 + n)).boundary P.manifold}
  frame_zero : ∀ w ∉ (manifoldModel (k + 1 + n)).boundary P.manifold,
    frame (0, w) = ContinuousLinearMap.id ℝ _
  det_frame : ∀ t, ∀ w ∉ (manifoldModel (k + 1 + n)).boundary P.manifold, (frame (t, w)).det ≠ 0
  shift : C(Target (k + 1) n, (Fin η.amb → ℝ) →L[ℝ] (Fin coefficient.amb → ℝ))
  bijOn_shift : ∀ z, BijOn (shift z) {v | η.proj (fold z) v = v} {v | coefficient.proj z v = v}
  proj_shift : ∀ z v, coefficient.proj z (shift z v) = shift z (η.proj (fold z) v)
  framing_incl : ∀ w ∉ (manifoldModel (k + 1 + n)).boundary P.manifold,
    ∀ (v : TangentSpace (manifoldModel (k + 1 + n)) w) b u,
      let z := framing.toFun w (v, shift (P.map w) b, u ∘ Fin.cast stab_eq.symm)
      R.framing.toFun (incl w)
          (mfderiv (manifoldModel (k + 1 + n)) (manifoldModel (k + 1 + n)) incl w v, b, u) =
        (frame (1, w) z.1, z.2.1 ∘ Fin.cast rank_eq, z.2.2 ∘ Fin.cast stab_eq)

structure IsSeamCollar {P : NormalMap.{0} ξ (k + 1 + n)} (face : y'.manifold → P.manifold)
    (κ : y'.manifold × unitInterval → P.manifold) : Prop where
  continuous : Continuous κ
  zero : ∀ q, κ (q, 0) = face q
  injOn : InjOn κ {p | (p.2 : ℝ) < 1}
  isLocalDiffeomorphAt : ∀ q ∉ (manifoldModel (k + n)).boundary y'.manifold, ∀ τ : unitInterval,
    (τ : ℝ) < 1 → IsLocalDiffeomorphAt ((manifoldModel (k + n)).prod (𝓡∂ 1))
      (manifoldModel (k + 1 + n)) ∞ κ (q, τ)

structure NormalPasting (P : NormalMap.{0} ξ (k + 1 + n)) (P' : NormalMap.{0} ξ' (k + 1 + n))
    (R : NormalMap.{0} η (k + 1 + n)) (y' : StructureRep k n) where
  left : NormalPastedSide P R
  right : NormalPastedSide P' R
  injective_left : Injective left.incl
  injective_right : Injective right.incl
  range_union : range left.incl ∪ range right.incl = univ
  face : y'.manifold → P.manifold
  face' : y'.manifold → P'.manifold
  face_mem : ∀ q, face q ∈ (manifoldModel (k + 1 + n)).boundary P.manifold
  face'_mem : ∀ q, face' q ∈ (manifoldModel (k + 1 + n)).boundary P'.manifold
  eq_iff : ∀ p p', left.incl p = right.incl p' ↔ ∃ q, p = face q ∧ p' = face' q
  collar : y'.manifold × unitInterval → P.manifold
  collar' : y'.manifold × unitInterval → P'.manifold
  isSeamCollar : IsSeamCollar face collar
  isSeamCollar' : IsSeamCollar face' collar'
  retract : HasRetractNeighbourhoods face
  retract' : HasRetractNeighbourhoods face'
  face_torus : ∀ q, (P.map (face q)).2 = (y'.map q).2
  orient : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) ξ
  orient' : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) ξ'
  orientR : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) η
  left_compatible : IsShiftCompatible left.fold left.framingIso.bundleMap left.shift
    left.framingIso.rank_add left.rank_eq orient orientR
  right_compatible : IsShiftCompatible right.fold right.framingIso.bundleMap right.shift
    right.framingIso.rank_add right.rank_eq orient' orientR

def NormalPasting.symm {P : NormalMap.{0} ξ (k + 1 + n)} {P' : NormalMap.{0} ξ' (k + 1 + n)}
    {R : NormalMap.{0} η (k + 1 + n)} (G : NormalPasting P P' R y') : NormalPasting P' P R y' where
  left := G.right
  right := G.left
  injective_left := G.injective_right
  injective_right := G.injective_left
  range_union := (union_comm _ _).trans G.range_union
  face := G.face'
  face' := G.face
  face_mem := G.face'_mem
  face'_mem := G.face_mem
  eq_iff p p' := eq_comm.trans ((G.eq_iff p' p).trans (exists_congr fun _ => and_comm))
  collar := G.collar'
  collar' := G.collar
  isSeamCollar := G.isSeamCollar'
  isSeamCollar' := G.isSeamCollar
  retract := G.retract'
  retract' := G.retract
  face_torus q := by
    have h := (G.eq_iff (G.face q) (G.face' q)).2 ⟨q, rfl, rfl⟩
    have e := congrArg (fun z => (R.map z).2) h
    rw [G.left.map_incl, G.right.map_incl, G.left.torus_fold, G.right.torus_fold] at e
    exact e.symm.trans (G.face_torus q)
  orient := G.orient'
  orient' := G.orient
  orientR := G.orientR
  left_compatible := G.right_compatible
  right_compatible := G.left_compatible

def Cobordism.PastedSide.normalSide {a b : StructureRep k n} {c : Cobordism a b}
    {d : Cobordism y y''} (S : c.PastedSide d) : NormalPastedSide c.normalMap d.normalMap where
  incl := S.incl
  isLocalDiffeomorphAt_incl := S.isLocalDiffeomorphAt_incl
  fold := S.fold
  homotopic_fold := S.homotopic_fold
  map_incl := S.map_incl
  torus_fold := S.torus_fold
  coefficient := S.coefficient.bundle
  stab := S.stab
  framing := S.framing
  framingIso := S.framingIso
  stab_eq := S.stab_eq
  amb_eq := S.amb_eq
  rank_eq := S.rank_eq
  frame := S.frame
  continuousOn_frame := S.continuousOn_frame
  frame_zero := S.frame_zero
  det_frame := S.det_frame
  shift := S.shift
  bijOn_shift := S.bijOn_shift
  proj_shift := S.proj_shift
  framing_incl := S.framing_incl

theorem Cobordism.Pasting.exists_normalPasting {c : Cobordism y y'}
    {c' : Cobordism y' y''} {d : Cobordism y y''} {m : c.Marking} {m' : c'.Marking}
    {md : d.Marking} (P : Cobordism.Pasting m m' md)
    {ε : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) c.data.1.bundle}
    {ε' : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) c'.data.1.bundle}
    {εd : BundleOrientation (1 : FreeAbelian n →* ℤˣ) (targetCover (k + 1) n) d.data.1.bundle}
    (hε : IsShiftCompatible P.left.fold P.left.framingIso.bundleMap P.left.shift
      P.left.framingIso.rank_add P.left.rank_eq ε εd)
    (hε' : IsShiftCompatible P.right.fold P.right.framingIso.bundleMap P.right.shift
      P.right.framingIso.rank_add P.right.rank_eq ε' εd) :
    ∃ G : NormalPasting c.normalMap c'.normalMap d.normalMap y',
      G.orient = ε ∧ G.orient' = ε' ∧ G.orientR = εd := by
  obtain ⟨κ, hκ⟩ := m.exists_isFaceCollar
  obtain ⟨κ', hκ'⟩ := m'.reverse.exists_isFaceCollar
  refine ⟨
    { left := P.left.normalSide
      right := P.right.normalSide
      injective_left := P.injective_left
      injective_right := P.injective_right
      range_union := P.range_union
      face := m.upper
      face' := m'.lower
      face_mem := fun q =>
        (show m.upper q ∈ upperFace c.data.2 from m.range_upper ▸ mem_range_self q).1
      face'_mem := fun q =>
        (show m'.lower q ∈ lowerFace c'.data.2 from m'.range_lower ▸ mem_range_self q).1
      eq_iff := P.eq_iff
      collar := κ
      collar' := κ'
      isSeamCollar := ⟨hκ.continuous, hκ.zero, hκ.injOn, hκ.isLocalDiffeomorphAt⟩
      isSeamCollar' := ⟨hκ'.continuous, hκ'.zero, hκ'.injOn, hκ'.isLocalDiffeomorphAt⟩
      retract := m.hasRetractNeighbourhoods_upper
      retract' := m'.hasRetractNeighbourhoods_lower
      face_torus := fun q => (m.map_upper q).2
      orient := ε
      orient' := ε'
      orientR := εd
      left_compatible := hε
      right_compatible := hε' }, rfl, rfl, rfl⟩

end Novikov.WallSurgery.Tori
