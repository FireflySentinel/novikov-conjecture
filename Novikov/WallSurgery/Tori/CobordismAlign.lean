module

public import Novikov.WallSurgery.Tori.AlignMain
public import Novikov.WallSurgery.Tori.AlignSeam

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Tori

open _root_.Novikov.WallSurgery.Normal (StableFraming)

variable {k n : ℕ} {y y' y'' : StructureRep k n}

theorem Cobordism.exists_aligned {c : Cobordism y y'} {c' : Cobordism y' y''}
    (m : c.Marking) (m' : c'.Marking)
    {κ : y'.manifold × unitInterval → c.data.2.manifold} (hκ : m.IsFaceCollar κ)
    {κ' : y'.manifold × unitInterval → c'.data.2.manifold} (hκ' : m'.reverse.IsFaceCollar κ') :
    ∃ (η : Coefficient (k + 1) n (equatorBand k)) (s : ℕ)
      (F : StableFraming (manifoldModel (k + 1 + n)) (η.bundle.pullback c.data.2.map) s)
      (F' : StableFraming (manifoldModel (k + 1 + n)) (η.reflect.bundle.pullback c'.data.2.map) s),
      StructureStandard c.data.2.collar η F 1 ∧
      StructureStandard c'.data.2.collar η.reflect F' (-1) ∧
      Nonempty (FramingIso c.data.2.framing F) ∧ Nonempty (FramingIso c'.data.2.framing F') ∧
      ∀ (q : y'.manifold) (a : TangentSpace (manifoldModel (k + n)) q) (r : ℝ) w u,
        let du : Fin (k + 1 + n) → ℝ :=
          mfderiv (manifoldModel (k + n)) (manifoldModel (k + 1 + n)) (fun p => κ (p, 0)) q a
        let dl : Fin (k + 1 + n) → ℝ :=
          mfderiv (manifoldModel (k + n)) (manifoldModel (k + 1 + n)) (fun p => κ' (p, 0)) q a
        let ν : Fin (k + 1 + n) → ℝ := m.faceNormal κ q
        let ν' : Fin (k + 1 + n) → ℝ := m'.reverse.faceNormal κ' q
        let z := F.toFun (κ (q, 0)) (du - r • ν, w, u)
        F'.toFun (κ' (q, 0)) (dl + r • ν', w, u) =
          (faceReflection n ((y'.map q).1 : EuclideanSpace ℝ (Fin k)) z.1, z.2.1, z.2.2) := by
  exact Cobordism.exists_aligned_of_faces m m' hκ hκ' fun q hq t v w u' u =>
    Cobordism.face_standard hκ hκ' q hq t v w u' u

end Novikov.WallSurgery.Tori
