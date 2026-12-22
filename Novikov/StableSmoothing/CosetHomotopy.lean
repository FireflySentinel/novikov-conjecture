module

public import Novikov.StableSmoothing.Fibration

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

namespace Novikov.StableSmoothing

variable {G H : SimplexCategoryᵒᵖ ⥤ GrpCat.{0}} (ι : H ⟶ G)

def CosetSphere (k : ℕ) :=
  {g : G.obj (op ⦋k⦌) //
    ∀ (m : ℕ) (f : ⦋m⦌ ⟶ ⦋k⦌), m < k → (G.map f.op).hom g ∈ (ι.app (op ⦋m⦌)).hom.range}

def CosetHomotopic {k : ℕ} (x y : CosetSphere ι k) : Prop :=
  ∃ w : G.obj (op ⦋k+1⦌),
    (∀ i : Fin (k+2), i.val < k →
      (G.map (SimplexCategory.δ i).op).hom w ∈ (ι.app (op ⦋k⦌)).hom.range) ∧
    x.val⁻¹ * (G.map (SimplexCategory.δ (Fin.last k).castSucc).op).hom w ∈ (ι.app (op ⦋k⦌)).hom.range ∧
    y.val⁻¹ * (G.map (SimplexCategory.δ (Fin.last (k+1))).op).hom w ∈ (ι.app (op ⦋k⦌)).hom.range

def CosetHomotopyGroup (k : ℕ) := Quot (CosetHomotopic ι (k := k))

end Novikov.StableSmoothing
