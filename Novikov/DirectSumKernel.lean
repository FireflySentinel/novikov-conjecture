module

public import Mathlib.LinearAlgebra.DirectSum.TensorProduct

@[expose] public section

noncomputable section

open scoped Classical DirectSum

namespace Novikov

universe u v w

variable {I : Type u} {X : I → Type v} {Y : I → Type w}
    [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
    (f : ∀ i, X i →ₗ[ℤ] Y i)

def directSumKernelEquiv : (⨁ i, (f i).ker) ≃ₗ[ℤ] (DirectSum.lmap f).ker where
  toFun a := ⟨DirectSum.lmap (fun i => (f i).ker.subtype) a,by
    apply DFinsupp.ext
    intro i
    exact (a i).property⟩
  invFun b := {
    toFun i := ⟨b.val i, congrArg (fun z : ⨁ i, Y i => z i) b.property⟩
    support' := b.val.support'.map (fun s => ⟨s.val,fun i => (s.property i).imp id (fun hz=>Subtype.ext hz)⟩) }
  left_inv a := by apply DFinsupp.ext; intro i; rfl
  right_inv b := by apply Subtype.ext; apply DFinsupp.ext; intro i; rfl
  map_add' a b := Subtype.ext (map_add (DirectSum.lmap (fun i => (f i).ker.subtype)) a b)
  map_smul' r a := Subtype.ext (map_smul (DirectSum.lmap (fun i => (f i).ker.subtype)) r a)

theorem directSumKernelEquiv_lof (i : I) (a : (f i).ker) :
    (directSumKernelEquiv f (DirectSum.lof ℤ I (fun i => (f i).ker) i a)).val=
      DirectSum.lof ℤ I X i a.val :=
  DirectSum.lmap_lof _ _ _

end Novikov
