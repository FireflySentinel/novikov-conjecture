module

public import NovikovDefinitions.Curvature

@[expose] public section

noncomputable section

namespace Novikov.Gr

variable {A : Type*} [Ring A]

def barFun (f : Gr A) : Gr A := ⟨fun I => (-1 : ℤ) ^ I.card • f I⟩

end Novikov.Gr
