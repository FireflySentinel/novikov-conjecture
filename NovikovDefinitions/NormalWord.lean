module

public import NovikovDefinitions.OperatorWords

@[expose] public section

namespace Novikov.PathCalculus

def OperatorLetter.order (a : OperatorLetter) : ℕ :=
  match a.kind with
  | .D => if a.side = .x then 0 else 2
  | _ => 1

def NormalWord (w : OperatorWord) := w.Pairwise fun a b => a.order ≤ b.order

end Novikov.PathCalculus
