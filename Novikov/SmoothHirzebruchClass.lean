module

public import NovikovDefinitions.SmoothHirzebruchClass

@[expose] public section

noncomputable section

namespace Novikov.PontryaginDef

theorem isSmoothHirzebruchLClass_existsUnique_of_pontryagin {d : ℕ} (M : ClosedOrientedManifold.{0} d)
    (i : ℕ) (h : ∀ j : Fin i, ∃! a, IsSmoothRationalPontryagin M j.val a) :
    ∃! a, IsSmoothHirzebruchLClass M i a := by
  choose p hp hu using h
  refine ⟨hirzebruchClassFromPontryagin M.space i i p,⟨p,hp,rfl⟩,?_⟩
  rintro a ⟨p',hp',rfl⟩
  have he : p'=p := funext fun j => hu j (p' j) (hp' j)
  rw [he]

end Novikov.PontryaginDef
