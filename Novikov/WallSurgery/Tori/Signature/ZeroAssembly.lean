module

public import Novikov.WallSurgery.Tori.Signature.SurgeryAssembly
public import Novikov.WallSurgery.Tori.Signature.ZeroBox

@[expose] public section

noncomputable section

namespace Novikov.WallSurgery.Tori

theorem Cobordism.exists_surgery_stack_zero {n : ℕ} (h : 5 ≤ 0 + n) (he : Even (0 + n))
    {y : StructureRep 0 n} (hy : IsStandard y) (s : SignatureIndex 0 n) :
    ∃ (cs : Cobordism y y) (κ : ℚ), κ ≠ 0 ∧
      ∀ (ms : cs.Marking) (Cs : Cobordism.Closure ms) (s' : SignatureIndex 0 n),
        Cs.number s' = if s' = s then κ else 0 := by
  obtain ⟨m, C, hd, M, D, par, surgery⟩ := Cobordism.exists_surgery_stack_of_box h he s
  obtain ⟨Z⟩ := nonempty_zeroCylinder y (by omega : 0 < n)
  obtain ⟨w, hw⟩ := Z.exists_homotopyEquiv hy
  exact surgery (y := y) (Z.cobordism hy) (Z.marking hy)
    ((Z.cobordism hy).hasObstruction_zero_of_homotopyEquiv h he w hw)
    (Z.normalBox C hy hd M D par) rfl (fun q hq => Z.mem_outside_normalBox C hy hd M D par q hq)
    fun a w => congrArg Prod.snd (Z.targetMap_box C hy (a, w))

end Novikov.WallSurgery.Tori
