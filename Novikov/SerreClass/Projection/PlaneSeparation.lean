module

public import Novikov.ThomSpace

@[expose] public section

noncomputable section

open Matrix Function Set Topology Novikov.ThomSpace

namespace Novikov.HomotopySphere

theorem compactSpace_frame (q k : ℕ) : CompactSpace (Frame q k) := by
  have hc : IsClosed {A : Matrix (Fin q) (Fin k) ℝ | A.transpose * A = 1} :=
    isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
  have hb : {A : Matrix (Fin q) (Fin k) ℝ | A.transpose * A = 1} ⊆
      Set.pi univ fun _ => Set.pi univ fun _ => Icc (-1) 1 := by
    intro A hA i _ j _
    have h := congrFun (congrFun hA j) j
    rw [mul_apply, Matrix.one_apply_eq] at h
    have h1 : A i j * A i j ≤ 1 := by
      rw [← h]
      exact Finset.single_le_sum (f := fun a => A.transpose j a * A a j)
        (fun a _ => mul_self_nonneg (A a j)) (Finset.mem_univ i)
    exact abs_le.1 (abs_le_one_iff_mul_self_le_one.2 h1)
  exact isCompact_iff_compactSpace.1
    ((isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset
      hc hb)

instance t2Space_orientedPlane (q k : ℕ) : T2Space (OrientedPlane q k) := by
  refine (t2Space_iff_of_isOpenQuotientMap (isOpenQuotientMap_orientedPlane (q := q) (k := k))).2 ?_
  have hF : CompactSpace (Frame q k) := compactSpace_frame q k
  have hS : CompactSpace {g : Frame k k // g.1.det = 1} := by
    have : CompactSpace (Frame k k) := compactSpace_frame k k
    exact isCompact_iff_compactSpace.1 (IsClosed.isCompact
      (isClosed_eq (Continuous.matrix_det continuous_subtype_val) continuous_const))
  have hmem : ∀ g : {g : Frame k k // g.1.det = 1},
      g.1.1 ∈ specialOrthogonalGroup (Fin k) ℝ := fun g =>
    mem_specialOrthogonalGroup_iff.2 ⟨(mem_orthogonalGroup_iff' (Fin k) ℝ).2 g.1.2, g.2⟩
  have e : {p : Frame q k × Frame q k | Quotient.mk (frameSetoid q k) p.1 =
      Quotient.mk (frameSetoid q k) p.2} =
      range fun z : Frame q k × {g : Frame k k // g.1.det = 1} =>
        (z.1, (⟨z.1.1 * z.2.1.1, mul_mem_frame z.1.2 (hmem z.2)⟩ : Frame q k)) := by
    ext ⟨A, B⟩
    constructor
    · intro h
      obtain ⟨g, hg, h⟩ := Quotient.exact h
      have h' := mem_specialOrthogonalGroup_iff.1 hg
      exact ⟨(A, ⟨⟨g, (mem_orthogonalGroup_iff' (Fin k) ℝ).1 h'.1⟩, h'.2⟩),
        Prod.ext rfl (Subtype.ext h.symm)⟩
    · rintro ⟨⟨C, g⟩, h⟩
      obtain ⟨h1, h2⟩ := Prod.mk.inj h
      subst h1 h2
      exact Quotient.sound ⟨g.1.1, hmem g, rfl⟩
  rw [e]
  refine (isCompact_range (continuous_fst.prodMk (Continuous.subtype_mk ?_ _))).isClosed
  exact (continuous_subtype_val.comp continuous_fst).matrix_mul
    (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))

end Novikov.HomotopySphere
