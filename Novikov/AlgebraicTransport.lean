module

public import NovikovDefinitions.OrbitTransport

public import Novikov.TransportCategory
public import Novikov.GroupRing

@[expose] public section

noncomputable section

open CategoryTheory Bost

namespace Novikov.AlgebraicTransport

variable {G S : Type*} [Group G] [MulAction G S]

theorem matches_completion_iff (s t : S) (a : MonoidAlgebra ℂ G) :
    TransportCategory.Matches s t (groupRingCompletion G a) ↔ Matches s t a := Iff.rfl

theorem Matches.one (s : S) : Matches (G := G) s s (1 : MonoidAlgebra ℂ G) := by
  rw [← matches_completion_iff, map_one]
  exact TransportCategory.Matches.one s

theorem Matches.mul {s t u : S} {a b : MonoidAlgebra ℂ G}
    (ha : Matches t u a) (hb : Matches s t b) : Matches s u (a*b) := by
  rw [← matches_completion_iff, map_mul]
  exact TransportCategory.Matches.mul ((matches_completion_iff _ _ _).mpr ha)
    ((matches_completion_iff _ _ _).mpr hb)

variable {T : Type*} [MulAction G T]

theorem completion_natural (f : S →[G] T) :
    mapObjects f ⋙ (completion (G := G) (S := T)) =
      completion ⋙ TransportCategory.mapObjects (α := trivialAction (G := G)) f := by
  rfl

instance : (completion (G := G) (S := S)).Faithful where
  map_injective {s t} {f g} h := by
    apply Subtype.ext
    apply groupRingCompletion_injective G
    exact congrArg Subtype.val h

theorem completion_surjective {s t : Obj G S} [hfinite : Finite {g : G // g • s.point = t.point}] :
    Function.Surjective ((completion (G := G) (S := S)).map : (s ⟶ t) → (completion.obj s ⟶ completion.obj t)) := by
  intro f
  have hset : Set.Finite {g : G | g • s.point = t.point} :=
    @Set.toFinite G {g : G | g • s.point = t.point} hfinite
  have hfin : (Function.support (fun g => f.val g)).Finite :=
    hset.subset (by
      intro g hg
      by_contra h
      exact hg (f.property g h))
  let a : MonoidAlgebra ℂ G := MonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite (fun g => f.val g) hfin)
  have ha : Matches s.point t.point a := by
    intro g hg
    exact f.property g hg
  refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
  apply CrossedProduct.ext
  intro g
  rfl

theorem finite_labels_of_stabilizer (s t : S) [Finite (MulAction.stabilizer G s)] :
    Finite {g : G // g • s = t} := by
  classical
  by_cases h : Nonempty {g : G // g • s = t}
  · let g₀ := h.some
    let f : {g : G // g • s = t} → MulAction.stabilizer G s := fun g =>
      ⟨g₀.val⁻¹ * g.val, by
        change (g₀.val⁻¹ * g.val) • s = s
        calc
          _ = g₀.val⁻¹ • t := by rw [mul_smul, g.property]
          _ = g₀.val⁻¹ • (g₀.val • s) := congrArg (fun z : S => g₀.val⁻¹ • z) g₀.property.symm
          _ = s := inv_smul_smul _ _⟩
    exact Finite.of_injective f (by
      intro g k hgk
      apply Subtype.ext
      exact mul_left_cancel (congrArg Subtype.val hgk))
  · let : IsEmpty {g : G // g • s = t} := not_nonempty_iff.mp h
    infer_instance

theorem completionFull (h : ∀ s : S, Finite (MulAction.stabilizer G s)) :
    (completion (G := G) (S := S)).Full where
  map_surjective {s t} := by
    let : Finite (MulAction.stabilizer G s.point) := h s.point
    let : Finite {g : G // g • s.point = t.point} := finite_labels_of_stabilizer (G := G) s.point t.point
    exact completion_surjective

instance : (completion (G := G) (S := S)).EssSurj where
  mem_essImage t := by
    cases t with
    | mk p => exact ⟨⟨p⟩, ⟨Iso.refl _⟩⟩

def finiteStabilizerEquivalence (h : ∀ s : S, Finite (MulAction.stabilizer G s)) :
    Obj G S ≌ TransportCategory.Obj (trivialAction (G := G)) S := by
  letI : (completion (G := G) (S := S)).Full := completionFull h
  letI : (completion (G := G) (S := S)).IsEquivalence := {}
  exact completion.asEquivalence

theorem completion_adjoint {s t : Obj G S} (f : s ⟶ t) :
    completion.map (adjoint f) = TransportCategory.adjoint (completion.map f) :=
  Subtype.ext (groupRingCompletion_involution G f.val)

end Novikov.AlgebraicTransport
