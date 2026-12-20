module

public import Novikov.KKProjectiveEven

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Bost.KK Bost.MeyerNest Bost.Criterion

namespace Novikov.KK

universe v

private theorem exact_neg_first {A B D : AddCommGrpCat.{v}} {f : A ⟶ B} {g : B ⟶ D}
    (h : Function.Exact (-f) g) : Function.Exact f g := by
  intro y
  rw [h y]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨-x,f.hom.map_neg x⟩
  · rintro ⟨x,rfl⟩
    exact ⟨-x,(congrArg Neg.neg (f.hom.map_neg x)).trans (neg_neg _)⟩

private theorem exact_neg_second {A B D : AddCommGrpCat.{v}} {f : A ⟶ B} {g : B ⟶ D}
    (h : Function.Exact f (-g)) : Function.Exact f g := by
  intro y
  rw [← h y]
  exact neg_eq_zero.symm

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G]

def oddLift : Obj.{0} ℂ G ⥤ AddCommGrpCat.{1} := suspension ⋙ F0LiftUlift

instance : (oddLift (G:=G)).Additive :=
  inferInstanceAs ((suspension ⋙ F0LiftUlift (G:=G)).Additive)

local notation "F" => (oddLift (G:=G))

theorem oddLift_coneExact {t : Stable.CTri (KKCone.S : Obj.{0} ℂ G ⥤ _)}
    (ht : KKCone.coneClass.mem t) :
    Function.Exact ((F).map t.u) ((F).map t.v) ∧
    Function.Exact ((F).map t.v) ((F).map t.w) ∧
    Function.Exact ((F).map (KKCone.S.map t.w)) ((F).map t.u) := by
  obtain ⟨h₁,h₂,h₃⟩ := projectiveEvenLift_coneExact (KKCone.coneClass.susp_mem t ht)
  simp only [Stable.CTri.susp,Functor.map_neg] at h₁ h₃
  exact ⟨exact_neg_first h₁,h₂,exact_neg_second h₃⟩

end Novikov.KK
