module

public import NovikovDefinitions.GroupRing
public import NovikovDefinitions.ProjectiveAdjoint
public import NovikovDefinitions.Orbit

@[expose] public section

noncomputable section

open CategoryTheory Bost
open scoped ENNReal NNReal

namespace Novikov

universe u v

namespace TransportCategory

universe w

variable {G : Type u} [Group G] {S : Type v} [MulAction G S]
variable {A : Type w} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

def Matches (s t : S) {α : IsometricAction ℂ G A} (a : CrossedProduct α) : Prop :=
  ∀ g, g • s ≠ t → a g = 0

variable (α : IsometricAction ℂ G A)

def morphisms (s t : S) : Submodule ℂ (CrossedProduct α) where
  carrier := {a | Matches s t a}
  zero_mem' := by intro g _; rfl
  add_mem' := by
    intro a b ha hb g hg
    change a g + b g = 0
    rw [ha g hg, hb g hg, add_zero]
  smul_mem' := by
    intro r a ha g hg
    change r • a g = 0
    rw [ha g hg, smul_zero]

variable {α}

structure Obj (α : IsometricAction ℂ G A) (S : Type v) [MulAction G S] where
  point : S

@[reducible] instance : Category (Obj α S) where
  Hom s t := morphisms α s.point t.point
  id s := ⟨1, by
    intro g hg
    classical
    change lp.single (E:=fun _ : G => A) 1 (1 : G) (1 : A) g = 0
    exact lp.single_apply_ne (E:=fun _ : G => A) _ _ _ (fun he => hg (he.symm ▸ one_smul G s.point))⟩
  comp {s t u} f g := ⟨g.val * f.val, by
    intro k hk
    change (∑' h : G, g.val h * α h (f.val (h⁻¹ * k))) = 0
    suffices hz : ∀ h, g.val h * α h (f.val (h⁻¹ * k)) = 0 by simp only [hz,tsum_zero]
    intro h
    by_cases hh : h • t.point = u.point
    · have hgb : (h⁻¹ * k) • s.point ≠ t.point := by
        intro he
        apply hk
        calc
          k • s.point = h • ((h⁻¹ * k) • s.point) := by rw [← mul_smul,mul_inv_cancel_left]
          _ = u.point := by rw [he,hh]
      rw [f.property _ hgb,map_zero,mul_zero]
    · rw [g.property _ hh,zero_mul]⟩
  id_comp f := Subtype.ext (mul_one f.val)
  comp_id f := Subtype.ext (one_mul f.val)
  assoc f g h := Subtype.ext (mul_assoc h.val g.val f.val).symm

instance : Preadditive (Obj α S) where
  homGroup s t := inferInstanceAs (AddCommGroup (morphisms α s.point t.point))
  add_comp _ _ _ f f' g := Subtype.ext (mul_add g.val f.val f'.val)
  comp_add _ _ _ f g g' := Subtype.ext (add_mul g.val g'.val f.val)

instance : Linear ℂ (Obj α S) where
  homModule s t := inferInstanceAs (Module ℂ (morphisms α s.point t.point))
  smul_comp _ _ _ r f g := Subtype.ext (mul_smul_comm r g.val f.val)
  comp_smul _ _ _ f r g := Subtype.ext (smul_mul_assoc r g.val f.val)

variable {T : Type*} [MulAction G T]

def mapObjects (f : S →[G] T) : Obj α S ⥤ Obj α T where
  obj s := ⟨f s.point⟩
  map {s t} p := ⟨p.val, fun g hg => p.property g (by
    intro he
    apply hg
    exact (map_smul f g s.point).symm.trans (congrArg f he))⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

instance (f : S →[G] T) : Functor.Linear ℂ (mapObjects (α := α) f) where
  map_smul := by intros; exact Subtype.ext rfl


variable [StarRing A] [CStarRing A] [α.PreservesStar]

def adjoint {s t : Obj α S} (f : s ⟶ t) : t ⟶ s :=
  ⟨star f.val, by
    intro g hg
    change α g (star (f.val g⁻¹)) = 0
    rw [f.property g⁻¹ (by
      intro he
      exact hg ((congrArg (fun x => g • x) he).symm.trans (smul_inv_smul g _))),
      star_zero, map_zero]⟩

end TransportCategory

namespace AlgebraicTransport

variable {G S : Type*} [Group G] [MulAction G S]

abbrev trivialAction : IsometricAction ℂ G ℂ := IsometricAction.trivial

structure Obj (G S : Type*) [Group G] [MulAction G S] where
  point : S

def Matches (s t : S) (a : MonoidAlgebra ℂ G) : Prop :=
  ∀ g, g • s ≠ t → a.coeff g = 0

def morphisms (s t : S) : Submodule ℂ (MonoidAlgebra ℂ G) where
  carrier := {a | Matches s t a}
  zero_mem' := by intro g _; rfl
  add_mem' := by
    intro a b ha hb g hg
    change a.coeff g + b.coeff g = 0
    rw [ha g hg, hb g hg, add_zero]
  smul_mem' := by
    intro r a ha g hg
    change r • a.coeff g = 0
    rw [ha g hg, smul_zero]

@[reducible] instance : Category (Obj G S) where
  Hom s t := morphisms (G := G) s.point t.point
  id s := ⟨1, by
    intro g hg
    change groupRingCompletion G 1 g = 0
    rw [map_one]
    classical
    change lp.single (E:=fun _ : G => ℂ) 1 (1 : G) (1 : ℂ) g = 0
    exact lp.single_apply_ne (E:=fun _ : G => ℂ) _ _ _ (fun he => hg (he.symm ▸ one_smul G s.point))⟩
  comp {s t u} f g := ⟨g.val*f.val, by
    intro k hk
    let a : (⟨s.point⟩ : TransportCategory.Obj (trivialAction (G:=G)) S) ⟶ ⟨t.point⟩ :=
      ⟨groupRingCompletion G f.val,f.property⟩
    let b : (⟨t.point⟩ : TransportCategory.Obj (trivialAction (G:=G)) S) ⟶ ⟨u.point⟩ :=
      ⟨groupRingCompletion G g.val,g.property⟩
    change groupRingCompletion G (g.val*f.val) k = 0
    rw [map_mul]
    exact (a≫b).property k hk⟩
  id_comp f := Subtype.ext (mul_one f.val)
  comp_id f := Subtype.ext (one_mul f.val)
  assoc f g h := Subtype.ext (mul_assoc h.val g.val f.val).symm

instance : Preadditive (Obj G S) where
  homGroup s t := inferInstanceAs (AddCommGroup (morphisms (G := G) s.point t.point))
  add_comp _ _ _ f f' g := Subtype.ext (mul_add g.val f.val f'.val)
  comp_add _ _ _ f g g' := Subtype.ext (add_mul g.val g'.val f.val)

instance : Linear ℂ (Obj G S) where
  homModule s t := inferInstanceAs (Module ℂ (morphisms (G := G) s.point t.point))
  smul_comp _ _ _ r f g := Subtype.ext (mul_smul_comm r g.val f.val)
  comp_smul _ _ _ f r g := Subtype.ext (smul_mul_assoc r g.val f.val)

def completion : Obj G S ⥤ TransportCategory.Obj (trivialAction (G := G)) S where
  obj s := ⟨s.point⟩
  map {_ _} f := ⟨groupRingCompletion G f.val, f.property⟩
  map_id _ := Subtype.ext (map_one _)
  map_comp _ _ := Subtype.ext (map_mul _ _ _)

instance : Functor.Linear ℂ (completion (G := G) (S := S)) where
  map_smul := by
    intro s t f r
    apply Subtype.ext
    apply lp.ext
    funext g
    rfl

variable {T : Type*} [MulAction G T]

def mapObjects (f : S →[G] T) : Obj G S ⥤ Obj G T where
  obj s := ⟨f s.point⟩
  map {s t} a := ⟨a.val, fun g hg => a.property g (by
    intro he
    apply hg
    exact (map_smul f g s.point).symm.trans (congrArg f he))⟩
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

instance (f : S →[G] T) : Functor.Linear ℂ (mapObjects f) where
  map_smul := by intros; exact Subtype.ext rfl


def adjoint {s t : Obj G S} (f : s ⟶ t) : t ⟶ s where
  val := star f.val
  property := by
    intro g hg
    let a : (⟨s.point⟩ : TransportCategory.Obj (trivialAction (G:=G)) S) ⟶ ⟨t.point⟩ :=
      ⟨groupRingCompletion G f.val,f.property⟩
    exact (TransportCategory.adjoint a).property g hg

end AlgebraicTransport

instance transportObjects_additive {G S T A : Type*} [Group G] [MulAction G S] [MulAction G T]
    [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] {α : IsometricAction ℂ G A}
    (f : S →[G] T) : (TransportCategory.mapObjects (α:=α) f).Additive where
  map_add {_ _} _ _ := Subtype.ext rfl

instance algebraicObjects_additive {G S T : Type*} [Group G] [MulAction G S] [MulAction G T]
    (f : S →[G] T) : (AlgebraicTransport.mapObjects f).Additive where
  map_add {_ _} _ _ := Subtype.ext rfl

instance algebraicCompletion_additive {G S : Type*} [Group G] [MulAction G S] :
    (AlgebraicTransport.completion (G:=G) (S:=S)).Additive where
  map_add {_ _} f g := Subtype.ext (map_add (groupRingCompletion G) f.val g.val)

section Completed

variable {G S A : Type*} [Group G] [MulAction G S] [NormedRing A] [NormedAlgebra ℂ A]
  [CompleteSpace A] [StarRing A] [CStarRing A]
  (α : IsometricAction ℂ G A) [α.PreservesStar]

def transportAdjointData : AdditiveAdjoint (TransportCategory.Obj α S) where
  adj _ _ := {
    toFun := TransportCategory.adjoint
    map_zero' := Subtype.ext (star_zero _)
    map_add' f g := Subtype.ext (star_add f.val g.val) }
  adj_id _ := Subtype.ext (star_one _)
  adj_comp f g := Subtype.ext (star_mul g.val f.val)
  adj_adj f := Subtype.ext (star_star f.val)

end Completed

section Algebraic

variable (G S : Type*) [Group G] [MulAction G S]

def algebraicAdjointData : AdditiveAdjoint (AlgebraicTransport.Obj G S) where
  adj _ _ := {
    toFun := AlgebraicTransport.adjoint
    map_zero' := Subtype.ext (star_zero _)
    map_add' f g := Subtype.ext (star_add f.val g.val) }
  adj_id _ := Subtype.ext (star_one _)
  adj_comp f g := Subtype.ext (star_mul g.val f.val)
  adj_adj f := Subtype.ext (star_star f.val)

end Algebraic

end Novikov
