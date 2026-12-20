module

public import NovikovDefinitions.OrbitTransport

public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.SingleObj
public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Novikov.CrossedProduct.Involution
public import Novikov.CrossedProduct.Subgroup
public import Novikov.OrbitCategory
public import Novikov.Induced

@[expose] public section

noncomputable section

open CategoryTheory
open scoped ENNReal NNReal

namespace Novikov

universe u v

structure TransportGroupoid (G : Type u) [Group G] (S : Type v) [MulAction G S] where
  point : S

namespace TransportGroupoid

variable {G : Type u} [Group G] {S : Type v} [MulAction G S]

@[reducible] instance : Groupoid (TransportGroupoid G S) where
  Hom s t := {g : G // g • s.point = t.point}
  id s := ⟨1, one_smul G s.point⟩
  comp f g := ⟨g.val * f.val, by rw [mul_smul, f.property, g.property]⟩
  id_comp f := Subtype.ext (mul_one f.val)
  comp_id f := Subtype.ext (one_mul f.val)
  assoc f g h := Subtype.ext (mul_assoc h.val g.val f.val).symm
  inv f := ⟨f.val⁻¹, (congrArg (fun x => f.val⁻¹ • x) f.property.symm).trans (inv_smul_smul f.val _)⟩
  inv_comp f := Subtype.ext (mul_inv_cancel f.val)
  comp_inv f := Subtype.ext (inv_mul_cancel f.val)

abbrev label {s t : TransportGroupoid G S} (f : s ⟶ t) : G := f.val

theorem label_smul {s t : TransportGroupoid G S} (f : s ⟶ t) :
    label f • s.point = t.point := f.property

theorem hom_ext {s t : TransportGroupoid G S} {f g : s ⟶ t} (h : label f = label g) : f = g :=
  Subtype.ext h

abbrev homOfLabel {s t : TransportGroupoid G S} (g : G) (h : g • s.point = t.point) :
    s ⟶ t := ⟨g, h⟩

abbrev inductionCornerObj (H : Subgroup G) (s : TransportGroupoid H S) :
    TransportGroupoid G (S × (G ⧸ H)) := ⟨(s.point, ((1 : G) : G ⧸ H))⟩

def inductionCornerMap (H : Subgroup G) {s t : TransportGroupoid H S} (f : s ⟶ t) :
    inductionCornerObj H s ⟶ inductionCornerObj H t := by
  let h : H := label f
  refine homOfLabel (h : G) ?_
  apply Prod.ext
  · exact label_smul f
  · exact show (h : G) ∈ MulAction.stabilizer G ((1 : G) : G ⧸ H) from
      (MulAction.stabilizer_quotient H).symm ▸ h.property

def inductionCorner (H : Subgroup G) :
    TransportGroupoid H S ⥤ TransportGroupoid G (S × (G ⧸ H)) where
  obj := inductionCornerObj H
  map := inductionCornerMap H
  map_id _ := Subtype.ext rfl
  map_comp _ _ := Subtype.ext rfl

instance inductionCorner_faithful (H : Subgroup G) :
    (inductionCorner (S := S) H).Faithful where
  map_injective h := by
    apply hom_ext
    apply Subtype.ext
    exact congrArg (fun f => label f) h

instance inductionCorner_full (H : Subgroup G) :
    (inductionCorner (S := S) H).Full where
  map_surjective {s t} f := by
    let g : G := label f
    have hf := label_smul f
    change g • (s.point, ((1 : G) : G ⧸ H)) = (t.point, ((1 : G) : G ⧸ H)) at hf
    have hH : g ∈ H := by
      have hh : g ∈ MulAction.stabilizer G ((1 : G) : G ⧸ H) := congrArg Prod.snd hf
      exact (MulAction.stabilizer_quotient H) ▸ hh
    let k : s ⟶ t := homOfLabel (⟨g, hH⟩ : H) (congrArg Prod.fst hf)
    exact ⟨k, Subtype.ext rfl⟩

instance inductionCorner_essSurj (H : Subgroup G) :
    (inductionCorner (S := S) H).EssSurj where
  mem_essImage y := by
    let x := y.point
    let g := x.2.out
    let s : TransportGroupoid H S := ⟨g⁻¹ • x.1⟩
    let f : (inductionCorner H).obj s ⟶ y := homOfLabel g (by
      change g • (g⁻¹ • x.1, ((1 : G) : G ⧸ H)) = y.point
      apply Prod.ext
      · exact smul_inv_smul g x.1
      · change g • ((1 : G) : G ⧸ H) = x.2
        calc
          _ = (g : G ⧸ H) := by rw [MulAction.Quotient.smul_coe, smul_eq_mul, mul_one]
          _ = x.2 := QuotientGroup.out_eq' x.2)
    exact ⟨s, ⟨asIso f⟩⟩

instance inductionCorner_equivalence (H : Subgroup G) :
    (inductionCorner (S := S) H).IsEquivalence where

def inductionEquivalence (H : Subgroup G) :
    TransportGroupoid H S ≌ TransportGroupoid G (S × (G ⧸ H)) :=
  (inductionCorner H).asEquivalence

theorem finite_inducedHom (H : Subgroup G) [Finite H]
    (s t : TransportGroupoid G (S × (G ⧸ H))) : Finite (s ⟶ t) := by
  let e := inductionEquivalence (S := S) H
  have : Finite (e.inverse.obj s ⟶ e.inverse.obj t) := by
    change Finite {h : H // h • (e.inverse.obj s).point = (e.inverse.obj t).point}
    infer_instance
  exact Finite.of_injective e.inverse.map e.inverse.map_injective

end TransportGroupoid

open Bost

namespace TransportCategory

universe w

variable {G : Type u} [Group G] {S : Type v} [MulAction G S]
variable {A : Type w} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
variable {α : IsometricAction ℂ G A}

omit [CompleteSpace A] in
theorem Matches.one (s : S) : Matches s s (1 : CrossedProduct α) := by
  classical
  intro g hg
  apply CrossedProduct.single_apply_of_ne
  intro h
  exact hg (h.symm ▸ one_smul G s)

omit [CompleteSpace A] in
theorem Matches.mul {s t u : S} {a b : CrossedProduct α}
    (ha : Matches t u a) (hb : Matches s t b) : Matches s u (a * b) := by
  intro k hk
  rw [CrossedProduct.mul_apply]
  suffices h : ∀ g, a g * α g (b (g⁻¹ * k)) = 0 by simp [h]
  intro g
  by_cases hg : g • t = u
  · have hgb : (g⁻¹ * k) • s ≠ t := by
      intro he
      apply hk
      calc
        k • s = g • ((g⁻¹ * k) • s) := by rw [← mul_smul, mul_inv_cancel_left]
        _ = u := by rw [he, hg]
    rw [hb _ hgb, map_zero, mul_zero]
  · rw [ha _ hg, zero_mul]

abbrev labels (s t : Obj α S) : Type u := {g : G // g • s.point = t.point}

def homLpEquiv (s t : Obj α S) :
    (s ⟶ t) ≃ lp (fun _ : labels s t => A) 1 where
  toFun a := ⟨fun g => a.val g,
    memℓp_gen (by
      have h := a.val.summable_norm.comp_injective
        (show Function.Injective (fun g : labels s t => (g : G)) from Subtype.val_injective)
      simpa [Function.comp_def] using h)⟩
  invFun a := by
    let e : labels s t → G := Subtype.val
    have he : Function.Injective e := Subtype.val_injective
    have hs : Summable (fun g : labels s t => ‖a g‖) := by
      have hh := (lp.memℓp a).summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)
      simpa using hh
    let b : CrossedProduct α := CrossedProduct.mk (Function.extend e a 0) (by
      refine (he.summable_iff fun g hg => ?_).1 ?_
      · rw [Function.extend_apply' _ _ _ hg]
        simp
      · simpa [Function.comp_def, he.extend_apply] using hs)
    exact ⟨b, fun g hg =>
      Function.extend_apply' _ _ _ (by rintro ⟨h, rfl⟩; exact hg h.property)⟩
  left_inv a := by
    apply Subtype.ext
    apply CrossedProduct.ext
    intro g
    by_cases h : g • s.point = t.point
    · exact (Subtype.val_injective (p := fun k : G => k • s.point = t.point)).extend_apply _ _
        (⟨g, h⟩ : labels s t)
    · rw [CrossedProduct.mk_apply, Function.extend_apply' _ _ _ (by
        rintro ⟨k, rfl⟩
        exact h k.property)]
      exact (a.property g h).symm
  right_inv a := by
    refine lp.ext (E := fun _ : labels s t => A) (p := 1) ?_
    funext g
    exact (Subtype.val_injective (p := fun k : G => k • s.point = t.point)).extend_apply _ _ g

theorem norm_homLpEquiv (s t : Obj α S) (a : s ⟶ t) :
    ‖homLpEquiv s t a‖ = ‖a.val‖ := by
  rw [CrossedProduct.norm_eq_tsum, lp.norm_eq_tsum_rpow (by norm_num)]
  simp only [ENNReal.toReal_one, Real.rpow_one, div_one]
  change (∑' g : labels s t, ‖a.val (g : G)‖) = ∑' g : G, ‖a.val g‖
  refine Function.Injective.tsum_eq (g := (fun g : labels s t => (g : G)))
    Subtype.val_injective (f := fun g : G => ‖a.val g‖) ?_
  intro g hg
  have h : g • s.point = t.point := by
    by_contra hn
    exact hg (by change ‖a.val g‖ = 0; rw [a.property g hn, norm_zero])
  exact ⟨⟨g, h⟩, rfl⟩

variable {T : Type*} [MulAction G T]

def isotropyInclusion (s : Obj α S) :
    CrossedProduct (α.restrict (MulAction.stabilizer G s.point).subtype) →+* End s where
  toFun a := End.of ⟨CrossedProduct.subgroupInclusion α (MulAction.stabilizer G s.point) a,
    fun g hg => CrossedProduct.mapDomain_apply_of_notMem _ Subtype.val_injective a (by
      rintro ⟨h, rfl⟩
      exact hg h.property)⟩
  map_zero' := End.ext (Subtype.ext (map_zero _))
  map_one' := End.ext (Subtype.ext (map_one _))
  map_add' a b := End.ext (Subtype.ext (map_add _ a b))
  map_mul' a b := End.ext (Subtype.ext (map_mul _ a b))

def isotropyEndEquiv (s : Obj α S) :
    CrossedProduct (α.restrict (MulAction.stabilizer G s.point).subtype) ≃+* End s :=
  RingEquiv.ofBijective (isotropyInclusion s) ⟨by
    intro a b h
    apply CrossedProduct.ext
    intro g
    have hh := congrArg (fun p : End s => p.asHom.val g) h
    exact (CrossedProduct.mapDomain_apply _ Subtype.val_injective a g).symm.trans
      (hh.trans (CrossedProduct.mapDomain_apply _ Subtype.val_injective b g)),
    by
      intro a
      let p : CrossedProduct α := a.asHom.val
      let b : CrossedProduct (α.restrict (MulAction.stabilizer G s.point).subtype) :=
        CrossedProduct.mk (fun h => p h) (p.summable_norm.comp_injective Subtype.val_injective)
      refine ⟨b, End.ext (Subtype.ext ?_)⟩
      apply CrossedProduct.ext
      intro g
      change CrossedProduct.subgroupInclusion α (MulAction.stabilizer G s.point) b g = p g
      by_cases hg : g ∈ MulAction.stabilizer G s.point
      · exact CrossedProduct.mapDomain_apply _ Subtype.val_injective b ⟨g, hg⟩
      · have hn : g ∉ (MulAction.stabilizer G s.point).subtype.range := by
          rintro ⟨h, hh⟩
          exact hg (hh ▸ h.property)
        exact (CrossedProduct.mapDomain_apply_of_notMem _ Subtype.val_injective b hn).trans
          (a.asHom.property g hg).symm⟩

variable [StarRing A] [CStarRing A] [α.PreservesStar]

theorem Matches.star {s t : S} {a : CrossedProduct α} (ha : Matches s t a) :
    Matches t s (star a) := by
  intro g hg
  rw [CrossedProduct.star_apply, ha g⁻¹ (by
    intro he
    exact hg ((congrArg (fun x => g • x) he).symm.trans (smul_inv_smul g s))),
    star_zero, map_zero]

theorem adjoint_add {s t : Obj α S} (f g : s ⟶ t) : adjoint (f + g) = adjoint f + adjoint g :=
  Subtype.ext (star_add f.val g.val)

theorem adjoint_smul [StarModule ℂ A] {s t : Obj α S} (r : ℂ) (f : s ⟶ t) :
    adjoint (r • f) = star r • adjoint f := Subtype.ext (star_smul r f.val)

theorem adjoint_adjoint {s t : Obj α S} (f : s ⟶ t) :
    adjoint (adjoint f) = f :=
  Subtype.ext (star_star f.val)

theorem adjoint_comp {s t u : Obj α S} (f : s ⟶ t) (g : t ⟶ u) :
    adjoint (f ≫ g) = adjoint g ≫ adjoint f :=
  Subtype.ext (star_mul g.val f.val)

theorem adjoint_id (s : Obj α S) : adjoint (𝟙 s) = 𝟙 s :=
  Subtype.ext (star_one (CrossedProduct α))

instance (s : Obj α S) : StarRing (End s) where
  star f := End.of (adjoint f.asHom)
  star_involutive f := End.ext (adjoint_adjoint f.asHom)
  star_mul f g := End.ext (Subtype.ext (star_mul f.asHom.val g.asHom.val))
  star_add f g := End.ext (adjoint_add f.asHom g.asHom)

def isotropyEndStarEquiv (s : Obj α S) :
    CrossedProduct (α.restrict (MulAction.stabilizer G s.point).subtype) ≃⋆+* End s where
  toRingEquiv := isotropyEndEquiv s
  map_star' a := End.ext (Subtype.ext
    (CrossedProduct.extend_star α (MulAction.stabilizer G s.point).subtype Subtype.val_injective a))


variable (α)

def groupArrow {s t : Obj α S} (g : G) (h : g • s.point = t.point) : s ⟶ t :=
  ⟨CrossedProduct.single g 1, fun k hk =>
    CrossedProduct.single_apply_of_ne (by intro e; exact hk (e ▸ h)) 1⟩

omit [StarRing A] [CStarRing A] [α.PreservesStar] in
theorem groupArrow_comp {s t u : Obj α S} (g : G) (h : G)
    (hg : g • s.point = t.point) (hh : h • t.point = u.point) :
    groupArrow α g hg ≫ groupArrow α h hh =
      groupArrow α (h * g) (by rw [mul_smul, hg, hh]) := by
  apply Subtype.ext
  change CrossedProduct.single h (1 : A) * CrossedProduct.single g 1 =
    CrossedProduct.single (h * g) 1
  rw [CrossedProduct.single_mul_single, map_one, mul_one]

theorem groupArrow_adjoint {s t : Obj α S} (g : G) (hg : g • s.point = t.point) :
    adjoint (groupArrow α g hg) =
      groupArrow α g⁻¹ ((congrArg (fun x => g⁻¹ • x) hg.symm).trans (inv_smul_smul g _)) := by
  apply Subtype.ext
  change Bost.CrossedProduct.involution α (Bost.CrossedProduct.single g 1) =
    Bost.CrossedProduct.single g⁻¹ 1
  rw [Bost.CrossedProduct.involution_single, star_one, map_one]

def groupArrowIso {s t : Obj α S} (g : G) (h : g • s.point = t.point) : s ≅ t where
  hom := groupArrow α g h
  inv := adjoint (groupArrow α g h)
  hom_inv_id := by
    rw [groupArrow_adjoint, groupArrow_comp]
    apply Subtype.ext
    change CrossedProduct.single (α := α) (g⁻¹ * g) 1 = 1
    rw [inv_mul_cancel, CrossedProduct.one_def]
  inv_hom_id := by
    rw [groupArrow_adjoint, groupArrow_comp]
    apply Subtype.ext
    change CrossedProduct.single (α := α) (g * g⁻¹) 1 = 1
    rw [mul_inv_cancel, CrossedProduct.one_def]

variable {α}

def isotropyFunctor (s : Obj α S) :
    SingleObj (CrossedProduct (α.restrict (MulAction.stabilizer G s.point).subtype)) ⥤ Obj α S :=
  SingleObj.functor (isotropyEndEquiv s).toMonoidHom

instance isotropyFunctor_faithful (s : Obj α S) : (isotropyFunctor s).Faithful where
  map_injective h := (isotropyEndEquiv s).injective (End.ext h)

instance isotropyFunctor_full (s : Obj α S) : (isotropyFunctor s).Full where
  map_surjective f := ⟨(isotropyEndEquiv s).symm (End.of f),
    congrArg End.asHom ((isotropyEndEquiv s).apply_symm_apply _)⟩

instance isotropyFunctor_essSurj [MulAction.IsPretransitive G S] (s : Obj α S) :
    (isotropyFunctor s).EssSurj where
  mem_essImage t := by
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq G s.point t.point
    exact ⟨SingleObj.star _, ⟨groupArrowIso α g hg⟩⟩

instance isotropyFunctor_equivalence [MulAction.IsPretransitive G S] (s : Obj α S) :
    (isotropyFunctor s).IsEquivalence where

def orbitTransportEquivalence [MulAction.IsPretransitive G S] (s : Obj α S) :
    SingleObj (CrossedProduct (α.restrict (MulAction.stabilizer G s.point).subtype)) ≌ Obj α S :=
  (isotropyFunctor s).asEquivalence

end TransportCategory

end Novikov
