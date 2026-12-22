module

public import Novikov.HomotopySphere.CollaredPair
public import Novikov.HomotopySphere.Gluing
public import Novikov.HomotopySphere.ProductModel
public import Novikov.SmoothCobordism.Basic
public import NovikovDefinitions.HigherSignature
public import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance

@[expose] public section

noncomputable section

open Set Function Metric Topology CategoryTheory
open scoped Manifold ContDiff unitInterval NNReal

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel CompactManifold)

structure OrientedHomotopySphere (n : ℕ) extends ClosedOrientedManifold.{u} n where
  smooth : letI := charts; IsManifold (closedModel n) ∞ space
  homotopyEquivSphere : Nonempty
    (ContinuousMap.HomotopyEquiv space (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1))

namespace OrientedHomotopySphere

variable {n : ℕ} (M : OrientedHomotopySphere.{u} n)

instance : T2Space M.space := M.hausdorff

instance : CompactSpace M.space := M.toClosedOrientedManifold.compact

instance : SecondCountableTopology M.space := M.toClosedOrientedManifold.secondCountable

instance : ChartedSpace (Fin n → ℝ) M.space := M.charts

instance : IsManifold (closedModel n) ∞ M.space := M.smooth

end OrientedHomotopySphere

structure HCobordism {n : ℕ} (M₀ M₁ : OrientedHomotopySphere.{u} n) where
  total : CompactManifold.{u} (manifoldModel (n + 1))
  inl : ContinuousMap.HomotopyEquiv M₀.space total
  inr : ContinuousMap.HomotopyEquiv M₁.space total
  inl_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ inl
  inr_isSmoothEmbedding :
    Manifold.IsSmoothEmbedding (closedModel n) (manifoldModel (n + 1)) ∞ inr
  disjoint_range : Disjoint (range inl) (range inr)
  boundary_total : (manifoldModel (n + 1)).boundary total = range inl ∪ range inr
  map_fundamentalClass :
    integralHomologyMap (TopCat.ofHom inl.toFun) n M₀.fundamentalClass =
      integralHomologyMap (TopCat.ofHom inr.toFun) n M₁.fundamentalClass

def HCobordism.refl {n : ℕ} (M : OrientedHomotopySphere.{u} n) : HCobordism M M where
  total := productCompactManifold M.space
  inl := endHomotopyEquiv M.space 0
  inr := endHomotopyEquiv M.space 1
  inl_isSmoothEmbedding :=
    isSmoothEmbedding_productEnd M.space 0 (IccLeftChart 0 1) (ite_eq_left zero_lt_one)
      (sub_zero 0)
  inr_isSmoothEmbedding :=
    isSmoothEmbedding_productEnd M.space 1 (IccRightChart 0 1) (ite_eq_right (lt_irrefl 1))
      (sub_self 1)
  disjoint_range := by
    refine disjoint_range_iff.2 fun x y h => ?_
    exact zero_ne_one (congrArg Prod.snd h)
  boundary_total := by
    refine (boundary_productCompactManifold M.space).trans ?_
    refine Set.ext fun p : M.space × I => ⟨?_, ?_⟩
    · rintro ⟨-, h | h⟩
      · exact Or.inl ⟨p.1, Prod.ext rfl h.symm⟩
      · exact Or.inr ⟨p.1, Prod.ext rfl h.symm⟩
    · rintro (⟨x, rfl⟩ | ⟨x, rfl⟩)
      · exact ⟨mem_univ _, Or.inl rfl⟩
      · exact ⟨mem_univ _, Or.inr rfl⟩
  map_fundamentalClass := by
    have H : TopCat.Homotopy (TopCat.ofHom (endHomotopyEquiv M.space 0).toFun)
        (TopCat.ofHom (endHomotopyEquiv M.space 1).toFun) :=
      { toFun := fun z => (z.2, z.1)
        continuous_toFun := by fun_prop
        map_zero_left := fun _ => rfl
        map_one_left := fun _ => rfl }
    exact congrArg (fun f => f.hom M.fundamentalClass)
      (H.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℤ (ULift.{u} ℤ)) n)

def HCobordant {n : ℕ} (M₀ M₁ : OrientedHomotopySphere.{u} n) : Prop :=
  Nonempty (HCobordism M₀ M₁)

def HCobordism.symm {n : ℕ} {M₀ M₁ : OrientedHomotopySphere.{u} n} (c : HCobordism M₀ M₁) :
    HCobordism M₁ M₀ where
  total := c.total
  inl := c.inr
  inr := c.inl
  inl_isSmoothEmbedding := c.inr_isSmoothEmbedding
  inr_isSmoothEmbedding := c.inl_isSmoothEmbedding
  disjoint_range := c.disjoint_range.symm
  boundary_total := c.boundary_total.trans (union_comm _ _)
  map_fundamentalClass := c.map_fundamentalClass.symm

def halfLineHomeomorph : ℝ≥0 ≃ₜ EuclideanHalfSpace 1 where
  toFun s := halfLine s.1 s.2
  invFun t := ⟨t.1 0, t.2⟩
  left_inv _ := rfl
  right_inv t := halfLine_coordinate t
  continuous_toFun :=
    ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun _ => NNReal.continuous_coe)).subtype_mk _
  continuous_invFun :=
    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtype_val).subtype_mk _

theorem HCobordant.trans {n : ℕ} {M₀ M₁ M₂ : OrientedHomotopySphere.{u} n}
    (h : HCobordant M₀ M₁) (h' : HCobordant M₁ M₂) : HCobordant M₀ M₂ := by
  obtain ⟨c₁⟩ := h
  obtain ⟨c₂⟩ := h'
  have : Nonempty M₁.space := by
    obtain ⟨e⟩ := M₁.homotopyEquivSphere
    have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
      ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
    exact this.map e.invFun
  obtain ⟨κ₁, h₁, hκ₁⟩ := exists_collar c₁.inr_isSmoothEmbedding (by
    rw [c₁.boundary_total]
    exact subset_union_right)
  obtain ⟨κ₂, h₂, hκ₂⟩ := exists_collar c₂.inl_isSmoothEmbedding (by
    rw [c₂.boundary_total]
    exact subset_union_left)
  obtain ⟨W, j₁, j₂, hj₁, hj₂, hglue, hcover, hinter, ⟨F₁, hF₁, he₁⟩, ⟨F₂, hF₂, he₂⟩, hbd⟩ :=
    exists_glued { carrier := M₁.space } c₁.total c₂.total κ₁ κ₂ h₁ h₂
  have hr₁ : (range fun x => κ₁ (x, halfLine 0 le_rfl)) = range c₁.inr := by
    exact congrArg range (funext hκ₁)
  have hr₂ : (range fun x => κ₂ (x, halfLine 0 le_rfl)) = range c₂.inl := by
    exact congrArg range (funext hκ₂)
  rw [hr₁] at hF₁ hbd
  rw [hr₂] at hF₂ hbd
  have hg : ∀ x, j₁ (c₁.inr x) = j₂ (c₂.inl x) := fun x => by
    have e := hglue x
    rwa [hκ₁, hκ₂] at e
  have hi : ∀ a b, j₁ a = j₂ b → ∃ x, a = c₁.inr x ∧ b = c₂.inl x := fun a b h => by
    obtain ⟨x, ha, hb⟩ := hinter a b h
    exact ⟨x, ha.trans (hκ₁ x), hb.trans (hκ₂ x)⟩
  obtain ⟨D₁, hD₁0, hD₁1, hD₁A⟩ := exists_strongDeformationRetraction_of_collar
    c₁.inr.toFun (κ₁ ∘ Prod.map id halfLineHomeomorph)
    (h₁.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap halfLineHomeomorph.isOpenEmbedding))
    hκ₁ ⟨c₁.inr, rfl⟩
  obtain ⟨D₂, hD₂0, hD₂1, hD₂A⟩ := exists_strongDeformationRetraction_of_collar
    c₂.inl.toFun (κ₂ ∘ Prod.map id halfLineHomeomorph)
    (h₂.isOpenEmbedding.comp (IsOpenEmbedding.id.prodMap halfLineHomeomorph.isOpenEmbedding))
    hκ₂ ⟨c₂.inl, rfl⟩
  obtain ⟨E₁, hE₁⟩ := exists_homotopyEquiv_of_glued j₁ j₂ hj₁ c₁.inr.toFun c₂.inl.toFun
    c₂.inl_isSmoothEmbedding.isEmbedding.injective hg hcover hi hj₂ D₂ hD₂0 hD₂1 hD₂A
  obtain ⟨E₂, hE₂⟩ := exists_homotopyEquiv_of_glued j₂ j₁ hj₂ c₂.inl.toFun c₁.inr.toFun
    c₁.inr_isSmoothEmbedding.isEmbedding.injective (fun x => (hg x).symm)
    (by rw [union_comm]; exact hcover)
    (fun b a h => by
      obtain ⟨x, ha, hb⟩ := hi a b h.symm
      exact ⟨x, hb, ha⟩) hj₁ D₁ hD₁0 hD₁1 hD₁A
  have h₀ : ∀ x, c₁.inl x ∈ F₁.source := fun x => by
    rw [hF₁]
    exact disjoint_left.1 c₁.disjoint_range (mem_range_self x)
  have h₂' : ∀ x, c₂.inr x ∈ F₂.source := fun x => by
    rw [hF₂]
    exact disjoint_right.1 c₂.disjoint_range (mem_range_self x)
  refine ⟨{
    total := W
    inl := c₁.inl.trans E₁
    inr := c₂.inr.trans E₂
    inl_isSmoothEmbedding := ?_
    inr_isSmoothEmbedding := ?_
    disjoint_range := ?_
    boundary_total := ?_
    map_fundamentalClass := ?_ }⟩
  · have e : ⇑(c₁.inl.trans E₁) = j₁ ∘ c₁.inl := funext fun x => DFunLike.congr_fun hE₁ _
    rw [e]
    exact isSmoothEmbedding_comp_of_eqOn c₁.inl_isSmoothEmbedding j₁.continuous hj₁ F₁ h₀ he₁
  · have e : ⇑(c₂.inr.trans E₂) = j₂ ∘ c₂.inr := funext fun x => DFunLike.congr_fun hE₂ _
    rw [e]
    exact isSmoothEmbedding_comp_of_eqOn c₂.inr_isSmoothEmbedding j₂.continuous hj₂ F₂ h₂' he₂
  · refine disjoint_range_iff.2 fun x y h => ?_
    have h' : j₁ (c₁.inl x) = j₂ (c₂.inr y) :=
      (DFunLike.congr_fun hE₁ (c₁.inl x)).symm.trans
        (h.trans (DFunLike.congr_fun hE₂ (c₂.inr y)))
    obtain ⟨z, hz, -⟩ := hi _ _ h'
    exact disjoint_left.1 c₁.disjoint_range (mem_range_self x) ⟨z, hz.symm⟩
  · have e₁ : range (c₁.inl.trans E₁) = j₁ '' range c₁.inl := by
      rw [← range_comp]
      exact congrArg range (funext fun x => DFunLike.congr_fun hE₁ _)
    have e₂ : range (c₂.inr.trans E₂) = j₂ '' range c₂.inr := by
      rw [← range_comp]
      exact congrArg range (funext fun x => DFunLike.congr_fun hE₂ _)
    rw [hbd, e₁, e₂, c₁.boundary_total, c₂.boundary_total, union_sdiff_right,
      union_sdiff_left, c₁.disjoint_range.sdiff_eq_left, c₂.disjoint_range.symm.sdiff_eq_left]
  · have e₁ : TopCat.ofHom (c₁.inl.trans E₁).toFun =
        TopCat.ofHom c₁.inl.toFun ≫ TopCat.ofHom j₁ := by
      rw [← hE₁]
      rfl
    have e₂ : TopCat.ofHom (c₂.inr.trans E₂).toFun =
        TopCat.ofHom c₂.inr.toFun ≫ TopCat.ofHom j₂ := by
      rw [← hE₂]
      rfl
    have e₃ : TopCat.ofHom c₁.inr.toFun ≫ TopCat.ofHom j₁ =
        TopCat.ofHom c₂.inl.toFun ≫ TopCat.ofHom j₂ :=
      TopCat.hom_ext (ContinuousMap.ext hg)
    have hcomp : ∀ {X Y Z : TopCat.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (z : integralHomology X n),
        integralHomologyMap (f ≫ g) n z = integralHomologyMap g n (integralHomologyMap f n z) := by
      intro X Y Z f g z
      unfold integralHomologyMap
      rw [Functor.map_comp]
      rfl
    rw [e₁, e₂, hcomp, hcomp, c₁.map_fundamentalClass, ← hcomp, e₃, hcomp,
      c₂.map_fundamentalClass]

theorem hCobordant_equivalence (n : ℕ) : Equivalence (HCobordant.{u} (n := n)) where
  refl := fun M => ⟨HCobordism.refl M⟩
  symm := fun ⟨c⟩ => ⟨c.symm⟩
  trans := HCobordant.trans

def hCobordismSetoid (n : ℕ) : Setoid (OrientedHomotopySphere.{u} n) :=
  ⟨HCobordant, hCobordant_equivalence n⟩

def Theta (n : ℕ) : Type (u + 1) :=
  Quotient (hCobordismSetoid.{u} n)

end Novikov.HomotopySphere
