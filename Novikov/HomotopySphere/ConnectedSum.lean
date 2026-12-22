module

public import Novikov.HomotopySphere.DiscTheorem
public import Novikov.HomotopySphere.SphereLemmas

@[expose] public section

noncomputable section

open Set Function Metric Topology CategoryTheory
open scoped Manifold ContDiff

namespace Novikov.HomotopySphere

universe u

open SmoothCobordism (closedModel)

variable {n : ℕ}

theorem HCobordant.neg {M M' : OrientedHomotopySphere.{u} n} (h : HCobordant M M') :
    HCobordant M.neg M'.neg := by
  obtain ⟨c⟩ := h
  refine ⟨{
    total := c.total
    inl := c.inl
    inr := c.inr
    inl_isSmoothEmbedding := c.inl_isSmoothEmbedding
    inr_isSmoothEmbedding := c.inr_isSmoothEmbedding
    disjoint_range := c.disjoint_range
    boundary_total := c.boundary_total
    map_fundamentalClass := ?_ }⟩
  change integralHomologyMap _ n (-M.fundamentalClass) =
    integralHomologyMap _ n (-M'.fundamentalClass)
  rw [map_neg, map_neg]
  exact congrArg _ c.map_fundamentalClass

theorem exists_addCommGroup_theta (n : ℕ) (hn : 5 ≤ n) :
    ∃ G : AddCommGroup (Theta.{u} n), ∀ M₁ M₂ M : OrientedHomotopySphere.{u} n,
      Nonempty (ConnectedSum M₁ M₂ M) →
        letI := G
        Theta.mk M = Theta.mk M₁ + Theta.mk M₂ := by
  choose sum hsum using fun M₁ M₂ : OrientedHomotopySphere.{u} n =>
    exists_connectedSum hn M₁ M₂
  have csum : ∀ M₁ M₂, ConnectedSum M₁ M₂ (sum M₁ M₂) := fun M₁ M₂ =>
    Classical.choice (hsum M₁ M₂)
  obtain ⟨S, hS⟩ := exists_standardSphere.{u} hn
  have unique : ∀ {M₁ M₂ M : OrientedHomotopySphere.{u} n}, ConnectedSum M₁ M₂ M →
      Theta.mk M = Theta.mk (sum M₁ M₂) := fun h => by
    obtain ⟨φ⟩ := nonempty_orientedDiffeomorph_of_connectedSum hn h (csum _ _)
    exact Quotient.sound (hCobordant_of_orientedDiffeomorph φ)
  have compat : ∀ M₁ M₂ M₁' M₂' : OrientedHomotopySphere.{u} n, HCobordant M₁ M₁' →
      HCobordant M₂ M₂' → Theta.mk (sum M₁ M₂) = Theta.mk (sum M₁' M₂') := by
    intro M₁ M₂ M₁' M₂' h₁ h₂
    have a : HCobordant (sum M₁ M₂) (sum M₁' M₂) :=
      hCobordant_connectedSum hn h₁ (csum _ _) (csum _ _)
    have b : HCobordant (sum M₁' M₂) (sum M₁' M₂') :=
      hCobordant_connectedSum hn h₂ (csum M₁' M₂).symm (csum M₁' M₂').symm
    exact Quotient.sound (a.trans b)
  let add : Theta.{u} n → Theta.{u} n → Theta.{u} n :=
    Quotient.lift₂ (fun M₁ M₂ => Theta.mk (sum M₁ M₂)) compat
  let neg : Theta.{u} n → Theta.{u} n :=
    Quotient.map (sa := hCobordismSetoid n) (sb := hCobordismSetoid n)
      OrientedHomotopySphere.neg fun _ _ h => HCobordant.neg h
  have add_mk : ∀ M₁ M₂, add (Theta.mk M₁) (Theta.mk M₂) = Theta.mk (sum M₁ M₂) :=
    fun _ _ => rfl
  have comm : ∀ a b, add a b = add b a := by
    refine fun a b => Quotient.inductionOn₂ a b fun M₁ M₂ => ?_
    exact unique (csum M₂ M₁).symm |>.symm
  have zero_add' : ∀ a, add (Theta.mk S) a = a := by
    refine fun a => Quotient.inductionOn a fun M => ?_
    obtain ⟨h⟩ := nonempty_connectedSum_standardSphere hn hS M
    exact (unique h).symm
  have assoc : ∀ a b c, add (add a b) c = add a (add b c) := by
    refine fun a b c => Quotient.inductionOn₃ a b c fun M₁ M₂ M₃ => ?_
    obtain ⟨φ⟩ := nonempty_orientedDiffeomorph_assoc hn (csum M₁ M₂) (csum (sum M₁ M₂) M₃)
      (csum M₂ M₃) (csum M₁ (sum M₂ M₃))
    exact Quotient.sound (hCobordant_of_orientedDiffeomorph φ)
  have neg_add' : ∀ a, add (neg a) a = Theta.mk S := by
    refine fun a => Quotient.inductionOn a fun M => ?_
    change add (Theta.mk M.neg) (Theta.mk M) = Theta.mk S
    rw [comm, add_mk]
    obtain ⟨V, β, hV⟩ := exists_contractible_bound_connectedSum_neg hn (csum M M.neg)
    exact Quotient.sound (hCobordant_standardSphere_of_contractible hn _ V β hS)
  let : Add (Theta.{u} n) := ⟨add⟩
  let : Zero (Theta.{u} n) := ⟨Theta.mk S⟩
  let : Neg (Theta.{u} n) := ⟨neg⟩
  let G : AddCommGroup (Theta.{u} n) :=
    { add := add
      add_assoc := assoc
      zero := Theta.mk S
      zero_add := zero_add'
      add_zero := fun a => (comm _ _).trans (zero_add' a)
      nsmul := nsmulRec
      neg := neg
      zsmul := zsmulRec
      neg_add_cancel := neg_add'
      add_comm := comm }
  refine ⟨G, fun M₁ M₂ M h => ?_⟩
  obtain ⟨h⟩ := h
  exact unique h

@[implicit_reducible]
def thetaAddCommGroup (n : ℕ) (hn : 5 ≤ n) : AddCommGroup (Theta.{u} n) :=
  (exists_addCommGroup_theta n hn).choose

end Novikov.HomotopySphere
