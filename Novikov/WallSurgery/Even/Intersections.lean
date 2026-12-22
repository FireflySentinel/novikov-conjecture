module

public import Novikov.WallSurgery.Even.Defs

@[expose] public section

noncomputable section

open Set Function Metric Topology TopologicalSpace Module MulOpposite Matrix
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Even

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.WallSurgery.Normal

universe u v

theorem det_prodSwap {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V] :
    LinearMap.det (LinearEquiv.prodComm ℝ V V).toLinearMap = (-1) ^ finrank ℝ V := by
  classical
  set b := finBasis ℝ V
  rw [← LinearMap.det_toMatrix (b.prod b)]
  have h : LinearMap.toMatrix (b.prod b) (b.prod b) (LinearEquiv.prodComm ℝ V V).toLinearMap =
      fromBlocks 1 0 1 1 * fromBlocks 1 (-1) 0 1 * fromBlocks 1 0 1 1 * fromBlocks 1 0 0 (-1) := by
    have h' : LinearMap.toMatrix (b.prod b) (b.prod b) (LinearEquiv.prodComm ℝ V V).toLinearMap =
        fromBlocks 0 1 1 0 := by
      refine Matrix.ext fun i j => ?_
      rcases i with i | i <;> rcases j with j | j <;>
        simp [LinearMap.toMatrix_apply, Matrix.one_apply, Finsupp.single_apply, eq_comm]
    rw [h', fromBlocks_multiply, fromBlocks_multiply, fromBlocks_multiply]
    simp
  rw [h, det_mul, det_mul, det_mul, det_fromBlocks_zero₁₂, det_fromBlocks_zero₂₁,
    det_fromBlocks_zero₂₁, det_one, det_neg, det_one, Fintype.card_fin]
  simp

theorem sign_det_coprod_swap {k : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (L : E →ₗ[ℝ] EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k))
    (D₁ D₂ : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E) :
    (SignType.sign (LinearMap.det (L ∘ₗ D₂.coprod D₁)) : ℤ) =
      Wall.sign k * (SignType.sign (LinearMap.det (L ∘ₗ D₁.coprod D₂)) : ℤ) := by
  have h : L ∘ₗ D₂.coprod D₁ = (L ∘ₗ D₁.coprod D₂) ∘ₗ
      (LinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin k)) (EuclideanSpace ℝ (Fin k))).toLinearMap := by
    refine LinearMap.ext fun x => ?_
    change L (D₂ x.1 + D₁ x.2) = L (D₁ x.2 + D₂ x.1)
    rw [add_comm]
  have hs : (SignType.sign ((-1 : ℝ) ^ k) : ℤ) = Wall.sign k := by
    rcases Nat.even_or_odd k with hk | hk
    · rw [Wall.sign, hk.neg_one_pow, hk.neg_one_pow, sign_one, SignType.coe_one]
    · rw [Wall.sign, hk.neg_one_pow, hk.neg_one_pow, sign_neg (by norm_num : (-1 : ℝ) < 0),
        SignType.coe_neg_one]
  rw [h, LinearMap.det_comp, det_prodSwap, finrank_euclideanSpace_fin, sign_mul, SignType.coe_mul,
    hs, mul_comm]

section Crossing

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {M : Type u} [TopologicalSpace M]
  {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] {w : π →* ℤˣ} {U : UniversalCover π Y}
  {φ : C(M, Y)} {j : ℕ}

theorem intUnits_mul_self (g : π) : (w g : ℤ) * (w g : ℤ) = 1 := by
  rw [← Units.val_mul, Int.units_mul_self, Units.val_one]

theorem sign_inv (g : π) : w g⁻¹ = w g := by
  rw [map_inv, Int.units_inv_eq_self]

theorem star_single (g : π) (n : ℤ) :
    star (OrientedGroupRing.toGroupRing.symm (MonoidAlgebra.single g n) : OrientedGroupRing w) =
      OrientedGroupRing.toGroupRing.symm (MonoidAlgebra.single g⁻¹ ((w g : ℤ) * n)) := by
  change (OrientedGroupRing.bar w (MonoidAlgebra.single g n)).unop = _
  rw [OrientedGroupRing.bar_single, MulOpposite.unop_op]
  rfl

theorem crossingSign_swap (o : Orientation J w U φ)
    (e : (Fin (j + 1 + (j + 1)) → ℝ) ≃L[ℝ] E) (f g : FramedSphere U φ j)
    (a b : HandleSphere (j + 2)) (h : π) (hab : h • g (b, 0) = f (a, 0)) :
    crossingSign o e g f b a = Wall.sign (j + 1) * (w h : ℤ) * crossingSign o e f g a b := by
  have hg : g (b, 0) = h⁻¹ • f (a, 0) := by rw [← hab, inv_smul_smul]
  have ho : (o.sign (g (b, 0)) : ℤ) = (w h : ℤ) * o.sign (f (a, 0)) := by
    rw [hg, o.equivariant, sign_inv, Units.val_mul]
  unfold crossingSign
  dsimp only
  rw [ho, ← LinearMap.comp_assoc, ← LinearMap.comp_assoc, sign_det_coprod_swap]
  ring

def translateSphere (g : π) (f : FramedSphere U φ j) : FramedSphere U φ j :=
  (translate π g : C(Cover U φ, Cover U φ)).comp f

theorem crossingSign_translate_right (o : Orientation J w U φ)
    (e : (Fin (j + 1 + (j + 1)) → ℝ) ≃L[ℝ] E) (f g : FramedSphere U φ j) (h : π)
    (a b : HandleSphere (j + 2)) :
    crossingSign o e f (translateSphere h g) a b = crossingSign o e f g a b :=
  rfl

open scoped Classical in
theorem intersectionSum_swap (o : Orientation J w U φ)
    (e : (Fin (j + 1 + (j + 1)) → ℝ) ≃L[ℝ] E) (f g : FramedSphere U φ j) :
    intersectionSum o e g f = Wall.sign (j + 1) • star (intersectionSum o e f g) := by
  have key : ∀ (h : π) (p : HandleSphere (j + 2) × HandleSphere (j + 2)),
      (∑ᶠ _ : h⁻¹ • f (p.1, 0) = g (p.2, 0),
        (OrientedGroupRing.toGroupRing.symm
          (MonoidAlgebra.single h⁻¹ (crossingSign o e g f p.2 p.1)) : OrientedGroupRing w)) =
      Wall.sign (j + 1) • star (∑ᶠ _ : h • g (p.2, 0) = f (p.1, 0),
        (OrientedGroupRing.toGroupRing.symm
          (MonoidAlgebra.single h (crossingSign o e f g p.1 p.2)) : OrientedGroupRing w)) := by
    intro h p
    have hiff : h⁻¹ • f (p.1, 0) = g (p.2, 0) ↔ h • g (p.2, 0) = f (p.1, 0) := by
      rw [inv_smul_eq_iff, eq_comm]
    by_cases hp : h • g (p.2, 0) = f (p.1, 0)
    · rw [finsum_eq_if, finsum_eq_if, ite_eq_left (hiff.2 hp), ite_eq_left hp, star_single,
        crossingSign_swap o e f g p.1 p.2 h hp, ← map_zsmul, MonoidAlgebra.smul_single,
        smul_eq_mul, mul_assoc]
    · rw [finsum_eq_if, finsum_eq_if, ite_eq_right (mt hiff.1 hp), ite_eq_right hp, star_zero,
        smul_zero]
  have hinv : Function.Involutive fun x : OrientedGroupRing w => Wall.sign (j + 1) • star x :=
    fun x => by
      change Wall.sign (j + 1) • star (Wall.sign (j + 1) • star x) = x
      rw [star_zsmul, star_star, smul_smul, QuadraticQuotient.sign_mul_sign, one_smul]
  let Θ : OrientedGroupRing w ≃+ OrientedGroupRing w :=
    { hinv.toPerm _ with
      map_add' := fun x y => by
        change Wall.sign (j + 1) • star (x + y) =
          Wall.sign (j + 1) • star x + Wall.sign (j + 1) • star y
        rw [star_add, smul_add] }
  have hs : ∀ x : OrientedGroupRing w, Wall.sign (j + 1) • star x = Θ x := fun _ => rfl
  unfold intersectionSum
  rw [hs, AddEquiv.map_finsum, ← finsum_comp_equiv (Equiv.inv π)]
  refine finsum_congr fun h => ?_
  rw [AddEquiv.map_finsum, ← finsum_comp_equiv (Equiv.prodComm _ _)]
  refine finsum_congr fun p => ?_
  rw [← hs]
  exact key h p

open scoped Classical in
theorem intersectionSum_translate_right (o : Orientation J w U φ)
    (e : (Fin (j + 1 + (j + 1)) → ℝ) ≃L[ℝ] E) (f g : FramedSphere U φ j) (h : π) :
    intersectionSum o e f (translateSphere h⁻¹ g) =
      intersectionSum o e f g *
        OrientedGroupRing.toGroupRing.symm (MonoidAlgebra.single h 1) := by
  have hm : ∀ x : OrientedGroupRing w,
      x * OrientedGroupRing.toGroupRing.symm (MonoidAlgebra.single h 1) =
        (AddEquiv.mk' (Units.mulRight
          (Units.map (OrientedGroupRing.toGroupRing (w := w)).symm.toRingHom.toMonoidHom
            (Units.map (MonoidAlgebra.of ℤ π) (toUnits h))))
          fun a b => add_mul a b _) x :=
    fun x => rfl
  unfold intersectionSum
  rw [hm, AddEquiv.map_finsum, ← finsum_comp_equiv (Equiv.mulRight h)]
  refine finsum_congr fun q => ?_
  rw [AddEquiv.map_finsum]
  refine finsum_congr fun p => ?_
  have hiff : (q * h) • (translateSphere h⁻¹ g) (p.2, 0) = f (p.1, 0) ↔
      q • g (p.2, 0) = f (p.1, 0) := by
    change (q * h) • h⁻¹ • g (p.2, 0) = f (p.1, 0) ↔ _
    rw [smul_smul, mul_inv_cancel_right]
  rw [← hm, Equiv.coe_mulRight]
  by_cases hp : q • g (p.2, 0) = f (p.1, 0)
  · rw [finsum_eq_if, finsum_eq_if, ite_eq_left (hiff.2 hp), ite_eq_left hp,
      crossingSign_translate_right, ← map_mul, MonoidAlgebra.single_mul_single, mul_one]
  · rw [finsum_eq_if, finsum_eq_if, ite_eq_right (mt hiff.1 hp), ite_eq_right hp, zero_mul]

theorem mk_sign_smul_star {k : ℕ} (x : OrientedGroupRing w) :
    (QuadraticQuotient.mk (Wall.sign k • star x) : QuadraticQuotient w k) =
      QuadraticQuotient.mk x := by
  exact ((QuotientAddGroup.eq_iff_sub_mem).2
    (show x - Wall.sign k • star x ∈ formRelations w k from ⟨x, rfl⟩)).symm

theorem mk_crossing_swap (o : Orientation J w U φ)
    (e : (Fin (j + 1 + (j + 1)) → ℝ) ≃L[ℝ] E) (f : FramedSphere U φ j)
    (a b : HandleSphere (j + 2)) (h : π) (hab : h • f (b, 0) = f (a, 0)) :
    (QuadraticQuotient.mk (OrientedGroupRing.toGroupRing.symm
        (MonoidAlgebra.single h⁻¹ (crossingSign o e f f b a))) : QuadraticQuotient w (j + 1)) =
      QuadraticQuotient.mk (OrientedGroupRing.toGroupRing.symm
        (MonoidAlgebra.single h (crossingSign o e f f a b))) := by
  rw [← mk_sign_smul_star (OrientedGroupRing.toGroupRing.symm
    (MonoidAlgebra.single h (crossingSign o e f f a b))), star_single,
    crossingSign_swap o e f f a b h hab, ← map_zsmul, MonoidAlgebra.smul_single, smul_eq_mul,
    mul_assoc]

open scoped Classical in
theorem finsum_crossing_swap (o : Orientation J w U φ)
    (e : (Fin (j + 1 + (j + 1)) → ℝ) ≃L[ℝ] E) (f : FramedSphere U φ j)
    (a b : HandleSphere (j + 2)) :
    (∑ᶠ h : π, ∑ᶠ _ : h • f (a, 0) = f (b, 0),
      (QuadraticQuotient.mk (OrientedGroupRing.toGroupRing.symm
        (MonoidAlgebra.single h (crossingSign o e f f b a))) : QuadraticQuotient w (j + 1))) =
    ∑ᶠ h : π, ∑ᶠ _ : h • f (b, 0) = f (a, 0),
      QuadraticQuotient.mk (OrientedGroupRing.toGroupRing.symm
        (MonoidAlgebra.single h (crossingSign o e f f a b))) := by
  rw [← finsum_comp_equiv (Equiv.inv π)]
  refine finsum_congr fun h => ?_
  have hiff : h⁻¹ • f (a, 0) = f (b, 0) ↔ h • f (b, 0) = f (a, 0) := by
    rw [inv_smul_eq_iff, eq_comm]
  change (∑ᶠ _ : h⁻¹ • f (a, 0) = f (b, 0), _) = _
  by_cases hp : h • f (b, 0) = f (a, 0)
  · rw [finsum_eq_if, finsum_eq_if, ite_eq_left (hiff.2 hp), ite_eq_left hp]
    exact mk_crossing_swap o e f a b h hp
  · rw [finsum_eq_if, finsum_eq_if, ite_eq_right (mt hiff.1 hp), ite_eq_right hp]

theorem selfIntersectionSum_eq_of_choice (o : Orientation J w U φ)
    (e : (Fin (j + 1 + (j + 1)) → ℝ) ≃L[ℝ] E) (f : FramedSphere U φ j)
    (c : Sym2 (HandleSphere (j + 2)) → HandleSphere (j + 2) × HandleSphere (j + 2))
    (hc : ∀ t, s((c t).1, (c t).2) = t) :
    selfIntersectionSum o e f =
      ∑ᶠ t : Sym2 (HandleSphere (j + 2)), ∑ᶠ _ : ¬t.IsDiag, ∑ᶠ h : π,
        ∑ᶠ _ : h • f ((c t).2, 0) = f ((c t).1, 0),
          QuadraticQuotient.mk (OrientedGroupRing.toGroupRing.symm
            (MonoidAlgebra.single h (crossingSign o e f f (c t).1 (c t).2))) := by
  refine finsum_congr fun t => finsum_congr fun _ => ?_
  have ht : s(t.out.1, t.out.2) = s((c t).1, (c t).2) := by
    rw [hc t]
    exact t.out_eq
  rcases Sym2.eq_iff.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]
    exact finsum_crossing_swap o e f (c t).1 (c t).2

end Crossing

section Translate

variable {π : Type} [Group π] {Y : Type v} [TopologicalSpace Y] {M : Type u} [TopologicalSpace M]
  {w : π →* ℤˣ} {U : UniversalCover π Y} {φ : C(M, Y)} {j : ℕ}

theorem coe_op_single_smul {k : ℕ} (g : π) (x : surgeryKernel w U φ k) :
    ((op (OrientedGroupRing.toGroupRing.symm (MonoidAlgebra.single g 1) : OrientedGroupRing w) •
      x : surgeryKernel w U φ k) : Homology ℤ (Cover U φ) k) = deckAction U φ k g⁻¹ x.1 := by
  change (MonoidAlgebra.lift ℤ (Module.End ℤ (Homology ℤ (Cover U φ) k))ᵐᵒᵖ π _
    (MonoidAlgebra.single g 1)).unop x.1 = _
  rw [MonoidAlgebra.lift_single, one_smul]
  rfl

def translateDatum {q : ℕ} (g : π) (α : SphereDatum (Cover.map U φ) q) :
    SphereDatum (Cover.map U φ) q where
  sphere := (translate π g : C(Cover U φ, Cover U φ)).comp α.sphere
  disc := (translate π g : C(U.space, U.space)).comp α.disc
  disc_sphere z := congrArg (fun x => g • x) (α.disc_sphere z)

theorem baseDatum_translateDatum {q : ℕ} (g : π) (α : SphereDatum (Cover.map U φ) q) :
    baseDatum (translateDatum g α) = baseDatum α := by
  have h : (baseDatum (translateDatum g α)).disc = (baseDatum α).disc :=
    ContinuousMap.ext fun x => U.proj_smul g (α.disc x)
  change (⟨(baseDatum α).sphere, (baseDatum (translateDatum g α)).disc, _⟩ : SphereDatum φ q) = _
  simp only [h]

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} [ChartedSpace H M] [IsManifold J ∞ M]
  {ξ : ProjectionBundle Y} {s : ℕ} {F : StableFraming J (ξ.pullback φ) s}

theorem Represents.translate {x : surgeryKernel w U φ (j + 1)} {f : FramedSphere U φ j}
    (hf : Represents F x f) (g : π) :
    Represents F
      (op (OrientedGroupRing.toGroupRing.symm (MonoidAlgebra.single g 1) : OrientedGroupRing w) • x)
      (translateSphere g⁻¹ f) := by
  obtain ⟨hd, hx, α, hα, β, hβ, hβs, hF⟩ := hf
  refine ⟨hd, ?_, translateDatum g⁻¹ α, fun z => congrArg (fun y => g⁻¹ • y) (hα z), β,
    (baseDatum_translateDatum g⁻¹ α).symm ▸ hβ, hβs, hF⟩
  have hc : core (translateSphere g⁻¹ f) =
      (LefschetzDuality.translate π g⁻¹ : C(Cover U φ, Cover U φ)).comp (core f) := rfl
  rw [coe_op_single_smul, ← hx, hc, inducedMap_comp, ChainMap.homologyMap_comp]
  rfl

end Translate

end Novikov.WallSurgery.Even
