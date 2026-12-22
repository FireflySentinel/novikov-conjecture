module

public import Novikov.SmoothCobordism.Slide.Presentation
public import Novikov.WhiteheadGroup.Basic
public import Novikov.SmoothCobordism.Slide.Reverse
public import Novikov.SmoothCobordism.Slide.Ordered
public import Novikov.SmoothCobordism.Slide.PathConnected
public import Novikov.SmoothCobordism.Slide.IsotopyDiffeomorph
public import Novikov.SmoothCobordism.Slide.Interior
public import Novikov.SmoothCobordism.Slide.NormalOrientation
import Novikov.SmoothCobordism.Flow
import Novikov.SmoothCobordism.Uniqueness
import Novikov.SmoothCobordism.Rearrange.Isotopy
import Novikov.SmoothCobordism.Slide.Remove
public import Novikov.SmoothCobordism.Slide.MarkingInterior
import Novikov.SmoothCobordism.HandleSlide.Stabilize
import Novikov.SmoothCobordism.HandleSlide.Transvection
import Novikov.SmoothCobordism.LevelGroup.Basic
import Novikov.SmoothCobordism.Slide.Inverse

@[expose] public section

noncomputable section

open Set Function Filter Topology TopologicalSpace Matrix
open scoped Manifold ContDiff

namespace Novikov.SmoothCobordism

universe u

namespace Slide

open Whitney

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)}

def IsPresented (c : RelativeCobordism V V' B) (q s : ℕ) (x : c.total) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ (FundamentalGroup c.total x))) : Prop :=
  ∃ (f : c.MorseFunction) (ξ : f.GradientLikeField) (m : Marking ξ q s n n x),
    f.criticalPoints = range m.low ∪ range m.high ∧ ξ.IsOrdered ∧ Matrix.of m.entry = A

variable {c : RelativeCobordism V V' B} {q s n : ℕ} {x : c.total}
  {A : Matrix (Fin n) (Fin n) (MonoidAlgebra ℤ (FundamentalGroup c.total x))}

theorem isProduct_of_isPresented_zero
    {A : Matrix (Fin 0) (Fin 0) (MonoidAlgebra ℤ (FundamentalGroup c.total x))}
    (h : IsPresented c q s x A) : c.IsProduct := by
  obtain ⟨f, ξ, m, hcrit, -, -⟩ := h
  refine ξ.isProduct_of_criticalPoints_eq_empty ?_
  rw [hcrit, range_eq_empty, range_eq_empty, union_empty]

theorem fromPath_trans_trans (ℓ : Path x x) {y z : c.total} (δ : Path x y) (ρ : Path y z)
    (δ' : Path z x) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ((ℓ.trans δ).trans (ρ.trans δ'))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (δ.trans (ρ.trans δ'))) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) := by
  rw [Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.trans_assoc ℓ δ (ρ.trans δ'))]
  rfl

theorem Marking.exists_smul_row {α β : ℕ} {f : c.MorseFunction} {ξ : f.GradientLikeField}
    (m : Marking ξ q s α β x) (i : Fin α) (ε : ℤˣ) (γ : FundamentalGroup c.total x) :
    ∃ m' : Marking ξ q s α β x, m'.value = m.value ∧ m'.low = m.low ∧ m'.high = m.high ∧
      ∀ a b, m'.entry a b =
        if a = i then MonoidAlgebra.single γ (ε : ℤ) * m.entry i b else m.entry a b := by
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Path x x,
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ) = γ⁻¹ := by
    obtain ⟨ℓ, hℓ⟩ := Path.Homotopic.Quotient.mk_surjective
      (FundamentalGroup.toPath (γ⁻¹ : FundamentalGroup c.total x))
    exact ⟨ℓ, congrArg FundamentalGroup.fromPath hℓ⟩
  let m' : Marking ξ q s α β x :=
    { m with
      orient := update m.orient i ((m.orient i).smul ε)
      arc := update m.arc i (ℓ.trans (m.arc i)) }
  refine ⟨m', rfl, rfl, rfl, fun a b => ?_⟩
  split_ifs with ha
  · subst a
    let e : MonoidAlgebra ℤ (FundamentalGroup c.total x) ≃+
        MonoidAlgebra ℤ (FundamentalGroup c.total x) :=
      { toFun := fun y => MonoidAlgebra.single γ (ε : ℤ) * y
        invFun := fun y => MonoidAlgebra.single γ⁻¹ (ε : ℤ) * y
        left_inv := fun y => by
          change MonoidAlgebra.single γ⁻¹ (ε : ℤ) * (MonoidAlgebra.single γ (ε : ℤ) * y) = y
          rw [← mul_assoc, MonoidAlgebra.single_mul_single, inv_mul_cancel, ← Units.val_mul,
            Int.units_mul_self, Units.val_one, ← MonoidAlgebra.one_def, one_mul]
        right_inv := fun y => by
          change MonoidAlgebra.single γ (ε : ℤ) * (MonoidAlgebra.single γ⁻¹ (ε : ℤ) * y) = y
          rw [← mul_assoc, MonoidAlgebra.single_mul_single, mul_inv_cancel, ← Units.val_mul,
            Int.units_mul_self, Units.val_one, ← MonoidAlgebra.one_def, one_mul]
        map_add' := mul_add _ }
    change m'.entry i b = e (m.entry i b)
    unfold Marking.entry
    rw [e.map_finsum]
    refine finsum_congr fun p => ?_
    rw [e.map_finsum]
    refine finsum_congr fun hp => ?_
    have h₁ : m'.crossing i b p.1 p.2 hp = m.crossing i b p.1 p.2 hp * γ⁻¹ := by
      have harc : m'.arc i = ℓ.trans (m.arc i) := update_self i _ m.arc
      simp only [Marking.crossing, crossingElement]
      rw [harc, ← hℓ]
      exact fromPath_trans_trans ℓ _ _ _
    have h₂ : intersectionSign m'.model (m'.orient i) (m'.normal b) (m'.sphere i) p.1 p.2 =
        ε * intersectionSign m.model (m.orient i) (m.normal b) (m.sphere i) p.1 p.2 := by
      have hor : m'.orient i = (m.orient i).smul ε := update_self i _ m.orient
      simp only [intersectionSign, hor, ManifoldOrientation.smul, Units.val_mul, mul_assoc]
      rfl
    rw [h₁, h₂]
    change _ = MonoidAlgebra.single γ (ε : ℤ) * MonoidAlgebra.single _ _
    rw [MonoidAlgebra.single_mul_single, _root_.mul_inv_rev, inv_inv]
  · have harc : m'.arc a = m.arc a := update_of_ne ha _ m.arc
    have hor : m'.orient a = m.orient a := update_of_ne ha _ m.orient
    unfold Marking.entry Marking.crossing
    rw [harc, hor]

theorem IsPresented.diagonal_mul (h : IsPresented c q s x A) (i : Fin n) (ε : ℤˣ)
    (γ : FundamentalGroup c.total x) :
    IsPresented c q s x
      (diagonal (update 1 i (MonoidAlgebra.single γ (ε : ℤ))) * A) := by
  obtain ⟨f, ξ, m, hcrit, hord, rfl⟩ := h
  obtain ⟨m', -, hlow, hhigh, hentry⟩ := m.exists_smul_row i ε γ
  refine ⟨f, ξ, m', by rw [hlow, hhigh]; exact hcrit, hord, Matrix.ext fun a b => ?_⟩
  rw [Matrix.diagonal_mul]
  change m'.entry a b = _ * m.entry a b
  rw [hentry]
  rcases eq_or_ne a i with rfl | ha
  · rw [update_self, ite_eq_left rfl]
  · rw [update_of_ne ha, ite_eq_right ha, Pi.one_apply, one_mul]

theorem Marking.isOrdered_of_field {α β : ℕ} {f : c.MorseFunction} {ξ ζ : f.GradientLikeField}
    (m : Marking ξ q s α β x) (hcrit : f.criticalPoints = range m.low ∪ range m.high)
    (hξ : ξ.IsOrdered) {b : ℝ} (hvb : m.value ≤ b) (hbh : ∀ a, b < f (m.high a))
    (heq : EqOn (fun y => (ζ.toFun y : (Fin (k + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)))
      (fun y => ξ.toFun y) (f ⁻¹' Ioo m.value b)ᶜ)
    (hidx : ∀ l, ζ.criticalOfIndex l = ξ.criticalOfIndex l)
    (hreg : ∀ p ∈ f.criticalPoints, f p ∉ Icc m.value b) : ζ.IsOrdered := by
  refine RelativeCobordism.MorseFunction.GradientLikeField.isOrdered_of_eqOn_outside hξ hvb heq hidx (l₀ := q + 2)
    (fun p hp h => ?_) (fun p hp h => ?_) hreg
  · rw [hcrit] at hp
    rcases hp with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact m.range_low ▸ mem_range_self a
    · exact absurd h (not_lt.mpr (hvb.trans (hbh a).le))
  · rw [hcrit] at hp
    rcases hp with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact absurd h (not_lt.mpr ((m.apply_low_lt a).le.trans hvb))
    · exact m.range_high ▸ mem_range_self a

theorem IsPresented.transvection_mul [ConnectedSpace c.total] (hc : c.IsHCobordism)
    (h : IsPresented c q s x A) {i j : Fin n} (hij : i ≠ j) :
    IsPresented c q s x ((1 + single i j 1) * A) := by
  obtain ⟨f, ξ, m, hcrit, hord, rfl⟩ := h
  obtain ⟨e, he⟩ := hc.lower
  have : PathConnectedSpace c.total := RelativeCobordism.pathConnectedSpace_total
  have : PathConnectedSpace V := by
    have : Nonempty V := ⟨e.invFun (Classical.arbitrary c.total)⟩
    refine ⟨this, fun y z => ?_⟩
    obtain ⟨H⟩ := e.left_inv
    have h₁ : ∀ w : V, Joined (e.invFun (e.toFun w)) w := fun w => ⟨H.evalAt w⟩
    have h₂ : Joined (e.invFun (e.toFun y)) (e.invFun (e.toFun z)) :=
      (PathConnectedSpace.joined (e.toFun y) (e.toFun z)).map e.invFun.continuous
    exact (h₁ y).symm.trans (h₂.trans (h₁ z))
  have e₁ : (⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ : C(V, c.total)) =
      e.toFun := ContinuousMap.ext fun y => (congrFun he y).symm
  have hlr : LevelGroup.Reflects
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ := by
    rw [e₁]
    refine LevelGroup.reflects_of_isInducing_of_comp (g := e.invFun) ?_
    obtain ⟨H⟩ := e.left_inv
    have hid : LevelGroup.Reflects (ContinuousMap.id V) := fun y p hp => by simpa using hp
    exact hid.of_homotopy H.symm
  have hls : ∀ v : V, Surjective (FundamentalGroup.map
      ⟨c.lower, c.lower_isSmoothEmbedding.isEmbedding.continuous⟩ v) := fun v => by
    rw [e₁]
    exact (bijective_fundamentalGroup_map_of_homotopyEquiv e v).2
  have hlow : ∀ b, m.low b ∈ ξ.criticalOfIndex (q + 2) := fun b => m.range_low ▸ mem_range_self b
  have hhigh : ∀ a, m.high a ∈ ξ.criticalOfIndex (q + 3) := fun a =>
    m.range_high ▸ mem_range_self a
  have huniq : ∀ (p : c.total) (l l' : ℕ), p ∈ ξ.criticalOfIndex l →
      p ∈ ξ.criticalOfIndex l' → l = l' := by
    rintro p l l' ⟨_, h⟩ ⟨_, h'⟩
    exact h.symm.trans h'
  have hcases : ∀ p ∈ f.criticalPoints, (∃ b, p = m.low b) ∨ ∃ a, p = m.high a := by
    intro p hp
    rw [hcrit] at hp
    rcases hp with ⟨b, rfl⟩ | ⟨a, rfl⟩
    exacts [Or.inl ⟨b, rfl⟩, Or.inr ⟨a, rfl⟩]
  have hmin : ∀ p ∈ f.criticalPoints, ∀ l, p ∈ ξ.criticalOfIndex l → q + 2 ≤ l := by
    intro p hp l hl
    rcases hcases p hp with ⟨b, rfl⟩ | ⟨a, rfl⟩
    · exact (huniq _ _ _ (hlow b) hl).le
    · have := huniq _ _ _ (hhigh a) hl
      omega
  have hsep : ∀ p ∈ f.criticalPoints, f p < m.value ↔ p ∈ ξ.criticalOfIndex (q + 2) := by
    intro p hp
    rcases hcases p hp with ⟨b, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨fun _ => hlow b, fun _ => m.apply_low_lt b⟩
    · refine ⟨fun h => absurd h (not_lt.2 (m.lt_apply_high a).le), fun h => ?_⟩
      have := huniq _ _ _ (hhigh a) h
      omega
  have hreg : ∀ p ∈ f.criticalPoints, f p ≠ m.value := by
    intro p hp
    rcases hcases p hp with ⟨b, rfl⟩ | ⟨a, rfl⟩
    exacts [(m.apply_low_lt b).ne, (m.lt_apply_high a).ne']
  obtain ⟨g, η, m', hg, -, -, hηord, hl, hh, -, -, hentry, -⟩ :=
    HandleSlide.exists_handle_slide hlr hls m hord hmin hsep hreg hij
  refine ⟨g, η, m', by rw [hg, hcrit, hl, hh], hηord, Matrix.ext fun a b => ?_⟩
  rw [add_mul, one_mul, Matrix.add_apply, Matrix.of_apply, hentry]
  rcases eq_or_ne a i with rfl | ha
  · rw [ite_eq_left rfl, single_mul_apply_same, one_mul]
    rfl
  · rw [ite_eq_right ha, single_mul_apply_of_ne _ _ _ _ _ ha, add_zero]
    rfl

theorem IsPresented.stabilize (h : IsPresented c q s x A) :
    IsPresented c q s x
      (reindex finSumFinEquiv finSumFinEquiv (fromBlocks A 0 0 (1 : Matrix (Fin 1) (Fin 1) _))) := by
  obtain ⟨f, ξ, m, hcrit, hord, rfl⟩ := h
  exact HandleSlide.exists_stabilize m hcrit hord

theorem Marking.pathConnectedSpace_level [ConnectedSpace c.total] {α β : ℕ}
    (hc : c.IsHCobordism) {f : c.MorseFunction} {ξ : f.GradientLikeField}
    (m : Marking ξ q s α β x) (hcrit : f.criticalPoints = range m.low ∪ range m.high) :
    PathConnectedSpace m.LevelInterior := by
  obtain ⟨_, hlr, hls⟩ := LevelGroup.exists_lower_data hc
  exact LevelGroup.pathConnectedSpace_interior ξ m hlr hls hcrit

theorem Marking.injective_fundamentalGroup_level [ConnectedSpace c.total] {α β : ℕ}
    (hc : c.IsHCobordism) {f : c.MorseFunction} {ξ : f.GradientLikeField}
    (m : Marking ξ q s α β x) (hcrit : f.criticalPoints = range m.low ∪ range m.high)
    (v : m.LevelInterior) : Injective (FundamentalGroup.map m.interiorInclusion v) := by
  obtain ⟨_, hlr, hls⟩ := LevelGroup.exists_lower_data hc
  exact (LevelGroup.reflects_interior ξ m hlr hls hcrit m.interiorInclusion fun _ =>
    rfl).injective v

theorem Marking.injective_fundamentalGroup_compl_belt [ConnectedSpace c.total] {α β : ℕ}
    (hc : c.IsHCobordism) {f : c.MorseFunction} {ξ : f.GradientLikeField}
    (m : Marking ξ 0 s α β x) (hcrit : f.criticalPoints = range m.low ∪ range m.high)
    (v : ↥(⋃ b, range (m.beltInterior b))ᶜ) :
    Injective (FundamentalGroup.map (complementInclusion (⋃ b, range (m.beltInterior b))) v) := by
  obtain ⟨_, hlr, hls⟩ := LevelGroup.exists_lower_data hc
  refine (LevelGroup.reflects_compl_belt ξ m hlr hls hcrit (⋃ b, range (m.beltInterior b))
    fun y => mem_iUnion.trans (exists_congr fun b => ?_)).injective v
  exact ⟨fun ⟨z, hz⟩ => ⟨z, congrArg ManifoldInterior.val hz⟩,
    fun ⟨z, hz⟩ => ⟨z, ManifoldInterior.val_injective hz⟩⟩

theorem fromPath_crossing {X : Type*} [TopologicalSpace X] {x y a b d : X} (γ : Path x y)
    (A : Path y a) (B : Path a b) (D : Path b y) (E : Path d x) (δ : Path b d) :
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (γ.trans (A.trans (B.trans (δ.trans E))))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.trans (D.symm.trans (δ.trans E)))) *
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          (γ.trans ((A.trans (B.trans D)).trans γ.symm))) := by
  change _ = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
    ((γ.trans ((A.trans (B.trans D)).trans γ.symm)).trans (γ.trans (D.symm.trans (δ.trans E)))))
  refine congrArg FundamentalGroup.fromPath ?_
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk γ).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans,
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk D),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

theorem conj_map_fromPath {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (ι : C(X, Y))
    {x : Y} {b : X} (γ : Path x (ι b)) (g : Path b b) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm
        (FundamentalGroup.map ι b (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk g))) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (γ.trans ((g.map ι.continuous).trans γ.symm))) := by
  refine CategoryTheory.End.ext ?_
  simp [FundamentalGroup.fundamentalGroupMulEquivOfPath]
  change ((Path.Homotopic.Quotient.mk g).map ι).trans (Path.Homotopic.Quotient.mk γ).symm =
    (Path.Homotopic.Quotient.mk γ).symm.trans ((Path.Homotopic.Quotient.mk γ).trans
      (((Path.Homotopic.Quotient.mk g).map ι).trans (Path.Homotopic.Quotient.mk γ).symm))
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk γ).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

theorem conj_map_crossingElement {X Y M N : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace M] [TopologicalSpace N] [PathConnectedSpace M] [PathConnectedSpace N]
    (ι : C(X, Y)) {x : Y} {v₀ : X} (γ : Path x (ι v₀)) {i : M → X} {j : N → X}
    (hi : Continuous i) (hj : Continuous j) {m₀ : M} {n₀ : N} (δ : Path v₀ (i m₀))
    (δ' : Path (j n₀) v₀) (p : M) (p' : N) (h : i p = j p') :
    FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm
        (FundamentalGroup.map ι v₀ (crossingElement hi hj δ δ' p p' h)) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.trans (((δ.trans
        (((PathConnectedSpace.somePath m₀ p).map hi).trans
          ((((PathConnectedSpace.somePath p' n₀).map hj).cast h rfl).trans δ'))).map
            ι.continuous).trans γ.symm))) :=
  conj_map_fromPath ι γ _

theorem Marking.exists_isolate {α β : ℕ} {f : c.MorseFunction} {ξ : f.GradientLikeField}
    (m : Marking ξ q s α β x) [PathConnectedSpace m.LevelInterior]
    (hinj : ∀ v, Injective (FundamentalGroup.map m.interiorInclusion v))
    (hcompl : q = 0 → ∀ v : ↥(⋃ b, range (m.beltInterior b))ᶜ,
      Injective (FundamentalGroup.map (complementInclusion (⋃ b, range (m.beltInterior b))) v))
    (i : Fin α) (j : Fin β)
    (hrow : ∀ b, m.entry i b = if b = j then 1 else 0) :
    ∃ (F : Isotopy m.level.manifold m.level.manifold)
      (Φ : m.level.manifold ≃ₘ⟮manifoldModel (k + 1), manifoldModel (k + 1)⟯ m.level.manifold),
      F.IsSmooth (DiffStructure.ofChartedSpace (manifoldModel (k + 1)) m.level.manifold)
        (DiffStructure.ofChartedSpace (manifoldModel (k + 1)) m.level.manifold) ∧
      F.slice 0 = Homeomorph.refl m.level.manifold ∧
      F.support ⊆ (manifoldModel (k + 1)).interior m.level.manifold ∧
      F.slice 1 = Φ.toHomeomorph ∧
      (∀ a, a ≠ i → ∀ y, Φ (m.sphere a y) = m.sphere a y) ∧
      (∀ a b, IsTransverse (EuclideanSpace ℝ (Fin (q + 2))) (EuclideanSpace ℝ (Fin (s + 3)))
        (manifoldModel (k + 1)) (Φ ∘ m.sphere a) (m.belt b)) ∧
      (∃! y, Φ (m.sphere i y) ∈ range (m.belt j)) ∧
      ∀ b, b ≠ j → Disjoint (range (Φ ∘ m.sphere i)) (range (m.belt b)) := by
  cases α with
  | zero => exact i.elim0
  | succ α =>
    set base := m.sphereInterior i m.spherePoint with hbase
    let δ' : ∀ b, Path (m.beltInterior b m.beltPoint) base := fun b =>
      PathConnectedSpace.somePath _ _
    let ι : C(m.LevelInterior, c.total) := m.interiorInclusion
    have hS : ∀ a, Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (q + 2)))
        𝓘(ℝ, Fin (k + 1) → ℝ) ∞ (m.sphereInterior a) := fun a =>
      ManifoldInterior.isSmoothEmbedding_mk (m.isSmoothEmbedding_sphere a) _
    have hT : ∀ b, Manifold.IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin (s + 3)))
        𝓘(ℝ, Fin (k + 1) → ℝ) ∞ (m.beltInterior b) := fun b =>
      ManifoldInterior.isSmoothEmbedding_mk (m.isSmoothEmbedding_belt b) _
    let φ : FundamentalGroup m.LevelInterior base →* FundamentalGroup c.total x :=
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (m.arc i).symm).toMonoidHom.comp
        (FundamentalGroup.map ι base)
    have hφ : Injective φ :=
      (FundamentalGroup.fundamentalGroupMulEquivOfPath (m.arc i).symm).injective.comp
        (hinj base)
    let ℓ : Fin β → FundamentalGroup c.total x := fun b =>
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((m.arc i).trans (((δ' b).map ι.continuous).symm.trans (m.arc' b))))
    let ψ : Fin β → FundamentalGroup m.LevelInterior base → FundamentalGroup c.total x :=
      fun b g => φ g⁻¹ * (ℓ b)⁻¹
    have hψ : ∀ b, Injective (ψ b) := fun b g g' h => inv_injective (hφ (mul_right_cancel h))
    let e : Fin β → MonoidAlgebra ℤ (FundamentalGroup m.LevelInterior base) := fun b =>
      intersectionElement m.model (m.orient i) (m.normalInterior b)
        (hS i).isEmbedding.continuous
        (hT b).isEmbedding.continuous (v₀ := base)
        (m₀ := m.spherePoint) (n₀ := m.beltPoint) (Path.refl base) (δ' b)
    have hmap : ∀ b, MonoidAlgebra.mapDomain (ψ b) (e b) = m.entry i b := by
      intro b
      let D : MonoidAlgebra ℤ (FundamentalGroup m.LevelInterior base) →+
          MonoidAlgebra ℤ (FundamentalGroup c.total x) :=
        { toFun := MonoidAlgebra.mapDomain (ψ b)
          map_zero' := MonoidAlgebra.mapDomain_zero _
          map_add' := MonoidAlgebra.mapDomain_add _ }
      have hD : Injective D := MonoidAlgebra.mapDomain_injective (hψ b)
      change D (e b) = _
      unfold Marking.entry
      simp only [e, intersectionElement]
      rw [D.map_finsum_of_injective hD]
      refine finsum_congr fun p => ?_
      rw [D.map_finsum_of_injective hD]
      have hiff : m.sphereInterior i p.1 = m.beltInterior b p.2 ↔
          m.sphere i p.1 = m.belt b p.2 :=
        ⟨fun h => congrArg ManifoldInterior.val h, fun h => ManifoldInterior.val_injective h⟩
      refine finsum_congr_Prop (propext hiff) fun hp => ?_
      change MonoidAlgebra.mapDomain (ψ b) (MonoidAlgebra.single _ _) = _
      rw [MonoidAlgebra.mapDomain_single]
      have hsign : intersectionSign m.model (m.orient i) (m.normalInterior b)
            (m.sphereInterior i) p.1 p.2 =
          intersectionSign m.model (m.orient i) (m.normal b) (m.sphere i) p.1 p.2 := by
        unfold intersectionSign
        rw [m.crossingDerivative_interior]
        rfl
      rw [hsign]
      refine congrArg (fun g => MonoidAlgebra.single g _) ?_
      have hp' : m.sphereInterior i p.1 = m.beltInterior b p.2 := hiff.mpr hp
      have h : m.crossing i b p.1 p.2 hp =
          ℓ b * φ (crossingElement (hS i).isEmbedding.continuous
            (hT b).isEmbedding.continuous (v₀ := base)
            (m₀ := m.spherePoint) (n₀ := m.beltPoint) (Path.refl base) (δ' b) p.1 p.2 hp') := by
        let A := (PathConnectedSpace.somePath m.spherePoint p.1).map
          (hS i).isEmbedding.continuous
        let B := ((PathConnectedSpace.somePath p.2 m.beltPoint).map
          (hT b).isEmbedding.continuous).cast (y := m.beltInterior b m.beltPoint)
            hp' rfl
        have h₁ : m.crossing i b p.1 p.2 hp = FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk ((m.arc i).trans ((A.map ι.continuous).trans
              ((B.map ι.continuous).trans (m.arc' b))))) := rfl
        have h₂ := conj_map_crossingElement ι (m.arc i) (hS i).isEmbedding.continuous
          (hT b).isEmbedding.continuous (Path.refl base) (δ' b) p.1 p.2 hp'
        rw [h₁]
        refine Eq.trans ?_ (congrArg (ℓ b * ·) h₂.symm)
        have h₃ := fromPath_crossing (m.arc i) (A.map ι.continuous) (B.map ι.continuous)
          ((δ' b).map ι.continuous) (m.arc' b) (Path.refl _)
        have h₄ : Path.Homotopic.Quotient.mk (((Path.refl base).trans
            (A.trans (B.trans (δ' b)))).map ι.continuous) =
            Path.Homotopic.Quotient.mk ((A.map ι.continuous).trans
              ((B.map ι.continuous).trans ((δ' b).map ι.continuous))) := by
          rw [Path.map_trans, Path.map_trans, Path.map_trans]
          exact Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.refl_trans _)
        have h₅ : Path.Homotopic.Quotient.mk ((m.arc i).trans ((A.map ι.continuous).trans
              ((B.map ι.continuous).trans ((Path.refl _).trans (m.arc' b))))) =
            Path.Homotopic.Quotient.mk ((m.arc i).trans ((A.map ι.continuous).trans
              ((B.map ι.continuous).trans (m.arc' b)))) :=
          Path.Homotopic.Quotient.eq.mpr ((Path.Homotopic.refl _).hcomp
            ((Path.Homotopic.refl _).hcomp ((Path.Homotopic.refl _).hcomp
              ⟨Path.Homotopy.reflTrans _⟩)))
        have h₆ : Path.Homotopic.Quotient.mk ((m.arc i).trans
              (((δ' b).map ι.continuous).symm.trans ((Path.refl _).trans (m.arc' b)))) =
            Path.Homotopic.Quotient.mk ((m.arc i).trans
              (((δ' b).map ι.continuous).symm.trans (m.arc' b))) :=
          Path.Homotopic.Quotient.eq.mpr ((Path.Homotopic.refl _).hcomp
            ((Path.Homotopic.refl _).hcomp ⟨Path.Homotopy.reflTrans _⟩))
        refine (congrArg FundamentalGroup.fromPath h₅).symm.trans (h₃.trans
          (congrArg₂ (· * ·) (congrArg FundamentalGroup.fromPath h₆)
            (congrArg FundamentalGroup.fromPath ?_)))
        exact Path.Homotopic.Quotient.eq.mpr ((Path.Homotopic.refl _).hcomp
          ((Path.Homotopic.Quotient.eq.mp h₄.symm).hcomp (Path.Homotopic.refl _)))
      rw [h]
      simp only [ψ, _root_.mul_inv_rev, map_inv]
    have hzero : ∀ b, b ≠ j → e b = 0 := by
      intro b hb
      apply MonoidAlgebra.mapDomain_injective (R := ℤ) (hψ b)
      rw [hmap, hrow, ite_eq_right hb, MonoidAlgebra.mapDomain_zero]
    obtain ⟨g, hg⟩ : ∃ g, e j = MonoidAlgebra.single g 1 := by
      have h : MonoidAlgebra.mapDomain (ψ j) (e j) = 1 := by rw [hmap, hrow, ite_eq_left rfl]
      have hcomap : e j = MonoidAlgebra.comapDomain (ψ j) (hψ j) 1 := by
        apply MonoidAlgebra.mapDomain_injective (R := ℤ) (hψ j)
        rw [MonoidAlgebra.mapDomain_comapDomain, h]
        rw [← h]
        intro y hy
        classical
        obtain ⟨g, -, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support
          (show y ∈ (Finsupp.mapDomain (ψ j) (e j).coeff).support from by
            rw [← MonoidAlgebra.coeff_mapDomain]
            exact hy))
        exact mem_range_self g
      by_cases h1 : (1 : FundamentalGroup c.total x) ∈ range (ψ j)
      · obtain ⟨g, hg⟩ := h1
        refine ⟨g, hcomap.trans ?_⟩
        rw [MonoidAlgebra.one_def, ← hg, MonoidAlgebra.comapDomain_single_map]
      · rw [MonoidAlgebra.one_def, MonoidAlgebra.comapDomain_single_of_notMem_range h1] at hcomap
        rw [hcomap, MonoidAlgebra.mapDomain_zero] at h
        exact absurd h zero_ne_one
    have hdisj : Pairwise (Disjoint on fun a => range (m.sphereInterior a)) := by
      intro a a' h
      refine Set.disjoint_left.mpr fun y ⟨z, hz⟩ ⟨z', hz'⟩ => ?_
      have h₁ : y.val ∈ range (m.sphere a) := ⟨z, congrArg ManifoldInterior.val hz⟩
      have h₂ : y.val ∈ range (m.sphere a') := ⟨z', congrArg ManifoldInterior.val hz'⟩
      rw [m.range_sphere] at h₁ h₂
      exact (ξ.disjoint_leftHandSet (m.high_injective.ne h)).le_bot ⟨h₁, h₂⟩
    have hbelt : Pairwise (Disjoint on fun b => range (m.beltInterior b)) := by
      intro b b' h
      refine Set.disjoint_left.mpr fun y ⟨z, hz⟩ ⟨z', hz'⟩ => ?_
      have h₁ : y.val ∈ range (m.belt b) := ⟨z, congrArg ManifoldInterior.val hz⟩
      have h₂ : y.val ∈ range (m.belt b') := ⟨z', congrArg ManifoldInterior.val hz'⟩
      rw [m.range_belt] at h₁ h₂
      exact (ξ.disjoint_rightHandSet (m.low_injective.ne h)).le_bot ⟨h₁, h₂⟩
    obtain ⟨F, hF, hF0, hFc, hFrel, htr, hone, hmiss⟩ :=
      exists_isotopy_of_intersectionElement
        (V := m.LevelInterior) (q := q) (s := s) (α := β) (β := α)
        (by
          rw [Module.finrank_fin_fun]
          have := m.dim_eq
          omega)
        (hS i) hT hbelt
        (fun b => (m.isTransverse_interior_iff (m.sphereInterior i) b).mpr (m.isTransverse i b))
        (fun hq v => by
          subst hq
          exact hcompl rfl v)
        (g := fun a => m.sphereInterior (i.succAbove a))
        (fun a => hS _)
        (fun a => hdisj (Fin.succAbove_ne i a).symm)
        (fun a b => (m.isTransverse_interior_iff (m.sphereInterior (i.succAbove a)) b).mpr
          (m.isTransverse (i.succAbove a) b))
        m.model (m.orient i) m.normalInterior (v₀ := base) (m₀ := m.spherePoint)
        (n₀ := m.beltPoint) (Path.refl base) δ' j g 1
        (fun b => by
          change e b = _
          rcases eq_or_ne b j with rfl | hb
          · rw [ite_eq_left rfl, hg, Units.val_one]
          · rw [ite_eq_right hb, hzero b hb])
    obtain ⟨G, hG, hG0, hGsupp, hGF⟩ := exists_isotopy_extend F hF hF0 hFc
    obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_slice G hG 1
    have hΦ1 : ∀ y : m.LevelInterior, Φ y.val = (F.slice 1 y).val := fun y =>
      (congrFun (congrArg DFunLike.coe hΦ) y.val).trans (hGF 1 y)
    have hcomp : ∀ a, Φ ∘ m.sphere a =
        ManifoldInterior.val ∘ (F.slice 1 ∘ m.sphereInterior a) := fun a =>
      funext fun y => hΦ1 (m.sphereInterior a y)
    have hfix : ∀ a, a ≠ i → ∀ y, Φ (m.sphere a y) = m.sphere a y := by
      intro a ha y
      obtain ⟨b, rfl⟩ := Fin.exists_succAbove_eq ha
      obtain ⟨U, -, hU, hfix⟩ := hFrel
      have h := hfix 1 (hU (mem_iUnion.mpr
        ⟨b, mem_range_self (f := m.sphereInterior (i.succAbove b)) y⟩))
      rw [hF0] at h
      exact (hΦ1 (m.sphereInterior (i.succAbove b) y)).trans (congrArg ManifoldInterior.val h)
    refine ⟨G, Φ, hG, hG0, hGsupp, hΦ.symm, hfix, fun a b => ?_, ?_, fun b hb => ?_⟩
    · rcases eq_or_ne a i with rfl | ha
      · rw [hcomp]
        exact (m.isTransverse_interior_iff _ b).mp (htr b)
      · rw [show Φ ∘ m.sphere a = m.sphere a from funext (hfix a ha)]
        exact m.isTransverse a b
    · have hiff : ∀ y, Φ (m.sphere i y) ∈ range (m.belt j) ↔
          F.slice 1 (m.sphereInterior i y) ∈ range (m.beltInterior j) := by
        intro y
        rw [show Φ (m.sphere i y) = (F.slice 1 (m.sphereInterior i y)).val from
          hΦ1 (m.sphereInterior i y)]
        exact ⟨fun ⟨z, hz⟩ => ⟨z, ManifoldInterior.val_injective hz⟩,
          fun ⟨z, hz⟩ => ⟨z, congrArg ManifoldInterior.val hz⟩⟩
      exact (existsUnique_congr hiff).mpr hone
    · rw [hcomp]
      refine Set.disjoint_left.mpr fun y ⟨z, hz⟩ ⟨w, hw⟩ => ?_
      refine Set.disjoint_left.mp (hmiss b hb) (mem_range_self z)
        ⟨w, ManifoldInterior.val_injective ?_⟩
      exact hw.trans hz.symm

theorem Marking.isPresented_of_isolated [ConnectedSpace c.total] (hc : c.IsHCobordism)
    {f : c.MorseFunction} {ξ : f.GradientLikeField} (m : Marking ξ q s (n + 1) (n + 1) x)
    (hcrit : f.criticalPoints = range m.low ∪ range m.high) (hord : ξ.IsOrdered)
    (hone : ∃! y, m.sphere (Fin.last n) y ∈ range (m.belt (Fin.last n)))
    (hmiss : ∀ b, b ≠ Fin.last n →
      Disjoint (range (m.sphere (Fin.last n))) (range (m.belt b)))
    (hA : ∀ a b, m.entry a.castSucc b.castSucc = A a b) : IsPresented c q s x A := by
  obtain ⟨e, -⟩ := hc.2
  have : Nonempty V' := ⟨e.invFun (Classical.arbitrary c.total)⟩
  obtain ⟨g, η, m', h₁, h₂, h₃⟩ := m.exists_remove hcrit hord hone hmiss
  exact ⟨g, η, m', h₁, h₂, Matrix.ext fun a b => (h₃ a b).trans (hA a b)⟩

theorem IsPresented.destabilize [ConnectedSpace c.total] (hc : c.IsHCobordism)
    (h : IsPresented c q s x
      (reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks A 0 0 (1 : Matrix (Fin 1) (Fin 1) _)))) :
    IsPresented c q s x A := by
  obtain ⟨f, ξ, m, hcrit, hord, hM⟩ := h
  have hentry : ∀ a b, m.entry a b =
      fromBlocks A 0 0 (1 : Matrix (Fin 1) (Fin 1) _) (finSumFinEquiv.symm a)
        (finSumFinEquiv.symm b) := fun a b => congrFun (congrFun hM a) b
  have hlast : finSumFinEquiv.symm (Fin.last n) = (Sum.inr 0 : Fin n ⊕ Fin 1) := by
    rw [Equiv.symm_apply_eq]
    exact Fin.ext (by simp)
  have hcast : ∀ a : Fin n, finSumFinEquiv.symm a.castSucc = (Sum.inl a : Fin n ⊕ Fin 1) := by
    intro a
    rw [Equiv.symm_apply_eq]
    rfl
  have hrow : ∀ b, m.entry (Fin.last n) b = if b = Fin.last n then 1 else 0 := by
    intro b
    rw [hentry, hlast]
    induction b using Fin.lastCases with
    | last => rw [hlast, fromBlocks_apply₂₂, one_apply_eq, ite_eq_left rfl]
    | cast b => rw [hcast, fromBlocks_apply₂₁, ite_eq_right (Fin.castSucc_lt_last b).ne]; rfl
  have := m.pathConnectedSpace_level hc hcrit
  obtain ⟨F, Φ, hF, hF0, hFsupp, hFΦ, hfix, htr, hone, hmiss⟩ :=
    m.exists_isolate (m.injective_fundamentalGroup_level hc hcrit)
      (fun hq v => by
        subst hq
        exact m.injective_fundamentalGroup_compl_belt hc hcrit v)
      (Fin.last n) (Fin.last n) hrow
  obtain ⟨i₀, hi₀⟩ := Finite.exists_min fun a => f (m.high a)
  set b : ℝ := (m.value + f (m.high i₀)) / 2 with hb
  have hvb : m.value < b := by
    have := m.lt_apply_high i₀
    linarith
  have hbh : ∀ a, b < f (m.high a) := fun a => by
    have h₁ := m.lt_apply_high i₀
    have h₂ := hi₀ a
    linarith
  have hb1 : b < 1 := (hbh i₀).trans_le (f.mem_Icc _).2
  have hreg : ∀ p ∈ f.criticalPoints, f p ∉ Icc m.value b := by
    intro p hp h
    rw [hcrit] at hp
    rcases hp with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact absurd h.1 (not_le.mpr (m.apply_low_lt a))
    · exact absurd h.2 (not_le.mpr (hbh a))
  obtain ⟨ζ, heq, hidx, hleft, hright⟩ :=
    ξ.exists_field_of_isotopy m.level m.value_pos hvb hb1 hreg F hF hF0 hFsupp
  have hordζ : ζ.IsOrdered := m.isOrdered_of_field hcrit hord hvb.le hbh heq hidx hreg
  have hmem : ∀ a, m.high a ∈ ξ.criticalOfIndex (q + 3) := fun a =>
    m.range_high ▸ mem_range_self a
  have hmemlow : ∀ a, m.low a ∈ ξ.criticalOfIndex (q + 2) := fun a =>
    m.range_low ▸ mem_range_self a
  have : PathConnectedSpace c.total := RelativeCobordism.pathConnectedSpace_total
  have harc : ∀ a : Fin n, Φ (m.sphere a.castSucc m.spherePoint) =
      m.sphere a.castSucc m.spherePoint := fun a => hfix _ (Fin.castSucc_lt_last a).ne _
  let γ : ∀ a, Path x (m.level.incl (Φ (m.sphere a m.spherePoint))) := fun a =>
    if h : a = Fin.last n then PathConnectedSpace.somePath _ _
    else (m.arc a).cast rfl (congrArg m.level.incl (hfix a h m.spherePoint))
  let m' : Marking ζ q s (n + 1) (n + 1) x :=
    { dim_eq := m.dim_eq
      value := m.value
      value_pos := m.value_pos
      value_lt_one := m.value_lt_one
      level := m.level
      low := m.low
      low_injective := m.low_injective
      range_low := m.range_low.trans (hidx _).symm
      high := m.high
      high_injective := m.high_injective
      range_high := m.range_high.trans (hidx _).symm
      apply_low_lt := m.apply_low_lt
      lt_apply_high := m.lt_apply_high
      model := m.model
      sphere := fun a => Φ ∘ m.sphere a
      isSmoothEmbedding_sphere := fun a =>
        isSmoothEmbedding_diffeomorph_comp Φ (m.isSmoothEmbedding_sphere a)
      range_sphere := fun a => by
        have h := hleft (m.high a) (hmem a).1 (m.lt_apply_high a)
        rw [h, ← m.range_sphere, hFΦ, range_comp]
        rfl
      sphere_interior := by
        rintro a _ ⟨z, rfl⟩
        exact ((Φ.isLocalDiffeomorph (m.sphere a z)).isInteriorPoint_iff (by simp)).mp
          (m.sphere_interior a (mem_range_self z))
      belt := m.belt
      isSmoothEmbedding_belt := m.isSmoothEmbedding_belt
      range_belt := fun a => by
        rw [m.range_belt, hright (m.low a) (hmemlow a).1 (m.apply_low_lt a)]
      belt_interior := m.belt_interior
      isTransverse := htr
      orient := m.orient
      normal := m.normal
      spherePoint := m.spherePoint
      beltPoint := m.beltPoint
      arc := γ
      arc' := m.arc' }
  refine m'.isPresented_of_isolated hc hcrit hordζ hone hmiss fun a b => ?_
  have hsphere : Φ ∘ m.sphere a.castSucc = m.sphere a.castSucc :=
    funext fun y => hfix _ (Fin.castSucc_lt_last a).ne y
  have key : ∀ (S : HandleSphere (q + 3) → m.level.manifold) (hS : Continuous S)
      (e : S = m.sphere a.castSucc),
      m.entryWith S hS (m.orient a.castSucc)
        ((m.arc a.castSucc).cast rfl (congrArg m.level.incl (congrFun e m.spherePoint)))
        b.castSucc = m.entry a.castSucc b.castSucc := by
    rintro S hS rfl
    rfl
  have h₁ : m'.entry a.castSucc b.castSucc = m.entry a.castSucc b.castSucc := by
    have hγ : γ a.castSucc = (m.arc a.castSucc).cast rfl (congrArg m.level.incl (harc a)) :=
      dite_eq_right (Fin.castSucc_lt_last a).ne
    refine Eq.trans ?_ (key (Φ ∘ m.sphere a.castSucc)
      (Φ.continuous.comp (m.isSmoothEmbedding_sphere _).isEmbedding.continuous) hsphere)
    change m.entryWith (Φ ∘ m.sphere a.castSucc)
      (Φ.continuous.comp (m.isSmoothEmbedding_sphere _).isEmbedding.continuous)
      (m.orient a.castSucc) (γ a.castSucc) b.castSucc = _
    rw [hγ]
  rw [h₁, hentry, hcast, hcast, fromBlocks_apply₁₁]

theorem Marking.exists_inverse {α β : ℕ} [ConnectedSpace c.total] (hc : c.IsHCobordism)
    {f : c.MorseFunction} {ξ : f.GradientLikeField} (m : Marking ξ q s α β x)
    (hord : ξ.IsOrdered) (hcrit : f.criticalPoints = range m.low ∪ range m.high) :
    ∃ N : Matrix (Fin β) (Fin α) (MonoidAlgebra ℤ (FundamentalGroup c.total x)),
      Matrix.of m.entry * N = 1 ∧ N * Matrix.of m.entry = 1 := by
  have h0 : ∀ l < q + 2, ξ.criticalOfIndex l = ∅ := by
    intro l hl
    refine eq_empty_of_forall_notMem fun p hp => ?_
    have hpc : p ∈ f.criticalPoints := hp.1
    rw [hcrit] at hpc
    obtain ⟨_, h1⟩ := hp
    rcases hpc with ⟨j, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨_, h2⟩ : m.low j ∈ ξ.criticalOfIndex (q + 2) := m.range_low ▸ mem_range_self j
      have := h1.symm.trans h2
      omega
    · obtain ⟨_, h2⟩ : m.high i ∈ ξ.criticalOfIndex (q + 3) := m.range_high ▸ mem_range_self i
      have := h1.symm.trans h2
      omega
  obtain ⟨H, _, T, b, t, hb, ht, hsurj, hinj⟩ := Inverse.exists_handle_data m hord h0
  have : PathConnectedSpace c.total := RelativeCobordism.pathConnectedSpace_total
  obtain ⟨e, he⟩ := hc.lower
  have : PathConnectedSpace V := by
    have : Nonempty V := ⟨e.invFun (Classical.arbitrary c.total)⟩
    refine ⟨this, fun y z => ?_⟩
    obtain ⟨K⟩ := e.left_inv
    have h₁ : ∀ w : V, Joined (e.invFun (e.toFun w)) w := fun w => ⟨K.evalAt w⟩
    have h₂ : Joined (e.invFun (e.toFun y)) (e.invFun (e.toFun z)) :=
      (PathConnectedSpace.joined (e.toFun y) (e.toFun z)).map e.invFun.continuous
    exact (h₁ y).symm.trans (h₂.trans (h₁ z))
  have : SimplyConnectedSpace (Novikov.Fibering.PathCover x) :=
    Novikov.Fibering.simplyConnectedSpace_pathCover
  have e₁ : ⇑e.toFun = c.lower := funext fun y => congrFun he y
  have hH (n : ℕ) :
      Subsingleton (OAI.Topology.SingularHomology.Relative.Homology ℤ
        (Inverse.coverProj c x ⁻¹' range c.lower) n) := by
    rw [← e₁]
    exact subsingleton_relative_of_homotopyEquiv e
      (e₁ ▸ c.lower_isSmoothEmbedding.isEmbedding) (Inverse.coverProj c x)
      Novikov.Fibering.isQuotientCoveringMap_pathCover n
  have hbt : Bijective (Finsupp.linearCombination ℤ
      fun y : FundamentalGroup c.total x × Fin α => T y.1 (t y.2)) :=
    ⟨hinj (hH _) hcrit.subset, hsurj (hH _)⟩
  exact Inverse.exists_inverse_of_orbit_bases T b t hb hbt (Matrix.of m.entry) ht

theorem IsPresented.isUnit [ConnectedSpace c.total] (hc : c.IsHCobordism)
    (h : IsPresented c q s x A) : IsUnit A := by
  obtain ⟨f, ξ, m, hcrit, hord, rfl⟩ := h
  obtain ⟨N, h₁, h₂⟩ := m.exists_inverse hc hord hcrit
  exact ⟨⟨_, N, h₁, h₂⟩, rfl⟩

theorem IsPresented.of_operation [ConnectedSpace c.total] (hc : c.IsHCobordism)
    {E U : GL (Fin n) (MonoidAlgebra ℤ (FundamentalGroup c.total x))}
    (hE : E ∈ whiteheadOperations (FundamentalGroup c.total x) n)
    (h : IsPresented c q s x U.val) : IsPresented c q s x (E * U).val := by
  rw [Units.val_mul]
  rcases hE with ⟨i, ε, γ, hE⟩ | ⟨i, j, hij, hE⟩
  · rw [hE]
    exact h.diagonal_mul i ε γ
  · rw [hE]
    exact h.transvection_mul hc hij

theorem diagonal_mul_transvection_mul_diagonal {R : Type*} [Ring R] {n : ℕ} {i j : Fin n}
    (hij : i ≠ j) :
    diagonal (update (1 : Fin n → R) i (-1)) * (1 + single i j 1) *
      diagonal (update (1 : Fin n → R) i (-1)) = 1 - single i j 1 := by
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.add_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.single_apply]
  by_cases ha : i = a
  · subst a
    by_cases hb : j = b
    · subst b
      simp [hij, hij.symm]
    · by_cases hib : i = b
      · subst b
        simp [hb]
      · simp [hb, hib, Ne.symm hib]
  · by_cases hab : a = b
    · subst b
      simp [ha, Ne.symm ha]
    · simp [ha, hab]

theorem IsPresented.of_operation_inv [ConnectedSpace c.total] (hc : c.IsHCobordism)
    {E U : GL (Fin n) (MonoidAlgebra ℤ (FundamentalGroup c.total x))}
    (hE : E ∈ whiteheadOperations (FundamentalGroup c.total x) n)
    (h : IsPresented c q s x (E * U).val) : IsPresented c q s x U.val := by
  have hU : U.val = (E⁻¹).val * (E * U).val := by
    rw [← Units.val_mul, inv_mul_cancel_left]
  rw [hU]
  rcases hE with ⟨i, ε, γ, hE⟩ | ⟨i, j, hij, hE⟩
  · have hinv : (E⁻¹).val = diagonal (update 1 i (MonoidAlgebra.single γ⁻¹ (ε : ℤ))) := by
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [hE, diagonal_mul_diagonal, ← diagonal_one]
      refine congrArg diagonal (funext fun a => ?_)
      rcases eq_or_ne a i with rfl | ha
      · rw [update_self, update_self, MonoidAlgebra.single_mul_single, mul_inv_cancel,
          ← Units.val_mul, Int.units_mul_self, Units.val_one, ← MonoidAlgebra.one_def]
      · simp [ha]
    rw [hinv]
    exact h.diagonal_mul i ε γ⁻¹
  · have hinv : (E⁻¹).val = 1 - single i j 1 := by
      refine Units.inv_eq_of_mul_eq_one_right ?_
      rw [hE, mul_sub, add_mul, add_mul, one_mul, one_mul, mul_one,
        single_mul_single_of_ne _ _ _ _ hij.symm, add_zero, add_sub_cancel_right]
    have hD : diagonal (update 1 i (MonoidAlgebra.single (1 : FundamentalGroup c.total x)
        ((-1 : ℤˣ) : ℤ))) = diagonal (update (1 : Fin n → _) i
          (-1 : MonoidAlgebra ℤ (FundamentalGroup c.total x))) := by
      rw [Units.val_neg, Units.val_one, MonoidAlgebra.single_neg, ← MonoidAlgebra.one_def]
    rw [hinv, ← diagonal_mul_transvection_mul_diagonal hij, ← hD, mul_assoc, mul_assoc]
    exact ((h.diagonal_mul i (-1) 1).transvection_mul hc hij).diagonal_mul i (-1) 1

theorem isPresented_iff_of_step [ConnectedSpace c.total] (hc : c.IsHCobordism)
    {a b : WhiteheadMatrix (FundamentalGroup c.total x)}
    (h : WhiteheadStep (FundamentalGroup c.total x) a b) :
    IsPresented c q s x a.2.val ↔ IsPresented c q s x b.2.val := by
  cases h with
  | operation E U hE => exact ⟨.of_operation hc hE, .of_operation_inv hc hE⟩
  | stabilize U => exact ⟨.stabilize, .destabilize hc⟩

theorem isPresented_iff_of_eqvGen [ConnectedSpace c.total] (hc : c.IsHCobordism)
    {a b : WhiteheadMatrix (FundamentalGroup c.total x)}
    (h : Relation.EqvGen (WhiteheadStep (FundamentalGroup c.total x)) a b) :
    IsPresented c q s x a.2.val ↔ IsPresented c q s x b.2.val := by
  induction h with
  | rel a b h => exact isPresented_iff_of_step hc h
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

end Slide

end Novikov.SmoothCobordism
