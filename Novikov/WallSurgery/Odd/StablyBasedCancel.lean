module

public import Novikov.WallSurgery.Odd.StablyBased
public import Novikov.WallSurgery.Odd.MiddleHandlesBased
public import Novikov.SmoothCobordism.Slide.Cancellation
public import Novikov.SmoothCobordism.Slide.LevelMarking
public import Novikov.SmoothCobordism.Slide.InverseHandles
public import Novikov.SmoothCobordism.Slide.ReverseEntry
public import Novikov.SmoothCobordism.Slide.Eliminate.One.Interior
public import Novikov.SmoothCobordism.Slide.Existence
public import Novikov.WallSurgery.Odd.SphereSurgery
public import Novikov.SmoothCobordism.Slide.InversePairs
public import Novikov.SmoothCobordism.Slide.Ordered
public import Novikov.SmoothCobordism.Slide.Elimination
public import Novikov.SmoothCobordism.Slide.PathConnected
public import Novikov.SmoothCobordism.Slide.CoverHomology
public import Novikov.SmoothCobordism.Fundamental.Represents
public import Novikov.Fibering.CircleCover
public import Novikov.Fibering.Whitehead.Connected
public import Novikov.WhiteheadGroup.BassHellerSwan
public import Novikov.WallSurgery.Odd.LagrangianEvenSphereCover

@[expose] public section

noncomputable section

open Set Function Topology Matrix MulOpposite ContinuousMap
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open scoped Manifold ContDiff Matrix unitInterval

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality OAI.Topology.HomotopyGroup
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover surgeryKernel IsPoincarePair)
open Novikov.SmoothCobordism (CompactManifold closedModel RelativeCobordism SurgeryTube Surgery)

universe u v

section Based

variable {k : ℕ} {V V' : CompactManifold.{u} (manifoldModel (k + 1))}
  {B : CompactManifold.{u} (closedModel k)} {c : RelativeCobordism V V' B}
theorem joinedIn_of_subsingleton_homology_one {X : Type u} [TopologicalSpace X] (A : Set X)
    (h : Subsingleton (Relative.Homology ℤ A 1)) {a b : X} (ha : a ∈ A) (hb : b ∈ A)
    (hab : Joined a b) : JoinedIn A a b := by
  classical
  by_contra hn
  obtain ⟨γ⟩ := hab
  let sg : SingularSimplex X 1 :=
    ⟨fun w => γ.extend (w.1 1), γ.continuous_extend.comp
      ((continuous_apply 1).comp continuous_subtype_val)⟩
  have hf : ∀ (i : Fin 2) (y : Simplex 0), sg (facet i y) = if i = 0 then b else a := by
    intro i y
    have hy : y = vertex 0 := by
      refine Subtype.ext (funext fun m => ?_)
      have : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      have h1 := y.2.2
      have h2 := (vertex 0 : Simplex 0).2.2
      rw [Fin.sum_univ_one] at h1 h2
      rw [Subsingleton.elim m 0, h1, h2]
    rw [hy, facet_vertex]
    fin_cases i
    · change γ.extend ((Pi.single (M := fun _ => ℝ) (1 : Fin 2) (1 : ℝ)) 1) = b
      rw [Pi.single_eq_same]
      exact γ.extend_one
    · change γ.extend ((Pi.single (M := fun _ => ℝ) (0 : Fin 2) (1 : ℝ)) 1) = a
      rw [Pi.single_eq_of_ne (one_ne_zero' (Fin 2))]
      exact γ.extend_zero
  let φ : X → ℤ := fun z => if JoinedIn A z a then 1 else 0
  let ev : Chains ℤ X 0 →ₗ[ℤ] ℤ :=
    Finsupp.linearCombination ℤ fun τ : SingularSimplex X 0 => φ (τ (vertex 0))
  have hgen : ∀ τ : SingularSimplex X 0, ev (generator τ) = φ (τ (vertex 0)) := by
    intro τ
    change Finsupp.linearCombination ℤ _ (Finsupp.single τ 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
  have hbd : ∀ τ : SingularSimplex X 1,
      ev (boundary ℤ 0 (generator τ)) = φ (τ (facet 0 (vertex 0))) - φ (τ (facet 1 (vertex 0))) := by
    intro τ
    rw [boundary_generator, map_sum, Fin.sum_univ_two, map_smul, map_smul, hgen, hgen]
    simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
      ← sub_eq_add_neg, ContinuousMap.comp_apply]
  have hsg : (supportedComplex ℤ A).projection.f 1 (generator sg) ∈
      (Relative.complex ℤ A).cycles 1 := by
    refine (OAI.Topology.SingularHomology.Subcomplex.projection_mem_cycles _).mpr ?_
    change boundary ℤ 0 (generator sg) ∈ supportedIn ℤ A 0
    rw [boundary_generator]
    refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (generator_mem_supported fun y => ?_)
    change sg (facet i y) ∈ A
    rw [hf]
    split_ifs
    · exact hb
    · exact ha
  have h0 : (Relative.complex ℤ A).cycleClass _ hsg = 0 := h.elim _ _
  obtain ⟨y, hy⟩ := (OAI.Topology.SingularHomology.Subcomplex.projection_mem_boundaries _).mp
    ((OAI.Topology.SingularHomology.Complex.cycleClass_eq_zero_iff _ _).1 h0)
  have hsupp : supportedIn ℤ A 1 ≤ LinearMap.ker (ev.comp (boundary ℤ 0)) := by
    refine supported_le fun τ hτ => ?_
    rw [LinearMap.mem_ker, LinearMap.comp_apply, hbd]
    have hj : JoinedIn A (τ (facet 0 (vertex 0))) (τ (facet 1 (vertex 0))) := by
      have : ContractibleSpace (Simplex 1) :=
        (OAI.Analysis.FunctionSimplex.convex_stdSimplex ℝ _).contractibleSpace
          ⟨_, (vertex 0 : Simplex 1).2⟩
      let τ' : C(Simplex 1, A) := ⟨fun w => ⟨τ w, hτ w⟩, τ.continuous.subtype_mk _⟩
      exact (joinedIn_iff_joined (hτ _) (hτ _)).2
        ((PathConnectedSpace.joined (facet 0 (vertex 0)) (facet 1 (vertex 0))).map τ'.continuous)
    have e : φ (τ (facet 0 (vertex 0))) = φ (τ (facet 1 (vertex 0))) :=
      if_congr ⟨fun h => hj.symm.trans h, fun h => hj.trans h⟩ rfl rfl
    rw [e, sub_self]
  have h1 := LinearMap.mem_ker.1 (hsupp hy)
  change ev (boundary ℤ 0 (generator sg - boundary ℤ 1 y)) = 0 at h1
  have e2 : boundary ℤ 0 (generator sg - boundary ℤ 1 y) = boundary ℤ 0 (generator sg) := by
    refine (map_sub (boundary ℤ 0) _ _).trans ?_
    have h2 : boundary ℤ 0 (boundary ℤ 1 y) = 0 := (singularComplex ℤ X).d_sq 0 y
    rw [h2, sub_zero]
  replace h1 := (congrArg ev e2).symm.trans h1
  rw [hbd] at h1
  have e0 : sg (facet 0 (vertex 0)) = b := hf 0 _
  have e1 : sg (facet 1 (vertex 0)) = a := hf 1 _
  rw [e0, e1] at h1
  have ea : φ a = 1 := ite_eq_left (JoinedIn.refl ha)
  have eb : φ b = 0 := ite_eq_right fun h => hn h.symm
  rw [ea, eb] at h1
  exact absurd h1 (by decide)

theorem exists_glBlock_mem_whiteheadElementary {π : Type*} [Group π]
    [Subsingleton (WhiteheadGroup π)] {n : ℕ} (E : GL (Fin n) (MonoidAlgebra ℤ π)) :
    ∃ m, glBlock n m (E, 1) ∈ whiteheadElementary π (n + m) := by
  have key : ∀ a b : WhiteheadMatrix π, Relation.EqvGen (WhiteheadStep π) a b →
      ∃ N, ∃ (ha : a.1 ≤ N) (hb : b.1 ≤ N),
        glTo ha a.2 * (glTo hb b.2)⁻¹ ∈ whiteheadElementary π N := by
    intro a b h
    induction h with
    | rel a b h =>
      cases h with
      | @operation m F A hF =>
        refine ⟨m, le_rfl, le_rfl, ?_⟩
        rw [glTo_self, glTo_self, _root_.mul_inv_rev, mul_inv_cancel_left]
        exact inv_mem (Subgroup.subset_closure hF)
      | @stabilize m A =>
        refine ⟨m + 1, Nat.le_succ m, le_rfl, ?_⟩
        rw [glTo_self, glTo_succ le_rfl, glTo_self, mul_inv_cancel]
        exact one_mem _
    | refl a => exact ⟨a.1, le_rfl, le_rfl, by rw [mul_inv_cancel]; exact one_mem _⟩
    | symm a b _ ih =>
      obtain ⟨N, ha, hb, h⟩ := ih
      refine ⟨N, hb, ha, ?_⟩
      have h' := inv_mem h
      rwa [_root_.mul_inv_rev, inv_inv] at h'
    | trans a b d _ _ ih ih' =>
      obtain ⟨N, ha, hb, h⟩ := ih
      obtain ⟨N', hb', hd, h'⟩ := ih'
      refine ⟨max N N', ha.trans (le_max_left _ _), hd.trans (le_max_right _ _), ?_⟩
      have h₁ := WhiteheadGroup.glTo_mem (le_max_left N N') h
      have h₂ := WhiteheadGroup.glTo_mem (le_max_right N N') h'
      rw [map_mul, map_inv, ← glTo_trans, ← glTo_trans] at h₁ h₂
      have h₃ := mul_mem h₁ h₂
      rwa [mul_assoc, inv_mul_cancel_left] at h₃
  have e : (Quot.mk (WhiteheadStep π) ⟨n, E⟩ : Quot (WhiteheadStep π)) =
      Quot.mk (WhiteheadStep π) ⟨0, 1⟩ := Subsingleton.elim (α := WhiteheadGroup π) _ _
  obtain ⟨N, hn, h0, h⟩ := key _ _ (Quot.eqvGen_exact e)
  change glTo hn E * (glTo h0 1)⁻¹ ∈ whiteheadElementary π N at h
  rw [map_one, inv_one, mul_one] at h
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact ⟨m, by rwa [glBlock_one_right]⟩

theorem exists_units_mul_eq_of_split {π : Type*} [Group π] {α β r : ℕ}
    (M : Matrix (Fin α) (Fin β) (MonoidAlgebra ℤ π))
    (F : Matrix (Fin r) (Fin β) (MonoidAlgebra ℤ π))
    (hsplit : Bijective fun p : (Fin r → MonoidAlgebra ℤ π) × (Fin α → MonoidAlgebra ℤ π) =>
      p.1 ᵥ* F + p.2 ᵥ* M)
    (sg : MonoidAlgebra ℤ π ≃+ MonoidAlgebra ℤ π) (hsgm : ∀ a b, sg (a * b) = sg b * sg a)
    (hsg1 : sg 1 = 1) (ε : Fin β → ℤˣ) (δ : Fin α → ℤˣ)
    (M' : Matrix (Fin β) (Fin α) (MonoidAlgebra ℤ π))
    (hM' : ∀ j i, M' j i = ε j • δ i • sg (M i j)) :
    ∃ h : β = r + α, ∃ E : GL (Fin (r + α)) (MonoidAlgebra ℤ π),
      E.val * M'.submatrix (finCongr h.symm) id =
        Matrix.of fun (i : Fin (r + α)) (j : Fin α) => if i = Fin.natAdd r j then 1 else 0 := by
  set P : Matrix (Fin (r + α)) (Fin β) (MonoidAlgebra ℤ π) :=
    Matrix.of fun i => Fin.addCases (fun i => F i) (fun i => M i) i with hP
  have hPm : ∀ a : Fin (r + α) → MonoidAlgebra ℤ π,
      a ᵥ* P = (fun i => a (Fin.castAdd α i)) ᵥ* F + (fun i => a (Fin.natAdd r i)) ᵥ* M := by
    intro a
    funext j
    simp only [vecMul, dotProduct, Fin.sum_univ_add, hP, of_apply, Fin.addCases_left,
      Fin.addCases_right, Pi.add_apply]
  have hPb : Bijective fun a : Fin (r + α) → MonoidAlgebra ℤ π => a ᵥ* P := by
    have e : (fun a : Fin (r + α) → MonoidAlgebra ℤ π => a ᵥ* P) =
        (fun p => p.1 ᵥ* F + p.2 ᵥ* M) ∘ (Fin.appendEquiv r α).symm := funext hPm
    rw [e]
    exact hsplit.comp (Fin.appendEquiv r α).symm.bijective
  choose Q hQ using fun k => hPb.2 ((1 : Matrix (Fin β) (Fin β) (MonoidAlgebra ℤ π)) k)
  have hQP : Matrix.of Q * P = 1 := funext hQ
  have hPQ : P * Matrix.of Q = 1 := by
    refine funext fun i => hPb.1 ?_
    have h : P * Matrix.of Q * P = (1 : Matrix (Fin (r + α)) (Fin (r + α)) (MonoidAlgebra ℤ π)) * P := by
      rw [Matrix.mul_assoc, hQP, Matrix.mul_one, Matrix.one_mul]
    exact congrFun h i
  have h : β = r + α := (Novikov.SmoothCobordism.Slide.card_eq_of_inverse P _ hPQ hQP).symm
  subst h
  refine ⟨rfl, ?_⟩
  let τ : ∀ {a b : ℕ}, Matrix (Fin a) (Fin b) (MonoidAlgebra ℤ π) →
      Matrix (Fin b) (Fin a) (MonoidAlgebra ℤ π) := fun A => Matrix.of fun i j => sg (A j i)
  have hτm : ∀ {a b d : ℕ} (A : Matrix (Fin a) (Fin b) (MonoidAlgebra ℤ π))
      (B : Matrix (Fin b) (Fin d) (MonoidAlgebra ℤ π)), τ (A * B) = τ B * τ A := by
    intro a b d A B
    refine Matrix.ext fun i j => ?_
    change sg (∑ l, A j l * B l i) = ∑ l, sg (B l i) * sg (A j l)
    simp only [map_sum, hsgm]
  have hτ1 : ∀ {a : ℕ}, τ (1 : Matrix (Fin a) (Fin a) (MonoidAlgebra ℤ π)) = 1 := by
    intro a
    refine Matrix.ext fun i j => ?_
    change sg ((1 : Matrix (Fin a) (Fin a) (MonoidAlgebra ℤ π)) j i) = (1 : Matrix _ _ _) i j
    rcases eq_or_ne i j with rfl | hij
    · rw [Matrix.one_apply_eq, hsg1]
    · rw [Matrix.one_apply_ne hij.symm, Matrix.one_apply_ne hij, map_zero]
  let D : ∀ {a : ℕ}, (Fin a → ℤˣ) → Matrix (Fin a) (Fin a) (MonoidAlgebra ℤ π) :=
    fun u => Matrix.diagonal fun i => ((u i : ℤ) : MonoidAlgebra ℤ π)
  have hD : ∀ {a : ℕ} (u : Fin a → ℤˣ), D u * D u = 1 := by
    intro a u
    change Matrix.diagonal _ * Matrix.diagonal _ = 1
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    refine congrArg Matrix.diagonal (funext fun i => ?_)
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  let d : Fin (r + α) → ℤˣ := Fin.addCases (fun _ => 1) δ
  have hM'' : M' = D ε * τ M * D δ := by
    refine Matrix.ext fun j i => ?_
    change M' j i = (Matrix.diagonal (fun a => ((ε a : ℤ) : MonoidAlgebra ℤ π)) * τ M *
      Matrix.diagonal (fun a => ((δ a : ℤ) : MonoidAlgebra ℤ π))) j i
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, hM', Units.smul_def, Units.smul_def, zsmul_eq_mul,
      zsmul_eq_mul, mul_assoc]
    refine congrArg _ ?_
    exact Int.cast_comm _ _
  have hQτ : τ (Matrix.of Q) * τ M =
      Matrix.of fun (i : Fin (r + α)) (j : Fin α) => if i = Fin.natAdd r j then 1 else 0 := by
    have h1 : τ (Matrix.of Q) * τ P = 1 := by rw [← hτm, hPQ, hτ1]
    refine Matrix.ext fun i j => ?_
    have h2 := congrFun (congrFun h1 i) (Fin.natAdd r j)
    rw [Matrix.mul_apply, Matrix.one_apply] at h2
    rw [Matrix.mul_apply, of_apply, ← h2]
    refine Finset.sum_congr rfl fun l _ => ?_
    change _ = _ * sg (P (Fin.natAdd r j) l)
    rw [show P (Fin.natAdd r j) l = M j l by rw [hP, of_apply, Fin.addCases_right]]
    rfl
  let E : GL (Fin (r + α)) (MonoidAlgebra ℤ π) :=
    { val := D d * τ (Matrix.of Q) * D ε
      inv := D ε * τ P * D d
      val_inv := by
        rw [show D d * τ (Matrix.of Q) * D ε * (D ε * τ P * D d) =
            D d * (τ (Matrix.of Q) * ((D ε * D ε) * τ P)) * D d by
          simp only [Matrix.mul_assoc], hD, Matrix.one_mul, ← hτm, hPQ, hτ1, Matrix.mul_one, hD]
      inv_val := by
        rw [show D ε * τ P * D d * (D d * τ (Matrix.of Q) * D ε) =
            D ε * (τ P * ((D d * D d) * τ (Matrix.of Q))) * D ε by
          simp only [Matrix.mul_assoc], hD, Matrix.one_mul, ← hτm, hQP, hτ1, Matrix.mul_one, hD] }
  refine ⟨E, ?_⟩
  change D d * τ (Matrix.of Q) * D ε * M' = _
  rw [hM'', show D d * τ (Matrix.of Q) * D ε * (D ε * τ M * D δ) =
      D d * (τ (Matrix.of Q) * ((D ε * D ε) * τ M)) * D δ by simp only [Matrix.mul_assoc], hD,
    Matrix.one_mul, hQτ]
  refine Matrix.ext fun i j => ?_
  change (Matrix.diagonal (fun a => ((d a : ℤ) : MonoidAlgebra ℤ π)) *
    Matrix.of (fun (a : Fin (r + α)) (b : Fin α) =>
      if a = Fin.natAdd r b then (1 : MonoidAlgebra ℤ π) else 0) *
    Matrix.diagonal (fun a => ((δ a : ℤ) : MonoidAlgebra ℤ π))) i j = _
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, of_apply]
  split_ifs with hij
  · have e : d i = δ j := by
      rw [hij]
      exact Fin.addCases_right _
    rw [mul_one, e, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
      Int.cast_one]
  · rw [mul_zero, zero_mul]

theorem exists_criticalOfIndex_eq_empty_of_isStablyBased [ConnectedSpace c.total] (hk : 4 ≤ k)
    (hπ' : ∀ x : V', Bijective (FundamentalGroup.map
      ⟨c.upper, c.upper_isSmoothEmbedding.contMDiff.continuous⟩ x))
    (hwh : ∀ x : c.total, Subsingleton (WhiteheadGroup (FundamentalGroup c.total x)))
    {f : c.MorseFunction} (ξ : f.GradientLikeField) (hξ : ξ.IsOrdered)
    {s : ℕ} (hs : 3 ≤ s) (hs' : s ≤ k - 2)
    (honly : ∀ l, l ≠ s → l ≠ s + 1 → ξ.criticalOfIndex l = ∅) (x : c.total)
    (hupp : ∀ i ≤ k + 1 - s, Subsingleton (Relative.Homology ℤ
      (SmoothCobordism.Slide.Inverse.coverProj c x ⁻¹' range c.upper) i))
    (hfree : IsStablyBased x s 0) :
    ∃ (g : c.MorseFunction) (η : g.GradientLikeField), η.IsOrdered ∧
      ∀ l, l ≠ s → η.criticalOfIndex l = ∅ := by
  obtain ⟨q, rfl⟩ : ∃ q, s = q + 2 := ⟨s - 2, by omega⟩
  obtain ⟨g, η, -, -, hidx, hnice, -, -⟩ := ξ.exists_nice hξ
  obtain ⟨α, β, ζ, m, hζ, -, -⟩ := SmoothCobordism.Slide.exists_marking_of_nice η hnice (r := q)
    (s := k - 4 - q) (by omega) x (fun _ => False) fun _ _ h => h.elim
  have hζnice : ζ.IsNice := fun n p hp => hnice n p (hζ n ▸ hp)
  have honly' : ∀ l, l ≠ q + 2 → l ≠ q + 3 → ζ.criticalOfIndex l = ∅ := fun l h₁ h₂ => by
    rw [hζ, hidx]
    exact honly l h₁ h₂
  have : PathConnectedSpace c.total := RelativeCobordism.pathConnectedSpace_total
  have : SimplyConnectedSpace (Novikov.Fibering.PathCover x) :=
    Novikov.Fibering.simplyConnectedSpace_pathCover
  have hp := Novikov.Fibering.isQuotientCoveringMap_pathCover (x₀ := x)
  obtain ⟨H, _, T, b, t, hb, ht, -, -, ψ, hψT, hψ, hψker⟩ :=
    SmoothCobordism.Slide.Inverse.exists_handle_data_cover m hζnice.isOrdered
      fun l hl => honly' l (by omega) (by omega)
  obtain ⟨e, he, hker⟩ := exists_coverPresentation (q + 2) T b t hb (Matrix.of m.entry) ht ψ
    hψT hψ hψker
  obtain ⟨N, hN⟩ := m.exists_rightInverse hζnice.isOrdered honly' (by omega)
    (SmoothCobordism.Slide.Inverse.coverProj c x) hp (hupp (k - 4 - q + 3) (by omega))
  obtain ⟨r, e', v, hbij⟩ := hfree
  have he' : Bijective fun a => SmoothCobordism.Slide.coverCombination (range c.lower) (q + 2) a e' := by
    refine ⟨fun a a' h => hbij.1 (Prod.ext h (Subsingleton.elim _ _)), fun z => ?_⟩
    obtain ⟨a, ha⟩ := hbij.2 (z, 0)
    exact ⟨a, congrArg Prod.fst ha⟩
  choose F hF using fun i => he (e' i)
  let φ : (Fin β → MonoidAlgebra ℤ (FundamentalGroup c.total x)) →+
      Relative.Homology ℤ (SmoothCobordism.Slide.Inverse.coverProj c x ⁻¹' range c.lower) (q + 2) :=
    AddMonoidHom.mk' (fun a => SmoothCobordism.Slide.coverCombination (range c.lower) (q + 2) a e)
      fun a a' => coverCombination_add _ _ a a' e
  have hφF : ∀ a : Fin r → MonoidAlgebra ℤ (FundamentalGroup c.total x),
      φ (a ᵥ* Matrix.of F) = SmoothCobordism.Slide.coverCombination (range c.lower) (q + 2) a e' := by
    intro a
    refine (coverCombination_vecMul (range c.lower) (q + 2) a (Matrix.of F) e).trans ?_
    exact congrArg _ (funext hF)
  have hφM : ∀ a : Fin α → MonoidAlgebra ℤ (FundamentalGroup c.total x),
      φ (a ᵥ* Matrix.of m.entry) = 0 := fun a => (hker _).2 ⟨a, rfl⟩
  have hsplit : Bijective fun p : (Fin r → MonoidAlgebra ℤ (FundamentalGroup c.total x)) ×
      (Fin α → MonoidAlgebra ℤ (FundamentalGroup c.total x)) =>
      p.1 ᵥ* Matrix.of F + p.2 ᵥ* Matrix.of m.entry := by
    refine ⟨fun p p' h => ?_, fun w => ?_⟩
    · change p.1 ᵥ* Matrix.of F + p.2 ᵥ* Matrix.of m.entry =
        p'.1 ᵥ* Matrix.of F + p'.2 ᵥ* Matrix.of m.entry at h
      have h₁ : p.1 = p'.1 := he'.1 (by
        have := congrArg φ h
        rwa [map_add, map_add, hφM, hφM, add_zero, add_zero, hφF, hφF] at this)
      rw [h₁] at h
      have h₂ := congrArg (· ᵥ* N) (add_left_cancel h)
      simp only [vecMul_vecMul, hN, vecMul_one] at h₂
      exact Prod.ext h₁ h₂
    · obtain ⟨a, ha⟩ := he'.2 (φ w)
      obtain ⟨d, hd⟩ := (hker (w - a ᵥ* Matrix.of F)).1 (by
        change φ (w - a ᵥ* Matrix.of F) = 0
        rw [map_sub, hφF]
        exact sub_eq_zero.2 ha.symm)
      refine ⟨(a, d), ?_⟩
      change a ᵥ* Matrix.of F + d ᵥ* Matrix.of m.entry = w
      change d ᵥ* Matrix.of m.entry = w - a ᵥ* Matrix.of F at hd
      rw [hd, add_sub_cancel]
  obtain ⟨g', η', m', hord', hcrit', -, sg, ε, δ, hsgm, hsg1, -, hm'⟩ :=
    m.exists_reverse hζnice.isOrdered honly' (by omega)
  obtain ⟨h, E, hE⟩ := exists_units_mul_eq_of_split (Matrix.of m.entry) (Matrix.of F) hsplit sg hsgm
    hsg1 ε δ (Matrix.of m'.entry) hm'
  subst h
  replace hE : E.val * Matrix.of m'.entry =
      Matrix.of fun (i : Fin (r + α)) (j : Fin α) => if i = Fin.natAdd r j then 1 else 0 := hE
  have : ConnectedSpace c.reverse.total := inferInstanceAs (ConnectedSpace c.total)
  have : Nonempty V' := SmoothCobordism.Slide.nonempty_upper ξ (eq_empty_of_forall_notMem fun p hp => by
    rw [honly _ (by omega) (by omega)] at hp
    exact hp)
  have : Nonempty V := SmoothCobordism.Slide.nonempty_upper (c := c.reverse) ξ.reverse (by
    rw [ξ.criticalOfIndex_reverse le_rfl, Nat.sub_self]
    exact honly _ (by omega) (by omega))
  have : PathConnectedSpace V' := by
    have hA : ∀ v : V', ∃ a, SmoothCobordism.Slide.Inverse.coverProj c x a = c.upper v := fun v =>
      hp.surjective (c.upper v)
    let e : V' ≃ₜ range c.upper := c.upper_isSmoothEmbedding.isEmbedding.toHomeomorph
    refine ⟨inferInstance, fun v w => ?_⟩
    obtain ⟨a, ha⟩ := hA v
    obtain ⟨a', ha'⟩ := hA w
    have h := joinedIn_of_subsingleton_homology_one
      (SmoothCobordism.Slide.Inverse.coverProj c x ⁻¹' range c.upper) (hupp 1 (by omega))
      (a := a) (b := a') (show SmoothCobordism.Slide.Inverse.coverProj c x a ∈ range c.upper from
        ha ▸ mem_range_self v) (show SmoothCobordism.Slide.Inverse.coverProj c x a' ∈ range c.upper from
        ha' ▸ mem_range_self w) (PathConnectedSpace.joined a a')
    have h' : JoinedIn (range c.upper) (c.upper v) (c.upper w) := by
      have := (h.map (SmoothCobordism.Slide.Inverse.coverProj c x).continuous.continuousOn).mono (image_preimage_subset _ _)
      rwa [ha, ha'] at this
    have h'' := ((joinedIn_iff_joined (mem_range_self v) (mem_range_self w)).1 h').map
      e.symm.continuous
    rwa [show e.symm ⟨c.upper v, mem_range_self v⟩ = v from e.symm_apply_apply v,
      show e.symm ⟨c.upper w, mem_range_self w⟩ = w from e.symm_apply_apply w] at h''
  have hlr : SmoothCobordism.LevelGroup.Reflects
      ⟨c.reverse.lower, c.reverse.lower_isSmoothEmbedding.isEmbedding.continuous⟩ := by
    intro y l hl
    refine Path.Homotopic.Quotient.exact (congrArg FundamentalGroup.toPath
      ((hπ' y).1 (a₁ := FundamentalGroup.fromPath (.mk l))
        (a₂ := FundamentalGroup.fromPath (.mk (Path.refl y))) ?_))
    exact congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 hl)
  have hls : ∀ v : V', Surjective (FundamentalGroup.map
      ⟨c.reverse.lower, c.reverse.lower_isSmoothEmbedding.isEmbedding.continuous⟩ v) :=
    fun v => (hπ' v).2
  have := hwh x
  obtain ⟨n, hn⟩ := exists_glBlock_mem_whiteheadElementary E
  have hreal : SmoothCobordism.Slide.IsRealised c.reverse (k - 4 - q + 1) (q + 2 - 2 - 1) x
      (Matrix.of m'.entry) := by
    rw [show q + 2 - 2 - 1 = q - 1 by omega]
    exact ⟨g', η', m', hcrit', hord', rfl⟩
  have h1 := (hreal.stabilize_many n).elementary_mul (c := c.reverse) hlr hls hn
  have hmul : (glBlock (r + α) n (E, 1)).val * reindex finSumFinEquiv finSumFinEquiv
        (fromBlocks (Matrix.of m'.entry) 0 0 (1 : Matrix (Fin n) (Fin n) _)) =
      reindex finSumFinEquiv finSumFinEquiv (fromBlocks
        (Matrix.of fun (i : Fin (r + α)) (j : Fin α) =>
          if i = Fin.natAdd r j then (1 : MonoidAlgebra ℤ (FundamentalGroup c.total x)) else 0)
        0 0 (1 : Matrix (Fin n) (Fin n) _)) := by
    rw [val_glBlock, ← hE, Units.val_one, reindex_apply, reindex_apply, reindex_apply,
      submatrix_mul_equiv, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_one]
  rw [hmul] at h1
  have h2 := SmoothCobordism.Slide.IsRealised.destabilize_many (c := c.reverse) hlr hls (by omega) n h1
  have h3 := SmoothCobordism.Slide.IsRealised.cancel_all (c := c.reverse) hlr hls (by omega) r α h2
  obtain ⟨g₂, η₂, m₂, hcrit₂, hord₂, -⟩ := h3
  have key : ∀ l, l ≠ q + 2 → η₂.reverse.criticalOfIndex l = ∅ := by
    intro l hl
    rcases Nat.lt_or_ge (k + 2) l with hlk | hlk
    · exact η₂.reverse.criticalOfIndex_eq_empty_of_lt hlk
    rw [η₂.criticalOfIndex_reverse hlk]
    refine eq_empty_of_forall_notMem fun p hp => ?_
    have hmem : p ∈ g₂.criticalPoints := hp.1
    rw [hcrit₂] at hmem
    rcases hmem with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact i.elim0
    have h' : m₂.high i ∈ η₂.criticalOfIndex (k - 4 - q + 1 + 3) :=
      m₂.range_high ▸ mem_range_self i
    obtain ⟨_, h₁⟩ := hp
    obtain ⟨_, h₂⟩ := h'
    have := h₁.symm.trans h₂
    omega
  have back : ∀ d : RelativeCobordism V V' B, d = c.reverse.reverse →
      ∃ (g : d.MorseFunction) (η : g.GradientLikeField), η.IsOrdered ∧
        ∀ l, l ≠ q + 2 → η.criticalOfIndex l = ∅ := by
    rintro d rfl
    exact ⟨g₂.reverse, η₂.reverse, hord₂.reverse, key⟩
  exact back c c.reverse_reverse.symm

end Based

end Novikov.WallSurgery.Odd
