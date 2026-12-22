module

public import Novikov.HomotopySphere.EvenSurgery.Closing.GaussPlanes

@[expose] public section

noncomputable section

open Set Function Metric Topology Matrix Novikov.PontryaginDef Novikov.ThomSpace Novikov.Serre
open Novikov.Serre.VectorK
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open SmoothCobordism (closedModel CompactManifold BoundaryParametrization HandleSphere
  IsSmoothOpenEmbedding)
open WallSurgery.Normal (ProjectionBundle StableFraming)

theorem total_complement_eq {n : ℕ} {M : CompactManifold.{0} (closedModel (n + 1))}
    {d : Disc M} {V : Type} [TopologicalSpace V] [CompactSpace V] [Nonempty V] {ι : V → M}
    (ιe : IsEmbedding ι) (ιr : range ι = (d.toFun '' ball 0 1)ᶜ)
    (i : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → V)
    (hi : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      ι (i u) = d.toFun (u : EuclideanSpace ℝ (Fin (n + 1))))
    {a b m k l : ℕ} (rankA : m + k = a) (rankB : m + l = b) (kpos : 0 < k) (lpos : 0 < l)
    (Ain : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin a) (Fin m) ℝ)
    (Aout : V → Matrix (Fin a) (Fin m) ℝ)
    (Bin : EuclideanSpace ℝ (Fin (n + 1)) → Matrix (Fin b) (Fin m) ℝ)
    (Bout : V → Matrix (Fin b) (Fin m) ℝ)
    (Ainc : Continuous Ain) (Aoutc : Continuous Aout) (Binc : Continuous Bin)
    (Boutc : Continuous Bout) (Aini : ∀ y, Injective (Ain y).mulVec)
    (Aouti : ∀ v, Injective (Aout v).mulVec) (Bini : ∀ y, Injective (Bin y).mulVec)
    (Bouti : ∀ v, Injective (Bout v).mulVec)
    (D : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 → Matrix (Fin m) (Fin m) ℝ)
    (Ddet : ∀ u, (D u).det = 1)
    (agreeA : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      Ain (u : EuclideanSpace ℝ (Fin (n + 1))) = Aout (i u) * D u)
    (agreeB : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      Bin (u : EuclideanSpace ℝ (Fin (n + 1))) = Bout (i u) * D u)
    (γ : C(M, OrientedPlane a k)) (H : C(M, OrientedPlane b l))
    (γin : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      γ (d.toFun y) = orientedComplement rankA kpos (Ain y) (Aini y))
    (γout : ∀ v, γ (ι v) = orientedComplement rankA kpos (Aout v) (Aouti v))
    (Hin : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      H (d.toFun y) = orientedComplement rankB lpos (Bin y) (Bini y))
    (Hout : ∀ v, H (ι v) = orientedComplement rankB lpos (Bout v) (Bouti v))
    (c : ∀ j : ℕ, LinearStableCochain (4 * (j + 1)))
    (hc : ∀ j, IsLinearStableCocycle (c j)) (hcn : ∀ j, LinearNormalizedPontryagin j (c j))
    (kle : k ≤ a) (lle : l ≤ b) : total c kle γ = total c lle H := by
  set Cin : EuclideanSpace ℝ (Fin (n + 1)) × I → Matrix (Fin (a + b)) (Fin m) ℝ :=
    fun p => stack ((1 - (p.2 : ℝ)) • Ain p.1) ((p.2 : ℝ) • Bin p.1) with hCin
  set Cout : V × I → Matrix (Fin (a + b)) (Fin m) ℝ :=
    fun p => stack ((1 - (p.2 : ℝ)) • Aout p.1) ((p.2 : ℝ) • Bout p.1) with hCout
  have either : ∀ t : I, (1 - (t : ℝ)) ≠ 0 ∨ (t : ℝ) ≠ 0 := by
    intro t
    by_cases ht : (t : ℝ) = 0
    · exact Or.inl (by rw [ht, sub_zero]; exact one_ne_zero)
    · exact Or.inr ht
  have Cini : ∀ p, Injective (Cin p).mulVec := fun p =>
    injective_stack_smul _ _ _ _ ((either p.2).imp (fun h => ⟨h, Aini p.1⟩)
      (fun h => ⟨h, Bini p.1⟩))
  have Couti : ∀ p, Injective (Cout p).mulVec := fun p =>
    injective_stack_smul _ _ _ _ ((either p.2).imp (fun h => ⟨h, Aouti p.1⟩)
      (fun h => ⟨h, Bouti p.1⟩))
  have tc : ∀ {Y : Type} [TopologicalSpace Y], Continuous fun p : Y × I => (p.2 : ℝ) :=
    fun {Y} _ => continuous_subtype_val.comp continuous_snd
  have Cinc : Continuous Cin := continuous_stack
    ((continuous_const.sub tc).smul (Ainc.comp continuous_fst))
    (tc.smul (Binc.comp continuous_fst))
  have Coutc : Continuous Cout := continuous_stack
    ((continuous_const.sub tc).smul (Aoutc.comp continuous_fst))
    (tc.smul (Boutc.comp continuous_fst))
  have rankC : m + (k + b) = a + b := by omega
  have le0 : k + b ≤ a + b := by omega
  obtain ⟨Γ, Γin, Γout⟩ := exists_gluedComplement d ιe ιr i hi (X := I) rankC
    (show 0 < k + b by omega) Cin Cout Cinc Coutc Cini Couti D Ddet (fun u t => by
      change stack ((1 - (t : ℝ)) • Ain u) ((t : ℝ) • Bin u) =
        stack ((1 - (t : ℝ)) • Aout (i u)) ((t : ℝ) • Bout (i u)) * D u
      rw [agreeA, agreeB, stack_mul, Matrix.smul_mul, Matrix.smul_mul])
  set Γ0 : C(M, OrientedPlane (a + b) (k + b)) :=
    Γ.comp ((ContinuousMap.id M).prodMk (ContinuousMap.const M (0 : I))) with hΓ0
  set Γ1 : C(M, OrientedPlane (a + b) (k + b)) :=
    Γ.comp ((ContinuousMap.id M).prodMk (ContinuousMap.const M (1 : I))) with hΓ1
  have homotopic : Γ0.Homotopic Γ1 := ⟨{
    toFun := fun p => Γ (p.2, p.1)
    continuous_toFun := Γ.continuous.comp (continuous_snd.prodMk continuous_fst)
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl }⟩
  have op0 : ∀ x : M, planeOperator true (Γ0 x) =
      blockMatrix (planeOperator true (γ x)) (1 : Matrix (Fin b) (Fin b) ℝ) := by
    intro x
    have piece : ∀ (A : Matrix (Fin a) (Fin m) ℝ) (hA : Injective A.mulVec)
        (B : Matrix (Fin b) (Fin m) ℝ)
        (hC : Injective (stack ((1 - ((0 : I) : ℝ)) • A) (((0 : I) : ℝ) • B)).mulVec),
        γ x = orientedComplement rankA kpos A hA →
        Γ0 x = orientedComplement rankC (show 0 < k + b by omega) _ hC →
        planeOperator true (Γ0 x) =
          blockMatrix (planeOperator true (γ x)) (1 : Matrix (Fin b) (Fin b) ℝ) := by
      intro A hA B hC e1 e2
      rw [e1, e2, planeOperator_orientedComplement_gram, planeOperator_orientedComplement_gram,
        ← normalMatrix_stack_zero]
      refine congrArg normalMatrix ?_
      rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul]
    by_cases mem : x ∈ d.toFun '' ball 0 1
    · obtain ⟨y, hy, rfl⟩ := mem
      have hy' := ball_subset_closedBall hy
      exact piece (Ain y) (Aini y) (Bin y) (Cini (y, 0)) (γin y hy') (Γin y hy' 0)
    · obtain ⟨v, rfl⟩ : x ∈ range ι := ιr ▸ mem
      exact piece (Aout v) (Aouti v) (Bout v) (Couti (v, 0)) (γout v) (Γout v 0)
  have op1 : ∀ x : M, planeOperator true (Γ1 x) =
      blockMatrix (1 : Matrix (Fin a) (Fin a) ℝ) (planeOperator true (H x)) := by
    intro x
    have piece : ∀ (A : Matrix (Fin a) (Fin m) ℝ) (B : Matrix (Fin b) (Fin m) ℝ)
        (hB : Injective B.mulVec)
        (hC : Injective (stack ((1 - ((1 : I) : ℝ)) • A) (((1 : I) : ℝ) • B)).mulVec),
        H x = orientedComplement rankB lpos B hB →
        Γ1 x = orientedComplement rankC (show 0 < k + b by omega) _ hC →
        planeOperator true (Γ1 x) =
          blockMatrix (1 : Matrix (Fin a) (Fin a) ℝ) (planeOperator true (H x)) := by
      intro A B hB hC e1 e2
      rw [e1, e2, planeOperator_orientedComplement_gram, planeOperator_orientedComplement_gram,
        ← normalMatrix_zero_stack]
      refine congrArg normalMatrix ?_
      rw [Set.Icc.coe_one, sub_self, zero_smul, one_smul]
    by_cases mem : x ∈ d.toFun '' ball 0 1
    · obtain ⟨y, hy, rfl⟩ := mem
      have hy' := ball_subset_closedBall hy
      exact piece (Ain y) (Bin y) (Bini y) (Cini (y, 1)) (Hin y hy') (Γin y hy' 1)
    · obtain ⟨v, rfl⟩ : x ∈ range ι := ιr ▸ mem
      exact piece (Aout v) (Bout v) (Bouti v) (Couti (v, 1)) (Hout v) (Γout v 1)
  have whole : ∀ e : ℕ, ∃ P : OrientedPlane e e, planeOperator true P = 1 := by
    intro e
    refine ⟨Quotient.mk _ ⟨1, by rw [transpose_one, Matrix.one_mul]⟩, ?_⟩
    rw [planeOperator_true]
    change (1 : Matrix (Fin e) (Fin e) ℝ) * (1 : Matrix (Fin e) (Fin e) ℝ)ᵀ = 1
    rw [transpose_one, Matrix.one_mul]
  have zero_end : total c le0 Γ0 = total c kle γ := by
    obtain ⟨W, hW⟩ := whole b
    have e := total_eq_of_operator c hc hcn le0 Γ0
      ((planeSum a k b b).comp (γ.prodMk (ContinuousMap.const M W)))
      fun x => by
        rw [op0]
        change _ = planeOperator true (planeSum a k b b (γ x, W))
        rw [planeOperator_planeSum, hW]
    rw [e, total_planeSum c hc hcn kle le_rfl le0, total_const c le_rfl W, mul_one]
  have one_end : total c le0 Γ1 = total c lle H := by
    obtain ⟨W, hW⟩ := whole a
    have le1 : a + l ≤ a + b := by omega
    have e := total_projector c (show k + b = a + l by omega) le0 le1 Γ1
      ((planeSum a a b l).comp ((ContinuousMap.const M W).prodMk H))
      fun x => by
        have op : planeOperator true (Γ1 x) = planeOperator true
            (planeSum a a b l (W, H x)) := by
          rw [op1, planeOperator_planeSum, hW]
        have both : ∀ {e e' : ℕ} (P : OrientedPlane (a + b) e) (R : OrientedPlane (a + b) e'),
            planeOperator true P = planeOperator true R →
              complementMatrix P = complementMatrix R := fun P R h => by
          exact sub_right_injective h
        exact both _ _ op
    rw [e, total_planeSum c hc hcn le_rfl lle le1, total_const c le_rfl W, one_mul]
  rw [← zero_end, total_homotopic c le0 homotopic, one_end]

end Novikov.HomotopySphere.EvenSurgery.Closing
