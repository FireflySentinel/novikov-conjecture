module

public import Novikov.HomotopySphere.EvenSurgery.Closing.Compare
public import Novikov.HomotopySphere.EvenSurgery.Closing.Lattice
public import Novikov.HomotopySphere.EvenSurgery.Filling
public import Novikov.LefschetzDuality.Manifold
public import Novikov.LefschetzDuality.Statements
public import Novikov.ProjectiveBinaryDegree
public import Novikov.SerreClass.Sphere.SphereHomology

@[expose] public section

noncomputable section

open Set Function Metric Topology Module CategoryTheory
open scoped Simplicial

namespace Novikov.HomotopySphere.EvenSurgery.Closing

open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open LefschetzDuality (Cochain coboundary capAt intCast compactCocycles
  intCast_generator intCast_boundary intCast_push intCast_supported)

universe u v

section Chains

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

def ratExtend (n : ℕ) (φ : Cochain ℤ X n) : Cochain ℚ X n :=
  Finsupp.linearCombination ℚ fun σ : SingularSimplex X n => (φ (generator σ) : ℚ)

theorem ratExtend_generator (n : ℕ) (φ : Cochain ℤ X n) (σ : SingularSimplex X n) :
    ratExtend n φ (generator σ) = (φ (generator σ) : ℚ) := by
  refine (Finsupp.linearCombination_single ℚ 1 σ).trans ?_
  rw [one_smul]

theorem ratExtend_intCast (n : ℕ) (φ : Cochain ℤ X n) (c : Chains ℤ X n) :
    ratExtend n φ (intCast ℚ n c) = (φ c : ℚ) := by
  induction c using Chains.induction with
  | z => simp
  | add x y hx hy => rw [map_add, map_add, map_add, Int.cast_add, hx, hy]
  | unit σ a =>
    rw [map_zsmul (intCast ℚ n), intCast_generator, map_zsmul, map_smul, ratExtend_generator,
      zsmul_eq_mul, smul_eq_mul, Int.cast_mul]

theorem eq_zero_of_intCast (n : ℕ) (ψ : Cochain ℚ X n) (c : Chains ℚ X n) (m : ℕ) (hm : 0 < m)
    (c₀ : Chains ℤ X n) (e : intCast ℚ n c₀ = m • c) (h : ψ (intCast ℚ n c₀) = 0) :
    ψ c = 0 := by
  rw [e, map_nsmul, nsmul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_left (Nat.cast_ne_zero.2 hm.ne')

theorem capAt_push (p q r : ℕ) (h : p + q = r) (f : C(X, Y)) (φ : Cochain ℚ Y q)
    (c : Chains ℚ X r) :
    capAt ℚ p q r h φ (push ℚ f r c) =
      push ℚ f p (capAt ℚ p q r h (φ ∘ₗ push ℚ f q) c) := by
  refine LinearMap.congr_fun (show capAt ℚ p q r h φ ∘ₗ push ℚ f r =
    push ℚ f p ∘ₗ capAt ℚ p q r h (φ ∘ₗ push ℚ f q) from Chains.hom_ext fun σ => ?_) c
  simp only [capAt, LinearMap.comp_apply, push_generator, linearExtend_generator, map_smul,
    ContinuousMap.comp_assoc]

theorem capAt_intCast (p q r : ℕ) (h : p + q = r) (φ : Cochain ℤ X q) (c : Chains ℤ X r) :
    capAt ℚ p q r h (ratExtend q φ) (intCast ℚ r c) = intCast ℚ p (capAt ℤ p q r h φ c) := by
  induction c using Chains.induction with
  | z => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | unit σ a =>
    rw [map_zsmul (intCast ℚ r), intCast_generator, map_zsmul, map_zsmul, map_zsmul]
    refine congrArg _ ?_
    simp only [capAt, linearExtend_generator]
    rw [ratExtend_generator, map_zsmul, intCast_generator, ← Int.cast_smul_eq_zsmul ℚ]

theorem capAt_eq_zero (A : Set X) (p q r : ℕ) (h : p + q = r) (φ : Cochain ℚ X q)
    (hφ : ∀ c ∈ supportedIn ℚ A q, φ c = 0) (c : Chains ℚ X r) (hc : c ∈ supportedIn ℚ A r) :
    capAt ℚ p q r h φ c = 0 := by
  rw [← range_push_inclusion] at hc
  obtain ⟨c', rfl⟩ := hc
  have z : φ ∘ₗ push ℚ (Chains.inclusion A) q = 0 :=
    LinearMap.ext fun d => hφ _ (push_inclusion_mem ℚ A d)
  rw [capAt_push, z]
  have c0 : capAt ℚ p q r h (0 : Cochain ℚ A q) = 0 :=
    Chains.hom_ext fun σ => by
      simp only [capAt, linearExtend_generator, LinearMap.zero_apply, zero_smul]
  rw [c0, LinearMap.zero_apply, map_zero]

theorem boundary_capAt (p q m : ℕ) (h : p + q = m) (η : Cochain ℚ X q)
    (c : Chains ℚ X (m + 1)) :
    Chains.boundary ℚ p (capAt ℚ (p + 1) q (m + 1) (by omega) η c) =
      capAt ℚ p q m h η (Chains.boundary ℚ m c) +
        (-1 : ℚ) ^ (p + 1) •
          capAt ℚ p (q + 1) (m + 1) (by omega) (coboundary ℚ q η) c := by
  let := LefschetzDuality.trivialDeck X
  have : ContinuousConstSMul PUnit.{1} X := ⟨fun _ => continuous_id⟩
  have e := LefschetzDuality.groupCapAt_boundary_succ (R := ℚ) (π := PUnit.{1}) (E := X) h
    (LefschetzDuality.trivialCochain ℚ q η) c
  rw [LefschetzDuality.trivialCochain_comp_boundary] at e
  simp only [LefschetzDuality.groupCapAt_trivialCochain] at e
  exact e

theorem exists_boundary_of_subsingleton (n : ℕ) [Subsingleton (Homology ℚ X (n + 1))]
    (c : Chains ℚ X (n + 1)) (hc : Chains.boundary ℚ n c = 0) :
    ∃ f, Chains.boundary ℚ (n + 1) f = c := by
  have h : c ∈ (singularComplex ℚ X).cycles (n + 1) :=
    ((singularComplex ℚ X).mem_cycles_succ n c).2 hc
  have z : (0 : Chains ℚ X (n + 1)) ∈ (singularComplex ℚ X).cycles (n + 1) := zero_mem _
  obtain ⟨d, hd⟩ := ((singularComplex ℚ X).cycleClass_eq_iff h z).1
    (Subsingleton.elim (α := Homology ℚ X (n + 1)) _ _)
  refine ⟨d, ?_⟩
  change Chains.boundary ℚ (n + 1) d = c - 0 at hd
  rwa [sub_zero] at hd

theorem coboundary_sq (j : ℕ) (ψ : Cochain ℚ X j) :
    coboundary ℚ (j + 1) (coboundary ℚ j ψ) = 0 :=
  LinearMap.ext fun c => (congrArg ψ ((singularComplex ℚ X).d_sq j c)).trans (map_zero ψ)

theorem exists_eq_coboundary_of_cycles (j : ℕ) (ψ : Cochain ℚ X (j + 1))
    (h : ∀ c, Chains.boundary ℚ j c = 0 → ψ c = 0) :
    ∃ η : Cochain ℚ X j, coboundary ℚ j η = ψ := by
  have hk : LinearMap.ker (Chains.boundary ℚ (X := X) j) ≤ LinearMap.ker ψ :=
    fun c hc => LinearMap.mem_ker.2 (h c (LinearMap.mem_ker.1 hc))
  obtain ⟨g, hg⟩ := LinearMap.exists_extend
    ((LinearMap.ker (Chains.boundary ℚ (X := X) j)).liftQ ψ hk ∘ₗ
      (Chains.boundary ℚ (X := X) j).quotKerEquivRange.symm.toLinearMap)
  refine ⟨g, LinearMap.ext fun c => ?_⟩
  change g (Chains.boundary ℚ j c) = ψ c
  have e := LinearMap.congr_fun hg ⟨_, LinearMap.mem_range_self (Chains.boundary ℚ j) c⟩
  refine e.trans ?_
  have q : (Chains.boundary ℚ (X := X) j).quotKerEquivRange.symm
      ⟨_, LinearMap.mem_range_self (Chains.boundary ℚ j) c⟩ = Submodule.Quotient.mk c := by
    rw [LinearEquiv.symm_apply_eq]
    exact Subtype.ext rfl
  change (LinearMap.ker (Chains.boundary ℚ (X := X) j)).liftQ ψ hk
    ((Chains.boundary ℚ (X := X) j).quotKerEquivRange.symm _) = ψ c
  rw [q]
  rfl

theorem exists_extension_cocycle (f : C(X, Y)) (D : Set Y) (j : ℕ)
    (hD : ∀ i, 0 < i → Subsingleton (Homology ℚ D i))
    (hf : Bijective (Homology.map ℚ f (j + 1))) (φ : Cochain ℚ X (j + 1))
    (hφ : coboundary ℚ (j + 1) φ = 0) :
    ∃ a : Cochain ℚ Y (j + 1), coboundary ℚ (j + 1) a = 0 ∧
      (∀ c ∈ supportedIn ℚ D (j + 1), a c = 0) ∧
      ∀ c, Chains.boundary ℚ j c = 0 → a (push ℚ f (j + 1) c) = φ c := by
  set CX := singularComplex ℚ X with hCX
  set CY := singularComplex ℚ Y with hCY
  have hb : CX.boundariesInCycles (j + 1) ≤
      LinearMap.ker (φ ∘ₗ (CX.cycles (j + 1)).subtype) := by
    rintro ⟨c, hc⟩ ⟨d, hd⟩
    refine LinearMap.mem_ker.2 ?_
    change φ c = 0
    change Chains.boundary ℚ (j + 1) d = c at hd
    rw [← hd]
    exact LinearMap.congr_fun hφ d
  let g : Homology ℚ X (j + 1) →ₗ[ℚ] ℚ := (CX.boundariesInCycles (j + 1)).liftQ _ hb
  let e := LinearEquiv.ofBijective _ hf
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Cochain ℚ Y (j + 1),
      a₀ ∘ₗ (CY.cycles (j + 1)).subtype =
        (g ∘ₗ e.symm.toLinearMap) ∘ₗ CY.quotientMap (j + 1) :=
    LinearMap.exists_extend _
  have value (c : CY.cycles (j + 1)) :
      a₀ c.1 = g (e.symm (CY.cycleClass c.1 c.2)) := LinearMap.congr_fun ha₀ c
  have cocycle (w : Chains ℚ Y (j + 2)) : a₀ (Chains.boundary ℚ (j + 1) w) = 0 := by
    have hw : Chains.boundary ℚ (j + 1) w ∈ CY.cycles (j + 1) :=
      (CY.mem_cycles_succ j _).2 (CY.d_sq j w)
    refine (value ⟨_, hw⟩).trans ?_
    have z : CY.cycleClass (Chains.boundary ℚ (j + 1) w) hw = 0 :=
      (Submodule.Quotient.mk_eq_zero _).2 ⟨w, rfl⟩
    rw [z, map_zero, map_zero]
  have onX (c : Chains ℚ X (j + 1)) (hc : Chains.boundary ℚ j c = 0) :
      a₀ (push ℚ f (j + 1) c) = φ c := by
    have h : c ∈ CX.cycles (j + 1) := (CX.mem_cycles_succ j c).2 hc
    have h' : push ℚ f (j + 1) c ∈ CY.cycles (j + 1) := (inducedMap ℚ f).maps_cycles h
    refine (value ⟨_, h'⟩).trans ?_
    have m : CY.cycleClass (push ℚ f (j + 1) c) h' = e (CX.cycleClass c h) := rfl
    rw [m, e.symm_apply_apply]
    rfl
  have : ContractibleSpace PUnit.{1} := inferInstance
  have h0 : Module.Projective ℚ (Homology ℚ D 0) := Module.Projective.of_free
  obtain ⟨ψ, hψ⟩ := exists_cochain_eq_coboundary_on D j h0 (fun i hi _ => hD i hi) a₀
    fun w _ => cocycle w
  refine ⟨a₀ - coboundary ℚ j ψ, ?_, fun c hc => ?_, fun c hc => ?_⟩
  · rw [map_sub, coboundary_sq, sub_zero]
    exact LinearMap.ext cocycle
  · change a₀ c - coboundary ℚ j ψ c = 0
    rw [hψ c hc, sub_self]
  · change a₀ (push ℚ f (j + 1) c) - ψ (Chains.boundary ℚ j (push ℚ f (j + 1) c)) = φ c
    rw [← push_boundary, hc, map_zero, map_zero, sub_zero, onX c hc]

theorem subsingleton_homology_of_retraction (f : C(X, Y)) (g : C(Y, X))
    (h : (g.comp f).Homotopic (ContinuousMap.id X)) (m : ℕ)
    (hY : Subsingleton (Homology ℚ Y m)) : Subsingleton (Homology ℚ X m) := by
  have left (c : Homology ℚ X m) : Homology.map ℚ g m (Homology.map ℚ f m c) = c := by
    have e := LinearMap.congr_fun (Homology.map_comp ℚ f g m) c
    rw [Homology.map_eq_of_homotopic ℚ h, Homology.map_id] at e
    exact e.symm
  exact ⟨fun a b => by rw [← left a, ← left b, Subsingleton.elim (Homology.map ℚ f m a)]⟩

end Chains

theorem finrank_rationalHomology_top {d : ℕ} (N : ClosedOrientedManifold.{0} d)
    [PathConnectedSpace N.space] : finrank ℚ (rationalHomology N.space d) = 1 := by
  have e₀ : rationalHomology N.space 0 ≃ₗ[ℚ] ℚ :=
    (asIso ((TopCat.toSSet.obj N.space).homology₀ε rationalCoefficient.{0})).toLinearEquiv.trans
      ULift.moduleEquiv
  rw [← (N.rationalPoincareDualityEquiv d 0 (by omega)).finrank_eq, Subspace.dual_finrank_eq,
    e₀.finrank_eq, finrank_self]

theorem rationalBilinSignature_smul {V : Type} [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (B : LinearMap.BilinForm ℚ V) (hB : B.Nondegenerate)
    (hS : B.IsSymm) (t : ℚ) (htB : (t • B).Nondegenerate) (htS : (t • B).IsSymm) :
    rationalBilinSignature (t • B) htB htS =
      realSignInteger (t : ℝ) * rationalBilinSignature B hB hS := by
  classical
  have : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero
  obtain ⟨w, hw⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B) ⟨fun x y => hS.eq x y⟩
  have hw' : (t • B).iIsOrtho w := fun i j hij => by
    have h0 : B (w i) (w j) = 0 := hw hij
    change t * B (w i) (w j) = 0
    rw [h0, mul_zero]
  rw [rationalBilinSignature_orthogonal _ htB htS w hw',
    rationalBilinSignature_orthogonal B hB hS w hw, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← realSignInteger_mul, ← Rat.cast_mul]
  rfl

section Filling

variable {n k : ℕ} {S : OrientedHomotopySphere.{u} n} (F : Filling k S)

theorem exists_cochain_value {d j : ℕ} (F : Filling (j + 1) S)
    (N : ClosedOrientedManifold.{0} d) (hd : d = n + 1)
    (hk : 3 ≤ j + 1) (h : (j + 1) + (j + 1) = n + 1) (hh : (j + 1) + (j + 1) = d)
    (ι : C(F.total, N.space))
    (D : Set N.space) (hD : ∀ i, 0 < i → Subsingleton (Homology ℚ D i))
    (hbd : ∀ x, ι (F.boundaryMap x) ∈ D) (hι : Bijective (Homology.map ℚ ι (j + 1)))
    [PathConnectedSpace N.space] :
    ∃ (t : ℚ) (α : F.homology → rationalCohomology N.space (j + 1)),
      (∀ x y, t * rationalIntersectionForm N (j + 1) hh (α x) (α y) = (F.form x y : ℚ)) ∧
      ∀ (x : F.homology) (c : Chains ℤ F.total (j + 1))
        (hc : c ∈ (singularComplex ℤ F.total).cycles (j + 1))
        (w : LinearMap.ker (Chains.boundary ℚ (X := N.space) j))
        (_ : w.1 = push ℚ ι (j + 1) (intCast ℚ (j + 1) c)),
        α x (homClass N.space j w) =
          (F.form x ((singularComplex ℤ F.total).cycleClass c hc) : ℚ) := by
  subst hd
  set z : Chains ℚ F.total (n + 1) := intCast ℚ (n + 1) F.chain with hz
  have hzB : Chains.boundary ℚ n z ∈ supportedIn ℚ (range F.boundaryMap) n := by
    rw [hz, ← intCast_boundary]
    exact intCast_supported ℚ F.isFundamentalChain.relative.boundary_mem
  have hBD : MapsTo ι (range F.boundaryMap) D := by
    rintro _ ⟨x, rfl⟩
    exact hbd x
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨e, he⟩ : ∃ e : Chains ℚ D (m + 1), push ℚ (Chains.inclusion D) (m + 1) e =
      push ℚ ι (m + 1) (Chains.boundary ℚ (m + 1) z) := by
    have h₁ := push_supportedIn ℚ ι hBD (m + 1) hzB
    change push ℚ ι (m + 1) (Chains.boundary ℚ (m + 1) z) ∈ supportedIn ℚ D (m + 1) at h₁
    rwa [← range_push_inclusion] at h₁
  have ecyc : Chains.boundary ℚ m e = 0 := by
    apply injective_push ℚ (Chains.inclusion D) Subtype.val_injective m
    rw [map_zero, push_boundary, he, ← push_boundary]
    exact (congrArg (push ℚ ι m) ((singularComplex ℚ F.total).d_sq m z)).trans (map_zero _)
  have := hD (m + 1) (by omega)
  obtain ⟨f, hf⟩ := exists_boundary_of_subsingleton m e ecyc
  set w : Chains ℚ N.space (m + 2) := push ℚ (Chains.inclusion D) (m + 2) f with hw
  have wD : w ∈ supportedIn ℚ D (m + 2) := push_inclusion_mem ℚ D f
  set Z : Chains ℚ N.space (m + 2) := push ℚ ι (m + 2) z - w with hZ
  have Zcyc : Chains.boundary ℚ (m + 1) Z = 0 := by
    rw [hZ, map_sub, hw, ← push_boundary ℚ (Chains.inclusion D), hf, he, push_boundary, sub_self]
  have rep (x : F.homology) :
      ∃ (φ : compactCocycles ℤ (∅ : Set F.total) (j + 1)) (x' : (singularComplex ℤ F.total).cycles (j + 1)),
        (singularComplex ℤ F.total).cycleClass x'.1 x'.2 = x ∧ F.Related h x' φ ∧
          ∀ c ∈ supportedIn ℤ (range F.boundaryMap) (j + 1), φ.1 c = 0 := by
    obtain ⟨x', hx', rfl⟩ := (singularComplex ℤ F.total).exists_representative (j + 1) x
    obtain ⟨φ₀, hφ₀⟩ := F.exists_related hk h ⟨x', hx'⟩
    obtain ⟨φ, hφ, hv⟩ := F.exists_vanishing_related hk h hφ₀
    exact ⟨φ, ⟨x', hx'⟩, rfl, hφ, hv⟩
  choose φ x' hx' hrel hvan using rep
  have rcoc (x : F.homology) : coboundary ℚ (j + 1) (ratExtend (j + 1) (φ x).1) = 0 := by
    refine LinearMap.ext fun c => ?_
    change ratExtend (j + 1) (φ x).1 (Chains.boundary ℚ (j + 1) c) = 0
    obtain ⟨q, hq, c₀, hc₀⟩ := exists_intCast_eq_smul (j + 2) c
    refine eq_zero_of_intCast (j + 2) (ratExtend (j + 1) (φ x).1 ∘ₗ Chains.boundary ℚ (j + 1))
      c q hq c₀ hc₀ ?_
    change ratExtend (j + 1) (φ x).1 (Chains.boundary ℚ (j + 1) (intCast ℚ (j + 2) c₀)) = 0
    rw [← intCast_boundary, ratExtend_intCast]
    have z0 : (φ x).1 (Chains.boundary ℤ (j + 1) c₀) = 0 :=
      LinearMap.congr_fun (LinearMap.mem_ker.1 (φ x).2.2) c₀
    rw [z0, Int.cast_zero]
  have ext (x : F.homology) := exists_extension_cocycle ι D j hD hι
    (ratExtend (j + 1) (φ x).1) (rcoc x)
  choose a acoc aD aV using ext
  have castCycle (c : Chains ℤ F.total (j + 1)) (hc : c ∈ (singularComplex ℤ F.total).cycles (j + 1)) :
      Chains.boundary ℚ j (intCast ℚ (j + 1) c) = 0 := by
    have h₀ : Chains.boundary ℤ j c = 0 := ((singularComplex ℤ F.total).mem_cycles_succ j c).1 hc
    rw [← intCast_boundary, h₀, map_zero]
  have aval (x : F.homology) (c : Chains ℤ F.total (j + 1))
      (hc : c ∈ (singularComplex ℤ F.total).cycles (j + 1)) :
      a x (push ℚ ι (j + 1) (intCast ℚ (j + 1) c)) =
        (F.form x ((singularComplex ℤ F.total).cycleClass c hc) : ℚ) := by
    rw [aV x _ (castCycle c hc), ratExtend_intCast]
    have e₁ := F.form_of_related hk h (hrel x) ⟨c, hc⟩
    rw [hx' x] at e₁
    exact congrArg _ e₁.symm
  have Bsphere (i : ℕ) (hi : 0 < i) (hij : i < j + 1) : Subsingleton (Homology ℚ (range F.boundaryMap) i) := by
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    obtain ⟨p, hp⟩ : ∃ p, m + 1 = p + 1 := ⟨m, rfl⟩
    have hs := Novikov.Serre.subsingleton_homology_sphere ℚ m i (by omega)
    have eS : S.space ≃ₜ (range F.boundaryMap) := F.boundary.isSmoothEmbedding.isEmbedding.toHomeomorph
    obtain ⟨g⟩ := S.homotopyEquivSphere
    have hS : Subsingleton (Homology ℚ S.space (i + 1)) := subsingleton_homology_of_retraction g.toFun g.invFun g.left_inv (i + 1) hs
    refine subsingleton_homology_of_retraction (eS.symm : C(range F.boundaryMap, S.space))
      (eS : C(S.space, range F.boundaryMap)) ?_ (i + 1) hS
    rw [show (eS : C(S.space, range F.boundaryMap)).comp
      (eS.symm : C(range F.boundaryMap, S.space)) = ContinuousMap.id _ from
        ContinuousMap.ext eS.apply_symm_apply]
  have key (x y : F.homology) :
      a x (capAt ℚ (j + 1) (j + 1) (m + 2) h (a y) Z) = (F.form x y : ℚ) := by
    have hw0 : capAt ℚ (j + 1) (j + 1) (m + 2) h (a y) w = 0 :=
      capAt_eq_zero D _ _ _ h (a y) (aD y) w wD
    set b : Cochain ℚ F.total (j + 1) := a y ∘ₗ push ℚ ι (j + 1) with hb
    set r : Cochain ℚ F.total (j + 1) := ratExtend (j + 1) (φ y).1 with hr
    obtain ⟨η, hη⟩ := exists_eq_coboundary_of_cycles j (b - r) fun c hc => by
      change a y (push ℚ ι (j + 1) c) - r c = 0
      rw [aV y c hc, sub_self]
    have bB (c : Chains ℚ F.total (j + 1)) (hc : c ∈ supportedIn ℚ (range F.boundaryMap) (j + 1)) : b c = 0 :=
      aD y _ (push_supportedIn ℚ ι hBD (j + 1) hc)
    have rB (c : Chains ℚ F.total (j + 1)) (hc : c ∈ supportedIn ℚ (range F.boundaryMap) (j + 1)) : r c = 0 := by
      rw [← range_push_inclusion] at hc
      obtain ⟨c', rfl⟩ := hc
      obtain ⟨q, hq, c₀, hc₀⟩ := exists_intCast_eq_smul (j + 1) c'
      refine eq_zero_of_intCast (j + 1) (r ∘ₗ push ℚ (Chains.inclusion (range F.boundaryMap)) (j + 1)) c' q hq c₀ hc₀ ?_
      change r (push ℚ (Chains.inclusion (range F.boundaryMap)) (j + 1) (intCast ℚ (j + 1) c₀)) = 0
      rw [← intCast_push, hr, ratExtend_intCast, hvan y _ (push_inclusion_mem ℤ (range F.boundaryMap) c₀),
        Int.cast_zero]
    obtain ⟨i, hi⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    obtain ⟨η', hη', η'B⟩ : ∃ η' : Cochain ℚ F.total j, coboundary ℚ j η' = b - r ∧
        ∀ c ∈ supportedIn ℚ (range F.boundaryMap) j, η' c = 0 := by
      subst hi
      have h0 : Module.Projective ℚ (Homology ℚ (range F.boundaryMap) 0) := Module.Projective.of_free
      obtain ⟨θ, hθ⟩ := exists_cochain_eq_coboundary_on (range F.boundaryMap) i h0
        (fun i' hi' hlt => Bsphere i' hi' (by omega)) η fun c hc => by
          have e₁ : η (Chains.boundary ℚ (i + 1) c) = (b - r) c := LinearMap.congr_fun hη c
          rw [e₁, LinearMap.sub_apply, bB c hc, rB c hc, sub_zero]
      refine ⟨η - coboundary ℚ i θ, ?_, fun c hc => ?_⟩
      · rw [map_sub, coboundary_sq, sub_zero, hη]
      · change η c - coboundary ℚ i θ c = 0
        rw [hθ c hc, sub_self]
    have cap_b : capAt ℚ (j + 1) (j + 1) (m + 2) h b z =
        capAt ℚ (j + 1) (j + 1) (m + 2) h r z +
          capAt ℚ (j + 1) (j + 1) (m + 2) h (coboundary ℚ j η') z := by
      have add (u v : Cochain ℚ F.total (j + 1)) :
          capAt ℚ (j + 1) (j + 1) (m + 2) h (u + v) z =
            capAt ℚ (j + 1) (j + 1) (m + 2) h u z +
              capAt ℚ (j + 1) (j + 1) (m + 2) h v z := by
        refine LinearMap.congr_fun (show capAt ℚ (j + 1) (j + 1) (m + 2) h (u + v) =
          capAt ℚ (j + 1) (j + 1) (m + 2) h u + capAt ℚ (j + 1) (j + 1) (m + 2) h v from
            Chains.hom_ext fun σ => ?_) z
        simp only [capAt, linearExtend_generator, LinearMap.add_apply, add_smul]
      rw [← add, hη', add_sub_cancel]
    have leib := boundary_capAt (j + 1) j (m + 1) (by omega) η' z
    have vanish : capAt ℚ (j + 1) j (m + 1) (by omega) η' (Chains.boundary ℚ (m + 1) z) = 0 :=
      capAt_eq_zero (range F.boundaryMap) _ _ _ _ η' η'B _ hzB
    rw [vanish, zero_add] at leib
    have killB (c : Chains ℚ F.total (j + 2)) :
        a x (push ℚ ι (j + 1) (Chains.boundary ℚ (j + 1) c)) = 0 := by
      rw [push_boundary]
      exact LinearMap.congr_fun (acoc x) (push ℚ ι (j + 2) c)
    have exact0 : a x (push ℚ ι (j + 1)
        (capAt ℚ (j + 1) (j + 1) (m + 2) h (coboundary ℚ j η') z)) = 0 := by
      have e₁ := congrArg (fun c => a x (push ℚ ι (j + 1) c)) leib
      change a x (push ℚ ι (j + 1) (Chains.boundary ℚ (j + 1) _)) =
        a x (push ℚ ι (j + 1) ((-1 : ℚ) ^ (j + 1 + 1) •
          capAt ℚ (j + 1) (j + 1) (m + 2) h (coboundary ℚ j η') z)) at e₁
      rw [killB, map_smul, map_smul, smul_eq_mul, eq_comm] at e₁
      exact (mul_eq_zero.1 e₁).resolve_left (pow_ne_zero _ (by norm_num))
    have main : a x (push ℚ ι (j + 1) (capAt ℚ (j + 1) (j + 1) (m + 2) h r z)) =
        (F.form x y : ℚ) := by
      set c₁ := capAt ℤ (j + 1) (j + 1) (m + 2) h (φ y).1 F.chain with hc₁
      have e₁ : capAt ℚ (j + 1) (j + 1) (m + 2) h r z = intCast ℚ (j + 1) c₁ :=
        capAt_intCast _ _ _ _ _ _
      obtain ⟨hy, hcap, hcl⟩ := hrel y
      have hcc : intCast ℤ (m + 2) F.chain = F.chain := Finsupp.ext fun _ => rfl
      rw [hcc] at hcap
      have hcl' : (Relative.complex ℤ (range F.boundaryMap)).cycleClass _ hy =
          (Relative.complex ℤ (range F.boundaryMap)).cycleClass _ hcap :=
        hcl.trans (by
          refine congrArg (Relative.complex ℤ (range F.boundaryMap) |>.quotientMap (j + 1)) (Subtype.ext ?_)
          exact congrArg (fun c => (supportedComplex ℤ (range F.boundaryMap)).projection.f (j + 1)
            (capAt ℤ (j + 1) (j + 1) (m + 2) h (φ y).1 c)) hcc)
      obtain ⟨u, hu⟩ := exists_boundary_of_relative_cycleClass_eq (range F.boundaryMap) j _ _ hy hcap hcl'
      have h₂ := aD x _ (push_supportedIn ℚ ι hBD (j + 1) (intCast_supported ℚ hu))
      simp only [map_sub, intCast_boundary] at h₂
      rw [killB, sub_zero] at h₂
      erw [map_sub, map_sub, map_sub, sub_eq_zero] at h₂
      rw [e₁, hc₁, ← h₂, aval x _ (x' y).2, hx' y]
    have hZc : capAt ℚ (j + 1) (j + 1) (m + 2) h (a y) Z =
        push ℚ ι (j + 1) (capAt ℚ (j + 1) (j + 1) (m + 2) h b z) := by
      rw [hZ, map_sub, hw0, sub_zero, capAt_push]
    rw [hZc, cap_b, map_add, map_add, exact0, add_zero, main]
  let α (x : F.homology) := cochainClass N.space (j + 1) (a x) (acoc x)
  have cup (x y : F.homology) :
      rationalCupProduct N.space (j + 1) (j + 1) (m + 1 + 1) hh (α x) (α y)
        (homClass N.space (m + 1) ⟨Z, LinearMap.mem_ker.2 Zcyc⟩) = (F.form x y : ℚ) :=
    (cup_cochainClass_homClass N.space (j + 1) (j + 1) (m + 1) hh (a x) (acoc x) (a y)
      (acoc y) ⟨Z, LinearMap.mem_ker.2 Zcyc⟩).trans (key x y)
  have : Nonempty N.space := PathConnectedSpace.nonempty
  obtain ⟨p⟩ := this
  have hmul := manifoldFundamentalClass_multiple_local N p (finrank_rationalHomology_top N)
    (homClass N.space (m + 1) ⟨Z, LinearMap.mem_ker.2 Zcyc⟩)
  set t := rationalizedFundamentalLocalEquiv N p (rationalLocalize N.space p (m + 1 + 1)
    (homClass N.space (m + 1) ⟨Z, LinearMap.mem_ker.2 Zcyc⟩)) with ht
  refine ⟨t, α, fun x y => ?_, fun x c hc w₀ hw₀ => ?_⟩
  · rw [← cup x y, hmul, map_smul, smul_eq_mul]
    rfl
  · exact (cochainClass_homClass N.space j (a x) (acoc x) w₀).trans
      ((congrArg (a x) hw₀).trans (aval x c hc))

theorem exists_signature_form_eq (l : ℕ) (N : ClosedOrientedManifold.{0} (4 * l))
    (hk : 3 ≤ k) (h : k + k = n + 1) (hl : k = 2 * l) (ι : C(F.total, N.space))
    (D : Set N.space) (hD : ∀ i, 0 < i → Subsingleton (Homology ℚ D i))
    (hbd : ∀ x, ι (F.boundaryMap x) ∈ D) (hι : Bijective (Homology.map ℚ ι k))
    [PathConnectedSpace N.space] :
    letI := F.finite_homology
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ signature F.form = ε * ordinarySignature N := by
  have := F.finite_homology
  have := F.free_homology hk h
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hh : (j + 1) + (j + 1) = 4 * l := by omega
  obtain ⟨t, α, pair, value⟩ := exists_cochain_value F N (by omega) hk h hh ι D hD hbd hι
  have := N.rationalCohomology_finiteDimensional (j + 1)
  set C := rationalIntersectionForm N (j + 1) hh with hC
  have Cnd : C.Nondegenerate := rationalIntersectionForm_nondegenerate N (j + 1) hh
  have even : Even (j + 1) := ⟨l, by omega⟩
  have Cs : C.IsSymm := ⟨fun a b => by
    change rationalCupProduct N.space (j + 1) (j + 1) (4 * l) hh a b N.rationalFundamentalClass =
      rationalCupProduct N.space (j + 1) (j + 1) (4 * l) hh b a N.rationalFundamentalClass
    rw [rationalCupProduct_gradedComm, (even.mul_right _).neg_one_pow, one_smul]⟩
  have onto (β : rationalCohomology N.space (j + 1)) :
      ∃ q : ℕ, 0 < q ∧ ∃ x, ∀ (y : F.homology) (c : Chains ℤ F.total (j + 1))
        (hc : c ∈ (singularComplex ℤ F.total).cycles (j + 1))
        (w : LinearMap.ker (Chains.boundary ℚ (X := N.space) j))
        (_ : w.1 = push ℚ ι (j + 1) (intCast ℚ (j + 1) c))
        (_ : (singularComplex ℤ F.total).cycleClass c hc = y),
        α x (homClass N.space j w) = q * β (homClass N.space j w) := by
    classical
    have cyc (c : (singularComplex ℤ F.total).cycles (j + 1)) :
        push ℚ ι (j + 1) (intCast ℚ (j + 1) c.1) ∈
          LinearMap.ker (Chains.boundary ℚ (X := N.space) j) := by
      refine LinearMap.mem_ker.2 ?_
      have h₀ : Chains.boundary ℤ j c.1 = 0 :=
        ((singularComplex ℤ F.total).mem_cycles_succ j c.1).1 c.2
      rw [← push_boundary]
      erw [← intCast_boundary]
      rw [h₀, map_zero, map_zero]
    let g₀ : (singularComplex ℤ F.total).cycles (j + 1) →+ ℚ :=
      { toFun := fun c => β (homClass N.space j ⟨_, cyc c⟩)
        map_zero' := by
          have z : (⟨_, cyc 0⟩ : LinearMap.ker (Chains.boundary ℚ (X := N.space) j)) = 0 :=
            Subtype.ext (by
              change push ℚ ι (j + 1) (intCast ℚ (j + 1) (0 : Chains ℤ F.total (j + 1))) = 0
              rw [map_zero, map_zero])
          rw [z, map_zero, map_zero]
        map_add' := fun c c' => by
          have e : (⟨_, cyc (c + c')⟩ : LinearMap.ker (Chains.boundary ℚ (X := N.space) j)) =
              ⟨_, cyc c⟩ + ⟨_, cyc c'⟩ :=
            Subtype.ext (by
              change push ℚ ι (j + 1) (intCast ℚ (j + 1) (c.1 + c'.1)) =
                push ℚ ι (j + 1) (intCast ℚ (j + 1) c.1) +
                  push ℚ ι (j + 1) (intCast ℚ (j + 1) c'.1)
              erw [map_add, map_add])
          rw [e, map_add, map_add] }
    have gb : (singularComplex ℤ F.total).boundariesInCycles (j + 1) ≤
        LinearMap.ker g₀.toIntLinearMap := by
      rintro c ⟨d, hd⟩
      refine LinearMap.mem_ker.2 ?_
      change β (homClass N.space j ⟨_, cyc c⟩) = 0
      change Chains.boundary ℤ (j + 1) d = c.1 at hd
      have z : homClass N.space j ⟨_, cyc c⟩ = 0 := by
        refine (congrArg (freeSingularHomologyIso N.space (j + 1)).hom ?_).trans (map_zero _)
        refine (chainClass_zero_iff_boundary _ (j + 1) _).2
          ⟨chainEquiv N.space (j + 2) (push ℚ ι (j + 2) (intCast ℚ (j + 2) d)), ?_⟩
        rw [freeSimplicialComplex_d (TopCat.toSSet.obj N.space) (j + 1)]
        refine (chainEquiv_boundary N.space (j + 1) _).symm.trans ?_
        refine congrArg (chainEquiv N.space (j + 1)) ?_
        rw [← push_boundary]
        erw [← intCast_boundary]
        rw [hd]
        rfl
      rw [z, map_zero]
    let g : F.homology →ₗ[ℤ] ℚ :=
      ((singularComplex ℤ F.total).boundariesInCycles (j + 1)).liftQ g₀.toIntLinearMap gb
    let b := Module.finBasis ℤ F.homology
    set q := ∏ i, (g (b i)).den with hq
    have qpos : 0 < q := Finset.prod_pos fun i _ => (g (b i)).den_pos
    have int (i) : ∃ z : ℤ, (z : ℚ) = q * g (b i) := by
      obtain ⟨d, hd⟩ := Finset.dvd_prod_of_mem (fun i => (g (b i)).den) (Finset.mem_univ i)
      refine ⟨d * (g (b i)).num, ?_⟩
      rw [hq, hd, Int.cast_mul, Int.cast_natCast, Nat.cast_mul, mul_comm ((g (b i)).den : ℚ),
        mul_assoc, mul_comm ((g (b i)).den : ℚ), Rat.mul_den_eq_num]
    choose lam hlam using int
    let L : F.homology →ₗ[ℤ] ℤ := b.constr ℤ lam
    have hL (y : F.homology) : (L y : ℚ) = q * g y := by
      have e : (Int.castAddHom ℚ).toIntLinearMap ∘ₗ L = (q : ℤ) • g := by
        refine b.ext fun i => ?_
        change (L (b i) : ℚ) = (q : ℤ) • g (b i)
        rw [b.constr_basis, hlam, zsmul_eq_mul, Int.cast_natCast]
      have := LinearMap.congr_fun e y
      change (L y : ℚ) = (q : ℤ) • g y at this
      rwa [zsmul_eq_mul, Int.cast_natCast] at this
    obtain ⟨x, hx⟩ := (F.bijective_form hk h).2 L
    refine ⟨q, qpos, x, fun y c hc w hw hy => ?_⟩
    have v := value x c hc w hw
    have e₁ : homClass N.space j w = homClass N.space j ⟨_, cyc ⟨c, hc⟩⟩ :=
      congrArg _ (Subtype.ext hw)
    change α x (homClass N.space j w) =
      (F.form x ((singularComplex ℤ F.total).cycleClass c hc) : ℚ) at v
    rw [v, hx, hL, e₁]
    rfl
  have rational (u : rationalHomology N.space (j + 1)) :
      ∃ s : ℕ, 0 < s ∧ ∃ (c₀ : Chains ℤ F.total (j + 1))
        (_ : c₀ ∈ (singularComplex ℤ F.total).cycles (j + 1))
        (w₀ : LinearMap.ker (Chains.boundary ℚ (X := N.space) j)),
        w₀.1 = push ℚ ι (j + 1) (intCast ℚ (j + 1) c₀) ∧ homClass N.space j w₀ = s • u := by
    obtain ⟨w, rfl⟩ := surjective_homClass N.space j u
    have wc : w.1 ∈ (singularComplex ℚ N.space).cycles (j + 1) :=
      ((singularComplex ℚ N.space).mem_cycles_succ j w.1).2 (LinearMap.mem_ker.1 w.2)
    obtain ⟨v, hv⟩ := hι.2 ((singularComplex ℚ N.space).cycleClass w.1 wc)
    obtain ⟨c, hc, hv'⟩ := (singularComplex ℚ F.total).exists_representative (j + 1) v
    obtain ⟨s, hs, c₀, hc₀⟩ := exists_intCast_eq_smul (j + 1) c
    have hcb : Chains.boundary ℚ j c = 0 :=
      ((singularComplex ℚ F.total).mem_cycles_succ j c).1 hc
    have hc₀c : c₀ ∈ (singularComplex ℤ F.total).cycles (j + 1) := by
      refine ((singularComplex ℤ F.total).mem_cycles_succ j c₀).2 ?_
      have z : intCast ℚ j (Chains.boundary ℤ j c₀) = 0 := by
        rw [intCast_boundary, hc₀]
        erw [map_nsmul]
        rw [hcb, smul_zero]
      refine Finsupp.ext fun σ => ?_
      have := DFunLike.congr_fun z σ
      change ((Chains.boundary ℤ j c₀ σ : ℤ) : ℚ) = 0 at this
      exact_mod_cast this
    have pc₀ : push ℚ ι (j + 1) (intCast ℚ (j + 1) c₀) ∈
        LinearMap.ker (Chains.boundary ℚ (X := N.space) j) := by
      refine LinearMap.mem_ker.2 ?_
      rw [← push_boundary, hc₀]
      erw [map_nsmul]
      rw [hcb, smul_zero, map_zero]
    refine ⟨s, hs, c₀, hc₀c, ⟨_, pc₀⟩, rfl, ?_⟩
    have pc : push ℚ ι (j + 1) c ∈ (singularComplex ℚ N.space).cycles (j + 1) :=
      (inducedMap ℚ ι).maps_cycles hc
    have cls : (singularComplex ℚ N.space).cycleClass _ pc =
        (singularComplex ℚ N.space).cycleClass w.1 wc := by
      rw [← hv, ← hv']
      rfl
    obtain ⟨d, hd⟩ := ((singularComplex ℚ N.space).cycleClass_eq_iff pc wc).1 cls
    have z : homClass N.space j (⟨_, pc₀⟩ - s • w) = 0 := by
      refine (congrArg (freeSingularHomologyIso N.space (j + 1)).hom ?_).trans (map_zero _)
      refine (chainClass_zero_iff_boundary _ (j + 1) _).2
        ⟨chainEquiv N.space (j + 2) (s • d), ?_⟩
      rw [freeSimplicialComplex_d (TopCat.toSSet.obj N.space) (j + 1)]
      refine (chainEquiv_boundary N.space (j + 1) _).symm.trans ?_
      refine congrArg (chainEquiv N.space (j + 1)) ?_
      change Chains.boundary ℚ (j + 1) (s • d) =
        push ℚ ι (j + 1) (intCast ℚ (j + 1) c₀) - s • w.1
      change Chains.boundary ℚ (j + 1) d = push ℚ ι (j + 1) c - w.1 at hd
      erw [map_nsmul]
      rw [hd, smul_sub, hc₀]
      erw [map_nsmul]
    rw [map_sub, sub_eq_zero, map_nsmul] at z
    exact z
  have spanning (β : rationalCohomology N.space (j + 1)) :
      ∃ q : ℕ, 0 < q ∧ ∃ x, α x = q • β := by
    obtain ⟨q, hq, x, hx⟩ := onto β
    refine ⟨q, hq, x, LinearMap.ext fun u => ?_⟩
    obtain ⟨s, hs, c₀, hc₀c, w₀, hw₀, e⟩ := rational u
    have e₁ := hx _ c₀ hc₀c w₀ hw₀ rfl
    rw [e, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul, mul_left_comm] at e₁
    rw [LinearMap.smul_apply, nsmul_eq_mul]
    exact mul_left_cancel₀ (Nat.cast_ne_zero.2 hs.ne') e₁
  have α0 : α 0 = 0 := by
    refine LinearMap.ext fun u => ?_
    obtain ⟨s, hs, c₀, hc₀c, w₀, hw₀, e⟩ := rational u
    have e₁ := value 0 c₀ hc₀c w₀ hw₀
    rw [e, map_nsmul, nsmul_eq_mul, map_zero, LinearMap.zero_apply, Int.cast_zero] at e₁
    exact (mul_eq_zero.1 e₁).resolve_left (Nat.cast_ne_zero.2 hs.ne')
  have Bnd (x : F.homology) (hx : ∀ y, F.form x y = 0) : x = 0 :=
    (F.bijective_form hk h).1 (LinearMap.ext fun y => by rw [hx, map_zero, LinearMap.zero_apply])
  obtain ⟨s, hs, pair'⟩ : ∃ s : ℚ, s ≠ 0 ∧ ∀ x y, s * C (α x) (α y) = (F.form x y : ℚ) := by
    by_cases ht : t = 0
    · have zero (x : F.homology) : x = 0 := Bnd x fun y => by
        have e := pair x y
        rw [ht, zero_mul, eq_comm, Int.cast_eq_zero] at e
        exact e
      refine ⟨1, one_ne_zero, fun x y => ?_⟩
      rw [zero x, α0, map_zero, LinearMap.zero_apply, mul_zero, map_zero, LinearMap.zero_apply,
        Int.cast_zero]
    · exact ⟨t, ht, pair⟩
  have addα (x y : F.homology) : α (x + y) = α x + α y := by
    refine sub_eq_zero.1 (Cnd.1 _ fun β => ?_)
    obtain ⟨q, hq, z, hz⟩ := spanning β
    have e : s * C (α (x + y) - (α x + α y)) (α z) = 0 := by
      rw [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, mul_sub, mul_add,
        pair', pair', pair', map_add, LinearMap.add_apply, Int.cast_add, sub_self]
    have e' := (mul_eq_zero.1 e).resolve_left hs
    rw [hz, map_nsmul, nsmul_eq_mul] at e'
    exact (mul_eq_zero.1 e').resolve_left (Nat.cast_ne_zero.2 hq.ne')
  let f : F.homology →+ rationalCohomology N.space (j + 1) := AddMonoidHom.mk' α addα
  have sCnd : (s • C).Nondegenerate := by
    refine ⟨fun x hx => Cnd.1 x fun y => ?_, fun y hy => Cnd.2 y fun x => ?_⟩
    · exact (mul_eq_zero.1 (hx y : s * C x y = 0)).resolve_left hs
    · exact (mul_eq_zero.1 (hy x : s * C x y = 0)).resolve_left hs
  have sCs : (s • C).IsSymm := ⟨fun a b => congrArg (s * ·) (Cs.eq a b)⟩
  have finj : Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun x hx => Bnd x fun y => ?_
    have e := pair' x y
    change α x = 0 at hx
    rw [hx, map_zero, LinearMap.zero_apply, mul_zero, eq_comm, Int.cast_eq_zero] at e
    exact e
  have rank : finrank ℚ (rationalCohomology N.space (j + 1)) = finrank ℤ F.homology := by
    let b := Module.finBasis ℤ F.homology
    have li : LinearIndependent ℤ (f ∘ b) :=
      b.linearIndependent.map' f.toIntLinearMap (LinearMap.ker_eq_bot.2 finj)
    have liQ : LinearIndependent ℚ (f ∘ b) := (LinearIndependent.iff_fractionRing ℤ ℚ).1 li
    have top : ⊤ ≤ Submodule.span ℚ (Set.range (f ∘ b)) := by
      rintro β -
      obtain ⟨q, hq, x, hx⟩ := spanning β
      have hm : f x ∈ Submodule.span ℚ (Set.range (f ∘ b)) := by
        have e := congrArg f (b.sum_repr x)
        rw [map_sum] at e
        rw [← e]
        refine sum_mem fun i _ => ?_
        rw [map_zsmul, ← Int.cast_smul_eq_zsmul ℚ]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      have hβ : β = (q : ℚ)⁻¹ • f x := by
        change β = (q : ℚ)⁻¹ • α x
        rw [hx, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ (Nat.cast_ne_zero.2 hq.ne')]
      rw [hβ]
      exact Submodule.smul_mem _ _ hm
    rw [finrank_eq_card_basis (Basis.mk liQ top), Fintype.card_fin]
  have main := signature_eq_rationalBilinSignature F.form (s • C) sCnd sCs f pair' rank spanning
  rw [rationalBilinSignature_smul C Cnd Cs s sCnd sCs] at main
  refine ⟨realSignInteger (s : ℝ), ?_, ?_⟩
  · rcases lt_or_gt_of_ne hs with hn | hp
    · have hr : (s : ℝ) < 0 := by exact_mod_cast hn
      exact Or.inr (by simp only [realSignInteger, not_lt.2 hr.le, hr, ite_true, ite_false])
    · have hr : (0 : ℝ) < s := by exact_mod_cast hp
      exact Or.inl (by simp only [realSignInteger, hr, ite_true])
  · have value (m : ℕ) (hm : m + m = 4 * l)
        [FiniteDimensional ℚ (rationalCohomology N.space m)]
        (nd : (rationalIntersectionForm N m hm).Nondegenerate)
        (sym : (rationalIntersectionForm N m hm).IsSymm) :
        rationalBilinSignature (rationalIntersectionForm N m hm) nd sym = ordinarySignature N := by
      obtain rfl : m = 2 * l := by omega
      rfl
    exact main.trans (congrArg _ (value (j + 1) hh Cnd Cs))

end Filling

end Novikov.HomotopySphere.EvenSurgery.Closing
