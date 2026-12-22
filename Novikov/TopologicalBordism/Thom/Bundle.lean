module

public import Novikov.TopologicalBordism.Thom.Trivial
public import Novikov.RelativeCapHomologyClass
public import Novikov.ChainClassNaturality

@[expose] public section

noncomputable section

open CategoryTheory Opposite HomologicalComplex Set Topology Convexity
open scoped Simplicial Classical

namespace Novikov

variable {X B : TopCat.{0}}

theorem relativePairDegreeMap_inside {Y : TopCat.{0}} (g : Y ⟶ X) (hg : IsEmbedding g)
    (A₀ : Set Y) (A : Set X) (hA : ∀ y, g y ∈ A ↔ y ∈ A₀) (n : ℕ) :
    Function.Injective (relativePairDegreeMap g A₀ A n) ∧
      LinearMap.range (relativePairDegreeMap g A₀ A n) = (relativeInside A (range g)).degree n := by
  have hm : MapsTo g A₀ A := fun y hy => (hA y).mpr hy
  have hsimp : Function.Injective ((TopCat.toSSet.map g).app (op ⦋n⦌)) := by
    intro a b h
    apply (Y.toSSetObjEquiv (op ⦋n⦌)).injective
    ext t : 1
    exact hg.injective (ContinuousMap.congr_fun (congrArg (X.toSSetObjEquiv (op ⦋n⦌)) h) t)
  have hins (s : (TopCat.toSSet.obj Y) _⦋n⦌) :
      (TopCat.toSSet.map g).app (op ⦋n⦌) s ∈ singularInside A n ↔ s ∈ singularInside A₀ n := by
    constructor
    · rintro h _ ⟨t, rfl⟩
      exact (hA _).mp (h ⟨t, rfl⟩)
    · rintro h _ ⟨t, rfl⟩
      exact (hA _).mpr (h ⟨t, rfl⟩)
  have hcoe (c : relativeSingularDegree A₀ n) :
      (relativePairDegreeMap g A₀ A n c).1 = freeSimplicialMap (TopCat.toSSet.map g) n c.1 := by
    have h : freeSimplicialMap (TopCat.toSSet.map g) n c.1 ∈ relativeSingularDegree A n := by
      refine (Finsupp.mem_supported ℚ _).mpr fun s hs h => ?_
      obtain ⟨t, ht, rfl⟩ := freeSimplicialMap_support _ _ _ _ hs
      exact (Finsupp.mem_supported ℚ _).mp c.2 ht ((hins t).mp h)
    exact congrArg Subtype.val (basisProjection_retract (singularInside A n) ⟨_, h⟩)
  refine ⟨fun c d h => ?_, le_antisymm ?_ fun z hz => ?_⟩
  · apply Subtype.ext
    have h' := congrArg Subtype.val h
    rw [hcoe, hcoe, freeSimplicialMap_eq_mapDomain, freeSimplicialMap_eq_mapDomain] at h'
    exact Finsupp.mapDomain_injective hsimp h'
  · rintro _ ⟨c, rfl⟩
    change (relativePairDegreeMap g A₀ A n c).1 ∈ Finsupp.supported ℚ ℚ (singularInside (range g) n)
    rw [hcoe]
    refine (Finsupp.mem_supported ℚ _).mpr fun s hs => ?_
    obtain ⟨t, -, rfl⟩ := freeSimplicialMap_support _ _ _ _ hs
    rintro _ ⟨v, rfl⟩
    exact mem_range_self _
  · have hz' : z.1 ∈ Finsupp.supported ℚ ℚ (singularInside (range g) n) := hz
    have hlift : Finsupp.supported ℚ ℚ (singularInside (range g) n) ≤
        LinearMap.range (freeSimplicialMap (TopCat.toSSet.map g) n) := by
      rw [Finsupp.supported_eq_span_single]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨s, hs, rfl⟩
      let f := X.toSSetObjEquiv (op ⦋n⦌) s
      let e := hg.toHomeomorph
      let t : C(SimplexWeight ⦋n⦌, Y) := ⟨fun x => e.symm ⟨f x, hs ⟨x, rfl⟩⟩,
        e.symm.continuous.comp (f.continuous.subtype_mk _)⟩
      refine ⟨Finsupp.single ((Y.toSSetObjEquiv (op ⦋n⦌)).symm t) 1, ?_⟩
      rw [freeSimplicialMap_single]
      refine congrArg (fun u => Finsupp.single u (1 : ℚ)) ?_
      apply (X.toSSetObjEquiv (op ⦋n⦌)).injective
      ext x : 1
      exact congrArg Subtype.val (e.apply_symm_apply ⟨f x, hs ⟨x, rfl⟩⟩)
    obtain ⟨d, hd⟩ := hlift hz'
    refine ⟨relativeSingularProject A₀ n d, ?_⟩
    rw [relativePairDegreeMap_project g A₀ A hm, hd]
    exact basisProjection_retract (singularInside A n) z

theorem exists_dual_vanishing {M N : Type} [AddCommGroup M] [Module ℚ M] [AddCommGroup N]
    [Module ℚ N] (d : N →ₗ[ℚ] M) (Z : Submodule ℚ M) (R : Submodule ℚ N) (φ : Module.Dual ℚ M)
    (h : ∀ z ∈ Z, ∀ w ∈ R, z + d w = 0 → φ z = 0) :
    ∃ ψ : Module.Dual ℚ M, (∀ c ∈ R, ψ (d c) = 0) ∧ ∀ z ∈ Z, ψ z = φ z := by
  obtain ⟨ψ, key⟩ := exists_dual_comp_eq (Z.subtype.coprod (d.comp R.subtype))
    ((φ.comp Z.subtype).comp (LinearMap.fst ℚ Z R))
    fun p hp => h p.1 p.1.2 p.2 p.2.2 hp
  refine ⟨ψ, fun c hc => ?_, fun z hz => ?_⟩
  · have h₁ := key (0, ⟨c, hc⟩)
    change ψ (0 + d c) = φ 0 at h₁
    rwa [zero_add, map_zero] at h₁
  · have h₁ := key (⟨z, hz⟩, 0)
    change ψ (z + d 0) = φ z at h₁
    rwa [map_zero, add_zero] at h₁

theorem exists_dual_glued {M : Type} [AddCommGroup M] [Module ℚ M] (P Q : Submodule ℚ M)
    (f g : Module.Dual ℚ M) (h : ∀ x ∈ P, x ∈ Q → f x = g x) :
    ∃ φ : Module.Dual ℚ M, (∀ x ∈ P, φ x = f x) ∧ ∀ x ∈ Q, φ x = g x := by
  obtain ⟨φ, key⟩ := exists_dual_comp_eq (P.subtype.coprod Q.subtype)
    ((f.comp P.subtype).coprod (g.comp Q.subtype)) fun p hp => by
    have hp' : (p.1 : M) + p.2 = 0 := hp
    have e : (p.1 : M) = -p.2 := eq_neg_of_add_eq_zero_left hp'
    change f p.1 + g p.2 = 0
    rw [h p.1 p.1.2 (e ▸ neg_mem p.2.2), e, map_neg, neg_add_cancel]
  refine ⟨φ, fun x hx => ?_, fun x hx => ?_⟩
  · have h₁ := key (⟨x, hx⟩, 0)
    change φ (x + 0) = f x + g 0 at h₁
    rwa [add_zero, map_zero, add_zero] at h₁
  · have h₁ := key (0, ⟨x, hx⟩)
    change φ (0 + x) = f 0 + g x at h₁
    rwa [zero_add, map_zero, zero_add] at h₁

theorem exists_cocycle_of_smallChains (A : Set X) (k : ℕ)
    {P R : ChainSubmodule (relativeSingularComplex A)} (h : SmallChains P R)
    (φ : Module.Dual ℚ (relativeSingularDegree A k))
    (hφ : ∀ c ∈ P.degree (k + 1), φ (relativeSingularBoundary A k c) = 0) :
    ∃ ψ : Module.Dual ℚ (relativeSingularDegree A k),
      (∀ c ∈ R.degree (k + 1), ψ (relativeSingularBoundary A k c) = 0) ∧
      ∀ z ∈ P.degree k, chainD (relativeSingularComplex A) k (k - 1) z = 0 → ψ z = φ z := by
  have hd (w : (relativeSingularComplex A).X (k + 1)) :
      chainD (relativeSingularComplex A) (k + 1) k w = relativeSingularBoundary A k w :=
    relativeSingularComplex_chainD A k w
  obtain ⟨ψ, h₁, h₂⟩ := exists_dual_vanishing (M := relativeSingularDegree A k)
    (N := relativeSingularDegree A (k + 1)) (relativeSingularBoundary A k)
    ((show Submodule ℚ (relativeSingularDegree A k) from P.degree k) ⊓
      (show Submodule ℚ (relativeSingularDegree A k) from
        LinearMap.ker (chainD (relativeSingularComplex A) k (k - 1))))
    (R.degree (k + 1)) φ fun z hz w hw hzw => by
      have hb : ∃ u ∈ R.degree (k + 1), chainD (relativeSingularComplex A) (k + 1) k u = z := by
        refine ⟨-(show (relativeSingularComplex A).X (k + 1) from w), neg_mem hw, ?_⟩
        refine (hd _).trans ?_
        change relativeSingularBoundary A k (-w) = z
        rw [map_neg, eq_neg_of_add_eq_zero_left hzw]
      obtain ⟨u, hu, hdu⟩ := h.reflect k z hz.1 hb
      have e : relativeSingularBoundary A k u = z := (hd u).symm.trans hdu
      exact (congrArg φ e).symm.trans (hφ u hu)
  exact ⟨ψ, h₁, fun z hz hzc => h₂ z ⟨hz, hzc⟩⟩

variable (π : X ⟶ B) (A : Set X) (k : ℕ) (ι : B → (euclideanSpace k ⟶ X))

def thomBaseClass : (thomFiberPairComplex k).homology k :=
  (euclideanLocalHomologyTopEquiv k).symm 1

def thomBaseCycle : relativeCycle (X := euclideanSpace k) (euclideanPuncture k) k :=
  relativeHomologyRepresentative (euclideanPuncture k) k (thomBaseClass k)

def thomFiberChain (b : B) : relativeSingularDegree A k :=
  relativePairDegreeMap (ι b) (euclideanPuncture k) A k (thomBaseCycle k).1

structure ThomChart (W : Set B) where
  map : thomProduct (TopCat.of W) k ⟶ X
  isEmbedding : IsEmbedding map
  range_map : range map = π ⁻¹' W
  projection : ∀ (w : W) (v : Fin k → ℝ), π (map (w, v)) = w.1
  mem_iff : ∀ (w : W) (v : Fin k → ℝ), map (w, v) ∈ A ↔ v ≠ 0
  fiberClass : (thomFiberPairComplex k).homology k
  fiberClass_ne : fiberClass ≠ 0
  fiber : ∀ w : W, ∃ F : euclideanSpace k ⟶ euclideanSpace k, (∀ v, map (w, F v) = ι w.1 v) ∧
    ∃ hF : MapsTo F (euclideanPuncture k) (euclideanPuncture k),
      homologyMap (relativePairComplexMap F (euclideanPuncture k) (euclideanPuncture k) hF) k
        (thomBaseClass k) = fiberClass

structure ThomCochain (V : Set B) (φ : Module.Dual ℚ (relativeSingularDegree A k)) : Prop where
  cocycle : IsRelativeCocycleOn A (π ⁻¹' V) k φ
  fiber : ∀ b ∈ V, φ (thomFiberChain A k ι b) = 1
  equivalence : ThomEquivalence k (thomCap π A k φ) (relativeInside A (π ⁻¹' V))
    (relativeInside (∅ : Set B) V)

variable {π A k ι}

theorem thomFiberChain_cycle (hA : ∀ b, MapsTo (ι b) (euclideanPuncture k) A) (b : B) :
    chainD (relativeSingularComplex A) k (k - 1) (thomFiberChain A k ι b) = 0 := by
  have h := ConcreteCategory.congr_hom
    ((relativePairComplexMap (ι b) (euclideanPuncture k) A (hA b)).comm k (k - 1)) (thomBaseCycle k).1
  refine h.trans ?_
  change relativePairDegreeMap (ι b) (euclideanPuncture k) A (k - 1)
    (chainD (thomFiberPairComplex k) k (k - 1) (thomBaseCycle k).1) = 0
  rw [show chainD (thomFiberPairComplex k) k (k - 1) (thomBaseCycle k).1 = 0 from (thomBaseCycle k).2]
  exact map_zero _

theorem thomFiberChain_coe (b : B) :
    (thomFiberChain A k ι b).1 = (relativeSingularProject A k
      (freeSimplicialMap (TopCat.toSSet.map (ι b)) k (thomBaseCycle k).1.1)).1 := rfl

theorem thomFiberChain_inside (hπ : ∀ b v, π (ι b v) = b) (V : Set B) (b : B) (hb : b ∈ V) :
    thomFiberChain A k ι b ∈ (relativeInside A (π ⁻¹' V)).degree k := by
  rw [mem_relativeInside, thomFiberChain_coe]
  refine (Finsupp.mem_supported ℚ _).mpr fun s hs => ?_
  change s ∈ (Finsupp.filter (fun x => x ∉ singularInside A k)
    (freeSimplicialMap (TopCat.toSSet.map (ι b)) k (thomBaseCycle k).1.1)).support at hs
  rw [Finsupp.support_filter] at hs
  obtain ⟨t, -, rfl⟩ := freeSimplicialMap_support _ _ _ _ (Finset.mem_filter.mp hs).1
  rintro _ ⟨v, rfl⟩
  change π (ι b _) ∈ V
  rw [hπ]
  exact hb

def thomPoint (b : B) : (TopCat.toSSet.obj B) _⦋0⦌ :=
  (B.toSSetObjEquiv (op ⦋0⦌)).symm (ContinuousMap.const _ b)

theorem simplexRestriction_all (S : SSet.{0}) (n : ℕ) (h : 0 + n ≤ n) (s : S _⦋n⦌) :
    simplexRestriction S 0 n n h s = s := by
  have e : simplexInterval 0 n n h = 𝟙 _ := by
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => Fin.ext ?_))
    exact Nat.zero_add i.val
  unfold simplexRestriction
  rw [e, op_id, S.map_id]
  rfl

theorem thomCap_fiber (hπ : ∀ b v, π (ι b v) = b) (φ : Module.Dual ℚ (relativeSingularDegree A k))
    (b : B) :
    (thomCap π A k φ 0 (thomFiberChain A k ι b) : relativeSingularDegree (∅ : Set B) 0).1 =
      Finsupp.single (thomPoint b) (φ (thomFiberChain A k ι b)) := by
  let Y := euclideanSpace k
  let M := freeSimplicialMap (TopCat.toSSet.map (ι b)) k
  have h : (freeSimplicialMap (TopCat.toSSet.map π) 0).comp
      ((cochainCap A 0 k (k + 0) (Nat.add_comm 0 k) φ).comp M) =
      (Finsupp.lsingle (thomPoint b)).comp (φ.comp ((relativeSingularProject A k).comp M)) := by
    refine Finsupp.lhom_ext fun s a => ?_
    change freeSimplicialMap (TopCat.toSSet.map π) 0
        (cochainCap A 0 k (k + 0) (Nat.add_comm 0 k) φ (M (Finsupp.single s a))) =
      Finsupp.single (thomPoint b) (φ (relativeSingularProject A k (M (Finsupp.single s a))))
    rw [freeSimplicialMap_single, cochainCap_single, map_smul, freeSimplicialMap_single,
      Finsupp.smul_single, smul_eq_mul, mul_one]
    have hpt : (TopCat.toSSet.map π).app (op ⦋0⦌)
        (simplexRestriction (TopCat.toSSet.obj X) 0 0 (k + 0) (by omega)
          ((TopCat.toSSet.map (ι b)).app (op ⦋k⦌) s)) = thomPoint b := by
      apply (B.toSSetObjEquiv (op ⦋0⦌)).injective
      rw [thomPoint, Equiv.apply_symm_apply]
      ext t : 1
      exact hπ b _
    have hres : simplexRestriction (TopCat.toSSet.obj X) 0 k (k + 0) (by omega)
        ((TopCat.toSSet.map (ι b)).app (op ⦋k⦌) s) = (TopCat.toSSet.map (ι b)).app (op ⦋k⦌) s :=
      simplexRestriction_all _ k (by omega) _
    have hs : Finsupp.single ((TopCat.toSSet.map (ι b)).app (op ⦋k⦌) s) a =
        a • Finsupp.single ((TopCat.toSSet.map (ι b)).app (op ⦋k⦌) s) (1 : ℚ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [hpt, hres, hs, map_smul, map_smul, smul_eq_mul]
  rw [thomCap_coe, thomFiberChain_coe]
  refine (congrArg _ (cochainCap_project A 0 k (k + 0) (Nat.add_comm 0 k) φ _)).trans ?_
  exact LinearMap.congr_fun h (thomBaseCycle k).1.1

theorem thomPoint_surjective (s : (TopCat.toSSet.obj B) _⦋0⦌) : ∃ b, thomPoint b = s := by
  let t : SimplexWeight ⦋0⦌ := StdSimplex.single 0
  refine ⟨B.toSSetObjEquiv (op ⦋0⦌) s t, ?_⟩
  apply (B.toSSetObjEquiv (op ⦋0⦌)).injective
  rw [thomPoint, Equiv.apply_symm_apply]
  ext u : 1
  have : Subsingleton (SimplexWeight ⦋0⦌) := inferInstanceAs (Subsingleton (StdSimplex ℝ (Fin 1)))
  change (B.toSSetObjEquiv (op ⦋0⦌) s) t = (B.toSSetObjEquiv (op ⦋0⦌) s) u
  exact congrArg _ (Subsingleton.elim t u)

theorem thomCochain_unique (hπ : ∀ b v, π (ι b v) = b)
    (hA : ∀ b, MapsTo (ι b) (euclideanPuncture k) A) {V : Set B}
    {φ φ' : Module.Dual ℚ (relativeSingularDegree A k)} (h : ThomCochain π A k ι V φ)
    (hc' : IsRelativeCocycleOn A (π ⁻¹' V) k φ') (hf' : ∀ b ∈ V, φ' (thomFiberChain A k ι b) = 1)
    (z : relativeSingularDegree A k) (hz : z ∈ (relativeInside A (π ⁻¹' V)).degree k)
    (hzc : chainD (relativeSingularComplex A) k (k - 1) z = 0) : φ' z = φ z := by
  let y : relativeSingularDegree (∅ : Set B) 0 := thomCap π A k φ 0 z
  have hy : y.1 ∈ insideChainDegree V 0 := thomCap_inside π A k φ V 0 z hz
  choose pt hpt using thomPoint_surjective (B := B)
  have hV (s) (hs : s ∈ y.1.support) : pt s ∈ V := by
    have h₀ := (Finsupp.mem_supported ℚ _).mp hy hs
    refine h₀ ⟨StdSimplex.single 0, ?_⟩
    have e := congrArg (fun q => B.toSSetObjEquiv (op ⦋0⦌) q (StdSimplex.single 0)) (hpt s)
    exact e.symm.trans (by rw [thomPoint, Equiv.apply_symm_apply]; rfl)
  let c : relativeSingularDegree A k := ∑ s ∈ y.1.support, y.1 s • thomFiberChain A k ι (pt s)
  have hcP : c ∈ (show Submodule ℚ (relativeSingularDegree A k) from
      (relativeInside A (π ⁻¹' V)).degree k) :=
    Submodule.sum_mem _ fun s hs => Submodule.smul_mem _ _ (thomFiberChain_inside hπ V _ (hV s hs))
  have hcc : chainD (relativeSingularComplex A) k (k - 1) c = 0 := by
    change chainD (relativeSingularComplex A) k (k - 1)
      (∑ s ∈ y.1.support, y.1 s • (show (relativeSingularComplex A).X k from
        thomFiberChain A k ι (pt s))) = 0
    rw [map_sum]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [map_smul, thomFiberChain_cycle hA, smul_zero]
  have hcap : thomCap π A k φ 0 (z - c) = 0 := by
    have e : thomCap π A k φ 0 c = y := by
      change thomCap π A k φ 0 (∑ s ∈ y.1.support, y.1 s • (show (relativeSingularComplex A).X k from
        thomFiberChain A k ι (pt s))) = y
      rw [map_sum]
      apply Subtype.ext
      change (relativeSingularDegree (∅ : Set B) 0).subtype (∑ s ∈ y.1.support,
        (show relativeSingularDegree (∅ : Set B) 0 from thomCap π A k φ 0
          (y.1 s • (show (relativeSingularComplex A).X k from thomFiberChain A k ι (pt s))))) = y.1
      rw [map_sum]
      conv_rhs => rw [← Finsupp.sum_single y.1]
      refine Finset.sum_congr rfl fun s hs => ?_
      have e₁ : thomCap π A k φ 0 (y.1 s • (show (relativeSingularComplex A).X k from
            thomFiberChain A k ι (pt s))) =
          y.1 s • thomCap π A k φ 0 (thomFiberChain A k ι (pt s)) := map_smul _ _ _
      refine (congrArg Subtype.val e₁).trans ?_
      change y.1 s • (thomCap π A k φ 0 (thomFiberChain A k ι (pt s)) :
        relativeSingularDegree (∅ : Set B) 0).1 = Finsupp.single s (y.1 s)
      rw [thomCap_fiber hπ, h.fiber _ (hV s hs), hpt, Finsupp.smul_single, smul_eq_mul, mul_one]
    have e₂ : thomCap π A k φ 0 (z - c) = thomCap π A k φ 0 z - thomCap π A k φ 0 c :=
      map_sub _ _ _
    rw [e₂, e]
    exact sub_self y
  have hzcP : z - c ∈ (show Submodule ℚ (relativeSingularDegree A k) from
      (relativeInside A (π ⁻¹' V)).degree k) := sub_mem hz hcP
  have hzcc : chainD (relativeSingularComplex A) k (k - 1) (z - c) = 0 := by
    have e : chainD (relativeSingularComplex A) k (k - 1) (z - c) =
        chainD (relativeSingularComplex A) k (k - 1) z -
          chainD (relativeSingularComplex A) k (k - 1) c := map_sub _ _ _
    rw [e, hzc, hcc, sub_self]
  obtain ⟨v, hv, hdv⟩ := h.equivalence.inj 0 (z - c) hzcP hzcc
    ⟨0, zero_mem _, (map_zero _).trans hcap.symm⟩
  change relativeSingularDegree A (k + 1) at v
  have hd : relativeSingularBoundary A k v = z - c :=
    (relativeSingularComplex_chainD A k v).symm.trans hdv
  have h₁ : φ (z - c) = 0 := hd ▸ h.cocycle v hv
  have h₂ : φ' (z - c) = 0 := hd ▸ hc' v hv
  have hφc : φ' c = φ c := by
    simp only [c, map_sum, map_smul]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [hf' _ (hV s hs), h.fiber _ (hV s hs)]
  rw [map_sub, sub_eq_zero] at h₁ h₂
  rw [h₁, h₂, hφc]

theorem ThomCochain.changeCochain {V : Set B} {φ φ' : Module.Dual ℚ (relativeSingularDegree A k)}
    (e : ThomEquivalence k (thomCap π A k φ) (relativeInside A (π ⁻¹' V))
      (relativeInside (∅ : Set B) V)) (hc : IsRelativeCocycleOn A (π ⁻¹' V) k φ')
    (h : ∀ c ∈ (relativeInside A (π ⁻¹' V)).degree k,
      chainD (relativeSingularComplex A) k (k - 1) c = 0 → φ' c = φ c) :
    ThomEquivalence k (thomCap π A k φ') (relativeInside A (π ⁻¹' V))
      (relativeInside (∅ : Set B) V) :=
  e.congr (fun m z hz => thomCap_inside π A k φ' V m z hz)
    (fun m z hz => thomCap_comm π A (π ⁻¹' V) k φ' hc m z hz)
    fun m z hz hzc => thomCap_homotopic π A V k φ φ' h m z hz hzc

theorem thomCochain_base {W : Set B} (T : ThomChart π A k ι W) (V : Set B) (hVW : V ⊆ W) :
    ∃ φ, ThomCochain π A k ι V φ := by
  let Y := euclideanSpace k
  let j : thomProduct (TopCat.of V) k ⟶ thomProduct (TopCat.of W) k :=
    TopCat.ofHom ⟨Prod.map (inclusion hVW) id, (continuous_inclusion hVW).prodMap continuous_id⟩
  have hj : IsEmbedding j := (IsEmbedding.inclusion hVW).prodMap IsEmbedding.id
  let g := j ≫ T.map
  have hg : IsEmbedding g := T.isEmbedding.comp hj
  have hrange : range g = π ⁻¹' V := by
    ext x
    constructor
    · rintro ⟨⟨w, v⟩, rfl⟩
      change π (T.map (inclusion hVW w, v)) ∈ V
      rw [T.projection]
      exact w.2
    · intro hx
      have hxW : x ∈ range T.map := by
        rw [T.range_map]
        exact hVW hx
      obtain ⟨⟨w, v⟩, rfl⟩ := hxW
      have hw : w.1 ∈ V := by
        have := hx
        change π (T.map (w, v)) ∈ V at this
        rwa [T.projection] at this
      exact ⟨(⟨w.1, hw⟩, v), rfl⟩
  let A₀ := thomProductPuncture (TopCat.of V) k
  have hgA (y) : g y ∈ A ↔ y ∈ A₀ := T.mem_iff _ _
  let inc : TopCat.of V ⟶ B := singularSubspaceIncl V
  have hinc : IsEmbedding inc := IsEmbedding.subtypeVal
  have hincA (y : TopCat.of V) : inc y ∈ (∅ : Set B) ↔ y ∈ (∅ : Set (TopCat.of V)) := Iff.rfl
  have hinc_range : range inc = V := Subtype.range_coe
  have hG (n : ℕ) := relativePairDegreeMap_inside g hg A₀ A hgA n
  have hH (n : ℕ) := relativePairDegreeMap_inside inc hinc ∅ ∅ hincA n
  let G := relativePairComplexMap g A₀ A fun y hy => (hgA y).mpr hy
  let H := relativePairComplexMap inc (∅ : Set (TopCat.of V)) (∅ : Set B) (mapsTo_empty _ _)
  let E := euclideanLocalHomologyTopEquiv k
  have hE : E T.fiberClass ≠ 0 := fun h => T.fiberClass_ne (E.map_eq_zero_iff.mp h)
  let e : (thomFiberPairComplex k).homology k ≃ₗ[ℚ] ℚ :=
    E.trans (LinearEquiv.smulOfUnit (Units.mk0 (E T.fiberClass) hE)⁻¹)
  have he : e T.fiberClass = 1 := inv_mul_cancel₀ hE
  obtain ⟨r, hr⟩ := LinearMap.exists_leftInverse_of_injective (relativePairDegreeMap g A₀ A k)
    (LinearMap.ker_eq_bot.mpr (hG k).1)
  have hr' (c) : r (relativePairDegreeMap g A₀ A k c) = c := LinearMap.congr_fun hr c
  let φ₀ := thomTrivialCochain (TopCat.of V) k e
  let φ := φ₀.comp r
  have hφ (c) : φ (relativePairDegreeMap g A₀ A k c) = φ₀ c := congrArg φ₀ (hr' c)
  have hGd (c : relativeSingularDegree A₀ (k + 1)) :
      relativeSingularBoundary A k (relativePairDegreeMap g A₀ A (k + 1) c) =
        relativePairDegreeMap g A₀ A k (relativeSingularBoundary A₀ k c) :=
    relativePairDegreeMap_boundary g A₀ A (fun y hy => (hgA y).mpr hy) k c
  have hcocycle : IsRelativeCocycleOn A (π ⁻¹' V) k φ := by
    intro c hc
    rw [← hrange, ← (hG (k + 1)).2] at hc
    obtain ⟨c₀, rfl⟩ := hc
    rw [hGd, hφ]
    refine thomTrivialCochain_cocycle (TopCat.of V) k e c₀ ?_
    change c₀.1 ∈ Finsupp.supported ℚ ℚ (singularInside univ (k + 1))
    exact (Finsupp.mem_supported ℚ _).mpr fun s _ => subset_univ _
  have hfiber (b : B) (hb : b ∈ V) : φ (thomFiberChain A k ι b) = 1 := by
    obtain ⟨F, hF, hFm, hFc⟩ := T.fiber ⟨b, hVW hb⟩
    let s : euclideanSpace k ⟶ thomProduct (TopCat.of V) k :=
      TopCat.ofHom ⟨fun v => (⟨b, hb⟩, F v), continuous_const.prodMk F.hom.continuous⟩
    have hs : MapsTo s (euclideanPuncture k) A₀ := fun v hv => hFm hv
    have hsg : s ≫ g = ι b := by
      ext v : 1
      exact hF v
    have e₁ : thomFiberChain A k ι b = relativePairDegreeMap g A₀ A k
        (relativePairDegreeMap s (euclideanPuncture k) A₀ k (thomBaseCycle k).1) := by
      have h := relativePairComplexMap_comp s g (euclideanPuncture k) A₀ A hs
        (fun y hy => (hgA y).mpr hy)
      have h' := ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h k) (thomBaseCycle k).1
      refine Eq.trans ?_ h'
      change relativePairDegreeMap (ι b) (euclideanPuncture k) A k (thomBaseCycle k).1 =
        relativePairDegreeMap (s ≫ g) (euclideanPuncture k) A k (thomBaseCycle k).1
      rw [hsg]
    have e₂ : relativePairDegreeMap (topologicalProductSnd (TopCat.of V) (euclideanSpace k)) A₀
          (euclideanPuncture k) k
          (relativePairDegreeMap s (euclideanPuncture k) A₀ k (thomBaseCycle k).1) =
        relativePairDegreeMap F (euclideanPuncture k) (euclideanPuncture k) k (thomBaseCycle k).1 := by
      have h := relativePairComplexMap_comp s (topologicalProductSnd (TopCat.of V) (euclideanSpace k))
        (euclideanPuncture k) A₀ (euclideanPuncture k) hs (mapsTo_preimage _ _)
      exact (ConcreteCategory.congr_hom (HomologicalComplex.congr_hom h k) (thomBaseCycle k).1).symm
    rw [e₁, hφ]
    change thomFiberCochain k e (relativePairDegreeMap _ _ _ k _) = 1
    rw [e₂]
    have hcyc : chainClass (thomFiberPairComplex k) k (thomBaseCycle k) = thomBaseClass k :=
      relativeHomologyClass_representative (euclideanPuncture k) k (thomBaseClass k)
    let M := relativePairComplexMap F (euclideanPuncture k) (euclideanPuncture k) hFm
    have hn := chainClass_natural M k (thomBaseCycle k)
    rw [hcyc, hFc] at hn
    let w := shortComplexCycleMap ((shortComplexFunctor' _ _ (k + 1) k (k - 1)).map M)
      (thomBaseCycle k)
    change e (chainClass (thomFiberPairComplex k) k
      (chainCycleRetract (thomFiberPairComplex k) k w.1)) = 1
    rw [chainCycleRetract_apply, ← hn, he]
  have hsquare (m : ℕ) (x : relativeSingularDegree A₀ (k + m)) :
      thomCap π A k φ m (relativePairDegreeMap g A₀ A (k + m) x) =
        relativePairDegreeMap inc ∅ ∅ m (thomCap (topologicalProductFst (TopCat.of V) Y) A₀ k φ₀ m x) := by
    apply Subtype.ext
    have h₁ : (relativePairDegreeMap g A₀ A (k + m) x).1 =
        (relativeSingularProject A (k + m)
          (freeSimplicialMap (TopCat.toSSet.map g) (k + m) x.1)).1 := rfl
    have h₂ (y : relativeSingularDegree (∅ : Set (TopCat.of V)) m) :
        (relativePairDegreeMap inc ∅ ∅ m y).1 = freeSimplicialMap (TopCat.toSSet.map inc) m y.1 :=
      relativeSingularProject_empty_coe m _
    have hnat : (cochainCap A m k (k + m) (Nat.add_comm m k) φ).comp
          (freeSimplicialMap (TopCat.toSSet.map g) (k + m)) =
        (freeSimplicialMap (TopCat.toSSet.map g) m).comp
          (cochainCap A₀ m k (k + m) (Nat.add_comm m k) φ₀) := by
      refine Finsupp.lhom_ext fun s a => ?_
      have hr₁ (p q : ℕ) (hpq : p + q ≤ k + m) :
          simplexRestriction (TopCat.toSSet.obj X) p q (k + m) hpq
              ((TopCat.toSSet.map g).app (op ⦋k + m⦌) s) =
            (TopCat.toSSet.map g).app (op ⦋q⦌)
              (simplexRestriction (TopCat.toSSet.obj (thomProduct (TopCat.of V) k)) p q (k + m) hpq s) :=
        (NatTrans.naturality_apply (TopCat.toSSet.map g) _ s).symm
      have hφs : φ (relativeSingularProject A k (Finsupp.single ((TopCat.toSSet.map g).app (op ⦋k⦌)
            (simplexRestriction (TopCat.toSSet.obj (thomProduct (TopCat.of V) k)) m k (k + m)
              (by omega) s)) 1)) =
          φ₀ (relativeSingularProject A₀ k (Finsupp.single
            (simplexRestriction (TopCat.toSSet.obj (thomProduct (TopCat.of V) k)) m k (k + m)
              (by omega) s) 1)) := by
        rw [← hφ, relativePairDegreeMap_project g A₀ A (fun y hy => (hgA y).mpr hy),
          freeSimplicialMap_single]
      rw [LinearMap.comp_apply, LinearMap.comp_apply, freeSimplicialMap_single, cochainCap_single,
        cochainCap_single, map_smul, freeSimplicialMap_single, hr₁, hr₁, hφs]
    have hfst : (freeSimplicialMap (TopCat.toSSet.map π) m).comp
          (freeSimplicialMap (TopCat.toSSet.map g) m) =
        (freeSimplicialMap (TopCat.toSSet.map inc) m).comp
          (freeSimplicialMap (TopCat.toSSet.map (topologicalProductFst (TopCat.of V) Y)) m) := by
      refine Finsupp.lhom_ext fun s a => ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply, freeSimplicialMap_single,
        freeSimplicialMap_single, freeSimplicialMap_single, freeSimplicialMap_single]
      refine congrArg (fun u => Finsupp.single u a) ?_
      apply (B.toSSetObjEquiv (op ⦋m⦌)).injective
      ext t : 1
      exact T.projection _ _
    refine (thomCap_coe π A k φ m _).trans (Eq.trans ?_ (h₂ _).symm)
    rw [thomCap_coe, h₁, cochainCap_project]
    have a := LinearMap.congr_fun hnat x.1
    have b := LinearMap.congr_fun hfst
      (cochainCap A₀ m k (k + m) (Nat.add_comm m k) φ₀ x.1)
    exact (congrArg _ a).trans b
  refine ⟨φ, hcocycle, hfiber, ?_⟩
  refine ThomEquivalence.of_range (f₀ := thomCap (topologicalProductFst (TopCat.of V) Y) A₀ k φ₀)
    G H (fun n => (hG n).1) (fun n => (hH n).1) (fun n => ?_) (fun n => ?_) hsquare
    (thomEquivalence_product (TopCat.of V) k e)
  · rw [← hrange]
    exact (hG n).2
  · refine (hH n).2.trans ?_
    rw [hinc_range]

theorem thomCochain_empty : ∃ φ, ThomCochain π A k ι ∅ φ := by
  have hz (Y : TopCat.{0}) (S : Set Y) (n : ℕ) (c : relativeSingularDegree S n)
      (hc : c ∈ (relativeInside S ∅).degree n) : c = 0 := by
    apply Subtype.ext
    have e : singularInside (∅ : Set Y) n = ∅ := singularInside_empty Y n
    have h : c.1 ∈ Finsupp.supported ℚ ℚ (singularInside (∅ : Set Y) n) := hc
    rw [e, Finsupp.supported_empty, Submodule.mem_bot] at h
    exact h
  have hX (n : ℕ) (c : (relativeSingularComplex A).X n)
      (hc : c ∈ (relativeInside A (π ⁻¹' ∅)).degree n) : c = 0 := by
    rw [preimage_empty] at hc
    exact hz X A n c hc
  have hB (n : ℕ) (c : (relativeSingularComplex (∅ : Set B)).X n)
      (hc : c ∈ (relativeInside (∅ : Set B) ∅).degree n) : c = 0 := hz B ∅ n c hc
  refine ⟨0, fun c _ => rfl, fun b hb => (notMem_empty b hb).elim, fun m z hz => ?_,
    fun m z hz => ?_, fun n _ z hz _ => ?_, fun m y hy _ => ?_, fun m z hz _ _ => ?_⟩
  · rw [hX _ z hz, map_zero]
    exact zero_mem _
  · rw [hX _ z hz, map_zero, map_zero, map_zero, map_zero]
  · exact ⟨0, zero_mem _, by rw [map_zero, hX _ z hz]⟩
  · refine ⟨0, zero_mem _, map_zero _, 0, zero_mem _, ?_⟩
    rw [hB _ y hy, map_zero, map_zero, sub_zero]
  · exact ⟨0, zero_mem _, by rw [map_zero, hX _ z hz]⟩

theorem thomCochain_union (hπ : ∀ b v, π (ι b v) = b)
    (hA : ∀ b, MapsTo (ι b) (euclideanPuncture k) A) {U V : Set B} (hU : IsOpen U) (hV : IsOpen V)
    (h₁ : ∃ φ, ThomCochain π A k ι U φ) (h₂ : ∃ φ, ThomCochain π A k ι V φ)
    (hI : ∃ φ, ThomCochain π A k ι (U ∩ V) φ) : ∃ φ, ThomCochain π A k ι (U ∪ V) φ := by
  obtain ⟨φ₁, h₁⟩ := h₁
  obtain ⟨φ₂, h₂⟩ := h₂
  obtain ⟨φ₀, h₀⟩ := hI
  have hmono (S T : Set X) (h : S ⊆ T) (n : ℕ) (c : relativeSingularDegree A n)
      (hc : c ∈ (relativeInside A S).degree n) : c ∈ (relativeInside A T).degree n := by
    have h' : c.1 ∈ Finsupp.supported ℚ ℚ (singularInside S n) := hc
    exact Finsupp.supported_mono (fun s (hs : s ∈ singularInside S n) => hs.trans h) h'
  have hIU : π ⁻¹' (U ∩ V) ⊆ π ⁻¹' U := preimage_mono inter_subset_left
  have hIV : π ⁻¹' (U ∩ V) ⊆ π ⁻¹' V := preimage_mono inter_subset_right
  have res (S : Set B) (ψ : Module.Dual ℚ (relativeSingularDegree A k))
      (h : ThomCochain π A k ι S ψ) (hS : U ∩ V ⊆ S)
      (z : relativeSingularDegree A k) (hz : z ∈ (relativeInside A (π ⁻¹' (U ∩ V))).degree k)
      (hzc : chainD (relativeSingularComplex A) k (k - 1) z = 0) : ψ z = φ₀ z :=
    thomCochain_unique hπ hA h₀ (fun c hc => h.cocycle c (hmono _ _ (preimage_mono hS) _ c hc))
      (fun b hb => h.fiber b (hS hb)) z hz hzc
  have hη : ∃ η : Module.Dual ℚ (relativeSingularDegree A k),
      (∀ c ∈ (relativeInside A (π ⁻¹' (U ∩ V))).degree k, (φ₁ - η) c = φ₂ c) ∧
      (∀ c : relativeSingularDegree A (k + 1), η (relativeSingularBoundary A k c) = 0) ∧
      (∀ c : relativeSingularDegree A k,
        chainD (relativeSingularComplex A) k (k - 1) c = 0 → η c = 0) := by
    have hcyc (z : relativeSingularDegree A k)
        (hz : z ∈ (relativeInside A (π ⁻¹' (U ∩ V))).degree k)
        (hzc : chainD (relativeSingularComplex A) k (k - 1) z = 0) : (φ₁ - φ₂) z = 0 := by
      rw [LinearMap.sub_apply, res U φ₁ h₁ inter_subset_left z hz hzc,
        res V φ₂ h₂ inter_subset_right z hz hzc, sub_self]
    cases k with
    | zero =>
      refine ⟨0, fun c hc => ?_, fun _ => rfl, fun _ _ => rfl⟩
      rw [sub_zero]
      exact sub_eq_zero.mp (hcyc c hc (chainD_zero (relativeSingularComplex A) c))
    | succ j =>
      obtain ⟨ψ, hψ⟩ := exists_factor_boundary A (π ⁻¹' (U ∩ V)) j (φ₁ - φ₂) fun c hc hd =>
        hcyc c hc ((relativeSingularComplex_chainD A j c).trans hd)
      refine ⟨ψ.comp (relativeSingularBoundary A j), fun c hc => ?_, fun c => ?_, fun c hc => ?_⟩
      · change φ₁ c - ψ (relativeSingularBoundary A j c) = φ₂ c
        rw [← hψ c hc]
        change φ₁ c - (φ₁ c - φ₂ c) = φ₂ c
        exact sub_sub_cancel _ _
      · have h : relativeSingularBoundary A j (relativeSingularBoundary A (j + 1) c) = 0 := by
          have h := chainD_chainD (relativeSingularComplex A) (j + 1 + 1) (j + 1) j c
          rw [relativeSingularComplex_chainD, relativeSingularComplex_chainD] at h
          exact h
        rw [LinearMap.comp_apply, h, map_zero]
      · have h : relativeSingularBoundary A j c = 0 :=
          (relativeSingularComplex_chainD A j c).symm.trans hc
        rw [LinearMap.comp_apply, h, map_zero]
  obtain ⟨η, hη₁, hη₂, hη₃⟩ := hη
  let ψ₁ := φ₁ - η
  have hψ₁c : IsRelativeCocycleOn A (π ⁻¹' U) k ψ₁ := fun c hc => by
    exact (congrArg₂ (· - ·) (h₁.cocycle c hc) (hη₂ c)).trans (sub_zero 0)
  have hψ₁f (b : B) (hb : b ∈ U) : ψ₁ (thomFiberChain A k ι b) = 1 := by
    rw [LinearMap.sub_apply, h₁.fiber b hb, hη₃ _ (thomFiberChain_cycle hA b), sub_zero]
  have hψ₁e := ThomCochain.changeCochain (φ' := ψ₁) h₁.equivalence hψ₁c fun c _ hcc => by
    exact (congrArg (φ₁ c - ·) (hη₃ c hcc)).trans (sub_zero _)
  have hglue : ∃ glued : Module.Dual ℚ (relativeSingularDegree A k),
      (∀ x : relativeSingularDegree A k, x ∈ (relativeInside A (π ⁻¹' U)).degree k →
        glued x = ψ₁ x) ∧
      ∀ x : relativeSingularDegree A k, x ∈ (relativeInside A (π ⁻¹' V)).degree k →
        glued x = φ₂ x :=
    exists_dual_glued (M := relativeSingularDegree A k)
      ((relativeInside A (π ⁻¹' U)).degree k) ((relativeInside A (π ⁻¹' V)).degree k) ψ₁ φ₂
      fun x hx hx' => hη₁ x (by
        change x.1 ∈ insideChainDegree (π ⁻¹' (U ∩ V)) k
        rw [preimage_inter, insideChainDegree_inter]
        exact ⟨hx, hx'⟩)
  obtain ⟨glued, hglued₁, hglued₂⟩ := hglue
  let P := (relativeInside A (π ⁻¹' U)).sup (relativeInside A (π ⁻¹' V))
  let R := relativeInside A (π ⁻¹' (U ∪ V))
  have hsmall : SmallChains P R := by
    have h := smallChains_relativeInside A _ _ (hU.preimage π.hom.continuous)
      (hV.preimage π.hom.continuous)
    rwa [← preimage_union] at h
  have hsmallB : SmallChains ((relativeInside (∅ : Set B) U).sup (relativeInside (∅ : Set B) V))
      (relativeInside (∅ : Set B) (U ∪ V)) := smallChains_relativeInside ∅ U V hU hV
  have hgluedc (c : (relativeSingularComplex A).X (k + 1)) (hc : c ∈ P.degree (k + 1)) :
      glued (relativeSingularBoundary A k c) = 0 := by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hc
    change relativeSingularDegree A (k + 1) at a b
    have hda := relativeInside_boundary A (π ⁻¹' U) k a ha
    have hdb := relativeInside_boundary A (π ⁻¹' V) k b hb
    have e : relativeSingularBoundary A k (a + b) =
        relativeSingularBoundary A k a + relativeSingularBoundary A k b := map_add _ _ _
    refine (congrArg glued e).trans ?_
    refine (map_add glued _ _).trans ?_
    exact (congrArg₂ (· + ·) ((hglued₁ _ hda).trans (hψ₁c a ha))
      ((hglued₂ _ hdb).trans (h₂.cocycle b hb))).trans (add_zero 0)
  obtain ⟨φ, hφc, hφP⟩ := exists_cocycle_of_smallChains A k hsmall glued hgluedc
  have hPU (c : relativeSingularDegree A k) (hc : c ∈ (relativeInside A (π ⁻¹' U)).degree k)
      (hcc : chainD (relativeSingularComplex A) k (k - 1) c = 0) : φ c = ψ₁ c :=
    (hφP c (Submodule.mem_sup_left (show c ∈ (relativeInside A (π ⁻¹' U)).degree k from hc))
      hcc).trans (hglued₁ c hc)
  have hPV (c : relativeSingularDegree A k) (hc : c ∈ (relativeInside A (π ⁻¹' V)).degree k)
      (hcc : chainD (relativeSingularComplex A) k (k - 1) c = 0) : φ c = φ₂ c :=
    (hφP c (Submodule.mem_sup_right (show c ∈ (relativeInside A (π ⁻¹' V)).degree k from hc))
      hcc).trans (hglued₂ c hc)
  have hUR : π ⁻¹' U ⊆ π ⁻¹' (U ∪ V) := preimage_mono subset_union_left
  have hVR : π ⁻¹' V ⊆ π ⁻¹' (U ∪ V) := preimage_mono subset_union_right
  have eU := ThomCochain.changeCochain (φ' := φ) hψ₁e
    (fun c hc => hφc c (hmono _ _ hUR _ c hc)) hPU
  have eV := ThomCochain.changeCochain (φ' := φ) h₂.equivalence
    (fun c hc => hφc c (hmono _ _ hVR _ c hc)) hPV
  have eI := ThomCochain.changeCochain (φ' := φ) h₀.equivalence
    (fun c hc => hφc c (hmono _ _ (hIU.trans hUR) _ c hc)) fun c hc hcc =>
      (hPU c (hmono _ _ hIU _ c hc) hcc).trans
        (res U ψ₁ ⟨hψ₁c, hψ₁f, hψ₁e⟩ inter_subset_left c hc hcc)
  have eI' : ThomEquivalence k (thomCap π A k φ)
      ((relativeInside A (π ⁻¹' U)).inf (relativeInside A (π ⁻¹' V)))
      ((relativeInside (∅ : Set B) U).inf (relativeInside (∅ : Set B) V)) := by
    rw [relativeInside_inter, relativeInside_inter, ← preimage_inter]
    exact eI
  have es := eI'.sup eU eV
  refine ⟨φ, hφc, fun b hb => ?_, ?_⟩
  · rcases hb with hb | hb
    · exact (hPU _ (thomFiberChain_inside hπ U b hb) (thomFiberChain_cycle hA b)).trans (hψ₁f b hb)
    · exact (hPV _ (thomFiberChain_inside hπ V b hb) (thomFiberChain_cycle hA b)).trans
        (h₂.fiber b hb)
  · exact es.of_small hsmall hsmallB (fun m z hz => thomCap_inside π A k φ _ m z hz)
      fun m z hz => thomCap_comm π A _ k φ hφc m z hz

theorem thomCochain_iUnion (hπ : ∀ b v, π (ι b v) = b)
    (hA : ∀ b, MapsTo (ι b) (euclideanPuncture k) A) (n : ℕ) (V : Fin n → Set B)
    (hV : ∀ i, IsOpen (V i) ∧ ∃ W, V i ⊆ W ∧ Nonempty (ThomChart π A k ι W)) :
    ∃ φ, ThomCochain π A k ι (⋃ i, V i) φ := by
  induction n with
  | zero =>
    rw [iUnion_of_empty]
    exact thomCochain_empty
  | succ n ih =>
    have e : (⋃ i, V i) = (⋃ i : Fin n, V i.castSucc) ∪ V (Fin.last n) := by
      ext b
      simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨i, hi⟩
        induction i using Fin.lastCases with
        | last => exact Or.inr hi
        | cast i => exact Or.inl ⟨i, hi⟩
      · rintro (⟨i, hi⟩ | h)
        · exact ⟨_, hi⟩
        · exact ⟨_, h⟩
    rw [e]
    have hinter : (⋃ i : Fin n, V i.castSucc) ∩ V (Fin.last n) =
        ⋃ i : Fin n, V i.castSucc ∩ V (Fin.last n) := iUnion_inter _ _
    refine thomCochain_union hπ hA (isOpen_iUnion fun i => (hV _).1) (hV _).1
      (ih _ fun i => hV _) ?_ ?_
    · obtain ⟨W, hW, ⟨T⟩⟩ := (hV (Fin.last n)).2
      exact thomCochain_base T _ hW
    · rw [hinter]
      refine ih _ fun i => ⟨(hV _).1.inter (hV _).1, ?_⟩
      obtain ⟨W, hW, hT⟩ := (hV (Fin.last n)).2
      exact ⟨W, inter_subset_right.trans hW, hT⟩

theorem exists_thomCochain (hπ : ∀ b v, π (ι b v) = b)
    (hA : ∀ b, MapsTo (ι b) (euclideanPuncture k) A)
    (hcharts : ∀ b : B, ∃ W : Set B, IsOpen W ∧ b ∈ W ∧ Nonempty (ThomChart π A k ι W)) :
    ∃ φ : Module.Dual ℚ (relativeSingularDegree A k),
      (∀ c, φ (relativeSingularBoundary A k c) = 0) ∧
      (∀ b, φ (thomFiberChain A k ι b) = 1) ∧
      ThomEquivalence k (thomCap π A k φ) (C := relativeSingularComplex A)
        (D := relativeSingularComplex (∅ : Set B))
        ⟨fun _ => ⊤, fun _ _ _ => trivial⟩ ⟨fun _ => ⊤, fun _ _ _ => trivial⟩ := by
  choose W hWo hbW hW using hcharts
  let V (s : Finset B) : Set B := ⋃ b ∈ s, W b
  have hVo (s : Finset B) : IsOpen (V s) := isOpen_biUnion fun b _ => hWo b
  have hex (s : Finset B) : ∃ φ, ThomCochain π A k ι (V s) φ := by
    have e : V s = ⋃ i : Fin s.card, W (s.equivFin.symm i).1 := by
      ext x
      simp only [V, mem_iUnion]
      constructor
      · rintro ⟨b, hb, hx⟩
        exact ⟨s.equivFin ⟨b, hb⟩, by rwa [Equiv.symm_apply_apply]⟩
      · rintro ⟨i, hx⟩
        exact ⟨_, (s.equivFin.symm i).2, hx⟩
    rw [e]
    exact thomCochain_iUnion hπ hA _ _ fun i => ⟨hWo _, _, subset_rfl, hW _⟩
  choose Φ hΦ using hex
  have hVm {s t : Finset B} (h : s ⊆ t) : V s ⊆ V t := biUnion_subset_biUnion_left h
  have hmono {S : Type} (T : Set B → Set S) (hT : Monotone T) (s t : Finset B) (h : s ⊆ t) :
      T (V s) ⊆ T (V t) := hT (hVm h)
  have hinside (Y : TopCat.{0}) (R : Set Y) (p : Set B → Set Y) (hp : Monotone p) {s t : Finset B}
      (h : s ⊆ t) (n : ℕ) (c : relativeSingularDegree R n)
      (hc : c ∈ (relativeInside R (p (V s))).degree n) :
      c ∈ (relativeInside R (p (V t))).degree n := by
    have h' : c.1 ∈ Finsupp.supported ℚ ℚ (singularInside (p (V s)) n) := hc
    exact Finsupp.supported_mono
      (fun x (hx : x ∈ singularInside (p (V s)) n) => hx.trans (hp (hVm h))) h'
  have hpre : Monotone fun S : Set B => π ⁻¹' S := fun _ _ h => preimage_mono h
  have hcover (Y : TopCat.{0}) (R : Set Y) (p : Y → B) (hp : Continuous p) (n : ℕ)
      (c : relativeSingularDegree R n) : ∃ s, c ∈ (relativeInside R (p ⁻¹' V s)).degree n := by
    have h (σ : (TopCat.toSSet.obj Y) _⦋n⦌) :
        ∃ s : Finset B, singularSimplexRange Y n σ ⊆ p ⁻¹' V s := by
      have hK : IsCompact (p '' singularSimplexRange Y n σ) :=
        (isCompact_range (Y.toSSetObjEquiv (op ⦋n⦌) σ).continuous).image hp
      obtain ⟨s, hs⟩ := hK.elim_finite_subcover W hWo fun x _ => mem_iUnion.mpr ⟨x, hbW x⟩
      exact ⟨s, fun y hy => hs (mem_image_of_mem p hy)⟩
    choose s hs using h
    refine ⟨c.1.support.biUnion s, (Finsupp.mem_supported ℚ _).mpr fun σ hσ => ?_⟩
    exact (hs σ).trans (preimage_mono (hVm (Finset.subset_biUnion_of_mem s hσ)))
  have hX (n : ℕ) (c : relativeSingularDegree A n) :
      ∃ s, c ∈ (relativeInside A (π ⁻¹' V s)).degree n :=
    hcover X A π π.hom.continuous n c
  have hagree {s t : Finset B} (h : s ⊆ t) (z : relativeSingularDegree A k)
      (hz : z ∈ (relativeInside A (π ⁻¹' V s)).degree k)
      (hzc : chainD (relativeSingularComplex A) k (k - 1) z = 0) : Φ t z = Φ s z :=
    thomCochain_unique hπ hA (hΦ s)
      (fun c hc => (hΦ t).cocycle c (hinside X A _ hpre h _ c hc))
      (fun b hb => (hΦ t).fiber b (hVm h hb)) z hz hzc
  let Z : Submodule ℚ (relativeSingularDegree A k) :=
    LinearMap.ker (chainD (relativeSingularComplex A) k (k - 1))
  choose σ hσ using fun z : Z => hX k z.1
  have hu (z : Z) (t : Finset B) (hz : z.1 ∈ (relativeInside A (π ⁻¹' V t)).degree k) :
      Φ (σ z) z.1 = Φ t z.1 := by
    rw [← hagree (Finset.subset_union_left (s₂ := t)) z.1 (hσ z) z.2,
      hagree (Finset.subset_union_right (s₁ := σ z)) z.1 hz z.2]
  have hbig (s t : Finset B) (h : s ⊆ t) (z : Z)
      (hz : z.1 ∈ (relativeInside A (π ⁻¹' V s)).degree k) : Φ (σ z) z.1 = Φ t z.1 :=
    hu z t (hinside X A _ hpre h _ _ hz)
  let u : Z →ₗ[ℚ] ℚ :=
    { toFun := fun z => Φ (σ z) z.1
      map_add' := fun a b => by
        have h₁ := hbig (σ a) (σ a ∪ σ b) Finset.subset_union_left a (hσ a)
        have h₂ := hbig (σ b) (σ a ∪ σ b) Finset.subset_union_right b (hσ b)
        have h₃ := hu (a + b) (σ a ∪ σ b) (by
          have ha := hinside X A _ hpre (Finset.subset_union_left (s₂ := σ b)) _ _ (hσ a)
          have hb := hinside X A _ hpre (Finset.subset_union_right (s₁ := σ a)) _ _ (hσ b)
          exact Submodule.add_mem (show Submodule ℚ (relativeSingularDegree A k) from
            (relativeInside A (π ⁻¹' V (σ a ∪ σ b))).degree k) ha hb)
        rw [h₁, h₂, h₃]
        exact map_add _ _ _
      map_smul' := fun r a => by
        have h := hu (r • a) (σ a) (Submodule.smul_mem (show Submodule ℚ (relativeSingularDegree A k)
          from (relativeInside A (π ⁻¹' V (σ a))).degree k) r (hσ a))
        rw [h]
        exact map_smul _ _ _ }
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend u
  have hφz (z : relativeSingularDegree A k)
      (hzc : chainD (relativeSingularComplex A) k (k - 1) z = 0) (t : Finset B)
      (hz : z ∈ (relativeInside A (π ⁻¹' V t)).degree k) : φ z = Φ t z :=
    (LinearMap.congr_fun hφ ⟨z, hzc⟩).trans (hu ⟨z, hzc⟩ t hz)
  have hcocycle (c : relativeSingularDegree A (k + 1)) :
      φ (relativeSingularBoundary A k c) = 0 := by
    obtain ⟨s, hs⟩ := hX (k + 1) c
    have hcyc : chainD (relativeSingularComplex A) k (k - 1) (relativeSingularBoundary A k c) = 0 := by
      have h := chainD_chainD (relativeSingularComplex A) (k + 1) k (k - 1) c
      rwa [relativeSingularComplex_chainD] at h
    rw [hφz _ hcyc s (relativeInside_boundary A _ k c hs)]
    exact (hΦ s).cocycle c hs
  have hfiber (b : B) : φ (thomFiberChain A k ι b) = 1 := by
    have hb : b ∈ V {b} := mem_biUnion (Finset.mem_singleton_self b) (hbW b)
    rw [hφz _ (thomFiberChain_cycle hA b) {b} (thomFiberChain_inside hπ _ b hb)]
    exact (hΦ {b}).fiber b hb
  have heq (s : Finset B) : ThomEquivalence k (thomCap π A k φ) (relativeInside A (π ⁻¹' V s))
      (relativeInside (∅ : Set B) (V s)) :=
    ThomCochain.changeCochain (hΦ s).equivalence (fun c _ => hcocycle c)
      fun c hc hcc => hφz c hcc s hc
  have hB (n : ℕ) (c : relativeSingularDegree (∅ : Set B) n) :
      ∃ s, c ∈ (relativeInside (∅ : Set B) (V s)).degree n :=
    hcover B ∅ id continuous_id n c
  have hidm : Monotone fun S : Set B => S := fun _ _ h => h
  refine ⟨φ, hcocycle, hfiber, fun _ _ _ => trivial,
    fun m z _ => thomCap_comm π A univ k φ (fun c _ => hcocycle c) m z (by
      change z.1 ∈ Finsupp.supported ℚ ℚ (singularInside univ (k + (m + 1)))
      exact (Finsupp.mem_supported ℚ _).mpr fun s _ => subset_univ _),
    fun n hn z _ hc => ?_, fun m y _ hc => ?_, fun m z _ hc hb => ?_⟩
  · obtain ⟨s, hs⟩ := hX n z
    obtain ⟨w, -, hw⟩ := (heq s).low n hn z hs hc
    exact ⟨w, trivial, hw⟩
  · obtain ⟨s, hs⟩ := hB m y
    obtain ⟨z, -, hz, w, -, hw⟩ := (heq s).surj m y hs hc
    exact ⟨z, trivial, hz, w, trivial, hw⟩
  · obtain ⟨w, -, hw⟩ := hb
    obtain ⟨s, hs⟩ := hX (k + m) z
    obtain ⟨t, ht⟩ := hB (m + 1) w
    obtain ⟨v, -, hv⟩ := (heq (s ∪ t)).inj m z
      (hinside X A _ hpre Finset.subset_union_left _ _ hs) hc
      ⟨w, hinside B ∅ _ hidm Finset.subset_union_right _ _ ht, hw⟩
    exact ⟨v, trivial, hv⟩

end Novikov
