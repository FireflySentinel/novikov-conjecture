module

public import Novikov.TopologicalBordism.Thom.Bundle
public import Novikov.RelativePairMap
public import Novikov.EuclideanLocalHomology
public import Novikov.SingularHomotopy
public import Novikov.SingularSubspace

@[expose] public section

noncomputable section

open CategoryTheory Opposite HomologicalComplex Set Topology Convexity
open scoped Simplicial Classical unitInterval

namespace Novikov

variable {E E' B B' : TopCat.{0}} {A : Set E} {A' : Set E'} {k : ℕ}

theorem cochainCap_natural (f : E' ⟶ E) (hm : MapsTo f A' A) (p q r : ℕ) (h : p + q = r)
    (φ : Module.Dual ℚ (relativeSingularDegree A q))
    (c : freeSimplicialChain (TopCat.toSSet.obj E') r) :
    cochainCap A p q r h φ (freeSimplicialMap (TopCat.toSSet.map f) r c) =
      freeSimplicialMap (TopCat.toSSet.map f) p
        (cochainCap A' p q r h (φ.comp (relativePairDegreeMap f A' A q)) c) := by
  have hres (a b : ℕ) (hab : a + b ≤ r) (s : (TopCat.toSSet.obj E') _⦋r⦌) :
      simplexRestriction (TopCat.toSSet.obj E) a b r hab ((TopCat.toSSet.map f).app (op ⦋r⦌) s) =
        (TopCat.toSSet.map f).app (op ⦋b⦌)
          (simplexRestriction (TopCat.toSSet.obj E') a b r hab s) := by
    exact (ConcreteCategory.congr_hom ((TopCat.toSSet.map f).naturality _) s).symm
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single s a =>
    rw [freeSimplicialMap_single, cochainCap_single, cochainCap_single, map_smul,
      freeSimplicialMap_single, hres, hres, LinearMap.comp_apply,
      relativePairDegreeMap_project f A' A hm, freeSimplicialMap_single]

theorem thomCap_natural (π : E ⟶ B) (π' : E' ⟶ B') (f : E' ⟶ E) (g : B' ⟶ B) (hm : MapsTo f A' A)
    (hπ : f ≫ π = π' ≫ g) (φ : Module.Dual ℚ (relativeSingularDegree A k)) (m : ℕ)
    (z : relativeSingularDegree A' (k + m)) :
    (thomCap π A k φ m (relativePairDegreeMap f A' A (k + m) z) :
        relativeSingularDegree (∅ : Set B) m).1 =
      freeSimplicialMap (TopCat.toSSet.map g) m
        (thomCap π' A' k (φ.comp (relativePairDegreeMap f A' A k)) m z :
          relativeSingularDegree (∅ : Set B') m).1 := by
  have hz : relativePairDegreeMap f A' A (k + m) z =
      relativeSingularProject A (k + m) (freeSimplicialMap (TopCat.toSSet.map f) (k + m) z.1) := by
    refine (congrArg (relativePairDegreeMap f A' A (k + m))
      (basisProjection_retract (singularInside A' (k + m)) z).symm).trans ?_
    exact relativePairDegreeMap_project f A' A hm (k + m) z.1
  have hcomp (c : freeSimplicialChain (TopCat.toSSet.obj E') m) :
      freeSimplicialMap (TopCat.toSSet.map π) m (freeSimplicialMap (TopCat.toSSet.map f) m c) =
        freeSimplicialMap (TopCat.toSSet.map g) m
          (freeSimplicialMap (TopCat.toSSet.map π') m c) := by
    induction c using Finsupp.induction_linear with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | single s a =>
      simp only [freeSimplicialMap_single]
      refine congrArg (fun t => Finsupp.single t a) ?_
      have h := congrArg (fun q : E' ⟶ B => (TopCat.toSSet.map q).app (op ⦋m⦌) s) hπ
      rw [Functor.map_comp, Functor.map_comp] at h
      exact h
  rw [thomCap_coe, thomCap_coe, hz, cochainCap_project, cochainCap_natural f hm, hcomp]

theorem thomEquivalence_of_fiberValue (π : E ⟶ B) (ι : B → (euclideanSpace k ⟶ E))
    (hπ : ∀ b v, π (ι b v) = b) (hA : ∀ b, MapsTo (ι b) (euclideanPuncture k) A)
    (hcharts : ∀ b : B, ∃ W : Set B, IsOpen W ∧ b ∈ W ∧ Nonempty (ThomChart π A k ι W))
    (ψ : Module.Dual ℚ (relativeSingularDegree A k))
    (hψc : ∀ c, ψ (relativeSingularBoundary A k c) = 0)
    (hψf : ∀ b, ψ (thomFiberChain A k ι b) = 1) :
    ThomEquivalence k (thomCap π A k ψ) (C := relativeSingularComplex A)
      (D := relativeSingularComplex (∅ : Set B))
      ⟨fun _ => ⊤, fun _ _ _ => trivial⟩ ⟨fun _ => ⊤, fun _ _ _ => trivial⟩ := by
  obtain ⟨φ, hφc, hφf, e⟩ := exists_thomCochain (π := π) (A := A) (ι := ι) hπ hA hcharts
  have htopA (n : ℕ) (z : relativeSingularDegree A n) :
      z ∈ (relativeInside A (π ⁻¹' univ)).degree n := by
    change z.1 ∈ Finsupp.supported ℚ ℚ (singularInside (π ⁻¹' univ) n)
    exact (Finsupp.mem_supported ℚ _).mpr fun s _ => by
      rw [preimage_univ]
      exact subset_univ _
  have htopB (n : ℕ) (z : relativeSingularDegree (∅ : Set B) n) :
      z ∈ (relativeInside (∅ : Set B) univ).degree n := by
    change z.1 ∈ Finsupp.supported ℚ ℚ (singularInside (univ : Set B) n)
    exact (Finsupp.mem_supported ℚ _).mpr fun s _ => subset_univ _
  have e' : ThomEquivalence k (thomCap π A k φ) (relativeInside A (π ⁻¹' univ))
      (relativeInside (∅ : Set B) univ) :=
    ⟨fun _ z _ => htopB _ _, fun m z _ => e.comm m z trivial,
      fun n hn z _ hz => by
        obtain ⟨w, -, hw⟩ := e.low n hn z trivial hz
        exact ⟨w, htopA _ w, hw⟩,
      fun m y _ hy => by
        obtain ⟨z, -, hz, w, -, hw⟩ := e.surj m y trivial hy
        exact ⟨z, htopA _ z, hz, w, htopB _ w, hw⟩,
      fun m z _ hz ⟨w, _, hw⟩ => by
        obtain ⟨v, -, hv⟩ := e.inj m z trivial hz ⟨w, trivial, hw⟩
        exact ⟨v, htopA _ v, hv⟩⟩
  have hc : ThomCochain π A k ι univ φ := ⟨fun c _ => hφc c, fun b _ => hφf b, e'⟩
  have e'' := ThomCochain.changeCochain (π := π) (A := A) (k := k) (V := univ) (φ := φ) (φ' := ψ)
    e' (fun c _ => hψc c) fun c hc₁ hc₂ =>
      thomCochain_unique (π := π) (A := A) (ι := ι) hπ hA hc (fun c _ => hψc c)
        (fun b _ => hψf b) c hc₁ hc₂
  refine ⟨fun _ _ _ => trivial, fun m z _ => e''.comm m z (htopA _ z),
    fun n hn z _ hz => ?_, fun m y _ hy => ?_, fun m z _ hz ⟨w, _, hw⟩ => ?_⟩
  · obtain ⟨w, -, hw⟩ := e''.low n hn z (htopA _ z) hz
    exact ⟨w, trivial, hw⟩
  · obtain ⟨z, -, hz, w, -, hw⟩ := e''.surj m y (htopB _ y) hy
    exact ⟨z, trivial, hz, w, trivial, hw⟩
  · obtain ⟨v, -, hv⟩ := e''.inj m z (htopA _ z) hz ⟨w, htopB _ w, hw⟩
    exact ⟨v, trivial, hv⟩

theorem exists_thomPair_lift (π : E ⟶ B) (ι : B → (euclideanSpace k ⟶ E))
    (π' : E' ⟶ B') (ι' : B' → (euclideanSpace k ⟶ E')) (f : E' ⟶ E) (g : B' ⟶ B)
    (hm : MapsTo f A' A) (hπf : f ≫ π = π' ≫ g) (hfι : ∀ b, ι' b ≫ f = ι (g b))
    (hπ : ∀ b v, π (ι b v) = b) (hA : ∀ b, MapsTo (ι b) (euclideanPuncture k) A)
    (hcharts : ∀ b : B, ∃ W : Set B, IsOpen W ∧ b ∈ W ∧ Nonempty (ThomChart π A k ι W))
    (hπ' : ∀ b v, π' (ι' b v) = b) (hA' : ∀ b, MapsTo (ι' b) (euclideanPuncture k) A')
    (hcharts' : ∀ b : B', ∃ W : Set B', IsOpen W ∧ b ∈ W ∧ Nonempty (ThomChart π' A' k ι' W))
    (φ : Module.Dual ℚ (relativeSingularDegree A k))
    (hφc : ∀ c, φ (relativeSingularBoundary A k c) = 0)
    (hφf : ∀ b, φ (thomFiberChain A k ι b) = 1) :
      ∀ (m : ℕ) (y : relativeSingularDegree A (k + m)),
        chainD (relativeSingularComplex A) (k + m) (k + m - 1) y = 0 →
        ∀ x' : relativeSingularDegree (∅ : Set B') m,
          chainD (relativeSingularComplex (∅ : Set B')) m (m - 1) x' = 0 →
          (∃ w : freeSimplicialChain (TopCat.toSSet.obj B) (m + 1),
            freeSimplicialBoundary (TopCat.toSSet.obj B) m w =
              freeSimplicialMap (TopCat.toSSet.map g) m x'.1 -
                (thomCap π A k φ m y : relativeSingularDegree (∅ : Set B) m).1) →
          ∃ z : relativeSingularDegree A' (k + m),
            chainD (relativeSingularComplex A') (k + m) (k + m - 1) z = 0 ∧
            ∃ v : relativeSingularDegree A (k + m + 1),
              chainD (relativeSingularComplex A) (k + m + 1) (k + m) v =
                relativePairDegreeMap f A' A (k + m) z - y := by
  intro m y hy x' hx' ⟨w, hw⟩
  let ψ := φ.comp (relativePairDegreeMap f A' A k)
  have hbd (n : ℕ) (c : relativeSingularDegree A' (n + 1)) :
      relativePairDegreeMap f A' A n (relativeSingularBoundary A' n c) =
        relativeSingularBoundary A n (relativePairDegreeMap f A' A (n + 1) c) :=
    (relativePairDegreeMap_boundary f A' A hm n c).symm
  have hψc (c) : ψ (relativeSingularBoundary A' k c) = 0 := by
    change φ (relativePairDegreeMap f A' A k (relativeSingularBoundary A' k c)) = 0
    rw [hbd]
    exact hφc _
  have hψf (b : B') : ψ (thomFiberChain A' k ι' b) = 1 := by
    have h : relativePairDegreeMap f A' A k (thomFiberChain A' k ι' b) =
        thomFiberChain A k ι (g b) := by
      let z₀ := (thomBaseCycle k).1
      have hz : z₀ = relativeSingularProject (X := euclideanSpace k) (euclideanPuncture k) k z₀.1 :=
        (basisProjection_retract (singularInside (X := euclideanSpace k) (euclideanPuncture k) k)
          z₀).symm
      change relativePairDegreeMap f A' A k
          (relativePairDegreeMap (ι' b) (euclideanPuncture k) A' k z₀) =
        relativePairDegreeMap (ι (g b)) (euclideanPuncture k) A k z₀
      rw [hz, relativePairDegreeMap_project _ _ _ (hA' b),
        relativePairDegreeMap_project _ _ _ hm, relativePairDegreeMap_project _ _ _ (hA (g b))]
      refine congrArg _ ?_
      generalize z₀.1 = c
      induction c using Finsupp.induction_linear with
      | zero => simp only [map_zero]
      | add x y hx hy => simp only [map_add, hx, hy]
      | single s a =>
        simp only [freeSimplicialMap_single]
        refine congrArg (fun t => Finsupp.single t a) ?_
        have h := congrArg (fun q : euclideanSpace k ⟶ E =>
          (TopCat.toSSet.map q).app (op ⦋k⦌) s) (hfι b)
        rw [Functor.map_comp] at h
        exact h
    change φ (relativePairDegreeMap f A' A k (thomFiberChain A' k ι' b)) = 1
    rw [h]
    exact hφf _
  have e' := thomEquivalence_of_fiberValue (A := A') π' ι' hπ' hA' hcharts' ψ hψc hψf
  obtain ⟨z, -, hz, w', -, hw'⟩ := e'.surj m x' trivial hx'
  refine ⟨z, hz, ?_⟩
  have hfz : chainD (relativeSingularComplex A) (k + m) (k + m - 1)
      (relativePairDegreeMap f A' A (k + m) z) = 0 := by
    have h := ConcreteCategory.congr_hom
      ((relativePairComplexMap f A' A hm).comm (k + m) (k + m - 1)) z
    exact h.trans ((congrArg (relativePairDegreeMap f A' A (k + m - 1)) hz).trans
      (map_zero (relativePairDegreeMap f A' A (k + m - 1))))
  have hcyc : chainD (relativeSingularComplex A) (k + m) (k + m - 1)
      (relativePairDegreeMap f A' A (k + m) z - y) = 0 := by
    refine (map_sub (chainD (relativeSingularComplex A) (k + m) (k + m - 1)) _ _).trans ?_
    rw [hfz, hy, sub_zero]
  have hbase (n : ℕ) (c : relativeSingularDegree (∅ : Set B) (n + 1)) :
      (chainD (relativeSingularComplex (∅ : Set B)) (n + 1) n c :
          relativeSingularDegree (∅ : Set B) n).1 =
        freeSimplicialBoundary (TopCat.toSSet.obj B) n c.1 := by
    have h₁ : chainD (relativeSingularComplex (∅ : Set B)) (n + 1) n c =
        relativeSingularProject (∅ : Set B) n
          (freeSimplicialBoundary (TopCat.toSSet.obj B) n c.1) := by
      refine (relativeSingularComplex_chainD (∅ : Set B) n c).trans ?_
      rw [← relativeSingularBoundary_project]
      exact congrArg _ (basisProjection_retract _ c).symm
    exact (congrArg Subtype.val h₁).trans (relativeSingularProject_empty_coe n _)
  have hbase' (n : ℕ) (c : relativeSingularDegree (∅ : Set B') (n + 1)) :
      (chainD (relativeSingularComplex (∅ : Set B')) (n + 1) n c :
          relativeSingularDegree (∅ : Set B') n).1 =
        freeSimplicialBoundary (TopCat.toSSet.obj B') n c.1 := by
    have h₁ : chainD (relativeSingularComplex (∅ : Set B')) (n + 1) n c =
        relativeSingularProject (∅ : Set B') n
          (freeSimplicialBoundary (TopCat.toSSet.obj B') n c.1) := by
      refine (relativeSingularComplex_chainD (∅ : Set B') n c).trans ?_
      rw [← relativeSingularBoundary_project]
      exact congrArg _ (basisProjection_retract _ c).symm
    exact (congrArg Subtype.val h₁).trans (relativeSingularProject_empty_coe n _)
  change relativeSingularDegree (∅ : Set B') (m + 1) at w'
  have hW : ∃ u : relativeSingularDegree (∅ : Set B) (m + 1),
      chainD (relativeSingularComplex (∅ : Set B)) (m + 1) m u =
        thomCap π A k φ m (relativePairDegreeMap f A' A (k + m) z - y) := by
    refine ⟨relativeSingularProject (∅ : Set B) (m + 1)
      (w + freeSimplicialMap (TopCat.toSSet.map g) (m + 1) w'.1), ?_⟩
    apply Subtype.ext
    refine (hbase m _).trans ?_
    rw [relativeSingularProject_empty_coe, map_add, hw, freeSimplicialMap_boundary, ← hbase' m,
      hw']
    refine Eq.trans ?_ (congrArg Subtype.val (map_sub (thomCap π A k φ m)
      (relativePairDegreeMap f A' A (k + m) z) y)).symm
    change _ = (thomCap π A k φ m (relativePairDegreeMap f A' A (k + m) z) :
        relativeSingularDegree (∅ : Set B) m).1 -
      (thomCap π A k φ m y : relativeSingularDegree (∅ : Set B) m).1
    refine Eq.trans ?_ (congrArg (fun t => t - (thomCap π A k φ m y :
      relativeSingularDegree (∅ : Set B) m).1) (thomCap_natural π π' f g hm hπf φ m z)).symm
    change _ = freeSimplicialMap (TopCat.toSSet.map g) m
      (thomCap π' A' k ψ m z : relativeSingularDegree (∅ : Set B') m).1 -
      (thomCap π A k φ m y : relativeSingularDegree (∅ : Set B) m).1
    change freeSimplicialMap (TopCat.toSSet.map g) m x'.1 -
        (thomCap π A k φ m y : relativeSingularDegree (∅ : Set B) m).1 +
      freeSimplicialMap (TopCat.toSSet.map g) m
        ((show relativeSingularDegree (∅ : Set B') m from thomCap π' A' k ψ m z).1 - x'.1) =
      freeSimplicialMap (TopCat.toSSet.map g) m
        (show relativeSingularDegree (∅ : Set B') m from thomCap π' A' k ψ m z).1 -
      (thomCap π A k φ m y : relativeSingularDegree (∅ : Set B) m).1
    rw [map_sub]
    abel
  obtain ⟨u, hu⟩ := hW
  obtain ⟨v, -, hv⟩ := (thomEquivalence_of_fiberValue π ι hπ hA hcharts φ hφc hφf).inj m
    (relativePairDegreeMap f A' A (k + m) z - y) trivial hcyc ⟨u, trivial, hu⟩
  exact ⟨v, hv⟩

theorem freeSimplicialMap_inside_iff {X Y : TopCat.{0}} (f : X ⟶ Y) (hf : Function.Injective f)
    (W : Set Y) (n : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) n) :
    freeSimplicialMap (TopCat.toSSet.map f) n c ∈ insideChainDegree W n ↔
      c ∈ insideChainDegree (f ⁻¹' W) n := by
  have hs (s : (TopCat.toSSet.obj X) _⦋n⦌) :
      (TopCat.toSSet.map f).app (op ⦋n⦌) s ∈ singularInside W n ↔
        s ∈ singularInside (f ⁻¹' W) n := by
    constructor
    · rintro h _ ⟨t, rfl⟩
      exact h ⟨t, rfl⟩
    · rintro h _ ⟨t, rfl⟩
      exact h ⟨t, rfl⟩
  have hinj : Function.Injective ((TopCat.toSSet.map f).app (op ⦋n⦌)) := by
    intro a b h
    apply (X.toSSetObjEquiv (op ⦋n⦌)).injective
    ext t : 1
    exact hf (ContinuousMap.congr_fun (congrArg (Y.toSSetObjEquiv (op ⦋n⦌)) h) t)
  change _ ∈ Finsupp.supported ℚ ℚ _ ↔ _ ∈ Finsupp.supported ℚ ℚ _
  rw [Finsupp.mem_supported, Finsupp.mem_supported, freeSimplicialMap_eq_mapDomain,
    Finsupp.mapDomain_support_of_injective hinj, Finset.coe_image, image_subset_iff]
  exact ⟨fun h s hc => (hs s).mp (h hc), fun h s hc => (hs s).mpr (h hc)⟩

theorem freeSimplicialMap_injective_of_injective {X Y : TopCat.{0}} (f : X ⟶ Y)
    (hf : Function.Injective f) (n : ℕ) :
    Function.Injective (freeSimplicialMap (TopCat.toSSet.map f) n) := by
  have hinj : Function.Injective ((TopCat.toSSet.map f).app (op ⦋n⦌)) := by
    intro a b h
    apply (X.toSSetObjEquiv (op ⦋n⦌)).injective
    ext t : 1
    exact hf (ContinuousMap.congr_fun (congrArg (Y.toSSetObjEquiv (op ⦋n⦌)) h) t)
  intro a b h
  rw [freeSimplicialMap_eq_mapDomain, freeSimplicialMap_eq_mapDomain] at h
  exact Finsupp.mapDomain_injective hinj h

theorem freeSimplicialMap_comp_eq {X Y Z : TopCat.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (h : X ⟶ Z)
    (e : f ≫ g = h) (n : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) n) :
    freeSimplicialMap (TopCat.toSSet.map g) n (freeSimplicialMap (TopCat.toSSet.map f) n c) =
      freeSimplicialMap (TopCat.toSSet.map h) n c := by
  subst e
  induction c using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | single s a =>
    simp only [freeSimplicialMap_single]
    refine congrArg (fun t => Finsupp.single t a) ?_
    rw [Functor.map_comp]
    rfl

theorem exists_freeBoundary_of_factors_point {X Y : TopCat.{0}} (j : X ⟶ Y) (r : Y)
    (hj : j.hom.Homotopic (ContinuousMap.const X r)) (n : ℕ)
    (z : freeSimplicialChain (TopCat.toSSet.obj X) (n + 1))
    (hz : freeSimplicialBoundary (TopCat.toSSet.obj X) n z = 0) :
    ∃ v : freeSimplicialChain (TopCat.toSSet.obj Y) (n + 2),
      freeSimplicialBoundary (TopCat.toSSet.obj Y) (n + 1) v =
        freeSimplicialMap (TopCat.toSSet.map j) (n + 1) z := by
  let P : TopCat.{0} := TopCat.of PUnit.{1}
  let p : X ⟶ P := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let q : P ⟶ Y := TopCat.ofHom (ContinuousMap.const P r)
  obtain ⟨H⟩ := hj
  have hjr : rationalHomologyMap j (n + 1) = rationalHomologyMap (p ≫ q) (n + 1) :=
    rationalHomologyMap_homotopy (f := j) (g := p ≫ q) H (n + 1)
  have hj' : homologyMap (freeSimplicialComplexMap (TopCat.toSSet.map j)) (n + 1) =
      homologyMap (freeSimplicialComplexMap (TopCat.toSSet.map (p ≫ q))) (n + 1) := by
    refine (cancel_mono (freeSingularHomologyIso Y (n + 1)).hom).mp ?_
    rw [freeSingularHomologyIso_natural, freeSingularHomologyIso_natural, hjr]
  have hzero : homologyMap (freeSimplicialComplexMap (TopCat.toSSet.map j)) (n + 1) = 0 := by
    rw [hj']
    have e : freeSimplicialComplexMap (TopCat.toSSet.map (p ≫ q)) =
        freeSimplicialComplexMap (TopCat.toSSet.map p) ≫
          freeSimplicialComplexMap (TopCat.toSSet.map q) := by
      apply HomologicalComplex.hom_ext
      intro i
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro c
      exact (freeSimplicialMap_comp_eq p q (p ≫ q) rfl i c).symm
    have : ContractibleSpace P := inferInstanceAs (ContractibleSpace PUnit.{1})
    have h0 : homologyMap (freeSimplicialComplexMap (TopCat.toSSet.map p)) (n + 1) = 0 :=
      (contractibleFreeSingularHomologyIsZero P n).eq_of_tgt _ _
    rw [e, homologyMap_comp, h0, Limits.zero_comp]
  let F := freeSimplicialComplex (TopCat.toSSet.obj X)
  let G := freeSimplicialComplex (TopCat.toSSet.obj Y)
  have hFd (S : SSet.{0}) (m : ℕ) (c : freeSimplicialChain S (m + 1)) :
      chainD (freeSimplicialComplex S) (m + 1) m c = freeSimplicialBoundary S m c := by
    change (freeSimplicialComplex S).d (m + 1) m c = _
    rw [freeSimplicialComplex_d]
    rfl
  let zc : LinearMap.ker (chainDegreeShortComplex F (n + 1)).g.hom :=
    ⟨z, (hFd _ n z).trans hz⟩
  have h := chainClass_natural (freeSimplicialComplexMap (TopCat.toSSet.map j)) (n + 1) zc
  have h' : chainClass G (n + 1) (shortComplexCycleMap ((shortComplexFunctor' _ _ (n + 1 + 1)
      (n + 1) n).map (freeSimplicialComplexMap (TopCat.toSSet.map j))) zc) = 0 := by
    refine h.symm.trans ?_
    rw [hzero]
    rfl
  obtain ⟨v, hv⟩ := (chainClass_zero_iff_boundary G (n + 1) _).mp h'
  exact ⟨v, (hFd _ (n + 1) v).symm.trans hv⟩

theorem exists_boundary_of_compact_nullhomotopy {Y : TopCat.{0}} (W R : Set Y)
    (hnull : ∀ C : Set Y, IsCompact C → C ⊆ W → ∃ (h : C ⊆ R) (r : R),
      (⟨inclusion h, continuous_inclusion h⟩ : C(C, R)).Homotopic (ContinuousMap.const C r))
    (n : ℕ) (z : freeSimplicialChain (TopCat.toSSet.obj Y) (n + 1))
    (hz : z ∈ insideChainDegree W (n + 1))
    (hc : freeSimplicialBoundary (TopCat.toSSet.obj Y) n z = 0) :
    ∃ v ∈ insideChainDegree R (n + 2),
      freeSimplicialBoundary (TopCat.toSSet.obj Y) (n + 1) v = z := by
  let C : Set Y := ⋃ s ∈ z.support, singularSimplexRange Y (n + 1) s
  have hC : IsCompact C := z.support.isCompact_biUnion fun s _ =>
    isCompact_range (Y.toSSetObjEquiv (op ⦋n + 1⦌) s).continuous
  have hCW : C ⊆ W := iUnion₂_subset fun s hs => (Finsupp.mem_supported ℚ _).mp hz hs
  obtain ⟨hCR, r, hr⟩ := hnull C hC hCW
  have hzC : z ∈ LinearMap.range (freeSimplicialMap (singularSubspaceMap C) (n + 1)) := by
    rw [singularSubspaceChain_range]
    refine (Finsupp.mem_supported ℚ _).mpr fun s hs => ?_
    exact subset_biUnion_of_mem (u := fun s => singularSimplexRange Y (n + 1) s) hs
  obtain ⟨zC, hzC⟩ := hzC
  change freeSimplicialMap (TopCat.toSSet.map (singularSubspaceIncl C)) (n + 1) zC = z at hzC
  have hcC : freeSimplicialBoundary (TopCat.toSSet.obj (TopCat.of C)) n zC = 0 := by
    refine freeSimplicialMap_injective_of_injective (singularSubspaceIncl C)
      Subtype.val_injective n ?_
    rw [← freeSimplicialMap_boundary, hzC, hc, map_zero]
  let j : TopCat.of C ⟶ TopCat.of R :=
    TopCat.ofHom ⟨inclusion hCR, continuous_inclusion hCR⟩
  obtain ⟨v, hv⟩ := exists_freeBoundary_of_factors_point (X := TopCat.of C) (Y := TopCat.of R)
    j r hr n zC hcC
  refine ⟨freeSimplicialMap (TopCat.toSSet.map (singularSubspaceIncl R)) (n + 2) v, ?_, ?_⟩
  · change _ ∈ Finsupp.supported ℚ ℚ (singularInside R (n + 2))
    rw [← singularSubspaceChain_range]
    exact ⟨v, rfl⟩
  · rw [freeSimplicialMap_boundary, hv,
      freeSimplicialMap_comp_eq j (singularSubspaceIncl R) (singularSubspaceIncl C) rfl]
    exact hzC

theorem exists_thomExcision {Y E : TopCat.{0}} (o : E ⟶ Y) (ho : IsOpenEmbedding o) (V : Set Y)
    (hV : IsOpen V) (hcov : univ ⊆ range o ∪ V) (n : ℕ)
    (z : freeSimplicialChain (TopCat.toSSet.obj Y) (n + 1))
    (hz : freeSimplicialBoundary (TopCat.toSSet.obj Y) n z = 0) :
    ∃ e : freeSimplicialChain (TopCat.toSSet.obj E) (n + 1),
      freeSimplicialBoundary (TopCat.toSSet.obj E) n e ∈ insideChainDegree (o ⁻¹' V) n ∧
      ∃ zV ∈ insideChainDegree V (n + 1),
        ∃ w : freeSimplicialChain (TopCat.toSSet.obj Y) (n + 2),
          z = freeSimplicialMap (TopCat.toSSet.map o) (n + 1) e + zV +
            freeSimplicialBoundary (TopCat.toSSet.obj Y) (n + 1) w := by
  let Z : relativeSingularDegree (∅ : Set Y) (n + 1) :=
    relativeSingularProject (∅ : Set Y) (n + 1) z
  have hZ1 : Z.1 = z := relativeSingularProject_empty_coe (n + 1) z
  have hD (m : ℕ) (c : relativeSingularDegree (∅ : Set Y) (m + 1)) :
      (chainD (relativeSingularComplex (∅ : Set Y)) (m + 1) m c :
          relativeSingularDegree (∅ : Set Y) m).1 =
        freeSimplicialBoundary (TopCat.toSSet.obj Y) m c.1 := by
    have h₁ : chainD (relativeSingularComplex (∅ : Set Y)) (m + 1) m c =
        relativeSingularProject (∅ : Set Y) m
          (freeSimplicialBoundary (TopCat.toSSet.obj Y) m c.1) := by
      refine (relativeSingularComplex_chainD (∅ : Set Y) m c).trans ?_
      rw [← relativeSingularBoundary_project]
      exact congrArg _ (basisProjection_retract _ c).symm
    exact (congrArg Subtype.val h₁).trans (relativeSingularProject_empty_coe m _)
  have hmem : Z ∈ (relativeInside (∅ : Set Y) (range o ∪ V)).degree (n + 1) := by
    change Z.1 ∈ Finsupp.supported ℚ ℚ (singularInside (range o ∪ V) (n + 1))
    exact (Finsupp.mem_supported ℚ _).mpr fun s _ => (subset_univ _).trans hcov
  have hZc : chainD (relativeSingularComplex (∅ : Set Y)) (n + 1) n Z = 0 := by
    apply Subtype.ext
    exact (hD n Z).trans ((congrArg _ hZ1).trans hz)
  obtain ⟨Z', hZ', hZ'c, w, -, hw⟩ := (smallChains_relativeInside (X := Y) ∅ (range o) V
    ho.isOpen_range hV).lift (n + 1) Z hmem hZc
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hZ'
  change relativeSingularDegree (∅ : Set Y) (n + 1) at a b
  change relativeSingularDegree (∅ : Set Y) (n + 2) at w
  have hrange := (relativePairDegreeMap_inside (X := Y) (Y := E) o ho.isEmbedding ∅ ∅
    (fun _ => Iff.rfl) (n + 1)).2
  have har : a ∈ LinearMap.range (relativePairDegreeMap o ∅ ∅ (n + 1)) := by
    rw [hrange]
    exact ha
  obtain ⟨e', he'⟩ := har
  have hae : a.1 = freeSimplicialMap (TopCat.toSSet.map o) (n + 1) e'.1 := by
    have h : relativePairDegreeMap o ∅ ∅ (n + 1) e' =
        relativeSingularProject (∅ : Set Y) (n + 1)
          (freeSimplicialMap (TopCat.toSSet.map o) (n + 1) e'.1) := by
      refine (congrArg (relativePairDegreeMap o ∅ ∅ (n + 1))
        (basisProjection_retract (singularInside (∅ : Set E) (n + 1)) e').symm).trans ?_
      exact relativePairDegreeMap_project o ∅ ∅ (mapsTo_empty _ _) (n + 1) e'.1
    rw [← he', h, relativeSingularProject_empty_coe]
  have hzdec : z = a.1 + b.1 + freeSimplicialBoundary (TopCat.toSSet.obj Y) (n + 1) w.1 := by
    have h := congrArg Subtype.val hw
    change (chainD (relativeSingularComplex (∅ : Set Y)) (n + 2) (n + 1) w :
      relativeSingularDegree (∅ : Set Y) (n + 1)).1 = Z.1 - Z'.1 at h
    rw [hD (n + 1) w, hZ1] at h
    have hab' : Z'.1 = a.1 + b.1 := (congrArg Subtype.val hab).symm
    rw [h, hab']
    abel
  refine ⟨e'.1, ?_, b.1, hb, w.1, ?_⟩
  · have hbV : b.1 ∈ insideChainDegree V (n + 1) := hb
    have hsum : freeSimplicialBoundary (TopCat.toSSet.obj Y) n a.1 +
        freeSimplicialBoundary (TopCat.toSSet.obj Y) n b.1 = 0 := by
      have h := congrArg (freeSimplicialBoundary (TopCat.toSSet.obj Y) n) hzdec
      have hdd : freeSimplicialBoundary (TopCat.toSSet.obj Y) n
          (freeSimplicialBoundary (TopCat.toSSet.obj Y) (n + 1) w.1) = 0 :=
        freeSimplicialBoundary_sq_zero (TopCat.toSSet.obj Y) n w.1
      rw [hz, map_add, map_add, hdd, add_zero] at h
      exact h.symm
    refine (freeSimplicialMap_inside_iff o ho.injective V n _).mp ?_
    rw [← freeSimplicialMap_boundary, ← hae, eq_neg_of_add_eq_zero_left hsum]
    exact neg_mem (singularBoundary_preserves_inside V n b.1 hbV)
  · rw [← hae]
    exact hzdec

theorem exists_thomSpace_lift {Y Y' E E' : TopCat.{0}} (o : E ⟶ Y) (o' : E' ⟶ Y')
    (ho' : Function.Injective o') (T : Y' ⟶ Y) (f : E' ⟶ E) (hT : o' ≫ T = f ≫ o)
    (V : Set Y) (V' : Set Y') (hTV : MapsTo T V' V) (hfA : MapsTo f (o' ⁻¹' V') (o ⁻¹' V))
    (n : ℕ)
    (hV : ∀ u : freeSimplicialChain (TopCat.toSSet.obj Y) (n + 2),
      u ∈ insideChainDegree V (n + 2) →
      freeSimplicialBoundary (TopCat.toSSet.obj Y) (n + 1) u = 0 →
      ∃ v : freeSimplicialChain (TopCat.toSSet.obj Y) (n + 3),
        freeSimplicialBoundary (TopCat.toSSet.obj Y) (n + 2) v = u)
    (hV' : ∀ u : freeSimplicialChain (TopCat.toSSet.obj Y') (n + 1),
      u ∈ insideChainDegree V' (n + 1) →
      freeSimplicialBoundary (TopCat.toSSet.obj Y') n u = 0 →
      ∃ v ∈ insideChainDegree V' (n + 2),
        freeSimplicialBoundary (TopCat.toSSet.obj Y') (n + 1) v = u)
    (z : freeSimplicialChain (TopCat.toSSet.obj Y) (n + 2))
    (hz : freeSimplicialBoundary (TopCat.toSSet.obj Y) (n + 1) z = 0)
    (e : freeSimplicialChain (TopCat.toSSet.obj E) (n + 2))
    (zV : freeSimplicialChain (TopCat.toSSet.obj Y) (n + 2))
    (hzV : zV ∈ insideChainDegree V (n + 2))
    (w : freeSimplicialChain (TopCat.toSSet.obj Y) (n + 3))
    (hzw : z = freeSimplicialMap (TopCat.toSSet.map o) (n + 2) e + zV +
      freeSimplicialBoundary (TopCat.toSSet.obj Y) (n + 2) w)
    (z' : relativeSingularDegree (o' ⁻¹' V') (n + 2))
    (hz' : chainD (relativeSingularComplex (o' ⁻¹' V')) (n + 2) (n + 1) z' = 0)
    (u : relativeSingularDegree (o ⁻¹' V) (n + 3))
    (hu : chainD (relativeSingularComplex (o ⁻¹' V)) (n + 3) (n + 2) u =
      relativePairDegreeMap f (o' ⁻¹' V') (o ⁻¹' V) (n + 2) z' -
        relativeSingularProject (o ⁻¹' V) (n + 2) e) :
    ∃ c : freeSimplicialChain (TopCat.toSSet.obj Y') (n + 2),
      freeSimplicialBoundary (TopCat.toSSet.obj Y') (n + 1) c = 0 ∧
      ∃ v : freeSimplicialChain (TopCat.toSSet.obj Y) (n + 3),
        freeSimplicialBoundary (TopCat.toSSet.obj Y) (n + 2) v =
          freeSimplicialMap (TopCat.toSSet.map T) (n + 2) c - z := by
  let e₀ := z'.1
  have hinside (X : TopCat.{0}) (S : Set X) (m : ℕ)
      (c : freeSimplicialChain (TopCat.toSSet.obj X) m)
      (hc : relativeSingularProject S m c = 0) : c ∈ insideChainDegree S m := by
    have h := basisProjection_difference_inside (singularInside S m) c
    rw [show basisProjection (singularInside S m) c = 0 from hc] at h
    change c - 0 ∈ insideChainDegree S m at h
    rwa [sub_zero] at h
  have he₀ : relativeSingularProject (o' ⁻¹' V') (n + 2) e₀ = z' :=
    basisProjection_retract (singularInside (o' ⁻¹' V') (n + 2)) z'
  have hbd : freeSimplicialBoundary (TopCat.toSSet.obj E') (n + 1) e₀ ∈
      insideChainDegree (o' ⁻¹' V') (n + 1) := by
    refine hinside _ _ _ _ ?_
    rw [← relativeSingularBoundary_project, he₀, ← relativeSingularComplex_chainD]
    exact hz'
  have hbd' : freeSimplicialBoundary (TopCat.toSSet.obj Y') (n + 1)
      (freeSimplicialMap (TopCat.toSSet.map o') (n + 2) e₀) ∈ insideChainDegree V' (n + 1) := by
    rw [freeSimplicialMap_boundary]
    exact (freeSimplicialMap_inside_iff o' ho' V' (n + 1) _).mpr hbd
  have hdd (X : TopCat.{0}) (m : ℕ) (c : freeSimplicialChain (TopCat.toSSet.obj X) (m + 2)) :
      freeSimplicialBoundary (TopCat.toSSet.obj X) m
        (freeSimplicialBoundary (TopCat.toSSet.obj X) (m + 1) c) = 0 :=
    freeSimplicialBoundary_sq_zero (TopCat.toSSet.obj X) m c
  obtain ⟨v', hv'V, hv'⟩ := hV' _ hbd' (hdd _ _ _)
  let c := freeSimplicialMap (TopCat.toSSet.map o') (n + 2) e₀ - v'
  have hc : freeSimplicialBoundary (TopCat.toSSet.obj Y') (n + 1) c = 0 := by
    change freeSimplicialBoundary (TopCat.toSSet.obj Y') (n + 1)
      (freeSimplicialMap (TopCat.toSSet.map o') (n + 2) e₀ - v') = 0
    rw [map_sub, hv', sub_self]
  refine ⟨c, hc, ?_⟩
  change relativeSingularDegree (o ⁻¹' V) (n + 3) at u
  let a := freeSimplicialMap (TopCat.toSSet.map f) (n + 2) e₀ - e -
    freeSimplicialBoundary (TopCat.toSSet.obj E) (n + 2) u.1
  have ha : a ∈ insideChainDegree (o ⁻¹' V) (n + 2) := by
    refine hinside _ _ _ _ ?_
    have h1 : relativeSingularProject (o ⁻¹' V) (n + 2)
        (freeSimplicialMap (TopCat.toSSet.map f) (n + 2) e₀) =
          relativePairDegreeMap f (o' ⁻¹' V') (o ⁻¹' V) (n + 2) z' := by
      rw [← relativePairDegreeMap_project f _ _ hfA, he₀]
    have h2 : relativeSingularProject (o ⁻¹' V) (n + 2)
        (freeSimplicialBoundary (TopCat.toSSet.obj E) (n + 2) u.1) =
          relativePairDegreeMap f (o' ⁻¹' V') (o ⁻¹' V) (n + 2) z' -
            relativeSingularProject (o ⁻¹' V) (n + 2) e := by
      rw [← relativeSingularBoundary_project,
        show relativeSingularProject (o ⁻¹' V) (n + 3) u.1 = u from
          basisProjection_retract (singularInside (o ⁻¹' V) (n + 3)) u,
        ← relativeSingularComplex_chainD]
      exact hu
    change relativeSingularProject (o ⁻¹' V) (n + 2)
      (freeSimplicialMap (TopCat.toSSet.map f) (n + 2) e₀ - e -
        freeSimplicialBoundary (TopCat.toSSet.obj E) (n + 2) u.1) = 0
    rw [map_sub, map_sub, h1, h2, sub_self]
  let oa := freeSimplicialMap (TopCat.toSSet.map o) (n + 2) a
  have hoa : oa ∈ insideChainDegree V (n + 2) := by
    refine Finsupp.supported_mono ?_ (show oa ∈ insideChainDegree V (n + 2) from ?_)
    · exact subset_rfl
    have h : a ∈ insideChainDegree (o ⁻¹' V) (n + 2) := ha
    change freeSimplicialMap (TopCat.toSSet.map o) (n + 2) a ∈
      Finsupp.supported ℚ ℚ (singularInside V (n + 2))
    refine linearMap_preserves_supported _ _ _ (fun s hs r => ?_) a h
    rw [freeSimplicialMap_single]
    refine Finsupp.single_mem_supported ℚ r ?_
    rintro _ ⟨t, rfl⟩
    exact hs ⟨t, rfl⟩
  have hTv : freeSimplicialMap (TopCat.toSSet.map T) (n + 2) v' ∈ insideChainDegree V (n + 2) := by
    refine linearMap_preserves_supported _ _ _ (fun s hs r => ?_) v' hv'V
    rw [freeSimplicialMap_single]
    refine Finsupp.single_mem_supported ℚ r ?_
    rintro _ ⟨t, rfl⟩
    exact hTV (hs ⟨t, rfl⟩)
  let d := oa - freeSimplicialMap (TopCat.toSSet.map T) (n + 2) v' - zV
  have hd : d ∈ insideChainDegree V (n + 2) := sub_mem (sub_mem hoa hTv) hzV
  let ou := freeSimplicialMap (TopCat.toSSet.map o) (n + 3) u.1
  have hsq : freeSimplicialMap (TopCat.toSSet.map T) (n + 2)
      (freeSimplicialMap (TopCat.toSSet.map o') (n + 2) e₀) =
        freeSimplicialMap (TopCat.toSSet.map o) (n + 2)
          (freeSimplicialMap (TopCat.toSSet.map f) (n + 2) e₀) := by
    rw [freeSimplicialMap_comp_eq o' T (o' ≫ T) rfl, freeSimplicialMap_comp_eq f o (o' ≫ T) hT.symm]
  have key : freeSimplicialMap (TopCat.toSSet.map T) (n + 2) c - z =
      d + freeSimplicialBoundary (TopCat.toSSet.obj Y) (n + 2) (ou - w) := by
    have h1 : freeSimplicialMap (TopCat.toSSet.map T) (n + 2) c =
        freeSimplicialMap (TopCat.toSSet.map o) (n + 2)
          (freeSimplicialMap (TopCat.toSSet.map f) (n + 2) e₀) -
          freeSimplicialMap (TopCat.toSSet.map T) (n + 2) v' := by
      change freeSimplicialMap (TopCat.toSSet.map T) (n + 2)
        (freeSimplicialMap (TopCat.toSSet.map o') (n + 2) e₀ - v') = _
      rw [map_sub, hsq]
    have h2 : freeSimplicialMap (TopCat.toSSet.map o) (n + 2)
        (freeSimplicialMap (TopCat.toSSet.map f) (n + 2) e₀) =
          oa + freeSimplicialMap (TopCat.toSSet.map o) (n + 2) e +
            freeSimplicialBoundary (TopCat.toSSet.obj Y) (n + 2) ou := by
      change _ = freeSimplicialMap (TopCat.toSSet.map o) (n + 2) a + _ +
        freeSimplicialBoundary (TopCat.toSSet.obj Y) (n + 2)
          (freeSimplicialMap (TopCat.toSSet.map o) (n + 3) u.1)
      rw [freeSimplicialMap_boundary, ← map_add, ← map_add]
      refine congrArg _ ?_
      change _ = freeSimplicialMap (TopCat.toSSet.map f) (n + 2) e₀ - e -
        freeSimplicialBoundary (TopCat.toSSet.obj E) (n + 2) u.1 + e +
          freeSimplicialBoundary (TopCat.toSSet.obj E) (n + 2) u.1
      abel
    rw [h1, h2, hzw, map_sub]
    change _ = oa - freeSimplicialMap (TopCat.toSSet.map T) (n + 2) v' - zV + _
    abel
  have hdc : freeSimplicialBoundary (TopCat.toSSet.obj Y) (n + 1) d = 0 := by
    have h := congrArg (freeSimplicialBoundary (TopCat.toSSet.obj Y) (n + 1)) key
    rw [map_sub, map_add, freeSimplicialMap_boundary, hc, map_zero, hz, sub_zero,
      hdd Y (n + 1) (ou - w), add_zero] at h
    exact h.symm
  obtain ⟨t, ht⟩ := hV d hd hdc
  refine ⟨t + (ou - w), ?_⟩
  rw [map_add, ht, key]

end Novikov
