module

public import Novikov.LocalSingularChains
public import Novikov.TransverseAdBoundary
public import Novikov.TransverseSimplex
public import Novikov.TransverseAdModelComparison

@[expose] public section

noncomputable section

open Set Function CategoryTheory CategoryTheory.Limits Opposite OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains OAI.Analysis
open scoped Simplicial Classical

namespace Novikov

variable {m : ℕ}

def faceSum (J : Finset (Fin (m+1))) (x : Simplex m) : ℝ := ∑ i ∈ J, x.1 i

def faceScale (J : Finset (Fin (m+1))) (x : Simplex m) (t : ℝ) (j : Fin (m+1)) : ℝ :=
  if j ∈ J then t * x.1 j else x.1 j * ((1 - t * faceSum J x) / (1 - faceSum J x))

theorem faceSum_nonneg (J : Finset (Fin (m+1))) (x : Simplex m) : 0 ≤ faceSum J x :=
  Finset.sum_nonneg fun i _ => x.2.1 i

theorem faceScale_mem (J : Finset (Fin (m+1))) (x : Simplex m) (t : unitInterval)
    (h : faceSum J x < 1) :
    faceScale J x t ∈ OAI.Analysis.FunctionSimplex.stdSimplex ℝ (Fin (m+1)) := by
  have h₀ := faceSum_nonneg J x
  have ht : (t : ℝ) * faceSum J x ≤ faceSum J x := mul_le_of_le_one_left h₀ t.2.2
  refine ⟨fun j => ?_, ?_⟩
  · unfold faceScale
    split_ifs
    · exact mul_nonneg t.2.1 (x.2.1 j)
    · exact mul_nonneg (x.2.1 j) (div_nonneg (by linarith) (by linarith))
  · have hJ : ∑ j ∈ J, faceScale J x t j = t * faceSum J x := by
      rw [faceSum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj => ite_eq_left hj
    have hc : ∑ j ∈ Jᶜ, faceScale J x t j = 1 - t * faceSum J x := by
      have hx : ∑ j ∈ Jᶜ, x.1 j = 1 - faceSum J x := by
        rw [eq_sub_iff_add_eq, add_comm, faceSum, Finset.sum_add_sum_compl]
        exact x.2.2
      rw [Finset.sum_congr rfl fun j hj => show faceScale J x t j =
        x.1 j * ((1 - t * faceSum J x) / (1 - faceSum J x)) from
          ite_eq_right (Finset.mem_compl.mp hj), ← Finset.sum_mul, hx,
        mul_div_cancel₀ _ (by linarith : (1 : ℝ) - faceSum J x ≠ 0)]
    rw [← Finset.sum_add_sum_compl J, hJ, hc]
    ring

def faceMove (J : Finset (Fin (m+1))) (x : Simplex m) (t : unitInterval)
    (h : faceSum J x < 1) : Simplex m :=
  ⟨faceScale J x t, faceScale_mem J x t h⟩

theorem faceSum_faceMove (J : Finset (Fin (m+1))) (x : Simplex m) (t : unitInterval)
    (h : faceSum J x < 1) : faceSum J (faceMove J x t h) = t * faceSum J x := by
  conv_rhs => rw [faceSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => ite_eq_left hj

theorem faceMove_of_zero (J : Finset (Fin (m+1))) (x : Simplex m) (t : unitInterval)
    (h : faceSum J x < 1) (hx : ∀ i ∈ J, x.1 i = 0) : faceMove J x t h = x := by
  have hs : faceSum J x = 0 := Finset.sum_eq_zero hx
  refine Subtype.ext (funext fun j => ?_)
  change faceScale J x t j = x.1 j
  unfold faceScale
  split_ifs with hj
  · rw [hx j hj, mul_zero]
  · simp [hs]

theorem faceMove_one (J : Finset (Fin (m+1))) (x : Simplex m) (h : faceSum J x < 1) :
    faceMove J x 1 h = x := by
  refine Subtype.ext (funext fun j => ?_)
  change faceScale J x 1 j = x.1 j
  unfold faceScale
  split_ifs
  · exact one_mul _
  · rw [one_mul, div_self (by linarith : (1 : ℝ) - faceSum J x ≠ 0), mul_one]

theorem faceProject_apply {α : Type*} {τ : Simplex m → α} {ε : ℝ} (hε : ε ≤ 1)
    (hτ : ∀ (i : Fin (m+1)) (x y : Simplex m), x.1 i < ε → y.1 i = 0 →
      (∀ j, j ≠ i → y.1 j * (1 - x.1 i) = x.1 j) → τ x = τ y)
    (J : Finset (Fin (m+1))) (x : Simplex m) (hs : faceSum J x < ε) :
    τ (faceMove J x 0 (hs.trans_le hε)) = τ x := by
  induction J using Finset.induction generalizing x with
  | empty => rw [faceMove_of_zero ∅ x 0 _ (by simp)]
  | @insert a J ha ih =>
    have hsum : faceSum (insert a J) x = x.1 a + faceSum J x := Finset.sum_insert ha
    have hJ := faceSum_nonneg J x
    have hxa := x.2.1 a
    have ha1 : x.1 a < ε := by linarith
    have h1 : faceSum {a} x < 1 := by
      rw [faceSum, Finset.sum_singleton]
      linarith
    let y := faceMove {a} x 0 h1
    have hpos : (0 : ℝ) < 1 - x.1 a := by linarith
    have hya : y.1 a = 0 := by
      change faceScale {a} x 0 a = 0
      simp [faceScale]
    have hy : ∀ j, j ≠ a → y.1 j = x.1 j / (1 - x.1 a) := fun j hj => by
      change faceScale {a} x 0 j = _
      simp [faceScale, hj, faceSum, div_eq_mul_inv]
    have hτy : τ x = τ y := hτ a x y ha1 hya fun j hj => by
      rw [hy j hj, div_mul_cancel₀ _ hpos.ne']
    have hsy : faceSum J y = faceSum J x / (1 - x.1 a) := by
      rw [faceSum, faceSum, Finset.sum_div]
      exact Finset.sum_congr rfl fun j hj => hy j fun e => ha (e ▸ hj)
    have hsy' : faceSum J y < ε := by
      rw [hsy, div_lt_iff₀ hpos]
      have : ε * x.1 a ≤ x.1 a := mul_le_of_le_one_left hxa hε
      nlinarith
    rw [hτy, ← ih y hsy']
    refine congrArg τ (Subtype.ext (funext fun j => ?_))
    change faceScale (insert a J) x 0 j = faceScale J y 0 j
    unfold faceScale
    by_cases hj : j = a
    · subst hj
      simp [ha, hya]
    by_cases hjJ : j ∈ J
    · simp [hjJ]
    rw [ite_eq_right (by simp [hj, hjJ]), ite_eq_right hjJ, hy j hj, hsy, hsum]
    have hne : (1 : ℝ) - x.1 a - faceSum J x ≠ 0 := by
      intro e
      linarith
    have hne' : (1 : ℝ) - (x.1 a + faceSum J x) ≠ 0 := fun e => hne (by linarith)
    have hb : (1 : ℝ) - faceSum J x / (1 - x.1 a) =
        (1 - x.1 a - faceSum J x) / (1 - x.1 a) := by
      rw [sub_div, div_self hpos.ne']
    rw [hb]
    simp only [zero_mul, sub_zero]
    field_simp
    ring

theorem faceMove_apply {α : Type*} {τ : Simplex m → α} {ε : ℝ} (hε : ε ≤ 1)
    (hτ : ∀ (i : Fin (m+1)) (x y : Simplex m), x.1 i < ε → y.1 i = 0 →
      (∀ j, j ≠ i → y.1 j * (1 - x.1 i) = x.1 j) → τ x = τ y)
    (J : Finset (Fin (m+1))) (x : Simplex m) (t : unitInterval) (hs : faceSum J x < ε) :
    τ (faceMove J x t (hs.trans_le hε)) = τ x := by
  have h₀ := faceSum_nonneg J x
  have h1 : faceSum J x < 1 := hs.trans_le hε
  have ht : (t : ℝ) * faceSum J x ≤ faceSum J x := mul_le_of_le_one_left h₀ t.2.2
  have hs' : faceSum J (faceMove J x t h1) < ε := by
    rw [faceSum_faceMove]
    exact ht.trans_lt hs
  rw [← faceProject_apply hε hτ J _ hs', ← faceProject_apply hε hτ J x hs]
  refine congrArg τ (Subtype.ext (funext fun j => ?_))
  change faceScale J (faceMove J x t h1) 0 j = faceScale J x 0 j
  by_cases hj : j ∈ J
  · simp [faceScale, hj]
  have hj' : (faceMove J x t h1).1 j =
      x.1 j * ((1 - t * faceSum J x) / (1 - faceSum J x)) := ite_eq_right hj
  have hA : (1 : ℝ) - t * faceSum J x ≠ 0 := by
    intro e
    linarith
  have hB : (1 : ℝ) - faceSum J x ≠ 0 := by
    intro e
    linarith
  rw [faceScale, faceScale, ite_eq_right hj, ite_eq_right hj, faceSum_faceMove, hj']
  simp only [zero_mul, sub_zero]
  field_simp

theorem moduleCat_quasiIso_of_lift {R : Type} [CommRing R] {S T : ShortComplex (ModuleCat.{0} R)}
    (φ : S ⟶ T)
    (hs : ∀ z : T.X₂, T.g z = 0 → ∃ a : S.X₂, S.g a = 0 ∧ ∃ b : T.X₁, T.f b = z - φ.τ₂ a)
    (hi : ∀ a : S.X₂, S.g a = 0 → (∃ b : T.X₁, T.f b = φ.τ₂ a) → ∃ c : S.X₁, S.f c = a) :
    ShortComplex.QuasiIso φ := by
  let h₁ := S.moduleCatLeftHomologyData
  let h₂ := T.moduleCatLeftHomologyData
  rw [ShortComplex.quasiIso_iff_isIso_leftHomologyMap' φ h₁ h₂, ConcreteCategory.isIso_iff_bijective]
  have key : ∀ a : LinearMap.ker S.g.hom, ∃ b : LinearMap.ker T.g.hom, b.1 = φ.τ₂ a.1 ∧
      (ShortComplex.leftHomologyMap' φ h₁ h₂).hom (Submodule.Quotient.mk a) =
        Submodule.Quotient.mk b := by
    intro a
    refine ⟨(ShortComplex.cyclesMap' φ h₁ h₂).hom a, ?_, ?_⟩
    · exact ConcreteCategory.congr_hom (ShortComplex.cyclesMap'_i φ h₁ h₂) a
    · exact ConcreteCategory.congr_hom (ShortComplex.leftHomologyπ_naturality' φ h₁ h₂) a
  refine ⟨(injective_iff_map_eq_zero (ShortComplex.leftHomologyMap' φ h₁ h₂).hom).mpr
    fun x hx => ?_, fun y => ?_⟩
  · obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, hb, e⟩ := key a
    obtain ⟨c, hc⟩ := (Submodule.Quotient.mk_eq_zero _).mp (e.symm.trans hx)
    obtain ⟨c', hc'⟩ := hi a.1 a.2 ⟨c, (congrArg Subtype.val hc).trans hb⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨c', Subtype.ext hc'⟩
  · obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨a, ha, b, hab⟩ := hs z.1 z.2
    obtain ⟨b', hb', e⟩ := key ⟨a, ha⟩
    refine ⟨Submodule.Quotient.mk ⟨a, ha⟩, e.trans ((Submodule.Quotient.eq _).mpr ⟨-b, ?_⟩)⟩
    refine Subtype.ext ?_
    change T.f (-b) = b'.1 - z.1
    rw [map_neg, hab, hb']
    exact neg_sub _ _

section Transfer

variable {Y : Type} [TopologicalSpace Y] {Z : Type} [TopologicalSpace Z] (f : C(Z, Y)) (y : Y)

def pathFiber : FundamentalGroupoid Y ⥤ ModuleCat.{0} ℂ where
  obj z := ModuleCat.of ℂ (pathObj y ⟶ pathObj z.as)
  map {a b} γ := ModuleCat.ofHom (X := pathObj y ⟶ pathObj a.as) (Y := pathObj y ⟶ pathObj b.as)
    (CategoryTheory.Linear.rightComp ℂ (pathObj y) (pathHom γ))
  map_id z := by
    refine ModuleCat.hom_ext (LinearMap.ext fun g : pathObj y ⟶ pathObj z.as => ?_)
    change g ≫ pathHom (Path.Homotopic.Quotient.refl z.as) = g
    rw [pathHom_refl, Category.comp_id]
  map_comp {a b c} γ δ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun g : pathObj y ⟶ pathObj a.as => ?_)
    change g ≫ pathHom (Path.Homotopic.Quotient.trans γ δ) = (g ≫ pathHom γ) ≫ pathHom δ
    rw [pathHom_trans, Category.assoc]

abbrev localSystem : FundamentalGroupoid Z ⥤ ModuleCat.{0} ℂ :=
  FundamentalGroupoid.map f ⋙ pathFiber y

variable (P : CoverSieve Z) (𝒜 : Set (Set Z))
  (hP : ∀ p σ, P.mem p σ ↔ LocalChains.Mem 𝒜 σ)

include hP in
theorem exists_sieve_equiv (p : ℕ) :
    ∃ e : LocalChains.suppChains (localSystem f y) 𝒜 p ≃ₗ[ℂ] (sieveObj f P p).obj (op ⟨y⟩),
      ∀ (σ : C(Simplex p, Z)) (hσ : P.mem p σ)
        (c : (localSystem f y).obj ⟨σ (vertex 0)⟩),
        e ⟨LocalChains.single (localSystem f y) σ c,
            LocalChains.single_mem _ ((hP p σ).mp hσ) c⟩ =
          (sieveInclusion f P ⟨σ, hσ⟩).app (op ⟨y⟩) c := by
  let E := (evaluation (FundamentalGroupoid Y)ᵒᵖ (ModuleCat.{0} ℂ)).obj (op ⟨y⟩)
  let inc : ∀ σ : C(Simplex p, Z), P.mem p σ →
      (localSystem f y).obj ⟨σ (vertex 0)⟩ →ₗ[ℂ] (sieveObj f P p).obj (op ⟨y⟩) :=
    fun σ h => ((sieveInclusion f P ⟨σ, h⟩).app (op ⟨y⟩)).hom
  let ev : LocalChains.Chain (localSystem f y) p →ₗ[ℂ] (sieveObj f P p).obj (op ⟨y⟩) :=
    DFinsupp.lsum ℕ fun σ => if h : P.mem p σ then inc σ h else 0
  have ev_single : ∀ (σ : C(Simplex p, Z)) (hσ : P.mem p σ)
      (c : (localSystem f y).obj ⟨σ (vertex 0)⟩),
      ev (LocalChains.single (localSystem f y) σ c) =
        (sieveInclusion f P ⟨σ, hσ⟩).app (op ⟨y⟩) c := fun σ hσ c => by
    refine (DFinsupp.lsum_single ..).trans ?_
    rw [dite_eq_left hσ]
    rfl
  have hc := isColimitOfPreserves E
    (colimit.isColimit (Discrete.functor fun σ : {σ : C(Simplex p, Z) // P.mem p σ} =>
      coverComponent f σ.1))
  let leg : ∀ σ : {σ : C(Simplex p, Z) // P.mem p σ},
      E.obj (coverComponent f σ.1) ⟶
        ModuleCat.of ℂ (LocalChains.suppChains (localSystem f y) 𝒜 p) := fun σ =>
    ModuleCat.ofHom (X := pathObj y ⟶ pathObj (f (σ.1 (vertex 0))))
      (LinearMap.codRestrict (LocalChains.suppChains (localSystem f y) 𝒜 p)
        (DFinsupp.lsingle (M := fun τ : C(Simplex p, Z) =>
          (localSystem f y).obj ⟨τ (vertex 0)⟩) σ.1)
        fun c => LocalChains.single_mem (localSystem f y) ((hP p σ.1).mp σ.2) c)
  let π : E.obj (sieveObj f P p) ⟶
      ModuleCat.of ℂ (LocalChains.suppChains (localSystem f y) 𝒜 p) :=
    hc.desc ⟨_, Discrete.natTrans fun σ => leg σ.as⟩
  have hπ : ∀ (σ : {σ : C(Simplex p, Z) // P.mem p σ})
      (c : (localSystem f y).obj ⟨σ.1 (vertex 0)⟩),
      π ((sieveInclusion f P σ).app (op ⟨y⟩) c) =
        ⟨LocalChains.single (localSystem f y) σ.1 c,
          LocalChains.single_mem _ ((hP p σ.1).mp σ.2) c⟩ := fun σ c =>
    ConcreteCategory.congr_hom (hc.fac ⟨_, Discrete.natTrans fun σ => leg σ.as⟩ ⟨σ⟩) c
  have h₁ : ∀ x ∈ LocalChains.suppChains (localSystem f y) 𝒜 p, (π (ev x)).1 = x := by
    intro x hx
    exact LocalChains.suppChains_le (localSystem f y)
      (M := LinearMap.eqLocus ((Submodule.subtype _).comp (π.hom.comp ev)) LinearMap.id)
      (fun σ hσ c => by
        have hσ' := (hP p σ).mpr hσ
        change (π (ev (LocalChains.single (localSystem f y) σ c))).1 = _
        rw [ev_single σ hσ', hπ ⟨σ, hσ'⟩]
        rfl) hx
  have h₂ : π ≫ ModuleCat.ofHom (ev.comp (Submodule.subtype _)) = 𝟙 _ := by
    refine hc.hom_ext fun ⟨σ⟩ => ?_
    refine ModuleCat.hom_ext (LinearMap.ext fun c => ?_)
    change ev (π ((sieveInclusion f P σ).app (op ⟨y⟩) c)).1 =
      (sieveInclusion f P σ).app (op ⟨y⟩) c
    exact (congrArg (fun w => ev w.1) (hπ σ c)).trans (ev_single σ.1 σ.2 c)
  refine ⟨LinearEquiv.ofLinearMap (ev.comp (Submodule.subtype _)) π.hom ?_ ?_, fun σ hσ c => ?_⟩
  · exact LinearMap.ext fun x => ConcreteCategory.congr_hom h₂ x
  · exact LinearMap.ext fun x => Subtype.ext (h₁ x.1 x.2)
  · exact ev_single σ hσ c

theorem localSystem_tr {p : ℕ} (σ : C(Simplex p, Z)) (a : Simplex p)
    (c : pathObj y ⟶ pathObj (f (σ (vertex 0)))) :
    LocalChains.tr (localSystem f y) σ (vertex 0) a c =
      c ≫ pathHom (singularEdge f σ (vertex 0) a) := by
  have h : LocalChains.homOf (vertex (0 : Fin (p+1))) a =
      Path.Homotopic.Quotient.mk (simplexSegment (vertex 0) a) := LocalChains.hom_eq _ _
  rw [LocalChains.tr, h]
  rfl

include hP in
theorem exists_sieve_chains_equiv :
    ∃ e : ∀ p, LocalChains.suppChains (localSystem f y) 𝒜 p ≃ₗ[ℂ]
        (sieveObj f P p).obj (op ⟨y⟩),
      (∀ p (σ : C(Simplex p, Z)) (hσ : P.mem p σ) (c : (localSystem f y).obj ⟨σ (vertex 0)⟩),
        e p ⟨LocalChains.single (localSystem f y) σ c,
            LocalChains.single_mem _ ((hP p σ).mp hσ) c⟩ =
          (sieveInclusion f P ⟨σ, hσ⟩).app (op ⟨y⟩) c) ∧
      ∀ p (x : LocalChains.suppChains (localSystem f y) 𝒜 (p+1)),
        ((sieveChains f P).d (p+1) p).app (op ⟨y⟩) (e (p+1) x) =
          e p ⟨LocalChains.d (localSystem f y) p x.1,
            (LocalChains.supp (localSystem f y) 𝒜).d_mem x.2⟩ := by
  choose e he using exists_sieve_equiv f y P 𝒜 hP
  refine ⟨e, he, fun p x => ?_⟩
  let D : LocalChains.suppChains (localSystem f y) 𝒜 (p+1) →ₗ[ℂ]
      LocalChains.suppChains (localSystem f y) 𝒜 p :=
    LinearMap.restrict (p := LocalChains.suppChains (localSystem f y) 𝒜 (p+1))
      (q := LocalChains.suppChains (localSystem f y) 𝒜 p) (LocalChains.d (localSystem f y) p)
      fun _ h => (LocalChains.supp (localSystem f y) 𝒜).d_mem h
  let δ := ((((sieveChains f P).d (p+1) p).app (op ⟨y⟩)).hom).comp (e (p+1)).toLinearMap
  have h : ∀ (w : LocalChains.Chain (localSystem f y) (p+1))
      (hw : w ∈ LocalChains.suppChains (localSystem f y) 𝒜 (p+1)),
      δ ⟨w, hw⟩ = e p (D ⟨w, hw⟩) := by
    intro w hw
    have := LocalChains.suppChains_le (localSystem f y) (𝒜 := 𝒜) (p := p+1)
      (M := Submodule.map (Submodule.subtype _)
        (LinearMap.eqLocus δ ((e p).toLinearMap.comp D))) (fun σ hσ c => ?_) hw
    · obtain ⟨v, hv, rfl⟩ := this
      exact hv
    have hσ' := (hP (p+1) σ).mpr hσ
    refine ⟨⟨_, LocalChains.single_mem _ hσ c⟩, ?_, rfl⟩
    have hsd : (sieveChains f P).d (p+1) p =
        ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
          sieveMap f P i.succAbove (Fin.strictMono_succAbove i).monotone :=
      AlgebraicTopology.AlternatingFaceMapComplex.obj_d_eq (sieveSimplicial f P) p
    have hD : D ⟨_, LocalChains.single_mem (localSystem f y) hσ c⟩ =
        ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
          ⟨LocalChains.single (localSystem f y) (σ.comp (facet i))
              (LocalChains.tr (localSystem f y) σ (vertex 0) (facet i (vertex 0)) c),
            LocalChains.single_mem _ (hσ.comp _) _⟩ := by
      refine Subtype.ext ?_
      change LocalChains.d (localSystem f y) p (LocalChains.single (localSystem f y) σ c) = _
      rw [LocalChains.d_single_sum, AddSubmonoidClass.coe_finsetSum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Int.cast_smul_eq_zsmul ℂ ((-1 : ℤ)^i.val)]
      simp
    change ((sieveChains f P).d (p+1) p).app (op ⟨y⟩)
        (e (p+1) ⟨_, LocalChains.single_mem _ hσ c⟩) =
      e p (D ⟨_, LocalChains.single_mem _ hσ c⟩)
    rw [he (p+1) σ hσ' c, hD, map_sum]
    have happ : ∀ z : (sieveObj f P (p+1)).obj (op ⟨y⟩),
        (((sieveChains f P).d (p+1) p).app (op ⟨y⟩)) z =
          ∑ i : Fin (p+2), (-1 : ℤ)^i.val •
            ((sieveMap f P i.succAbove (Fin.strictMono_succAbove i).monotone).app
              (op ⟨y⟩)) z := fun z => by
      let φ : (sieveObj f P (p+1) ⟶ sieveObj f P p) →+ (sieveObj f P p).obj (op ⟨y⟩) :=
        AddMonoidHom.mk' (fun g => (g.app (op ⟨y⟩)) z) fun _ _ => rfl
      refine (congrArg φ hsd).trans ((map_sum φ _ _).trans
        (Finset.sum_congr rfl fun i _ => ?_))
      exact map_zsmul φ _ _
    refine (happ _).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, he p (σ.comp (facet i)) ((hP p _).mpr (hσ.comp _))]
    refine congrArg _ ?_
    have h₂ : sieveInclusion f P ⟨σ, hσ'⟩ ≫
        sieveMap f P i.succAbove (Fin.strictMono_succAbove i).monotone =
          (pathYoneda Y).map (coverEdge f σ i.succAbove) ≫
            sieveInclusion f P ⟨σ.comp (simplexMap i.succAbove),
              P.closed i.succAbove (Fin.strictMono_succAbove i).monotone σ hσ'⟩ :=
      Sigma.ι_comp_desc _ _
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ (op ⟨y⟩)) c).trans ?_
    exact (congrArg (fun w => (sieveInclusion f P ⟨σ.comp (simplexMap i.succAbove),
      P.closed i.succAbove (Fin.strictMono_succAbove i).monotone σ hσ'⟩).app (op ⟨y⟩) w)
      (localSystem_tr f y σ (facet i (vertex 0)) c)).symm
  exact h x.1 x.2

theorem quasiIso_sieveChainsLE (Q : CoverSieve Z) (ℬ : Set (Set Z))
    (hP : ∀ p σ, P.mem p σ ↔ LocalChains.Mem 𝒜 σ)
    (hQ : ∀ p σ, Q.mem p σ ↔ LocalChains.Mem ℬ σ) (h : ∀ p σ, P.mem p σ → Q.mem p σ)
    (le : ∀ y : Y, LocalChains.supp (localSystem f y) 𝒜 ≤ LocalChains.supp (localSystem f y) ℬ)
    (q : ∀ y : Y, (Subcomplex.inclusionOfLE (le y)).QuasiIso) :
    QuasiIso (sieveChainsLE f h) := by
  rw [_root_.quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff' _ (n+1) n (n-1) (by simp) (by cases n <;> simp)]
  let ψ := (HomologicalComplex.shortComplexFunctor' (PathModule Y) (ComplexShape.down ℕ)
    (n+1) n (n-1)).map (sieveChainsLE f h)
  change ShortComplex.QuasiIso ψ
  rw [ShortComplex.quasiIso_iff, NatTrans.isIso_iff_isIso_app]
  rintro ⟨⟨y⟩⟩
  let E := (evaluation (FundamentalGroupoid Y)ᵒᵖ (ModuleCat.{0} ℂ)).obj (op ⟨y⟩)
  obtain ⟨eP, hPs, hPd⟩ := exists_sieve_chains_equiv f y P 𝒜 hP
  obtain ⟨eQ, hQs, hQd⟩ := exists_sieve_chains_equiv f y Q ℬ hQ
  have le' : ∀ p, LocalChains.suppChains (localSystem f y) 𝒜 p ≤
      LocalChains.suppChains (localSystem f y) ℬ p := fun p => le y p
  have hi : ∀ p (x : LocalChains.suppChains (localSystem f y) 𝒜 p),
      ((sieveLE f h p).app (op ⟨y⟩)) (eP p x) = eQ p (Submodule.inclusion (le' p) x) := by
    intro p
    refine LocalChains.suppChains_induction _ (fun x =>
      ((sieveLE f h p).app (op ⟨y⟩)) (eP p x) = eQ p (Submodule.inclusion (le' p) x))
      ?_ (fun a b ha hb => ?_) (fun σ hσ c => ?_)
    · rw [map_zero, map_zero, map_zero, map_zero]
    · rw [map_add, map_add, map_add, map_add, ha, hb]
    have hσ' := (hP p σ).mpr hσ
    rw [hPs p σ hσ' c]
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (sieveInclusion_LE f h ⟨σ, hσ'⟩) (op ⟨y⟩)) c).trans ?_
    exact (hQs p σ (h p σ hσ') c).symm
  have hcP : ∀ p (x : LocalChains.suppChains (localSystem f y) 𝒜 p),
      LocalChains.IsCycle (localSystem f y) p x.1 →
        ((sieveChains f P).d p (p-1)).app (op ⟨y⟩) (eP p x) = 0 := by
    intro p x hx
    cases p with
    | zero =>
      rw [(sieveChains f P).shape 0 (0-1) (by simp)]
      rfl
    | succ p =>
      have z : (⟨LocalChains.d (localSystem f y) p x.1,
          (LocalChains.supp (localSystem f y) 𝒜).d_mem x.2⟩ :
            LocalChains.suppChains (localSystem f y) 𝒜 p) = 0 := Subtype.ext hx
      exact (hPd p x).trans ((congrArg (eP p) z).trans (map_zero _))
  have hcP' : ∀ p (x : LocalChains.suppChains (localSystem f y) 𝒜 p),
      ((sieveChains f P).d p (p-1)).app (op ⟨y⟩) (eP p x) = 0 →
        LocalChains.IsCycle (localSystem f y) p x.1 := by
    intro p x hx
    cases p with
    | zero => trivial
    | succ p =>
      exact congrArg Subtype.val ((eP p).map_eq_zero_iff.mp ((hPd p x).symm.trans hx))
  have hcQ : ∀ p (x : LocalChains.suppChains (localSystem f y) ℬ p),
      ((sieveChains f Q).d p (p-1)).app (op ⟨y⟩) (eQ p x) = 0 →
        LocalChains.IsCycle (localSystem f y) p x.1 := by
    intro p x hx
    cases p with
    | zero => trivial
    | succ p =>
      exact congrArg Subtype.val ((eQ p).map_eq_zero_iff.mp ((hQd p x).symm.trans hx))
  let S := (sieveChains f P).sc' (n+1) n (n-1)
  let T := (sieveChains f Q).sc' (n+1) n (n-1)
  have key : ShortComplex.QuasiIso (E.mapShortComplex.map ψ) := by
    refine moduleCat_quasiIso_of_lift _ (fun z hz => ?_) (fun a ha hb => ?_)
    · change (sieveObj f Q n).obj (op ⟨y⟩) at z
      change ((sieveChains f Q).d n (n-1)).app (op ⟨y⟩) z = 0 at hz
      let w := (eQ n).symm z
      have hwz : eQ n w = z := (eQ n).apply_symm_apply z
      have hw := hcQ n w (by rw [hwz]; exact hz)
      obtain ⟨x, hx, hxc, b, hb, e⟩ :=
        LocalChains.exists_cycle_of_quasiIso _ (le y) (q y) w.2 hw
      refine ⟨eP n ⟨x, hx⟩, hcP n ⟨x, hx⟩ hxc, -(eQ (n+1) ⟨b, hb⟩), ?_⟩
      let t : (sieveObj f Q n).obj (op ⟨y⟩) :=
        ((sieveLE f h n).app (op ⟨y⟩)) (eP n ⟨x, hx⟩)
      have ht : t = eQ n (Submodule.inclusion (le' n) ⟨x, hx⟩) := hi n ⟨x, hx⟩
      change ((sieveChains f Q).d (n+1) n).app (op ⟨y⟩) (-(eQ (n+1) ⟨b, hb⟩)) = z - t
      have hb' : (⟨LocalChains.d (localSystem f y) n b,
          (LocalChains.supp (localSystem f y) ℬ).d_mem hb⟩ :
            LocalChains.suppChains (localSystem f y) ℬ n) =
          Submodule.inclusion (le' n) ⟨x, hx⟩ - w := Subtype.ext e
      refine (map_neg _ _).trans ?_
      refine (congrArg Neg.neg ((hQd n ⟨b, hb⟩).trans (congrArg (eQ n) hb'))).trans ?_
      rw [map_sub, ← ht, hwz]
      exact neg_sub _ _
    · change (sieveObj f P n).obj (op ⟨y⟩) at a
      change ((sieveChains f P).d n (n-1)).app (op ⟨y⟩) a = 0 at ha
      obtain ⟨b, hb⟩ := hb
      change (sieveObj f Q (n+1)).obj (op ⟨y⟩) at b
      change ((sieveChains f Q).d (n+1) n).app (op ⟨y⟩) b =
        (sieveLE f h n).app (op ⟨y⟩) a at hb
      let x := (eP n).symm a
      have hxa : eP n x = a := (eP n).apply_symm_apply a
      let b' := (eQ (n+1)).symm b
      have hbb : eQ (n+1) b' = b := (eQ (n+1)).apply_symm_apply b
      have hx := hcP' n x (by rw [hxa]; exact ha)
      have hbd : LocalChains.d (localSystem f y) n b'.1 = x.1 := by
        have e : (⟨LocalChains.d (localSystem f y) n b'.1,
            (LocalChains.supp (localSystem f y) ℬ).d_mem b'.2⟩ :
              LocalChains.suppChains (localSystem f y) ℬ n) =
            Submodule.inclusion (le' n) x := by
          refine (eQ n).injective ((hQd n b').symm.trans ?_)
          rw [hbb, hb, ← hxa]
          exact hi n x
        exact congrArg Subtype.val e
      obtain ⟨c, hc, e⟩ :=
        LocalChains.exists_boundary_of_quasiIso _ (le y) (q y) x.2 hx b'.2 hbd
      refine ⟨eP (n+1) ⟨c, hc⟩, ?_⟩
      change ((sieveChains f P).d (n+1) n).app (op ⟨y⟩) (eP (n+1) ⟨c, hc⟩) = a
      rw [hPd, ← hxa]
      exact congrArg (eP n) (Subtype.ext e)
  have naturality := ShortComplex.mapHomologyIso_hom_naturality ψ E
  have : IsIso (ShortComplex.homologyMap (E.mapShortComplex.map ψ)) := key.isIso
  have : IsIso (E.map (ShortComplex.homologyMap ψ)) := by
    have e : E.map (ShortComplex.homologyMap ψ) =
        ((S.mapHomologyIso E).inv ≫ ShortComplex.homologyMap (E.mapShortComplex.map ψ)) ≫
          (T.mapHomologyIso E).hom := by
      rw [Category.assoc]
      exact ((Iso.eq_inv_comp _).mpr naturality.symm)
    rw [e]
    infer_instance
  exact this

end Transfer

section Faces

variable {q k n : ℕ} {Y : Type} [TopologicalSpace Y] (τ : C(Simplex n, ThomSpace q k Y))

def facetSet (i : Fin (n+1)) : Set (zeroSet τ (𝟙 ⦋n⦌ₛ)) := {z | z.1.1 i = 0}

def edgeSieve : CoverSieve (zeroSet τ (𝟙 ⦋n⦌ₛ)) where
  mem _ σ := Set.range σ ⊆ zeroEdge τ (𝟙 ⦋n⦌ₛ)
  closed θ _ σ h := (Set.range_comp_subset_range (simplexMap θ) σ).trans h

theorem faceSieve_le_edgeSieve {I : Type*} [PartialOrder I] [Fintype I]
    (A : I → Set (zeroSet τ (𝟙 ⦋n⦌ₛ))) (hA : ∀ x, ∃ i, A x ⊆ facetSet τ i) (p : ℕ)
    (σ : C(Simplex p, zeroSet τ (𝟙 ⦋n⦌ₛ))) (hσ : (faceSieve A ⊤).mem p σ) :
    (edgeSieve τ).mem p σ := by
  obtain ⟨x, -, hx⟩ := hσ
  obtain ⟨i, hi⟩ := hA x
  exact fun z hz => ⟨i, hi (hx hz)⟩

theorem quasiIso_faceRetraction (F : FundamentalGroupoid (zeroSet τ (𝟙 ⦋n⦌ₛ)) ⥤ ModuleCat.{0} ℂ)
    {ε δ : ℝ} (hε1 : ε ≤ 1)
    (hprod' : ∀ (i : Fin (n+1)) (x y : Simplex n), x.1 i < ε → y.1 i = 0 →
      (∀ j, j ≠ i → y.1 j * (1 - x.1 i) = x.1 j) → τ x = τ y)
    (hδ : 0 < δ) (hδε : (n+2) * δ = ε) (J : Finset (Fin (n+1))) (hJ : J.Nonempty)
    (h : LocalChains.supp F {⋂ i ∈ J, facetSet τ i} ≤
      LocalChains.supp F {⋂ i ∈ J, (⋃ j, facetSet τ j) ∩ {z | z.1.1 i < δ}}) :
    (Subcomplex.inclusionOfLE h).QuasiIso := by
  have hn : (0 : ℝ) < n+2 := by positivity
  have hpt : Continuous fun z : zeroSet τ (𝟙 ⦋n⦌ₛ) => z.1 := continuous_subtype_val
  have hcoord : ∀ i, Continuous fun z : zeroSet τ (𝟙 ⦋n⦌ₛ) => z.1.1 i := fun i =>
    ((continuous_apply i).comp continuous_subtype_val).comp hpt
  let B : Set (zeroSet τ (𝟙 ⦋n⦌ₛ)) := ⋃ i, facetSet τ i
  let O : Fin (n+1) → Set (zeroSet τ (𝟙 ⦋n⦌ₛ)) := fun i => {z | z.1.1 i < δ}
  have hsmall : ∀ i, facetSet τ i ⊆ O i := fun i z hz => by
    change z.1.1 i < δ
    rw [show z.1.1 i = 0 from hz]
    exact hδ
  have hAU : ∀ i, facetSet τ i ⊆ B ∩ O i := fun i =>
    subset_inter (subset_iUnion (facetSet τ) i) (hsmall i)
  let A' : Set (zeroSet τ (𝟙 ⦋n⦌ₛ)) := ⋂ i ∈ J, facetSet τ i
  let U' : Set (zeroSet τ (𝟙 ⦋n⦌ₛ)) := ⋂ i ∈ J, B ∩ O i
  have hAU' : A' ⊆ U' := iInter₂_mono fun i _ => hAU i
  have hU : ∀ u : U', ∀ i ∈ J, u.1.1.1 i < δ := fun u i hi => (mem_iInter₂.mp u.2 i hi).2
  have hsum : ∀ u : U', faceSum J u.1.1 < ε := fun u => by
    have a : faceSum J u.1.1 ≤ J.card * δ := by
      rw [← nsmul_eq_mul]
      exact Finset.sum_le_card_nsmul _ _ _ fun i hi => (hU u i hi).le
    have b : (J.card : ℝ) < n+2 := by
      have := J.card_le_univ
      rw [Fintype.card_fin] at this
      exact_mod_cast Nat.lt_succ_of_le this
    refine a.trans_lt ?_
    calc (J.card : ℝ) * δ < (n+2) * δ := mul_lt_mul_of_pos_right b hδ
      _ = ε := hδε
  have h1 : ∀ u : U', faceSum J u.1.1 < 1 := fun u => (hsum u).trans_le hε1
  have hzero : ∀ (t : unitInterval) (u : U'),
      faceMove J u.1.1 t (h1 u) ∈ zeroSet τ (𝟙 ⦋n⦌ₛ) := fun t u => by
    have hu : ThomSpace.height (τ u.1.1) = 0 := by
      have a : ThomSpace.height (τ (simplexFace (𝟙 ⦋n⦌ₛ) u.1.1)) = 0 := u.1.2
      rwa [simplexFace_id] at a
    change ThomSpace.height (τ (simplexFace (𝟙 ⦋n⦌ₛ) (faceMove J u.1.1 t (h1 u)))) = 0
    rw [simplexFace_id, faceMove_apply hε1 hprod' J _ t (hsum u)]
    exact hu
  let H : unitInterval × U' → zeroSet τ (𝟙 ⦋n⦌ₛ) := fun z =>
    ⟨faceMove J z.2.1.1 z.1 (h1 z.2), hzero z.1 z.2⟩
  have hc : Continuous H := by
    refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun j => ?_) _) _
    have hx : ∀ i, Continuous fun z : unitInterval × U' => z.2.1.1.1 i := fun i =>
      (hcoord i).comp (continuous_subtype_val.comp continuous_snd)
    have hs : Continuous fun z : unitInterval × U' => faceSum J z.2.1.1 :=
      continuous_finsetSum J fun i _ => hx i
    have ht : Continuous fun z : unitInterval × U' => (z.1 : ℝ) :=
      continuous_subtype_val.comp continuous_fst
    unfold faceScale
    split_ifs
    · exact ht.mul (hx j)
    · exact (hx j).mul ((continuous_const.sub (ht.mul hs)).div (continuous_const.sub hs)
        fun z => (sub_pos.mpr (h1 z.2)).ne')
  have hzeroCoord : ∀ (t : unitInterval) (u : U') (i : Fin (n+1)), u.1.1.1 i = 0 →
      (H (t, u)).1.1 i = 0 := fun t u i hi => by
    change faceScale J u.1.1 t i = 0
    unfold faceScale
    rw [hi]
    split_ifs
    · exact mul_zero _
    · exact zero_mul _
  refine LocalChains.quasiIso_retract F hAU' ⟨H, hc⟩ (fun u => ?_) (fun u => ?_)
    (fun t u => ?_) (fun t u hu => ?_) h
  · exact Subtype.ext (faceMove_one J u.1.1 (h1 u))
  · refine mem_iInter₂.mpr fun i hi => ?_
    change faceScale J u.1.1 0 i = 0
    rw [faceScale, ite_eq_left hi]
    exact zero_mul _
  · obtain ⟨j, hj⟩ := hJ
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (mem_iInter₂.mp u.2 j hj).1
    refine mem_iInter₂.mpr fun i hi => ⟨mem_iUnion.mpr ⟨i₀, hzeroCoord t u i₀ hi₀⟩, ?_⟩
    change faceScale J u.1.1 t i < δ
    rw [faceScale, ite_eq_left hi]
    exact (mul_le_of_le_one_left (u.1.1.2.1 i) t.2.2).trans_lt (hU u i hi)
  · exact Subtype.ext (faceMove_of_zero J u.1.1 t (h1 u)
      fun i hi => mem_iInter₂.mp hu i hi)

theorem quasiIso_supp_facetSet (F : FundamentalGroupoid (zeroSet τ (𝟙 ⦋n⦌ₛ)) ⥤ ModuleCat.{0} ℂ)
    (hτ : IsProductNearFaces τ)
    (h : LocalChains.supp F (facetSet τ '' (Finset.univ : Finset (Fin (n+1)))) ≤
      LocalChains.supp F {⋃ i, facetSet τ i}) : (Subcomplex.inclusionOfLE h).QuasiIso := by
  obtain ⟨ε₀, hε₀, hprod⟩ := hτ
  let ε := min ε₀ 1
  have hε : 0 < ε := lt_min hε₀ one_pos
  have hε1 : ε ≤ 1 := min_le_right _ _
  have hprod' : ∀ (i : Fin (n+1)) (x y : Simplex n), x.1 i < ε → y.1 i = 0 →
      (∀ j, j ≠ i → y.1 j * (1 - x.1 i) = x.1 j) → τ x = τ y := fun i x y h =>
    hprod i x y (h.trans_le (min_le_left _ _))
  let δ := ε / (n+2)
  have hn : (0 : ℝ) < n+2 := by positivity
  have hδ : 0 < δ := div_pos hε hn
  have hpt : Continuous fun z : zeroSet τ (𝟙 ⦋n⦌ₛ) => z.1 := continuous_subtype_val
  have hcoord : ∀ i, Continuous fun z : zeroSet τ (𝟙 ⦋n⦌ₛ) => z.1.1 i := fun i =>
    ((continuous_apply i).comp continuous_subtype_val).comp hpt
  let B : Set (zeroSet τ (𝟙 ⦋n⦌ₛ)) := ⋃ i, facetSet τ i
  let O : Fin (n+1) → Set (zeroSet τ (𝟙 ⦋n⦌ₛ)) := fun i => {z | z.1.1 i < δ}
  have hO : ∀ i, IsOpen (O i) := fun i => isOpen_lt (hcoord i) continuous_const
  have hsmall : ∀ i, facetSet τ i ⊆ O i := fun i z hz => by
    change z.1.1 i < δ
    rw [show z.1.1 i = 0 from hz]
    exact hδ
  have hAU : ∀ i, facetSet τ i ⊆ B ∩ O i := fun i =>
    subset_inter (subset_iUnion (facetSet τ) i) (hsmall i)
  have h₁ : LocalChains.supp F (facetSet τ '' (Finset.univ : Finset (Fin (n+1)))) ≤
      LocalChains.supp F ((fun i => B ∩ O i) '' (Finset.univ : Finset (Fin (n+1)))) :=
    LocalChains.supp_mono F fun _ ⟨i, hi, e⟩ => ⟨_, ⟨i, hi, rfl⟩, e ▸ hAU i⟩
  have h₂ : LocalChains.supp F ((fun i => B ∩ O i) '' (Finset.univ : Finset (Fin (n+1)))) ≤
      LocalChains.supp F {B ∩ ⋃ i ∈ (Finset.univ : Finset (Fin (n+1))), O i} :=
    LocalChains.supp_mono F fun _ ⟨i, hi, e⟩ => ⟨_, rfl, e ▸ inter_subset_inter_right B
      (subset_biUnion_of_mem (u := O) hi)⟩
  have q₂ := LocalChains.quasiIso_cover F Finset.univ B O hO h₂
  have q₁ : (Subcomplex.inclusionOfLE h₁).QuasiIso := by
    refine LocalChains.quasiIso_images F Finset.univ (facetSet τ) (fun i => B ∩ O i) hAU
      (fun J _ hJ h => ?_) h₁
    exact quasiIso_faceRetraction τ F hε1 hprod' hδ (mul_div_cancel₀ _ hn.ne') J hJ h
  have e' : B ∩ ⋃ i ∈ (Finset.univ : Finset (Fin (n+1))), O i = B := by
    refine inter_eq_left.mpr fun z hz => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.mp hz
    exact mem_biUnion (Finset.mem_univ i) (hsmall i hi)
  have e : LocalChains.supp F {⋃ i, facetSet τ i} =
      LocalChains.supp F {B ∩ ⋃ i ∈ (Finset.univ : Finset (Fin (n+1))), O i} :=
    congrArg (fun X => LocalChains.supp F {X}) e'.symm
  have h₃ := h₁.trans h₂
  have q₃ : (Subcomplex.inclusionOfLE h₃).QuasiIso :=
    ClosedCover.quasiIso_inclusionOfLE_trans ℂ h₁ h₂ h₃ q₁ q₂
  exact ClosedCover.quasiIso_inclusionOfLE_congr ℂ rfl e h h₃ q₃

theorem quasiIso_sieveChains_faceSieve (hτ : IsProductNearFaces τ) {I : Type*} [PartialOrder I]
    [Fintype I] (A : I → Set (zeroSet τ (𝟙 ⦋n⦌ₛ))) (hA : ∀ x, ∃ i, A x ⊆ facetSet τ i)
    (hB : ∀ i, (facetSet τ i).Nonempty → ∃ x, facetSet τ i ⊆ A x) :
    QuasiIso (sieveChainsLE (zeroLabel τ (𝟙 ⦋n⦌ₛ))
      (faceSieve_le_edgeSieve τ A hA)) := by
  have le : ∀ y : Y, LocalChains.supp (localSystem (zeroLabel τ (𝟙 ⦋n⦌ₛ)) y)
        (facetSet τ '' (Finset.univ : Finset (Fin (n+1)))) ≤
      LocalChains.supp (localSystem (zeroLabel τ (𝟙 ⦋n⦌ₛ)) y) {⋃ i, facetSet τ i} := fun y =>
    LocalChains.supp_mono _ fun _ ⟨i, _, e⟩ => ⟨_, rfl, e ▸ subset_iUnion (facetSet τ) i⟩
  refine quasiIso_sieveChainsLE (zeroLabel τ (𝟙 ⦋n⦌ₛ)) (faceSieve A ⊤)
    (facetSet τ '' (Finset.univ : Finset (Fin (n+1)))) (edgeSieve τ) {⋃ i, facetSet τ i}
    (fun p σ => ?_) (fun p σ => ?_) (faceSieve_le_edgeSieve τ A hA) le
    fun y => quasiIso_supp_facetSet τ _ hτ (le y)
  · constructor
    · rintro ⟨x, -, hx⟩
      obtain ⟨i, hi⟩ := hA x
      exact ⟨_, ⟨i, Finset.mem_univ i, rfl⟩, hx.trans hi⟩
    · rintro ⟨X, ⟨i, -, rfl⟩, hr⟩
      obtain ⟨x, hx⟩ := hB i ((range_nonempty σ).mono hr)
      exact ⟨x, trivial, hr.trans hx⟩
  · constructor
    · intro hσ
      refine ⟨_, rfl, fun z hz => mem_iUnion.mpr ?_⟩
      obtain ⟨i, hi⟩ := hσ hz
      exact ⟨i, hi⟩
    · rintro ⟨X, rfl, hr⟩ z hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hr hz)
      exact ⟨i, hi⟩

theorem quasiIso_sieveToSubspace_faceSieve (hτ : IsProductNearFaces τ) {I : Type*} [PartialOrder I]
    [Fintype I] (A : I → Set (zeroSet τ (𝟙 ⦋n⦌ₛ))) (hA : ∀ x, ∃ i, A x ⊆ facetSet τ i)
    (hB : ∀ i, (facetSet τ i).Nonempty → ∃ x, facetSet τ i ⊆ A x)
    (hQ : ∀ (p : ℕ) (σ : C(Simplex p, zeroSet τ (𝟙 ⦋n⦌ₛ))), (faceSieve A ⊤).mem p σ →
      ∀ a, σ a ∈ zeroEdge τ (𝟙 ⦋n⦌ₛ)) :
    QuasiIso (sieveToSubspace (zeroLabel τ (𝟙 ⦋n⦌ₛ)) (zeroEdge τ (𝟙 ⦋n⦌ₛ)) (faceSieve A ⊤)
      hQ) := by
  let f := zeroLabel τ (𝟙 ⦋n⦌ₛ)
  let V : Set (zeroSet τ (𝟙 ⦋n⦌ₛ)) := zeroEdge τ (𝟙 ⦋n⦌ₛ)
  have hE : ∀ (p : ℕ) (σ : C(Simplex p, zeroSet τ (𝟙 ⦋n⦌ₛ))), (edgeSieve τ).mem p σ →
      ∀ a, σ a ∈ V := fun _ _ h a => h (mem_range_self a)
  have hL : ∀ (p : ℕ) (σ : C(Simplex p, V)),
      (edgeSieve τ).mem p ((subspaceVal V).comp σ) := fun _ σ =>
    range_subset_iff.mpr fun a => (σ a).2
  let e : sieveChains f (edgeSieve τ) ≅ coverChains (f.comp (subspaceVal V)) :=
    { hom := sieveToSubspace f V (edgeSieve τ) hE
      inv := sieveLift f (subspaceVal V) (edgeSieve τ) hL
      hom_inv_id := by
        refine HomologicalComplex.hom_ext _ _ fun p => Sigma.hom_ext _ _ fun σ => ?_
        refine (Category.assoc _ _ _).symm.trans ((congrArg
          (· ≫ (sieveLift f (subspaceVal V) (edgeSieve τ) hL).f p)
          (sieveInclusion_toSubspace f V (edgeSieve τ) hE σ)).trans ?_)
        exact (coverInclusion_sieveLift f (subspaceVal V) (edgeSieve τ) hL p _).trans
          (Category.comp_id _).symm
      inv_hom_id := by
        refine HomologicalComplex.hom_ext _ _ fun p => Sigma.hom_ext _ _ fun σ => ?_
        refine (Category.assoc _ _ _).symm.trans ((congrArg
          (· ≫ (sieveToSubspace f V (edgeSieve τ) hE).f p)
          (coverInclusion_sieveLift f (subspaceVal V) (edgeSieve τ) hL p σ)).trans ?_)
        exact (sieveInclusion_toSubspace f V (edgeSieve τ) hE _).trans
          (Category.comp_id _).symm }
  have h : sieveToSubspace f V (faceSieve A ⊤) hQ =
      sieveChainsLE f (faceSieve_le_edgeSieve τ A hA) ≫ e.hom := by
    refine HomologicalComplex.hom_ext _ _ fun p => Sigma.hom_ext _ _ fun σ => ?_
    refine (sieveInclusion_toSubspace f V (faceSieve A ⊤) hQ σ).trans (Eq.symm ?_)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom.f p)
      (sieveInclusion_LE f (faceSieve_le_edgeSieve τ A hA) σ)).trans ?_)
    exact sieveInclusion_toSubspace f V (edgeSieve τ) hE _
  have h₁ : QuasiIso (sieveChainsLE f (faceSieve_le_edgeSieve τ A hA)) :=
    quasiIso_sieveChains_faceSieve τ hτ A hA hB
  have h₀ : IsIso e.hom := ⟨e.inv, e.hom_inv_id, e.inv_hom_id⟩
  have h₂ : QuasiIso e.hom := quasiIso_of_isIso _
  change QuasiIso (sieveToSubspace f V (faceSieve A ⊤) hQ)
  rw [h]
  exact quasiIso_comp _ _

end Faces

end Novikov
