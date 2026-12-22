module

public import Novikov.Fibering.Finiteness.Complex
public import Novikov.Fibering.Finiteness.Domination
public import Novikov.LefschetzDuality.Basic
public import OAI.Topology.SingularHomology.Excision
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Algebra.MonoidAlgebra.Module

@[expose] public section

noncomputable section

open Set Function Metric Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.LefschetzDuality
namespace Novikov.Fibering.Finiteness

universe u

def CoverChains (_ : Type u) (E : Type u) [TopologicalSpace E] (n : ℕ) : Type u := Chains ℤ E n

section Chains

variable (π : Type u) [Group π] (E : Type u) [TopologicalSpace E] [MulAction π E]
  [ContinuousConstSMul π E]

instance (n : ℕ) : AddCommGroup (CoverChains π E n) := inferInstanceAs (AddCommGroup (Chains ℤ E n))

def chainRepresentation (n : ℕ) : π →* Module.End ℤ (Chains ℤ E n) where
  toFun g := push ℤ (translate π g) n
  map_one' := by
    refine hom_ext fun σ => ?_
    have : (translate π (1 : π) : C(E, E)) = ContinuousMap.id E :=
      ContinuousMap.ext fun x => one_smul π x
    rw [this]
    exact push_id ℤ n _
  map_mul' g h := by
    refine hom_ext fun σ => ?_
    have : (translate π (g * h) : C(E, E)) = (translate π g).comp (translate π h) :=
      ContinuousMap.ext fun x => mul_smul g h x
    rw [this]
    exact (push_comp ℤ (translate π h) (translate π g) n _).symm

instance (n : ℕ) : Module (MonoidAlgebra ℤ π) (CoverChains π E n) :=
  show Module (MonoidAlgebra ℤ π) (Chains ℤ E n) from
    Module.compHom _
      (MonoidAlgebra.lift ℤ (Module.End ℤ (Chains ℤ E n)) π (chainRepresentation π E n)).toRingHom

variable {π E}

def toCover (n : ℕ) : Chains ℤ E n ≃+ CoverChains π E n := AddEquiv.refl _

def ofCover (n : ℕ) : CoverChains π E n ≃+ Chains ℤ E n := AddEquiv.refl _

theorem ofCover_smul (n : ℕ) (a : MonoidAlgebra ℤ π) (x : CoverChains π E n) :
    ofCover n (a • x) =
      MonoidAlgebra.lift ℤ (Module.End ℤ (Chains ℤ E n)) π (chainRepresentation π E n) a
        (ofCover n x) := rfl

theorem ofCover_single_smul (n : ℕ) (g : π) (r : ℤ) (x : CoverChains π E n) :
    ofCover n (MonoidAlgebra.single g r • x) =
      r • push ℤ (translate π g) n (ofCover n x) := by
  rw [ofCover_smul, MonoidAlgebra.lift_single]
  rfl

def coverLinear {M : Type*} [AddCommGroup M] [Module (MonoidAlgebra ℤ π) M] (n : ℕ)
    (f : Chains ℤ E n →+ M)
    (h : ∀ (g : π) c, f (push ℤ (translate π g) n c) = MonoidAlgebra.single g (1 : ℤ) • f c) :
    CoverChains π E n →ₗ[MonoidAlgebra ℤ π] M where
  toFun x := f (ofCover n x)
  map_add' x y := by rw [map_add, map_add]
  map_smul' a x := by
    change f (ofCover n (a • x)) = a • f (ofCover n x)
    induction a using MonoidAlgebra.induction_linear with
    | zero => rw [zero_smul, map_zero, map_zero, zero_smul]
    | add a b ha hb => rw [add_smul, map_add, map_add, ha, hb, add_smul]
    | single g r =>
      rw [ofCover_single_smul, map_zsmul, h]
      have e : MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : ℤ) := by
        rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [e, smul_assoc]

def coverSub (A : Set E) (hA : ∀ g : π, MapsTo (translate π g) A A) (n : ℕ) :
    Submodule (MonoidAlgebra ℤ π) (CoverChains π E n) where
  carrier := {x | ofCover n x ∈ supportedIn ℤ A n}
  add_mem' {x y} hx hy := by
    change ofCover n (x + y) ∈ supportedIn ℤ A n
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  zero_mem' := by
    show ofCover n (0 : CoverChains π E n) ∈ supportedIn ℤ A n
    rw [map_zero]
    exact Submodule.zero_mem _
  smul_mem' a x hx := by
    change ofCover n (a • x) ∈ supportedIn ℤ A n
    induction a using MonoidAlgebra.induction_linear with
    | zero => rw [zero_smul, map_zero]; exact Submodule.zero_mem _
    | add a b ha hb => rw [add_smul, map_add]; exact Submodule.add_mem _ ha hb
    | single g r =>
      rw [ofCover_single_smul]
      exact Submodule.smul_of_tower_mem _ r (push_supportedIn ℤ (translate π g) (hA g) n hx)

def coverBoundary (n : ℕ) :
    CoverChains π E (n + 1) →ₗ[MonoidAlgebra ℤ π] CoverChains π E n :=
  coverLinear (n + 1) ((toCover (π := π) n).toAddMonoidHom.comp
    (boundary ℤ n).toAddMonoidHom) fun g c => by
      refine (ofCover n).injective ?_
      change boundary ℤ n (push ℤ (translate π g) (n + 1) c) = _
      rw [ofCover_single_smul, one_smul, ← push_boundary]
      rfl

def coverCx (A : Set E) (hA : ∀ g : π, MapsTo (translate π g) A A) :
    Cx (MonoidAlgebra ℤ π) where
  X n := coverSub A hA n
  d n := (coverBoundary n).restrict fun x hx =>
    show boundary ℤ n (ofCover _ x) ∈ supportedIn ℤ A n from
      (supportedComplex ℤ A).d_mem (show ofCover _ x ∈ supportedIn ℤ A (n + 1) from hx)
  d_d n x := Subtype.ext ((singularComplex ℤ E).d_sq n (ofCover _ x.1))

def coverPush {E' : Type u} [TopologicalSpace E'] [MulAction π E'] [ContinuousConstSMul π E']
    (f : C(E, E')) (hf : ∀ (g : π) x, f (g • x) = g • f x) (n : ℕ) :
    CoverChains π E n →ₗ[MonoidAlgebra ℤ π] CoverChains π E' n :=
  coverLinear n ((toCover (π := π) n).toAddMonoidHom.comp (push ℤ f n).toAddMonoidHom) fun g c => by
    refine (ofCover n).injective ?_
    change push ℤ f n (push ℤ (translate π g) n c) = _
    rw [ofCover_single_smul, one_smul, push_comp]
    refine Eq.trans ?_ (push_comp ℤ f (translate π g) n c).symm
    exact congrArg (fun q : C(E, E') => push ℤ q n c) (ContinuousMap.ext fun x => hf g x)

def coverMap {E' : Type u} [TopologicalSpace E'] [MulAction π E'] [ContinuousConstSMul π E']
    {A : Set E} {A' : Set E'} (hA : ∀ g : π, MapsTo (translate π g) A A)
    (hA' : ∀ g : π, MapsTo (translate π g) A' A') (f : C(E, E'))
    (hf : ∀ (g : π) x, f (g • x) = g • f x) (h : MapsTo f A A') :
    Cx.Hom (coverCx A hA) (coverCx A' hA') where
  f n := (coverPush f hf n).restrict fun _ hx => push_supportedIn ℤ f h n hx
  comm n x :=
    let y : coverSub A hA (n + 1) := x
    Subtype.ext ((inducedMap ℤ f).comm n (ofCover (n + 1) y.1))

theorem projective_coverCx_univ (hfree : IsCancelSMul π E)
    (h : ∀ g : π, MapsTo (translate π g) (univ : Set E) univ) (n : ℕ) :
    Module.Projective (MonoidAlgebra ℤ π) ((coverCx univ h).X n) := by
  classical
  let act : MulAction π (SingularSimplex E n) :=
    { smul := fun g σ => (translate π g).comp σ
      one_smul := fun σ => ContinuousMap.ext fun t => one_smul π (σ t)
      mul_smul := fun g h σ => ContinuousMap.ext fun t => mul_smul g h (σ t) }
  let Q := MulAction.orbitRel.Quotient π (SingularSimplex E n)
  have hrep (σ : SingularSimplex E n) : ∃ g : π, g • (⟦σ⟧ : Q).out = σ := by
    have h1 : (⟦σ⟧ : Q).out ∈ MulAction.orbit π σ :=
      MulAction.orbitRel_apply.1 (Quotient.mk_out (s := MulAction.orbitRel π _) σ)
    obtain ⟨g, hg⟩ := h1
    refine ⟨g⁻¹, ?_⟩
    rw [← hg]
    exact inv_smul_smul g σ
  choose γ hγ using hrep
  have huniq (g h : π) (σ : SingularSimplex E n) (e : g • σ = h • σ) : g = h :=
    hfree.right_cancel g h _ (DFunLike.congr_fun e (vertex 0))
  let gen (σ : SingularSimplex E n) : CoverChains π E n := toCover n (generator σ)
  have hgen (g : π) (σ : SingularSimplex E n) :
      MonoidAlgebra.single g (1 : ℤ) • gen σ = gen (g • σ) := by
    refine (ofCover n).injective ?_
    rw [ofCover_single_smul, one_smul]
    exact push_generator ..
  let Φ : (Q →₀ MonoidAlgebra ℤ π) →ₗ[MonoidAlgebra ℤ π] CoverChains π E n :=
    Finsupp.linearCombination _ fun q => gen q.out
  let Ψ₀ : Chains ℤ E n →ₗ[ℤ] (Q →₀ MonoidAlgebra ℤ π) :=
    linearExtend fun σ => Finsupp.single ⟦σ⟧ (MonoidAlgebra.single (γ σ) 1)
  have hΨgen (σ) : Ψ₀ (generator σ) = Finsupp.single ⟦σ⟧ (MonoidAlgebra.single (γ σ) 1) := by
    simp [Ψ₀]
  have hq (g : π) (σ : SingularSimplex E n) : (⟦g • σ⟧ : Q) = ⟦σ⟧ :=
    Quotient.sound ⟨g, rfl⟩
  have hγg (g : π) (σ : SingularSimplex E n) : γ (g • σ) = g * γ σ := by
    refine huniq _ _ (⟦σ⟧ : Q).out ?_
    have h1 := hγ (g • σ)
    rw [hq] at h1
    exact h1.trans ((mul_smul g (γ σ) _).trans (congrArg (g • ·) (hγ σ))).symm
  let Ψ : CoverChains π E n →ₗ[MonoidAlgebra ℤ π] (Q →₀ MonoidAlgebra ℤ π) :=
    coverLinear n Ψ₀.toAddMonoidHom fun g c => by
      change Ψ₀ (push ℤ (translate π g) n c) = MonoidAlgebra.single g (1 : ℤ) • Ψ₀ c
      induction c using Finsupp.induction_linear with
      | zero => rw [map_zero, map_zero, smul_zero]
      | add a b ha hb => rw [map_add, map_add, map_add, smul_add, ha, hb]
      | single σ r =>
        have e : (Finsupp.single σ r : Chains ℤ E n) = r • generator σ := by
          rw [Chains.generator, Finsupp.smul_single, smul_eq_mul, mul_one]
        rw [e, map_zsmul, map_zsmul, map_zsmul, push_generator,
          show (translate π g).comp σ = g • σ from rfl, hΨgen, hΨgen, hq, hγg,
          smul_comm (MonoidAlgebra.single g (1 : ℤ)) r,
          Finsupp.smul_single (MonoidAlgebra.single g (1 : ℤ)), smul_eq_mul,
          MonoidAlgebra.single_mul_single, mul_one]
  have hΦΨ (x : CoverChains π E n) : Φ (Ψ x) = x := by
    change Φ (Ψ₀ (ofCover n x)) = toCover n (ofCover n x)
    generalize ofCover n x = c
    induction c using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]
    | single σ r =>
      have e : (Finsupp.single σ r : Chains ℤ E n) = r • generator σ := by
        rw [Chains.generator, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [e, map_zsmul, map_zsmul, map_zsmul, hΨgen]
      refine congrArg (r • ·) ?_
      rw [Finsupp.linearCombination_single, hgen, hγ]
  have : Module.Projective (MonoidAlgebra ℤ π) (CoverChains π E n) :=
    Module.Projective.of_split Ψ Φ (LinearMap.ext hΦΨ)
  have htop : coverSub (π := π) (univ : Set E) h n = ⊤ :=
    Submodule.eq_top_iff'.2 fun x => mem_supportedIn_univ _
  exact Module.Projective.of_equiv
    ((LinearEquiv.ofEq _ _ htop).trans Submodule.topEquiv).symm

end Chains

section Convex

variable {π : Type u} [Group π] {E : Type u} [TopologicalSpace E] [MulAction π E]
  [ContinuousConstSMul π E] {N : ℕ} {K : Set (Fin N → ℝ)} {p : C(E, ↥K)}

omit [ContinuousConstSMul π E] in
theorem proj_smul (hp : IsQuotientCoveringMap p π) (g : π) (x : E) : p (g • x) = p x :=
  hp.apply_eq_iff_mem_orbit.2 (MulAction.mem_orbit x g)

theorem mapsTo_translate_preimage (hp : IsQuotientCoveringMap p π) (W : Set K) (g : π) :
    MapsTo (translate π g) (p ⁻¹' W) (p ⁻¹' W) := fun x hx => by
  change p (g • x) ∈ W
  rw [proj_smul hp]
  exact hx

def preimageCx (hp : IsQuotientCoveringMap p π) (W : Set K) : Cx (MonoidAlgebra ℤ π) :=
  coverCx (p ⁻¹' W) (mapsTo_translate_preimage hp W)

theorem hasFiniteModel_of_isEmpty_chains (C : Cx (MonoidAlgebra ℤ π))
    (h : ∀ n, Subsingleton (C.X n)) : Cx.HasFiniteModel C := by
  let Z : Cx (MonoidAlgebra ℤ π) :=
    { X := fun _ => PUnit.{u + 1}, d := fun _ => 0, d_d := fun _ _ => rfl }
  let a : Cx.Hom Z C := ⟨fun _ => 0, fun _ _ => (h _).elim _ _⟩
  refine ⟨Z, fun _ => inferInstanceAs (Module.Free (MonoidAlgebra ℤ π) PUnit.{u + 1}),
    fun _ => inferInstanceAs (Module.Finite (MonoidAlgebra ℤ π) PUnit.{u + 1}),
    ⟨0, fun _ _ => inferInstanceAs (Subsingleton PUnit.{u + 1})⟩, a, fun n y _ => ?_,
    fun n x _ _ => ?_⟩
  · exact ⟨0, Submodule.zero_mem _, 0, (h n).elim _ _⟩
  · exact ⟨0, Subsingleton.elim (α := PUnit.{u + 1}) _ _⟩

def PointX (Λ : Type u) : ℕ → Type u
  | 0 => ULift.{u} Λ
  | _ + 1 => PUnit

instance (Λ : Type u) [Ring Λ] : ∀ n, AddCommGroup (PointX Λ n)
  | 0 => inferInstanceAs (AddCommGroup (ULift.{u} Λ))
  | _ + 1 => inferInstanceAs (AddCommGroup PUnit.{u + 1})

instance (Λ : Type u) [Ring Λ] : ∀ n, Module Λ (PointX Λ n)
  | 0 => inferInstanceAs (Module Λ (ULift.{u} Λ))
  | _ + 1 => inferInstanceAs (Module Λ PUnit.{u + 1})

def pointCx (Λ : Type u) [Ring Λ] : Cx Λ where
  X := PointX Λ
  d _ := 0
  d_d _ _ := rfl

theorem hasFiniteModel_preimage_convex (hp : IsQuotientCoveringMap p π) (W : Set K)
    (hW : Convex ℝ (Subtype.val '' W)) : Cx.HasFiniteModel (preimageCx hp W) := by
  classical
  rcases W.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
  · refine hasFiniteModel_of_isEmpty_chains _ fun n => ⟨fun x y => Subtype.ext ?_⟩
    have (z : CoverChains π E n) (hz : z ∈ coverSub (π := π) (p ⁻¹' (∅ : Set K))
        (mapsTo_translate_preimage hp _) n) : z = 0 := by
      have h0 : supportedIn ℤ (p ⁻¹' (∅ : Set K)) n = ⊥ := by
        have : simplicesIn (p ⁻¹' (∅ : Set K)) n = ∅ :=
          eq_empty_of_forall_notMem fun σ hσ => hσ (vertex 0)
        change Finsupp.supported ℤ ℤ (simplicesIn (p ⁻¹' (∅ : Set K)) n) = ⊥
        rw [this, Finsupp.supported_empty]
      have hz' : ofCover n z ∈ supportedIn ℤ (p ⁻¹' (∅ : Set K)) n := hz
      rw [h0, Submodule.mem_bot] at hz'
      exact (ofCover n).injective (by rw [hz', map_zero])
    rw [this _ x.2, this _ y.2]
  have hcov := hp.isCoveringMap
  have hfree : IsCancelSMul π E := hp.isCancelSMul
  let emb : W → Fin N → ℝ := fun w => w.1.1
  have hemb : IsEmbedding emb := IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal
  have hrange : range emb = Subtype.val '' W := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨w, rfl⟩
      exact ⟨w.1, w.2, rfl⟩
    · rintro _ ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, rfl⟩
  let e : W ≃ₜ ↥(Subtype.val '' W) := hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)
  have : ContractibleSpace ↥(Subtype.val '' W) :=
    hW.contractibleSpace ⟨c.1, c, hc, rfl⟩
  have : ContractibleSpace W := e.contractibleSpace
  have : LocallyPathConnectedSpace ↥(Subtype.val '' W) := hW.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace W := e.isOpenEmbedding.locallyPathConnectedSpace
  let c' : W := ⟨c, hc⟩
  obtain ⟨e₀, he₀⟩ := hp.surjective c
  let ι : C(W, K) := ⟨Subtype.val, continuous_subtype_val⟩
  obtain ⟨s₁, ⟨hs₁c, hs₁⟩, -⟩ := hcov.existsUnique_continuousMap_lifts ι c' e₀ he₀
  let s (g : π) : C(W, E) := (translate π g).comp s₁
  have hs (g : π) (w : W) : p (s g w) = w.1 := by
    change p (g • s₁ w) = w.1
    rw [proj_smul hp]
    exact congrFun hs₁ w
  have hsc (g : π) : s g c' = g • e₀ := by
    change g • s₁ c' = g • e₀
    rw [hs₁c]
  have lift_eq (F : C(W, E)) (hF : ∀ w, p (F w) = w.1) (g : π) (w : W) (h : F w = s g w) :
      F = s g := by
    refine ContinuousMap.ext (congrFun (hcov.eq_of_comp_eq F.continuous (s g).continuous ?_ w h))
    exact funext fun v => (hF v).trans (hs g v).symm
  have sheet_exists (x : E) (hx : p x ∈ W) : ∃ g, s g ⟨p x, hx⟩ = x := by
    obtain ⟨F, ⟨hFx, hF⟩, -⟩ := hcov.existsUnique_continuousMap_lifts ι ⟨p x, hx⟩ x rfl
    have hF' (w : W) : p (F w) = w.1 := congrFun hF w
    obtain ⟨g, hg⟩ := hp.apply_eq_iff_mem_orbit.1 ((hF' c').trans he₀.symm)
    have : F = s g := lift_eq F hF' g c' (by rw [hsc]; exact hg.symm)
    exact ⟨g, by rw [← this]; exact hFx⟩
  have sheet_unique (g h : π) (w w' : W) (e' : s g w = s h w') : g = h := by
    have hw : w = w' := Subtype.ext (by rw [← hs g w, ← hs h w', e'])
    subst hw
    have := lift_eq (s g) (hs g) h w e'
    have h1 := DFunLike.congr_fun this c'
    rw [hsc, hsc] at h1
    exact hfree.right_cancel g h e₀ h1
  have hsimp (n : ℕ) (σ : SingularSimplex E n) (hσ : σ ∈ simplicesIn (p ⁻¹' W) n) :
      ∃ (g : π) (τ : SingularSimplex W n), (s g).comp τ = σ := by
    let τ : SingularSimplex W n :=
      ⟨fun t => ⟨p (σ t), hσ t⟩, (p.continuous.comp σ.continuous).subtype_mk _⟩
    obtain ⟨g, hg⟩ := sheet_exists (σ (vertex 0)) (hσ (vertex 0))
    refine ⟨g, τ, ContinuousMap.ext (congrFun (hcov.eq_of_comp_eq
      ((s g).comp τ).continuous σ.continuous (funext fun t => hs g (τ t)) (vertex 0) hg))⟩
  have hinW (g : π) (n : ℕ) (τ : SingularSimplex W n) :
      (s g).comp τ ∈ simplicesIn (p ⁻¹' W) n := fun t => by
    change p (s g (τ t)) ∈ W
    rw [hs]
    exact (τ t).2
  let Φ (n : ℕ) : (π →₀ Chains ℤ W n) →ₗ[ℤ] Chains ℤ E n :=
    Finsupp.lsum ℤ fun g => push ℤ (s g) n
  have hΦsingle (n : ℕ) (g : π) (z : Chains ℤ W n) :
      Φ n (Finsupp.single g z) = push ℤ (s g) n z := by
    simp [Φ]
  have hΦd (n : ℕ) (f : π →₀ Chains ℤ W (n + 1)) :
      boundary ℤ n (Φ (n + 1) f) =
        Φ n (f.mapRange (boundary ℤ n) (map_zero _)) := by
    induction f using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero, Finsupp.mapRange_zero, map_zero]
    | add a b ha hb =>
      rw [map_add, map_add, ha, hb, Finsupp.mapRange_add (fun x y => map_add _ x y), map_add]
    | single g z => rw [hΦsingle, Finsupp.mapRange_single, hΦsingle, push_boundary]
  have hΦmem (n : ℕ) (f : π →₀ Chains ℤ W n) : Φ n f ∈ supportedIn ℤ (p ⁻¹' W) n := by
    induction f using Finsupp.induction_linear with
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | single g z =>
      rw [hΦsingle]
      refine push_supportedIn ℤ (s g) (A := univ) (fun w _ => ?_) n (mem_supportedIn_univ z)
      change p (s g w) ∈ W
      rw [hs]
      exact w.2
  have hsheet : ∀ (n : ℕ) (σ : SingularSimplex E n), ∃ z : π →₀ Chains ℤ W n,
      σ ∈ simplicesIn (p ⁻¹' W) n → ∃ (g : π) (τ : SingularSimplex W n),
        (s g).comp τ = σ ∧ z = Finsupp.single g (generator τ) := by
    intro n σ
    by_cases hσ : σ ∈ simplicesIn (p ⁻¹' W) n
    · obtain ⟨g, τ, hgτ⟩ := hsimp n σ hσ
      exact ⟨Finsupp.single g (generator τ), fun _ => ⟨g, τ, hgτ, rfl⟩⟩
    · exact ⟨0, fun h => (hσ h).elim⟩
  choose ψ hψ using hsheet
  let Ψ (n : ℕ) : Chains ℤ E n →ₗ[ℤ] (π →₀ Chains ℤ W n) := linearExtend (ψ n)
  have hΦΨ (n : ℕ) (y : Chains ℤ E n) (hy : y ∈ supportedIn ℤ (p ⁻¹' W) n) :
      Φ n (Ψ n y) = y := by
    have : supportedIn ℤ (p ⁻¹' W) n ≤ LinearMap.eqLocus (Φ n ∘ₗ Ψ n) LinearMap.id := by
      refine supported_le fun σ hσ => ?_
      obtain ⟨g, τ, hgτ, hz⟩ := hψ n σ hσ
      change Φ n (Ψ n (generator σ)) = generator σ
      have : Ψ n (generator σ) = ψ n σ := by simp [Ψ]
      rw [this, hz, hΦsingle, push_generator, hgτ]
    exact this hy
  have hΨΦ (n : ℕ) (f : π →₀ Chains ℤ W n) : Ψ n (Φ n f) = f := by
    have key (g : π) : (Ψ n) ∘ₗ push ℤ (s g) n = Finsupp.lsingle g := by
      refine hom_ext fun τ => ?_
      change Ψ n (push ℤ (s g) n (generator τ)) = Finsupp.single g (generator τ)
      rw [push_generator]
      have : Ψ n (generator ((s g).comp τ)) = ψ n ((s g).comp τ) := by simp [Ψ]
      obtain ⟨g', τ', hgτ, hz⟩ := hψ n _ (hinW g n τ)
      have hg : g' = g := sheet_unique g' g _ _ (DFunLike.congr_fun hgτ (vertex 0))
      subst hg
      have hτ : τ' = τ := ContinuousMap.ext fun t => Subtype.ext <| by
        rw [← hs g' (τ' t), ← hs g' (τ t)]
        exact congrArg p (DFunLike.congr_fun hgτ t)
      rw [this, hz, hτ]
    induction f using Finsupp.induction_linear with
    | zero => rw [map_zero, map_zero]
    | add a b ha hb => rw [map_add, map_add, ha, hb]
    | single g z => rw [hΦsingle]; exact LinearMap.congr_fun (key g) z
  have hΦinj (n : ℕ) : Injective (Φ n) := LeftInverse.injective (hΨΦ n)
  let C := preimageCx hp W
  have hXmem (n : ℕ) (y : C.X n) : ofCover n y.1 ∈ supportedIn ℤ (p ⁻¹' W) n := y.2
  have hptmem : toCover (π := π) 0 (generator (ContinuousMap.const _ e₀)) ∈
      coverSub (p ⁻¹' W) (mapsTo_translate_preimage hp W) 0 := by
    refine generator_mem_supported fun _ => ?_
    change p e₀ ∈ W
    rw [he₀]
    exact hc
  let pt : C.X 0 := ⟨_, hptmem⟩
  let F : Cx (MonoidAlgebra ℤ π) := pointCx (MonoidAlgebra ℤ π)
  let a₀ : ULift.{u} (MonoidAlgebra ℤ π) →ₗ[MonoidAlgebra ℤ π] C.X 0 :=
    (LinearMap.toSpanSingleton (MonoidAlgebra ℤ π) (C.X 0) pt) ∘ₗ ULift.moduleEquiv.toLinearMap
  let a : Cx.Hom F C :=
    ⟨fun n => Nat.casesOn n a₀ fun _ => 0, fun n x => by
      cases n with
      | zero =>
        change a₀ 0 = C.d 0 0
        rw [map_zero, map_zero]
      | succ n => exact (map_zero (C.d (n + 1))).symm⟩
  have ha₀ (g : π) (r : ℤ) :
      ofCover 0 (a₀ ⟨MonoidAlgebra.single g r⟩).1 =
        Φ 0 (Finsupp.single g (r • generator (ContinuousMap.const _ c'))) := by
    change ofCover 0 (MonoidAlgebra.single g r • pt.1) = _
    rw [ofCover_single_smul, hΦsingle, map_zsmul]
    refine congrArg (r • ·) ?_
    change push ℤ (translate π g) 0 (generator (ContinuousMap.const _ e₀)) = _
    rw [push_generator, push_generator]
    refine congrArg generator (ContinuousMap.ext fun _ => ?_)
    exact (hsc g).symm
  let aug : Chains ℤ W 0 →ₗ[ℤ] ℤ := Chains.augment ℤ
  have h0 (z : Chains ℤ W 0) : ∃ w, z - aug z • generator (ContinuousMap.const _ c') =
      boundary ℤ 0 w := by
    have hz : aug (z - aug z • generator (ContinuousMap.const _ c')) = 0 := by
      rw [map_sub, map_zsmul]
      change aug z - aug z • Chains.augment ℤ (generator (ContinuousMap.const _ c')) = 0
      rw [augment_generator, smul_eq_mul, mul_one, sub_self]
    have hinj := (OAI.Topology.SingularHomology.Homology.equivOfPathConnected ℤ W).injective
    have h1 : (singularComplex ℤ W).cycleClass _
        ((singularComplex ℤ W).mem_cycles_zero (z - aug z • generator (ContinuousMap.const _ c'))) =
          0 := by
      refine hinj ?_
      rw [map_zero]
      exact hz
    obtain ⟨w, hw⟩ := ((singularComplex ℤ W).cycleClass_eq_zero_iff _).1 h1
    exact ⟨w, hw.symm⟩
  have e0 : (a₀ 0).1 = 0 := congrArg Subtype.val (map_zero a₀)
  have eadd (l l') : (a₀ (l + l')).1 = (a₀ l).1 + (a₀ l').1 :=
    congrArg Subtype.val (map_add a₀ l l')
  have hsum (f : π →₀ Chains ℤ W 0) : ∃ l : MonoidAlgebra ℤ π, ∃ w : π →₀ Chains ℤ W 1,
      Φ 0 f - ofCover 0 (a₀ ⟨l⟩).1 = boundary ℤ 0 (Φ 1 w) := by
    induction f using Finsupp.induction_linear with
    | zero =>
      refine ⟨0, 0, ?_⟩
      change Φ 0 0 - ofCover 0 (a₀ 0).1 = boundary ℤ 0 (Φ 1 0)
      rw [e0, map_zero, map_zero, map_zero, map_zero, sub_zero]
    | add f g hf hg =>
      obtain ⟨l, w, h⟩ := hf
      obtain ⟨l', w', h'⟩ := hg
      refine ⟨l + l', w + w', ?_⟩
      change Φ 0 (f + g) - ofCover 0 (a₀ (⟨l⟩ + ⟨l'⟩)).1 = boundary ℤ 0 (Φ 1 (w + w'))
      rw [map_add, eadd, map_add, map_add, map_add, ← h, ← h']
      abel
    | single g z =>
      obtain ⟨w, hw⟩ := h0 z
      refine ⟨MonoidAlgebra.single g (aug z), Finsupp.single g w, ?_⟩
      rw [ha₀, hΦd, Finsupp.mapRange_single, ← map_sub, ← Finsupp.single_sub, hw]
  have hcontr (n : ℕ) (z : Chains ℤ W (n + 1)) (hz : boundary ℤ n z = 0) :
      ∃ w, boundary ℤ (n + 1) w = z := by
    have := Chains.subsingleton_of_contractible ℤ (X := W) n
    rw [OAI.Topology.SingularHomology.Homology,
      (singularComplex ℤ W).subsingleton_homology_iff] at this
    exact this hz
  refine ⟨F, fun n => ?_, fun n => ?_, ⟨1, fun n hn => ?_⟩, a, fun n y hy => ?_,
    fun n x _ h => ?_⟩
  · cases n with
    | zero =>
      exact inferInstanceAs (Module.Free (MonoidAlgebra ℤ π) (ULift.{u} (MonoidAlgebra ℤ π)))
    | succ n => exact inferInstanceAs (Module.Free (MonoidAlgebra ℤ π) PUnit.{u + 1})
  · cases n with
    | zero =>
      exact inferInstanceAs (Module.Finite (MonoidAlgebra ℤ π) (ULift.{u} (MonoidAlgebra ℤ π)))
    | succ n => exact inferInstanceAs (Module.Finite (MonoidAlgebra ℤ π) PUnit.{u + 1})
  · cases n with
    | zero => omega
    | succ n => exact inferInstanceAs (Subsingleton PUnit.{u + 1})
  · cases n with
    | zero =>
      obtain ⟨l, w, h⟩ := hsum (Ψ 0 (ofCover 0 y.1))
      rw [hΦΨ 0 _ (hXmem 0 y)] at h
      refine ⟨(⟨l⟩ : ULift (MonoidAlgebra ℤ π)), trivial,
        ⟨toCover 1 (Φ 1 w), hΦmem 1 w⟩, Subtype.ext ((ofCover 0).injective ?_)⟩
      change boundary ℤ 0 (Φ 1 w) = ofCover 0 (y.1 - (a₀ ⟨l⟩).1)
      rw [map_sub, h]
    | succ n =>
      set f := Ψ (n + 1) (ofCover _ y.1) with hf
      have hyf : Φ (n + 1) f = ofCover _ y.1 := hΦΨ _ _ (hXmem _ y)
      have hcyc : f.mapRange (boundary ℤ n) (map_zero _) = 0 := by
        refine hΦinj n ?_
        rw [← hΦd, hyf, map_zero]
        have h1 : C.d n y = 0 := hy
        exact congrArg (fun z : C.X n => ofCover n z.1) h1
      have hw (g : π) : ∃ w, boundary ℤ (n + 1) w = f g := by
        refine hcontr n (f g) ?_
        have := DFunLike.congr_fun hcyc g
        rwa [Finsupp.mapRange_apply] at this
      choose w hw using hw
      let v : π →₀ Chains ℤ W (n + 2) :=
        Finsupp.onFinset f.support (fun g => if f g = 0 then 0 else w g) fun g hg => by
          rw [Finsupp.mem_support_iff]
          intro h
          exact hg (ite_eq_left h)
      have hv : v.mapRange (boundary ℤ (n + 1)) (map_zero _) = f := by
        ext1 g
        rw [Finsupp.mapRange_apply]
        change boundary ℤ (n + 1) (if f g = 0 then 0 else w g) = f g
        split_ifs with h
        · rw [map_zero, h]
        · exact hw g
      refine ⟨0, Submodule.zero_mem _, ⟨toCover _ (Φ (n + 2) v), hΦmem _ v⟩,
        Subtype.ext ((ofCover (n + 1)).injective ?_)⟩
      change boundary ℤ (n + 1) (Φ (n + 2) v) = ofCover (n + 1) (y.1 - (a.f (n + 1) 0).1)
      have e1 : (a.f (n + 1) 0).1 = 0 := congrArg Subtype.val (map_zero (a.f (n + 1)))
      rw [e1, sub_zero, hΦd, hv, hyf]
  · cases n with
    | zero =>
      obtain ⟨v, hv⟩ := h
      let l : MonoidAlgebra ℤ π := ULift.down (show ULift.{u} (MonoidAlgebra ℤ π) from x)
      have hv' : boundary ℤ 0 (ofCover 1 v.1) = ofCover 0 (a₀ ⟨l⟩).1 :=
        congrArg (fun z : C.X 0 => ofCover 0 z.1) hv
      have hl : ∀ l : MonoidAlgebra ℤ π, ∃ f : π →₀ Chains ℤ W 0,
          ofCover 0 (a₀ ⟨l⟩).1 = Φ 0 f ∧ ∀ g, aug (f g) = l.coeff g := by
        intro l
        refine ⟨l.coeff.mapRange (fun r : ℤ => r • generator (ContinuousMap.const _ c'))
          (zero_smul _ _), ?_, fun g => ?_⟩
        · induction l using MonoidAlgebra.induction_linear with
          | zero =>
            change ofCover 0 (a₀ 0).1 = _
            rw [e0, map_zero, MonoidAlgebra.coeff_zero, Finsupp.mapRange_zero, map_zero]
          | add a b ha hb =>
            change ofCover 0 (a₀ (⟨a⟩ + ⟨b⟩)).1 = _
            rw [eadd, map_add, ha, hb, MonoidAlgebra.coeff_add,
              Finsupp.mapRange_add (fun x y => add_smul x y _), map_add]
          | single g r =>
            rw [ha₀, MonoidAlgebra.coeff_single, Finsupp.mapRange_single]
        · rw [Finsupp.mapRange_apply, map_zsmul]
          change l.coeff g • Chains.augment ℤ (generator (ContinuousMap.const _ c')) = _
          rw [augment_generator, smul_eq_mul, mul_one]
      obtain ⟨f, hf, haug⟩ := hl l
      set w := Ψ 1 (ofCover 1 v.1) with hw
      have hwv : Φ 1 w = ofCover 1 v.1 := hΦΨ _ _ (hXmem _ v)
      have hfw : w.mapRange (boundary ℤ 0) (map_zero _) = f := by
        refine hΦinj 0 ?_
        rw [← hΦd, hwv, hv', hf]
      have hl0 : l = 0 := by
        refine MonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)
        rw [← haug, ← hfw, Finsupp.mapRange_apply, MonoidAlgebra.coeff_zero]
        exact Chains.augment_boundary ℤ _
      have hx : x = 0 := ULift.down_injective hl0
      rw [hx]
      exact Submodule.zero_mem _
    | succ n =>
      have hx : x = 0 := Subsingleton.elim (α := PUnit.{u + 1}) _ _
      rw [hx]
      exact Submodule.zero_mem _

end Convex

end Novikov.Fibering.Finiteness
