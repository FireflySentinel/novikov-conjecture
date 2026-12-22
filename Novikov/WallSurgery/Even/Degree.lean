module

public import Novikov.WallSurgery.Even.Defs
public import Novikov.LefschetzDuality.Cap

@[expose] public section

noncomputable section

open Set Function Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains

namespace Novikov.WallSurgery.Even

open Novikov.LefschetzDuality

variable {π : Type} [Group π] (w : π →* ℤˣ) {E E' : Type*} [TopologicalSpace E]
  [TopologicalSpace E'] [MulAction π E] [ContinuousConstSMul π E] [MulAction π E']
  [ContinuousConstSMul π E']

def twistCoefficients : MonoidAlgebra ℤ π →ₗ[ℤ] MonoidAlgebra ℤ π :=
  (MonoidAlgebra.lift ℤ (MonoidAlgebra ℤ π) π
    { toFun := fun g => MonoidAlgebra.single g (w g : ℤ)
      map_one' := by rw [map_one, Units.val_one, MonoidAlgebra.one_def]
      map_mul' := fun g h => by
        rw [MonoidAlgebra.single_mul_single, map_mul, Units.val_mul] }).toLinearMap

theorem twistCoefficients_single (g : π) (n : ℤ) :
    twistCoefficients w (MonoidAlgebra.single g n) =
      MonoidAlgebra.single g ((w g : ℤ) * n) := by
  change MonoidAlgebra.lift ℤ (MonoidAlgebra ℤ π) π _ (MonoidAlgebra.single g n) = _
  rw [MonoidAlgebra.lift_single]
  change n • MonoidAlgebra.single g (w g : ℤ) = _
  rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_comm]

theorem twistedDeckSum_eq (n : ℕ) (a : MonoidAlgebra ℤ π) (c : Chains ℤ E n) :
    twistedDeckSum w n a c = deckSum ℤ π n (twistCoefficients w a) c := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | single g r =>
    rw [twistCoefficients_single, deckSum_single]
    change Finsupp.linearCombination ℤ (fun g : π => (w g : ℤ) • push ℤ (translate π g⁻¹) n)
      (Finsupp.single g r) c = _
    rw [Finsupp.linearCombination_single, LinearMap.smul_apply, LinearMap.smul_apply, smul_smul,
      mul_comm]

theorem twistedCap_eq (p q r : ℕ) (h : p + q = r)
    (ψ : Chains ℤ E q →ₗ[ℤ] MonoidAlgebra ℤ π) :
    twistedCap w p q r h ψ = groupCapAt ℤ π p q r h (twistCoefficients w ∘ₗ ψ) := by
  refine hom_ext fun σ => ?_
  rw [groupCapAt_generator]
  exact (linearExtend_generator _ _).trans (twistedDeckSum_eq w _ _ _)

theorem twistedCap_generator (p q r : ℕ) (h : p + q = r)
    (ψ : Chains ℤ E q →ₗ[ℤ] MonoidAlgebra ℤ π) (σ : SingularSimplex E r) :
    twistedCap w p q r h ψ (generator σ) =
      twistedDeckSum w p (ψ (generator (σ.comp (backFace q r (by omega)))))
        (generator (σ.comp (frontFace p r (by omega)))) :=
  linearExtend_generator _ _

theorem push_twistedDeckSum (f : C(E, E')) (hf : ∀ (g : π) x, f (g • x) = g • f x) (n : ℕ)
    (a : MonoidAlgebra ℤ π) (c : Chains ℤ E n) :
    push ℤ f n (twistedDeckSum w n a c) = twistedDeckSum w n a (push ℤ f n c) := by
  induction a using MonoidAlgebra.induction_linear with
  | zero => simp only [map_zero, LinearMap.zero_apply]
  | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | single g r =>
    have h : ∀ d : Chains ℤ E n, push ℤ f n (push ℤ (translate π g⁻¹) n d) =
        push ℤ (translate π g⁻¹) n (push ℤ f n d) := fun d => by
      rw [push_comp, push_comp, show f.comp (translate π g⁻¹) = (translate π g⁻¹).comp f from
        ContinuousMap.ext fun x => hf g⁻¹ x]
    rw [twistedDeckSum_eq, twistedDeckSum_eq, twistCoefficients_single, deckSum_single,
      deckSum_single, map_smul, h]

theorem push_twistedCap (f : C(E, E')) (hf : ∀ (g : π) x, f (g • x) = g • f x) (p q r : ℕ)
    (h : p + q = r) (ψ : Chains ℤ E' q →ₗ[ℤ] MonoidAlgebra ℤ π) (c : Chains ℤ E r) :
    push ℤ f p (twistedCap w p q r h (ψ ∘ₗ push ℤ f q) c) =
      twistedCap w p q r h ψ (push ℤ f r c) := by
  refine DFunLike.congr_fun (show (push ℤ f p).comp (twistedCap w p q r h (ψ ∘ₗ push ℤ f q)) =
    (twistedCap w p q r h ψ).comp (push ℤ f r) from hom_ext fun σ => ?_) c
  rw [LinearMap.comp_apply, LinearMap.comp_apply, push_generator, twistedCap_generator,
    twistedCap_generator, push_twistedDeckSum w f hf, LinearMap.comp_apply, push_generator,
    push_generator, ContinuousMap.comp_assoc, ContinuousMap.comp_assoc]

theorem twistedCap_eq_zero_of_twistRelations (p q r : ℕ) (h : p + q = r)
    (ψ : Chains ℤ E q →ₗ[ℤ] MonoidAlgebra ℤ π) (hψ : IsEquivariantCochain ψ)
    {c : Chains ℤ E r} (hc : c ∈ twistRelations w r) : twistedCap w p q r h ψ c = 0 := by
  have key : ∀ (g : π) (σ : SingularSimplex E r),
      twistedCap w p q r h ψ (generator ((translate π g).comp σ)) =
        (w g : ℤ) • twistedCap w p q r h ψ (generator σ) := by
    intro g σ
    rw [twistedCap_generator, twistedCap_generator, ContinuousMap.comp_assoc,
      ContinuousMap.comp_assoc, ← push_generator ℤ (translate π g), hψ,
      ← push_generator ℤ (translate π g)]
    generalize ψ (generator (σ.comp (backFace q r (by omega)))) = a
    generalize (generator (σ.comp (frontFace p r (by omega))) : Chains ℤ E p) = d
    induction a using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb =>
      rw [mul_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, ha, hb, smul_add]
    | single h' n =>
      rw [MonoidAlgebra.single_mul_single, one_mul, twistedDeckSum_eq, twistedDeckSum_eq,
        twistCoefficients_single, twistCoefficients_single, deckSum_single, deckSum_single,
        push_translate_push, show (g * h')⁻¹ * g = h'⁻¹ by group, map_mul, Units.val_mul,
        smul_smul, mul_assoc]
  have hkey : ∀ (g : π) (d : Chains ℤ E r),
      twistedCap w p q r h ψ (push ℤ (translate π g) r d) =
        (w g : ℤ) • twistedCap w p q r h ψ d := by
    intro g d
    refine DFunLike.congr_fun (show (twistedCap w p q r h ψ).comp (push ℤ (translate π g) r) =
      (w g : ℤ) • twistedCap w p q r h ψ from hom_ext fun σ => ?_) d
    rw [LinearMap.comp_apply, push_generator, key, LinearMap.smul_apply]
  refine Submodule.span_induction (p := fun c _ => twistedCap w p q r h ψ c = 0) ?_ (map_zero _)
    (fun x y _ _ hx hy => by rw [map_add, hx, hy, add_zero])
    (fun a x _ hx => by rw [map_smul, hx, smul_zero]) hc
  rintro _ ⟨⟨g, d⟩, rfl⟩
  rw [map_sub, map_smul, hkey, sub_self]

theorem twistedCap_boundary (p q n : ℕ) (h : p + q = n)
    (ψ : Chains ℤ E q →ₗ[ℤ] MonoidAlgebra ℤ π) (hψ : ψ ∘ₗ boundary ℤ q = 0)
    (c : Chains ℤ E (n + 1)) :
    boundary ℤ p (twistedCap w (p + 1) q (n + 1) (by omega) ψ c) =
      twistedCap w p q n h ψ (boundary ℤ n c) := by
  rw [twistedCap_eq, twistedCap_eq, groupCapAt_boundary_succ (R := ℤ) (π := π) h,
    LinearMap.comp_assoc, hψ, LinearMap.comp_zero]
  have h0 : groupCapAt ℤ π p (q + 1) (n + 1) (by omega)
      (0 : Chains ℤ E (q + 1) →ₗ[ℤ] MonoidAlgebra ℤ π) c = 0 := by
    have := groupCapAt_smul (R := ℤ) (π := π) (E := E) (p := p) (q := q + 1) (n := n + 1)
      (by omega) 0 0 c
    rwa [zero_smul, zero_smul] at this
  rw [h0, smul_zero, add_zero]

theorem twistedCap_eq_zero_of_supported (B : Set E) (p q r : ℕ) (h : p + q = r)
    (ψ : Chains ℤ E q →ₗ[ℤ] MonoidAlgebra ℤ π) (hψ : ∀ c ∈ supportedIn ℤ B q, ψ c = 0)
    {c : Chains ℤ E r} (hc : c ∈ supportedIn ℤ B r) : twistedCap w p q r h ψ c = 0 := by
  have hle : supportedIn ℤ B r ≤ LinearMap.ker (twistedCap w p q r h ψ) := by
    refine supported_le fun σ hσ => ?_
    have h0 : ψ (generator (σ.comp (backFace q r (by omega)))) = 0 :=
      hψ _ (generator_mem_supported fun t => hσ _)
    rw [LinearMap.mem_ker, twistedCap_generator, h0, map_zero, LinearMap.zero_apply]
  exact hle hc

theorem twistedCap_mem_supported (B : Set E) (hB : ∀ g : π, MapsTo (translate π g) B B)
    (p q r : ℕ) (h : p + q = r) (ψ : Chains ℤ E q →ₗ[ℤ] MonoidAlgebra ℤ π)
    {c : Chains ℤ E r} (hc : c ∈ supportedIn ℤ B r) :
    twistedCap w p q r h ψ c ∈ supportedIn ℤ B p := by
  have hle : supportedIn ℤ B r ≤ (supportedIn ℤ B p).comap (twistedCap w p q r h ψ) := by
    refine supported_le fun σ hσ => ?_
    rw [Submodule.mem_comap, twistedCap_generator, twistedDeckSum_eq]
    exact deckSum_supported ℤ π hB _ (generator_mem_supported fun t => hσ _)
  exact hle hc

section Pullback

variable (f : C(E, E')) (hf : ∀ (g : π) x, f (g • x) = g • f x) {B : Set E} {B' : Set E'}
  (hfB : MapsTo f B B')

include hf in
theorem push_translate_comm (g : π) (n : ℕ) (c : Chains ℤ E n) :
    push ℤ f n (push ℤ (translate π g) n c) = push ℤ (translate π g) n (push ℤ f n c) := by
  rw [push_comp, push_comp, show f.comp (translate π g) = (translate π g).comp f from
    ContinuousMap.ext fun x => hf g x]

include hf hfB in
theorem comp_push_mem_equivariantCochains (q : ℕ)
    {ψ : Chains ℤ E' q →ₗ[ℤ] MonoidAlgebra ℤ π} (hψ : ψ ∈ equivariantCochains ℤ π B' q) :
    ψ ∘ₗ push ℤ f q ∈ equivariantCochains ℤ π B q := by
  refine ⟨fun g c => ?_, fun c hc => hψ.2 _ (push_supportedIn ℤ f hfB q hc)⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, push_translate_comm f hf, hψ.1]

omit [Group π] [MulAction π E] [ContinuousConstSMul π E] [MulAction π E']
  [ContinuousConstSMul π E'] in
theorem comp_push_boundary (q : ℕ) (ψ : Chains ℤ E' q →ₗ[ℤ] MonoidAlgebra ℤ π) :
    (ψ ∘ₗ boundary ℤ q) ∘ₗ push ℤ f (q + 1) = (ψ ∘ₗ push ℤ f q) ∘ₗ boundary ℤ q :=
  LinearMap.ext fun c => by
    change ψ (boundary ℤ q (push ℤ f (q + 1) c)) = ψ (push ℤ f q (boundary ℤ q c))
    rw [push_boundary]

def cocyclePullback (q : ℕ) :
    equivariantCocycles ℤ π B' q →ₗ[ℤ] equivariantCocycles ℤ π B q where
  toFun ψ := ⟨ψ.1 ∘ₗ push ℤ f q, comp_push_mem_equivariantCochains f hf hfB q ψ.2.1, by
    change (ψ.1 ∘ₗ push ℤ f q) ∘ₗ boundary ℤ q = 0
    rw [← comp_push_boundary, show ψ.1 ∘ₗ boundary ℤ q = 0 from ψ.2.2, LinearMap.zero_comp]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cohomologyPullback (q : ℕ) :
    EquivariantCohomology ℤ π B' q →ₗ[ℤ] EquivariantCohomology ℤ π B q :=
  Submodule.mapQ _ _ (cocyclePullback f hf hfB q) <| by
    intro ψ hψ
    change ψ.1 ∈ equivariantCoboundaries ℤ π B' q at hψ
    change ψ.1 ∘ₗ push ℤ f q ∈ equivariantCoboundaries ℤ π B q
    cases q with
    | zero =>
      change ψ.1 = 0 at hψ
      rw [hψ, LinearMap.zero_comp]
      exact Submodule.zero_mem _
    | succ q =>
      obtain ⟨χ, hχ, e⟩ := hψ
      refine ⟨χ ∘ₗ push ℤ f q, comp_push_mem_equivariantCochains f hf hfB q hχ, ?_⟩
      rw [← e]
      exact (comp_push_boundary f q χ).symm

theorem cohomologyPullback_class (q : ℕ) (ψ : equivariantCocycles ℤ π B' q) :
    cohomologyPullback f hf hfB q (equivariantClass ℤ π ψ) =
      equivariantClass ℤ π (cocyclePullback f hf hfB q ψ) := rfl

end Pullback

section Splitting

variable (f : C(E, E')) (hf : ∀ (g : π) x, f (g • x) = g • f x) {B : Set E} {B' : Set E'}
  (hfB : MapsTo f B B') {n : ℕ} {z : Chains ℤ E n} {z' : Chains ℤ E' n}
  (hz : push ℤ f n z - z' ∈
    LinearMap.range (boundary ℤ n) ⊔ supportedIn ℤ B' n ⊔ twistRelations w n)

omit [MulAction π E] [ContinuousConstSMul π E] in
include hz in
theorem exists_decomposition :
    ∃ (a : Chains ℤ E' (n + 1)) (b c : Chains ℤ E' n),
      b ∈ supportedIn ℤ B' n ∧ c ∈ twistRelations w n ∧
        push ℤ f n z = z' + boundary ℤ n a + b + c := by
  obtain ⟨x, hx, c, hc, h⟩ := Submodule.mem_sup.1 hz
  obtain ⟨y, ⟨a, rfl⟩, b, hb, rfl⟩ := Submodule.mem_sup.1 hx
  exact ⟨a, b, c, hb, hc, by
    have : push ℤ f n z = z' + (boundary ℤ n a + b + c) := by
      rw [h, add_sub_cancel]
    rw [this]
    abel⟩

include hz hf hfB in
theorem homologyMap_cap_relative (p q : ℕ) (h : p + q = n)
    (ψ : equivariantCocycles ℤ π B' q)
    (hc : twistedCap w p q n h (cocyclePullback f hf hfB q ψ).1 z ∈
      (singularComplex ℤ E).cycles p)
    (hc' : twistedCap w p q n h ψ.1 z' ∈ (singularComplex ℤ E').cycles p) :
    (inducedMap ℤ f).homologyMap p ((singularComplex ℤ E).cycleClass _ hc) =
      (singularComplex ℤ E').cycleClass _ hc' := by
  obtain ⟨a, b, c, hb, hcc, e⟩ := exists_decomposition w f hz
  have hψb : ψ.1 ∘ₗ boundary ℤ q = 0 := ψ.2.2
  have hcap : push ℤ f p (twistedCap w p q n h (cocyclePullback f hf hfB q ψ).1 z) =
      twistedCap w p q n h ψ.1 z' +
        boundary ℤ p (twistedCap w (p + 1) q (n + 1) (by omega) ψ.1 a) := by
    change push ℤ f p (twistedCap w p q n h (ψ.1 ∘ₗ push ℤ f q) z) = _
    rw [push_twistedCap w f hf, e, map_add, map_add, map_add,
      twistedCap_eq_zero_of_supported w B' p q n h ψ.1 ψ.2.1.2 hb,
      twistedCap_eq_zero_of_twistRelations w p q n h ψ.1 ψ.2.1.1 hcc, add_zero, add_zero,
      twistedCap_boundary w p q n h ψ.1 hψb]
  refine (ChainMap.homologyMap_cycleClass (inducedMap ℤ f) hc).trans
    ((OAI.Topology.SingularHomology.Complex.cycleClass_eq_iff _ _ _).2
      ⟨twistedCap w (p + 1) q (n + 1) (by omega) ψ.1 a, ?_⟩)
  exact eq_sub_of_add_eq' hcap.symm

include hz hf in
theorem homologyMap_cap_absolute (hB' : ∀ g : π, MapsTo (translate π g) B' B') (p q : ℕ)
    (h : p + q = n) (ψ : equivariantCocycles ℤ π (∅ : Set E') q)
    (hc : (supportedComplex ℤ B).projection.f p
        (twistedCap w p q n h (cocyclePullback f hf (mapsTo_empty f ∅) q ψ).1 z) ∈
      (Relative.complex ℤ B).cycles p)
    (hc' : (supportedComplex ℤ B').projection.f p (twistedCap w p q n h ψ.1 z') ∈
      (Relative.complex ℤ B').cycles p) :
    (Relative.inducedMap ℤ B B' f hfB).homologyMap p ((Relative.complex ℤ B).cycleClass _ hc) =
      (Relative.complex ℤ B').cycleClass _ hc' := by
  obtain ⟨a, b, c, hb, hcc, e⟩ := exists_decomposition w f hz
  have hψb : ψ.1 ∘ₗ boundary ℤ q = 0 := ψ.2.2
  have hcap : push ℤ f p
        (twistedCap w p q n h (cocyclePullback f hf (mapsTo_empty f ∅) q ψ).1 z) =
      twistedCap w p q n h ψ.1 z' +
        boundary ℤ p (twistedCap w (p + 1) q (n + 1) (by omega) ψ.1 a) +
          twistedCap w p q n h ψ.1 b := by
    change push ℤ f p (twistedCap w p q n h (ψ.1 ∘ₗ push ℤ f q) z) = _
    rw [push_twistedCap w f hf, e, map_add, map_add, map_add,
      twistedCap_eq_zero_of_twistRelations w p q n h ψ.1 ψ.2.1.1 hcc, add_zero,
      twistedCap_boundary w p q n h ψ.1 hψb]
  refine (ChainMap.homologyMap_cycleClass (Relative.inducedMap ℤ B B' f hfB) hc).trans
    ((OAI.Topology.SingularHomology.Complex.cycleClass_eq_iff _ _ _).2
      ⟨(supportedComplex ℤ B').projection.f (p + 1)
        (twistedCap w (p + 1) q (n + 1) (by omega) ψ.1 a), ?_⟩)
  have h0 : (supportedIn ℤ B' p).mkQ (twistedCap w p q n h ψ.1 b) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (twistedCap_mem_supported w B' hB' p q n h ψ.1 hb)
  have h1 := congrArg (supportedIn ℤ B' p).mkQ hcap
  rw [map_add, map_add, h0, add_zero] at h1
  exact eq_sub_of_add_eq' h1.symm

end Splitting

theorem injective_and_surjective_of_section {Ha Ha' Hc Hc' : Type*} [AddCommGroup Ha]
    [AddCommGroup Ha'] [AddCommGroup Hc] [AddCommGroup Hc'] (D : Hc ≃ₗ[ℤ] Ha)
    (D' : Hc' ≃ₗ[ℤ] Ha') (pull : Hc' →ₗ[ℤ] Hc) (push : Ha →ₗ[ℤ] Ha')
    (h : ∀ u, push (D (pull u)) = D' u) :
    Injective pull ∧ Surjective push ∧ ((∀ x, push x = 0 → x = 0) → Surjective pull) := by
  refine ⟨fun a b hab => D'.injective ?_, fun y => ?_, fun hker v => ?_⟩
  · rw [← h, ← h, hab]
  · exact ⟨D (pull (D'.symm y)), by rw [h, D'.apply_symm_apply]⟩
  · refine ⟨D'.symm (push (D v)), D.injective ?_⟩
    have h0 := hker (D (pull (D'.symm (push (D v)))) - D v) (by
      rw [map_sub, h, D'.apply_symm_apply, sub_self])
    exact sub_eq_zero.1 h0

end Novikov.WallSurgery.Even
