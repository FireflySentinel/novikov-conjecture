module

public import Novikov.FiberModel
public import Novikov.OrientationSign

@[expose] public section

noncomputable section

open Set Function Module Metric CategoryTheory
open OAI.Topology.SingularHomology
open OAI.AlgebraicGeometry.CycleClass.Geometric
open scoped unitInterval Topology

namespace Novikov

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def Congruent (A : Set X) {n : ℕ} (a b : Chains ℤ X n) : Prop :=
  ∃ w : Chains ℤ X (n+1), a - b - Chains.boundary ℤ n w ∈ Chains.supportedIn ℤ A n

namespace Congruent

variable {A B : Set X} {n : ℕ} {a b c d : Chains ℤ X n}

theorem of_mem (h : a - b ∈ Chains.supportedIn ℤ A n) : Congruent A a b :=
  ⟨0,by rwa [map_zero,sub_zero]⟩

theorem of_eq (h : a = b) : Congruent A a b :=
  of_mem (by rw [h,sub_self]; exact Submodule.zero_mem _)

theorem symm (h : Congruent A a b) : Congruent A b a := by
  obtain ⟨w,hw⟩ := h
  refine ⟨-w,?_⟩
  have e : b - a - Chains.boundary ℤ n (-w) = -(a - b - Chains.boundary ℤ n w) := by
    rw [map_neg]
    abel
  rw [e]
  exact Submodule.neg_mem _ hw

theorem trans (h : Congruent A a b) (k : Congruent A b c) : Congruent A a c := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨v,hv⟩ := k
  refine ⟨w+v,?_⟩
  have e : a - c - Chains.boundary ℤ n (w+v) =
      (a - b - Chains.boundary ℤ n w) + (b - c - Chains.boundary ℤ n v) := by
    rw [map_add]
    abel
  rw [e]
  exact Submodule.add_mem _ hw hv

theorem zsmul (h : Congruent A a b) (k : ℤ) : Congruent A (k • a) (k • b) := by
  obtain ⟨w,hw⟩ := h
  refine ⟨k • w,?_⟩
  rw [map_zsmul,← smul_sub,← smul_sub]
  exact Submodule.smul_of_tower_mem _ k hw

theorem mono (h : Congruent A a b) (hs : A ⊆ B) : Congruent B a b := by
  obtain ⟨w,hw⟩ := h
  exact ⟨w,chains_supportedIn_mono hs hw⟩

theorem push (f : C(X, Y)) {B : Set Y} (hf : MapsTo f A B) (h : Congruent A a b) :
    Congruent B (Chains.push ℤ f n a) (Chains.push ℤ f n b) := by
  obtain ⟨w,hw⟩ := h
  refine ⟨Chains.push ℤ f (n+1) w,?_⟩
  rw [← Chains.push_boundary,← map_sub,← map_sub]
  exact chains_push_supported f hf hw

theorem boundary_mem {n : ℕ} {a b : Chains ℤ X (n+1)} (h : Congruent A a b)
    (ha : Chains.boundary ℤ n a ∈ Chains.supportedIn ℤ A n) :
    Chains.boundary ℤ n b ∈ Chains.supportedIn ℤ A n := by
  obtain ⟨w,hw⟩ := h
  obtain ⟨p,hp⟩ : ∃ p : Chains ℤ X (n+1), p = a - b - Chains.boundary ℤ (n+1) w := ⟨_,rfl⟩
  have hb : b = a - Chains.boundary ℤ (n+1) w - p := by
    rw [hp]
    abel
  rw [hb,map_sub,map_sub,boundary_square,sub_zero]
  refine Submodule.sub_mem _ ha ?_
  rw [← hp] at hw
  obtain ⟨q,rfl⟩ := exists_punctured_lift A p hw
  rw [← Chains.push_boundary]
  exact Chains.push_supportedIn ℤ (Chains.inclusion A) (A := univ) (fun x _ => x.2) _
    (Chains.mem_supportedIn_univ _)

end Congruent

theorem push_push {Z : Type} [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (n : ℕ)
    (c : Chains ℤ X n) :
    Chains.push ℤ g n (Chains.push ℤ f n c) = Chains.push ℤ (g.comp f) n c :=
  OAI.Topology.SingularHomology.push_comp ..

theorem congruent_of_homotopy {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g) (A : Set X)
    (B : Set Y) (hH : ∀ t, ∀ x ∈ A, H (t,x) ∈ B) {n : ℕ} (z : Chains ℤ X (n+1))
    (hz : Chains.boundary ℤ n z ∈ Chains.supportedIn ℤ A n) :
    Congruent B (Chains.push ℤ g (n+1) z) (Chains.push ℤ f (n+1) z) :=
  exists_relative_prism H A B hH z hz

theorem congruent_localize [T1Space X] {U : Set X} (hU : IsOpen U) (p : X) (hp : p ∈ U) {n : ℕ}
    (z : Chains ℤ X (n+1)) (hz : Chains.boundary ℤ n z ∈ Chains.supportedIn ℤ {p}ᶜ n) :
    ∃ z' : Chains ℤ U (n+1),
      Chains.boundary ℤ n z' ∈ Chains.supportedIn ℤ {u : U | u.1 ≠ p} n ∧
      Congruent {p}ᶜ (Chains.push ℤ (Chains.inclusion U) (n+1) z') z := by
  have hV : IsOpen ({p}ᶜ : Set X) := isOpen_compl_singleton
  have hcun : z ∈ Excision.unionChains ℤ U {p}ᶜ (n+1) := by
    refine chains_supportedIn_mono (fun x _ => ?_) (Chains.mem_supportedIn_univ z)
    by_cases h : x = p
    · exact Or.inl (h ▸ hp)
    · exact Or.inr h
  obtain ⟨y,-,hy⟩ := Excision.exists_small_representative (R := ℤ) hU hV z hcun (by
    refine (Subcomplex.projection_mem_cycles _).mpr ?_
    change Chains.boundary ℤ n z ∈ Excision.smallChains ℤ U {p}ᶜ n
    rw [Excision.smallChains_eq_sup]
    exact Submodule.mem_sup_right hz)
  rw [Excision.smallChains_eq_sup] at hy
  obtain ⟨a,ha,b,hb,hab⟩ := Submodule.mem_sup.mp hy
  obtain ⟨z',hz'⟩ := exists_punctured_lift U a ha
  have h : Congruent {p}ᶜ a z := by
    refine ⟨-y,?_⟩
    have e : a - z - Chains.boundary ℤ (n+1) (-y) = -b := by
      have e1 : z = Chains.boundary ℤ (n+1) y + (a+b) := by
        rw [hab]
        abel
      rw [map_neg,e1]
      abel
    rw [e]
    exact Submodule.neg_mem _ hb
  refine ⟨z',?_,hz' ▸ h⟩
  have ha' : Chains.boundary ℤ n a ∈ Chains.supportedIn ℤ {p}ᶜ n := h.symm.boundary_mem hz
  have himg : Chains.inclusion U '' {u : U | u.1 ≠ p} ⊆ range (Chains.inclusion U) :=
    image_subset_range _ _
  have hboth : Chains.boundary ℤ n a ∈ Chains.supportedIn ℤ (U ∩ {p}ᶜ) n := by
    have h1 : Chains.boundary ℤ n a ∈ Chains.supportedIn ℤ U n := by
      rw [← hz',← Chains.push_boundary]
      exact Chains.push_supportedIn ℤ (Chains.inclusion U) (A := univ) (fun x _ => x.2) _
        (Chains.mem_supportedIn_univ _)
    have e : Chains.simplicesIn (U ∩ {p}ᶜ) n =
        Chains.simplicesIn U n ∩ Chains.simplicesIn ({p}ᶜ : Set X) n := by
      ext σ₀
      exact ⟨fun h => ⟨fun t => (h t).1,fun t => (h t).2⟩,fun h t => ⟨h.1 t,h.2 t⟩⟩
    change _ ∈ Finsupp.supported ℤ ℤ _
    rw [e,Finsupp.supported_inter]
    exact ⟨h1,ha'⟩
  have himage : Chains.inclusion U '' {u : U | u.1 ≠ p} = U ∩ {p}ᶜ := by
    ext x
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact ⟨u.2,hu⟩
    · rintro ⟨h1,h2⟩
      exact ⟨⟨x,h1⟩,h2,rfl⟩
  rw [← himage,← Chains.map_supportedIn ℤ _ Topology.IsInducing.subtypeVal] at hboth
  obtain ⟨c,hc,hce⟩ := hboth
  have e : c = Chains.boundary ℤ n z' := by
    refine Chains.injective_push ℤ (Chains.inclusion U) Subtype.val_injective n ?_
    refine hce.trans ?_
    rw [← hz',Chains.push_boundary]
  exact e ▸ hc

theorem congruent_excision (i : C(X, Y)) (hi : Topology.IsOpenEmbedding i) [T1Space Y] (q : X)
    {n : ℕ} (z : Chains ℤ X (n+1))
    (hz : Chains.boundary ℤ n z ∈ Chains.supportedIn ℤ {q}ᶜ n)
    (h : Congruent {i q}ᶜ (Chains.push ℤ i (n+1) z) 0) : Congruent {q}ᶜ z 0 := by
  have hV : IsOpen ({i q}ᶜ : Set Y) := isOpen_compl_singleton
  have hcover : range i ∪ {i q}ᶜ = univ := by
    refine eq_univ_of_forall fun y => ?_
    by_cases e : y = i q
    · exact Or.inl ⟨q,e.symm⟩
    · exact Or.inr e
  have hq := Relative.excision (R := ℤ) (V := {i q}ᶜ) (f := i) hV hi hcover
  have hpre : i ⁻¹' {i q}ᶜ = {q}ᶜ := by
    ext x
    exact hi.injective.ne_iff
  have hmaps : MapsTo i {q}ᶜ {i q}ᶜ := fun x hx => hi.injective.ne hx
  have hq' : (Relative.inducedMap ℤ {q}ᶜ {i q}ᶜ i hmaps).QuasiIso := by
    have key : ∀ (S : Set X) (hS : MapsTo i S {i q}ᶜ), S = i ⁻¹' {i q}ᶜ →
        (Relative.inducedMap ℤ S {i q}ᶜ i hS).QuasiIso := by
      rintro S hS rfl
      exact hq
    exact key _ hmaps hpre.symm
  have hcyc : (Chains.supportedIn ℤ {q}ᶜ (n+1)).mkQ z ∈
      (Relative.complex ℤ ({q}ᶜ : Set X)).cycles (n+1) := by
    refine (Complex.mem_cycles_succ ..).mpr ?_
    change (Chains.supportedIn ℤ {q}ᶜ n).mkQ (Chains.boundary ℤ n z) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr hz
  have h0 : (Relative.inducedMap ℤ {q}ᶜ {i q}ᶜ i hmaps).homologyMap (n+1)
      ((Relative.complex ℤ ({q}ᶜ : Set X)).cycleClass _ hcyc) = 0 := by
    refine (ChainMap.homologyMap_cycleClass ..).trans ((Complex.cycleClass_eq_zero_iff ..).mpr ?_)
    obtain ⟨w,hw⟩ := h
    rw [sub_zero] at hw
    refine ⟨(Chains.supportedIn ℤ {i q}ᶜ (n+2)).mkQ w,?_⟩
    change (Chains.supportedIn ℤ {i q}ᶜ (n+1)).mkQ (Chains.boundary ℤ (n+1) w) =
      (Chains.supportedIn ℤ {i q}ᶜ (n+1)).mkQ (Chains.push ℤ i (n+1) z)
    refine ((Submodule.Quotient.eq _).mpr ?_).symm
    exact hw
  have h1 := (hq' (n+1)).injective (h0.trans (map_zero _).symm)
  obtain ⟨y,hy⟩ := (Complex.cycleClass_eq_zero_iff ..).mp h1
  obtain ⟨w,rfl⟩ := (Chains.supportedIn ℤ {q}ᶜ (n+2)).mkQ_surjective y
  refine ⟨w,?_⟩
  rw [sub_zero]
  exact (Submodule.Quotient.eq _).mp hy.symm

variable {d : ℕ}

theorem point_cycle (p : X) {c : Chains ℤ X (d+1)}
    (hc : Chains.boundary ℤ d c ∈ Chains.supportedIn ℤ {p}ᶜ d) :
    (Chains.supportedIn ℤ ({p}ᶜ : Set X) (d+1)).mkQ c ∈
      (Relative.complex ℤ ({p}ᶜ : Set X)).cycles (d+1) := by
  refine (Complex.mem_cycles_succ ..).mpr ?_
  change (Chains.supportedIn ℤ {p}ᶜ d).mkQ (Chains.boundary ℤ d c) = 0
  exact (Submodule.Quotient.mk_eq_zero _).mpr hc

def localPointClass (p : X) (c : Chains ℤ X (d+1))
    (hc : Chains.boundary ℤ d c ∈ Chains.supportedIn ℤ {p}ᶜ d) :
    LocalHomology.Cycles.localSingularHomology (TopCat.of X) p (d+1) :=
  (RealLocalHomology.Cycles.localEquivRelative (TopCat.of X) p (d+1)).symm
    ((Relative.complex ℤ ({p}ᶜ : Set X)).cycleClass _ (point_cycle p hc))

theorem congruent_of_pointClass_eq (p : X) {a b : Chains ℤ X (d+1)}
    (ha : Chains.boundary ℤ d a ∈ Chains.supportedIn ℤ {p}ᶜ d)
    (hb : Chains.boundary ℤ d b ∈ Chains.supportedIn ℤ {p}ᶜ d)
    (h : localPointClass p a ha = localPointClass p b hb) : Congruent {p}ᶜ a b := by
  have e := (RealLocalHomology.Cycles.localEquivRelative _ _ _).symm.injective h
  have h0 : (Relative.complex ℤ ({p}ᶜ : Set X)).cycleClass _
      (Submodule.sub_mem _ (point_cycle p ha) (point_cycle p hb)) = 0 :=
    (show _ = (Relative.complex ℤ ({p}ᶜ : Set X)).cycleClass _ (point_cycle p ha) -
      (Relative.complex ℤ ({p}ᶜ : Set X)).cycleClass _ (point_cycle p hb) from rfl).trans
      (sub_eq_zero.mpr e)
  obtain ⟨y,hy⟩ := (Complex.cycleClass_eq_zero_iff ..).mp h0
  obtain ⟨w,rfl⟩ := (Chains.supportedIn ℤ {p}ᶜ (d+2)).mkQ_surjective y
  refine ⟨w,?_⟩
  exact (Submodule.Quotient.eq _).mp hy.symm

theorem localPointClass_push (f : C(X, Y)) {p : X} {q : Y} (hf : MapsTo f {p}ᶜ {q}ᶜ)
    (c : Chains ℤ X (d+1)) (hc : Chains.boundary ℤ d c ∈ Chains.supportedIn ℤ {p}ᶜ d)
    (hfc : Chains.boundary ℤ d (Chains.push ℤ f (d+1) c) ∈ Chains.supportedIn ℤ {q}ᶜ d) :
    LocalHomology.Cycles.relativeSingularHomologyMap (TopCat.ofHom f) (A := {p}ᶜ) (B := {q}ᶜ) hf (d+1)
      (localPointClass p c hc) = localPointClass q (Chains.push ℤ f (d+1) c) hfc := by
  refine (RealLocalHomology.Cycles.localEquivRelative _ _ _).injective ?_
  refine (localEquivRelative_natural (TopCat.ofHom f) hf (d+1) _).trans ?_
  unfold localPointClass
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  exact ChainMap.homologyMap_cycleClass ..

theorem localPointClass_zsmul (p : X) (s : ℤ) (c : Chains ℤ X (d+1))
    (hc : Chains.boundary ℤ d c ∈ Chains.supportedIn ℤ {p}ᶜ d)
    (hsc : Chains.boundary ℤ d (s • c) ∈ Chains.supportedIn ℤ {p}ᶜ d) :
    localPointClass p (s • c) hsc = s • localPointClass p c hc := by
  have h : (Relative.complex ℤ ({p}ᶜ : Set X)).cycleClass _ (point_cycle p hsc) =
      s • (Relative.complex ℤ ({p}ᶜ : Set X)).cycleClass _ (point_cycle p hc) := by
    exact (Relative.complex ℤ ({p}ᶜ : Set X)).cycleClass_smul s (point_cycle p hc)
  unfold localPointClass
  rw [h,map_zsmul]

theorem localPointClass_openPartial (e : OpenPartialHomeomorph (Fin (d+1) → ℝ) (Fin (d+1) → ℝ))
    (f : C((Fin (d+1) → ℝ), (Fin (d+1) → ℝ))) (hfi : Function.Injective f) (hef : ∀ u, e u = f u)
    (h0 : (0 : Fin (d+1) → ℝ) ∈ e.source) (hz : e 0 = 0) (hf : MapsTo f {0}ᶜ {0}ᶜ)
    (c : Chains ℤ (Fin (d+1) → ℝ) (d+1))
    (hc : Chains.boundary ℤ d c ∈ Chains.supportedIn ℤ {0}ᶜ d)
    (hfc : Chains.boundary ℤ d (Chains.push ℤ f (d+1) c) ∈ Chains.supportedIn ℤ {0}ᶜ d) :
    (LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo
      (X := TopCat.of (Fin (d+1) → ℝ)) (Y := TopCat.of (Fin (d+1) → ℝ))
      e 0 0 h0 hz (d+1)).hom (localPointClass 0 c hc) =
      localPointClass 0 (Chains.push ℤ f (d+1) c) hfc := by
  have hmap := LocalChartMaps.Cycles.openPartialLocalHomologyIsoTo_eq_map
    (X := TopCat.of (Fin (d+1) → ℝ)) (Y := TopCat.of (Fin (d+1) → ℝ))
    e (TopCat.ofHom f) hfi 0 0 h0 hz ((hef 0).symm.trans hz) (fun u _ => hef u) (d+1)
  exact (ConcreteCategory.congr_hom hmap (localPointClass 0 c hc)).trans
    (localPointClass_push f hf c hc hfc)

theorem congruent_linear (L : (Fin (d+1) → ℝ) ≃L[ℝ] (Fin (d+1) → ℝ))
    (c : Chains ℤ (Fin (d+1) → ℝ) (d+1))
    (hc : Chains.boundary ℤ d c ∈ Chains.supportedIn ℤ {0}ᶜ d) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hsL : 0 < (s : ℝ) * (L : (Fin (d+1) → ℝ) →L[ℝ] (Fin (d+1) → ℝ)).det) :
    Congruent {0}ᶜ (Chains.push ℤ (L : C((Fin (d+1) → ℝ), (Fin (d+1) → ℝ))) (d+1) c) (s • c) := by
  have hf : MapsTo (L : C((Fin (d+1) → ℝ), (Fin (d+1) → ℝ))) {0}ᶜ {0}ᶜ :=
    fun x hx h => hx (L.injective (h.trans (map_zero L).symm))
  have hfc : Chains.boundary ℤ d (Chains.push ℤ
      (L : C((Fin (d+1) → ℝ), (Fin (d+1) → ℝ))) (d+1) c) ∈ Chains.supportedIn ℤ {0}ᶜ d := by
    rw [← Chains.push_boundary]
    exact chains_push_supported _ hf hc
  have hsc : Chains.boundary ℤ d (s • c) ∈ Chains.supportedIn ℤ {0}ᶜ d := by
    rw [map_zsmul]
    exact Submodule.smul_of_tower_mem _ s hc
  have h0 : (0 : Fin (d+1) → ℝ) ∈ L.toHomeomorph.toOpenPartialHomeomorph.source := mem_univ _
  have hz : L.toHomeomorph.toOpenPartialHomeomorph 0 = 0 := map_zero L
  have happ := localPointClass_openPartial L.toHomeomorph.toOpenPartialHomeomorph
    (L : C((Fin (d+1) → ℝ), (Fin (d+1) → ℝ))) L.injective (fun _ => rfl) h0 hz hf c hc hfc
  have hd : HasFDerivAt L.toHomeomorph.toOpenPartialHomeomorph
      (L : (Fin (d+1) → ℝ) →L[ℝ] (Fin (d+1) → ℝ)) 0 :=
    (L : (Fin (d+1) → ℝ) →L[ℝ] (Fin (d+1) → ℝ)).hasFDerivAt
  refine congruent_of_pointClass_eq 0 hfc hsc
    (happ.symm.trans (Eq.trans ?_ (localPointClass_zsmul 0 s c hc hsc).symm))
  rcases hs with rfl | rfl
  · rw [Int.cast_one,one_mul] at hsL
    have h := localIso_eq_id_of_det_pos (d+1) _ h0 hz _ hd hsL (d+1)
    exact (ConcreteCategory.congr_hom h (localPointClass 0 c hc)).trans (one_zsmul _).symm
  · rw [Int.cast_neg,Int.cast_one,neg_one_mul,neg_pos] at hsL
    exact (localIso_hom_eq_neg_of_det_neg d _ h0 hz _ hd hsL (localPointClass 0 c hc)).trans
      (neg_one_zsmul _).symm

theorem exists_straight_radius (g : (Fin (d+1) → ℝ) → (Fin (d+1) → ℝ)) (y₀ : Fin (d+1) → ℝ)
    (h0 : g y₀ = 0) (L : (Fin (d+1) → ℝ) ≃L[ℝ] (Fin (d+1) → ℝ))
    (hg : HasFDerivAt g (L : (Fin (d+1) → ℝ) →L[ℝ] (Fin (d+1) → ℝ)) y₀) :
    ∃ δ > 0, ∀ y ∈ ball y₀ δ, y ≠ y₀ → ∀ t : I, (1-(t:ℝ)) • g y + (t:ℝ) • L (y-y₀) ≠ 0 := by
  obtain ⟨K,hK,hKa⟩ : ∃ K : ℝ, 0 < K ∧ ∀ v, ‖v‖ ≤ K * ‖L v‖ := by
    refine ⟨‖(L.symm : (Fin (d+1) → ℝ) →L[ℝ] (Fin (d+1) → ℝ))‖ + 1,by positivity,fun v => ?_⟩
    have h := (L.symm : (Fin (d+1) → ℝ) →L[ℝ] (Fin (d+1) → ℝ)).le_opNorm (L v)
    rw [ContinuousLinearEquiv.coe_coe,L.symm_apply_apply] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  have hε : (0:ℝ) < (2*K)⁻¹ := by positivity
  have h := hg.isLittleO.def hε
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨δ,hδ,fun y hy hne t h => ?_⟩
  have hbound : ‖g y - L (y-y₀)‖ ≤ (2*K)⁻¹ * ‖y-y₀‖ := by
    have h := hsub hy
    change ‖g y - g y₀ - L (y-y₀)‖ ≤ (2*K)⁻¹ * ‖y-y₀‖ at h
    rwa [h0,sub_zero] at h
  have e : L (y-y₀) = (1-(t:ℝ)) • (L (y-y₀) - g y) := by
    have e1 : (1-(t:ℝ)) • g y = -((t:ℝ) • L (y-y₀)) := eq_neg_of_add_eq_zero_left h
    rw [smul_sub,e1,sub_neg_eq_add,← add_smul,sub_add_cancel,one_smul]
  have hn : ‖L (y-y₀)‖ ≤ (2*K)⁻¹ * ‖y-y₀‖ := by
    calc ‖L (y-y₀)‖ = ‖(1-(t:ℝ)) • (L (y-y₀) - g y)‖ := congrArg _ e
      _ = (1-(t:ℝ)) * ‖L (y-y₀) - g y‖ := by
          rw [norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr t.2.2)]
      _ ≤ 1 * ‖L (y-y₀) - g y‖ :=
          mul_le_mul_of_nonneg_right (sub_le_self _ t.2.1) (norm_nonneg _)
      _ ≤ (2*K)⁻¹ * ‖y-y₀‖ := by rwa [one_mul,norm_sub_rev]
  have hpos : 0 < ‖y-y₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have h1 : ‖y-y₀‖ ≤ K * ((2*K)⁻¹ * ‖y-y₀‖) :=
    (hKa _).trans (mul_le_mul_of_nonneg_left hn hK.le)
  have h2 : K * ((2*K)⁻¹ * ‖y-y₀‖) = ‖y-y₀‖/2 := by
    field_simp
  linarith

end Novikov
