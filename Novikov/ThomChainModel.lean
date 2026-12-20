module

public import Novikov.BorelSlantAugmentation
public import Novikov.ThomIsomorphism

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite Set
  OAI.Topology.SingularHomology
open scoped Simplicial Classical

namespace Novikov

open RationalStableSemiSimplicialData

theorem homologyMap_surjective_of_boundary {K L : ChainComplex (ModuleCat.{1} ℚ) ℤ} (f : K ⟶ L)
    (j : ℤ) (h : ∀ u : L.X j, L.d j (j-1) u = 0 →
      ∃ a : K.X j, K.d j (j-1) a = 0 ∧ ∃ w : L.X (j+1), L.d (j+1) j w = f.f j a - u) :
    Function.Surjective (homologyMap f j) := by
  intro z
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ j)).mp inferInstance z
  have hu : L.d j (j-1) (L.iCycles j c) = 0 :=
    ConcreteCategory.congr_hom (L.iCycles_d j (j-1)) c
  obtain ⟨a, ha, w, hw⟩ := h _ hu
  have hex : ∃ c' : K.cycles j, K.iCycles j c' = a := by
    let ψ : ModuleCat.of ℚ (ULift.{1} ℚ) ⟶ K.X j :=
      ModuleCat.ofHom ((ULift.moduleEquiv : ULift.{1} ℚ ≃ₗ[ℚ] ℚ).toLinearMap.smulRight a)
    have hψ : ψ ≫ K.d j (j-1) = 0 := by
      refine ConcreteCategory.hom_ext _ _ fun t => ?_
      change K.d j (j-1) (t.down • a) = 0
      rw [map_smul, ha, smul_zero]
    refine ⟨K.liftCycles ψ (j-1) (by simp) hψ (ULift.up 1), ?_⟩
    have e := ConcreteCategory.congr_hom (K.liftCycles_i ψ (j-1) (by simp) hψ) (ULift.up 1)
    refine e.trans ?_
    change (1:ℚ) • a = a
    exact one_smul ℚ a
  obtain ⟨c', hc'⟩ := hex
  have e : cyclesMap f j c' = c + L.toCycles (j+1) j w := by
    have hi : Function.Injective (L.iCycles j) :=
      (ModuleCat.mono_iff_injective (L.iCycles j)).mp inferInstance
    apply hi
    have hf := ConcreteCategory.congr_hom (cyclesMap_i f j) c'
    have ht : L.iCycles j (L.toCycles (j+1) j w) = L.d (j+1) j w :=
      ConcreteCategory.congr_hom (L.toCycles_i (j+1) j) w
    refine hf.trans (Eq.trans ?_ (map_add (L.iCycles j).hom _ _).symm)
    change f.f j (K.iCycles j c') = L.iCycles j c + L.iCycles j (L.toCycles (j+1) j w)
    rw [ht, hw, hc']
    exact (add_sub_cancel _ _).symm
  have hz : L.homologyπ j (L.toCycles (j+1) j w) = 0 :=
    ConcreteCategory.congr_hom (L.toCycles_comp_homologyπ (j+1) j) w
  refine ⟨K.homologyπ j c', ?_⟩
  refine (ConcreteCategory.congr_hom (homologyπ_naturality f j) c').trans ?_
  change L.homologyπ j (cyclesMap f j c') = L.homologyπ j c
  rw [e]
  exact (map_add (L.homologyπ j).hom _ _).trans
    ((congrArg (fun t => L.homologyπ j c + t) hz).trans (add_zero _))

theorem homologyMap_injective_of_boundary {K L : ChainComplex (ModuleCat.{1} ℚ) ℤ} (f : K ⟶ L)
    (j : ℤ) (h : ∀ a : K.X j, K.d j (j-1) a = 0 → (∃ w : L.X (j+1), L.d (j+1) j w = f.f j a) →
      ∃ v : K.X (j+1), K.d (j+1) j v = a) :
    Function.Injective (homologyMap f j) := by
  refine (injective_iff_map_eq_zero (homologyMap f j).hom).mpr fun z hz => ?_
  obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ j)).mp inferInstance z
  have ha : K.d j (j-1) (K.iCycles j c) = 0 :=
    ConcreteCategory.congr_hom (K.iCycles_d j (j-1)) c
  have h₁ : L.homologyπ j (cyclesMap f j c) = 0 :=
    (ConcreteCategory.congr_hom (homologyπ_naturality f j) c).symm.trans hz
  have hex := (ShortComplex.moduleCat_exact_iff _).mp
    (ShortComplex.exact_of_g_is_cokernel
      (ShortComplex.mk (L.toCycles (j+1) j) (L.homologyπ j) (L.toCycles_comp_homologyπ (j+1) j))
      (L.homologyIsCokernel (j+1) j (by simp)))
  obtain ⟨w, hw⟩ := hex (cyclesMap f j c) h₁
  have hw' : L.d (j+1) j w = f.f j (K.iCycles j c) := by
    have e := congrArg (fun t => L.iCycles j t) hw
    have ht : L.iCycles j (L.toCycles (j+1) j w) = L.d (j+1) j w :=
      ConcreteCategory.congr_hom (L.toCycles_i (j+1) j) w
    exact ht.symm.trans (e.trans (ConcreteCategory.congr_hom (cyclesMap_i f j) c))
  obtain ⟨v, hv⟩ := h _ ha ⟨w, hw'⟩
  have hc : c = K.toCycles (j+1) j v := by
    have hi : Function.Injective (K.iCycles j) :=
      (ModuleCat.mono_iff_injective (K.iCycles j)).mp inferInstance
    apply hi
    have ht : K.iCycles j (K.toCycles (j+1) j v) = K.d (j+1) j v :=
      ConcreteCategory.congr_hom (K.toCycles_i (j+1) j) v
    exact (ht.trans hv).symm
  rw [hc]
  exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ (j+1) j) v

abbrev oaiChains (C : OAI.Topology.SingularHomology.Complex.{0} ℚ) :
    ChainComplex (ModuleCat.{1} ℚ) ℕ :=
  ChainComplex.of (fun n => ModuleCat.of ℚ (ULift.{1} (C.M n)))
    (fun n => ModuleCat.ofHom ((ULift.moduleEquiv.symm.toLinearMap ∘ₗ C.d n) ∘ₗ
      ULift.moduleEquiv.toLinearMap))
    (fun n => by
      refine ConcreteCategory.hom_ext _ _ fun x => ?_
      apply ULift.down_injective
      exact C.d_sq n x.down)

theorem oaiChains_d (C : OAI.Topology.SingularHomology.Complex.{0} ℚ) (n : ℕ)
    (x : (oaiChains C).X (n+1)) :
    ((oaiChains C).d (n+1) n x).down = C.d n x.down := by
  change (ChainComplex.of.d (fun n => ModuleCat.of ℚ (ULift.{1} (C.M n)))
    (fun n => ModuleCat.ofHom ((ULift.moduleEquiv.symm.toLinearMap ∘ₗ C.d n) ∘ₗ
      ULift.moduleEquiv.toLinearMap)) (n+1) n x).down = C.d n x.down
  rw [ChainComplex.of_d]
  rfl

def oaiChainsMap {C D : OAI.Topology.SingularHomology.Complex.{0} ℚ}
    (f : OAI.Topology.SingularHomology.ChainMap C D) : oaiChains C ⟶ oaiChains D where
  f n := ModuleCat.ofHom ((ULift.moduleEquiv.symm.toLinearMap ∘ₗ f.f n) ∘ₗ
    ULift.moduleEquiv.toLinearMap)
  comm' i j h := by
    obtain rfl : i = j+1 := h.symm
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    apply ULift.down_injective
    change ((oaiChains D).d (j+1) j (ULift.up (f.f (j+1) x.down))).down =
      f.f j ((oaiChains C).d (j+1) j x).down
    rw [oaiChains_d, oaiChains_d]
    exact (f.comm j x.down).symm

abbrev oaiShifted (k : ℤ) (C : OAI.Topology.SingularHomology.Complex.{0} ℚ) :
    ChainComplex (ModuleCat.{1} ℚ) ℤ :=
  (oaiChains C).extend (stableLevelEmbedding k)

def oaiShiftedMap (k : ℤ) {C D : OAI.Topology.SingularHomology.Complex.{0} ℚ}
    (f : OAI.Topology.SingularHomology.ChainMap C D) : oaiShifted k C ⟶ oaiShifted k D :=
  extendMap (oaiChainsMap f) (stableLevelEmbedding k)

def oaiEquiv (k : ℤ) (C : OAI.Topology.SingularHomology.Complex.{0} ℚ) (n : ℕ) (j : ℤ)
    (h : (n:ℤ) - k = j) : (oaiShifted k C).X j ≃ₗ[ℚ] C.M n :=
  ((oaiChains C).extendXIso (stableLevelEmbedding k) h).toLinearEquiv.trans ULift.moduleEquiv

theorem oaiEquiv_d (k : ℤ) (C : OAI.Topology.SingularHomology.Complex.{0} ℚ) (n : ℕ) (i j : ℤ)
    (h : ((n+1 : ℕ):ℤ) - k = i) (h' : (n:ℤ) - k = j) (x : (oaiShifted k C).X i) :
    oaiEquiv k C n j h' ((oaiShifted k C).d i j x) = C.d n (oaiEquiv k C (n+1) i h x) := by
  have e : (oaiShifted k C).d i j = ((oaiChains C).extendXIso (stableLevelEmbedding k) h).hom ≫
      (oaiChains C).d (n+1) n ≫ ((oaiChains C).extendXIso (stableLevelEmbedding k) h').inv :=
    extend_d_eq _ _ h h'
  rw [e]
  change ((((oaiChains C).extendXIso (stableLevelEmbedding k) h').inv ≫
    ((oaiChains C).extendXIso (stableLevelEmbedding k) h').hom)
      ((oaiChains C).d (n+1) n
        (((oaiChains C).extendXIso (stableLevelEmbedding k) h).hom x))).down = _
  rw [Iso.inv_hom_id]
  exact oaiChains_d C n _

theorem oaiEquiv_mem_cycles (k : ℤ) (C : OAI.Topology.SingularHomology.Complex.{0} ℚ) (n : ℕ)
    (j : ℤ) (h : (n:ℤ) - k = j) (x : (oaiShifted k C).X j)
    (hx : (oaiShifted k C).d j (j-1) x = 0) : oaiEquiv k C n j h x ∈ C.cycles n := by
  cases n with
  | zero => exact Complex.mem_cycles_zero ..
  | succ m =>
    refine (Complex.mem_cycles_succ ..).mpr ?_
    have h' : (m:ℤ) - k = j-1 := by push_cast at h; omega
    have d := oaiEquiv_d k C m _ _ h h' x
    rw [hx, map_zero] at d
    exact d.symm

theorem oaiEquiv_map (k : ℤ) {C D : OAI.Topology.SingularHomology.Complex.{0} ℚ}
    (f : OAI.Topology.SingularHomology.ChainMap C D) (n : ℕ) (j : ℤ) (h : (n:ℤ) - k = j)
    (x : (oaiShifted k C).X j) :
    oaiEquiv k D n j h ((oaiShiftedMap k f).f j x) = f.f n (oaiEquiv k C n j h x) := by
  have e : (oaiShiftedMap k f).f j =
      ((oaiChains C).extendXIso (stableLevelEmbedding k) h).hom ≫ (oaiChainsMap f).f n ≫
        ((oaiChains D).extendXIso (stableLevelEmbedding k) h).inv :=
    extendMap_f _ _ h
  rw [e]
  change ((((oaiChains D).extendXIso (stableLevelEmbedding k) h).inv ≫
    ((oaiChains D).extendXIso (stableLevelEmbedding k) h).hom)
      ((oaiChainsMap f).f n
        (((oaiChains C).extendXIso (stableLevelEmbedding k) h).hom x))).down = _
  rw [Iso.inv_hom_id]
  rfl

theorem oaiShiftedMap_id (k : ℤ) (C : OAI.Topology.SingularHomology.Complex.{0} ℚ) :
    oaiShiftedMap k (OAI.Topology.SingularHomology.ChainMap.id C) = 𝟙 _ := by
  have e : oaiChainsMap (OAI.Topology.SingularHomology.ChainMap.id C) = 𝟙 _ := rfl
  unfold oaiShiftedMap
  rw [e, extendMap_id]

theorem oaiShiftedMap_comp (k : ℤ) {C D E : OAI.Topology.SingularHomology.Complex.{0} ℚ}
    (f : OAI.Topology.SingularHomology.ChainMap C D)
    (g : OAI.Topology.SingularHomology.ChainMap D E) :
    oaiShiftedMap k (g.comp f) = oaiShiftedMap k f ≫ oaiShiftedMap k g := by
  have e : oaiChainsMap (g.comp f) = oaiChainsMap f ≫ oaiChainsMap g := rfl
  unfold oaiShiftedMap
  rw [e, extendMap_comp]

theorem exists_single_map (K : ChainComplex (ModuleCat.{1} ℚ) ℤ) (j₀ : ℤ) (A : ModuleCat.{1} ℚ)
    (φ : K.homology j₀ ⟶
      ((HomologicalComplex.single (ModuleCat.{1} ℚ) (ComplexShape.down ℤ) j₀).obj A).homology j₀) :
    ∃ κ : K ⟶ (HomologicalComplex.single (ModuleCat.{1} ℚ) (ComplexShape.down ℤ) j₀).obj A,
      homologyMap κ j₀ = φ := by
  have hi : Function.Injective (K.iCycles j₀).hom :=
    (ModuleCat.mono_iff_injective (K.iCycles j₀)).mp inferInstance
  obtain ⟨t, ht⟩ := (K.iCycles j₀).hom.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let ρ : K.X j₀ ⟶ K.cycles j₀ := ModuleCat.ofHom t
  have hρ : K.iCycles j₀ ≫ ρ = 𝟙 _ := ModuleCat.hom_ext ht
  let e := singleObjHomologySelfIso (ComplexShape.down ℤ) j₀ A
  let ψ : K.X j₀ ⟶ A := ρ ≫ K.homologyπ j₀ ≫ φ ≫ e.hom
  have hψ : ∀ i, (ComplexShape.down ℤ).Rel i j₀ → K.d i j₀ ≫ ψ = 0 := by
    intro i _
    have h : K.d i j₀ ≫ ρ = K.toCycles i j₀ := by
      rw [← K.toCycles_i i j₀, Category.assoc, hρ, Category.comp_id]
    change K.d i j₀ ≫ ρ ≫ K.homologyπ j₀ ≫ φ ≫ e.hom = 0
    rw [← Category.assoc, h, ← Category.assoc, K.toCycles_comp_homologyπ, zero_comp]
  refine ⟨mkHomToSingle ψ hψ, ?_⟩
  refine (cancel_mono e.hom).1 ((cancel_epi (K.homologyπ j₀)).1 ?_)
  rw [← Category.assoc, homologyπ_naturality, Category.assoc,
    homologyπ_singleObjHomologySelfIso_hom, singleObjCyclesSelfIso_hom, ← Category.assoc,
    cyclesMap_i, Category.assoc, mkHomToSingle_f, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change K.iCycles j₀ ≫ ρ ≫ K.homologyπ j₀ ≫ φ ≫ e.hom = _
  rw [← Category.assoc, hρ, Category.id_comp]

theorem homologyClass_eq_zero_iff {K : ChainComplex (ModuleCat.{1} ℚ) ℤ} (j : ℤ) (c : K.cycles j) :
    K.homologyπ j c = 0 ↔ ∃ w : K.X (j+1), K.d (j+1) j w = K.iCycles j c := by
  have ht (w : K.X (j+1)) : K.iCycles j (K.toCycles (j+1) j w) = K.d (j+1) j w :=
    ConcreteCategory.congr_hom (K.toCycles_i (j+1) j) w
  constructor
  · intro h
    have hex := (ShortComplex.moduleCat_exact_iff _).mp
      (ShortComplex.exact_of_g_is_cokernel
        (ShortComplex.mk (K.toCycles (j+1) j) (K.homologyπ j) (K.toCycles_comp_homologyπ (j+1) j))
        (K.homologyIsCokernel (j+1) j (by simp)))
    obtain ⟨w, hw⟩ := hex c h
    exact ⟨w, (ht w).symm.trans (congrArg (K.iCycles j) hw)⟩
  · rintro ⟨w, hw⟩
    have hc : c = K.toCycles (j+1) j w := by
      have hi : Function.Injective (K.iCycles j) :=
        (ModuleCat.mono_iff_injective (K.iCycles j)).mp inferInstance
      exact hi (hw.symm.trans (ht w).symm)
    rw [hc]
    exact ConcreteCategory.congr_hom (K.toCycles_comp_homologyπ (j+1) j) w

theorem exists_cycles_of_d_eq_zero {K : ChainComplex (ModuleCat.{1} ℚ) ℤ} (j : ℤ) (a : K.X j)
    (ha : K.d j (j-1) a = 0) : ∃ c : K.cycles j, K.iCycles j c = a := by
  let ψ : ModuleCat.of ℚ (ULift.{1} ℚ) ⟶ K.X j :=
    ModuleCat.ofHom ((ULift.moduleEquiv : ULift.{1} ℚ ≃ₗ[ℚ] ℚ).toLinearMap.smulRight a)
  have hψ : ψ ≫ K.d j (j-1) = 0 := by
    refine ConcreteCategory.hom_ext _ _ fun t => ?_
    change K.d j (j-1) (t.down • a) = 0
    rw [map_smul, ha, smul_zero]
  refine ⟨K.liftCycles ψ (j-1) (by simp) hψ (ULift.up 1), ?_⟩
  have e := ConcreteCategory.congr_hom (K.liftCycles_i ψ (j-1) (by simp) hψ) (ULift.up 1)
  refine e.trans ?_
  change (1:ℚ) • a = a
  exact one_smul ℚ a

theorem homologyPair_of_boundary {T A B : ChainComplex (ModuleCat.{1} ℚ) ℤ} (f : T ⟶ A)
    (g : T ⟶ B) (j : ℤ)
    (hinj : ∀ a : T.X j, T.d j (j-1) a = 0 →
      (∃ w : A.X (j+1), A.d (j+1) j w = f.f j a) →
      (∃ w : B.X (j+1), B.d (j+1) j w = g.f j a) → ∃ v : T.X (j+1), T.d (j+1) j v = a)
    (hsurj : ∀ (u : A.X j) (u' : B.X j), A.d j (j-1) u = 0 → B.d j (j-1) u' = 0 →
      ∃ a : T.X j, T.d j (j-1) a = 0 ∧ (∃ w : A.X (j+1), A.d (j+1) j w = f.f j a - u) ∧
        (∃ w : B.X (j+1), B.d (j+1) j w = g.f j a - u')) :
    (∀ a : T.homology j, homologyMap f j a = 0 → homologyMap g j a = 0 → a = 0) ∧
    (∀ (b : A.homology j) (c : B.homology j),
      ∃ a : T.homology j, homologyMap f j a = b ∧ homologyMap g j a = c) := by
  have natural {K L : ChainComplex (ModuleCat.{1} ℚ) ℤ} (φ : K ⟶ L) (c : K.cycles j) :
      homologyMap φ j (K.homologyπ j c) = L.homologyπ j (cyclesMap φ j c) :=
    ConcreteCategory.congr_hom (homologyπ_naturality φ j) c
  have cyc {K L : ChainComplex (ModuleCat.{1} ℚ) ℤ} (φ : K ⟶ L) (c : K.cycles j) :
      L.iCycles j (cyclesMap φ j c) = φ.f j (K.iCycles j c) :=
    ConcreteCategory.congr_hom (cyclesMap_i φ j) c
  have closed {K : ChainComplex (ModuleCat.{1} ℚ) ℤ} (c : K.cycles j) :
      K.d j (j-1) (K.iCycles j c) = 0 :=
    ConcreteCategory.congr_hom (K.iCycles_d j (j-1)) c
  constructor
  · intro z hf hg
    obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (T.homologyπ j)).mp inferInstance z
    rw [natural, homologyClass_eq_zero_iff] at hf hg
    obtain ⟨v, hv⟩ := hinj (T.iCycles j c) (closed c)
      (by obtain ⟨w, hw⟩ := hf; exact ⟨w, hw.trans (cyc f c)⟩)
      (by obtain ⟨w, hw⟩ := hg; exact ⟨w, hw.trans (cyc g c)⟩)
    exact (homologyClass_eq_zero_iff j c).mpr ⟨v, hv⟩
  · intro b b'
    obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective (A.homologyπ j)).mp inferInstance b
    obtain ⟨c', rfl⟩ := (ModuleCat.epi_iff_surjective (B.homologyπ j)).mp inferInstance b'
    obtain ⟨a, ha, hf, hg⟩ := hsurj _ _ (closed c) (closed c')
    obtain ⟨z, hz⟩ := exists_cycles_of_d_eq_zero j a ha
    have key {L : ChainComplex (ModuleCat.{1} ℚ) ℤ} (φ : T ⟶ L) (y : L.cycles j)
        (h : ∃ w : L.X (j+1), L.d (j+1) j w = φ.f j a - L.iCycles j y) :
        homologyMap φ j (T.homologyπ j z) = L.homologyπ j y := by
      rw [natural]
      refine sub_eq_zero.mp ((map_sub (L.homologyπ j).hom _ _).symm.trans ?_)
      refine (homologyClass_eq_zero_iff j _).mpr ?_
      obtain ⟨w, hw⟩ := h
      refine ⟨w, hw.trans (Eq.trans ?_ (map_sub (L.iCycles j).hom _ _).symm)⟩
      change φ.f j a - L.iCycles j y = L.iCycles j (cyclesMap φ j z) - L.iCycles j y
      rw [cyc, hz]
    exact ⟨T.homologyπ j z, key f c hf, key g c' hg⟩

theorem biprod_lift_quasiIso {T A B : ChainComplex (ModuleCat.{1} ℚ) ℤ} (f : T ⟶ A) (g : T ⟶ B)
    (hinj : ∀ (j : ℤ) (a : T.homology j), homologyMap f j a = 0 → homologyMap g j a = 0 → a = 0)
    (hsurj : ∀ (j : ℤ) (b : A.homology j) (c : B.homology j),
      ∃ a : T.homology j, homologyMap f j a = b ∧ homologyMap g j a = c) :
    QuasiIso (biprod.lift f g) := by
  refine ⟨fun j => (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ?_⟩
  have h₁ : homologyMap (biprod.lift f g) j ≫ homologyMap (biprod.fst : A ⊞ B ⟶ A) j =
      homologyMap f j := by rw [← homologyMap_comp, biprod.lift_fst]
  have h₂ : homologyMap (biprod.lift f g) j ≫ homologyMap (biprod.snd : A ⊞ B ⟶ B) j =
      homologyMap g j := by rw [← homologyMap_comp, biprod.lift_snd]
  have total (z : (A ⊞ B : ChainComplex (ModuleCat.{1} ℚ) ℤ).homology j) :
      homologyMap (biprod.inl : A ⟶ A ⊞ B) j (homologyMap (biprod.fst : A ⊞ B ⟶ A) j z) +
        homologyMap (biprod.inr : B ⟶ A ⊞ B) j (homologyMap (biprod.snd : A ⊞ B ⟶ B) j z) = z := by
    have e : homologyMap (biprod.fst : A ⊞ B ⟶ A) j ≫ homologyMap (biprod.inl : A ⟶ A ⊞ B) j +
        homologyMap (biprod.snd : A ⊞ B ⟶ B) j ≫ homologyMap (biprod.inr : B ⟶ A ⊞ B) j =
        𝟙 _ := by
      rw [← homologyMap_comp, ← homologyMap_comp, ← homologyMap_add, biprod.total, homologyMap_id]
    exact ConcreteCategory.congr_hom e z
  have bij : Function.Bijective (homologyMap (biprod.lift f g) j) := by
    constructor
    · refine (injective_iff_map_eq_zero (homologyMap (biprod.lift f g) j).hom).mpr fun a ha => ?_
      change homologyMap (biprod.lift f g) j a = 0 at ha
      refine hinj j a ?_ ?_
      · rw [← h₁]
        change homologyMap (biprod.fst : A ⊞ B ⟶ A) j (homologyMap (biprod.lift f g) j a) = 0
        rw [ha, map_zero]
      · rw [← h₂]
        change homologyMap (biprod.snd : A ⊞ B ⟶ B) j (homologyMap (biprod.lift f g) j a) = 0
        rw [ha, map_zero]
    · intro z
      obtain ⟨a, ha, hb⟩ := hsurj j (homologyMap (biprod.fst : A ⊞ B ⟶ A) j z)
        (homologyMap (biprod.snd : A ⊞ B ⟶ B) j z)
      refine ⟨a, (total _).symm.trans (Eq.trans ?_ (total z))⟩
      have e₁ := (ConcreteCategory.congr_hom h₁ a).trans ha
      have e₂ := (ConcreteCategory.congr_hom h₂ a).trans hb
      change homologyMap (biprod.fst : A ⊞ B ⟶ A) j (homologyMap (biprod.lift f g) j a) = _ at e₁
      change homologyMap (biprod.snd : A ⊞ B ⟶ B) j (homologyMap (biprod.lift f g) j a) = _ at e₂
      rw [e₁, e₂]
  exact (ConcreteCategory.isIso_iff_bijective _).mpr bij

theorem oaiShifted_subsingleton (k : ℤ) (C : OAI.Topology.SingularHomology.Complex.{0} ℚ) (j : ℤ)
    (h : j + k < 0) : Subsingleton ((oaiShifted k C).X j) :=
  ModuleCat.subsingleton_of_isZero (isZero_extend_X _ _ _ fun i hi => by
    change (i:ℤ) - k = j at hi
    omega)

def singularShiftedEquiv (k : ℤ) (X : Type) [TopologicalSpace X] (n : ℕ) (j : ℤ)
    (h : (n:ℤ) - k = j) : (shiftedSingular k X).X j ≃ₗ[ℚ] Chains ℚ X n :=
  (shiftedIso k X n j h).toLinearEquiv.trans (singularChainsEquiv X n)

theorem singularShiftedEquiv_d (k : ℤ) (X : Type) [TopologicalSpace X] (n : ℕ) (i j : ℤ)
    (h : ((n+1 : ℕ):ℤ) - k = i) (h' : (n:ℤ) - k = j) (x : (shiftedSingular k X).X i) :
    singularShiftedEquiv k X n j h' ((shiftedSingular k X).d i j x) =
      Chains.boundary ℚ n (singularShiftedEquiv k X (n+1) i h x) := by
  rw [shiftedSingular_d k X (n+1) n i j h h']
  change singularChainsEquiv X n (((shiftedIso k X n j h').inv ≫ (shiftedIso k X n j h').hom)
    ((singularChains X).d (n+1) n ((shiftedIso k X (n+1) i h).hom x))) = _
  rw [Iso.inv_hom_id]
  exact singularChainsEquiv_d n _

theorem singularShiftedEquiv_map (k : ℤ) {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(X, Y)) (n : ℕ) (j : ℤ) (h : (n:ℤ) - k = j) (x : (shiftedSingular k X).X j) :
    singularShiftedEquiv k Y n j h ((shiftedSetChainMap (singularDeltaMap g) k).f j x) =
      Chains.push ℚ g n (singularShiftedEquiv k X n j h x) := by
  have e : (shiftedSetChainMap (singularDeltaMap g) k).f j =
      (shiftedIso k X n j h).hom ≫ (singularChainsMap g).f n ≫ (shiftedIso k Y n j h).inv :=
    extendMap_f _ _ h
  rw [e]
  change singularChainsEquiv Y n (((shiftedIso k Y n j h).inv ≫ (shiftedIso k Y n j h).hom)
    ((singularChainsMap g).f n ((shiftedIso k X n j h).hom x))) = _
  rw [Iso.inv_hom_id]
  have c : (singularChainsEquiv Y n).toLinearMap.comp ((singularChainsMap g).f n).hom =
      (Chains.push ℚ g n).comp (singularChainsEquiv X n).toLinearMap := by
    refine Finsupp.lhom_ext' fun τ => LinearMap.ext_ring ?_
    change singularChainsEquiv Y n ((singularChainsMap g).f n (singularBasis n τ.down)) =
      Chains.push ℚ g n (singularChainsEquiv X n (singularBasis n τ.down))
    rw [singularChainsMap_basis, singularChainsEquiv_basis, singularChainsEquiv_basis,
      Chains.push_generator]
  exact LinearMap.congr_fun c _

theorem shiftedSingular_subsingleton (k : ℤ) (X : Type) [TopologicalSpace X] (j : ℤ)
    (h : j + k < 0) : Subsingleton ((shiftedSingular k X).X j) :=
  ModuleCat.subsingleton_of_isZero (isZero_extend_X _ _ _ fun i hi => by
    change (i:ℤ) - k = j at hi
    omega)

theorem shiftedSingular_homology_subsingleton (k : ℤ) (X : Type) [TopologicalSpace X]
    [ContractibleSpace X] (d : ℤ) (hd : 0 < d + k) :
    Subsingleton ((shiftedSingular k X).homology d) := by
  have h (z : (shiftedSingular k X).homology d) : z = 0 := by
    obtain ⟨c, rfl⟩ := (ModuleCat.epi_iff_surjective
      ((shiftedSingular k X).homologyπ d)).mp inferInstance z
    refine (homologyClass_eq_zero_iff d c).mpr ?_
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (((n+1 : ℕ)) : ℤ) - k = d := ⟨(d+k-1).toNat, by omega⟩
    have hn0 : (n:ℤ) - k = d-1 := by push_cast at hn; omega
    have hn2 : (((n+2 : ℕ)) : ℤ) - k = d+1 := by push_cast at hn ⊢; omega
    let x := singularShiftedEquiv k X (n+1) d hn ((shiftedSingular k X).iCycles d c)
    have hx : x ∈ (singularComplex ℚ X).cycles (n+1) := by
      refine (Complex.mem_cycles_succ ..).mpr ?_
      have e := singularShiftedEquiv_d k X n _ _ hn hn0 ((shiftedSingular k X).iCycles d c)
      have z : (shiftedSingular k X).d d (d-1) ((shiftedSingular k X).iCycles d c) = 0 :=
        ConcreteCategory.congr_hom ((shiftedSingular k X).iCycles_d d (d-1)) c
      rw [z, map_zero] at e
      exact e.symm
    have : Subsingleton (Homology ℚ X (n+1)) := Chains.subsingleton_of_contractible ..
    obtain ⟨y, hy⟩ := (Complex.cycleClass_eq_zero_iff _ hx).mp (Subsingleton.elim _ _)
    refine ⟨(singularShiftedEquiv k X (n+2) _ hn2).symm y, ?_⟩
    apply (singularShiftedEquiv k X (n+1) d hn).injective
    exact (singularShiftedEquiv_d k X (n+1) _ _ hn2 hn _).trans
      ((congrArg (Chains.boundary ℚ (n+1)) (LinearEquiv.apply_symm_apply _ _)).trans hy)
  exact ⟨fun a b => (h a).trans (h b).symm⟩

namespace ThomSpace

variable (q r : ℕ) (Y : Type) [TopologicalSpace Y]

def nonzeroSet : Set (ThomSpace q (r+2) Y) := {t | 0 < height t}

abbrev relativeComplex : OAI.Topology.SingularHomology.Complex.{0} ℚ :=
  (Chains.supportedComplex ℚ (nonzeroSet q r Y)).quotientComplex

abbrev relativeProjection : OAI.Topology.SingularHomology.ChainMap
    (singularComplex ℚ (ThomSpace q (r+2) Y)) (relativeComplex q r Y) :=
  (Chains.supportedComplex ℚ (nonzeroSet q r Y)).projection

variable {q r Y} {Y' : Type} [TopologicalSpace Y']

theorem mapsTo_nonzeroSet (g : C(Y, Y')) :
    MapsTo (map (q:=q) (k:=r+2) g) (nonzeroSet q r Y) (nonzeroSet q r Y') := by
  intro t ht
  change 0 < height (map g t)
  rw [height_map]
  exact ht

def relativeMap (g : C(Y, Y')) : OAI.Topology.SingularHomology.ChainMap
    (relativeComplex q r Y) (relativeComplex q r Y') :=
  Relative.inducedMap ℚ _ _ (map g) (mapsTo_nonzeroSet g)

theorem relativeProjection_mem_iff (n : ℕ) (x : Chains ℚ (ThomSpace q (r+2) Y) n) :
    (relativeProjection q r Y).f n x = 0 ↔ x ∈ Chains.supportedIn ℚ (nonzeroSet q r Y) n :=
  Submodule.Quotient.mk_eq_zero _

theorem rational_boundary (m : ℕ) (hm : m+1 < r+2)
    (z : Chains ℚ (ThomSpace q (r+2) Y) (m+1)) (hz : Chains.boundary ℚ m z = 0) :
    ∃ w, Chains.boundary ℚ (m+1) w = z := by
  obtain ⟨N, hN, x, hx⟩ := exists_rationalChains_eq_smul z
  have hxz : Chains.boundary ℤ m x = 0 := by
    have e : rationalChains _ m (Chains.boundary ℤ m x) = 0 := by
      rw [rationalChains_boundary, hx, map_smul, hz, smul_zero]
    refine Finsupp.mapRange_injective (algebraMap ℤ ℚ) (map_zero _)
      (algebraMap ℤ ℚ).injective_int ?_
    exact e.trans Finsupp.mapRange_zero.symm
  obtain ⟨w, hw⟩ := exists_bound hm x hxz
  refine ⟨(N:ℚ)⁻¹ • rationalChains _ (m+2) w, ?_⟩
  have h : Chains.boundary ℚ (m+1) (rationalChains _ (m+2) w) = (N:ℚ) • z := by
    rw [← rationalChains_boundary, ← hw, hx]
  rw [map_smul, h, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN), one_smul]

theorem relative_boundary (n : ℕ) (hn : n < r+2) (c : (relativeComplex q r Y).M n)
    (hc : c ∈ (relativeComplex q r Y).cycles n) :
    ∃ w, (relativeComplex q r Y).d n w = c := by
  let V := nonzeroSet q r Y
  let A := Chains.supportedComplex ℚ V
  obtain ⟨x, rfl⟩ : ∃ x : Chains ℚ (ThomSpace q (r+2) Y) n,
      (relativeProjection q r Y).f n x = c := A.shortExact.surjective n c
  have key : ∃ w : Chains ℚ (ThomSpace q (r+2) Y) (n+1),
      x - Chains.boundary ℚ n w ∈ Chains.supportedIn ℚ V n := by
    have hV : ContractibleSpace V := contractible_nonzero
    have hbase : (base : ThomSpace q (r+2) Y) ∈ V := by
      change 0 < height (base : ThomSpace q (r+2) Y)
      exact zero_lt_one
    cases n with
    | zero =>
      have : PathConnectedSpace (ThomSpace q (r+2) Y) :=
        ⟨⟨base⟩, fun a b => (joined_base (by omega) a).trans (joined_base (by omega) b).symm⟩
      refine ⟨Endpoints.pathLift ℚ base x, ?_⟩
      rw [Endpoints.boundary_pathLift, sub_sub_cancel]
      refine Submodule.smul_mem _ _ (Chains.generator_mem_supported fun _ => ?_)
      exact hbase
    | succ m =>
      have hd : Chains.boundary ℚ m x ∈ Chains.supportedIn ℚ V m :=
        (Subcomplex.projection_mem_cycles _).mp hc
      rw [← Chains.range_push_inclusion] at hd
      obtain ⟨y, hy⟩ := hd
      have hb : ∃ b : Chains ℚ V (m+1), Chains.boundary ℚ m b = y := by
        cases m with
        | zero =>
          have hy0 : Chains.augment ℚ y = 0 := by
            have h : Chains.augment ℚ (Chains.push ℚ (Chains.inclusion V) 0 y) = 0 := by
              rw [hy, Chains.augment_boundary]
            have c : (Chains.augment ℚ).comp (Chains.push ℚ (Chains.inclusion V) 0) =
                Chains.augment ℚ := Chains.hom_ext fun τ => by
              rw [LinearMap.comp_apply, Chains.push_generator, Chains.augment_generator,
                Chains.augment_generator]
            rwa [← c, LinearMap.comp_apply]
          have : Nonempty V := ⟨⟨base, hbase⟩⟩
          refine ⟨Endpoints.pathLift ℚ ⟨base, hbase⟩ y, ?_⟩
          rw [Endpoints.boundary_pathLift, hy0, zero_smul, sub_zero]
        | succ p =>
          have hyc : y ∈ (singularComplex ℚ V).cycles (p+1) := by
            refine (Complex.mem_cycles_succ ..).mpr ?_
            refine Chains.injective_push ℚ (Chains.inclusion V) Subtype.val_injective p ?_
            change Chains.push ℚ (Chains.inclusion V) p (Chains.boundary ℚ p y) = _
            rw [Chains.push_boundary, hy]
            exact ((singularComplex ℚ _).d_sq p x).trans (map_zero _).symm
          have : Subsingleton (Homology ℚ V (p+1)) := Chains.subsingleton_of_contractible ..
          exact (Complex.cycleClass_eq_zero_iff _ hyc).mp (Subsingleton.elim _ _)
      obtain ⟨b, hb⟩ := hb
      let bb := Chains.push ℚ (Chains.inclusion V) (m+1) b
      have hbb : Chains.boundary ℚ m (x - bb) = 0 := by
        rw [map_sub, ← Chains.push_boundary, hb, hy, sub_self]
      obtain ⟨w, hw⟩ := rational_boundary m hn (x - bb) hbb
      refine ⟨w, ?_⟩
      rw [hw, sub_sub_cancel]
      exact Chains.push_inclusion_mem ℚ V b
  obtain ⟨w, hw⟩ := key
  refine ⟨(relativeProjection q r Y).f (n+1) w, ?_⟩
  have e : (relativeComplex q r Y).d n ((relativeProjection q r Y).f (n+1) w) =
      (relativeProjection q r Y).f n (Chains.boundary ℚ n w) :=
    ((relativeProjection q r Y).comm n w).symm
  exact e.trans ((Submodule.Quotient.eq (Chains.supportedIn ℚ V n)).mpr hw).symm

theorem relativeMap_id : relativeMap (q:=q) (r:=r) (ContinuousMap.id Y) =
    OAI.Topology.SingularHomology.ChainMap.id (relativeComplex q r Y) := by
  refine OAI.Topology.SingularHomology.ChainMap.ext (funext fun n => LinearMap.ext fun c => ?_)
  obtain ⟨x, rfl⟩ : ∃ x : Chains ℚ (ThomSpace q (r+2) Y) n,
      (relativeProjection q r Y).f n x = c :=
    (Chains.supportedComplex ℚ (nonzeroSet q r Y)).shortExact.surjective n c
  change (relativeProjection q r Y).f n (Chains.push ℚ (map (ContinuousMap.id Y)) n x) =
    (relativeProjection q r Y).f n x
  have e : map (q:=q) (k:=r+2) (ContinuousMap.id Y) = ContinuousMap.id _ :=
    ContinuousMap.ext fun z => map_continuousMap_id z
  rw [e, push_id]

theorem relativeMap_comp {Y'' : Type} [TopologicalSpace Y''] (g : C(Y, Y')) (g' : C(Y', Y'')) :
    relativeMap (q:=q) (r:=r) (g'.comp g) = (relativeMap g').comp (relativeMap g) := by
  refine OAI.Topology.SingularHomology.ChainMap.ext (funext fun n => LinearMap.ext fun c => ?_)
  obtain ⟨x, rfl⟩ : ∃ x : Chains ℚ (ThomSpace q (r+2) Y) n,
      (relativeProjection q r Y).f n x = c :=
    (Chains.supportedComplex ℚ (nonzeroSet q r Y)).shortExact.surjective n c
  change (relativeProjection q r Y'').f n (Chains.push ℚ (map (g'.comp g)) n x) =
    (relativeProjection q r Y'').f n (Chains.push ℚ (map g') n (Chains.push ℚ (map g) n x))
  have e : map (q:=q) (k:=r+2) (g'.comp g) = (map g').comp (map g) :=
    ContinuousMap.ext fun z => map_continuousMap_comp _ _ z
  rw [e, push_comp]

variable (F : FiberClass r)

def thomChainLevel (n : ℕ) : Chains ℚ (OrientedPlane q (r+2) × Y) n →ₗ[ℚ]
    (relativeComplex q r Y).M (r+2+n) :=
  ((relativeProjection q r Y).f (r+2+n)).comp
    ((Chains.push ℚ (universalDisk q (r+2) Y) (r+2+n)).comp (F.thom ContinuousMap.fst n))

theorem thomChainLevel_boundary (n : ℕ) (c : Chains ℚ (OrientedPlane q (r+2) × Y) (n+1)) :
    (relativeComplex q r Y).d (r+2+n) (thomChainLevel F (n+1) c) =
      thomChainLevel F n (Chains.boundary ℚ n c) := by
  let P : C(OrientedPlane q (r+2) × Y, OrientedPlane q (r+2)) := ContinuousMap.fst
  have e : (relativeComplex q r Y).d (r+2+n) (thomChainLevel F (n+1) c) =
      (relativeProjection q r Y).f (r+2+n) (Chains.boundary ℚ (r+2+n)
        (Chains.push ℚ (universalDisk q (r+2) Y) (r+2+n+1) (F.thom P (n+1) c))) :=
    ((relativeProjection q r Y).comm (r+2+n) _).symm
  have h : Chains.boundary ℚ (r+2+n)
        (Chains.push ℚ (universalDisk q (r+2) Y) (r+2+n+1) (F.thom P (n+1) c)) -
      Chains.push ℚ (universalDisk q (r+2) Y) (r+2+n) (F.thom P n (Chains.boundary ℚ n c)) ∈
      Chains.supportedIn ℚ (nonzeroSet q r Y) (r+2+n) := by
    rw [← Chains.push_boundary, ← map_sub]
    exact Chains.push_supportedIn ℚ (universalDisk q (r+2) Y)
      (bundleMap_punctured _ _) _ (F.thom_boundary P n c)
  exact e.trans ((Submodule.Quotient.eq _).mpr h)

theorem thomChainLevel_zero (c : Chains ℚ (OrientedPlane q (r+2) × Y) 0) :
    (relativeComplex q r Y).d (r+1) (thomChainLevel F 0 c) = 0 := by
  let P : C(OrientedPlane q (r+2) × Y, OrientedPlane q (r+2)) := ContinuousMap.fst
  have e : (relativeComplex q r Y).d (r+1) (thomChainLevel F 0 c) =
      (relativeProjection q r Y).f (r+1) (Chains.boundary ℚ (r+1)
        (Chains.push ℚ (universalDisk q (r+2) Y) (r+2) (F.thom P 0 c))) :=
    ((relativeProjection q r Y).comm (r+1) _).symm
  refine e.trans ?_
  rw [← Chains.push_boundary]
  exact (relativeProjection_mem_iff _ _).mpr
    (Chains.push_supportedIn ℚ (universalDisk q (r+2) Y)
      (bundleMap_punctured _ _) _ (F.thom_zero_boundary P c))

theorem thomChainLevel_class (n : ℕ) (c : Chains ℚ (OrientedPlane q (r+2) × Y) n)
    (hc : c ∈ (singularComplex ℚ (OrientedPlane q (r+2) × Y)).cycles n) :
    ∃ h : thomChainLevel F n c ∈ (relativeComplex q r Y).cycles (r+2+n),
      FiberClass.thomExcision (r:=r) q Y (r+2+n) (F.thomRelative ContinuousMap.fst n
        ((singularComplex ℚ _).cycleClass c hc)) =
      (relativeComplex q r Y).cycleClass _ h :=
  ⟨(Relative.inducedMap ℚ _ (nonzeroSet q r Y) (universalDisk q (r+2) Y)
      (bundleMap_punctured _ _)).maps_cycles (F.thom_cycle _ n c hc), rfl⟩

def thomChainComponent (j : ℤ) : (shiftedSingular 0 (OrientedPlane q (r+2) × Y)).X j ⟶
    (oaiShifted ((r+2 : ℕ):ℤ) (relativeComplex q r Y)).X j :=
  if h : 0 ≤ j then
    ModuleCat.ofHom (((oaiEquiv ((r+2 : ℕ):ℤ) (relativeComplex q r Y) (r+2+j.toNat) j
        (by omega)).symm.toLinearMap.comp (thomChainLevel F j.toNat)).comp
      (singularShiftedEquiv 0 (OrientedPlane q (r+2) × Y) j.toNat j (by omega)).toLinearMap)
  else 0

theorem thomChainComponent_apply (n : ℕ) (j : ℤ) (hs : (n:ℤ) - 0 = j)
    (ht : (((r+2+n : ℕ)) : ℤ) - ((r+2 : ℕ):ℤ) = j)
    (y : (shiftedSingular 0 (OrientedPlane q (r+2) × Y)).X j) :
    oaiEquiv ((r+2 : ℕ):ℤ) (relativeComplex q r Y) (r+2+n) j ht (thomChainComponent F j y) =
      thomChainLevel F n (singularShiftedEquiv 0 (OrientedPlane q (r+2) × Y) n j hs y) := by
  obtain rfl : (n:ℤ) = j := by omega
  have e : thomChainComponent (Y:=Y) (q:=q) F (n:ℤ) =
      ModuleCat.ofHom (((oaiEquiv ((r+2 : ℕ):ℤ) (relativeComplex q r Y) (r+2+n) n ht).symm.toLinearMap.comp
        (thomChainLevel F n)).comp
        (singularShiftedEquiv 0 (OrientedPlane q (r+2) × Y) n n hs).toLinearMap) :=
    dite_eq_left (Int.natCast_nonneg n)
  rw [e]
  exact LinearEquiv.apply_symm_apply _ _

def thomChain : shiftedSingular 0 (OrientedPlane q (r+2) × Y) ⟶
    oaiShifted ((r+2 : ℕ):ℤ) (relativeComplex q r Y) where
  f j := thomChainComponent F j
  comm' i j h := by
    obtain rfl : i = j+1 := h.symm
    by_cases hj : 0 ≤ j
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
      refine ConcreteCategory.hom_ext _ _ fun x => ?_
      have hn : (((n+1 : ℕ)) : ℤ) - 0 = (n:ℤ)+1 := by push_cast; ring
      have hn' : (n:ℤ) - 0 = (n:ℤ) := by ring
      have hr : (((r+2+(n+1) : ℕ)) : ℤ) - ((r+2 : ℕ):ℤ) = (n:ℤ)+1 := by push_cast; ring
      have hr' : (((r+2+n : ℕ)) : ℤ) - ((r+2 : ℕ):ℤ) = (n:ℤ) := by push_cast; ring
      apply (oaiEquiv ((r+2 : ℕ):ℤ) (relativeComplex q r Y) (r+2+n) n hr').injective
      refine (oaiEquiv_d _ _ (r+2+n) _ _ hr hr' _).trans ?_
      refine (congrArg _ (thomChainComponent_apply F (n+1) _ hn hr x)).trans ?_
      refine (thomChainLevel_boundary F n _).trans ?_
      refine Eq.trans ?_ (thomChainComponent_apply F n _ hn' hr' _).symm
      exact congrArg _ (singularShiftedEquiv_d 0 _ n _ _ hn hn' x).symm
    · by_cases hj' : j = -1
      · subst hj'
        have : Subsingleton ((shiftedSingular 0 (OrientedPlane q (r+2) × Y)).X (-1)) :=
          shiftedSingular_subsingleton 0 _ _ (by omega)
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        have h0 : (shiftedSingular 0 (OrientedPlane q (r+2) × Y)).d (-1+1) (-1) x = 0 :=
          Subsingleton.elim _ _
        have hr : (((r+2+0 : ℕ)) : ℤ) - ((r+2 : ℕ):ℤ) = -1+1 := by push_cast; ring
        have hr' : (((r+1 : ℕ)) : ℤ) - ((r+2 : ℕ):ℤ) = -1 := by push_cast; ring
        have hs : ((0 : ℕ):ℤ) - 0 = -1+1 := by simp
        change (oaiShifted ((r+2 : ℕ):ℤ) (relativeComplex q r Y)).d (-1+1) (-1)
            (thomChainComponent F (-1+1) x) =
          thomChainComponent F (-1)
            ((shiftedSingular 0 (OrientedPlane q (r+2) × Y)).d (-1+1) (-1) x)
        rw [h0, map_zero]
        apply (oaiEquiv ((r+2 : ℕ):ℤ) (relativeComplex q r Y) (r+1) (-1) hr').injective
        rw [map_zero]
        refine (oaiEquiv_d _ _ (r+1) _ _ hr hr' _).trans ?_
        exact (congrArg _ (thomChainComponent_apply F 0 _ hs hr x)).trans (thomChainLevel_zero F _)
      · have : Subsingleton ((shiftedSingular 0 (OrientedPlane q (r+2) × Y)).X (j+1)) :=
          shiftedSingular_subsingleton 0 _ _ (by omega)
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        rw [Subsingleton.elim x 0, map_zero, map_zero]

theorem thomChain_apply (n : ℕ) (j : ℤ) (hs : (n:ℤ) - 0 = j)
    (ht : (((r+2+n : ℕ)) : ℤ) - ((r+2 : ℕ):ℤ) = j)
    (y : (shiftedSingular 0 (OrientedPlane q (r+2) × Y)).X j) :
    oaiEquiv ((r+2 : ℕ):ℤ) (relativeComplex q r Y) (r+2+n) j ht ((thomChain F).f j y) =
      thomChainLevel F n (singularShiftedEquiv 0 (OrientedPlane q (r+2) × Y) n j hs y) :=
  thomChainComponent_apply F n j hs ht y

theorem thomChain_quasiIso : QuasiIso (thomChain (q:=q) (Y:=Y) F) := by
  refine ⟨fun j => (quasiIsoAt_iff_isIso_homologyMap _ _).mpr ?_⟩
  have bij : Function.Bijective (homologyMap (thomChain (q:=q) (Y:=Y) F) j) := by
    let X := OrientedPlane q (r+2) × Y
    let Q := relativeComplex q r Y
    let k : ℤ := ((r+2 : ℕ):ℤ)
    have thomBij (n : ℕ) : Function.Bijective (fun z =>
        FiberClass.thomExcision (r:=r) q Y (r+2+n) (F.thomRelative ContinuousMap.fst n z)) :=
      (FiberClass.thomExcision (r:=r) q Y (r+2+n)).bijective.comp (F.bijective_thomRelative _ n)
    by_cases hj : 0 ≤ j
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
      have hs : (n:ℤ) - 0 = n := by ring
      have hs1 : (((n+1 : ℕ)) : ℤ) - 0 = (n:ℤ)+1 := by push_cast; ring
      have ht : (((r+2+n : ℕ)) : ℤ) - k = n := by simp only [k]; push_cast; ring
      have ht1 : (((r+2+n+1 : ℕ)) : ℤ) - k = (n:ℤ)+1 := by simp only [k]; push_cast; ring
      have htm : (((r+1+n : ℕ)) : ℤ) - k = (n:ℤ)-1 := by simp only [k]; push_cast; ring
      have source_cycle (a : (shiftedSingular 0 X).X (n:ℤ))
          (ha : (shiftedSingular 0 X).d (n:ℤ) ((n:ℤ)-1) a = 0) :
          singularShiftedEquiv 0 X n n hs a ∈ (singularComplex ℚ X).cycles n := by
        cases n with
        | zero => exact Complex.mem_cycles_zero ..
        | succ m =>
          refine (Complex.mem_cycles_succ ..).mpr ?_
          have hm : (m:ℤ) - 0 = ((m+1 : ℕ):ℤ) - 1 := by push_cast; ring
          have e := singularShiftedEquiv_d 0 X m _ _ hs hm a
          rw [ha, map_zero] at e
          exact e.symm
      constructor
      · refine homologyMap_injective_of_boundary _ _ fun a ha hw => ?_
        obtain ⟨w, hw⟩ := hw
        have hz := source_cycle a ha
        obtain ⟨hc, e⟩ := thomChainLevel_class F n _ hz
        have h0 : Q.cycleClass _ hc = 0 := by
          refine (Complex.cycleClass_eq_zero_iff _ hc).mpr
            ⟨oaiEquiv k Q (r+2+n+1) _ ht1 w, ?_⟩
          refine (oaiEquiv_d k Q (r+2+n) _ _ ht1 ht w).symm.trans ?_
          rw [hw]
          exact thomChain_apply F n n hs ht a
        rw [h0] at e
        have h1 := (thomBij n).1 (a₁ := (singularComplex ℚ X).cycleClass _ hz) (a₂ := 0)
          (by simp only [map_zero]; exact e)
        obtain ⟨v, hv⟩ := (Complex.cycleClass_eq_zero_iff _ hz).mp h1
        refine ⟨(singularShiftedEquiv 0 X (n+1) _ hs1).symm v, ?_⟩
        apply (singularShiftedEquiv 0 X n n hs).injective
        exact (singularShiftedEquiv_d 0 X n _ _ hs1 hs _).trans
          ((congrArg (Chains.boundary ℚ n) (LinearEquiv.apply_symm_apply _ _)).trans hv)
      · refine homologyMap_surjective_of_boundary _ _ fun u hu => ?_
        have hc : oaiEquiv k Q (r+2+n) _ ht u ∈ Q.cycles (r+2+n) :=
          oaiEquiv_mem_cycles k Q (r+2+n) _ ht u hu
        obtain ⟨z, hz⟩ := (thomBij n).2 (Q.cycleClass _ hc)
        obtain ⟨c, hcy, rfl⟩ := (singularComplex ℚ X).exists_representative n z
        obtain ⟨hc', e⟩ := thomChainLevel_class F n c hcy
        have h := (Complex.cycleClass_eq_iff _ hc' hc).mp (e.symm.trans hz)
        obtain ⟨w, hw⟩ := h
        refine ⟨(singularShiftedEquiv 0 X n _ hs).symm c, ?_,
          (oaiEquiv k Q (r+2+n+1) _ ht1).symm w, ?_⟩
        · cases n with
          | zero =>
            have : Subsingleton ((shiftedSingular 0 X).X (((0:ℕ):ℤ)-1)) :=
              shiftedSingular_subsingleton 0 _ _ (by omega)
            exact Subsingleton.elim _ _
          | succ m =>
            have hm : (m:ℤ) - 0 = ((m+1 : ℕ):ℤ) - 1 := by push_cast; ring
            apply (singularShiftedEquiv 0 X m _ hm).injective
            refine (singularShiftedEquiv_d 0 X m _ _ hs hm _).trans ?_
            refine (congrArg (Chains.boundary ℚ m) (LinearEquiv.apply_symm_apply _ _)).trans ?_
            exact ((Complex.mem_cycles_succ ..).mp hcy).trans (map_zero _).symm
        · apply (oaiEquiv k Q (r+2+n) _ ht).injective
          refine (oaiEquiv_d k Q (r+2+n) _ _ ht1 ht _).trans ?_
          refine (congrArg _ (LinearEquiv.apply_symm_apply _ _)).trans (hw.trans ?_)
          refine Eq.trans ?_ (map_sub (oaiEquiv k Q (r+2+n) _ ht) _ _).symm
          refine congrArg (· - oaiEquiv k Q (r+2+n) _ ht u) ?_
          exact (congrArg (thomChainLevel F n) (LinearEquiv.apply_symm_apply _ _)).symm.trans
            (thomChain_apply F n _ hs ht _).symm
    · have : Subsingleton ((shiftedSingular 0 X).X j) :=
        shiftedSingular_subsingleton 0 _ _ (by omega)
      constructor
      · refine homologyMap_injective_of_boundary _ _ fun a _ _ => ⟨0, ?_⟩
        exact Subsingleton.elim _ _
      · refine homologyMap_surjective_of_boundary _ _ fun u hu => ?_
        refine ⟨0, map_zero _, ?_⟩
        by_cases hk : j + k < 0
        · have : Subsingleton ((oaiShifted k Q).X j) := oaiShifted_subsingleton k Q j hk
          exact ⟨0, Subsingleton.elim _ _⟩
        obtain ⟨n, hn⟩ : ∃ n : ℕ, (n:ℤ) - k = j := ⟨(j+k).toNat, by omega⟩
        have hn1 : (((n+1 : ℕ)) : ℤ) - k = j+1 := by push_cast; omega
        have hlt : n < r+2 := by simp only [k] at hn; omega
        have hc : oaiEquiv k Q n j hn u ∈ Q.cycles n := oaiEquiv_mem_cycles k Q n j hn u hu
        obtain ⟨w, hw⟩ := relative_boundary n hlt _ hc
        refine ⟨-(oaiEquiv k Q (n+1) _ hn1).symm w, ?_⟩
        apply (oaiEquiv k Q n j hn).injective
        rw [map_neg, map_neg, oaiEquiv_d k Q n _ _ hn1 hn, LinearEquiv.apply_symm_apply, hw,
          map_sub, map_zero, map_zero, zero_sub]
  exact (ConcreteCategory.isIso_iff_bijective _).mpr bij

def thomProjection : shiftedSingular ((r+2 : ℕ):ℤ) (ThomSpace q (r+2) Y) ⟶
    oaiShifted ((r+2 : ℕ):ℤ) (relativeComplex q r Y) :=
  extendMap (HomologicalComplex.Hom.isoOfComponents
      (fun n => ((singularChainsEquiv (ThomSpace q (r+2) Y) n).trans
        ULift.moduleEquiv.symm).toModuleIso
          (X₂ := ULift.{1} (Chains ℚ (ThomSpace q (r+2) Y) n)))
      (fun i j h => by
        obtain rfl : i = j+1 := h.symm
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        apply ULift.down_injective
        change ((oaiChains (singularComplex ℚ (ThomSpace q (r+2) Y))).d (j+1) j
            (ULift.up (singularChainsEquiv _ (j+1) x))).down =
          singularChainsEquiv _ j ((singularChains (ThomSpace q (r+2) Y)).d (j+1) j x)
        rw [oaiChains_d, singularChainsEquiv_d]
        rfl) : singularChains (ThomSpace q (r+2) Y) ≅
          oaiChains (singularComplex ℚ (ThomSpace q (r+2) Y))).hom
      (stableLevelEmbedding ((r+2 : ℕ):ℤ)) ≫
    oaiShiftedMap _ (relativeProjection q r Y)

theorem thomProjection_apply (n : ℕ) (j : ℤ) (h : (n:ℤ) - ((r+2 : ℕ):ℤ) = j)
    (x : (shiftedSingular ((r+2 : ℕ):ℤ) (ThomSpace q (r+2) Y)).X j) :
    oaiEquiv ((r+2 : ℕ):ℤ) (relativeComplex q r Y) n j h ((thomProjection (q:=q) (r:=r)).f j x) =
      (relativeProjection q r Y).f n
        (singularShiftedEquiv ((r+2 : ℕ):ℤ) (ThomSpace q (r+2) Y) n j h x) := by
  unfold thomProjection
  rw [comp_f]
  refine (oaiEquiv_map _ (relativeProjection q r Y) n j h _).trans (congrArg _ ?_)
  rw [extendMap_f _ _ h]
  change ((((oaiChains (singularComplex ℚ (ThomSpace q (r+2) Y))).extendXIso
      (stableLevelEmbedding ((r+2 : ℕ):ℤ)) h).inv ≫
    ((oaiChains (singularComplex ℚ (ThomSpace q (r+2) Y))).extendXIso
      (stableLevelEmbedding ((r+2 : ℕ):ℤ)) h).hom)
      (ULift.up (singularShiftedEquiv ((r+2 : ℕ):ℤ) (ThomSpace q (r+2) Y) n j h x))).down = _
  rw [Iso.inv_hom_id]
  rfl

theorem thomProjection_natural (g : C(Y, Y')) :
    shiftedSetChainMap (singularDeltaMap (map (q:=q) (k:=r+2) g)) ((r+2 : ℕ):ℤ) ≫
        thomProjection (q:=q) (r:=r) =
      thomProjection ≫ oaiShiftedMap ((r+2 : ℕ):ℤ) (relativeMap g) := by
  refine HomologicalComplex.hom_ext _ _ fun j => ?_
  by_cases hj : j + ((r+2 : ℕ):ℤ) < 0
  · have := shiftedSingular_subsingleton ((r+2 : ℕ):ℤ) (ThomSpace q (r+2) Y) j hj
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (n:ℤ) - ((r+2 : ℕ):ℤ) = j :=
    ⟨(j+((r+2 : ℕ):ℤ)).toNat, by omega⟩
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  apply (oaiEquiv _ (relativeComplex q r Y') n j hn).injective
  rw [comp_f, comp_f]
  refine (thomProjection_apply n j hn _).trans ?_
  refine Eq.trans ?_ (oaiEquiv_map _ (relativeMap g) n j hn _).symm
  refine (congrArg _ (singularShiftedEquiv_map _ _ n j hn x)).trans ?_
  refine Eq.trans ?_ (congrArg _ (thomProjection_apply n j hn x)).symm
  rfl

theorem thomChain_natural (g : C(Y, Y')) :
    shiftedSetChainMap (singularDeltaMap
          ((ContinuousMap.id (OrientedPlane q (r+2))).prodMap g)) 0 ≫ thomChain F =
      thomChain F ≫ oaiShiftedMap ((r+2 : ℕ):ℤ) (relativeMap g) := by
  refine HomologicalComplex.hom_ext _ _ fun j => ?_
  by_cases hj : 0 ≤ j
  swap
  · have := shiftedSingular_subsingleton 0 (OrientedPlane q (r+2) × Y) j (by omega)
    refine ConcreteCategory.hom_ext _ _ fun x => ?_
    rw [Subsingleton.elim x 0, map_zero, map_zero]
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hj
  have hs : (n:ℤ) - 0 = n := by ring
  have ht : (((r+2+n : ℕ)) : ℤ) - ((r+2 : ℕ):ℤ) = n := by push_cast; ring
  refine ConcreteCategory.hom_ext _ _ fun x => ?_
  apply (oaiEquiv _ (relativeComplex q r Y') (r+2+n) n ht).injective
  rw [comp_f, comp_f]
  refine (thomChain_apply F n n hs ht _).trans ?_
  refine Eq.trans ?_ (oaiEquiv_map _ (relativeMap g) (r+2+n) n ht _).symm
  refine (congrArg _ (singularShiftedEquiv_map _ _ n n hs x)).trans ?_
  refine Eq.trans ?_ (congrArg _ (thomChain_apply F n n hs ht x)).symm
  have k : Chains.push ℚ (universalDisk q (r+2) Y') (r+2+n)
        (F.thom ContinuousMap.fst n
          (Chains.push ℚ ((ContinuousMap.id (OrientedPlane q (r+2))).prodMap g) n
            (singularShiftedEquiv 0 (OrientedPlane q (r+2) × Y) n n hs x))) =
      Chains.push ℚ (map g) (r+2+n)
        (Chains.push ℚ (universalDisk q (r+2) Y) (r+2+n)
          (F.thom ContinuousMap.fst n
            (singularShiftedEquiv 0 (OrientedPlane q (r+2) × Y) n n hs x))) := by
    refine (congrArg _ (F.thom_push
      (ContinuousMap.fst : C(OrientedPlane q (r+2) × Y', OrientedPlane q (r+2)))
      ((ContinuousMap.id (OrientedPlane q (r+2))).prodMap g) n _)).trans ?_
    rw [push_comp, push_comp]
    have e : (universalDisk q (r+2) Y').comp (PlaneDisk.lift ContinuousMap.fst
          ((ContinuousMap.id (OrientedPlane q (r+2))).prodMap g)) =
        (map g).comp (universalDisk q (r+2) Y) :=
      (map_comp_universalDisk g).symm
    rw [e]
    rfl
  exact congrArg ((relativeProjection q r Y').f (r+2+n)) k

variable (q r Y) in
def thomCollapse : shiftedSingular ((r+2 : ℕ):ℤ) (ThomSpace q (r+2) Y) ⟶
    shiftedSingular ((r+2 : ℕ):ℤ) PUnit :=
  shiftedSetChainMap (singularDeltaMap
    (ContinuousMap.const (ThomSpace q (r+2) Y) PUnit.unit)) ((r+2 : ℕ):ℤ)

theorem thomSplit_quasiIso :
    QuasiIso (biprod.lift (thomProjection (q:=q) (r:=r)) (thomCollapse q r Y)) := by
  let k : ℤ := ((r+2 : ℕ):ℤ)
  let T := shiftedSingular k (ThomSpace q (r+2) Y)
  let P := shiftedSingular k PUnit
  let Q := oaiShifted k (relativeComplex q r Y)
  have inj (i : ℤ) : ∀ a : T.X i, T.d i (i-1) a = 0 →
      (∃ w : Q.X (i+1), Q.d (i+1) i w = (thomProjection (q:=q) (r:=r)).f i a) →
      (∃ w : P.X (i+1), P.d (i+1) i w = (thomCollapse q r Y).f i a) →
      ∃ v : T.X (i+1), T.d (i+1) i v = a := by
    intro a ha hQ hP
    by_cases hi : i + k < 0
    · have : Subsingleton (T.X i) := shiftedSingular_subsingleton k _ i hi
      exact ⟨0, Subsingleton.elim _ _⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n:ℤ) - k = i := ⟨(i+k).toNat, by omega⟩
    have hn1 : (((n+1 : ℕ)) : ℤ) - k = i+1 := by push_cast; omega
    let V := nonzeroSet q r Y
    have hV : ContractibleSpace V := contractible_nonzero
    let x : Chains ℚ (ThomSpace q (r+2) Y) n := singularShiftedEquiv k _ n i hn a
    obtain ⟨wQ, hwQ⟩ := hQ
    obtain ⟨w, hw⟩ : ∃ w : Chains ℚ (ThomSpace q (r+2) Y) (n+1),
        (relativeProjection q r Y).f (n+1) w =
          oaiEquiv k (relativeComplex q r Y) (n+1) _ hn1 wQ :=
      (Chains.supportedComplex ℚ V).shortExact.surjective (n+1) _
    have hxw : x - Chains.boundary ℚ n w ∈ Chains.supportedIn ℚ V n := by
      refine (Submodule.Quotient.eq _).mp ?_
      change (relativeProjection q r Y).f n x =
        (relativeProjection q r Y).f n (Chains.boundary ℚ n w)
      have e₁ := (oaiEquiv_d k (relativeComplex q r Y) n _ _ hn1 hn wQ).symm
      rw [hwQ, thomProjection_apply n i hn, ← hw] at e₁
      exact e₁.symm.trans ((relativeProjection q r Y).comm n w).symm
    rw [← Chains.range_push_inclusion] at hxw
    obtain ⟨y, hy⟩ := hxw
    have hxc : ∀ m (hm : n = m+1), Chains.boundary ℚ m (hm ▸ x) = 0 := by
      intro m hm
      subst hm
      have hm : (m:ℤ) - k = i-1 := by push_cast at hn; omega
      have d := singularShiftedEquiv_d k (ThomSpace q (r+2) Y) m _ _ hn hm a
      rw [ha, map_zero] at d
      exact d.symm
    have hyb : ∃ b : Chains ℚ V (n+1), Chains.boundary ℚ n b = y := by
      cases n with
      | zero =>
        have haug : Chains.augment ℚ x = 0 := by
          obtain ⟨wP, hwP⟩ := hP
          have d := singularShiftedEquiv_d k PUnit 0 _ _ hn1 hn wP
          rw [hwP, show (thomCollapse q r Y) =
            shiftedSetChainMap (singularDeltaMap (ContinuousMap.const _ PUnit.unit)) k from rfl,
            singularShiftedEquiv_map _ _ 0 i hn] at d
          have h := congrArg (Chains.augment ℚ) d
          rw [Chains.augment_boundary] at h
          rwa [augment_push] at h
        have hy0 : Chains.augment ℚ y = 0 := by
          have h := congrArg (Chains.augment ℚ) hy
          rwa [augment_push, map_sub, Chains.augment_boundary, sub_zero, haug] at h
        have : Nonempty V := by
          obtain ⟨v⟩ := (inferInstance : PathConnectedSpace V).nonempty
          exact ⟨v⟩
        obtain ⟨v⟩ := this
        refine ⟨Endpoints.pathLift ℚ v y, ?_⟩
        rw [Endpoints.boundary_pathLift, hy0, zero_smul, sub_zero]
      | succ m =>
        have hyc : y ∈ (singularComplex ℚ V).cycles (m+1) := by
          refine (Complex.mem_cycles_succ ..).mpr ?_
          refine Chains.injective_push ℚ (Chains.inclusion V) Subtype.val_injective m ?_
          change Chains.push ℚ (Chains.inclusion V) m (Chains.boundary ℚ m y) = _
          rw [Chains.push_boundary, hy, map_sub, hxc m rfl]
          refine Eq.trans ?_ (map_zero _).symm
          exact sub_eq_zero.mpr ((singularComplex ℚ _).d_sq m w).symm
        have : Subsingleton (Homology ℚ V (m+1)) := Chains.subsingleton_of_contractible ..
        exact (Complex.cycleClass_eq_zero_iff _ hyc).mp (Subsingleton.elim _ _)
    obtain ⟨b, hb⟩ := hyb
    refine ⟨(singularShiftedEquiv k _ (n+1) _ hn1).symm (w + Chains.push ℚ (Chains.inclusion V) (n+1) b), ?_⟩
    apply (singularShiftedEquiv k (ThomSpace q (r+2) Y) n i hn).injective
    refine (singularShiftedEquiv_d k _ n _ _ hn1 hn _).trans ?_
    refine (congrArg (Chains.boundary ℚ n) (LinearEquiv.apply_symm_apply _ _)).trans ?_
    change Chains.boundary ℚ n (w + Chains.push ℚ (Chains.inclusion V) (n+1) b) = x
    rw [map_add, ← Chains.push_boundary, hb, hy, add_sub_cancel]
  have surj (i : ℤ) : ∀ (u : Q.X i) (u' : P.X i), Q.d i (i-1) u = 0 → P.d i (i-1) u' = 0 →
      ∃ a : T.X i, T.d i (i-1) a = 0 ∧
        (∃ w : Q.X (i+1), Q.d (i+1) i w = (thomProjection (q:=q) (r:=r)).f i a - u) ∧
        (∃ w : P.X (i+1), P.d (i+1) i w = (thomCollapse q r Y).f i a - u') := by
    intro u u' hu hu'
    by_cases hi : i + k < 0
    · have : Subsingleton (Q.X i) := oaiShifted_subsingleton k _ i hi
      have : Subsingleton (P.X i) := shiftedSingular_subsingleton k _ i hi
      exact ⟨0, map_zero _, ⟨0, Subsingleton.elim _ _⟩, ⟨0, Subsingleton.elim _ _⟩⟩
    obtain ⟨n, hn⟩ : ∃ n : ℕ, (n:ℤ) - k = i := ⟨(i+k).toNat, by omega⟩
    have hn1 : (((n+1 : ℕ)) : ℤ) - k = i+1 := by push_cast; omega
    let V := nonzeroSet q r Y
    have hV : ContractibleSpace V := contractible_nonzero
    have hbase : (base : ThomSpace q (r+2) Y) ∈ V := by
      change 0 < height (base : ThomSpace q (r+2) Y)
      exact zero_lt_one
    obtain ⟨x, hx⟩ : ∃ x : Chains ℚ (ThomSpace q (r+2) Y) n,
        (relativeProjection q r Y).f n x = oaiEquiv k (relativeComplex q r Y) n i hn u :=
      (Chains.supportedComplex ℚ V).shortExact.surjective n _
    let y' : Chains ℚ PUnit n := singularShiftedEquiv k PUnit n i hn u'
    have finish (a : Chains ℚ (ThomSpace q (r+2) Y) n)
        (ha : ∀ m (hm : n = m+1), Chains.boundary ℚ m (hm ▸ a) = 0)
        (haQ : (relativeProjection q r Y).f n a = (relativeProjection q r Y).f n x)
        (haP : ∃ z : Chains ℚ PUnit (n+1), Chains.boundary ℚ n z =
          Chains.push ℚ (ContinuousMap.const _ PUnit.unit) n a - y') :
        ∃ a : T.X i, T.d i (i-1) a = 0 ∧
          (∃ w : Q.X (i+1), Q.d (i+1) i w = (thomProjection (q:=q) (r:=r)).f i a - u) ∧
          (∃ w : P.X (i+1), P.d (i+1) i w = (thomCollapse q r Y).f i a - u') := by
      refine ⟨(singularShiftedEquiv k _ n i hn).symm a, ?_, ⟨0, ?_⟩, ?_⟩
      · by_cases h0 : n = 0
        · have : Subsingleton (T.X (i-1)) := shiftedSingular_subsingleton k _ _ (by omega)
          exact Subsingleton.elim _ _
        obtain ⟨m, hm⟩ : ∃ m, n = m+1 := ⟨n-1, by omega⟩
        subst hm
        have hm : (m:ℤ) - k = i-1 := by push_cast at hn; omega
        apply (singularShiftedEquiv k (ThomSpace q (r+2) Y) m _ hm).injective
        refine (singularShiftedEquiv_d k _ m _ _ hn hm _).trans ?_
        refine (congrArg (Chains.boundary ℚ m) (LinearEquiv.apply_symm_apply _ _)).trans ?_
        exact (ha m rfl).trans (map_zero _).symm
      · rw [map_zero]
        refine (sub_eq_zero.mpr ?_).symm
        apply (oaiEquiv k (relativeComplex q r Y) n i hn).injective
        rw [thomProjection_apply n i hn, LinearEquiv.apply_symm_apply, haQ, hx]
      · obtain ⟨z, hz⟩ := haP
        refine ⟨(singularShiftedEquiv k PUnit (n+1) _ hn1).symm z, ?_⟩
        apply (singularShiftedEquiv k PUnit n i hn).injective
        refine (singularShiftedEquiv_d k _ n _ _ hn1 hn _).trans ?_
        refine (congrArg (Chains.boundary ℚ n) (LinearEquiv.apply_symm_apply _ _)).trans ?_
        rw [hz, map_sub, show (thomCollapse q r Y) =
            shiftedSetChainMap (singularDeltaMap (ContinuousMap.const _ PUnit.unit)) k from rfl,
          singularShiftedEquiv_map _ _ n i hn, LinearEquiv.apply_symm_apply]
    have hPb (z : Chains ℚ PUnit n) (hz : n = 0 → ∀ h : n = 0, Chains.augment ℚ (h ▸ z) = 0)
        (hz' : ∀ m (hm : n = m+1), Chains.boundary ℚ m (hm ▸ z) = 0) :
        ∃ w : Chains ℚ PUnit (n+1), Chains.boundary ℚ n w = z := by
      cases n with
      | zero =>
        refine ⟨Endpoints.pathLift ℚ PUnit.unit z, ?_⟩
        rw [Endpoints.boundary_pathLift, hz rfl rfl, zero_smul, sub_zero]
      | succ m =>
        have hzc : z ∈ (singularComplex ℚ PUnit).cycles (m+1) :=
          (Complex.mem_cycles_succ ..).mpr (hz' m rfl)
        have : Subsingleton (Homology ℚ PUnit (m+1)) := Chains.subsingleton_of_contractible ..
        exact (Complex.cycleClass_eq_zero_iff _ hzc).mp (Subsingleton.elim _ _)
    have hy' : ∀ m (hm : n = m+1), Chains.boundary ℚ m (hm ▸ y') = 0 := by
      intro m hm
      subst hm
      have hm : (m:ℤ) - k = i-1 := by push_cast at hn; omega
      have d := singularShiftedEquiv_d k PUnit m _ _ hn hm u'
      rw [hu', map_zero] at d
      exact d.symm
    have hrel : ∀ m (hm : n = m+1), Chains.boundary ℚ m (hm ▸ x) ∈ Chains.supportedIn ℚ V m := by
      intro m hm
      subst hm
      have hm : (m:ℤ) - k = i-1 := by push_cast at hn; omega
      have d := oaiEquiv_d k (relativeComplex q r Y) m _ _ hn hm u
      rw [hu, map_zero, ← hx] at d
      have e := d.symm
      exact (relativeProjection_mem_iff m _).mp
        (((relativeProjection q r Y).comm m x).trans e)
    cases n with
    | zero =>
      let t : ℚ := Chains.augment ℚ y' - Chains.augment ℚ x
      let v : Chains ℚ (ThomSpace q (r+2) Y) 0 :=
        Chains.generator (ContinuousMap.const _ base)
      refine finish (x + t • v) (fun m hm => by omega) ?_ ?_
      · have hv : (relativeProjection q r Y).f 0 v = 0 :=
          (relativeProjection_mem_iff 0 v).mpr (Chains.generator_mem_supported fun _ => hbase)
        refine (map_add ((relativeProjection q r Y).f 0) x (t • v)).trans ?_
        exact (congrArg _ ((map_smul ((relativeProjection q r Y).f 0) t v).trans
            ((congrArg (t • ·) hv).trans (smul_zero t)))).trans (add_zero _)
      · refine hPb _ (fun _ _ => ?_) (fun m hm => by omega)
        change Chains.augment ℚ (Chains.push ℚ (ContinuousMap.const _ PUnit.unit) 0 (x + t • v) -
          y') = 0
        rw [map_sub, augment_push, map_add, map_smul, Chains.augment_generator, smul_eq_mul,
          mul_one]
        simp only [t]
        ring
    | succ m =>
      have hd := hrel m rfl
      change Chains.boundary ℚ m x ∈ Chains.supportedIn ℚ V m at hd
      rw [← Chains.range_push_inclusion] at hd
      obtain ⟨y, hy⟩ := hd
      have hb : ∃ b : Chains ℚ V (m+1), Chains.boundary ℚ m b = y := by
        cases m with
        | zero =>
          have hy0 : Chains.augment ℚ y = 0 := by
            have h := congrArg (Chains.augment ℚ) hy
            rwa [augment_push, Chains.augment_boundary] at h
          obtain ⟨v⟩ := (inferInstance : PathConnectedSpace V).nonempty
          refine ⟨Endpoints.pathLift ℚ v y, ?_⟩
          rw [Endpoints.boundary_pathLift, hy0, zero_smul, sub_zero]
        | succ p =>
          have hyc : y ∈ (singularComplex ℚ V).cycles (p+1) := by
            refine (Complex.mem_cycles_succ ..).mpr ?_
            refine Chains.injective_push ℚ (Chains.inclusion V) Subtype.val_injective p ?_
            change Chains.push ℚ (Chains.inclusion V) p (Chains.boundary ℚ p y) = _
            rw [Chains.push_boundary, hy]
            exact ((singularComplex ℚ _).d_sq p x).trans (map_zero _).symm
          have : Subsingleton (Homology ℚ V (p+1)) := Chains.subsingleton_of_contractible ..
          exact (Complex.cycleClass_eq_zero_iff _ hyc).mp (Subsingleton.elim _ _)
      obtain ⟨b, hb⟩ := hb
      let bb := Chains.push ℚ (Chains.inclusion V) (m+1) b
      have hbb : Chains.boundary ℚ m (x - bb) = 0 := by
        rw [map_sub, ← Chains.push_boundary, hb, hy, sub_self]
      refine finish (x - bb) (fun p hp => ?_) ?_ ?_
      · obtain rfl : m = p := by omega
        exact hbb
      · have h : (relativeProjection q r Y).f (m+1) bb = 0 :=
          (relativeProjection_mem_iff (m+1) bb).mpr (Chains.push_inclusion_mem ℚ V b)
        exact (map_sub ((relativeProjection q r Y).f (m+1)) x bb).trans
            ((congrArg _ h).trans (sub_zero _))
      · refine hPb _ (fun h => by omega) (fun p hp => ?_)
        obtain rfl : m = p := by omega
        change Chains.boundary ℚ m (Chains.push ℚ (ContinuousMap.const _ PUnit.unit) (m+1)
          (x - bb) - y') = 0
        rw [map_sub, ← Chains.push_boundary, hbb, map_zero, zero_sub, neg_eq_zero]
        exact hy' m rfl
  exact biprod_lift_quasiIso _ _
    (fun j => (homologyPair_of_boundary _ _ j (inj j) (surj j)).1)
    (fun j => (homologyPair_of_boundary _ _ j (inj j) (surj j)).2)

end ThomSpace

end Novikov
