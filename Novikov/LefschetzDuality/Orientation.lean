module

public import Novikov.CollaredFundamentalClass
public import Novikov.LefschetzDuality.Global
public import Novikov.SmoothCobordism.Slide.NormalOrientation
public import Mathlib.Topology.Covering.Quotient

@[expose] public section

noncomputable section

open Set Function Topology Filter Metric OAI.Topology.SingularHomology
  OAI.Topology.SingularHomology.Chains

namespace Novikov.LefschetzDuality

variable {d : ℕ}

section Restriction

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def restrictClass {A B : Set X} (h : A ⊆ B) :
    Relative.Homology ℤ A d →ₗ[ℤ] Relative.Homology ℤ B d :=
  (Relative.inducedMap ℤ A B (ContinuousMap.id X) h).homologyMap d

def mapClass (f : C(X, Y)) {A : Set X} {B : Set Y} (h : MapsTo f A B) :
    Relative.Homology ℤ A d →ₗ[ℤ] Relative.Homology ℤ B d :=
  (Relative.inducedMap ℤ A B f h).homologyMap d

lemma mapClass_comp {Z : Type} [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) {A : Set X}
    {B : Set Y} {C : Set Z} (hf : MapsTo f A B) (hg : MapsTo g B C)
    (x : Relative.Homology ℤ A d) :
    mapClass g hg (mapClass f hf x) = mapClass (g.comp f) (hg.comp hf) x := by
  have e : Relative.inducedMap ℤ A C (g.comp f) (hg.comp hf) =
      (Relative.inducedMap ℤ B C g hg).comp (Relative.inducedMap ℤ A B f hf) := by
    apply ChainMap.ext
    funext n
    refine Submodule.linearMap_qext _ (LinearMap.ext fun c => ?_)
    exact congrArg (Submodule.Quotient.mk) (push_comp ℤ f g n c).symm
  unfold mapClass
  rw [e, ChainMap.homologyMap_comp]
  rfl

lemma mapClass_congr {f g : C(X, Y)} (e : f = g) {A : Set X} {B : Set Y} (hf : MapsTo f A B)
    (hg : MapsTo g A B) (x : Relative.Homology ℤ A d) : mapClass f hf x = mapClass g hg x := by
  subst e
  rfl

lemma mapClass_id {A : Set X} (h : MapsTo (ContinuousMap.id X) A A)
    (x : Relative.Homology ℤ A d) : mapClass (ContinuousMap.id X) h x = x := by
  have e : Relative.inducedMap ℤ A A (ContinuousMap.id X) h =
      ChainMap.id (Relative.complex ℤ A) := by
    apply ChainMap.ext
    funext n
    refine Submodule.linearMap_qext _ (LinearMap.ext fun c => ?_)
    have : push ℤ (ContinuousMap.id X) n = LinearMap.id := by
      apply hom_ext
      simp
    exact congrArg (Submodule.Quotient.mk) (LinearMap.congr_fun this c)
  unfold mapClass
  rw [e, ChainMap.homologyMap_id]
  rfl

lemma mapClass_bijective_of_openEmbedding (f : C(X, Y)) (hf : IsOpenEmbedding f) {A : Set X}
    {B : Set Y} (hB : IsOpen B) (hA : A = f ⁻¹' B) (h : MapsTo f A B)
    (hcover : range f ∪ B = univ) : Bijective (mapClass (d := d) f h) := by
  subst hA
  exact Relative.excision ℤ f hB hf hcover d

end Restriction

variable {M : Type} [TopologicalSpace M] [T2Space M]

lemma injective_restrictClass_ball (φ : OpenPartialHomeomorph M (Fin d → ℝ)) {x : M}
    (hx : x ∈ φ.source) {r : ℝ} (hr : 0 < r) (hsub : closedBall (φ x) r ⊆ φ.target)
    (h : ((φ.symm '' closedBall (φ x) r)ᶜ : Set M) ⊆ ({x}ᶜ : Set M)) :
    Injective (restrictClass (d := d) h) := by
  set C : Set M := φ.symm '' closedBall (φ x) r with hC
  have hCc : IsCompact C := (isCompact_closedBall _ _).image_of_continuousOn
    (φ.continuousOn_symm.mono hsub)
  have hCs : C ⊆ φ.source := by
    rintro _ ⟨v, hv, rfl⟩
    exact φ.map_target (hsub hv)
  set S := φ.source with hS
  let ι : C(S, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : IsOpenEmbedding ι := φ.open_source.isOpenEmbedding_subtypeVal
  have hφc : Continuous fun y : S => φ y.1 - φ x :=
    (φ.continuousOn.comp_continuous continuous_subtype_val fun y => y.2).sub continuous_const
  let g : C(S, Fin d → ℝ) := ⟨fun y => φ y.1 - φ x, hφc⟩
  have hg : IsOpenEmbedding g :=
    (Homeomorph.subRight (φ x)).isOpenEmbedding.comp
      (φ.isOpenEmbedding_restrict)
  have hmem : ∀ y : S, y.1 ∈ C ↔ g y ∈ closedBall (0 : Fin d → ℝ) r := by
    intro y
    have e : g y ∈ closedBall (0 : Fin d → ℝ) r ↔ φ y.1 ∈ closedBall (φ x) r := by
      rw [mem_closedBall_zero_iff, mem_closedBall, dist_eq_norm]
      rfl
    rw [e]
    constructor
    · rintro ⟨v, hv, he⟩
      rw [← he, φ.right_inv (hsub hv)]
      exact hv
    · exact fun hv => ⟨φ y.1, hv, φ.left_inv y.2⟩
  have hgrange : ∀ v ∈ closedBall (0 : Fin d → ℝ) r, v ∈ range g := by
    intro v hv
    have h1 : v + φ x ∈ closedBall (φ x) r := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right]
      exact mem_closedBall_zero_iff.mp hv
    refine ⟨⟨φ.symm (v + φ x), φ.map_target (hsub h1)⟩, ?_⟩
    change φ (φ.symm (v + φ x)) - φ x = v
    rw [φ.right_inv (hsub h1), add_sub_cancel_right]
  set A : Set S := ι ⁻¹' Cᶜ with hA
  set x' : S := ⟨x, hx⟩ with hx'
  set P : Set S := ι ⁻¹' {x}ᶜ with hP
  have hAg : A = g ⁻¹' ballRadius d r :=
    Set.ext fun y => not_congr (hmem y)
  have hPg : P = g ⁻¹' ({0}ᶜ : Set (Fin d → ℝ)) := by
    ext y
    refine not_congr ⟨fun hy => ?_, fun hy => ?_⟩
    · have e : y.1 = x := hy
      change φ y.1 - φ x = 0
      rw [e, sub_self]
    · have e : φ y.1 = φ x := sub_eq_zero.mp hy
      exact φ.injOn y.2 hx e
  have hιA : MapsTo ι A Cᶜ := fun _ hy => hy
  have hιP : MapsTo ι P {x}ᶜ := fun _ hy => hy
  have hgA : MapsTo g A (ballRadius d r) := fun _ hy => hAg.subset hy
  have hgP : MapsTo g P ({0}ᶜ : Set (Fin d → ℝ)) := fun _ hy => hPg.subset hy
  have hAP : A ⊆ P := fun _ hy => h hy
  have hcovA : range ι ∪ Cᶜ = univ := eq_univ_of_forall fun y => by
    by_cases hy : y ∈ C
    · exact .inl ⟨⟨y, hCs hy⟩, rfl⟩
    · exact .inr hy
  have h1 := mapClass_bijective_of_openEmbedding (d := d) ι hι hCc.isClosed.isOpen_compl hA hιA
    hcovA
  have h2 := mapClass_bijective_of_openEmbedding (d := d) g hg
    (isClosed_closedBall.isOpen_compl : IsOpen (ballRadius d r)) hAg hgA
    (eq_univ_of_forall fun v => by
      by_cases hv : v ∈ closedBall (0 : Fin d → ℝ) r
      · exact .inl (hgrange v hv)
      · exact .inr hv)
  have h3 : Bijective (restrictClass (d := d) (ballRadius_subset (N := d) hr.le)) :=
    quasiIso_ballRadius d r hr.le d
  intro u v huv
  obtain ⟨a, rfl⟩ := h1.2 u
  obtain ⟨b, rfl⟩ := h1.2 v
  refine congrArg _ (h2.1 (h3.1 ?_))
  have key : ∀ c : Relative.Homology ℤ A d,
      restrictClass (ballRadius_subset hr.le) (mapClass g hgA c) =
        mapClass g hgP (restrictClass hAP c) := by
    intro c
    exact (mapClass_comp g (ContinuousMap.id _) hgA
      (fun _ hy => ballRadius_subset hr.le hy) c).trans ((mapClass_congr (by rfl) _
        (fun _ hy => hgP (hAP hy)) c).trans
          (mapClass_comp (ContinuousMap.id S) g (fun _ hy => hAP hy) hgP c).symm)
  have key' : ∀ c : Relative.Homology ℤ A d,
      restrictClass h (mapClass ι hιA c) = mapClass ι hιP (restrictClass hAP c) := by
    intro c
    exact (mapClass_comp ι (ContinuousMap.id _) hιA (fun _ hy => h hy) c).trans
      ((mapClass_congr (by rfl) _ (fun _ hy => hιP (hAP hy)) c).trans
        (mapClass_comp (ContinuousMap.id S) ι (fun _ hy => hAP hy) hιP c).symm)
  have hιx : Bijective (mapClass (d := d) ι hιP) :=
    mapClass_bijective_of_openEmbedding ι hι isOpen_compl_singleton hP hιP
      (eq_univ_of_forall fun y => by
        by_cases hy : y = x
        · exact .inl ⟨x', hy.symm⟩
        · exact .inr hy)
  refine (key a).trans (Eq.trans (congrArg _ (hιx.1 ?_)) (key b).symm)
  exact (key' a).symm.trans (huv.trans (key' b))

section Systems

variable (d) [ChartedSpace (Fin d → ℝ) M]

structure IsGeneratorSystem (o : ∀ x : M, Relative.Homology ℤ ({x}ᶜ : Set M) d) : Prop where
  compatible : CompatibleLocalClasses d o
  generator : ∀ x, ∃ e : Relative.Homology ℤ ({x}ᶜ : Set M) d ≃ₗ[ℤ] ℤ, e (o x) = 1

variable {d}

omit [T2Space M] [ChartedSpace (Fin d → ℝ) M] in
lemma generator_unit_mul {x : M} {a b : Relative.Homology ℤ ({x}ᶜ : Set M) d}
    (ha : ∃ e : Relative.Homology ℤ ({x}ᶜ : Set M) d ≃ₗ[ℤ] ℤ, e a = 1)
    (hb : ∃ e : Relative.Homology ℤ ({x}ᶜ : Set M) d ≃ₗ[ℤ] ℤ, e b = 1) :
    ∃ ε : ℤˣ, b = (ε : ℤ) • a := by
  obtain ⟨e, he⟩ := ha
  obtain ⟨e', he'⟩ := hb
  have h1 : b = e b • a := e.injective (by rw [map_zsmul, he, smul_eq_mul, mul_one])
  have h2 : (1 : ℤ) = e b * e' a := by
    conv_lhs => rw [← he', h1, map_zsmul]
    rfl
  obtain ⟨ε, hε⟩ := IsUnit.of_mul_eq_one _ h2.symm
  exact ⟨ε, by rw [hε]; exact h1⟩

omit [T2Space M] [ChartedSpace (Fin d → ℝ) M] in
lemma generator_smul_injective {x : M} {a : Relative.Homology ℤ ({x}ᶜ : Set M) d}
    (ha : ∃ e : Relative.Homology ℤ ({x}ᶜ : Set M) d ≃ₗ[ℤ] ℤ, e a = 1) {m n : ℤ}
    (h : m • a = n • a) : m = n := by
  obtain ⟨e, he⟩ := ha
  have := congrArg e h
  rwa [map_zsmul, map_zsmul, he, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at this

lemma IsGeneratorSystem.eventually_sign {o o' : ∀ x : M, Relative.Homology ℤ ({x}ᶜ : Set M) d}
    (ho : IsGeneratorSystem d o) (ho' : IsGeneratorSystem d o') (x : M) (ε : ℤˣ)
    (h : o' x = (ε : ℤ) • o x) : ∀ᶠ y in 𝓝 x, o' y = (ε : ℤ) • o y := by
  obtain ⟨V, hV, hb⟩ := ho.compatible x
  obtain ⟨V', hV', hb'⟩ := ho'.compatible x
  set φ := chartAt (Fin d → ℝ) x with hφ
  have hxs : x ∈ φ.source := mem_chart_source _ x
  have hN : φ.target ∩ φ.symm ⁻¹' (V ∩ V') ∈ 𝓝 (φ x) := by
    refine inter_mem (φ.open_target.mem_nhds (φ.map_source hxs)) ?_
    refine (φ.continuousAt_symm (φ.map_source hxs)).preimage_mem_nhds ?_
    rw [φ.left_inv hxs]
    exact inter_mem hV hV'
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hN
  have hsub : closedBall (φ x) r ⊆ φ.target := fun v hv => (hball hv).1
  set C : Set M := φ.symm '' closedBall (φ x) r with hC
  have hCc : IsCompact C := (isCompact_closedBall _ _).image_of_continuousOn
    (φ.continuousOn_symm.mono hsub)
  have hCV : C ⊆ V ∩ V' := by
    rintro _ ⟨v, hv, rfl⟩
    exact (hball hv).2
  have hxC : x ∈ C := ⟨φ x, mem_closedBall_self hr.le, φ.left_inv hxs⟩
  have hsubx : (Cᶜ : Set M) ⊆ ({x}ᶜ : Set M) := compl_subset_compl.mpr
    (singleton_subset_iff.mpr hxC)
  obtain ⟨b, hbC⟩ := hb C (hCV.trans inter_subset_left) hCc
  obtain ⟨b', hbC'⟩ := hb' C (hCV.trans inter_subset_right) hCc
  have heq : b' = (ε : ℤ) • b := by
    refine injective_restrictClass_ball φ hxs hr hsub hsubx ?_
    rw [map_zsmul]
    exact (hbC' x hxC).trans (h.trans (congrArg _ (hbC x hxC).symm))
  have hCn : C ∈ 𝓝 x := by
    have h1 : φ.source ∩ φ ⁻¹' ball (φ x) r ∈ 𝓝 x :=
      inter_mem (φ.open_source.mem_nhds hxs)
        ((φ.continuousAt hxs).preimage_mem_nhds (ball_mem_nhds _ hr))
    exact mem_of_superset h1 fun y hy =>
      ⟨φ y, ball_subset_closedBall hy.2, φ.left_inv hy.1⟩
  refine mem_of_superset hCn fun y hy => ?_
  refine (hbC' y hy).symm.trans ?_
  rw [heq]
  refine (map_zsmul _ _ _).trans ?_
  exact congrArg _ (hbC y hy)

lemma IsGeneratorSystem.exists_sign [PreconnectedSpace M]
    {o o' : ∀ x : M, Relative.Homology ℤ ({x}ᶜ : Set M) d}
    (ho : IsGeneratorSystem d o) (ho' : IsGeneratorSystem d o') :
    ∃ ε : ℤˣ, ∀ x, o' x = (ε : ℤ) • o x := by
  rcases isEmpty_or_nonempty M with h | ⟨⟨x₀⟩⟩
  · exact ⟨1, fun x => (h.false x).elim⟩
  obtain ⟨ε, hε⟩ := generator_unit_mul (ho.generator x₀) (ho'.generator x₀)
  refine ⟨ε, fun x => ?_⟩
  have hopen : ∀ δ : ℤˣ, IsOpen {y | o' y = (δ : ℤ) • o y} := fun δ =>
    isOpen_iff_mem_nhds.mpr fun y hy => ho.eventually_sign ho' y δ hy
  have hclosed : IsClosed {y | o' y = (ε : ℤ) • o y} := by
    have e : {y | o' y = (ε : ℤ) • o y}ᶜ = {y | o' y = ((-ε : ℤˣ) : ℤ) • o y} := by
      ext y
      obtain ⟨δ, hδ⟩ := generator_unit_mul (ho.generator y) (ho'.generator y)
      constructor
      · intro hne
        have h1 : δ = -ε := by
          rcases Int.units_eq_one_or δ with h | h <;>
            rcases Int.units_eq_one_or ε with h' | h'
          · exact absurd (hδ.trans (by rw [h, h'])) hne
          · rw [h, h', neg_neg]
          · rw [h, h']
          · exact absurd (hδ.trans (by rw [h, h'])) hne
        change o' y = _
        rw [hδ, h1]
      · intro h heq
        have h1 := generator_smul_injective (ho.generator y)
          ((show o' y = ((-ε : ℤˣ) : ℤ) • o y from h).symm.trans heq)
        have h2 : -ε = ε := Units.ext h1
        rcases Int.units_eq_one_or ε with h3 | h3 <;> rw [h3] at h2 <;> exact absurd h2 (by decide)
    rw [← isOpen_compl_iff, e]
    exact hopen _
  have h : {y | o' y = (ε : ℤ) • o y} = univ :=
    IsClopen.eq_univ ⟨hclosed, hopen ε⟩ ⟨x₀, hε⟩
  exact h.symm.subset (mem_univ x)

end Systems

section Transport

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T1Space X] [T1Space Y]

def pointMap (f : C(X, Y)) (hf : Injective f) (x : X) {y : Y} (h : f x = y) :
    Relative.Homology ℤ ({x}ᶜ : Set X) d →ₗ[ℤ] Relative.Homology ℤ ({y}ᶜ : Set Y) d :=
  mapClass f (A := {x}ᶜ) (B := {y}ᶜ) fun _ ha hc => ha (hf (hc.trans h.symm))

omit [T1Space X] in
lemma pointMap_bijective (f : C(X, Y)) (hf : IsOpenEmbedding f) (x : X) {y : Y} (h : f x = y) :
    Bijective (pointMap (d := d) f hf.injective x h) := by
  refine mapClass_bijective_of_openEmbedding f hf isOpen_compl_singleton
    (Set.ext fun a => ?_) _ (eq_univ_of_forall fun b => ?_)
  · exact not_congr ⟨fun ha => (congrArg f ha).trans h, fun ha => hf.injective (ha.trans h.symm)⟩
  · by_cases hb : b = y
    · exact .inl ⟨x, h.trans hb.symm⟩
    · exact .inr hb

omit [T1Space X] in
lemma generator_pointMap (f : C(X, Y)) (hf : IsOpenEmbedding f) (x : X) {y : Y} (h : f x = y)
    {a : Relative.Homology ℤ ({x}ᶜ : Set X) d}
    (ha : ∃ e : Relative.Homology ℤ ({x}ᶜ : Set X) d ≃ₗ[ℤ] ℤ, e a = 1) :
    ∃ e : Relative.Homology ℤ ({y}ᶜ : Set Y) d ≃ₗ[ℤ] ℤ,
      e (pointMap f hf.injective x h a) = 1 := by
  obtain ⟨e, he⟩ := ha
  let φ := LinearEquiv.ofBijective _ (pointMap_bijective (d := d) f hf x h)
  refine ⟨φ.symm.trans e, ?_⟩
  change e (φ.symm (φ a)) = 1
  rw [φ.symm_apply_apply]
  exact he

omit [T1Space X] [T1Space Y] in
lemma exists_compact_class (f : C(X, Y)) (hf : IsOpenEmbedding f)
    (o : ∀ x : X, Relative.Homology ℤ ({x}ᶜ : Set X) d) (C : Set X)
    (b : Relative.Homology ℤ Cᶜ d)
    (hb : ∀ x (hx : x ∈ C), restrictClass (B := {x}ᶜ) (compl_subset_compl.mpr
      (singleton_subset_iff.mpr hx)) b = o x) :
    ∃ b' : Relative.Homology ℤ (f '' C)ᶜ d, ∀ x (hx : x ∈ C),
      restrictClass (B := {f x}ᶜ) (compl_subset_compl.mpr
        (singleton_subset_iff.mpr (mem_image_of_mem f hx))) b' =
          pointMap f hf.injective x rfl (o x) := by
  have hm : MapsTo f Cᶜ (f '' C)ᶜ := fun a ha ⟨c, hc, h⟩ => ha (hf.injective h ▸ hc)
  refine ⟨mapClass f hm b, fun x hx => ?_⟩
  rw [← hb x hx]
  have hfx : MapsTo f {x}ᶜ {f x}ᶜ := fun a ha hc => ha (hf.injective hc)
  have hsub : (f '' C)ᶜ ⊆ ({f x}ᶜ : Set Y) :=
    compl_subset_compl.mpr (singleton_subset_iff.mpr (mem_image_of_mem f hx))
  have hsub' : Cᶜ ⊆ ({x}ᶜ : Set X) := compl_subset_compl.mpr (singleton_subset_iff.mpr hx)
  exact (mapClass_comp f (ContinuousMap.id Y) hm (fun _ ha => hsub ha) b).trans
    ((mapClass_congr (by rfl) _ (fun _ ha => hfx (hsub' ha)) b).trans
      (mapClass_comp (ContinuousMap.id X) f (fun _ ha => hsub' ha) hfx b).symm)

end Transport

section Exists

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (Fin d → ℝ) M]

omit [ChartedSpace (Fin d → ℝ) M] in
lemma exists_generatorSystem_of_chart (φ : OpenPartialHomeomorph M (Fin d → ℝ)) :
    ∃ o : ∀ x : φ.source, Relative.Homology ℤ ({x}ᶜ : Set φ.source) d,
      (∀ x : φ.source, ∃ V ∈ 𝓝 x, ∀ C ⊆ V, IsCompact C →
        ∃ b : Relative.Homology ℤ Cᶜ d, ∀ y (hy : y ∈ C),
          restrictClass (B := {y}ᶜ) (compl_subset_compl.mpr (singleton_subset_iff.mpr hy)) b =
            o y) ∧
      ∀ x, ∃ e : Relative.Homology ℤ ({x}ᶜ : Set φ.source) d ≃ₗ[ℤ] ℤ, e (o x) = 1 := by
  rcases isEmpty_or_nonempty φ.source with h | ⟨⟨x₀⟩⟩
  · exact ⟨fun x => (h.false x).elim, fun x => (h.false x).elim, fun x => (h.false x).elim⟩
  have : Nonempty φ.source := ⟨x₀⟩
  let c : OpenPartialHomeomorph φ.source (Fin d → ℝ) :=
    IsOpenEmbedding.toOpenPartialHomeomorph (φ.source.domRestrict φ) φ.isOpenEmbedding_restrict
  have hc : c.source = univ := IsOpenEmbedding.toOpenPartialHomeomorph_source _ _
  let cs : ChartedSpace (Fin d → ℝ) φ.source := c.singletonChartedSpace hc
  have hpos : PositivelyOriented d φ.source := by
    intro e he e' he' z hz
    have h1 : e = c := c.singletonChartedSpace_mem_atlas_eq hc e he
    have h2 : e' = c := c.singletonChartedSpace_mem_atlas_eq hc e' he'
    subst h1 h2
    have h3 : (c.symm.trans c : (Fin d → ℝ) → (Fin d → ℝ)) =ᶠ[𝓝 z] id := by
      filter_upwards [(c.symm.trans c).open_source.mem_nhds hz] with w hw
      exact c.right_inv hw.1
    rw [h3.fderiv_eq, fderiv_id]
    change 0 < LinearMap.det LinearMap.id
    rw [LinearMap.det_id]
    exact zero_lt_one
  refine ⟨orientedChainClass d, compatibleLocalClasses_oriented d hpos, fun x => ?_⟩
  exact ⟨orientedChainCoordinate d x, orientedChainCoordinate_class d x⟩

theorem exists_isGeneratorSystem [SimplyConnectedSpace M] :
    ∃ o : ∀ x : M, Relative.Homology ℤ ({x}ᶜ : Set M) d, IsGeneratorSystem d o := by
  have : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace (Fin d → ℝ) M
  set U : M → Set M := fun x => (chartAt (Fin d → ℝ) x).source with hU
  have hUo : ∀ x, IsOpen (U x) := fun x => (chartAt (Fin d → ℝ) x).open_source
  have hmem : ∀ x, x ∈ U x := fun x => mem_chart_source _ x
  choose o hcomp hgen using fun x : M =>
    exists_generatorSystem_of_chart (chartAt (Fin d → ℝ) x)
  let ι (x : M) : C(U x, M) := ⟨Subtype.val, continuous_subtype_val⟩
  have hι : ∀ x, IsOpenEmbedding (ι x) := fun x => (hUo x).isOpenEmbedding_subtypeVal
  let local' (x y : M) (hy : y ∈ U x) : Relative.Homology ℤ ({y}ᶜ : Set M) d :=
    pointMap (ι x) (hι x).injective ⟨y, hy⟩ rfl (o x ⟨y, hy⟩)
  have hlocalgen : ∀ x y (hy : y ∈ U x),
      ∃ e : Relative.Homology ℤ ({y}ᶜ : Set M) d ≃ₗ[ℤ] ℤ, e (local' x y hy) = 1 :=
    fun x y hy => generator_pointMap (X := U x) (Y := M) (ι x) (hι x) ⟨y, hy⟩ (y := y) rfl
      (hgen x ⟨y, hy⟩)
  have hnear : ∀ x y (_ : y ∈ U x), ∃ V ∈ 𝓝 y, ∀ C ⊆ V, IsCompact C →
      ∃ b : Relative.Homology ℤ Cᶜ d, ∀ z (hz : z ∈ C), ∃ hzU : z ∈ U x,
        restrictClass (B := {z}ᶜ) (compl_subset_compl.mpr (singleton_subset_iff.mpr hz)) b =
          local' x z hzU := by
    intro x y hy
    obtain ⟨V, hV, h⟩ := hcomp x ⟨y, hy⟩
    refine ⟨(↑) '' V, (hι x).isOpenMap.image_mem_nhds hV, fun C hCV hC => ?_⟩
    set C' : Set (U x) := (↑) ⁻¹' C with hC'
    have himage : (ι x) '' C' = C := by
      refine Subset.antisymm (image_preimage_subset _ _) fun z hz => ?_
      obtain ⟨w, -, rfl⟩ := hCV hz
      exact ⟨w, hz, rfl⟩
    have hC'c : IsCompact C' := by
      rw [(hι x).isEmbedding.isCompact_iff, himage]
      exact hC
    have hC'V : C' ⊆ V := fun w hw => by
      obtain ⟨w', hw', e⟩ := hCV hw
      exact Subtype.ext e ▸ hw'
    obtain ⟨b, hb⟩ := h C' hC'V hC'c
    obtain ⟨b', hb'⟩ := exists_compact_class (ι x) (hι x) (o x) C' b hb
    rw [← himage]
    refine ⟨b', fun z hz => ?_⟩
    obtain ⟨w, hw, rfl⟩ := hz
    exact ⟨w.2, hb' w hw⟩
  have hsystem : ∀ x : M, ∀ y ∈ U x, ∀ z (hz : y ∈ U z), ∀ (hx : y ∈ U x) (ε : ℤˣ),
      local' z y hz = (ε : ℤ) • local' x y hx →
        ∀ᶠ w in 𝓝 y, ∀ (hwz : w ∈ U z) (hwx : w ∈ U x),
          local' z w hwz = (ε : ℤ) • local' x w hwx := by
    intro x y _ z hz hx ε he
    obtain ⟨V, hV, h⟩ := hnear x y hx
    obtain ⟨V', hV', h'⟩ := hnear z y hz
    set ψ := chartAt (Fin d → ℝ) y with hψ
    have hys : y ∈ ψ.source := mem_chart_source _ y
    have hN : ψ.target ∩ ψ.symm ⁻¹' (V ∩ V') ∈ 𝓝 (ψ y) := by
      refine inter_mem (ψ.open_target.mem_nhds (ψ.map_source hys)) ?_
      refine (ψ.continuousAt_symm (ψ.map_source hys)).preimage_mem_nhds ?_
      rw [ψ.left_inv hys]
      exact inter_mem hV hV'
    obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hN
    have hsub : closedBall (ψ y) r ⊆ ψ.target := fun v hv => (hball hv).1
    set C : Set M := ψ.symm '' closedBall (ψ y) r with hC
    have hCc : IsCompact C := (isCompact_closedBall _ _).image_of_continuousOn
      (ψ.continuousOn_symm.mono hsub)
    have hCV : C ⊆ V ∩ V' := by
      rintro _ ⟨v, hv, rfl⟩
      exact (hball hv).2
    have hyC : y ∈ C := ⟨ψ y, mem_closedBall_self hr.le, ψ.left_inv hys⟩
    have hsuby : (Cᶜ : Set M) ⊆ ({y}ᶜ : Set M) := compl_subset_compl.mpr
      (singleton_subset_iff.mpr hyC)
    obtain ⟨b, hb⟩ := h C (hCV.trans inter_subset_left) hCc
    obtain ⟨b', hb'⟩ := h' C (hCV.trans inter_subset_right) hCc
    have heq : b' = (ε : ℤ) • b := by
      refine injective_restrictClass_ball ψ hys hr hsub hsuby ?_
      rw [map_zsmul]
      obtain ⟨_, h1⟩ := hb y hyC
      obtain ⟨_, h2⟩ := hb' y hyC
      exact h2.trans (he.trans (congrArg _ h1.symm))
    have hCn : C ∈ 𝓝 y := by
      have h1 : ψ.source ∩ ψ ⁻¹' ball (ψ y) r ∈ 𝓝 y :=
        inter_mem (ψ.open_source.mem_nhds hys)
          ((ψ.continuousAt hys).preimage_mem_nhds (ball_mem_nhds _ hr))
      exact mem_of_superset h1 fun w hw =>
        ⟨ψ w, ball_subset_closedBall hw.2, ψ.left_inv hw.1⟩
    refine mem_of_superset hCn fun w hw _ _ => ?_
    obtain ⟨_, h1⟩ := hb w hw
    obtain ⟨_, h2⟩ := hb' w hw
    refine h2.symm.trans ?_
    rw [heq]
    exact (map_zsmul _ _ _).trans (congrArg _ h1)
  have hex : ∀ x y, ∃ ε : ℤˣ, ∀ hy : y ∈ U x,
      local' x y hy = (ε : ℤ) • local' y y (hmem y) := by
    intro x y
    by_cases hy : y ∈ U x
    · obtain ⟨ε, hε⟩ := generator_unit_mul (hlocalgen y y (hmem y)) (hlocalgen x y hy)
      exact ⟨ε, fun _ => hε⟩
    · exact ⟨1, fun h => absurd h hy⟩
  choose g hg using hex
  have hself : ∀ x, g x x = 1 := by
    intro x
    have h := hg x x (hmem x)
    have h1 := generator_smul_injective (hlocalgen x x (hmem x)) (m := 1)
      (n := (g x x : ℤ)) ((one_smul ℤ _).trans h)
    exact Units.ext h1.symm
  have hcocycle : ∀ x z, ∀ y ∈ U x ∩ U z, ∀ᶠ w in 𝓝 y, g x w * g z w = g x y * g z y := by
    intro x z y hy
    have hrel : local' z y hy.2 = ((g z y * g x y : ℤˣ) : ℤ) • local' x y hy.1 := by
      rw [hg z y hy.2, hg x y hy.1, smul_smul, ← Units.val_mul, mul_assoc,
        Int.units_mul_self, mul_one]
    filter_upwards [hsystem x y hy.1 z hy.2 hy.1 _ hrel, (hUo x).mem_nhds hy.1,
      (hUo z).mem_nhds hy.2] with w hw hwx hwz
    have h := hw hwz hwx
    rw [hg z w hwz, hg x w hwx, smul_smul, ← Units.val_mul] at h
    have h1 := Units.ext (generator_smul_injective (hlocalgen w w (hmem w)) h)
    have h2 : g z w = g z y * g x y * g x w := h1
    calc g x w * g z w = g x w * (g z y * g x y * g x w) := by rw [h2]
      _ = g x y * g z y := by
        rw [mul_comm (g x w), mul_assoc (g z y * g x y), Int.units_mul_self, mul_one,
          mul_comm]
  obtain ⟨sign, hsign⟩ := SmoothCobordism.Slide.exists_sign_of_cocycle U hUo hmem g hcocycle hself
  refine ⟨fun x => (sign x : ℤ) • local' x x (hmem x), fun x => ?_, fun x => ?_⟩
  · obtain ⟨V, hV, h⟩ := hnear x x (hmem x)
    obtain ⟨W, hW, hWo, hxW⟩ := mem_nhds_iff.mp ((hsign x).and ((hUo x).mem_nhds (hmem x)))
    refine ⟨V ∩ W, inter_mem hV (hWo.mem_nhds hxW), fun C hC hCc => ?_⟩
    obtain ⟨b, hb⟩ := h C (hC.trans inter_subset_left) hCc
    refine ⟨(sign x : ℤ) • b, fun y hy => ?_⟩
    obtain ⟨hyU, h1⟩ := hb y hy
    have h2 := (hW (hC hy).2).1
    change restrictClass _ ((sign x : ℤ) • b) = (sign y : ℤ) • local' y y (hmem y)
    refine (map_zsmul _ _ _).trans ?_
    rw [h1, hg x y hyU, smul_smul, ← Units.val_mul, ← h2]
  · obtain ⟨e, he⟩ := hlocalgen x x (hmem x)
    rcases Int.units_eq_one_or (sign x) with h | h
    · exact ⟨e, by rw [h, Units.val_one, one_smul, he]⟩
    · exact ⟨e.trans (LinearEquiv.neg ℤ), by
        change -(e ((sign x : ℤ) • local' x x (hmem x))) = 1
        rw [h, map_zsmul, he]
        rfl⟩

end Exists

section Character

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (Fin d → ℝ) N]
  {G : Type} [Group G] [MulAction G N] [ContinuousConstSMul G N]

def smulMap (g : G) : C(N, N) := ⟨fun x => g • x, continuous_const_smul g⟩

omit [T2Space N] in
lemma smulMap_isOpenEmbedding (g : G) : IsOpenEmbedding (smulMap (N := N) g) :=
  (Homeomorph.smul g).isOpenEmbedding

def actClass (g : G) (x : N) : Relative.Homology ℤ ({x}ᶜ : Set N) d →ₗ[ℤ]
    Relative.Homology ℤ ({g • x}ᶜ : Set N) d :=
  pointMap (smulMap g) (MulAction.injective g) x rfl

omit [ChartedSpace (Fin d → ℝ) N] in
lemma IsGeneratorSystem.act {o : ∀ x : N, Relative.Homology ℤ ({x}ᶜ : Set N) d}
    (ho : IsGeneratorSystem d o) (g : G) :
    ∃ o' : ∀ x : N, Relative.Homology ℤ ({x}ᶜ : Set N) d, IsGeneratorSystem d o' ∧
      ∀ x, o' (g • x) = actClass g x (o x) := by
  have hex : ∀ y : N, ∃ a : Relative.Homology ℤ ({y}ᶜ : Set N) d, ∀ x (h : g • x = y),
      a = pointMap (smulMap g) (MulAction.injective g) x h (o x) := by
    intro y
    refine ⟨pointMap (smulMap g) (MulAction.injective g) (g⁻¹ • y) (smul_inv_smul g y)
      (o (g⁻¹ • y)), fun x h => ?_⟩
    have e : x = g⁻¹ • y := by rw [← h, inv_smul_smul]
    subst e
    rfl
  choose o' ho' using hex
  refine ⟨o', ⟨fun y => ?_, fun y => ?_⟩, fun x => ho' _ x rfl⟩
  · obtain ⟨V, hV, h⟩ := ho.compatible (g⁻¹ • y)
    have hV' : smulMap g '' V ∈ 𝓝 y := by
      have := (smulMap_isOpenEmbedding (N := N) g).isOpenMap.image_mem_nhds hV
      rwa [show smulMap g (g⁻¹ • y) = y from smul_inv_smul g y] at this
    refine ⟨smulMap g '' V, hV', fun C hC hCc => ?_⟩
    set C' : Set N := smulMap g ⁻¹' C with hC'
    have himage : smulMap g '' C' = C := by
      refine Subset.antisymm (image_preimage_subset _ _) fun z hz => ?_
      obtain ⟨w, -, rfl⟩ := hC hz
      exact ⟨w, hz, rfl⟩
    have hC'c : IsCompact C' := by
      rw [(smulMap_isOpenEmbedding (N := N) g).isEmbedding.isCompact_iff, himage]
      exact hCc
    have hC'V : C' ⊆ V := fun w hw => by
      obtain ⟨w', hw', e⟩ := hC hw
      exact MulAction.injective g e ▸ hw'
    obtain ⟨b, hb⟩ := h C' hC'V hC'c
    obtain ⟨b', hb'⟩ := exists_compact_class (smulMap g) (smulMap_isOpenEmbedding g) o C' b hb
    rw [← himage]
    refine ⟨b', fun z hz => ?_⟩
    obtain ⟨w, hw, rfl⟩ := hz
    exact (hb' w hw).trans (ho' _ w rfl).symm
  · obtain ⟨x, rfl⟩ := MulAction.surjective g y
    have h := generator_pointMap (smulMap g) (smulMap_isOpenEmbedding (N := N) g) x
      (y := g • x) rfl (ho.generator x)
    rwa [ho' _ x rfl]

theorem exists_orientationCharacter [PreconnectedSpace N] [Nonempty N]
    {o : ∀ x : N, Relative.Homology ℤ ({x}ᶜ : Set N) d} (ho : IsGeneratorSystem d o) :
    ∃ θ : G →* ℤˣ, ∀ (g : G) (x : N), actClass g x (o x) = (θ g : ℤ) • o (g • x) := by
  have hex : ∀ g : G, ∃ ε : ℤˣ, ∀ x : N, actClass g x (o x) = (ε : ℤ) • o (g • x) := by
    intro g
    obtain ⟨o', ho', h⟩ := ho.act g
    obtain ⟨ε, hε⟩ := ho.exists_sign ho'
    exact ⟨ε, fun x => (h x).symm.trans (hε (g • x))⟩
  choose θ hθ using hex
  obtain ⟨x₀⟩ := ‹Nonempty N›
  have huniq : ∀ (g : G) (ε : ℤˣ), actClass g x₀ (o x₀) = (ε : ℤ) • o (g • x₀) → θ g = ε := by
    intro g ε h
    exact Units.ext (generator_smul_injective (ho.generator (g • x₀)) ((hθ g x₀).symm.trans h))
  have hcomp : ∀ (g h : G) (x : N) (a : Relative.Homology ℤ ({x}ᶜ : Set N) d)
      (b : Relative.Homology ℤ ({h • x}ᶜ : Set N) d), b = actClass h x a →
        ∀ (z : N) (e : (g * h) • x = z) (e' : g • h • x = z),
          pointMap (smulMap (g * h)) (MulAction.injective _) x e a =
            pointMap (smulMap g) (MulAction.injective _) (h • x) e' b := by
    intro g h x a b hb z e e'
    subst hb
    refine Eq.symm (Eq.trans (mapClass_comp (smulMap h) (smulMap g) _ _ a) ?_)
    exact mapClass_congr (ContinuousMap.ext fun w => (mul_smul g h w).symm) _ _ a
  refine ⟨MonoidHom.mk' θ fun g h => huniq _ _ ?_, hθ⟩
  have e : g • h • x₀ = (g * h) • x₀ := (mul_smul g h x₀).symm
  have key : ∀ (z : N) (e1 : (g * h) • x₀ = z) (e2 : g • h • x₀ = z),
      pointMap (smulMap (g * h)) (MulAction.injective _) x₀ e1 (o x₀) =
        ((θ h : ℤˣ) : ℤ) • pointMap (smulMap g) (MulAction.injective _) (h • x₀) e2
          (o (h • x₀)) := by
    intro z e1 e2
    rw [hcomp g h x₀ (o x₀) _ rfl z e1 e2, hθ h x₀, map_zsmul]
  refine (key _ rfl e).trans ?_
  have h2 : ∀ (z : N) (e2 : g • h • x₀ = z),
      pointMap (smulMap g) (MulAction.injective _) (h • x₀) e2 (o (h • x₀)) =
        ((θ g : ℤˣ) : ℤ) • o z := by
    intro z e2
    subst e2
    exact hθ g (h • x₀)
  rw [h2 _ e, smul_smul, mul_comm, ← Units.val_mul]

end Character

section Quotient

lemma relCycle_map {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (g : C(X, Y))
    {A : Set X} {B : Set Y} (h : MapsTo g A B) (z : Chains ℤ X d)
    (hz : (supportedComplex ℤ A).projection.f d z ∈ (Relative.complex ℤ A).cycles d) :
    ∃ hz' : (supportedComplex ℤ B).projection.f d (push ℤ g d z) ∈
        (Relative.complex ℤ B).cycles d,
      (Relative.complex ℤ B).cycleClass _ hz' =
        mapClass g h ((Relative.complex ℤ A).cycleClass _ hz) := by
  have hz' := (Relative.inducedMap ℤ A B g h).maps_cycles hz
  exact ⟨hz', rfl⟩

lemma relCycle_restrict {X : Type} [TopologicalSpace X] {A B : Set X} (h : A ⊆ B)
    (z : Chains ℤ X d) (hz : (supportedComplex ℤ A).projection.f d z ∈
      (Relative.complex ℤ A).cycles d) :
    ∃ hz' : (supportedComplex ℤ B).projection.f d z ∈ (Relative.complex ℤ B).cycles d,
      (Relative.complex ℤ B).cycleClass _ hz' =
        restrictClass h ((Relative.complex ℤ A).cycleClass _ hz) := by
  have e : (Relative.inducedMap ℤ A B (ContinuousMap.id X) h).f d
      ((supportedComplex ℤ A).projection.f d z) = (supportedComplex ℤ B).projection.f d z := by
    change (supportedComplex ℤ B).projection.f d (push ℤ (ContinuousMap.id X) d z) = _
    rw [push_id]
  have hz' := (Relative.inducedMap ℤ A B (ContinuousMap.id X) h).maps_cycles hz
  refine ⟨e ▸ hz', ?_⟩
  exact congrArg ((Relative.complex ℤ B).quotientMap d) (Subtype.ext e.symm)

variable {N M : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace (Fin d → ℝ) N]
  [TopologicalSpace M] [T2Space M] [ChartedSpace (Fin d → ℝ) M]
  {G : Type} [Group G] [MulAction G N] [ContinuousConstSMul G N] {f : C(N, M)}

omit [ChartedSpace (Fin d → ℝ) N] in
theorem exists_orientationFamily_quotient (hf : IsQuotientCoveringMap f G)
    {o : ∀ x : N, Relative.Homology ℤ ({x}ᶜ : Set N) d} (ho : IsGeneratorSystem d o)
    (hinv : ∀ (g : G) (x : N), actClass g x (o x) = o (g • x)) :
    ∃ μ : OrientationFamily M d, ∀ (x : N) (W : Set N) (_ : IsOpen W)
      (hWf : IsOpenEmbedding (W.domRestrict f)) (hx : x ∈ W)
      (b : Relative.Homology ℤ ({(⟨x, hx⟩ : W)}ᶜ : Set W) d),
      pointMap (⟨Subtype.val, continuous_subtype_val⟩ : C(W, N)) Subtype.val_injective
        ⟨x, hx⟩ rfl b = o x → ∀ (K : Set M) (hK : IsCompact K), f x ∈ K →
          ∃ hc : (supportedComplex ℤ ({f x}ᶜ : Set M)).projection.f d (μ.chain K hK) ∈
              (Relative.complex ℤ ({f x}ᶜ : Set M)).cycles d,
            (Relative.complex ℤ ({f x}ᶜ : Set M)).cycleClass _ hc =
              pointMap (⟨W.domRestrict f, f.continuous.comp continuous_subtype_val⟩ : C(W, M))
                hWf.injective ⟨x, hx⟩ rfl b := by
  have hloc := hf.isCoveringMap.isLocalHomeomorph
  have hsec : ∀ x : N, ∃ U : Set N, IsOpen U ∧ x ∈ U ∧ IsOpenEmbedding (U.domRestrict f) := by
    intro x
    obtain ⟨φ, hx, hφ⟩ := hloc x
    refine ⟨φ.source, φ.open_source, hx, ?_⟩
    rw [hφ]
    exact φ.isOpenEmbedding_restrict
  choose U hUo hxU hUf using hsec
  have hpt : ∀ (W : Set N) (hW : IsOpen W) (hWf : IsOpenEmbedding (W.domRestrict f)) (x : N)
      (hx : x ∈ W), ∃ a : Relative.Homology ℤ ({(⟨x, hx⟩ : W)}ᶜ : Set W) d,
        pointMap (d := d) (⟨Subtype.val, continuous_subtype_val⟩ : C(W, N))
          Subtype.val_injective ⟨x, hx⟩ rfl a = o x := fun W hW hWf x hx =>
    (pointMap_bijective (⟨Subtype.val, continuous_subtype_val⟩ : C(W, N))
      hW.isOpenEmbedding_subtypeVal ⟨x, hx⟩ rfl).2 (o x)
  let fW (W : Set N) : C(W, M) := ⟨W.domRestrict f, f.continuous.comp continuous_subtype_val⟩
  choose a ha using fun x => hpt (U x) (hUo x) (hUf x) x (hxU x)
  let σ (x : N) : Relative.Homology ℤ ({f x}ᶜ : Set M) d :=
    pointMap (fW (U x)) (hUf x).injective ⟨x, hxU x⟩ rfl (a x)
  have hσ : ∀ (W : Set N) (hW : IsOpen W) (hWf : IsOpenEmbedding (W.domRestrict f)) (x : N)
      (hx : x ∈ W) (b : Relative.Homology ℤ ({(⟨x, hx⟩ : W)}ᶜ : Set W) d),
      pointMap (⟨Subtype.val, continuous_subtype_val⟩ : C(W, N)) Subtype.val_injective
        ⟨x, hx⟩ rfl b = o x → pointMap (fW W) hWf.injective ⟨x, hx⟩ rfl b = σ x := by
    intro W hW hWf x hx b hb
    set V := W ∩ U x with hV
    have hVo : IsOpen V := hW.inter (hUo x)
    have hxV : x ∈ V := ⟨hx, hxU x⟩
    let i₁ : C(V, W) := ⟨fun y => ⟨y.1, y.2.1⟩, continuous_subtype_val.subtype_mk _⟩
    let i₂ : C(V, U x) := ⟨fun y => ⟨y.1, y.2.2⟩, continuous_subtype_val.subtype_mk _⟩
    have h1 : Injective i₁ := fun y z h => Subtype.ext (congrArg (fun w : W => w.1) h)
    have h2 : Injective i₂ := fun y z h => Subtype.ext (congrArg (fun w : U x => w.1) h)
    obtain ⟨c, hc⟩ := (pointMap_bijective (d := d) (⟨Subtype.val, continuous_subtype_val⟩ : C(V, N))
      hVo.isOpenEmbedding_subtypeVal ⟨x, hxV⟩ rfl).2 (o x)
    have key : ∀ (W' : Set N) (hW' : IsOpen W') (x' : N) (hx' : x ∈ W') (i : C(V, W'))
        (hi : Injective i) (e : i ⟨x, hxV⟩ = ⟨x, hx'⟩)
        (_ : ∀ y, (i y).1 = y.1) (b' : Relative.Homology ℤ ({(⟨x, hx'⟩ : W')}ᶜ : Set W') d),
        pointMap (⟨Subtype.val, continuous_subtype_val⟩ : C(W', N)) Subtype.val_injective
          ⟨x, hx'⟩ rfl b' = o x → pointMap i hi ⟨x, hxV⟩ e c = b' := by
      intro W' hW' _ hx' i hi e hval b' hb'
      refine (pointMap_bijective (⟨Subtype.val, continuous_subtype_val⟩ : C(W', N))
        hW'.isOpenEmbedding_subtypeVal ⟨x, hx'⟩ rfl).1 (Eq.trans ?_ hb'.symm)
      rw [← hc]
      refine (mapClass_comp i ⟨Subtype.val, continuous_subtype_val⟩ _ _ c).trans ?_
      exact mapClass_congr (ContinuousMap.ext hval) _ _ c
    have e1 := key W hW x hx i₁ h1 rfl (fun _ => rfl) b hb
    have e2 := key (U x) (hUo x) x (hxU x) i₂ h2 rfl (fun _ => rfl) (a x) (ha x)
    change _ = pointMap (fW (U x)) (hUf x).injective ⟨x, hxU x⟩ rfl (a x)
    rw [← e1, ← e2]
    refine (mapClass_comp i₁ (fW W) _ _ c).trans (Eq.trans ?_ (mapClass_comp i₂ (fW (U x)) _ _ c).symm)
    exact mapClass_congr (by rfl) _ _ c
  have hσinv : ∀ (g : G) (x : N) (z : M) (e : f (g • x) = z) (e' : f x = z),
      HEq (σ (g • x)) (σ x) := by
    intro g x _ _ _
    have hfg : ∀ y, f (g • y) = f y := fun y => hf.apply_eq_iff_mem_orbit.mpr ⟨g, rfl⟩
    set W := smulMap g '' U x with hW
    have hWo : IsOpen W := (smulMap_isOpenEmbedding (N := N) g).isOpenMap _ (hUo x)
    have hgx : g • x ∈ W := ⟨x, hxU x, rfl⟩
    let j : C(U x, W) := ⟨fun y => ⟨g • y.1, y.1, y.2, rfl⟩,
      ((continuous_const_smul g).comp continuous_subtype_val).subtype_mk _⟩
    have hj : IsHomeomorph j := by
      refine isHomeomorph_iff_isEmbedding_surjective.mpr ⟨?_, ?_⟩
      · have h1 : IsEmbedding fun y : U x => g • y.1 :=
          (Homeomorph.smul (α := N) g).isEmbedding.comp IsEmbedding.subtypeVal
        exact h1.codRestrict W fun y => ⟨y.1, y.2, rfl⟩
      · rintro ⟨_, y, hy, rfl⟩
        exact ⟨⟨y, hy⟩, rfl⟩
    have hWf : IsOpenEmbedding (W.domRestrict f) := by
      have h1 : W.domRestrict f ∘ j = (U x).domRestrict f := funext fun y => hfg y.1
      have h2 : W.domRestrict f = (U x).domRestrict f ∘ (hj.homeomorph j).symm := by
        rw [← h1]
        funext w
        exact congrArg (W.domRestrict f) ((hj.homeomorph j).apply_symm_apply w).symm
      rw [h2]
      exact (hUf x).comp (hj.homeomorph j).symm.isOpenEmbedding
    have hb : pointMap (⟨Subtype.val, continuous_subtype_val⟩ : C(W, N)) Subtype.val_injective
        ⟨g • x, hgx⟩ rfl (pointMap j hj.injective ⟨x, hxU x⟩ rfl (a x)) = o (g • x) := by
      rw [← hinv g x, ← ha x]
      refine (mapClass_comp j ⟨Subtype.val, continuous_subtype_val⟩ _ _ (a x)).trans
        (Eq.trans ?_ (mapClass_comp ⟨Subtype.val, continuous_subtype_val⟩ (smulMap g) _ _
          (a x)).symm)
      exact mapClass_congr (by rfl) _ _ (a x)
    have h := hσ W hWo hWf (g • x) hgx _ hb
    rw [← h]
    have key : ∀ (z : M) (e1 : f (g • x) = z) (e2 : f x = z),
        pointMap (fW W) hWf.injective ⟨g • x, hgx⟩ (y := z) e1
          (pointMap j hj.injective ⟨x, hxU x⟩ rfl (a x)) =
            pointMap (fW (U x)) (hUf x).injective ⟨x, hxU x⟩ (y := z) e2 (a x) := by
      intro z e1 e2
      refine (mapClass_comp j (fW W) _ _ (a x)).trans ?_
      exact mapClass_congr (ContinuousMap.ext fun y => hfg y.1) _ _ (a x)
    have hcast : ∀ (z z' : M) (e : z = z') (u : Relative.Homology ℤ ({z}ᶜ : Set M) d)
        (v : Relative.Homology ℤ ({z'}ᶜ : Set M) d), (∀ (e' : z = z'), e' ▸ u = v) →
          HEq u v := by
      intro z z' e u v h
      subst e
      exact heq_of_eq (h rfl)
    refine hcast _ _ (hfg x) _ _ fun e' => ?_
    have h3 : ∀ (z z' : M) (e : z = z') (e1 : f (g • x) = z) (e2 : f x = z'),
        e ▸ pointMap (fW W) hWf.injective ⟨g • x, hgx⟩ (y := z) e1
          (pointMap j hj.injective ⟨x, hxU x⟩ rfl (a x)) =
            pointMap (fW (U x)) (hUf x).injective ⟨x, hxU x⟩ (y := z') e2 (a x) := by
      intro z z' e e1 e2
      subst e
      exact key z e1 e2
    exact h3 _ _ e' rfl rfl
  have hsurj : Surjective f := hf.toIsQuotientMap.surjective
  have hwell : ∀ y : M, ∃ b : Relative.Homology ℤ ({y}ᶜ : Set M) d,
      ∀ x (e : f x = y), HEq (σ x) b := by
    intro y
    obtain ⟨x₀, rfl⟩ := hsurj y
    refine ⟨σ x₀, fun x e => ?_⟩
    obtain ⟨g, hg⟩ := hf.apply_eq_iff_mem_orbit.mp e
    have hg' : g • x₀ = x := hg
    subst hg'
    exact hσinv g x₀ _ e rfl
  choose o₀ ho₀ using hwell
  have ho₀x : ∀ x, o₀ (f x) = σ x := fun x => (eq_of_heq (ho₀ _ x rfl)).symm
  have hgen : ∀ y, ∃ e : Relative.Homology ℤ ({y}ᶜ : Set M) d ≃ₗ[ℤ] ℤ, e (o₀ y) = 1 := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    rw [ho₀x]
    refine generator_pointMap (fW (U x)) (hUf x) ⟨x, hxU x⟩ rfl ?_
    obtain ⟨e, he⟩ := ho.generator x
    let φ := LinearEquiv.ofBijective _ (pointMap_bijective (d := d)
      (⟨Subtype.val, continuous_subtype_val⟩ : C(U x, N)) (hUo x).isOpenEmbedding_subtypeVal
      ⟨x, hxU x⟩ rfl)
    refine ⟨φ.trans e, ?_⟩
    change e (φ (a x)) = 1
    rw [show φ (a x) = o x from ha x]
    exact he
  have hcompat : CompatibleLocalClasses d o₀ := by
    intro y
    obtain ⟨x, rfl⟩ := hsurj y
    obtain ⟨V, hV, h⟩ := ho.compatible x
    have hV' : f '' (V ∩ U x) ∈ 𝓝 (f x) :=
      hloc.isOpenMap.image_mem_nhds (inter_mem hV ((hUo x).mem_nhds (hxU x)))
    refine ⟨f '' (V ∩ U x), hV', fun C hC hCc => ?_⟩
    set C' : Set (U x) := (U x).domRestrict f ⁻¹' C with hC'
    have himage : fW (U x) '' C' = C := by
      refine Subset.antisymm (image_preimage_subset _ _) fun z hz => ?_
      obtain ⟨w, hw, rfl⟩ := hC hz
      exact ⟨⟨w, hw.2⟩, hz, rfl⟩
    have hC'c : IsCompact C' := by
      rw [(hUf x).isEmbedding.isCompact_iff]
      exact himage.symm ▸ hCc
    have hC'V : ∀ w ∈ C', w.1 ∈ V := by
      intro w hw
      obtain ⟨w', hw', e⟩ := hC hw
      have h1 : (⟨w', hw'.2⟩ : U x) = w := (hUf x).injective e
      rw [← h1]
      exact hw'.1
    set ι : C(U x, N) := ⟨Subtype.val, continuous_subtype_val⟩ with hι
    have hC'i : IsCompact (ι '' C') := hC'c.image ι.continuous
    have hC'iV : ι '' C' ⊆ V := by
      rintro _ ⟨w, hw, rfl⟩
      exact hC'V w hw
    obtain ⟨b, hb⟩ := h (ι '' C') hC'iV hC'i
    have hm : MapsTo ι C'ᶜ (ι '' C')ᶜ := fun w hw ⟨w', hw', e⟩ =>
      hw (Subtype.val_injective e ▸ hw')
    have hbij : Bijective (mapClass (d := d) ι hm) := by
      refine mapClass_bijective_of_openEmbedding ι (hUo x).isOpenEmbedding_subtypeVal
        hC'i.isClosed.isOpen_compl (Set.ext fun w => not_congr ?_) hm
        (eq_univ_of_forall fun z => ?_)
      · exact ⟨fun hw => mem_image_of_mem _ hw, fun ⟨w', hw', e⟩ => Subtype.val_injective e ▸ hw'⟩
      · by_cases hz : z ∈ ι '' C'
        · obtain ⟨w, -, rfl⟩ := hz
          exact .inl ⟨w, rfl⟩
        · exact .inr hz
    obtain ⟨c, hc⟩ := hbij.2 b
    have hcC : ∀ w (hw : w ∈ C'), ∃ u : Relative.Homology ℤ ({w}ᶜ : Set (U x)) d,
        restrictClass (B := {w}ᶜ) (compl_subset_compl.mpr (singleton_subset_iff.mpr hw)) c = u ∧
          pointMap ι Subtype.val_injective w rfl u = o w.1 := by
      intro w hw
      refine ⟨_, rfl, ?_⟩
      have hwi : w.1 ∈ ι '' C' := ⟨w, hw, rfl⟩
      rw [← hb w.1 hwi, ← hc]
      have h1 : MapsTo ι {w}ᶜ {w.1}ᶜ := fun z hz h => hz (Subtype.val_injective h)
      have h2 : C'ᶜ ⊆ ({w}ᶜ : Set (U x)) := compl_subset_compl.mpr (singleton_subset_iff.mpr hw)
      have h3 : (ι '' C')ᶜ ⊆ ({w.1}ᶜ : Set N) :=
        compl_subset_compl.mpr (singleton_subset_iff.mpr hwi)
      exact (mapClass_comp (ContinuousMap.id _) ι (fun _ hz => h2 hz) h1 c).trans
        ((mapClass_congr (by rfl) _ (fun _ hz => h3 (hm hz)) c).trans
          (mapClass_comp ι (ContinuousMap.id _) hm (fun _ hz => h3 hz) c).symm)
    obtain ⟨b', hb'⟩ := exists_compact_class (fW (U x)) (hUf x)
      (fun w => restrictClass (A := ({w}ᶜ : Set (U x))) (B := {w}ᶜ) subset_rfl
        ((pointMap_bijective (d := d) ι (hUo x).isOpenEmbedding_subtypeVal w rfl).2
          (o w.1)).choose) C' c (fun w hw => by
      obtain ⟨u, hu, hu'⟩ := hcC w hw
      have h1 := ((pointMap_bijective (d := d) ι (hUo x).isOpenEmbedding_subtypeVal w rfl).2
        (o w.1)).choose_spec
      have h2 := (pointMap_bijective (d := d) ι (hUo x).isOpenEmbedding_subtypeVal w rfl).1
        (hu'.trans h1.symm)
      rw [hu, h2]
      exact (mapClass_id (fun _ h => h) _).symm)
    rw [← himage]
    refine ⟨b', fun z hz => ?_⟩
    obtain ⟨w, hw, rfl⟩ := hz
    refine (hb' w hw).trans ?_
    have h1 := ((pointMap_bijective (d := d) ι (hUo x).isOpenEmbedding_subtypeVal w rfl).2
      (o w.1)).choose_spec
    have h2 := hσ (U x) (hUo x) (hUf x) w.1 w.2 _ h1
    change _ = o₀ (f w.1)
    rw [ho₀x, ← h2]
    exact congrArg _ (mapClass_id (fun _ h => h) _)
  have hcls : ∀ (K : Set M) (hK : IsCompact K),
      ∃ z : Chains ℤ M d, ∃ hz : (supportedComplex ℤ Kᶜ).projection.f d z ∈
          (Relative.complex ℤ Kᶜ).cycles d, ∀ y (hy : y ∈ K),
        restrictClass (B := {y}ᶜ) (compl_subset_compl.mpr (singleton_subset_iff.mpr hy))
          ((Relative.complex ℤ Kᶜ).cycleClass _ hz) = o₀ y := by
    intro K hK
    obtain ⟨b, hb, -⟩ := existsUnique_chainClass_of_compatible d o₀ hcompat K hK
    obtain ⟨q, hq, hqb⟩ := (Relative.complex ℤ Kᶜ).exists_representative d b
    obtain ⟨z, hz⟩ := (Chains.supportedComplex ℤ Kᶜ).shortExact.surjective d q
    subst hz
    exact ⟨z, hq, fun y hy => by rw [hqb]; exact hb y hy⟩
  choose z hz hres using hcls
  have huniq : ∀ (K : Set M) (hK : IsCompact K) (b b' : Relative.Homology ℤ Kᶜ d),
      (∀ y (hy : y ∈ K), restrictClass (B := {y}ᶜ)
        (compl_subset_compl.mpr (singleton_subset_iff.mpr hy)) b = o₀ y) →
      (∀ y (hy : y ∈ K), restrictClass (B := {y}ᶜ)
        (compl_subset_compl.mpr (singleton_subset_iff.mpr hy)) b' = o₀ y) → b = b' := by
    intro K hK b b' h h'
    obtain ⟨c, -, hc⟩ := existsUnique_chainClass_of_compatible d o₀ hcompat K hK
    exact (hc b h).trans (hc b' h').symm
  have hpt' : ∀ (K : Set M) (hK : IsCompact K) (y : M) (hy : y ∈ K),
      ∃ hc : (supportedComplex ℤ ({y}ᶜ : Set M)).projection.f d (z K hK) ∈
          (Relative.complex ℤ ({y}ᶜ : Set M)).cycles d,
        (Relative.complex ℤ ({y}ᶜ : Set M)).cycleClass _ hc = o₀ y := by
    intro K hK y hy
    have hsub : (Kᶜ : Set M) ⊆ ({y}ᶜ : Set M) :=
      compl_subset_compl.mpr (singleton_subset_iff.mpr hy)
    obtain ⟨hcyc, h⟩ := relCycle_restrict (d := d) hsub (z K hK) (hz K hK)
    exact ⟨hcyc, h.trans (hres K hK y hy)⟩
  refine ⟨⟨z, hz, fun K L hK hL hKL => ?_, fun K hK y hy => ?_⟩,
    fun x W hW hWf hx b hb K hK hy => ?_⟩
  · have hsub : (Lᶜ : Set M) ⊆ (Kᶜ : Set M) := compl_subset_compl.mpr hKL
    obtain ⟨hcyc, _⟩ := relCycle_restrict (d := d) hsub (z L hL) (hz L hL)
    have h1 : (Relative.complex ℤ Kᶜ).cycleClass _ hcyc =
        (Relative.complex ℤ Kᶜ).cycleClass _ (hz K hK) := by
      refine huniq K hK _ _ (fun y hy => ?_) (hres K hK)
      obtain ⟨hc, h⟩ := hpt' L hL y (hKL hy)
      rw [← h]
      obtain ⟨hc', h'⟩ := relCycle_restrict (d := d) (compl_subset_compl.mpr
        (singleton_subset_iff.mpr hy)) (z L hL) hcyc
      exact h'.symm
    have h2 := ((Relative.complex ℤ Kᶜ).cycleClass_eq_iff _ _).mp h1
    have h3 : (supportedComplex ℤ Kᶜ).projection.f d (z L hL - z K hK) ∈
        (Relative.complex ℤ Kᶜ).boundaries d :=
      (map_sub ((supportedComplex ℤ Kᶜ).projection.f d) (z L hL) (z K hK)).symm ▸ h2
    obtain ⟨w, hw⟩ := (Subcomplex.projection_mem_boundaries _).mp h3
    have e : z L hL - z K hK = boundary ℤ d w + (z L hL - z K hK - boundary ℤ d w) := by abel
    rw [e]
    exact add_mem (Submodule.mem_sup_left ⟨w, rfl⟩) (Submodule.mem_sup_right hw)
  · obtain ⟨hc, h⟩ := hpt' K hK y hy
    obtain ⟨e, he⟩ := hgen y
    exact ⟨hc, e, (congrArg e h).trans he⟩
  · obtain ⟨hc, h⟩ := hpt' K hK (f x) hy
    exact ⟨hc, h.trans ((ho₀x x).trans (hσ W hW hWf x hx b hb).symm)⟩

end Quotient

end Novikov.LefschetzDuality
