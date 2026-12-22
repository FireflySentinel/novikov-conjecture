module

public import Novikov.TopologicalBordism.Positive
public import Novikov.TopologicalBordism.Filling
public import Novikov.CollarSign
public import Novikov.TopologicalBordism.PointClass
public import OAI.GeometricTopology.InvarianceOfDomain.Embeddings

@[expose] public section

noncomputable section

open Set Topology Filter CategoryTheory
open OAI.Topology.SingularHomology OAI.AlgebraicGeometry.CycleClass.Geometric

namespace Novikov

theorem exists_pullback_orientation {d : ℕ} {M N : Type} [TopologicalSpace M]
    [TopologicalSpace N] [T2Space N] [LocallyCompactSpace M] (j : C(M, N))
    (hj : IsOpenEmbedding j) (o : ∀ y : N, Relative.Homology ℤ ({y}ᶜ : Set N) d)
    (ho : CompatibleLocalClasses d o)
    (hg : ∀ y, ∃ e : Relative.Homology ℤ ({y}ᶜ : Set N) d ≃ₗ[ℤ] ℤ, e (o y) = 1) :
    ∃ o' : ∀ x : M, Relative.Homology ℤ ({x}ᶜ : Set M) d,
      CompatibleLocalClasses d o' ∧
      (∀ x, ∃ e : Relative.Homology ℤ ({x}ᶜ : Set M) d ≃ₗ[ℤ] ℤ, e (o' x) = 1) ∧
      ∀ x, (Relative.inducedMap ℤ ({x}ᶜ : Set M) ({j x}ᶜ : Set N) j
        (fun _ hy e => hy (hj.injective e))).homologyMap d (o' x) = o (j x) := by
  have hq (C : Set M) (hC : IsClosed (j '' C)) :
      (Relative.inducedMap ℤ Cᶜ (j '' C)ᶜ j (fun y hy (h : j y ∈ j '' C) =>
        hy ((hj.injective.mem_set_image).mp h))).QuasiIso := by
    refine relativeExcision_of_preimage j ?_ _ hC.isOpen_compl hj ?_
    · ext y
      exact not_congr (hj.injective.mem_set_image).symm
    · refine eq_univ_of_forall fun z => ?_
      by_cases h : z ∈ j '' C
      · obtain ⟨y, -, rfl⟩ := h
        exact Or.inl (mem_range_self y)
      · exact Or.inr h
  have hpt (x : M) : (Relative.inducedMap ℤ ({x}ᶜ : Set M) ({j x}ᶜ : Set N) j
      (fun _ hy e => hy (hj.injective e))).QuasiIso := by
    refine relativeExcision_of_preimage j ?_ _ isOpen_compl_singleton hj ?_
    · ext y
      exact not_congr hj.injective.eq_iff.symm
    · refine eq_univ_of_forall fun z => ?_
      by_cases h : z = j x
      · exact Or.inl ⟨x, h.symm⟩
      · exact Or.inr h
  let σ (x : M) := (Relative.inducedMap ℤ ({x}ᶜ : Set M) ({j x}ᶜ : Set N) j
    (fun _ hy e => hy (hj.injective e))).homologyEquiv (hpt x) d
  let o' : ∀ x : M, Relative.Homology ℤ ({x}ᶜ : Set M) d := fun x => (σ x).symm (o (j x))
  have hjo (x : M) : (Relative.inducedMap ℤ ({x}ᶜ : Set M) ({j x}ᶜ : Set N) j
      (fun _ hy e => hy (hj.injective e))).homologyMap d (o' x) = o (j x) :=
    (σ x).apply_symm_apply _
  refine ⟨o', fun x => ?_, fun x => ?_, hjo⟩
  · obtain ⟨V, hV, hVo⟩ := ho (j x)
    obtain ⟨K, hK, hKs, hKc⟩ := local_compact_nhds (j.continuous.continuousAt.preimage_mem_nhds hV)
    refine ⟨K, hK, fun C hCK hC => ?_⟩
    have hjC : IsCompact (j '' C) := hC.image j.continuous
    obtain ⟨b, hb⟩ := hVo (j '' C) (by
      rintro _ ⟨y, hy, rfl⟩
      exact hKs (hCK hy)) hjC
    let τ := (Relative.inducedMap ℤ Cᶜ (j '' C)ᶜ j (fun y hy (h : j y ∈ j '' C) =>
      hy ((hj.injective.mem_set_image).mp h))).homologyEquiv (hq C hjC.isClosed) d
    refine ⟨τ.symm b, fun y hy => ?_⟩
    apply (σ y).injective
    change (Relative.inducedMap ℤ ({y}ᶜ : Set M) ({j y}ᶜ : Set N) j _).homologyMap d
      ((Relative.inducedMap ℤ Cᶜ ({y}ᶜ : Set M) (ContinuousMap.id M) _).homologyMap d
        (τ.symm b)) = (Relative.inducedMap ℤ ({y}ᶜ : Set M) ({j y}ᶜ : Set N) j _).homologyMap d
          (o' y)
    rw [hjo, ← hb (j y) (mem_image_of_mem _ hy)]
    have h1 := relativeInducedMap_comp (ContinuousMap.id M) j
      (show MapsTo (ContinuousMap.id M) Cᶜ ({y}ᶜ : Set M) from
        fun z hz (e : z = y) => hz (e ▸ hy))
      (show MapsTo j ({y}ᶜ : Set M) ({j y}ᶜ : Set N) from
        fun _ hz e => hz (hj.injective e)) d (τ.symm b)
    have h2 := relativeInducedMap_comp j (ContinuousMap.id N)
      (show MapsTo j Cᶜ (j '' C)ᶜ from fun z hz (h : j z ∈ j '' C) =>
        hz ((hj.injective.mem_set_image).mp h))
      (show MapsTo (ContinuousMap.id N) (j '' C)ᶜ ({j y}ᶜ : Set N) from
        fun z hz (e : z = j y) => hz (e ▸ mem_image_of_mem _ hy)) d (τ.symm b)
    refine h1.trans (Eq.trans ?_ (h2.symm.trans ?_))
    · rfl
    · exact congrArg _ (τ.apply_symm_apply b)
  · obtain ⟨e, he⟩ := hg (j x)
    refine ⟨(σ x).trans e, ?_⟩
    change e (σ x ((σ x).symm (o (j x)))) = 1
    rw [(σ x).apply_symm_apply]
    exact he

theorem compatibleLocalClasses_smul {d : ℕ} {M : Type} [TopologicalSpace M]
    {o : ∀ x : M, Relative.Homology ℤ ({x}ᶜ : Set M) d} (ho : CompatibleLocalClasses d o)
    (s : ℤ) : CompatibleLocalClasses d fun x => s • o x := by
  intro x
  obtain ⟨V, hV, h⟩ := ho x
  refine ⟨V, hV, fun C hC hCc => ?_⟩
  obtain ⟨b, hb⟩ := h C hC hCc
  refine ⟨s • b, fun y hy => ?_⟩
  rw [map_zsmul, hb y hy]

theorem exists_fundamentalCycle_of_compatible {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (Fin d → ℝ) M]
    (o : ∀ x : M, Relative.Homology ℤ ({x}ᶜ : Set M) d) (ho : CompatibleLocalClasses d o) :
    ∃ (c : Chains ℤ M d) (hc : c ∈ (singularComplex ℤ M).cycles d),
      ∀ x, pointClass d c hc x = o x := by
  obtain ⟨b, hb, -⟩ := existsUnique_chainClass_of_compatible d o ho univ isCompact_univ
  have he : (univ : Set M)ᶜ = ∅ := compl_univ
  obtain ⟨z, hz, hzb⟩ := exists_relative_chain _ d b
  have hcyc : z ∈ (singularComplex ℤ M).cycles d := by
    cases d with
    | zero => exact Complex.mem_cycles_zero _ _
    | succ j =>
      have h := (Chains.supportedComplex ℤ (univ : Set M)ᶜ).projection_mem_cycles.mp hz
      change Chains.boundary ℤ j z = 0
      have h0 : Chains.simplicesIn (univ : Set M)ᶜ j = ∅ :=
        eq_empty_of_forall_notMem fun f hf =>
          hf (vertex (0 : Fin (j + 1))) (mem_univ _)
      change Chains.boundary ℤ j z ∈ Finsupp.supported ℤ ℤ
        (Chains.simplicesIn (univ : Set M)ᶜ j) at h
      rw [h0, Finsupp.supported_empty] at h
      exact (Submodule.mem_bot ℤ).mp h
  refine ⟨z, hcyc, fun x => ?_⟩
  rw [← hb x (mem_univ x), ← hzb]
  refine (ChainMap.homologyMap_cycleClass _ _).trans (Eq.trans ?_
    (ChainMap.homologyMap_cycleClass _ _).symm)
  refine congrArg ((Relative.complex ℤ ({x}ᶜ : Set M)).quotientMap d) (Subtype.ext ?_)
  change (Chains.supportedComplex ℤ ({x}ᶜ : Set M)).projection.f d z =
    (Chains.supportedComplex ℤ ({x}ᶜ : Set M)).projection.f d
      (Chains.push ℤ (ContinuousMap.id M) d z)
  exact congrArg _ (push_id ℤ d z).symm

def cylinderCoordinates (d k : ℕ) : (Fin (d + k) → ℝ) × ℝ ≃ₜ (Fin (d + 1 + k) → ℝ) where
  toFun p i := if h : i.val = 0 then p.2 else p.1 ⟨i.val - 1, by omega⟩
  invFun y := (fun j => y ⟨j.val + 1, by omega⟩, y ⟨0, by omega⟩)
  left_inv p := by
    refine Prod.ext (funext fun j => ?_) ?_
    · simp
    · simp
  right_inv y := by
    refine funext fun i => ?_
    by_cases h : i.val = 0
    · exact (dite_eq_left h).trans (congrArg y (Fin.ext h.symm))
    · refine (dite_eq_right h).trans (congrArg y (Fin.ext ?_))
      exact Nat.sub_add_cancel (Nat.pos_of_ne_zero h)
  continuous_toFun := by
    refine continuous_pi fun i => ?_
    split_ifs
    exacts [continuous_snd, (continuous_apply _).comp continuous_fst]
  continuous_invFun :=
    (continuous_pi fun j => continuous_apply _).prodMk (continuous_apply _)

def collarHeight (s : ℝ) : ℝ := (1 / 8) * (Real.exp s / (Real.exp s + 4))

theorem continuous_collarHeight : Continuous collarHeight :=
  continuous_const.mul (Real.continuous_exp.div (Real.continuous_exp.add continuous_const)
    fun s => (add_pos (Real.exp_pos s) four_pos).ne')

theorem strictMono_collarHeight : StrictMono collarHeight := by
  intro a b h
  have ha := add_pos (Real.exp_pos a) (four_pos (α := ℝ))
  have hb := add_pos (Real.exp_pos b) (four_pos (α := ℝ))
  have he := Real.exp_lt_exp.mpr h
  refine mul_lt_mul_of_pos_left ?_ (by norm_num)
  rw [div_lt_div_iff₀ ha hb]
  nlinarith

theorem collarHeight_pos (s : ℝ) : 0 < collarHeight s :=
  mul_pos (by norm_num) (div_pos (Real.exp_pos s) (add_pos (Real.exp_pos s) four_pos))

theorem collarHeight_lt (s : ℝ) : collarHeight s < 1 / 8 := by
  have h : Real.exp s / (Real.exp s + 4) < 1 := by
    rw [div_lt_one (add_pos (Real.exp_pos s) four_pos)]
    linarith
  unfold collarHeight
  linarith

theorem isOpenEmbedding_collarHeight : IsOpenEmbedding collarHeight :=
  .of_continuous_injective_isOpenMap continuous_collarHeight
    strictMono_collarHeight.injective fun U hU => by
      have h := OAI.GeometricTopology.InvarianceOfDomain.open_eqdim rfl
        continuous_collarHeight.continuousOn strictMono_collarHeight.injective.injOn hU
      exact h

def halfHeight (s : NNReal) : ℝ := s / (8 * (1 + s))

theorem continuous_halfHeight : Continuous halfHeight :=
  NNReal.continuous_coe.div (continuous_const.mul (continuous_const.add NNReal.continuous_coe))
    fun s => by positivity

theorem halfHeight_nonneg (s : NNReal) : 0 ≤ halfHeight s := by
  unfold halfHeight
  positivity

theorem halfHeight_lt (s : NNReal) : halfHeight s < 1 / 8 := by
  unfold halfHeight
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  have := s.2
  linarith

theorem strictMono_halfHeight : StrictMono halfHeight := by
  intro a b h
  have h' : (a : ℝ) < b := h
  have ha := a.2
  have hb := b.2
  unfold halfHeight
  rw [div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

theorem halfHeight_zero : halfHeight 0 = 0 := by
  unfold halfHeight
  rw [NNReal.coe_zero, zero_div]

theorem halfHeight_quarter : halfHeight (Real.toNNReal (0 + 1 / 4)) = collarHeight 0 := by
  unfold halfHeight collarHeight
  rw [Real.coe_toNNReal _ (by norm_num), Real.exp_zero]
  norm_num

def halfHeightInverse (t : ℝ) : NNReal := Real.toNNReal (8 * t / (1 - 8 * t))

theorem halfHeightInverse_halfHeight (s : NNReal) : halfHeightInverse (halfHeight s) = s := by
  have hs := s.2
  have h1 : (0 : ℝ) < 1 + s := by positivity
  have e : 8 * halfHeight s / (1 - 8 * halfHeight s) = s := by
    unfold halfHeight
    field_simp
    ring
  unfold halfHeightInverse
  rw [e, Real.toNNReal_coe]

theorem halfHeight_halfHeightInverse {t : ℝ} (h0 : 0 ≤ t) (h1 : t < 1 / 8) :
    halfHeight (halfHeightInverse t) = t := by
  have hd : (0 : ℝ) < 1 - 8 * t := by linarith
  unfold halfHeight halfHeightInverse
  rw [Real.coe_toNNReal _ (div_nonneg (by linarith) hd.le)]
  field_simp
  ring

theorem germDegree_cylinder {n N : ℕ} (hN : N = 1 + n) (h : (Fin n → ℝ) → (Fin n → ℝ))
    (hh : IsEmbeddingGerm h) (θ : C(ℝ, ℝ)) (hθ : StrictMono θ)
    (f : (Fin N → ℝ) → (Fin N → ℝ))
    (hf0 : ∀ z, f z ⟨0, by omega⟩ = θ (z ⟨0, by omega⟩) - θ 0)
    (hfs : ∀ z (j : Fin n), f z ⟨j.val + 1, by omega⟩ =
      h (fun i => z ⟨i.val + 1, by omega⟩) j) :
    germDegree f = germDegree h := by
  subst hN
  obtain ⟨r, hr⟩ := hh.isPunctureGerm
  let ρ := ballRetraction n r hr.pos
  let τ : C(Fin 1 → ℝ, Fin 1 → ℝ) :=
    ⟨fun v _ => θ (v 0) - θ 0, continuous_pi fun _ =>
      (θ.continuous.comp (continuous_apply 0)).sub continuous_const⟩
  let g : C((Fin 1 → ℝ) × (Fin n → ℝ), Fin n → ℝ) :=
    (germMap hr).comp ContinuousMap.snd
  have hτ : PunctureMap τ := by
    intro v hv e
    have h0 : θ (v 0) = θ 0 := sub_eq_zero.mp (congrFun (e : τ v = 0) 0)
    refine hv (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    exact hθ.injective h0
  have hg : PunctureMap (fiberSlice g 0) := punctureMap_germMap hr
  have hτd : localDegree τ hτ = 1 := by
    rw [← localDegree_id 1]
    refine (localDegree_eq_of_homotopy (punctureMap_id 1) hτ
      { toFun := fun p => (1 - (p.1 : ℝ)) • p.2 + (p.1 : ℝ) • τ p.2
        continuous_toFun := by
          have h1 : Continuous fun p : unitInterval × (Fin 1 → ℝ) => τ p.2 :=
            τ.continuous.comp continuous_snd
          fun_prop
        map_zero_left := fun v => by simp
        map_one_left := fun v => by simp } fun t v hv e => ?_).symm
    have h0 : (1 - (t : ℝ)) * v 0 + (t : ℝ) * (θ (v 0) - θ 0) = 0 := congrFun e 0
    refine hv (funext fun i => ?_)
    rw [Subsingleton.elim i 0]
    have ht0 : (0 : ℝ) ≤ t := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    change v 0 = 0
    rcases lt_trichotomy (v 0) 0 with hv0 | hv0 | hv0
    · have h2 : θ (v 0) - θ 0 < 0 := sub_neg.mpr (hθ hv0)
      rcases ht0.lt_or_eq with ht | ht
      · have := mul_neg_of_pos_of_neg ht h2
        have := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht1) hv0.le
        linarith
      · rw [← ht] at h0
        linarith
    · exact hv0
    · have h2 : 0 < θ (v 0) - θ 0 := sub_pos.mpr (hθ hv0)
      rcases ht0.lt_or_eq with ht | ht
      · have := mul_pos ht h2
        have := mul_nonneg (sub_nonneg.mpr ht1) hv0.le
        linarith
      · rw [← ht] at h0
        linarith
  have hb := punctureMap_blockMap hτ hg
  have hev : f =ᶠ[𝓝 0] blockMap τ g := by
    have hc : Tendsto (fun z : Fin (1 + n) → ℝ => fun i : Fin n => z (Fin.natAdd 1 i)) (𝓝 0)
        (𝓝 0) := (continuous_pi fun i => continuous_apply (Fin.natAdd 1 i)).tendsto' 0 0 rfl
    filter_upwards [hc.eventually (germMap_eventuallyEq hr)] with z hz
    refine funext fun i => ?_
    induction i using Fin.addCases with
    | left i =>
      rw [Subsingleton.elim i 0]
      exact (hf0 z).trans (Fin.append_left (τ fun i => z (Fin.castAdd n i))
        (g (fun i => z (Fin.castAdd n i), fun j => z (Fin.natAdd 1 j))) 0).symm
    | right j =>
      refine Eq.trans ?_ (Fin.append_right (τ fun i => z (Fin.castAdd n i))
        (g (fun i => z (Fin.castAdd n i), fun j => z (Fin.natAdd 1 j))) j).symm
      have e1 : Fin.natAdd 1 j = (⟨j.val + 1, by omega⟩ : Fin (1 + n)) :=
        Fin.ext (Nat.add_comm _ _)
      have e2 : (fun i : Fin n => z (⟨i.val + 1, by omega⟩ : Fin (1 + n))) =
          fun i => z (Fin.natAdd 1 i) :=
        funext fun i => congrArg z (Fin.ext (Nat.add_comm _ _))
      rw [e1, hfs, e2]
      exact congrFun hz j
  have hbg : IsPunctureGerm (blockMap τ g) :=
    ⟨1, one_pos, (blockMap τ g).continuous.continuousOn, fun z _ =>
      ⟨fun hz => by_contra fun c => hb c hz, fun hz => by
        subst hz
        refine (append_eq_zero_iff _ _).mpr ⟨funext fun _ => sub_self _, ?_⟩
        change germMap hr 0 = 0
        rw [germMap_apply_of_le hr (by rw [norm_zero]; exact hr.pos.le)]
        exact hh.zero⟩⟩
  rw [germDegree_congr (hbg.congr hev.symm) hev,
    germDegree_eq_localDegree (blockMap τ g) hb (.of_forall fun _ => rfl) hbg,
    localDegree_blockMap τ g hτ hg, hτd, one_mul, germDegree_eq_localDegree_germMap hr]
  rfl

@[instance_reducible]
def chartedSpaceOfSumHomeomorph {H M N : Type*} [TopologicalSpace H] [TopologicalSpace M]
    [TopologicalSpace N] [ChartedSpace H M] [ChartedSpace H N] {A : Type*} [TopologicalSpace A]
    (β : M ⊕ N ≃ₜ A) : ChartedSpace H A := by
  have h (a : A) : ∃ e : OpenPartialHomeomorph A H, a ∈ e.source := by
    obtain ⟨x, rfl⟩ := β.surjective a
    rcases x with x | x
    · have : Nonempty M := ⟨x⟩
      have hi : IsOpenEmbedding (fun y : M => β (.inl y)) :=
        β.isOpenEmbedding.comp IsOpenEmbedding.inl
      refine ⟨(hi.toOpenPartialHomeomorph _).symm.trans (chartAt H x), ?_, ?_⟩
      · exact ⟨x, mem_univ _, rfl⟩
      · change (hi.toOpenPartialHomeomorph _).symm (β (.inl x)) ∈ (chartAt H x).source
        rw [hi.toOpenPartialHomeomorph_left_inv]
        exact mem_chart_source _ _
    · have : Nonempty N := ⟨x⟩
      have hi : IsOpenEmbedding (fun y : N => β (.inr y)) :=
        β.isOpenEmbedding.comp IsOpenEmbedding.inr
      refine ⟨(hi.toOpenPartialHomeomorph _).symm.trans (chartAt H x), ?_, ?_⟩
      · exact ⟨x, mem_univ _, rfl⟩
      · change (hi.toOpenPartialHomeomorph _).symm (β (.inr x)) ∈ (chartAt H x).source
        rw [hi.toOpenPartialHomeomorph_left_inv]
        exact mem_chart_source _ _
  choose e he using h
  exact ⟨range e, e, he, fun a => mem_range_self a⟩

section Cylinder

open MicrobundleThomSpace

variable {d k : ℕ} {X : Type} [TopologicalSpace X]

theorem cylinderCoordinates_apply_zero (x : Fin (d + k) → ℝ) (t : ℝ) (h : 0 < d + 1 + k) :
    cylinderCoordinates d k (x, t) ⟨0, h⟩ = t := by
  simp [cylinderCoordinates]

theorem cylinderCoordinates_apply_succ (x : Fin (d + k) → ℝ) (t : ℝ) (j : Fin (d + k))
    (h : j.val + 1 < d + 1 + k) : cylinderCoordinates d k (x, t) ⟨j.val + 1, h⟩ = x j := by
  simp [cylinderCoordinates]

def tailCoordinates (m : ℕ) : C(Fin (m + 1) → ℝ, Fin m → ℝ) :=
  ⟨fun y i => y i.succ, continuous_pi fun i => continuous_apply i.succ⟩

theorem isOpenEmbedding_tail_height (m : ℕ) {θ : ℝ → ℝ} (hθ : IsOpenEmbedding θ) :
    IsOpenEmbedding fun y : Fin (m + 1) → ℝ => (tailCoordinates m y, θ (y 0)) := by
  let e : (Fin (m + 1) → ℝ) ≃ₜ (Fin m → ℝ) × ℝ :=
    { toFun := fun y => (tailCoordinates m y, y 0)
      invFun := fun p => Fin.cons p.2 p.1
      left_inv := fun y => Fin.cons_self_tail y
      right_inv := fun p => by
        refine Prod.ext (funext fun i => ?_) ?_
        · exact Fin.cons_succ (α := fun _ => ℝ) p.2 p.1 i
        · exact Fin.cons_zero (α := fun _ => ℝ) p.2 p.1
      continuous_toFun := (tailCoordinates m).continuous.prodMk (continuous_apply 0)
      continuous_invFun := by
        refine continuous_pi fun i => ?_
        induction i using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero]
          exact continuous_snd
        | succ j =>
          simp only [Fin.cons_succ]
          exact (continuous_apply j).comp continuous_fst }
  exact (IsOpenEmbedding.id.prodMap hθ).comp e.isOpenEmbedding

variable (G : C(Fin (d + 1 + k) → ℝ, MicrobundleThomSpace (orientedThomBundle k X)))
  (g : C(Fin (d + k) → ℝ, MicrobundleThomSpace (orientedThomBundle k X)))
  {ν₀ : NormalMicrobundle (g ⁻¹' zeroSection (orientedThomBundle k X)) k}

theorem mem_range_base_of_mem_frame
    {p : ProductFrame (Subtype.val : g ⁻¹' zeroSection (orientedThomBundle k X) → Fin (d + k) → ℝ)}
    (hp : FiberedFrame ν₀ p) (v : Fin d → ℝ) (w : Fin k → ℝ)
    (h : g (p.total (v, w)) ∈ zeroSection (orientedThomBundle k X)) : w = 0 := by
  obtain ⟨hm, hπ⟩ := hp (v, w)
  let y : g ⁻¹' zeroSection (orientedThomBundle k X) := ⟨p.total (v, w), h⟩
  have e : ν₀.bundle.sectionMap y = ⟨p.total (v, w), hm⟩ := Subtype.ext (ν₀.section_eq y)
  have h1 : y = p.base v := by
    rw [← hπ, ← e, ν₀.bundle.projection_section]
  have h2 : p.total (v, w) = p.total (v, 0) :=
    (congrArg Subtype.val h1).trans (p.total_zero v).symm
  exact congrArg Prod.snd (p.isOpenEmbedding_total.injective h2)

theorem exists_liftedFrame
    (p : ProductFrame (Subtype.val : g ⁻¹' zeroSection (orientedThomBundle k X) → Fin (d + k) → ℝ))
    (hp : FiberedFrame ν₀ p) (θ : C(ℝ, ℝ)) (hθ : IsOpenEmbedding θ)
    (hG : ∀ x (s : ℝ), G (cylinderCoordinates d k (x, θ s)) = g x) :
    ∃ q : ProductFrame (Subtype.val : G ⁻¹' zeroSection (orientedThomBundle k X) →
        Fin (d + 1 + k) → ℝ),
      (∀ y, (q.base y).val =
        cylinderCoordinates d k ((p.base (tailCoordinates d y)).val, θ (y 0))) ∧
      ∀ y w, q.total (y, w) =
        cylinderCoordinates d k (p.total (tailCoordinates d y, w), θ (y 0)) := by
  have hmem (y : Fin (d + 1) → ℝ) :
      cylinderCoordinates d k ((p.base (tailCoordinates d y)).val, θ (y 0)) ∈
        G ⁻¹' zeroSection (orientedThomBundle k X) := by
    rw [mem_preimage, hG]
    exact (p.base (tailCoordinates d y)).property
  let b : (Fin (d + 1) → ℝ) → G ⁻¹' zeroSection (orientedThomBundle k X) :=
    fun y => ⟨_, hmem y⟩
  let t : (Fin (d + 1) → ℝ) × (Fin k → ℝ) → Fin (d + 1 + k) → ℝ :=
    fun z => cylinderCoordinates d k (p.total (tailCoordinates d z.1, z.2), θ (z.1 0))
  have ht : IsOpenEmbedding t := by
    let a : (Fin (d + 1) → ℝ) × (Fin k → ℝ) → ((Fin d → ℝ) × (Fin k → ℝ)) × ℝ :=
      fun z => ((tailCoordinates d z.1, z.2), θ (z.1 0))
    have ha : IsOpenEmbedding a := by
      let r : ((Fin d → ℝ) × ℝ) × (Fin k → ℝ) ≃ₜ ((Fin d → ℝ) × (Fin k → ℝ)) × ℝ :=
        { toFun := fun w => ((w.1.1, w.2), w.1.2)
          invFun := fun w => ((w.1.1, w.2), w.1.2)
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          continuous_toFun := by fun_prop
          continuous_invFun := by fun_prop }
      exact r.isOpenEmbedding.comp
        ((isOpenEmbedding_tail_height d hθ).prodMap IsOpenEmbedding.id)
    exact (cylinderCoordinates d k).isOpenEmbedding.comp
      ((p.isOpenEmbedding_total.prodMap IsOpenEmbedding.id).comp ha)
  have h0 (y : Fin (d + 1) → ℝ) : t (y, 0) = (b y).val := by
    change cylinderCoordinates d k (p.total (tailCoordinates d y, 0), θ (y 0)) = _
    rw [p.total_zero]
  have hzero : Continuous (fun y : Fin (d + 1) → ℝ => (y, (0 : Fin k → ℝ))) :=
    continuous_id.prodMk continuous_const
  have hbc : Continuous b := by
    refine Continuous.subtype_mk ?_ _
    exact (ht.continuous.comp hzero).congr h0
  have hbi : Function.Injective b := by
    intro y y' e
    have e' : t (y, 0) = t (y', 0) := by rw [h0, h0, e]
    exact congrArg Prod.fst (ht.injective e')
  have hbo : IsOpenMap b := by
    intro U hU
    have e : b '' U = Subtype.val ⁻¹' (t '' (U ×ˢ univ)) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨(y, 0), ⟨hy, mem_univ _⟩, h0 y⟩
      · rintro ⟨⟨y, w⟩, ⟨hy, -⟩, hz⟩
        have hzZ : G (t (y, w)) ∈ zeroSection (orientedThomBundle k X) := by
          rw [hz]
          exact z.property
        have hw : w = 0 := by
          refine mem_range_base_of_mem_frame g hp (tailCoordinates d y) w ?_
          rw [← hG _ (y 0)]
          exact hzZ
        subst hw
        exact ⟨y, hy, Subtype.ext ((h0 y).symm.trans hz)⟩
    rw [e]
    exact (ht.isOpenMap _ (hU.prod isOpen_univ)).preimage continuous_subtype_val
  exact ⟨⟨b, .of_continuous_injective_isOpenMap hbc hbi hbo, t, ht, h0⟩, fun _ => rfl,
    fun _ _ => rfl⟩

def reflectFirst (d : ℕ) : C(Fin (d + 1) → ℝ, Fin (d + 1) → ℝ) :=
  ⟨fun y => Fin.cons (-(y 0)) (Fin.tail y),
    (continuous_apply 0).neg.finCons (continuous_pi fun i => continuous_apply i.succ)⟩

theorem punctureMap_reflectFirst (d : ℕ) : PunctureMap (reflectFirst d) := by
  intro y hy e
  have e' : (Fin.cons (-(y 0)) (Fin.tail y) : Fin (d + 1) → ℝ) = 0 := e
  refine hy (funext fun i => ?_)
  induction i using Fin.cases with
  | zero => exact neg_eq_zero.mp (congrFun e' 0)
  | succ j => exact congrFun e' j.succ

theorem localDegree_reflectFirst (d : ℕ) :
    localDegree (reflectFirst d) (punctureMap_reflectFirst d) = -1 := by
  let τ : C(Fin 1 → ℝ, Fin 1 → ℝ) :=
    ⟨reflectionEquiv 0, (reflectionEquiv 0).continuous⟩
  let g : C((Fin 1 → ℝ) × (Fin d → ℝ), Fin d → ℝ) := ContinuousMap.snd
  have hτ : PunctureMap τ := mapsTo_punctured (reflectionEquiv 0)
  have hg : PunctureMap (fiberSlice g 0) := punctureMap_id d
  have hn (v : Fin 1 → ℝ) : τ v 0 = -(v 0) := rfl
  have h : localDegree (reflectFirst d) (punctureMap_reflectFirst d) =
      localDegree (blockMap τ g) (punctureMap_blockMap hτ hg) := by
    refine localDegree_reindex (finCongr (Nat.add_comm d 1)) _ _ _ _ fun v i => ?_
    set w : Fin (1 + d) → ℝ := fun j => v ((finCongr (Nat.add_comm d 1)).symm j) with hw
    have hl := Fin.append_left (τ fun i => w (Fin.castAdd d i))
      (g (fun i => w (Fin.castAdd d i), fun j => w (Fin.natAdd 1 j))) (0 : Fin 1)
    have hr (j : Fin d) := Fin.append_right (τ fun i => w (Fin.castAdd d i))
      (g (fun i => w (Fin.castAdd d i), fun j => w (Fin.natAdd 1 j))) j
    induction i using Fin.cases with
    | zero =>
      refine Eq.trans ?_ hl.symm
      change -(v 0) = -(w (Fin.castAdd d 0))
      exact congrArg (fun a => -(v a)) (Fin.ext rfl)
    | succ j =>
      have e : finCongr (Nat.add_comm d 1) j.succ = Fin.natAdd 1 j :=
        Fin.ext (show j.val + 1 = 1 + j.val from Nat.add_comm _ _)
      change v j.succ = blockMap τ g w (finCongr (Nat.add_comm d 1) j.succ)
      rw [e]
      refine Eq.trans ?_ (hr j).symm
      change v j.succ = w (Fin.natAdd 1 j)
      exact congrArg v (Fin.ext (show j.val + 1 = 1 + j.val from Nat.add_comm _ _))
  rw [h, localDegree_blockMap τ g hτ hg]
  have h1 : localDegree τ hτ = -1 := localDegree_reflectionEquiv 0
  have h2 : localDegree (fiberSlice g 0) hg = 1 := localDegree_id d
  rw [h1, h2, mul_one]

theorem relative_push_retraction {n : ℕ} {Y : Type} [TopologicalSpace Y] (F : C(Fin n → ℝ, Y))
    (y : Y) (hF : MapsTo F ({0}ᶜ : Set (Fin n → ℝ)) ({y}ᶜ : Set Y)) {r : ℝ} (hr : 0 < r) :
    (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ)) ({y}ᶜ : Set Y) F hF).homologyMap n
      (localStandardClass n) =
    (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin n → ℝ)) ({y}ᶜ : Set Y)
      (F.comp (ballRetraction n r hr))
      (hF.comp (punctureMap_ballRetraction n r hr))).homologyMap n (localStandardClass n) := by
  let T : ContinuousMap.Homotopy F (F.comp (ballRetraction n r hr)) :=
    (ContinuousMap.Homotopy.refl F).comp (ballRetractionHomotopy n r hr)
  exact relative_homologyMap_eq_of_homotopy T ({0}ᶜ : Set (Fin n → ℝ)) ({y}ᶜ : Set Y)
    hF (hF.comp (punctureMap_ballRetraction n r hr))
    (fun t v hv => hF (ballRetractionHomotopy_ne_zero hr t hv)) n _

theorem exists_positive_liftedFrame
    (G : C(Fin (d + 1 + k) → ℝ, MicrobundleThomSpace (orientedThomBundle k X)))
    (g : C(Fin (d + k) → ℝ, MicrobundleThomSpace (orientedThomBundle k X)))
    {νg : NormalMicrobundle (g ⁻¹' zeroSection (orientedThomBundle k X)) k}
    (hg : ThomTransverse g νg)
    {ν : NormalMicrobundle (G ⁻¹' zeroSection (orientedThomBundle k X)) k}
    (hν : ThomTransverse G ν)
    (p : ProductFrame (Subtype.val : g ⁻¹' zeroSection (orientedThomBundle k X) → Fin (d + k) → ℝ))
    (hp : FiberedFrame νg p) (hpos : hg.Positive p hp) (θ : C(ℝ, ℝ)) (hθ : IsOpenEmbedding θ)
    (hθm : StrictMono θ) (hG : ∀ x (s : ℝ), G (cylinderCoordinates d k (x, θ s)) = g x)
    (hfiber : ∀ (y : Fin (d + 1) → ℝ) (w : Fin k → ℝ),
      ∃ h : cylinderCoordinates d k (p.total (tailCoordinates d y, w), θ (y 0)) ∈ ν.total,
        (ν.bundle.projection
            ⟨cylinderCoordinates d k (p.total (tailCoordinates d y, w), θ (y 0)), h⟩).1 =
          cylinderCoordinates d k ((p.base (tailCoordinates d y)).1, θ (y 0))) :
    ∃ (q : ProductFrame (Subtype.val : G ⁻¹' zeroSection (orientedThomBundle k X) →
        Fin (d + 1 + k) → ℝ)) (hq : FiberedFrame ν q), hν.Positive q hq ∧ q.sign 0 = p.sign 0 ∧
      ∀ y, (q.base y).val =
        cylinderCoordinates d k ((p.base (tailCoordinates d y)).val, θ (y 0)) := by
  obtain ⟨q, hqb, hqt⟩ := exists_liftedFrame G g p hp θ hθ hG
  have hq : FiberedFrame ν q := by
    intro z
    obtain ⟨h, e⟩ := hfiber z.1 z.2
    have et : q.total z =
        cylinderCoordinates d k (p.total (tailCoordinates d z.1, z.2), θ (z.1 0)) :=
      hqt z.1 z.2
    refine ⟨et ▸ h, Subtype.ext ?_⟩
    have e' : (⟨q.total z, et ▸ h⟩ : ν.total) =
        ⟨cylinderCoordinates d k (p.total (tailCoordinates d z.1, z.2), θ (z.1 0)), h⟩ :=
      Subtype.ext et
    rw [e', e, hqb]
  have hfib (y : Fin (d + 1) → ℝ) (w : Fin k → ℝ) :
      hν.fiber q hq y w = hg.fiber p hp (tailCoordinates d y) w := by
    have e : hν.value (ThomTransverse.framePoint q hq y w) =
        hg.value (ThomTransverse.framePoint p hp (tailCoordinates d y) w) := by
      refine (isOpenEmbedding_of (orientedThomBundle k X)).injective ?_
      rw [hν.of_value, hg.of_value]
      change G (q.total (y, w)) = g (p.total (tailCoordinates d y, w))
      rw [hqt]
      exact hG _ _
    exact congrArg Prod.fst e
  have hqpos : hν.Positive q hq := by
    intro y
    have e1 : hν.fiber q hq y = hg.fiber p hp (tailCoordinates d y) := funext (hfib y)
    have e2 : hν.basePoint q hq y = hg.basePoint p hp (tailCoordinates d y) := by
      unfold ThomTransverse.basePoint
      rw [hfib]
    rw [e1, e2]
    exact hpos _
  have hqsign : q.sign 0 = p.sign 0 := by
    have gp : IsEmbeddingGerm (p.germ 0) := by
      refine .of_injective (p.continuous_germ.comp (continuous_const.prodMk continuous_id))
        (fun a b h => ?_) ((p.germ_eq_zero_iff 0 0).mpr rfl)
      have h' := p.isOpenEmbedding_total.injective (sub_left_inj.mp h)
      exact splitCoordinatesMap_injective d k (Prod.ext
        (add_left_cancel (congrArg Prod.fst h' :)) (congrArg Prod.snd h' :))
    refine germDegree_cylinder (n := d + k) (N := d + 1 + k) (by omega) (p.germ 0) gp θ hθm
      (q.germ 0) (fun z => ?_) (fun z l => ?_)
    · change q.total (0 + leftCoordinates (d + 1) k z, rightCoordinates (d + 1) k z)
        ⟨0, _⟩ - q.total (0, 0) ⟨0, _⟩ = _
      rw [hqt, hqt, cylinderCoordinates_apply_zero, cylinderCoordinates_apply_zero, zero_add]
      rfl
    · have e1 : tailCoordinates d (0 + leftCoordinates (d + 1) k z) =
          leftCoordinates d k fun i => z ⟨i.val + 1, by omega⟩ := by
        funext i
        change 0 + z (Fin.castAdd k i.succ) = z ⟨(Fin.castAdd k i).val + 1, _⟩
        rw [zero_add]
        rfl
      have e2 : rightCoordinates (d + 1) k z =
          rightCoordinates d k fun i => z ⟨i.val + 1, by omega⟩ := by
        funext i
        refine congrArg z (Fin.ext ?_)
        change d + 1 + i.val = d + i.val + 1
        omega
      have e3 : tailCoordinates d (0 : Fin (d + 1) → ℝ) = 0 := rfl
      change q.total (0 + leftCoordinates (d + 1) k z, rightCoordinates (d + 1) k z)
        ⟨l.val + 1, _⟩ - q.total (0, 0) ⟨l.val + 1, _⟩ = _
      rw [hqt, hqt, cylinderCoordinates_apply_succ, cylinderCoordinates_apply_succ, e1, e2, e3]
      change _ = p.total (0 + leftCoordinates d k fun i => z ⟨i.val + 1, by omega⟩,
        rightCoordinates d k fun i => z ⟨i.val + 1, by omega⟩) l - p.total (0, 0) l
      rw [zero_add]
  exact ⟨q, hq, hqpos, hqsign, hqb⟩

theorem collar_class_eq {d : ℕ} {L W : Type} [TopologicalSpace L] [TopologicalSpace W]
    {J : Set ℝ} (hJc : Convex ℝ J) (pt : C(L × J, W)) (hpt : IsOpenEmbedding pt)
    (β : C(Fin d → ℝ, L)) (hβ : Function.Injective β) (a₀ a₁ : (Fin (d + 1) → ℝ) → ℝ)
    (ha₀ : Continuous a₀) (ha₁ : Continuous a₁) (hJ₀ : ∀ y, a₀ y ∈ J) (hJ₁ : ∀ y, a₁ y ∈ J)
    (c : J) (t₀ : ℝ) (hc : c.1 = t₀)
    (hsgn : ∀ y : Fin (d + 1) → ℝ, |y 0| ≤ 1 / 8 → y 0 ≠ 0 → 0 < (a₀ y - t₀) * (a₁ y - t₀))
    (F₀ F₁ : C(Fin (d + 1) → ℝ, W))
    (hF₀ : ∀ y, F₀ y = pt (β (tailCoordinates d y), ⟨a₀ y, hJ₀ y⟩))
    (hF₁ : ∀ y, F₁ y = pt (β (tailCoordinates d y), ⟨a₁ y, hJ₁ y⟩))
    (w : W) (hw : w = pt (β 0, c))
    (hm₀ : MapsTo F₀ ({0}ᶜ : Set (Fin (d + 1) → ℝ)) ({w}ᶜ : Set W))
    (hm₁ : MapsTo F₁ ({0}ᶜ : Set (Fin (d + 1) → ℝ)) ({w}ᶜ : Set W)) :
    (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (d+1) → ℝ)) ({w}ᶜ : Set W) F₀ hm₀).homologyMap (d+1)
        (localStandardClass (d+1)) =
      (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (d+1) → ℝ)) ({w}ᶜ : Set W) F₁ hm₁).homologyMap (d+1)
        (localStandardClass (d+1)) := by
  have hr : (0 : ℝ) < 1 / 8 := by norm_num
  let ρ := ballRetraction (d + 1) (1 / 8) hr
  have hρ := punctureMap_ballRetraction (d + 1) (1 / 8) hr
  have hρ0 (y : Fin (d + 1) → ℝ) : |ρ y 0| ≤ 1 / 8 :=
    (Real.norm_eq_abs _).symm.le.trans
      ((norm_le_pi_norm (ρ y) 0).trans (norm_ballRetraction_le hr y))
  have hcv (t : unitInterval) (y : Fin (d + 1) → ℝ) :
      (1 - (t : ℝ)) * a₀ (ρ y) + (t : ℝ) * a₁ (ρ y) ∈ J :=
    hJc (hJ₀ _) (hJ₁ _) (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
  let H : ContinuousMap.Homotopy (F₀.comp ρ) (F₁.comp ρ) :=
    { toFun := fun z => pt (β (tailCoordinates d (ρ z.2)),
        ⟨(1 - (z.1 : ℝ)) * a₀ (ρ z.2) + (z.1 : ℝ) * a₁ (ρ z.2), hcv z.1 z.2⟩)
      continuous_toFun := by
        refine pt.continuous.comp (Continuous.prodMk (β.continuous.comp
          ((tailCoordinates d).continuous.comp (ρ.continuous.comp continuous_snd))) ?_)
        exact Continuous.subtype_mk
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
            (ha₀.comp (ρ.continuous.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).mul
            (ha₁.comp (ρ.continuous.comp continuous_snd)))) _
      map_zero_left := fun y => by
        change pt _ = F₀ (ρ y)
        rw [hF₀]
        refine congrArg (fun t => pt (β (tailCoordinates d (ρ y)), t)) (Subtype.ext ?_)
        change (1 - ((0 : unitInterval) : ℝ)) * a₀ (ρ y) + ((0 : unitInterval) : ℝ) * a₁ (ρ y) =
          a₀ (ρ y)
        rw [Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
      map_one_left := fun y => by
        change pt _ = F₁ (ρ y)
        rw [hF₁]
        refine congrArg (fun t => pt (β (tailCoordinates d (ρ y)), t)) (Subtype.ext ?_)
        change (1 - ((1 : unitInterval) : ℝ)) * a₀ (ρ y) + ((1 : unitInterval) : ℝ) * a₁ (ρ y) =
          a₁ (ρ y)
        rw [Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add] }
  have hH (t : unitInterval) (y : Fin (d + 1) → ℝ) (hy : y ∈ ({0}ᶜ : Set (Fin (d + 1) → ℝ))) :
      H (t, y) ∈ ({w}ᶜ : Set W) := by
    intro h
    have h' : pt (β (tailCoordinates d (ρ y)),
        ⟨(1 - (t : ℝ)) * a₀ (ρ y) + (t : ℝ) * a₁ (ρ y), hcv t y⟩) = pt (β 0, c) := h.trans hw
    have h'' := hpt.injective h'
    have hx : tailCoordinates d (ρ y) = 0 := hβ (congrArg Prod.fst h'')
    have hl : (1 - (t : ℝ)) * a₀ (ρ y) + (t : ℝ) * a₁ (ρ y) = t₀ :=
      (congrArg (fun z => (Prod.snd z).1) h'').trans hc
    have h0 : ρ y 0 = 0 := by
      by_contra hne
      have hs := hsgn (ρ y) (hρ0 y) hne
      have hz : (1 - (t : ℝ)) * (a₀ (ρ y) - t₀) + (t : ℝ) * (a₁ (ρ y) - t₀) = 0 := by
        linear_combination hl
      have ht0 : (0 : ℝ) ≤ t := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      rcases mul_pos_iff.mp hs with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
      · rcases ht1.lt_or_eq with ht | ht
        · have := mul_pos (sub_pos.mpr ht) ha'
          have := mul_nonneg ht0 hb'.le
          linarith
        · rw [ht, sub_self, zero_mul, zero_add, one_mul] at hz
          linarith
      · rcases ht1.lt_or_eq with ht | ht
        · have := mul_neg_of_pos_of_neg (sub_pos.mpr ht) ha'
          have := mul_nonpos_of_nonneg_of_nonpos ht0 hb'.le
          linarith
        · rw [ht, sub_self, zero_mul, zero_add, one_mul] at hz
          linarith
    refine hρ hy (funext fun i => ?_)
    induction i using Fin.cases with
    | zero => exact h0
    | succ l => exact congrFun hx l
  have e₁ := relative_push_retraction F₀ w hm₀ hr
  have e₂ := relative_push_retraction F₁ w hm₁ hr
  have e₃ := relative_homologyMap_eq_of_homotopy H ({0}ᶜ : Set (Fin (d + 1) → ℝ))
    ({w}ᶜ : Set W) (hm₀.comp hρ) (hm₁.comp hρ) hH (d + 1) (localStandardClass (d + 1))
  exact e₁.trans (e₃.trans e₂.symm)

theorem collar_local_condition
    (G : C(Fin (d + 1 + k) → ℝ, MicrobundleThomSpace (orientedThomBundle k X)))
    (g : C(Fin (d + k) → ℝ, MicrobundleThomSpace (orientedThomBundle k X)))
    {νg : NormalMicrobundle (g ⁻¹' zeroSection (orientedThomBundle k X)) k}
    (hg : ThomTransverse g νg)
    [ChartedSpace (Fin d → ℝ) (g ⁻¹' zeroSection (orientedThomBundle k X))]
    (og : ∀ y : g ⁻¹' zeroSection (orientedThomBundle k X),
      Relative.Homology ℤ ({y}ᶜ : Set (g ⁻¹' zeroSection (orientedThomBundle k X))) d)
    (hog : ∀ (p : ProductFrame (Subtype.val : g ⁻¹' zeroSection (orientedThomBundle k X) →
        Fin (d + k) → ℝ)) (hp : FiberedFrame νg p), hg.Positive p hp →
      ∀ u x (e : p.base u = x), og x = p.sign u • p.classAt u x e)
    {ν : NormalMicrobundle (G ⁻¹' zeroSection (orientedThomBundle k X)) k}
    (hν : ThomTransverse G ν)
    (o : ∀ z : G ⁻¹' zeroSection (orientedThomBundle k X),
      Relative.Homology ℤ ({z}ᶜ : Set (G ⁻¹' zeroSection (orientedThomBundle k X))) (d + 1))
    (ho : ∀ (p : ProductFrame (Subtype.val : G ⁻¹' zeroSection (orientedThomBundle k X) →
        Fin (d + 1 + k) → ℝ)) (hp : FiberedFrame ν p), hν.Positive p hp →
      ∀ u x (e : p.base u = x), o x = p.sign u • p.classAt u x e)
    {W : Type} [TopologicalSpace W] [T2Space W] (A : Set W)
    (j : C(↥(Aᶜ), G ⁻¹' zeroSection (orientedThomBundle k X))) (hj : IsOpenEmbedding j)
    (o' : ∀ a : ↥(Aᶜ), Relative.Homology ℤ ({a}ᶜ : Set ↥(Aᶜ)) (d + 1))
    (hjo : ∀ a, (Relative.inducedMap ℤ ({a}ᶜ : Set ↥(Aᶜ))
      ({j a}ᶜ : Set (G ⁻¹' zeroSection (orientedThomBundle k X))) j
      (fun _ hy e => hy (hj.injective e))).homologyMap (d + 1) (o' a) = o (j a))
    (J : Set ℝ) (hJc : Convex ℝ J) (e : ℝ)
    (pt : C((g ⁻¹' zeroSection (orientedThomBundle k X)) × J, W)) (hpt : IsOpenEmbedding pt)
    (hptA : ∀ y t, pt (y, t) ∈ A ↔ t.1 = e)
    (hjpt : ∀ y t (h : pt (y, t) ∉ A), (j ⟨pt (y, t), h⟩).1 = cylinderCoordinates d k (y.1, t.1))
    (hJG : ∀ x, ∀ t ∈ J, G (cylinderCoordinates d k (x, t)) = g x)
    (τ : C(NNReal, J)) (hτ : IsOpenEmbedding τ)
    (hτe : ∀ s, (τ s).1 = e → s = 0)
    (θ : C(ℝ, ℝ)) (hθ : IsOpenEmbedding θ) (hθm : StrictMono θ) (hθJ : ∀ s, θ s ∈ J)
    (hθe : ∀ s, θ s ≠ e) (hθτ : θ 0 = (τ (Real.toNNReal (0 + 1 / 4))).1)
    (i : C((g ⁻¹' zeroSection (orientedThomBundle k X)), A)) (hi : IsOpenEmbedding i)
    (hipt : ∀ y, (i y).1 = pt (y, τ 0))
    (R : C(Fin (d + 1) → ℝ, Fin (d + 1) → ℝ)) (hR : PunctureMap R) (ε : ℤ)
    (hRd : localDegree R hR = ε) (hε : IsUnit ε)
    (hRtail : ∀ y, Fin.tail (R y) = Fin.tail y)
    (hsgn : ∀ s : ℝ, |s| ≤ 1 / 8 → s ≠ 0 → ∀ y : Fin (d + 1) → ℝ, y 0 = s →
      0 < ((τ (Real.toNNReal (s + 1 / 4))).1 - θ 0) * (θ (R y 0) - θ 0))
    (Γ : Set ((Fin (d + k) → ℝ) × ℝ)) (hΓ : IsOpen Γ)
    (hΓm : ∀ x, ∀ t ∈ closure (range θ), g x ∈ zeroSection (orientedThomBundle k X) → (x, t) ∈ Γ)
    (hΓb : Bornology.IsBounded (range θ))
    (hΓν : ∀ x, ∀ t ∈ range θ, (x, t) ∈ Γ → ∀ hx : x ∈ νg.total,
      ∃ h : cylinderCoordinates d k (x, t) ∈ ν.total,
        (ν.bundle.projection ⟨cylinderCoordinates d k (x, t), h⟩).1 =
          cylinderCoordinates d k ((νg.bundle.projection ⟨x, hx⟩).1, t))
    [ChartedSpace (Fin d → ℝ) A] (m : Chains ℤ A d) (hm : m ∈ (singularComplex ℤ A).cycles d)
    (hmi : ∀ y, pointClass d m hm (i y) =
      ε • (Relative.inducedMap ℤ ({y}ᶜ : Set (g ⁻¹' zeroSection (orientedThomBundle k X)))
        ({i y}ᶜ : Set A) i (fun _ hz e => hz (hi.injective e))).homologyMap d (og y))
    (y₀ : g ⁻¹' zeroSection (orientedThomBundle k X)) :
    ∃ f : C(NNReal × (Fin d → ℝ), W), ∃ hf : Topology.IsOpenEmbedding f,
      ∃ σ : C(Fin d → ℝ, A), ∃ hσi : Function.Injective σ, (∀ u, (σ u).1 = f (0, u)) ∧
      ∃ hfA : ∀ t u, f (t, u) ∈ A → t = 0, σ 0 = i y₀ ∧ ∃ c : ℤ,
        pointClass d m hm (σ 0) =
          c • (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin d → ℝ)) ({σ 0}ᶜ : Set A) σ
            (mapsTo_compl_point σ hσi 0)).homologyMap d (localStandardClass d) ∧
        ManifoldCollar.pushedClass (W := TopCat.of W) (A := A) d (f (1/4, 0))
          (notMem_of_halfSpace (X := W) f hfA)
          (collarSign d • o' ⟨f (1/4, 0), notMem_of_halfSpace (X := W) f hfA⟩) =
          (c * collarSign d) •
            (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (d+1) → ℝ)) ({f (1/4, 0)}ᶜ : Set W)
              (halfCoordinates f) (halfCoordinates_mapsTo f hf.injective)).homologyMap (d+1)
                (localStandardClass (d+1)) := by
  obtain ⟨p₀, hp₀, hp₀0, -, hpos₀⟩ := hg.exists_positive_frame isOpen_univ y₀ (mem_univ y₀)
  have htube : ∃ r : ℝ, 0 < r ∧ ∀ v : Fin d → ℝ, ‖v‖ ≤ r → ∀ w : Fin k → ℝ, ‖w‖ ≤ r →
      ∀ t ∈ range θ, (p₀.total (v, w), t) ∈ Γ := by
    have hK : IsCompact (closure (range θ)) := hΓb.isCompact_closure
    have hn : ∀ᶠ z in 𝓝 ((0 : Fin d → ℝ), (0 : Fin k → ℝ)), ∀ t ∈ closure (range θ),
        (p₀.total z, t) ∈ Γ := by
      refine hK.eventually_forall_of_forall_eventually fun t ht => ?_
      have hc : Continuous fun w : ((Fin d → ℝ) × (Fin k → ℝ)) × ℝ => (p₀.total w.1, w.2) :=
        (p₀.isOpenEmbedding_total.continuous.comp continuous_fst).prodMk continuous_snd
      refine (hΓ.preimage hc).mem_nhds (hΓm _ t ht ?_)
      rw [p₀.total_zero]
      exact (p₀.base 0).2
    obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hn
    refine ⟨r, hr, fun v hv w hw t ht => h ?_ t (subset_closure ht)⟩
    rw [Metric.mem_closedBall, Prod.dist_eq]
    change max (dist v 0) (dist w 0) ≤ r
    rw [dist_zero_right, dist_zero_right]
    exact max_le hv hw
  obtain ⟨r, hr, htube⟩ := htube
  let p := p₀.reparametrize (squash d r) (isOpenEmbedding_squash d hr) (squash k r)
    (isOpenEmbedding_squash k hr) (squash_zero k r)
  have hp : FiberedFrame νg p := fun z => hp₀ (squash d r z.1, squash k r z.2)
  have hptube (v : Fin d → ℝ) (w : Fin k → ℝ) (t : ℝ) : (p.total (v, w), θ t) ∈ Γ :=
    htube _ (norm_squash_le d hr _) _ (norm_squash_le k hr _) _ (mem_range_self _)
  have hpos : hg.Positive p hp :=
    hg.positive_reparametrize p₀ hp₀ hpos₀ (squash d r) (isOpenEmbedding_squash d hr) hr hp
  have hp0 : p.base 0 = y₀ := by
    change p₀.base (squash d r 0) = y₀
    rw [squash_zero, hp₀0]
  clear_value p
  have hτJ (s : NNReal) : (τ s).1 ∈ J := (τ s).2
  let E : C(NNReal × (Fin d → ℝ), (g ⁻¹' zeroSection (orientedThomBundle k X)) × J) :=
    ⟨fun z => (p.base z.2, τ z.1),
      (p.isOpenEmbedding_base.continuous.comp continuous_snd).prodMk
        (τ.continuous.comp continuous_fst)⟩
  have hE : IsOpenEmbedding E := by
    have h : IsOpenEmbedding (Prod.map p.base τ) := p.isOpenEmbedding_base.prodMap hτ
    exact (h.comp (Homeomorph.prodComm NNReal (Fin d → ℝ)).isOpenEmbedding :
      IsOpenEmbedding (Prod.map p.base τ ∘ Prod.swap))
  let f : C(NNReal × (Fin d → ℝ), W) := pt.comp E
  have hf : IsOpenEmbedding f := by
    change IsOpenEmbedding (pt ∘ E)
    exact hpt.comp hE
  let σ : C(Fin d → ℝ, A) := i.comp p.baseMap
  have hσi : Function.Injective σ := hi.injective.comp p.isOpenEmbedding_base.injective
  have hfσ (u : Fin d → ℝ) : (σ u).1 = f (0, u) := hipt (p.base u)
  have hfA (t : NNReal) (u : Fin d → ℝ) (h : f (t, u) ∈ A) : t = 0 :=
    hτe t ((hptA _ _).mp h)
  have hσ0 : σ 0 = i y₀ := congrArg i hp0
  set c := ε * p.sign 0 with hc
  refine ⟨f, hf, σ, hσi, hfσ, hfA, hσ0, c, ?_, ?_⟩
  · have hcl : ∀ z : A, σ 0 = z → ∀ (hz : MapsTo σ ({0}ᶜ : Set (Fin d → ℝ)) ({z}ᶜ : Set A)),
        pointClass d m hm z = ε • (p.sign 0 •
          (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin d → ℝ)) ({z}ᶜ : Set A) σ hz).homologyMap d
            (localStandardClass d)) := by
      intro z hz₀ hz
      have e0 : σ 0 = i (p.base 0) := rfl
      rw [e0] at hz₀
      subst hz₀
      rw [hmi, hog p hp hpos 0 (p.base 0) rfl, map_zsmul]
      refine congrArg (fun a => ε • p.sign 0 • a) ?_
      have h1 := relativeInducedMap_comp (p.shiftedBase 0) i (p.mapsTo_shiftedBase 0)
        (show MapsTo i ({p.base 0}ᶜ : Set _) ({i (p.base 0)}ᶜ : Set A) from
          fun _ hy e => hy (hi.injective e)) d (localStandardClass d)
      refine h1.trans ?_
      have e : i.comp (p.shiftedBase 0) = σ :=
        ContinuousMap.ext fun u => congrArg i (congrArg p.base (zero_add u))
      congr 3
    rw [hcl (σ 0) rfl (mapsTo_compl_point σ hσi 0), smul_smul]
  · set a : ↥(Aᶜ) := ⟨f (1/4, 0), notMem_of_halfSpace (X := W) f hfA⟩ with ha
    obtain ⟨q, hq, hqpos, hqsign, hqb⟩ := exists_positive_liftedFrame G g hg hν p hp hpos θ hθ
      hθm (fun x s => hJG x _ (hθJ s)) (fun y w => by
        have hmem : (p.total (tailCoordinates d y, w), θ (y 0)) ∈ Γ := hptube _ _ _
        obtain ⟨hx, hπ⟩ := hp (tailCoordinates d y, w)
        obtain ⟨h, e⟩ := hΓν _ _ (mem_range_self _) hmem hx
        exact ⟨h, by rw [e, hπ]⟩)
    have hja : q.base 0 = j a := by
      refine Subtype.ext ?_
      rw [hqb]
      have h := hjpt (p.base 0) (τ (1/4)) a.2
      refine Eq.trans ?_ h.symm
      have e1 : tailCoordinates d (0 : Fin (d + 1) → ℝ) = 0 := rfl
      have e2 : (τ (1/4)).1 = θ 0 := by
        rw [hθτ]
        congr 2
        rw [zero_add]
        exact NNReal.eq (by
          rw [Real.coe_toNNReal _ (by norm_num)]
          norm_num)
      rw [e1, e2]
      rfl
    let ψ : C(Fin (d + 1) → ℝ, ↥(Aᶜ)) :=
      ⟨fun y => ⟨pt (p.base (tailCoordinates d y), ⟨θ (y 0), hθJ (y 0)⟩),
          fun h => hθe (y 0) ((hptA _ _).mp h)⟩,
        Continuous.subtype_mk (pt.continuous.comp
          ((p.isOpenEmbedding_base.continuous.comp (tailCoordinates d).continuous).prodMk
            (Continuous.subtype_mk (θ.continuous.comp (continuous_apply 0)) _))) _⟩
    have hjψ (y : Fin (d + 1) → ℝ) : j (ψ y) = q.base y := by
      refine Subtype.ext ?_
      rw [hqb]
      exact hjpt _ _ (ψ y).2
    have hψ0 : ψ 0 = a := hj.injective ((hjψ 0).trans hja)
    have hψi : Function.Injective ψ := fun y y' h =>
      q.isOpenEmbedding_base.injective (by rw [← hjψ, ← hjψ, h])
    have hψm : MapsTo ψ ({0}ᶜ : Set (Fin (d + 1) → ℝ)) ({a}ᶜ : Set ↥(Aᶜ)) :=
      fun y hy e => hy (hψi (e.trans hψ0.symm))
    have hjm : MapsTo j ({a}ᶜ : Set ↥(Aᶜ))
        ({j a}ᶜ : Set (G ⁻¹' zeroSection (orientedThomBundle k X))) :=
      fun _ hy e => hy (hj.injective e)
    have ho' : o' a = p.sign 0 •
        (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (d + 1) → ℝ)) ({a}ᶜ : Set ↥(Aᶜ)) ψ
          hψm).homologyMap (d + 1) (localStandardClass (d + 1)) := by
      have hq' : (Relative.inducedMap ℤ ({a}ᶜ : Set ↥(Aᶜ))
          ({j a}ᶜ : Set (G ⁻¹' zeroSection (orientedThomBundle k X))) j hjm).QuasiIso := by
        refine relativeExcision_of_preimage j ?_ _ isOpen_compl_singleton hj ?_
        · ext y
          exact not_congr hj.injective.eq_iff.symm
        · refine eq_univ_of_forall fun z => ?_
          by_cases h : z = j a
          · exact Or.inl ⟨a, h.symm⟩
          · exact Or.inr h
      refine (hq' (d + 1)).1 ?_
      rw [hjo, map_zsmul, ho q hq hqpos 0 (j a) hja, hqsign]
      refine congrArg (p.sign 0 • ·) ?_
      have h1 := relativeInducedMap_comp ψ j hψm hjm (d + 1) (localStandardClass (d + 1))
      refine Eq.trans ?_ h1.symm
      have e : j.comp ψ = q.shiftedBase 0 := ContinuousMap.ext fun y => by
        change j (ψ y) = q.base (0 + y)
        rw [hjψ, zero_add]
      unfold ProductFrame.classAt
      congr 3
      exact e.symm
    have hincl : MapsTo (Chains.inclusion (X := W) Aᶜ) ({a}ᶜ : Set ↥(Aᶜ))
        ({f (1/4, 0)}ᶜ : Set W) :=
      fun _ hy h => hy (Subtype.ext (Set.mem_singleton_iff.mp h))
    change (Relative.inducedMap ℤ ({a}ᶜ : Set ↥(Aᶜ)) ({f (1/4, 0)}ᶜ : Set W)
      (Chains.inclusion (X := W) Aᶜ) hincl).homologyMap (d + 1) (collarSign d • o' a) = _
    rw [map_zsmul, ho', map_zsmul, smul_smul]
    set φ : C(Fin (d + 1) → ℝ, W) := (Chains.inclusion (X := W) Aᶜ).comp ψ with hφ
    have hφm : MapsTo φ ({0}ᶜ : Set (Fin (d + 1) → ℝ)) ({f (1/4, 0)}ᶜ : Set W) :=
      hincl.comp hψm
    have h1 := relativeInducedMap_comp ψ (Chains.inclusion (X := W) Aᶜ) hψm hincl (d + 1)
      (localStandardClass (d + 1))
    rw [h1]
    have key : (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (d+1) → ℝ)) ({f (1/4, 0)}ᶜ : Set W)
          (halfCoordinates f) (halfCoordinates_mapsTo f hf.injective)).homologyMap (d+1)
            (localStandardClass (d+1)) =
        ε • (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (d+1) → ℝ)) ({f (1/4, 0)}ᶜ : Set W)
          φ hφm).homologyMap (d+1) (localStandardClass (d+1)) := by
      have hRm : MapsTo (φ.comp R) ({0}ᶜ : Set (Fin (d + 1) → ℝ)) ({f (1/4, 0)}ᶜ : Set W) :=
        hφm.comp hR
      have htn : Real.toNNReal (0 + 1 / 4) = (1/4 : NNReal) := NNReal.eq (by
        rw [Real.coe_toNNReal _ (by norm_num)]
        norm_num)
      have hF₀₁ := collar_class_eq (J := J) hJc pt hpt p.baseMap
        p.isOpenEmbedding_base.injective
        (fun y => (τ (Real.toNNReal (y 0 + 1 / 4))).1) (fun y => θ (R y 0))
        (continuous_subtype_val.comp (τ.continuous.comp (continuous_real_toNNReal.comp
          ((continuous_apply 0).add continuous_const))))
        (θ.continuous.comp ((continuous_apply 0).comp R.continuous))
        (fun y => hτJ _) (fun y => hθJ _) (τ (1/4)) (θ 0)
        (by rw [hθτ, htn]) (by
          intro y hy hne
          exact hsgn (y 0) hy hne y rfl)
        (halfCoordinates f) (φ.comp R) (fun y => rfl) (fun y => by
          change pt (p.base (tailCoordinates d (R y)), ⟨θ (R y 0), _⟩) = _
          have et : tailCoordinates d (R y) = tailCoordinates d y := hRtail y
          rw [et]
          rfl) (f (1/4, 0)) (by rfl) (halfCoordinates_mapsTo f hf.injective) hRm
      have e₄ := relativeInducedMap_comp R φ hR hφm (d + 1) (localStandardClass (d + 1))
      have e₅ := punctureHomologyMap_eq_localDegree_smul R hR (localStandardClass (d + 1))
      unfold punctureHomologyMap at e₅
      rw [hRd] at e₅
      exact hF₀₁.trans (e₄.symm.trans
        ((congrArg ((Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (d+1) → ℝ))
          ({f (1/4, 0)}ᶜ : Set W) φ hφm).homologyMap (d+1)) e₅).trans (map_zsmul _ _ _)))
    rw [key, smul_smul]
    refine congrArg (· • _) ?_
    have hε2 : ε * ε = 1 := by
      rcases Int.isUnit_iff.mp hε with h | h <;> rw [h] <;> rfl
    rw [hc]
    linear_combination (-(collarSign d * p.sign 0)) * hε2

theorem exists_filling_of_transverse
    (G : C(Fin (d + 1 + k) → ℝ, MicrobundleThomSpace (orientedThomBundle k X)))
    {ν : NormalMicrobundle (G ⁻¹' zeroSection (orientedThomBundle k X)) k}
    (hν : ThomTransverse G ν)
    [ChartedSpace (Fin (d + 1) → ℝ) (G ⁻¹' zeroSection (orientedThomBundle k X))]
    (g₀ g₁ : C(Fin (d + k) → ℝ, MicrobundleThomSpace (orientedThomBundle k X)))
    {ν₀ : NormalMicrobundle (g₀ ⁻¹' zeroSection (orientedThomBundle k X)) k}
    {ν₁ : NormalMicrobundle (g₁ ⁻¹' zeroSection (orientedThomBundle k X)) k}
    (h₀ : ThomTransverse g₀ ν₀) (h₁ : ThomTransverse g₁ ν₁)
    [ChartedSpace (Fin d → ℝ) (g₀ ⁻¹' zeroSection (orientedThomBundle k X))]
    [ChartedSpace (Fin d → ℝ) (g₁ ⁻¹' zeroSection (orientedThomBundle k X))]
    (hG₀ : ∀ x t, t ≤ 1 / 8 → G (cylinderCoordinates d k (x, t)) = g₀ x)
    (hG₁ : ∀ x t, 7 / 8 ≤ t → G (cylinderCoordinates d k (x, t)) = g₁ x)
    {R : ℝ} (hR : ∀ x t, R ≤ ‖x‖ →
      G (cylinderCoordinates d k (x, t)) = infinity (orientedThomBundle k X))
    (o₀ : ∀ y : g₀ ⁻¹' zeroSection (orientedThomBundle k X),
      Relative.Homology ℤ ({y}ᶜ : Set (g₀ ⁻¹' zeroSection (orientedThomBundle k X))) d)
    (o₁ : ∀ y : g₁ ⁻¹' zeroSection (orientedThomBundle k X),
      Relative.Homology ℤ ({y}ᶜ : Set (g₁ ⁻¹' zeroSection (orientedThomBundle k X))) d)
    (ho₀ : CompatibleLocalClasses d o₀) (ho₁ : CompatibleLocalClasses d o₁)
    (hp₀ : ∀ (p : ProductFrame (Subtype.val : g₀ ⁻¹' zeroSection (orientedThomBundle k X) →
        Fin (d + k) → ℝ)) (hp : FiberedFrame ν₀ p), h₀.Positive p hp →
      ∀ u x (e : p.base u = x), o₀ x = p.sign u • p.classAt u x e)
    (hp₁ : ∀ (p : ProductFrame (Subtype.val : g₁ ⁻¹' zeroSection (orientedThomBundle k X) →
        Fin (d + k) → ℝ)) (hp : FiberedFrame ν₁ p), h₁.Positive p hp →
      ∀ u x (e : p.base u = x), o₁ x = p.sign u • p.classAt u x e)
    (Γ₀ Γ₁ : Set ((Fin (d + k) → ℝ) × ℝ)) (hΓ₀ : IsOpen Γ₀) (hΓ₁ : IsOpen Γ₁)
    (hΓ₀m : ∀ x t, t ≤ 1 / 8 → g₀ x ∈ zeroSection (orientedThomBundle k X) → (x, t) ∈ Γ₀)
    (hΓ₁m : ∀ x t, 7 / 8 ≤ t → g₁ x ∈ zeroSection (orientedThomBundle k X) → (x, t) ∈ Γ₁)
    (hΓ₀ν : ∀ x t, t < 1 / 4 → (x, t) ∈ Γ₀ → ∀ hx : x ∈ ν₀.total,
      ∃ h : cylinderCoordinates d k (x, t) ∈ ν.total,
        (ν.bundle.projection ⟨cylinderCoordinates d k (x, t), h⟩).1 =
          cylinderCoordinates d k ((ν₀.bundle.projection ⟨x, hx⟩).1, t))
    (hΓ₁ν : ∀ x t, 3 / 4 < t → (x, t) ∈ Γ₁ → ∀ hx : x ∈ ν₁.total,
      ∃ h : cylinderCoordinates d k (x, t) ∈ ν.total,
        (ν.bundle.projection ⟨cylinderCoordinates d k (x, t), h⟩).1 =
          cylinderCoordinates d k ((ν₁.bundle.projection ⟨x, hx⟩).1, t)) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : T2Space W) (_ : CompactSpace W)
      (_ : SecondCountableTopology W) (A : Set W)
      (_ : ChartedSpace (Fin (d + 1) → ℝ) (↥(Aᶜ)))
      (_ : ManifoldCollar (TopCat.of W) A)
      (β : (g₀ ⁻¹' zeroSection (orientedThomBundle k X)) ⊕
        (g₁ ⁻¹' zeroSection (orientedThomBundle k X)) ≃ₜ A)
      (m₀ : Chains ℤ (g₀ ⁻¹' zeroSection (orientedThomBundle k X)) d)
      (hm₀ : m₀ ∈ (singularComplex ℤ (g₀ ⁻¹' zeroSection (orientedThomBundle k X))).cycles d)
      (m₁ : Chains ℤ (g₁ ⁻¹' zeroSection (orientedThomBundle k X)) d)
      (hm₁ : m₁ ∈ (singularComplex ℤ (g₁ ⁻¹' zeroSection (orientedThomBundle k X))).cycles d)
      (D : ManifoldCollar.CollaredFundamentalCycle (W := TopCat.of W) (A := A) d)
      (F : C(W, X)),
      (∀ x, pointClass d m₀ hm₀ x = o₀ x) ∧ (∀ x, pointClass d m₁ hm₁ x = o₁ x) ∧
      D.edge =
        Chains.push ℤ ⟨fun y => β (.inl y), β.continuous.comp continuous_inl⟩ d m₀ -
          Chains.push ℤ ⟨fun y => β (.inr y), β.continuous.comp continuous_inr⟩ d m₁ ∧
      (∀ y, F (β (.inl y)).1 = (h₀.value (ν₀.bundle.sectionMap y)).2) ∧
      ∀ y, F (β (.inr y)).1 = (h₁.value (ν₁.bundle.sectionMap y)).2 := by
  let ξ := orientedThomBundle k X
  have hrange : IsClosed (range ξ.sectionMap) := by
    have e : range ξ.sectionMap =
        range (orientedUniversalTwist k).universalMicrobundle.sectionMap ×ˢ univ := by
      ext q
      constructor
      · rintro ⟨b, rfl⟩
        exact ⟨mem_range_self _, mem_univ _⟩
      · rintro ⟨⟨b, hb⟩, -⟩
        exact ⟨(b, q.2), Prod.ext hb rfl⟩
    rw [e]
    exact (orientedUniversalTwist k).isClosed_range_universalSection.prod isClosed_univ
  have hZ : IsClosed (zeroSection ξ) := isClosed_zeroSection_of_isClosed_range ξ hrange
  have hball (g : C(Fin (d + k) → ℝ, MicrobundleThomSpace ξ)) (t : ℝ)
      (hg : ∀ x, G (cylinderCoordinates d k (x, t)) = g x) (x : Fin (d + k) → ℝ)
      (hx : g x ∈ zeroSection ξ) : x ∈ Metric.closedBall (0 : Fin (d + k) → ℝ) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h
    rw [← hg, hR x t (not_le.mp h).le] at hx
    exact infinity_notMem_zeroSection ξ hx
  let S := Metric.closedBall (0 : Fin (d + k) → ℝ) R
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let Z : CylinderZeroSet S :=
    { carrier := {p | G (cylinderCoordinates d k (p.1.1, p.2)) ∈ zeroSection ξ}
      isClosed := hZ.preimage (G.continuous.comp ((cylinderCoordinates d k).continuous.comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)))
      bottom := {x | g₀ x.1 ∈ zeroSection ξ}
      top := {x | g₁ x.1 ∈ zeroSection ξ}
      mem_bottom := fun x t ht => by
        change G (cylinderCoordinates d k (x.1, t)) ∈ zeroSection ξ ↔ g₀ x.1 ∈ zeroSection ξ
        rw [hG₀ _ _ ht]
      mem_top := fun x t ht => by
        change G (cylinderCoordinates d k (x.1, t)) ∈ zeroSection ξ ↔ g₁ x.1 ∈ zeroSection ξ
        rw [hG₁ _ _ ht] }
  have : CompactSpace Z.total := Z.compactSpace_total
  have hmemball (z : G ⁻¹' zeroSection ξ) :
      ((cylinderCoordinates d k).symm z.1).1 ∈ S := by
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra h
    have e : G z.1 = infinity ξ := by
      have h' := hR _ ((cylinderCoordinates d k).symm z.1).2 (not_le.mp h).le
      rwa [Prod.mk.eta, Homeomorph.apply_symm_apply] at h'
    have hz : G z.1 ∈ zeroSection ξ := z.2
    rw [e] at hz
    exact infinity_notMem_zeroSection ξ hz
  let Φ : Z.carrier ≃ₜ (G ⁻¹' zeroSection ξ) :=
    { toFun := fun p => ⟨cylinderCoordinates d k (p.1.1.1, p.1.2), p.2⟩
      invFun := fun z => ⟨(⟨_, hmemball z⟩, ((cylinderCoordinates d k).symm z.1).2), by
        change G (cylinderCoordinates d k (((cylinderCoordinates d k).symm z.1).1,
          ((cylinderCoordinates d k).symm z.1).2)) ∈ zeroSection ξ
        rw [Prod.mk.eta, Homeomorph.apply_symm_apply]
        exact z.2⟩
      left_inv := fun p => by
        refine Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
        · change ((cylinderCoordinates d k).symm
            (cylinderCoordinates d k (p.1.1.1, p.1.2))).1 = p.1.1.1
          rw [Homeomorph.symm_apply_apply]
        · change ((cylinderCoordinates d k).symm
            (cylinderCoordinates d k (p.1.1.1, p.1.2))).2 = p.1.2
          rw [Homeomorph.symm_apply_apply]
      right_inv := fun z => by
        refine Subtype.ext ?_
        change cylinderCoordinates d k (((cylinderCoordinates d k).symm z.1).1,
          ((cylinderCoordinates d k).symm z.1).2) = z.1
        rw [Prod.mk.eta, Homeomorph.apply_symm_apply]
      continuous_toFun := by
        refine Continuous.subtype_mk ((cylinderCoordinates d k).continuous.comp ?_) _
        exact (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).prodMk
          (continuous_snd.comp continuous_subtype_val)
      continuous_invFun := by
        have h := (cylinderCoordinates d k).symm.continuous.comp
          (continuous_subtype_val (p := fun z => z ∈ G ⁻¹' zeroSection ξ))
        exact ((h.fst.subtype_mk _).prodMk h.snd).subtype_mk _ }
  have hcarrier (p : Z.carrier) : ∃ e : OpenPartialHomeomorph Z.carrier (Fin (d + 1) → ℝ),
      p ∈ e.source :=
    ⟨Φ.transOpenPartialHomeomorph (chartAt (Fin (d + 1) → ℝ) (Φ p)), mem_chart_source _ _⟩
  let _ : ChartedSpace (Fin (d + 1) → ℝ) (↥(Z.boundaryᶜ)) :=
    Classical.choice (Z.nonempty_chartedSpace_compl_boundary fun p _ => hcarrier p)
  have : LocallyCompactSpace (↥(Z.boundaryᶜ)) :=
    ChartedSpace.locallyCompactSpace (Fin (d + 1) → ℝ) _
  let j : C(↥(Z.boundaryᶜ), G ⁻¹' zeroSection ξ) :=
    ⟨fun a => Φ ⟨a.1.1, a.1.2.1⟩, Φ.continuous.comp
      ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)⟩
  have hint (a : ↥(Z.boundaryᶜ)) : a.1.1.2 ∈ Ioo (0 : ℝ) 1 := by
    have h := a.2
    have hi := a.1.2.2.2
    exact ⟨lt_of_le_of_ne hi.1 fun e => h (Or.inl e.symm),
      lt_of_le_of_ne hi.2 fun e => h (Or.inr e)⟩
  have hj : IsOpenEmbedding j := by
    let ι : ↥(Z.boundaryᶜ) → Z.carrier := fun a => ⟨a.1.1, a.1.2.1⟩
    have hι : IsOpenEmbedding ι := by
      refine ⟨IsEmbedding.of_comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
        continuous_subtype_val (show IsEmbedding (fun a : ↥(Z.boundaryᶜ) => a.1.1) from
          IsEmbedding.subtypeVal.comp IsEmbedding.subtypeVal), ?_⟩
      have e : range ι = {p : Z.carrier | p.1.2 ∈ Ioo (0 : ℝ) 1} := by
        ext q
        constructor
        · rintro ⟨a, rfl⟩
          exact hint a
        · intro hq
          refine ⟨⟨⟨q.1, q.2, mem_univ _, Ioo_subset_Icc_self hq⟩, fun h => ?_⟩, rfl⟩
          rcases h with h | h
          · exact hq.1.ne' h
          · exact hq.2.ne h
      rw [e]
      exact isOpen_Ioo.preimage (continuous_snd.comp continuous_subtype_val)
    exact Φ.isOpenEmbedding.comp hι
  obtain ⟨o, ho, hogen, hoframe⟩ := hν.exists_orientation
  obtain ⟨o', ho', hogen', hjo⟩ := exists_pullback_orientation j hj o ho hogen
  let s := collarSign d
  have hs : IsUnit s := isUnit_collarSign d
  let oW : ∀ a : ↥(Z.boundaryᶜ), Relative.Homology ℤ ({a}ᶜ : Set ↥(Z.boundaryᶜ)) (d + 1) :=
    fun a => s • o' a
  have hoW : CompatibleLocalClasses (d + 1) oW := compatibleLocalClasses_smul ho' s
  have hoWg : ∀ a, ∃ e : Relative.Homology ℤ ({a}ᶜ : Set ↥(Z.boundaryᶜ)) (d + 1) ≃ₗ[ℤ] ℤ,
      e (oW a) = 1 := fun a => exists_generator_smul (hogen' a) hs
  have : CompactSpace (g₀ ⁻¹' zeroSection ξ) := by
    refine isCompact_iff_compactSpace.mp (Metric.isCompact_of_isClosed_isBounded
      (hZ.preimage g₀.continuous) (Metric.isBounded_closedBall.subset
        (hball g₀ 0 fun x => hG₀ x 0 (by norm_num))))
  have : CompactSpace (g₁ ⁻¹' zeroSection ξ) := by
    refine isCompact_iff_compactSpace.mp (Metric.isCompact_of_isClosed_isBounded
      (hZ.preimage g₁.continuous) (Metric.isBounded_closedBall.subset
        (hball g₁ 1 fun x => hG₁ x 1 (by norm_num))))
  let b₀ : (g₀ ⁻¹' zeroSection ξ) ≃ₜ Z.bottom :=
    { toFun := fun y => ⟨⟨y.1, hball g₀ 0 (fun x => hG₀ x 0 (by norm_num)) y.1 y.2⟩, y.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let b₁ : (g₁ ⁻¹' zeroSection ξ) ≃ₜ Z.top :=
    { toFun := fun y => ⟨⟨y.1, hball g₁ 1 (fun x => hG₁ x 1 (by norm_num)) y.1 y.2⟩, y.2⟩
      invFun := fun x => ⟨x.1.1, x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let β := (b₀.sumCongr b₁).trans Z.boundaryHomeomorph
  obtain ⟨m₀, hm₀, hpm₀⟩ := exists_fundamentalCycle_of_compatible o₀ ho₀
  obtain ⟨m₁, hm₁, hpm₁⟩ := exists_fundamentalCycle_of_compatible o₁ ho₁
  let i₀ : C(g₀ ⁻¹' zeroSection ξ, Z.boundary) :=
    ⟨fun y => β (.inl y), β.continuous.comp continuous_inl⟩
  let i₁ : C(g₁ ⁻¹' zeroSection ξ, Z.boundary) :=
    ⟨fun y => β (.inr y), β.continuous.comp continuous_inr⟩
  let _ : ChartedSpace (Fin d → ℝ) Z.boundary := chartedSpaceOfSumHomeomorph β
  let m : Chains ℤ Z.boundary d := Chains.push ℤ i₀ d m₀ - Chains.push ℤ i₁ d m₁
  have hm : m ∈ (singularComplex ℤ Z.boundary).cycles d :=
    Submodule.sub_mem _ ((inducedMap ℤ i₀).maps_cycles hm₀)
      ((inducedMap ℤ i₁).maps_cycles hm₁)
  have hlocal : ∀ a ∈ (univ : Set Z.boundary), ∃ f : C(NNReal × (Fin d → ℝ), Z.total),
      ∃ hf : Topology.IsOpenEmbedding f, ∃ σ : C(Fin d → ℝ, Z.boundary),
      ∃ hσi : Function.Injective σ, (∀ u, (σ u).1 = f (0, u)) ∧
      ∃ hfA : ∀ t u, f (t, u) ∈ Z.boundary → t = 0, σ 0 = a ∧ ∃ c : ℤ,
        pointClass d m hm (σ 0) =
          c • (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin d → ℝ)) ({σ 0}ᶜ : Set Z.boundary) σ
            (mapsTo_compl_point σ hσi 0)).homologyMap d (localStandardClass d) ∧
        ManifoldCollar.pushedClass d (f (1/4, 0)) (notMem_of_halfSpace f hfA)
          (oW ⟨f (1/4, 0), notMem_of_halfSpace f hfA⟩) =
          (c * collarSign d) •
            (Relative.inducedMap ℤ ({0}ᶜ : Set (Fin (d+1) → ℝ)) ({f (1/4, 0)}ᶜ : Set Z.total)
              (halfCoordinates f) (halfCoordinates_mapsTo f hf.injective)).homologyMap (d+1)
                (localStandardClass (d+1)) := by
    intro a _
    have hmi₀ : Chains.push ℤ i₀ d m₀ ∈ (singularComplex ℤ Z.boundary).cycles d :=
      (inducedMap ℤ i₀).maps_cycles hm₀
    have hmi₁ : Chains.push ℤ i₁ d m₁ ∈ (singularComplex ℤ Z.boundary).cycles d :=
      (inducedMap ℤ i₁).maps_cycles hm₁
    have hsplit (x : Z.boundary) : pointClass d m hm x =
        pointClass d (Chains.push ℤ i₀ d m₀) hmi₀ x -
          pointClass d (Chains.push ℤ i₁ d m₁) hmi₁ x := by
      unfold pointClass
      exact (congrArg _ (show (singularComplex ℤ Z.boundary).cycleClass m hm =
        (singularComplex ℤ Z.boundary).cycleClass _ hmi₀ -
          (singularComplex ℤ Z.boundary).cycleClass _ hmi₁ from rfl)).trans (map_sub _ _ _)
    have hi₀ : IsOpenEmbedding i₀ := β.isOpenEmbedding.comp IsOpenEmbedding.inl
    have hi₁ : IsOpenEmbedding i₁ := β.isOpenEmbedding.comp IsOpenEmbedding.inr
    have hdisj (y₀ : g₀ ⁻¹' zeroSection ξ) (y₁ : g₁ ⁻¹' zeroSection ξ) : i₀ y₀ ≠ i₁ y₁ :=
      fun e => Sum.inl_ne_inr (β.injective e)
    have hrange : closure (range (collarHeight)) ⊆ Icc 0 (1 / 8) :=
      closure_minimal (by
        rintro _ ⟨s, rfl⟩
        exact ⟨(collarHeight_pos s).le, (collarHeight_lt s).le⟩) isClosed_Icc
    have h14 (s : ℝ) (hs : |s| ≤ 1 / 8) : 0 ≤ s + 1 / 4 := by
      have := (abs_le.mp hs).1
      linarith
    have hhalf (s s' : ℝ) (hs : 0 ≤ s) (h : s < s') :
        halfHeight (Real.toNNReal s) < halfHeight (Real.toNNReal s') :=
      strictMono_halfHeight ((Real.toNNReal_lt_toNNReal_iff (hs.trans_lt h)).mpr h)
    obtain ⟨x, rfl⟩ := β.surjective a
    rcases x with y | y
    · let J : Set ℝ := Ico 0 (1 / 8)
      have hJ01 (t : J) : t.1 ∈ Icc (0 : ℝ) 1 := ⟨t.2.1, t.2.2.le.trans (by norm_num)⟩
      let pt : C((g₀ ⁻¹' zeroSection ξ) × J, Z.total) :=
        ⟨fun z => Z.bottomPoint (b₀ z.1) z.2.1 z.2.2.1 z.2.2.2.le,
          Continuous.subtype_mk ((continuous_subtype_val.comp
            (b₀.continuous.comp continuous_fst)).prodMk
              (continuous_subtype_val.comp continuous_snd)) _⟩
      have hpt : IsOpenEmbedding pt := by
        let O : Set Z.total := {w | Z.level w < 1 / 8}
        have hO : IsOpen O := isOpen_lt Z.level.continuous continuous_const
        have hmemO (w : O) : (w.1.1.1).1 ∈ g₀ ⁻¹' zeroSection ξ :=
          (Z.mem_bottom w.1.1.1 w.1.1.2 (show Z.level w.1 < 1 / 8 from w.2).le).mp w.1.2.1
        let h : (g₀ ⁻¹' zeroSection ξ) × J ≃ₜ O :=
          { toFun := fun z => ⟨pt z, z.2.2.2⟩
            invFun := fun w => (⟨(w.1.1.1).1, hmemO w⟩, ⟨Z.level w.1, w.1.2.2.2.1, w.2⟩)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := pt.continuous.subtype_mk _
            continuous_invFun := by
              refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
              · exact continuous_subtype_val.comp (continuous_fst.comp
                  (continuous_subtype_val.comp continuous_subtype_val))
              · exact Z.level.continuous.comp continuous_subtype_val }
        exact hO.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding
      have hτc : Continuous fun s : NNReal =>
          (⟨halfHeight s, halfHeight_nonneg s, halfHeight_lt s⟩ : J) :=
        continuous_halfHeight.subtype_mk _
      let τ : C(NNReal, J) := ⟨_, hτc⟩
      have hτ : IsOpenEmbedding τ := by
        let h : NNReal ≃ₜ J :=
          { toFun := τ
            invFun := fun t => halfHeightInverse t.1
            left_inv := halfHeightInverse_halfHeight
            right_inv := fun t => Subtype.ext (halfHeight_halfHeightInverse t.2.1 t.2.2)
            continuous_toFun := hτc
            continuous_invFun := by
              refine continuous_real_toNNReal.comp (Continuous.div
                (continuous_const.mul continuous_subtype_val)
                (continuous_const.sub (continuous_const.mul continuous_subtype_val)) fun t => ?_)
              have := t.2.2
              exact (show (0 : ℝ) < 1 - 8 * t.1 by linarith).ne' }
        exact h.isOpenEmbedding
      refine collar_local_condition G g₀ h₀ o₀ hp₀ hν o hoframe Z.boundary j hj o' hjo J
        (convex_Ico _ _) 0 pt hpt (fun y t => ?_) (fun y t h => rfl)
        (fun x t ht => hG₀ x t ht.2.le) τ hτ (fun s hs => ?_) ⟨collarHeight, continuous_collarHeight⟩
        isOpenEmbedding_collarHeight strictMono_collarHeight
        (fun s => ⟨(collarHeight_pos s).le, collarHeight_lt s⟩)
        (fun s => (collarHeight_pos s).ne') halfHeight_quarter.symm i₀ hi₀ (fun y => ?_)
        (ContinuousMap.id _) (punctureMap_id _) 1 (localDegree_id _) isUnit_one (fun _ => rfl)
        (fun s hs hs0 y hy => ?_) Γ₀ hΓ₀ (fun x t ht hx => hΓ₀m x t (hrange ht).2 hx) ?_
        (fun x t ht hxt hx => ?_) m hm (fun y => ?_) y
      · change t.1 = 0 ∨ t.1 = 1 ↔ t.1 = 0
        refine ⟨fun h => h.resolve_right fun h1 => ?_, Or.inl⟩
        have := t.2.2
        rw [h1] at this
        norm_num at this
      · exact strictMono_halfHeight.injective (hs.trans halfHeight_zero.symm)
      · refine Subtype.ext (Prod.ext rfl ?_)
        exact halfHeight_zero.symm
      · change 0 < (halfHeight (Real.toNNReal (s + 1 / 4)) - collarHeight 0) *
          (collarHeight (y 0) - collarHeight 0)
        rw [hy, ← halfHeight_quarter]
        rcases hs0.lt_or_gt with h | h
        · refine mul_pos_of_neg_of_neg (sub_neg.mpr (hhalf _ _ (h14 s hs) (by linarith)))
            (sub_neg.mpr ?_)
          rw [halfHeight_quarter]
          exact strictMono_collarHeight h
        · refine mul_pos (sub_pos.mpr (hhalf _ _ (by norm_num) (by linarith))) (sub_pos.mpr ?_)
          rw [halfHeight_quarter]
          exact strictMono_collarHeight h
      · exact (Metric.isBounded_Icc (0 : ℝ) (1 / 8)).subset (subset_closure.trans hrange)
      · obtain ⟨s, rfl⟩ := ht
        exact hΓ₀ν x _ (show collarHeight s < 1 / 4 from
          (collarHeight_lt s).trans (by norm_num)) hxt hx
      · rw [hsplit, pointClass_push_of_notMem d i₁ m₁ hmi₁ (i₀ y)
          (fun ⟨z, e⟩ => hdisj y z e.symm), sub_zero, one_smul,
          pointClass_push d i₀ hi₀.injective m₀ hm₀ hmi₀ y, hpm₀]
    · let J : Set ℝ := Ioc (7 / 8) 1
      let pt : C((g₁ ⁻¹' zeroSection ξ) × J, Z.total) :=
        ⟨fun z => Z.topPoint (b₁ z.1) z.2.1 z.2.2.1.le z.2.2.2,
          Continuous.subtype_mk ((continuous_subtype_val.comp
            (b₁.continuous.comp continuous_fst)).prodMk
              (continuous_subtype_val.comp continuous_snd)) _⟩
      have hpt : IsOpenEmbedding pt := by
        let O : Set Z.total := {w | 7 / 8 < Z.level w}
        have hO : IsOpen O := isOpen_lt continuous_const Z.level.continuous
        have hmemO (w : O) : (w.1.1.1).1 ∈ g₁ ⁻¹' zeroSection ξ :=
          (Z.mem_top w.1.1.1 w.1.1.2 (show 7 / 8 < Z.level w.1 from w.2).le).mp w.1.2.1
        let h : (g₁ ⁻¹' zeroSection ξ) × J ≃ₜ O :=
          { toFun := fun z => ⟨pt z, z.2.2.1⟩
            invFun := fun w => (⟨(w.1.1.1).1, hmemO w⟩, ⟨Z.level w.1, w.2, w.1.2.2.2.2⟩)
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl
            continuous_toFun := pt.continuous.subtype_mk _
            continuous_invFun := by
              refine Continuous.prodMk (Continuous.subtype_mk ?_ _) (Continuous.subtype_mk ?_ _)
              · exact continuous_subtype_val.comp (continuous_fst.comp
                  (continuous_subtype_val.comp continuous_subtype_val))
              · exact Z.level.continuous.comp continuous_subtype_val }
        exact hO.isOpenEmbedding_subtypeVal.comp h.isOpenEmbedding
      have hmemJ (s : NNReal) : 1 - halfHeight s ∈ J := by
        have h1 := halfHeight_lt s
        have h2 := halfHeight_nonneg s
        exact ⟨by linarith, by linarith⟩
      have hτc : Continuous fun s : NNReal => (⟨1 - halfHeight s, hmemJ s⟩ : J) :=
        (continuous_const.sub continuous_halfHeight).subtype_mk _
      let τ : C(NNReal, J) := ⟨_, hτc⟩
      have hτ : IsOpenEmbedding τ := by
        let h : NNReal ≃ₜ J :=
          { toFun := τ
            invFun := fun t => halfHeightInverse (1 - t.1)
            left_inv := fun s => by
              change halfHeightInverse (1 - (1 - halfHeight s)) = s
              rw [sub_sub_cancel]
              exact halfHeightInverse_halfHeight s
            right_inv := fun t => by
              refine Subtype.ext ?_
              change 1 - halfHeight (halfHeightInverse (1 - t.1)) = t.1
              have h1 := t.2.1
              have h2 := t.2.2
              rw [halfHeight_halfHeightInverse (by linarith) (by linarith), sub_sub_cancel]
            continuous_toFun := hτc
            continuous_invFun := by
              have hc : Continuous fun t : J => 1 - t.1 :=
                continuous_const.sub continuous_subtype_val
              refine continuous_real_toNNReal.comp (Continuous.div
                (continuous_const.mul hc) (continuous_const.sub (continuous_const.mul hc))
                fun t => ?_)
              have := t.2.1
              exact (show (0 : ℝ) < 1 - 8 * (1 - t.1) by linarith).ne' }
        exact h.isOpenEmbedding
      let θ : C(ℝ, ℝ) := ⟨fun s => 1 - collarHeight (-s),
        continuous_const.sub (continuous_collarHeight.comp continuous_neg)⟩
      have hθ : IsOpenEmbedding θ :=
        (Homeomorph.subLeft (1 : ℝ)).isOpenEmbedding.comp
          (isOpenEmbedding_collarHeight.comp (Homeomorph.neg ℝ).isOpenEmbedding)
      have hθm : StrictMono θ := fun a b h => by
        have := strictMono_collarHeight (neg_lt_neg h)
        change 1 - collarHeight (-a) < 1 - collarHeight (-b)
        linarith
      have hθJ (s : ℝ) : θ s ∈ J := by
        have h1 := collarHeight_lt (-s)
        have h2 := collarHeight_pos (-s)
        change 1 - collarHeight (-s) ∈ J
        exact ⟨by linarith, by linarith⟩
      refine collar_local_condition G g₁ h₁ o₁ hp₁ hν o hoframe Z.boundary j hj o' hjo J
        (convex_Ioc _ _) 1 pt hpt (fun y t => ?_) (fun y t h => rfl)
        (fun x t ht => hG₁ x t ht.1.le) τ hτ (fun s hs => ?_) θ hθ hθm hθJ
        (fun s => ?_) ?_ i₁ hi₁ (fun y => ?_) (reflectFirst d) (punctureMap_reflectFirst d) (-1)
        (localDegree_reflectFirst d) isUnit_one.neg (fun y => Fin.tail_cons _ _)
        (fun s hs hs0 y hy => ?_) Γ₁ hΓ₁ (fun x t ht hx => ?_) ?_ (fun x t ht hxt hx => ?_)
        m hm (fun y => ?_) y
      · change t.1 = 0 ∨ t.1 = 1 ↔ t.1 = 1
        refine ⟨fun h => h.resolve_left fun h0 => ?_, Or.inr⟩
        have := t.2.1
        rw [h0] at this
        norm_num at this
      · have h : halfHeight s = 0 := by
          have h' : 1 - halfHeight s = 1 := hs
          linarith
        exact strictMono_halfHeight.injective (h.trans halfHeight_zero.symm)
      · have := collarHeight_pos (-s)
        change 1 - collarHeight (-s) ≠ 1
        exact ne_of_lt (by linarith)
      · change 1 - collarHeight (-0) = 1 - halfHeight (Real.toNNReal (0 + 1 / 4))
        rw [neg_zero, halfHeight_quarter]
      · refine Subtype.ext (Prod.ext rfl ?_)
        change (1 : ℝ) = 1 - halfHeight 0
        rw [halfHeight_zero, sub_zero]
      · have hR0 : reflectFirst d y 0 = -(y 0) := rfl
        change 0 < (1 - halfHeight (Real.toNNReal (s + 1 / 4)) - (1 - collarHeight (-0))) *
          (1 - collarHeight (-(reflectFirst d y 0)) - (1 - collarHeight (-0)))
        rw [hR0, neg_neg, hy, neg_zero, sub_sub_sub_cancel_left, sub_sub_sub_cancel_left,
          ← halfHeight_quarter]
        rcases hs0.lt_or_gt with h | h
        · refine mul_pos (sub_pos.mpr (hhalf _ _ (h14 s hs) (by linarith))) (sub_pos.mpr ?_)
          rw [halfHeight_quarter]
          exact strictMono_collarHeight h
        · refine mul_pos_of_neg_of_neg (sub_neg.mpr (hhalf _ _ (by norm_num) (by linarith)))
            (sub_neg.mpr ?_)
          rw [halfHeight_quarter]
          exact strictMono_collarHeight h
      · have h : closure (range θ) ⊆ Icc (7 / 8) 1 :=
          closure_minimal (by
            rintro _ ⟨s, rfl⟩
            exact ⟨(hθJ s).1.le, (hθJ s).2⟩) isClosed_Icc
        exact hΓ₁m x t (h ht).1 hx
      · exact (Metric.isBounded_Icc (7 / 8 : ℝ) 1).subset (by
          rintro _ ⟨s, rfl⟩
          exact ⟨(hθJ s).1.le, (hθJ s).2⟩)
      · obtain ⟨s, rfl⟩ := ht
        refine hΓ₁ν x _ ?_ hxt hx
        have := (hθJ s).1
        exact lt_trans (by norm_num) this
      · rw [hsplit, pointClass_push_of_notMem d i₀ m₀ hmi₀ (i₁ y)
          (fun ⟨z, e⟩ => hdisj z y e), zero_sub, neg_smul, one_smul,
          pointClass_push d i₁ hi₁.injective m₁ hm₁ hmi₁ y, hpm₁]
  obtain ⟨D, hDm, -⟩ := Z.collar.exists_collaredFundamentalCycle_of_halfSpaces_of_compatible
    Z.isClosed_boundary d oW hoW hoWg m hm univ dense_univ hlocal
  let F : C(Z.total, X) :=
    ⟨fun w => (hν.value (ν.bundle.sectionMap (Φ ⟨w.1, w.2.1⟩))).2,
      continuous_snd.comp (hν.continuous_value.comp (ν.bundle.sectionMap.continuous.comp
        (Φ.continuous.comp (continuous_subtype_val.subtype_mk _))))⟩
  have hF (g : C(Fin (d + k) → ℝ, MicrobundleThomSpace ξ))
      {νg : NormalMicrobundle (g ⁻¹' zeroSection ξ) k} (h : ThomTransverse g νg)
      (y : g ⁻¹' zeroSection ξ) (w : Z.total)
      (hw : G (cylinderCoordinates d k (w.1.1.1, w.1.2)) = g y.1) :
      F w = (h.value (νg.bundle.sectionMap y)).2 := by
    have e : hν.value (ν.bundle.sectionMap (Φ ⟨w.1, w.2.1⟩)) =
        h.value (νg.bundle.sectionMap y) := by
      refine (isOpenEmbedding_of ξ).injective ?_
      rw [hν.of_value, h.of_value, ν.section_eq, νg.section_eq]
      exact hw
    exact congrArg Prod.snd e
  refine ⟨Z.total, inferInstance, inferInstance, inferInstance, inferInstance, Z.boundary,
    inferInstance, Z.collar, β, m₀, hm₀, m₁, hm₁, D, F, hpm₀, hpm₁, hDm,
    fun y => hF g₀ h₀ y _ (hG₀ y.1 0 (by norm_num)),
    fun y => hF g₁ h₁ y _ (hG₁ y.1 1 (by norm_num))⟩

end Cylinder

end Novikov
