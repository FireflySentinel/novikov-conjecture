module

public import Novikov.HomotopySphere.OddSurgery.Wu.Main
public import Novikov.HomotopySphere.OddSurgery.Wu.Thickening
public import Novikov.HomotopySphere.OddSurgery.Parity.Boundary
public import Novikov.HomotopySphere.OddSurgery.Parity.Trace
public import Novikov.WallSurgery.Normal.Basic

@[expose] public section

noncomputable section

open Set Function Metric Topology OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open Novikov.LefschetzDuality
open scoped Manifold ContDiff unitInterval

namespace Novikov.HomotopySphere.OddSurgery.Wu

open SmoothCobordism (closedModel cobordismModel CompactManifold RelativeCobordism)
open WallSurgery.Normal (ProjectionBundle StableFraming)

universe u

local notation "F" => ZMod 2

lemma exists_compact_core {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X] {n : ℕ}
    {A : Set X} (h : IsCollaredManifold n A) (hA : A.Nonempty) :
    IsClosed A ∧ ∃ C : Set (Aᶜ : Set X), IsCompact C ∧ (interior C).Nonempty ∧
      ∃ hsub : A ⊆ (Subtype.val '' C)ᶜ, (inducedMap F (⟨inclusion hsub,
        continuous_inclusion hsub⟩ : C(A, ((Subtype.val '' C)ᶜ : Set X)))).QuasiIso := by
  obtain ⟨c, hc, hc0, hop⟩ := h.collar
  have hrange : A = c '' {p | p.2 = 0} := by
    ext x
    constructor
    · exact fun hx => ⟨(⟨x, hx⟩, 0), rfl, hc0 _⟩
    · rintro ⟨⟨a, t⟩, ht, rfl⟩
      change t = 0 at ht
      rw [ht, hc0]
      exact a.2
  have hAc : IsClosed A := hrange ▸ hc.isClosedMap _ (isClosed_eq continuous_snd continuous_const)
  refine ⟨hAc, ?_⟩
  have hopen (V : Set (A × I)) (hV : IsOpen V) (hV1 : V ⊆ {p | (p.2 : ℝ) < 1}) :
      IsOpen (c '' V) := by
    obtain ⟨O, hO, hOV⟩ := hc.isEmbedding.isInducing.isOpen_iff.1 hV
    have e : c '' V = O ∩ c '' {p | (p.2 : ℝ) < 1} := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨show p ∈ c ⁻¹' O from hOV ▸ hp, p, hV1 hp, rfl⟩
      · rintro ⟨hx, p, -, rfl⟩
        exact ⟨p, hOV ▸ hx, rfl⟩
    exact e ▸ hO.inter hop
  have ht : Continuous fun p : A × I => (p.2 : ℝ) := continuous_subtype_val.comp continuous_snd
  let Vh : Set (A × I) := {p | (p.2 : ℝ) < 1 / 2}
  let B : Set X := c '' Vh
  have hBo : IsOpen B := hopen Vh (isOpen_lt ht continuous_const) fun p (hp : (p.2 : ℝ) < 1 / 2) =>
    show (p.2 : ℝ) < 1 by linarith
  have hAB : A ⊆ B := fun x hx => ⟨(⟨x, hx⟩, 0), show ((0 : I) : ℝ) < 1 / 2 by norm_num, hc0 _⟩
  have hsubc : Bᶜ ⊆ Aᶜ := compl_subset_compl.2 hAB
  let C : Set (Aᶜ : Set X) := Subtype.val ⁻¹' Bᶜ
  have hCB : Subtype.val '' C = Bᶜ := by
    rw [image_preimage_eq_inter_range, Subtype.range_val, inter_eq_left.2 hsubc]
  have hsub : A ⊆ (Subtype.val '' C)ᶜ := by
    rw [hCB, compl_compl]
    exact hAB
  refine ⟨C, ?_, ?_, hsub, ?_⟩
  · rw [Subtype.isCompact_iff, hCB]
    exact hBo.isClosed_compl.isCompact
  · let S : Set X := c '' {p | 1 / 2 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}
    have hSo : IsOpen S := hopen _ ((isOpen_lt continuous_const ht).inter
      (isOpen_lt ht continuous_const)) fun p hp => hp.2
    have hSC : S ⊆ Bᶜ := by
      rintro x ⟨p, hp, rfl⟩ ⟨q, hq, e⟩
      rw [hc.injective e] at hq
      have h1 : 1 / 2 < (p.2 : ℝ) := hp.1
      have h2 : (p.2 : ℝ) < 1 / 2 := hq
      linarith
    obtain ⟨a, ha⟩ := hA
    let t : I := ⟨3 / 4, by norm_num, by norm_num⟩
    have hmem : c (⟨a, ha⟩, t) ∈ S := ⟨_, ⟨show (1 / 2 : ℝ) < 3 / 4 by norm_num,
      show (3 / 4 : ℝ) < 1 by norm_num⟩, rfl⟩
    refine ⟨⟨c (⟨a, ha⟩, t), hsubc (hSC hmem)⟩, ?_⟩
    exact interior_maximal (show Subtype.val ⁻¹' S ⊆ C from fun x hx => hSC hx)
      (hSo.preimage continuous_subtype_val) hmem
  · have e : (Subtype.val '' C)ᶜ = B := by rw [hCB, compl_compl]
    let E := hc.isEmbedding.toHomeomorph
    have hmem (x : ((Subtype.val '' C)ᶜ : Set X)) : x.1 ∈ range c := by
      obtain ⟨p, -, hp⟩ := e.subset x.2
      exact ⟨p, hp⟩
    let pre : C(((Subtype.val '' C)ᶜ : Set X), A × I) :=
      ⟨fun x => E.symm ⟨x.1, hmem x⟩,
        E.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
    have hpre (x : ((Subtype.val '' C)ᶜ : Set X)) : c (pre x) = x.1 :=
      congrArg Subtype.val (E.apply_symm_apply ⟨x.1, hmem x⟩)
    have hlt (x : ((Subtype.val '' C)ᶜ : Set X)) : ((pre x).2 : ℝ) < 1 / 2 := by
      obtain ⟨p, hp, hpx⟩ := e.subset x.2
      rw [hc.injective ((hpre x).trans hpx.symm)]
      exact hp
    let r : C(((Subtype.val '' C)ᶜ : Set X), A) := (ContinuousMap.fst).comp pre
    refine Homology.quasiIso_of_homotopy_inverse F _ r ?_ ?_
    · have h : r.comp ⟨inclusion hsub, continuous_inclusion hsub⟩ = ContinuousMap.id A := by
        refine ContinuousMap.ext fun a => ?_
        have h1 : pre (inclusion hsub a) = (a, 0) :=
          hc.injective ((hpre _).trans (hc0 a).symm)
        exact congrArg Prod.fst h1
      rw [h]
    · have hm (s : I) (x : ((Subtype.val '' C)ᶜ : Set X)) :
          c ((pre x).1, s * (pre x).2) ∈ (Subtype.val '' C)ᶜ := by
        refine e.superset ⟨_, ?_, rfl⟩
        change (s : ℝ) * ((pre x).2 : ℝ) < 1 / 2
        exact (mul_le_of_le_one_left (pre x).2.2.1 s.2.2).trans_lt (hlt x)
      refine ⟨{ toFun := fun q => ⟨_, hm q.1 q.2⟩
                continuous_toFun := ?_
                map_zero_left := fun x => Subtype.ext ?_
                map_one_left := fun x => Subtype.ext ?_ }⟩
      · have hp : Continuous fun q : I × ((Subtype.val '' C)ᶜ : Set X) => pre q.2 :=
          pre.continuous.comp continuous_snd
        exact (hc.continuous.comp ((continuous_fst.comp hp).prodMk
          (continuous_fst.mul (continuous_snd.comp hp)))).subtype_mk _
      · change c ((pre x).1, 0 * (pre x).2) = ((pre x).1 : X)
        rw [zero_mul]
        exact hc0 _
      · change c ((pre x).1, 1 * (pre x).2) = x.1
        rw [one_mul]
        exact hpre x

lemma small_of_duality {X : Type u} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [PathConnectedSpace X] {n : ℕ} {A : Set X} (h : IsCollaredManifold n A)
    {z : Chains ℤ X (n + 1)} (hz : IsFundamentalChain A n z) : Small A (n + 1) := by
  obtain ⟨D, -⟩ := exists_lefschetzDuality_absolute F h hz (n + 1) 0 (by omega)
  obtain ⟨x₀⟩ := (PathConnectedSpace.nonempty : Nonempty X)
  have hconst (φ : compactCocycles F (∅ : Set X) 0) :
      φ.1 = 0 ∨ φ.1 = linearExtend fun _ => (1 : F) := by
    have hδ : coboundary F 0 φ.1 = 0 := LinearMap.mem_ker.1 φ.2.2
    have hval (s : SingularSimplex X 0) :
        φ.1 (generator s) = φ.1 (Endpoints.pointChain F x₀) := by
      have h1 := LinearMap.congr_fun hδ (Endpoints.pathChain F
        (PathConnectedSpace.somePath x₀ (s (vertex 0))))
      change φ.1 (boundary F 0 (Endpoints.pathChain F _)) = 0 at h1
      rw [Endpoints.boundary_pathChain, map_sub, sub_eq_zero] at h1
      rw [← h1]
      exact congrArg (fun t => φ.1 (generator t)) (Endpoints.simplex_zero_eq_const s)
    have h01 : ∀ a : F, a = 0 ∨ a = 1 := by decide
    rcases h01 (φ.1 (Endpoints.pointChain F x₀)) with h0 | h0
    · exact Or.inl (Chains.hom_ext fun s => (hval s).trans h0)
    · refine Or.inr (Chains.hom_ext fun s => ?_)
      rw [linearExtend_generator]
      exact (hval s).trans h0
  have htwo (a b : CompactCohomology F (∅ : Set X) 0) : a = 0 ∨ b = 0 ∨ a = b := by
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rcases hconst φ with hφ | hφ
    · refine Or.inl ?_
      rw [show φ = 0 from Subtype.ext hφ]
      rfl
    rcases hconst ψ with hψ | hψ
    · refine Or.inr (Or.inl ?_)
      rw [show ψ = 0 from Subtype.ext hψ]
      rfl
    · exact Or.inr (Or.inr (by rw [show φ = ψ from Subtype.ext (hφ.trans hψ.symm)]))
  intro x hx y hy
  have hx' : (supportedComplex F A).projection.f (n + 1) x ∈
      (Relative.complex F A).cycles (n + 1) := (supportedComplex F A).projection_mem_cycles.2 hx
  have hy' : (supportedComplex F A).projection.f (n + 1) y ∈
      (Relative.complex F A).cycles (n + 1) := (supportedComplex F A).projection_mem_cycles.2 hy
  have hbd (w : Chains F X (n + 1)) (hw : (supportedComplex F A).projection.f (n + 1) w ∈
      (Relative.complex F A).boundaries (n + 1)) : w ∈ boundaries A (n + 1) := by
    obtain ⟨e, he⟩ := (supportedComplex F A).projection_mem_boundaries.1 hw
    exact mem_boundaries.2 ⟨e, _, he, add_sub_cancel _ _⟩
  let α := (Relative.complex F A).cycleClass _ hx'
  let β := (Relative.complex F A).cycleClass _ hy'
  rcases htwo (D.symm α) (D.symm β) with h1 | h1 | h1
  · refine Or.inl (hbd x (((Relative.complex F A).cycleClass_eq_zero_iff hx').1 ?_))
    exact D.symm.map_eq_zero_iff.1 h1
  · refine Or.inr (Or.inl (hbd y (((Relative.complex F A).cycleClass_eq_zero_iff hy').1 ?_)))
    exact D.symm.map_eq_zero_iff.1 h1
  · refine Or.inr (Or.inr (hbd _ ?_))
    have h2 := ((Relative.complex F A).cycleClass_eq_iff hx' hy').1 (D.symm.injective h1)
    exact Eq.mpr (congrArg (· ∈ (Relative.complex F A).boundaries (n + 1)) (map_sub _ _ _)) h2

theorem vanishing_cobordism {m : ℕ}
    {V V' : CompactManifold.{u} (manifoldModel (2 * (m + 2) + 1))}
    {B : CompactManifold.{u} (closedModel (2 * (m + 2)))} (c : RelativeCobordism V V' B)
    [SimplyConnectedSpace c.total] [Nonempty V] (η : ProjectionBundle c.total) (n : ℕ)
    (ha : η.amb = 0) (hr : η.rank = 0)
    (Gs : StableFraming (cobordismModel (2 * (m + 2) + 1)) η n) :
    Vanishing (Parity.cobordismBoundary c) (m + 3) (m + 3) := by
  have : Subsingleton (Fin η.amb → ℝ) := by
    rw [ha]
    infer_instance
  have : Subsingleton (Fin η.rank → ℝ) := by
    rw [hr]
    infer_instance
  have hcol : IsCollaredManifold (2 * (m + 2) + 1) (Parity.cobordismBoundary c) :=
    Parity.isCollaredManifold_boundary_cobordism (m := 2 * (m + 2)) c.total
  obtain ⟨z, hz⟩ := Parity.exists_isFundamentalChain_of_simplyConnected hcol
  have hsmall : Small (Parity.cobordismBoundary c) (2 * (m + 2) + 2) := small_of_duality hcol hz
  have hne : (Parity.cobordismBoundary c).Nonempty := by
    obtain ⟨v⟩ := (inferInstance : Nonempty V)
    refine ⟨c.lower v, ?_⟩
    rw [Parity.cobordismBoundary, c.boundary_total]
    exact Or.inl (Or.inl (mem_range_self v))
  obtain ⟨hAc, C, hC, hCi, hsub, hq⟩ := exists_compact_core hcol hne
  let J := cobordismModel (2 * (m + 2) + 1)
  let G (x : c.total) : (TangentSpace J x × (Fin n → ℝ)) →L[ℝ]
      ((Fin (2 * (m + 2) + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin n → ℝ) :=
    ((ContinuousLinearMap.fst ℝ _ _).prod ((ContinuousLinearMap.snd ℝ _ (Fin n → ℝ)).comp
      (ContinuousLinearMap.snd ℝ _ _))).comp
      ((show (TangentSpace J x × (Fin η.amb → ℝ) × (Fin n → ℝ)) →L[ℝ]
          ((Fin (2 * (m + 2) + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) × (Fin η.rank → ℝ) ×
            (Fin n → ℝ) from Gs.toFun x).comp
        ((ContinuousLinearMap.fst ℝ (TangentSpace J x) (Fin n → ℝ)).prod
          ((0 : (TangentSpace J x × (Fin n → ℝ)) →L[ℝ] (Fin η.amb → ℝ)).prod
            (ContinuousLinearMap.snd ℝ (TangentSpace J x) (Fin n → ℝ)))))
  have hGc : Continuous fun p : TangentBundle J c.total × (Fin n → ℝ) =>
      G p.1.proj (p.1.2, p.2) := by
    have h : Continuous fun p : TangentBundle J c.total × (Fin n → ℝ) =>
        Gs.toFun p.1.proj (p.1.2, (0 : Fin η.amb → ℝ), p.2) :=
      Gs.continuous.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd))
    exact (continuous_fst.comp h).prodMk (continuous_snd.comp (continuous_snd.comp h))
  have hGb (x : c.total) : Bijective (G x) := by
    have b := Gs.bijOn x
    constructor
    · intro p q hpq
      obtain ⟨h1, h2⟩ := Prod.mk.inj hpq
      have h3 : Gs.toFun x (p.1, (0 : Fin η.amb → ℝ), p.2) = Gs.toFun x (q.1, 0, q.2) :=
        Prod.ext h1 (Prod.ext (Subsingleton.elim (α := Fin η.rank → ℝ) _ _) h2)
      have h4 := b.injOn (Subsingleton.elim (α := Fin η.amb → ℝ) _ _)
        (Subsingleton.elim (α := Fin η.amb → ℝ) _ _) h3
      exact Prod.ext (congrArg Prod.fst h4 :) (congrArg (fun t => t.2.2) h4 :)
    · intro y
      obtain ⟨p, -, hp⟩ := b.surjOn (mem_univ ((y.1, (0 : Fin η.rank → ℝ), y.2)))
      have hp' : (p.1, (0 : Fin η.amb → ℝ), p.2.2) = p :=
        Prod.ext rfl (Prod.ext (Subsingleton.elim (α := Fin η.amb → ℝ) _ _) rfl)
      refine ⟨(p.1, p.2.2), ?_⟩
      change ((Gs.toFun x (p.1, (0 : Fin η.amb → ℝ), p.2.2)).1,
        (Gs.toFun x (p.1, (0 : Fin η.amb → ℝ), p.2.2)).2.2) = y
      rw [hp', hp]
  obtain ⟨K, M, f, hM, hf⟩ := exists_thickening J hAc G hGc hGb
  have hdim : Module.finrank ℝ ((Fin (2 * (m + 2) + 1) → ℝ) × EuclideanSpace ℝ (Fin 1)) =
      2 * (m + 2) + 2 := by
    rw [Module.finrank_prod, Module.finrank_fin_fun, finrank_euclideanSpace_fin]
  exact vanishing_of_thickening (ι := ⟨Subtype.val, continuous_subtype_val⟩)
    hAc.isOpen_compl.isOpenEmbedding_subtypeVal hC hCi hsub hq (k := m + 2) (K := K) (M := M)
    (by rw [← hM, hdim]) hsmall hf

end Novikov.HomotopySphere.OddSurgery.Wu
