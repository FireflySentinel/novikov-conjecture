module

public import Novikov.WallSurgery.Odd.LagrangianCellsSheets
public import Novikov.WallSurgery.Even.Degree
public import OAI.Topology.SingularHomology.Excision

@[expose] public section

noncomputable section

open Set Function Metric Topology
open OAI.Topology.SingularHomology OAI.Topology.SingularHomology.Chains
open OAI.Topology.SingularHomology.BarycentricSubdivision (subdivide homotopyOp iterate)
open scoped Manifold ContDiff

namespace Novikov.WallSurgery.Odd

open Novikov.Wall Novikov.LefschetzDuality
open Novikov.WallSurgery.Normal
open Novikov.WallSurgery.Even (UniversalCover Cover sphereClass twistedCap twistRelations)
open Novikov.SmoothCobordism (HandleSphere)
open Novikov.HomotopySphere.OddSurgery (Ambient)

universe u

section Subdivision

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem homotopyOp_push (g : C(X, Y)) (n : ℕ) (x : Chains ℤ X n) :
    homotopyOp ℤ n (push ℤ g n x) = push ℤ g (n + 1) (homotopyOp ℤ n x) := by
  refine DFunLike.congr_fun (show (homotopyOp ℤ n).comp (push ℤ g n) =
    (push ℤ g (n + 1)).comp (homotopyOp ℤ n) from hom_ext fun t => ?_) x
  let c := BarycentricSubdivision.contractions.homotopyChains
    (BarycentricSubdivision.identityChains ℤ) (BarycentricSubdivision.subdividedChains ℤ) n
  rw [LinearMap.comp_apply, LinearMap.comp_apply, push_generator]
  change BarycentricSubdivision.realization.evaluate c (generator (g.comp t)) =
    push ℤ g (n + 1) (BarycentricSubdivision.realization.evaluate c (generator t))
  rw [CosemisimplicialSpace.Realization.evaluate_generator,
    CosemisimplicialSpace.Realization.evaluate_generator, push_comp]
  rfl

theorem iterate_boundary (N n : ℕ) (x : Chains ℤ X (n + 1)) :
    boundary ℤ n (iterate ℤ N (n + 1) x) = iterate ℤ N n (boundary ℤ n x) := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [BarycentricSubdivision.iterate_succ, BarycentricSubdivision.iterate_succ, ← ih]
    exact ((BarycentricSubdivision.chainMap ℤ).comm n _).symm

theorem iterate_mem_supportedIn (S : Set X) (N n : ℕ) {x : Chains ℤ X n}
    (hx : x ∈ supportedIn ℤ S n) : iterate ℤ N n x ∈ supportedIn ℤ S n := by
  induction N with
  | zero => exact hx
  | succ N ih =>
    rw [BarycentricSubdivision.iterate_succ]
    exact BarycentricSubdivision.subdivide_supported ℤ S n ih

end Subdivision

section Cap

variable {π : Type} [Group π] {E : Type u} [TopologicalSpace E] [MulAction π E]
  [ContinuousConstSMul π E]

local notation "w" => (1 : π →* ℤˣ)

theorem mem_twistRelations_of_natural {m n : ℕ} (T : Chains ℤ E m →ₗ[ℤ] Chains ℤ E n)
    (hT : ∀ (g : π) x, T (push ℤ (translate π g) m x) = push ℤ (translate π g) n (T x))
    {x : Chains ℤ E m} (hx : x ∈ twistRelations (E := E) w m) : T x ∈ twistRelations (E := E) w n := by
  refine Submodule.span_induction (p := fun y _ => T y ∈ twistRelations (E := E) w n) ?_
    (by rw [map_zero]; exact zero_mem _) (fun a b _ _ ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun a y _ hy => by rw [map_smul]; exact Submodule.smul_mem _ _ hy) hx
  rintro _ ⟨⟨g, c⟩, rfl⟩
  rw [map_sub, map_zsmul, hT]
  exact Submodule.subset_span ⟨(g, T c), rfl⟩

theorem exists_twistedCap_supported {U' V B : Set E} (hU : IsOpen U') (hV : IsOpen V)
    (hUV : U' ∪ V = univ) (hU' : ∀ g : π, MapsTo (translate π g) U' U') (p q n : ℕ)
    (h : p + q = n + 1) (τ : Chains ℤ E q →ₗ[ℤ] MonoidAlgebra ℤ π)
    (hτ : IsEquivariantCochain τ) (hd : τ ∘ₗ boundary ℤ q = 0)
    (hτV : ∀ c ∈ supportedIn ℤ V q, τ c = 0) (hτB : ∀ c ∈ supportedIn ℤ B q, τ c = 0)
    (x : Chains ℤ E (n + 1))
    (hx : boundary ℤ n x ∈ supportedIn ℤ B n ⊔ twistRelations (E := E) w n) :
    ∃ c ∈ supportedIn ℤ U' p, ∃ b, twistedCap w p q (n + 1) h τ x = c + boundary ℤ p b := by
  obtain ⟨a, ha, t, ht, hat⟩ := Submodule.mem_sup.1 hx
  have key : ∀ N, ∃ b, twistedCap w p q (n + 1) h τ x =
      twistedCap w p q (n + 1) h τ (iterate ℤ N (n + 1) x) + boundary ℤ p b := by
    intro N
    induction N with
    | zero => exact ⟨0, by rw [map_zero, add_zero]; rfl⟩
    | succ N ih =>
      obtain ⟨b, hb⟩ := ih
      let y := iterate ℤ N (n + 1) x
      have hy : boundary ℤ n y = iterate ℤ N n a + iterate ℤ N n t := by
        rw [← map_add, hat]
        exact iterate_boundary N n x
      have h0 : twistedCap w p q (n + 1) h τ (homotopyOp ℤ n (boundary ℤ n y)) = 0 := by
        rw [hy, map_add, map_add]
        have h1 : homotopyOp ℤ n (iterate ℤ N n a) ∈ supportedIn ℤ B (n + 1) :=
          BarycentricSubdivision.homotopyOp_supported ℤ B n (iterate_mem_supportedIn B N n ha)
        have h2 : homotopyOp ℤ n (iterate ℤ N n t) ∈ twistRelations (E := E) w (n + 1) :=
          mem_twistRelations_of_natural ((homotopyOp ℤ n).comp (iterate ℤ N n)) (fun g c => by
            rw [LinearMap.comp_apply, LinearMap.comp_apply,
              BarycentricSubdivision.iterate_push, homotopyOp_push]) ht
        rw [Novikov.WallSurgery.Even.twistedCap_eq_zero_of_supported w B p q (n + 1) h τ hτB h1,
          Novikov.WallSurgery.Even.twistedCap_eq_zero_of_twistRelations w p q (n + 1) h τ hτ h2,
          add_zero]
      have hsub : y = iterate ℤ (N + 1) (n + 1) x +
          (boundary ℤ (n + 1) (homotopyOp ℤ (n + 1) y) + homotopyOp ℤ n (boundary ℤ n y)) := by
        rw [← BarycentricSubdivision.homotopy_succ, BarycentricSubdivision.iterate_succ]
        exact (add_sub_cancel _ _).symm
      refine ⟨twistedCap w (p + 1) q (n + 1 + 1) (by omega) τ (homotopyOp ℤ (n + 1) y) + b, ?_⟩
      have e : twistedCap w p q (n + 1) h τ y =
          twistedCap w p q (n + 1) h τ (iterate ℤ (N + 1) (n + 1) x) +
            boundary ℤ p (twistedCap w (p + 1) q (n + 1 + 1) (by omega) τ
              (homotopyOp ℤ (n + 1) y)) := by
        conv_lhs => rw [hsub]
        rw [map_add, map_add, h0, add_zero,
          Novikov.WallSurgery.Even.twistedCap_boundary w p q (n + 1) h τ hd]
      rw [hb, e, map_add, add_assoc]
  have huv : x ∈ Excision.unionChains ℤ U' V (n + 1) := by
    change x ∈ supportedIn ℤ (U' ∪ V) (n + 1)
    rw [hUV]
    exact mem_supportedIn_univ x
  obtain ⟨N, hN⟩ := (Excision.eventually_mem_smallChains (R := ℤ) hU hV x huv).exists
  obtain ⟨u, hu, v, hv, huvx⟩ := Submodule.mem_sup.1
    ((Excision.smallChains_eq_sup ℤ U' V (n + 1)) ▸ hN)
  obtain ⟨b, hb⟩ := key N
  refine ⟨twistedCap w p q (n + 1) h τ u,
    Novikov.WallSurgery.Even.twistedCap_mem_supported w U' hU' p q (n + 1) h τ hu, b, ?_⟩
  rw [hb, ← huvx, map_add,
    Novikov.WallSurgery.Even.twistedCap_eq_zero_of_supported w V p q (n + 1) h τ hτV hv, add_zero]

end Cap

section Model

variable {D : Type} [TopologicalSpace D] [DiscreteTopology D] {k : ℕ}

def sheetCore (d : D) :
    C(HandleSphere (k + 1), (D × HandleSphere (k + 1)) × Ambient (k + 1)) :=
  (modelMap d).comp (coreSphere k)

theorem exists_model_cycle_decomposition (hk : 1 ≤ k)
    (c : Chains ℤ ((D × HandleSphere (k + 1)) × Ambient (k + 1)) k)
    (hc : c ∈ (singularComplex ℤ ((D × HandleSphere (k + 1)) × Ambient (k + 1))).cycles k) :
    ∃ n : D →₀ ℤ, ∃ e, c = n.sum (fun d m => m • push ℤ (sheetCore d) k (sphereChain k)) +
      boundary ℤ k e := by
  let M := (D × HandleSphere (k + 1)) × Ambient (k + 1)
  let pr : C(M, D × HandleSphere (k + 1)) := ContinuousMap.fst
  let j : C(D × HandleSphere (k + 1), M) :=
    ⟨fun s => (s, 0), continuous_id.prodMk continuous_const⟩
  have hj : (j.comp pr).Homotopic (ContinuousMap.id M) := by
    refine ⟨{
      toFun := fun x => (x.2.1, (x.1 : ℝ) • x.2.2)
      continuous_toFun := by
        exact (continuous_fst.comp continuous_snd).prodMk
          ((continuous_subtype_val.comp continuous_fst).smul (continuous_snd.comp continuous_snd))
      map_zero_left := fun y => Prod.ext rfl ?_
      map_one_left := fun y => Prod.ext rfl ?_ }⟩
    · change (0 : ℝ) • y.2 = 0
      rw [zero_smul]
    · change (1 : ℝ) • y.2 = y.2
      rw [one_smul]
  let y := (singularComplex ℤ M).cycleClass c hc
  have hy : y ∈ Submodule.span ℤ (range fun d : D =>
      Homology.map ℤ (sheetCore d) k (sphereClass k)) := by
    have e : Homology.map ℤ j k (Homology.map ℤ pr k y) = y := by
      rw [← LinearMap.comp_apply, ← Homology.map_comp, Homology.map_eq_of_homotopic ℤ hj,
        Homology.map_id, LinearMap.id_apply]
    rw [← e]
    refine Submodule.span_induction (p := fun v _ => Homology.map ℤ j k v ∈ Submodule.span ℤ
      (range fun d : D => Homology.map ℤ (sheetCore d) k (sphereClass k)))
      ?_ (by rw [map_zero]; exact Submodule.zero_mem _)
      (fun a b _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb)
      (fun n a _ ha => by rw [map_smul]; exact Submodule.smul_mem _ _ ha)
      (mem_span_slices k (Homology.map ℤ pr k y))
    intro v hv
    obtain ⟨d, z, rfl⟩ := mem_iUnion.1 hv
    obtain ⟨n, rfl⟩ := exists_zsmul_sphereClass_of_pos hk z
    rw [← LinearMap.comp_apply, ← Homology.map_comp,
      show j.comp (sliceMap d) = sheetCore d from rfl, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, rfl⟩)
  obtain ⟨n, hn⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
  let c' : Chains ℤ M k := n.sum fun d m => m • push ℤ (sheetCore d) k (sphereChain k)
  have hc' : c' ∈ (singularComplex ℤ M).cycles k :=
    Submodule.sum_mem _ fun d _ => zsmul_mem
      ((inducedMap ℤ (sheetCore d)).maps_cycles (sphereChain_spec k).1) _
  have hclass : (singularComplex ℤ M).cycleClass c' hc' = y := by
    rw [← hn]
    have e : (⟨c', hc'⟩ : (singularComplex ℤ M).cycles k) =
        n.sum fun d m => m • ⟨push ℤ (sheetCore d) k (sphereChain k),
          (inducedMap ℤ (sheetCore d)).maps_cycles (sphereChain_spec k).1⟩ := by
      refine Subtype.ext ?_
      refine Eq.symm ?_
      refine (map_finsuppSum ((singularComplex ℤ M).cycles k).subtype n _).trans ?_
      exact Finsupp.sum_congr fun _ _ => rfl
    change (singularComplex ℤ M).quotientMap k ⟨c', hc'⟩ = _
    rw [e, map_finsuppSum]
    refine Finsupp.sum_congr fun d _ => ?_
    rw [map_zsmul, map_sphereClass_eq_cycleClass]
    rfl
  obtain ⟨e, he⟩ : ∃ e : Chains ℤ M (k + 1), boundary ℤ k e = c - c' :=
    ((singularComplex ℤ M).cycleClass_eq_iff hc hc').1 hclass.symm
  exact ⟨n, e, by rw [he]; exact (add_sub_cancel _ _).symm⟩

end Model

section Sheets

variable {d k : ℕ} {Y : Type u} [TopologicalSpace Y] {A : Set Y}
  {U : UniversalCover (Multiplicative (Fin d → ℤ)) Y}
  {z : Chains ℤ U.space (2 * k + 1)} {ξ : ProjectionBundle Y} {ι : Type}
  [TopologicalSpace ι] [DiscreteTopology ι]

local notation "π" => Multiplicative (Fin d → ℤ)

variable (P : DegreeOneNormalMap.{u} (1 : Multiplicative (Fin d → ℤ) →* ℤˣ) U A ξ k z)
  (f : ι → FramedTube U P.map k)

theorem push_sheet_cycle_mem_range (hk : 1 ≤ k) (hf : P.IsTubeSystem f)
    (hfill : ∀ i, ∃ y : Chains ℤ U.space (k + 1), boundary ℤ k y =
      push ℤ (Cover.map U P.map) k (push ℤ (f i) k (push ℤ (coreSphere k) k (sphereChain k))))
    {c : Chains ℤ (Cover U P.map) k} (hc : c ∈ supportedIn ℤ (range (tubeSheets P f)) k)
    (hcc : c ∈ (singularComplex ℤ (Cover U P.map)).cycles k) :
    ∃ e, boundary ℤ k e = push ℤ (Cover.map U P.map) k c := by
  classical
  choose y hy using hfill
  let t := tubeSheets P f
  have ht := isOpenEmbedding_tubeSheets hf
  let h := ht.isEmbedding.toHomeomorph
  obtain ⟨c₁, hc₁⟩ := exists_chain_of_mem_supportedIn (range t) hc
  let s : C(range t, ((ι × π) × HandleSphere (k + 1)) × Ambient (k + 1)) :=
    ⟨h.symm, h.symm.continuous⟩
  let c₀ := push ℤ s k c₁
  have hts : t.comp s = Chains.inclusion (range t) :=
    ContinuousMap.ext fun x => congrArg Subtype.val (h.apply_symm_apply x)
  have hc₀ : push ℤ t k c₀ = c := by
    rw [push_comp, hts, hc₁]
  have hcc₀ : c₀ ∈ (singularComplex ℤ _).cycles k :=
    mem_cycles_of_push (f := t) (injective_tubeSheets hf) (hc₀ ▸ hcc)
  obtain ⟨n, e, he⟩ := exists_model_cycle_decomposition hk c₀ hcc₀
  let F := Cover.map U P.map
  have hcore : ∀ x : ι × π, push ℤ F k (push ℤ t k (push ℤ (sheetCore x) k (sphereChain k))) =
      boundary ℤ k (push ℤ (translate π x.2) (k + 1) (y x.1)) := by
    intro x
    have e1 : push ℤ t k (push ℤ (sheetCore x) k (sphereChain k)) =
        push ℤ (translate π x.2) k (push ℤ (f x.1) k (push ℤ (coreSphere k) k (sphereChain k))) := by
      rw [push_comp, push_comp, push_comp]
      rfl
    rw [e1, Novikov.WallSurgery.Even.push_translate_comm F (coverMap_smul P), ← hy,
      push_boundary]
  refine ⟨n.sum (fun x m => m • push ℤ (translate π x.2) (k + 1) (y x.1)) +
    push ℤ F (k + 1) (push ℤ t (k + 1) e), ?_⟩
  rw [← hc₀, he, map_add, map_add, map_add, push_boundary, push_boundary]
  refine congrArg₂ (· + ·) ?_ rfl
  change boundary ℤ k _ = push ℤ F k (push ℤ t k _)
  rw [map_finsuppSum, map_finsuppSum, map_finsuppSum]
  refine Finsupp.sum_congr fun x _ => ?_
  rw [map_zsmul, map_zsmul, map_zsmul, hcore]

end Sheets

end Novikov.WallSurgery.Odd
