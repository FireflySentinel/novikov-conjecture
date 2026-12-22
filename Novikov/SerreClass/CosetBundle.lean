module

public import Novikov.SerreClass.CosetSpace
public import Novikov.BorelConstruction
public import Novikov.CarriedChains

@[expose] public section

noncomputable section

open CategoryTheory Opposite
open scoped Simplicial

namespace Novikov.Serre.Coset

open Novikov.PontryaginDef

variable {G : SimplexCategoryᵒᵖ ⥤ GrpCat.{0}} {K L M : SubS G}

def Acy (N : ℕ) (F : SSet.{0}) : Prop :=
  ∀ j, j + 1 < N → ∀ z : freeSimplicialChain F (j + 1), freeSimplicialBoundary F j z = 0 →
    ∃ b : freeSimplicialChain F (j + 2), freeSimplicialBoundary F (j + 1) b = z

def Conn (F : SSet.{0}) : Prop :=
  ∀ a b : F _⦋0⦌, ∃ c : freeSimplicialChain F 1,
    freeSimplicialBoundary F 0 c = Finsupp.single a 1 - Finsupp.single b 1

theorem d_apply (F : SSet.{0}) (n : ℕ) (c : freeSimplicialChain F (n + 1)) :
    (freeSimplicialComplex F).d (n + 1) n c = freeSimplicialBoundary F n c := by
  rw [freeSimplicialComplex_d]
  rfl

theorem subsingleton_homology_iff (F : SSet.{0}) (j : ℕ) :
    Subsingleton ((freeSimplicialComplex F).homology (j + 1)) ↔
      ∀ z : freeSimplicialChain F (j + 1), freeSimplicialBoundary F j z = 0 →
        ∃ b : freeSimplicialChain F (j + 2), freeSimplicialBoundary F (j + 1) b = z := by
  constructor
  · intro h z hz
    let w : simplicialCycles F (j + 1) := ⟨z, LinearMap.mem_ker.mpr ((d_apply F j z).trans hz)⟩
    obtain ⟨c, hc⟩ := (chainClass_zero_iff_boundary (freeSimplicialComplex F) (j + 1) w).mp
      (Subsingleton.elim _ _)
    exact ⟨c, (d_apply F (j + 1) c).symm.trans hc⟩
  · intro h
    have zero : ∀ x : (freeSimplicialComplex F).homology (j + 1), x = 0 := by
      intro x
      obtain ⟨w, rfl⟩ := chainClass_surjective (freeSimplicialComplex F) (j + 1) x
      obtain ⟨b, hb⟩ := h w.1 ((d_apply F j w.1).symm.trans (LinearMap.mem_ker.mp w.2))
      exact (chainClass_zero_iff_boundary _ _ w).mpr ⟨b, (d_apply F (j + 1) b).trans hb⟩
    exact ⟨fun x y => (zero x).trans (zero y).symm⟩

theorem acy_iff (N : ℕ) (F : SSet.{0}) :
    Acy N F ↔ ∀ j, j + 1 < N → Subsingleton ((freeSimplicialComplex F).homology (j + 1)) :=
  forall_congr' fun j => forall_congr' fun _ => (subsingleton_homology_iff F j).symm

theorem acy_of_bijective {X Y : SSet.{0}} (f : X ⟶ Y) {N : ℕ}
    (h : ∀ j < N, Function.Bijective (freeHomologyMap f j)) :
    (Acy N X → Acy N Y) ∧ (Acy N Y → Acy N X) := by
  simp only [acy_iff]
  refine ⟨fun a j hj => ?_, fun a j hj => ?_⟩
  · have := a j hj
    exact (Equiv.ofBijective _ (h (j + 1) hj)).symm.subsingleton
  · have := a j hj
    exact (Equiv.ofBijective _ (h (j + 1) hj)).subsingleton

def cosetProj (h : L ≤ M) : cos K L ⟶ cos K M where
  app n := TypeCat.ofHom (Quotient.map' id fun x y r => by
    rw [QuotientGroup.leftRel_apply] at r ⊢
    exact h _ r)
  naturality n m θ := by
    apply ConcreteCategory.hom_ext
    intro x
    induction x using Quotient.inductionOn' with
    | h a => rfl

def inclAct (hMK : M ≤ K) {n : ℕ} (k : K.S n) :
    M.S n ⧸ (L.S n).subgroupOf (M.S n) → K.S n ⧸ (L.S n).subgroupOf (K.S n) :=
  Quotient.map' (fun m => k * ⟨m.1, hMK n m.2⟩) fun x y r => by
    rw [QuotientGroup.leftRel_apply] at r ⊢
    change (k.1 * x.1)⁻¹ * (k.1 * y.1) ∈ L.S n
    rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    exact r

def base (x : (cos K M).Elements) : K.S x.obj.unop.len :=
  (show K.S x.obj.unop.len ⧸ (M.S x.obj.unop.len).subgroupOf (K.S x.obj.unop.len) from x.val).out

theorem mk_base (x : (cos K M).Elements) : mk K M (base x).1 (base x).2 = x.val :=
  Quotient.out_eq' _

def chart (hLM : L ≤ M) (hMK : M ≤ K) (x : (cos K M).Elements) :
    simplicialProduct (SSet.stdSimplex.{0}.obj x.obj.unop) (cos M L) ⟶
      fiberObject (cosetProj hLM) x where
  app n := TypeCat.ofHom fun z =>
    ⟨(SSet.stdSimplex.objEquiv.{0} z.1,
      inclAct hMK (restrictPull K (SSet.stdSimplex.objEquiv.{0} z.1) (base x)) z.2), by
      change (cosetProj hLM).app n (inclAct hMK _ z.2) =
        (cos K M).map (SSet.stdSimplex.objEquiv.{0} z.1).op x.val
      rw [← mk_base x]
      obtain ⟨m, hm, e⟩ := mk_surjective z.2
      rw [e]
      change mk K M (pull (SSet.stdSimplex.objEquiv.{0} z.1) (base x).1 * m)
          (mul_mem (K.closed _ _ (base x).2) (hMK _ hm)) =
        mk K M (pull (SSet.stdSimplex.objEquiv.{0} z.1) (base x).1) (K.closed _ _ (base x).2)
      rw [mk_eq_mk, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
      exact inv_mem hm⟩
  naturality n m g := by
    apply ConcreteCategory.hom_ext
    intro z
    apply Subtype.ext
    refine Prod.ext rfl ?_
    obtain ⟨y, hy, e⟩ := mk_surjective z.2
    change inclAct hMK (restrictPull K (g.unop ≫ SSet.stdSimplex.objEquiv.{0} z.1) (base x))
        ((cos M L).map g z.2) =
      (cos K L).map g (inclAct hMK
        (restrictPull K (SSet.stdSimplex.objEquiv.{0} z.1) (base x)) z.2)
    rw [e]
    refine congrArg QuotientGroup.mk (Subtype.ext ?_)
    change pull (g.unop ≫ SSet.stdSimplex.objEquiv.{0} z.1) (base x).1 * pull g.unop y =
      pull g.unop (pull (SSet.stdSimplex.objEquiv.{0} z.1) (base x).1 * y)
    rw [map_mul, pull_pull]

theorem bijective_chart (hLM : L ≤ M) (hMK : M ≤ K) (x : (cos K M).Elements)
    (n : SimplexCategoryᵒᵖ) : Function.Bijective ((chart hLM hMK x).app n) := by
  constructor
  · intro y z h
    have h1 : SSet.stdSimplex.objEquiv.{0} y.1 = SSet.stdSimplex.objEquiv.{0} z.1 :=
      congrArg (fun w => w.val.1) h
    have hy : y.1 = z.1 := SSet.stdSimplex.objEquiv.{0}.injective h1
    have h2 := congrArg (fun w => w.val.2) h
    change inclAct hMK (restrictPull K (SSet.stdSimplex.objEquiv.{0} y.1) (base x)) y.2 =
      inclAct hMK (restrictPull K (SSet.stdSimplex.objEquiv.{0} z.1) (base x)) z.2 at h2
    rw [h1] at h2
    obtain ⟨a, ha, ea⟩ := mk_surjective y.2
    obtain ⟨b, hb, eb⟩ := mk_surjective z.2
    refine Prod.ext hy (ea.trans (Eq.trans ?_ eb.symm))
    rw [ea, eb] at h2
    rw [mk_eq_mk]
    have h3 := QuotientGroup.eq.mp h2
    change (pull (SSet.stdSimplex.objEquiv.{0} z.1) (base x).1 * a)⁻¹ *
      (pull (SSet.stdSimplex.objEquiv.{0} z.1) (base x).1 * b) ∈ L.S _ at h3
    rwa [mul_inv_rev, mul_assoc, inv_mul_cancel_left] at h3
  · rintro ⟨⟨u, e⟩, hw⟩
    obtain ⟨k, hk, ek⟩ := mk_surjective (K := K) (L := L) (show (cos K L).obj n from e)
    have c : mk K M k hk =
        mk K M (pull u (base x).1) (K.closed _ _ (base x).2) := by
      have h : (cosetProj hLM).app n e = (cos K M).map u.op x.val := hw
      rw [← mk_base x] at h
      change e = mk K L k hk at ek
      rw [ek] at h
      exact h
    have r : (pull u (base x).1)⁻¹ * k ∈ M.S n.unop.len := by
      have h := inv_mem ((mk_eq_mk _ _).mp c)
      rwa [mul_inv_rev, inv_inv] at h
    refine ⟨(SSet.stdSimplex.objEquiv.{0}.symm u, mk M L _ r), ?_⟩
    apply Subtype.ext
    refine Prod.ext rfl ?_
    change inclAct hMK (restrictPull K u (base x)) (mk M L _ r) = e
    refine Eq.trans ?_ ek.symm
    refine congrArg QuotientGroup.mk (Subtype.ext ?_)
    change pull u (base x).1 * ((pull u (base x).1)⁻¹ * k) = k
    rw [mul_inv_cancel_left]

theorem product_conn (a : SimplexCategory) {F : SSet.{0}} (h : Conn F) :
    Conn (simplicialProduct (SSet.stdSimplex.{0}.obj a) F) := by
  intro u w
  let π := simplicialProductSnd (SSet.stdSimplex.{0}.obj a) F
  let P := simplicialProduct (SSet.stdSimplex.{0}.obj a) F
  let x : simplicialCycles P 0 :=
    ⟨(Finsupp.single u 1 : freeSimplicialChain P 0), freeSimplicial_vertex_cycle _ _⟩
  let y : simplicialCycles P 0 :=
    ⟨(Finsupp.single w 1 : freeSimplicialChain P 0), freeSimplicial_vertex_cycle _ _⟩
  have e : chainClass (freeSimplicialComplex P) 0 x = chainClass (freeSimplicialComplex P) 0 y := by
    apply (simplicialProductSnd_homology_bijective F a 0).1
    rw [← simplicialCycleMap_class, ← simplicialCycleMap_class, chainClass_eq_iff_boundary]
    obtain ⟨c, hc⟩ := h (π.app _ u) (π.app _ w)
    refine ⟨c, (d_apply F 0 c).trans (hc.trans ?_)⟩
    change _ = freeSimplicialMap π 0 (Finsupp.single u 1) -
      freeSimplicialMap π 0 (Finsupp.single w 1)
    rw [freeSimplicialMap_single, freeSimplicialMap_single]
  obtain ⟨c, hc⟩ := (chainClass_eq_iff_boundary _ _ _ _).mp e
  exact ⟨c, (d_apply P 0 c).symm.trans hc⟩

theorem product_acy (a : SimplexCategory) {F : SSet.{0}} {N : ℕ} (h : Acy N F) :
    Acy N (simplicialProduct (SSet.stdSimplex.{0}.obj a) F) :=
  (acy_of_bijective (simplicialProductSnd (SSet.stdSimplex.{0}.obj a) F)
    fun j _ => simplicialProductSnd_homology_bijective F a j).2 h

theorem bijective_cosetProj (hLM : L ≤ M) (hMK : M ≤ K) {N : ℕ} (h : Acy N (cos M L))
    (hc : Conn (cos M L)) (n : ℕ) (hn : n < N) :
    Function.Bijective (freeHomologyMap (cosetProj (K := K) hLM) n) := by
  have iso : ∀ x : (cos K M).Elements,
      IsIso (chart (K := K) hLM hMK x) := by
    intro x
    have : ∀ m, IsIso ((chart hLM hMK x).app m) := fun m =>
      (isIso_iff_bijective _).mpr (bijective_chart hLM hMK x m)
    exact NatIso.isIso_of_isIso_app _
  have facts : ∀ x : (cos K M).Elements, Conn (fiberObject (cosetProj (K := K) hLM) x) ∧
      Acy N (fiberObject (cosetProj (K := K) hLM) x) := by
    intro x
    have := iso x
    let χ := chart (K := K) hLM hMK x
    have right : ∀ m (y : (fiberObject (cosetProj (K := K) hLM) x).obj m),
        χ.app m ((inv χ).app m y) = y := fun m y =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (IsIso.inv_hom_id χ) m) y
    have surj : ∀ j, Function.Surjective (freeHomologyMap χ j) := fun j z => by
      refine ⟨freeHomologyMap (inv χ) j z, ?_⟩
      rw [← freeHomologyMap_comp_apply, IsIso.inv_hom_id, freeHomologyMap_id_apply]
    refine ⟨fun u w => ?_, ?_⟩
    · obtain ⟨c, hc'⟩ := product_conn x.obj.unop hc ((inv χ).app _ u) ((inv χ).app _ w)
      refine ⟨freeSimplicialMap χ 1 c, ?_⟩
      rw [freeSimplicialMap_boundary, hc', map_sub, freeSimplicialMap_single,
        freeSimplicialMap_single, right, right]
    · have a := (acy_iff N _).mp (product_acy x.obj.unop h)
      refine (acy_iff N _).mpr fun j hj => ?_
      have := a j hj
      exact (surj (j + 1)).subsingleton
  have v : ∀ x : (cos K M).Elements, (fiberObject (cosetProj (K := K) hLM) x) _⦋0⦌ := fun x =>
    (chart hLM hMK x).app _ (SSet.stdSimplex.objEquiv.{0}.symm
      (SimplexCategory.const ⦋0⦌ x.obj.unop 0), pt M L 0)
  refine freeHomologyMap_bijective_of_acyclic_fibers (cosetProj (K := K) hLM) N n hn v
    (fun x a b => ?_) (fun x j hj z hz => ?_)
  · obtain ⟨c, hc'⟩ := (facts x).1 a b
    exact ⟨c, (d_apply _ 0 c).trans hc'⟩
  · obtain ⟨b, hb⟩ := (facts x).2 j hj z ((d_apply _ j z).symm.trans hz)
    exact ⟨b, (d_apply _ (j + 1) b).trans hb⟩

theorem acy_total (hLM : L ≤ M) (hMK : M ≤ K) {N : ℕ} (h : Acy N (cos M L))
    (hc : Conn (cos M L)) (hb : Acy N (cos K M)) : Acy N (cos K L) :=
  (acy_of_bijective _ fun n hn => bijective_cosetProj hLM hMK h hc n hn).2 hb

theorem acy_base (hLM : L ≤ M) (hMK : M ≤ K) {N : ℕ} (h : Acy N (cos M L))
    (hc : Conn (cos M L)) (ht : Acy N (cos K L)) : Acy N (cos K M) :=
  (acy_of_bijective _ fun n hn => bijective_cosetProj hLM hMK h hc n hn).1 ht

theorem acy_of_top_cone {F : SSet.{0}} (s : ∀ m, F _⦋m⦌ → F _⦋m + 1⦌)
    (top : ∀ (m : ℕ) (x : F _⦋m⦌), F.δ (Fin.last (m + 1)) (s m x) = x)
    (low : ∀ (m : ℕ) (x : F _⦋m + 1⦌) (i : Fin (m + 2)),
      F.δ i.castSucc (s (m + 1) x) = s m (F.δ i x)) (N : ℕ) : Acy N F := by
  intro j _ z hz
  let S : ∀ m, freeSimplicialChain F m →ₗ[ℚ] freeSimplicialChain F (m + 1) := fun m =>
    Finsupp.lmapDomain ℚ ℚ (s m)
  have key : ∀ m, (freeSimplicialBoundary F (m + 1)).comp (S (m + 1)) =
      (S m).comp (freeSimplicialBoundary F m) + (-1 : ℚ) ^ m • LinearMap.id := by
    intro m
    refine Finsupp.lhom_ext fun x a => ?_
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.id_apply, S, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      freeSimplicialBoundary_single, map_sum, map_smul]
    rw [Fin.sum_univ_castSucc (n := m + 2)]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => by rw [low, Fin.val_castSucc]
    · rw [top, Fin.val_last, pow_add, neg_one_sq, mul_one]
  refine ⟨(-1 : ℚ) ^ j • S (j + 1) z, ?_⟩
  have h := LinearMap.congr_fun (key j) z
  rw [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.comp_apply, hz, map_zero, zero_add,
    LinearMap.smul_apply, LinearMap.id_apply] at h
  rw [map_smul, h, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

end Novikov.Serre.Coset
