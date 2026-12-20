module

public import Novikov.IntegralEuclideanLocalHomology

@[expose] public section

noncomputable section

open Set Function

namespace Novikov

open OAI.Topology.SingularHomology

section Representative

variable {X : Type} [TopologicalSpace X] (U V : Set X)

lemma push_coverInter_left (n : ℕ) (w : Chains ℤ (↥(U∩V)) n) :
    Chains.push ℤ (Chains.inclusion U) n (Chains.push ℤ (oaiCoverInterInclusionLeft U V) n w) =
      Chains.push ℤ (Chains.inclusion (U∩V)) n w := by
  rw (transparency := .default) [push_comp]
  rfl

lemma push_coverInter_right (n : ℕ) (w : Chains ℤ (↥(U∩V)) n) :
    Chains.push ℤ (Chains.inclusion V) n (Chains.push ℤ (oaiCoverInterInclusionRight U V) n w) =
      Chains.push ℤ (Chains.inclusion (U∩V)) n w := by
  rw (transparency := .default) [push_comp]
  rfl

structure CoverRepresentative (n : ℕ) where
  left : Chains ℤ (↥U) (n+1)
  right : Chains ℤ (↥V) (n+1)
  inter : Chains ℤ (↥(U∩V)) n
  inter_cycle : inter ∈ (singularComplex ℤ (↥(U∩V))).cycles n
  boundary_left : Chains.boundary ℤ n left =
    Chains.push ℤ (oaiCoverInterInclusionLeft U V) n inter
  boundary_right : Chains.boundary ℤ n right =
    -Chains.push ℤ (oaiCoverInterInclusionRight U V) n inter

variable {U V}

def CoverRepresentative.total {n : ℕ} (r : CoverRepresentative U V n) : Chains ℤ X (n+1) :=
  Chains.push ℤ (Chains.inclusion U) (n+1) r.left +
    Chains.push ℤ (Chains.inclusion V) (n+1) r.right

lemma CoverRepresentative.total_cycle {n : ℕ} (r : CoverRepresentative U V n) :
    r.total ∈ (singularComplex ℤ X).cycles (n+1) := by
  change Chains.boundary ℤ n r.total = 0
  rw [CoverRepresentative.total, map_add, ← Chains.push_boundary, ← Chains.push_boundary,
    r.boundary_left, r.boundary_right, map_neg, push_coverInter_left, push_coverInter_right,
    add_neg_cancel]

lemma CoverRepresentative.connecting (hU : IsOpen U) (hV : IsOpen V) (hcov : U∪V=univ) {n : ℕ}
    (r : CoverRepresentative U V n) :
    (oaiCoverInterEquiv ℤ U V n).symm
        ((Subcomplex.shortExact_sum (Chains.supportedComplex ℤ U)
          (Chains.supportedComplex ℤ V)).connecting n
          ((Excision.coverEquiv ℤ hU hV hcov (n+1)).symm
            ((singularComplex ℤ X).cycleClass r.total r.total_cycle))) =
      (singularComplex ℤ (↥(U∩V))).cycleClass r.inter r.inter_cycle := by
  let A := Chains.supportedComplex ℤ U
  let B := Chains.supportedComplex ℤ V
  let s := Subcomplex.shortExact_sum A B
  let y : (OAI.Topology.SingularHomology.DirectSum.complex A.complex B.complex).M (n+1) :=
    (⟨Chains.push ℤ (Chains.inclusion U) (n+1) r.left,
        Chains.push_supportedIn ℤ (Chains.inclusion U) (fun x _ => x.2) (n+1)
          (Chains.mem_supportedIn_univ r.left)⟩,
      ⟨Chains.push ℤ (Chains.inclusion V) (n+1) r.right,
        Chains.push_supportedIn ℤ (Chains.inclusion V) (fun x _ => x.2) (n+1)
          (Chains.mem_supportedIn_univ r.right)⟩)
  have hinter : Chains.push ℤ (Chains.inclusion (U∩V)) n r.inter ∈
      Chains.supportedIn ℤ (U∩V) n :=
    Chains.push_supportedIn ℤ (Chains.inclusion (U∩V)) (fun x _ => x.2) n
      (Chains.mem_supportedIn_univ r.inter)
  have hboth : Chains.push ℤ (Chains.inclusion (U∩V)) n r.inter ∈ (A⊓B).chains n := by
    rw [← Chains.supportedComplex_inter]
    exact hinter
  let x : (A⊓B).complex.M n := ⟨Chains.push ℤ (Chains.inclusion (U∩V)) n r.inter, hboth⟩
  have hxy : (Subcomplex.signedDiagonal A B).f n x =
      (OAI.Topology.SingularHomology.DirectSum.complex A.complex B.complex).d n y := by
    refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
    · change Chains.push ℤ (Chains.inclusion (U∩V)) n r.inter =
        Chains.boundary ℤ n (Chains.push ℤ (Chains.inclusion U) (n+1) r.left)
      rw [← Chains.push_boundary, r.boundary_left, push_coverInter_left]
    · change -(Chains.push ℤ (Chains.inclusion (U∩V)) n r.inter) =
        Chains.boundary ℤ n (Chains.push ℤ (Chains.inclusion V) (n+1) r.right)
      rw [← Chains.push_boundary, r.boundary_right, map_neg, push_coverInter_right]
  have hsmall : (Excision.coverEquiv ℤ hU hV hcov (n+1)).symm
      ((singularComplex ℤ X).cycleClass r.total r.total_cycle) =
        (A⊔B).complex.cycleClass ((Subcomplex.sumMap A B).f (n+1) y)
          (s.image_cycle n x y hxy) := by
    refine (LinearEquiv.symm_apply_eq _).2 ?_
    refine Eq.trans ?_ (ChainMap.homologyMap_cycleClass _ (s.image_cycle n x y hxy)).symm
    rfl
  rw [hsmall, s.connecting_apply hxy, LinearEquiv.symm_apply_eq]
  refine Eq.trans ?_ (ChainMap.homologyMap_cycleClass _ r.inter_cycle).symm
  rfl

lemma exists_coverRepresentative (hU : IsOpen U) (hV : IsOpen V) (hcov : U∪V=univ) {n : ℕ}
    (z : OAI.Topology.SingularHomology.Homology ℤ X (n+1)) :
    ∃ r : CoverRepresentative U V n,
      z = (singularComplex ℤ X).cycleClass r.total r.total_cycle := by
  let A := Chains.supportedComplex ℤ U
  let B := Chains.supportedComplex ℤ V
  obtain ⟨c, hc, hcz⟩ := (A⊔B).complex.exists_representative (n+1)
    ((Excision.coverEquiv ℤ hU hV hcov (n+1)).symm z)
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp c.2
  have hmap (W : Set X) (m : ℕ) (q : Chains ℤ X m) (hq : q ∈ Chains.supportedIn ℤ W m) :
      ∃ p : Chains ℤ (↥W) m, Chains.push ℤ (Chains.inclusion W) m p = q := by
    have h : (Chains.supportedIn ℤ (univ : Set W) m).map
        (Chains.push ℤ (Chains.inclusion W) m) = Chains.supportedIn ℤ W m := by
      rw [Chains.map_supportedIn ℤ (Chains.inclusion W) Topology.IsInducing.subtypeVal, image_univ]
      exact congrArg (fun S => Chains.supportedIn ℤ S m) Subtype.range_coe
    rw [← h] at hq
    obtain ⟨p, -, hp⟩ := hq
    exact ⟨p, hp⟩
  obtain ⟨a', ha'⟩ := hmap U (n+1) a ha
  obtain ⟨b', hb'⟩ := hmap V (n+1) b hb
  have hsum : Chains.boundary ℤ n a + Chains.boundary ℤ n b = 0 := by
    refine (map_add (Chains.boundary ℤ n) a b).symm.trans ?_
    rw [hab]
    exact congrArg Subtype.val (show (A⊔B).complex.d n c = 0 from hc)
  have haU : Chains.boundary ℤ n a ∈ Chains.supportedIn ℤ U n := A.d_mem ha
  have haV : Chains.boundary ℤ n a ∈ Chains.supportedIn ℤ V n := by
    rw [eq_neg_of_add_eq_zero_left hsum]
    exact Submodule.neg_mem _ (B.d_mem hb)
  have hUV : Chains.boundary ℤ n a ∈ Chains.supportedIn ℤ (U∩V) n := by
    change _ ∈ (Chains.supportedComplex ℤ (U∩V)).chains n
    rw [Chains.supportedComplex_inter]
    exact ⟨haU, haV⟩
  obtain ⟨w, hw⟩ := hmap (U∩V) n _ hUV
  have hwcycle : w ∈ (singularComplex ℤ (↥(U∩V))).cycles n := by
    cases n with
    | zero => exact Complex.mem_cycles_zero _ _
    | succ m =>
      change Chains.boundary ℤ m w = 0
      apply Chains.injective_push ℤ (Chains.inclusion (U∩V)) Subtype.val_injective m
      rw [map_zero, Chains.push_boundary, hw]
      exact (singularComplex ℤ X).d_sq m a
  have hleft : Chains.boundary ℤ n a' =
      Chains.push ℤ (oaiCoverInterInclusionLeft U V) n w := by
    apply Chains.injective_push ℤ (Chains.inclusion U) Subtype.val_injective n
    rw [Chains.push_boundary, ha', push_coverInter_left, hw]
  have hright : Chains.boundary ℤ n b' =
      -Chains.push ℤ (oaiCoverInterInclusionRight U V) n w := by
    apply Chains.injective_push ℤ (Chains.inclusion V) Subtype.val_injective n
    rw [Chains.push_boundary, hb', map_neg, push_coverInter_right, hw]
    exact eq_neg_of_add_eq_zero_right hsum
  refine ⟨⟨a', b', w, hwcycle, hleft, hright⟩, ?_⟩
  have hz := congrArg (Excision.coverEquiv ℤ hU hV hcov (n+1)) hcz
  rw [LinearEquiv.apply_symm_apply] at hz
  rw [← hz]
  refine (ChainMap.homologyMap_cycleClass _ hc).trans ?_
  refine congrArg ((singularComplex ℤ X).quotientMap (n+1)) (Subtype.ext ?_)
  change c.val =
    Chains.push ℤ (Chains.inclusion U) (n+1) a' + Chains.push ℤ (Chains.inclusion V) (n+1) b'
  rw [ha', hb']
  exact hab.symm

lemma cover_connecting_natural (hU : IsOpen U) (hV : IsOpen V) (hcov : U∪V=univ) {n : ℕ}
    (f : C(X, X)) (fU : C(↥U, ↥U)) (fV : C(↥V, ↥V)) (fI : C(↥(U∩V), ↥(U∩V)))
    (hfU : (Chains.inclusion U).comp fU = f.comp (Chains.inclusion U))
    (hfV : (Chains.inclusion V).comp fV = f.comp (Chains.inclusion V))
    (hfIU : (oaiCoverInterInclusionLeft U V).comp fI = fU.comp (oaiCoverInterInclusionLeft U V))
    (hfIV : (oaiCoverInterInclusionRight U V).comp fI = fV.comp (oaiCoverInterInclusionRight U V))
    (z : OAI.Topology.SingularHomology.Homology ℤ X (n+1)) :
    (oaiCoverInterEquiv ℤ U V n).symm
        ((Subcomplex.shortExact_sum (Chains.supportedComplex ℤ U)
          (Chains.supportedComplex ℤ V)).connecting n
          ((Excision.coverEquiv ℤ hU hV hcov (n+1)).symm
            (OAI.Topology.SingularHomology.Homology.map ℤ f (n+1) z))) =
      OAI.Topology.SingularHomology.Homology.map ℤ fI n
        ((oaiCoverInterEquiv ℤ U V n).symm
          ((Subcomplex.shortExact_sum (Chains.supportedComplex ℤ U)
            (Chains.supportedComplex ℤ V)).connecting n
            ((Excision.coverEquiv ℤ hU hV hcov (n+1)).symm z))) := by
  obtain ⟨r, rfl⟩ := exists_coverRepresentative hU hV hcov z
  have push_square {A B C D : Type} [TopologicalSpace A] [TopologicalSpace B]
      [TopologicalSpace C] [TopologicalSpace D] (g : C(A, B)) (h : C(B, D)) (g' : C(A, C))
      (h' : C(C, D)) (e : h.comp g = h'.comp g') (m : ℕ) (q : Chains ℤ A m) :
      Chains.push ℤ h m (Chains.push ℤ g m q) = Chains.push ℤ h' m (Chains.push ℤ g' m q) := by
    refine (push_comp ℤ g h m q).trans ?_
    rw [e]
    exact (push_comp ℤ g' h' m q).symm
  let s : CoverRepresentative U V n :=
    { left := Chains.push ℤ fU (n+1) r.left
      right := Chains.push ℤ fV (n+1) r.right
      inter := Chains.push ℤ fI n r.inter
      inter_cycle := (inducedMap ℤ fI).maps_cycles r.inter_cycle
      boundary_left := by
        rw [← Chains.push_boundary, r.boundary_left]
        exact push_square _ _ _ _ hfIU.symm n r.inter
      boundary_right := by
        rw [← Chains.push_boundary, r.boundary_right, map_neg]
        exact congrArg Neg.neg (push_square _ _ _ _ hfIV.symm n r.inter) }
  have htotal : Chains.push ℤ f (n+1) r.total = s.total := by
    rw [CoverRepresentative.total, map_add]
    exact congrArg₂ (· + ·) (push_square _ _ _ _ hfU.symm (n+1) r.left)
      (push_square _ _ _ _ hfV.symm (n+1) r.right)
  have hmap : OAI.Topology.SingularHomology.Homology.map ℤ f (n+1)
      ((singularComplex ℤ X).cycleClass r.total r.total_cycle) =
        (singularComplex ℤ X).cycleClass s.total s.total_cycle := by
    refine (ChainMap.homologyMap_cycleClass _ r.total_cycle).trans ?_
    exact congrArg ((singularComplex ℤ X).quotientMap (n+1)) (Subtype.ext htotal)
  rw [hmap, s.connecting hU hV hcov, r.connecting hU hV hcov]
  exact (ChainMap.homologyMap_cycleClass (inducedMap ℤ fI) r.inter_cycle).symm

end Representative

section Product

variable (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] (ρ : E ≃L[ℝ] E)

def puncturedMap {F : Type} [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] (L : F ≃L[ℝ] F) :
    C(puncturedSpace F, puncturedSpace F) :=
  (puncturedLinearHomeomorph L : C(puncturedSpace F, puncturedSpace F))

def secondFactorEquiv : (ℝ×E) ≃L[ℝ] (ℝ×E) := (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr ρ

def puncturedCoverMap (ε : ℝ) : C(↥(puncturedProductCover E ε), ↥(puncturedProductCover E ε)) :=
  ⟨fun x => ⟨puncturedMap (secondFactorEquiv E ρ) x.1,
    x.2.imp id (fun h h' => h (ρ.injective (h'.trans (map_zero ρ).symm)))⟩,
    ((puncturedMap (secondFactorEquiv E ρ)).continuous.comp continuous_subtype_val).subtype_mk _⟩

def puncturedInterMap : C(↥(puncturedProductCover E 1 ∩ puncturedProductCover E (-1)),
    ↥(puncturedProductCover E 1 ∩ puncturedProductCover E (-1))) :=
  ⟨fun x => ⟨puncturedMap (secondFactorEquiv E ρ) x.1,
    (puncturedCoverMap E ρ 1 ⟨x.1, x.2.1⟩).2, (puncturedCoverMap E ρ (-1) ⟨x.1, x.2.2⟩).2⟩,
    ((puncturedMap (secondFactorEquiv E ρ)).continuous.comp continuous_subtype_val).subtype_mk _⟩

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] in
lemma puncturedProduct_connecting_natural {n : ℕ}
    (z : OAI.Topology.SingularHomology.Homology ℤ (puncturedSpace (ℝ×E)) (n+1)) :
    let U := puncturedProductCover E 1
    let V := puncturedProductCover E (-1)
    let δ := fun y => (oaiCoverInterEquiv ℤ U V n).symm
      ((Subcomplex.shortExact_sum (Chains.supportedComplex ℤ U)
        (Chains.supportedComplex ℤ V)).connecting n
        ((Excision.coverEquiv ℤ (puncturedProductCover_open E 1) (puncturedProductCover_open E (-1))
          (puncturedProductCover_union E) (n+1)).symm y))
    δ (OAI.Topology.SingularHomology.Homology.map ℤ
        (puncturedMap (secondFactorEquiv E ρ)) (n+1) z) =
      OAI.Topology.SingularHomology.Homology.map ℤ (puncturedInterMap E ρ) n (δ z) :=
  cover_connecting_natural _ _ _ (puncturedMap (secondFactorEquiv E ρ)) (puncturedCoverMap E ρ 1)
    (puncturedCoverMap E ρ (-1)) (puncturedInterMap E ρ) rfl rfl rfl rfl z

lemma homologyMap_square {A B C D : Type} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] [TopologicalSpace D] (g : C(A, B)) (h : C(B, D)) (g' : C(A, C))
    (h' : C(C, D)) (e : h.comp g = h'.comp g') (n : ℕ)
    (z : OAI.Topology.SingularHomology.Homology ℤ A n) :
    OAI.Topology.SingularHomology.Homology.map ℤ h n
        (OAI.Topology.SingularHomology.Homology.map ℤ g n z) =
      OAI.Topology.SingularHomology.Homology.map ℤ h' n
        (OAI.Topology.SingularHomology.Homology.map ℤ g' n z) := by
  obtain ⟨c, hc, rfl⟩ := (singularComplex ℤ A).exists_representative n z
  simp only [OAI.Topology.SingularHomology.Homology.map, ChainMap.homologyMap_cycleClass]
  refine congrArg ((singularComplex ℤ D).quotientMap n) (Subtype.ext ?_)
  change Chains.push ℤ h n (Chains.push ℤ g n c) = Chains.push ℤ h' n (Chains.push ℤ g' n c)
  refine (push_comp ℤ g h n c).trans ?_
  rw [e]
  exact (push_comp ℤ g' h' n c).symm

omit [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E] in
lemma puncturedInter_square :
    (puncturedProductIntersectionHomotopyEquiv E).toFun.comp (puncturedInterMap E ρ) =
      (puncturedMap ρ).comp (puncturedProductIntersectionHomotopyEquiv E).toFun := rfl

lemma puncturedProduct_neg (n : ℕ)
    (h : ∀ w : OAI.Topology.SingularHomology.Homology ℤ (puncturedSpace E) (n+1),
      OAI.Topology.SingularHomology.Homology.map ℤ (puncturedMap ρ) (n+1) w = -w)
    (z : OAI.Topology.SingularHomology.Homology ℤ (puncturedSpace (ℝ×E)) (n+2)) :
    OAI.Topology.SingularHomology.Homology.map ℤ (puncturedMap (secondFactorEquiv E ρ)) (n+2) z =
      -z := by
  have key (y : OAI.Topology.SingularHomology.Homology ℤ (puncturedSpace (ℝ×E)) (n+2)) :
      oaiPuncturedProductShift ℤ E n
          (OAI.Topology.SingularHomology.Homology.map ℤ
            (puncturedMap (secondFactorEquiv E ρ)) (n+2) y) =
        OAI.Topology.SingularHomology.Homology.map ℤ (puncturedMap ρ) (n+1)
          (oaiPuncturedProductShift ℤ E n y) :=
    (congrArg (OAI.Topology.SingularHomology.Homology.map ℤ
      (puncturedProductIntersectionHomotopyEquiv E).toFun (n+1))
      (puncturedProduct_connecting_natural E ρ y)).trans
      (homologyMap_square _ _ _ _ (puncturedInter_square E ρ) (n+1) _)
  apply (oaiPuncturedProductShift ℤ E n).injective
  rw [key, h, map_neg]

lemma puncturedProduct_neg_one
    (h : ∀ w : OAI.Topology.SingularHomology.Homology ℤ (puncturedSpace E) 0,
      OAI.Topology.SingularHomology.Homology.augment ℤ w = 0 →
        OAI.Topology.SingularHomology.Homology.map ℤ (puncturedMap ρ) 0 w = -w)
    (z : OAI.Topology.SingularHomology.Homology ℤ (puncturedSpace (ℝ×E)) 1) :
    OAI.Topology.SingularHomology.Homology.map ℤ (puncturedMap (secondFactorEquiv E ρ)) 1 z =
      -z := by
  let U := puncturedProductCover E 1
  let V := puncturedProductCover E (-1)
  have : ContractibleSpace (↥U) := puncturedProductCover_contractible E 1 one_ne_zero
  have : ContractibleSpace (↥V) := puncturedProductCover_contractible E (-1) (by norm_num)
  let m := oaiMayerVietorisOne ℤ U V (puncturedProductCover_open E 1)
    (puncturedProductCover_open E (-1)) (puncturedProductCover_union E)
  let q := oaiReducedH0HomotopyEquiv ℤ (puncturedProductIntersectionHomotopyEquiv E)
  have key (y : OAI.Topology.SingularHomology.Homology ℤ (puncturedSpace (ℝ×E)) 1) :
      (q (m (OAI.Topology.SingularHomology.Homology.map ℤ
          (puncturedMap (secondFactorEquiv E ρ)) 1 y))).1 =
        OAI.Topology.SingularHomology.Homology.map ℤ (puncturedMap ρ) 0 (q (m y)).1 :=
    (congrArg (OAI.Topology.SingularHomology.Homology.map ℤ
      (puncturedProductIntersectionHomotopyEquiv E).toFun 0)
      (puncturedProduct_connecting_natural E ρ y)).trans
      (homologyMap_square _ _ _ _ (puncturedInter_square E ρ) 0 _)
  apply m.injective
  apply q.injective
  apply Subtype.ext
  have e : q (m (-z)) = -q (m z) := (congrArg q (m.map_neg z)).trans (q.map_neg _)
  rw [key, h _ (LinearMap.mem_ker.mp (q (m z)).2)]
  exact (congrArg Subtype.val e).symm

end Product

section Reflection

def reflectionEquiv : (d : ℕ) → (Fin (d+1) → ℝ) ≃L[ℝ] (Fin (d+1) → ℝ)
  | 0 => ContinuousLinearEquiv.neg ℝ
  | d+1 => ((Fin.consEquivL ℝ (fun _ : Fin (d+2) => ℝ)).symm.trans
      (secondFactorEquiv (Fin (d+1) → ℝ) (reflectionEquiv d))).trans
        (Fin.consEquivL ℝ (fun _ : Fin (d+2) => ℝ))

lemma det_reflectionEquiv (d : ℕ) :
    LinearMap.det (reflectionEquiv d).toLinearEquiv.toLinearMap = -1 := by
  induction d with
  | zero =>
    have h : (reflectionEquiv 0).toLinearEquiv.toLinearMap =
        (-1 : ℝ) • (LinearMap.id : (Fin 1 → ℝ) →ₗ[ℝ] (Fin 1 → ℝ)) := by
      apply LinearMap.ext
      intro v
      change -v = (-1 : ℝ) • v
      rw [neg_one_smul]
    rw [h, LinearMap.det_smul, LinearMap.det_id, Module.finrank_fin_fun]
    norm_num
  | succ d ih =>
    let c := (Fin.consEquivL ℝ (fun _ : Fin (d+2) => ℝ)).toLinearEquiv
    have h : (reflectionEquiv (d+1)).toLinearEquiv.toLinearMap =
        (c : (ℝ × (Fin (d+1) → ℝ)) →ₗ[ℝ] (Fin (d+2) → ℝ)) ∘ₗ
          (LinearMap.prodMap LinearMap.id (reflectionEquiv d).toLinearEquiv.toLinearMap) ∘ₗ
            (c.symm : (Fin (d+2) → ℝ) →ₗ[ℝ] (ℝ × (Fin (d+1) → ℝ))) :=
      LinearMap.ext fun _ => rfl
    rw [h, LinearMap.det_conj, LinearMap.det_prodMap, LinearMap.det_id, ih, one_mul]

lemma puncturedReflection_zero
    (w : OAI.Topology.SingularHomology.Homology ℤ (puncturedSpace (Fin 1 → ℝ)) 0)
    (hw : OAI.Topology.SingularHomology.Homology.augment ℤ w = 0) :
    OAI.Topology.SingularHomology.Homology.map ℤ (puncturedMap (reflectionEquiv 0)) 0 w = -w := by
  let h := puncturedEuclideanOneHomeomorph.toHomotopyEquiv.trans puncturedRealSignHomotopyEquiv
  let t : C(Bool, Bool) := ⟨not, continuous_of_discreteTopology⟩
  have hsquare : h.toFun.comp (puncturedMap (reflectionEquiv 0)) = t.comp h.toFun := by
    apply ContinuousMap.ext
    intro x
    have hx : (x : Fin 1 → ℝ) 0 ≠ 0 := fun e => x.2 (funext fun i => by
      rw [Subsingleton.elim i 0, e]
      rfl)
    change (if 0 < -((x : Fin 1 → ℝ) 0) then true else false) =
      !(if 0 < (x : Fin 1 → ℝ) 0 then true else false)
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · simp [hlt, not_lt_of_gt hlt]
    · simp [hgt, not_lt_of_gt hgt]
  have hbool (b : OAI.Topology.SingularHomology.Homology ℤ Bool 0)
      (hb : OAI.Topology.SingularHomology.Homology.augment ℤ b = 0) :
      OAI.Topology.SingularHomology.Homology.map ℤ t 0 b = -b := by
    have hcoords (y : OAI.Topology.SingularHomology.Homology ℤ Bool 0) (i : Bool) :
        oaiBoolH0Coordinates ℤ (OAI.Topology.SingularHomology.Homology.map ℤ t 0 y) i =
          oaiBoolH0Coordinates ℤ y (!i) := by
      obtain ⟨c, hc, rfl⟩ := (singularComplex ℤ Bool).exists_representative 0 y
      simp only [OAI.Topology.SingularHomology.Homology.map, ChainMap.homologyMap_cycleClass]
      change Finsupp.domLCongr (R := ℤ) oaiSimplexZeroBoolEquiv (Chains.push ℤ t 0 c) i =
        Finsupp.domLCongr (R := ℤ) oaiSimplexZeroBoolEquiv c (!i)
      have hh : (((LinearMap.proj i : (Bool → ℤ) →ₗ[ℤ] ℤ).comp
          ((Finsupp.domLCongr (R := ℤ) oaiSimplexZeroBoolEquiv).trans
            (Finsupp.linearEquivFunOnFinite ℤ ℤ Bool)).toLinearMap).comp (Chains.push ℤ t 0)) =
          ((LinearMap.proj (!i) : (Bool → ℤ) →ₗ[ℤ] ℤ).comp
            ((Finsupp.domLCongr (R := ℤ) oaiSimplexZeroBoolEquiv).trans
              (Finsupp.linearEquivFunOnFinite ℤ ℤ Bool)).toLinearMap) := by
        apply Chains.hom_ext
        intro s
        simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.trans_apply,
          LinearMap.proj_apply, Chains.push_generator]
        change Finsupp.domLCongr (R := ℤ) oaiSimplexZeroBoolEquiv
            (Finsupp.single (t.comp s) 1) i =
          Finsupp.domLCongr (R := ℤ) oaiSimplexZeroBoolEquiv (Finsupp.single s 1) (!i)
        rw [Finsupp.domLCongr_single, Finsupp.domLCongr_single,
          show oaiSimplexZeroBoolEquiv (t.comp s) = !oaiSimplexZeroBoolEquiv s from rfl]
        cases oaiSimplexZeroBoolEquiv s <;> cases i <;> simp
      exact DFunLike.congr_fun hh c
    apply (oaiBoolH0Coordinates ℤ).injective
    funext i
    rw [hcoords, map_neg, Pi.neg_apply]
    rw [oaiBoolH0Coordinates_aug] at hb
    cases i
    · exact eq_neg_of_add_eq_zero_right hb
    · exact eq_neg_of_add_eq_zero_left hb
  apply (oaiHomologyHomotopyEquiv ℤ h 0).injective
  change OAI.Topology.SingularHomology.Homology.map ℤ h.toFun 0 _ =
    oaiHomologyHomotopyEquiv ℤ h 0 (-w)
  rw [map_neg, homologyMap_square _ _ _ _ hsquare,
    hbool _ ((OAI.Topology.SingularHomology.Homology.augment_map ℤ h.toFun w).trans hw)]
  rfl

lemma puncturedReflection_succ_square (d : ℕ) :
    ((puncturedEuclideanSuccHomeomorph (d+1)).toHomotopyEquiv.toFun).comp
        (puncturedMap (reflectionEquiv (d+1))) =
      (puncturedMap (secondFactorEquiv (Fin (d+1) → ℝ) (reflectionEquiv d))).comp
        (puncturedEuclideanSuccHomeomorph (d+1)).toHomotopyEquiv.toFun := by
  apply ContinuousMap.ext
  intro x
  apply Subtype.ext
  exact (Fin.consEquivL ℝ (fun _ : Fin (d+2) => ℝ)).symm_apply_apply _

lemma puncturedReflection_succ (d n : ℕ)
    (w : OAI.Topology.SingularHomology.Homology ℤ (puncturedSpace (Fin (d+2) → ℝ)) n)
    (h : ∀ y : OAI.Topology.SingularHomology.Homology ℤ (puncturedSpace (ℝ × (Fin (d+1) → ℝ))) n,
      OAI.Topology.SingularHomology.Homology.map ℤ
        (puncturedMap (secondFactorEquiv (Fin (d+1) → ℝ) (reflectionEquiv d))) n y = -y) :
    OAI.Topology.SingularHomology.Homology.map ℤ (puncturedMap (reflectionEquiv (d+1))) n w =
      -w := by
  let e := (puncturedEuclideanSuccHomeomorph (d+1)).toHomotopyEquiv
  apply (oaiHomologyHomotopyEquiv ℤ e n).injective
  change OAI.Topology.SingularHomology.Homology.map ℤ e.toFun n _ =
    oaiHomologyHomotopyEquiv ℤ e n (-w)
  rw [map_neg, homologyMap_square _ _ _ _ (puncturedReflection_succ_square d), h]
  rfl

lemma puncturedReflection_top (d : ℕ)
    (w : OAI.Topology.SingularHomology.Homology ℤ (puncturedSpace (Fin (d+2) → ℝ)) (d+1)) :
    OAI.Topology.SingularHomology.Homology.map ℤ
      (puncturedMap (reflectionEquiv (d+1))) (d+1) w = -w := by
  induction d with
  | zero =>
    exact puncturedReflection_succ 0 1 w
      (puncturedProduct_neg_one _ _ puncturedReflection_zero)
  | succ d ih =>
    exact puncturedReflection_succ (d+1) (d+2) w (puncturedProduct_neg _ _ d ih)

lemma mapsTo_punctured {d : ℕ} (L : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) :
    MapsTo (L : C((Fin d → ℝ), (Fin d → ℝ))) ({0}ᶜ) ({0}ᶜ) :=
  fun _ hx h => hx (L.injective (h.trans (map_zero L).symm))

lemma relative_reflection (d : ℕ) (z : Relative.Homology ℤ ({0}ᶜ : Set (Fin (d+1) → ℝ)) (d+1)) :
    (Relative.inducedMap ℤ _ _ (reflectionEquiv d : C((Fin (d+1) → ℝ), (Fin (d+1) → ℝ)))
      (mapsTo_punctured (reflectionEquiv d))).homologyMap (d+1) z = -z := by
  let U : Set (Fin (d+1) → ℝ) := {0}ᶜ
  let f : C((Fin (d+1) → ℝ), (Fin (d+1) → ℝ)) := reflectionEquiv d
  have hf : MapsTo f U U := mapsTo_punctured (reflectionEquiv d)
  let S := Chains.supportedComplex ℤ U
  have : Subsingleton ((singularComplex ℤ (Fin (d+1) → ℝ)).Homology (d+1)) :=
    Chains.subsingleton_of_contractible ℤ d
  have hinj : Function.Injective (S.shortExact.connecting d) :=
    ExactPair.injective_of_subsingleton (S.shortExact.exact_right d)
  let r := Subcomplex.restrictMap (f := inducedMap ℤ f) (A := S) (F := S)
    (Chains.push_supportedIn ℤ f hf)
  have hnat (y : Relative.Homology ℤ U (d+1)) :
      S.shortExact.connecting d ((Relative.inducedMap ℤ U U f hf).homologyMap (d+1) y) =
        r.homologyMap d (S.shortExact.connecting d y) :=
    LinearMap.congr_fun (S.shortExact.connecting_natural S.shortExact
      (a := r) (b := inducedMap ℤ f) (c := Relative.inducedMap ℤ U U f hf) rfl rfl d) y
  have hsub (y : OAI.Topology.SingularHomology.Homology ℤ (↥U) d) :
      r.homologyMap d (Relative.subspaceEquiv ℤ U d y) =
        Relative.subspaceEquiv ℤ U d (OAI.Topology.SingularHomology.Homology.map ℤ
          (puncturedMap (reflectionEquiv d)) d y) := by
    obtain ⟨c, hc, rfl⟩ := (singularComplex ℤ (↥U)).exists_representative d y
    refine congrArg (S.complex.quotientMap d) (Subtype.ext (Subtype.ext ?_))
    change Chains.push ℤ f d (Chains.push ℤ (Chains.inclusion U) d c) =
      Chains.push ℤ (Chains.inclusion U) d
        (Chains.push ℤ (puncturedMap (reflectionEquiv d)) d c)
    refine (push_comp ℤ (Chains.inclusion U) f d c).trans ?_
    exact (push_comp ℤ (puncturedMap (reflectionEquiv d)) (Chains.inclusion U) d c).symm
  have hneg : r.homologyMap d (S.shortExact.connecting d z) = -(S.shortExact.connecting d z) := by
    obtain ⟨y, hy⟩ := (Relative.subspaceEquiv ℤ U d).surjective (S.shortExact.connecting d z)
    rw [← hy, hsub, ← map_neg]
    refine congrArg (Relative.subspaceEquiv ℤ U d) ?_
    cases d with
    | zero =>
      refine puncturedReflection_zero y ?_
      have h0 : S.inclusion.homologyMap 0 (S.shortExact.connecting 0 z) = 0 :=
        (S.shortExact.exact_left 0).apply_apply_eq_zero z
      rw [← hy, Relative.inclusion_subspaceEquiv] at h0
      exact (OAI.Topology.SingularHomology.Homology.augment_map ℤ (Chains.inclusion U) y).symm.trans
        ((congrArg (OAI.Topology.SingularHomology.Homology.augment ℤ) h0).trans (map_zero _))
    | succ d => exact puncturedReflection_top d y
  apply hinj
  rw [hnat, hneg, map_neg]

end Reflection

end Novikov
