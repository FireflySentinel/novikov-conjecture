module

public import Novikov.GroupRingCap
public import Mathlib.RepresentationTheory.Subrepresentation
public import Mathlib.LinearAlgebra.Finsupp.Supported

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Representation
open scoped Classical Simplicial BigOperators

namespace Novikov

universe u

variable {G : Type u} [Group G] {S T : SSet.{u}} {A : SimplicialGroupAction G S} {f : S ⟶ T}

def simplexFaceSupport (n : ℕ) (c : freeSimplicialChain T n) (q : ℕ) : Finset (T _⦋q⦌) :=
  if q≤n then
    c.support.biUnion (fun x =>
      (@Finset.univ (⦋q⦌ ⟶ ⦋n⦌) (Fintype.ofFinite _)).image (fun θ=>T.map θ.op x))
  else ∅

theorem mem_simplexFaceSupport (n : ℕ) (c : freeSimplicialChain T n) (q : ℕ) (x : T _⦋q⦌) :
    x∈simplexFaceSupport n c q ↔ q≤n ∧ ∃ y∈c.support, ∃ θ : ⦋q⦌ ⟶ ⦋n⦌, T.map θ.op y=x := by
  unfold simplexFaceSupport
  split <;> rename_i h
  · simp [h]
  · simp [h]

theorem simplexFaceSupport_face (n : ℕ) (c : freeSimplicialChain T n) (q : ℕ) (i : Fin (q+2))
    (x : T _⦋q+1⦌) (hx : x∈simplexFaceSupport n c (q+1)) :
    T.δ i x ∈ simplexFaceSupport n c q := by
  obtain ⟨h,y,hy,θ,rfl⟩ := (mem_simplexFaceSupport n c (q+1) x).mp hx
  refine (mem_simplexFaceSupport n c q _).mpr ⟨by omega,y,hy,SimplexCategory.δ i ≫ θ,?_⟩
  rw [op_comp,Functor.map_comp]
  rfl

def coverSupportedSubmodule (q : ℕ) (D : Set (T _⦋q⦌)) : Submodule ℚ (freeSimplicialChain S q) :=
  Finsupp.supported ℚ ℚ (f.app _ ⁻¹' D)

theorem coverSupported_single (q : ℕ) (D : Set (T _⦋q⦌)) (x : S _⦋q⦌) (hx : f.app _ x∈D) (r : ℚ) :
    Finsupp.single x r∈coverSupportedSubmodule (f:=f) q D := by
  exact Finsupp.single_mem_supported ℚ r hx

variable (P : FreeSimplicialOrbit A f)

def coverSupportedRep (q : ℕ) (D : Set (T _⦋q⦌)) : Subrepresentation (equivariantChainRep A q) where
  toSubmodule:=coverSupportedSubmodule (f:=f) q D
  apply_mem_toSubmodule g z hz := by
    change z∈Finsupp.supported ℚ ℚ (f.app _ ⁻¹' D) at hz
    rw [Finsupp.supported_eq_span_single] at hz
    induction hz using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a,ha,rfl⟩ := hx
      rw [equivariantChainRep_single]
      apply coverSupported_single
      rwa [P.equivariant]
    | zero => simp
    | add x y _ _ hx hy =>
      rw [map_add]
      exact (coverSupportedSubmodule q D).add_mem hx hy
    | smul r x _ hx =>
      rw [map_smul]
      exact (coverSupportedSubmodule q D).smul_mem r hx

include P in
theorem coverSupported_groupRingAction (q : ℕ) (D : Set (T _⦋q⦌)) (r : MonoidAlgebra ℚ G)
    (x : freeSimplicialChain S q) (hx : x∈coverSupportedSubmodule (f:=f) q D) :
    groupRingChainAction A q r x ∈ coverSupportedSubmodule (f:=f) q D := by
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simpa only [map_add,LinearMap.add_apply] using (coverSupportedSubmodule q D).add_mem ha hb
  | single g a =>
    simp only [groupRingChainAction,Representation.asAlgebraHom_single,LinearMap.smul_apply]
    exact (coverSupportedSubmodule q D).smul_mem a ((coverSupportedRep P q D).apply_mem_toSubmodule g hx)

theorem coverSupported_boundary (q : ℕ) (D : Set (T _⦋q+1⦌)) (E : Set (T _⦋q⦌))
    (h : ∀ i : Fin (q+2), ∀ x∈D, T.δ i x∈E)
    (z : freeSimplicialChain S (q+1)) (hz : z∈coverSupportedSubmodule (f:=f) (q+1) D) :
    freeSimplicialBoundary S q z∈coverSupportedSubmodule (f:=f) q E := by
  change z∈Finsupp.supported ℚ ℚ (f.app _ ⁻¹' D) at hz
  rw [Finsupp.supported_eq_span_single] at hz
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a,ha,rfl⟩ := hx
    rw [freeSimplicialBoundary_single]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    apply coverSupported_single
    rw [SSet.δ_naturality_apply]
    exact h i _ ha
  | zero => simp
  | add x y _ _ hx hy =>
    rw [map_add]
    exact (coverSupportedSubmodule q E).add_mem hx hy
  | smul r x _ hx =>
    rw [map_smul]
    exact (coverSupportedSubmodule q E).smul_mem r hx

include P in
theorem groupRingCapPair_supported (p q : ℕ) (φ : groupRingCochain A p) (z : S _⦋p⦌ × S _⦋q⦌)
    (D : Set (T _⦋q⦌)) (hz : f.app _ z.2∈D) :
    groupRingCapPair A p q φ z∈coverSupportedSubmodule (f:=f) q D := by
  apply coverSupported_groupRingAction P
  exact coverSupported_single q D z.2 hz 1

theorem groupRingCap_supported (p q n : ℕ) (h : p+q=n) (φ : groupRingCochain A p)
    (c : freeSimplicialChain T n) :
    groupRingCap P p q n h φ c∈coverSupportedSubmodule (f:=f) q (simplexFaceSupport n c q : Set _) := by
  have hi : ∀ x∈c.support, groupRingCap P p q n h φ (Finsupp.single x (c x))∈
      coverSupportedSubmodule (f:=f) q (simplexFaceSupport n c q : Set _) := by
    intro x hx
    simp only [groupRingCap,LinearMap.comp_apply,orbitAlexanderWhitneyComponent,Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single,groupRingOrbitCap_single]
    apply Submodule.smul_mem
    apply groupRingCapPair_supported P
    change f.app _ (simplexRestriction S p q n h.le (orbitSection P n x))∈_
    rw [simplexRestriction_natural,orbitSection_apply]
    exact (mem_simplexFaceSupport n c q _).mpr ⟨by omega,x,hx,simplexInterval p q n h.le,rfl⟩
  have he : groupRingCap P p q n h φ c=∑ x ∈ c.support, groupRingCap P p q n h φ (Finsupp.single x (c x)) := by
    rw [← map_sum]
    exact congrArg _ (Finsupp.sum_single c).symm
  rw [he]
  exact Submodule.sum_mem _ hi

def coverSupportedBasisEquiv (q : ℕ) (D : Set (T _⦋q⦌)) :
    D × G ≃ (f.app (op ⦋q⦌) ⁻¹' D : Set (S _⦋q⦌)) := by
  refine Equiv.ofBijective (fun bg=>⟨orbitEquiv P q (bg.1.val,bg.2),?_⟩) ⟨?_,?_⟩
  · have h : f.app _ (orbitEquiv P q (bg.1.val,bg.2))=bg.1.val := by
      change f.app _ (@SMul.smul G _ (A.action q).toSMul bg.2 (orbitSection P q bg.1.val))=_
      rw [P.equivariant,orbitSection_apply]
    change f.app _ (orbitEquiv P q (bg.1.val,bg.2))∈D
    rw [h]
    exact bg.1.property
  · rintro ⟨x,g⟩ ⟨y,h⟩ he
    have e := (orbitEquiv P q).injective (congrArg Subtype.val he)
    exact Prod.ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (fun v : T _⦋q⦌ × G => v.2) e)
  · intro x
    obtain ⟨⟨y,g⟩,hy⟩ := (orbitEquiv P q).surjective x.val
    have hy' : f.app _ x.val=y := by
      rw [← hy]
      change f.app _ (@SMul.smul G _ (A.action q).toSMul g (orbitSection P q y))=_
      rw [P.equivariant,orbitSection_apply]
    exact ⟨(⟨y,hy' ▸ x.property⟩,g),Subtype.ext hy⟩

def coverSupportedFreeLinearEquiv (q : ℕ) (D : Set (T _⦋q⦌)) :
    (D →₀ MonoidAlgebra ℚ G) ≃ₗ[ℚ] (coverSupportedRep P q D).toSubmodule := by
  change (D →₀ MonoidAlgebra ℚ G) ≃ₗ[ℚ] Finsupp.supported ℚ ℚ (f.app (op ⦋q⦌) ⁻¹' D)
  exact (((Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv ℚ)).trans
    (Finsupp.curryLinearEquiv ℚ).symm).trans (Finsupp.domLCongr (R := ℚ) (coverSupportedBasisEquiv P q D))).trans
      (Finsupp.supportedEquivFinsupp (R:=ℚ) (f.app (op ⦋q⦌) ⁻¹' D)).symm

theorem coverSupportedFreeLinearEquiv_single (q : ℕ) (D : Set (T _⦋q⦌)) (b : D) (k : G) (a : ℚ) :
    ((coverSupportedFreeLinearEquiv P q D (Finsupp.single b (MonoidAlgebra.single k a)) :
      (coverSupportedRep P q D).toSubmodule) : freeSimplicialChain S q) =
      Finsupp.single (orbitEquiv P q (b.val,k)) a := by
  have hc : (Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv ℚ))
      (Finsupp.single b (MonoidAlgebra.single k a)) = Finsupp.single b (Finsupp.single k a) := by
    rw [Finsupp.mapRange.linearEquiv_apply,Finsupp.mapRange_single]
    rfl
  have hs : (Finsupp.curryLinearEquiv ℚ).symm (Finsupp.single b (Finsupp.single k a)) =
      Finsupp.single (b,k) a := by
    ext z
    rcases z with ⟨b',k'⟩
    simp [Finsupp.single_apply]
  change ((Finsupp.supportedEquivFinsupp (R:=ℚ) (f.app (op ⦋q⦌) ⁻¹' D)).symm
    ((Finsupp.domLCongr (R:=ℚ) (coverSupportedBasisEquiv P q D))
      ((Finsupp.curryLinearEquiv ℚ).symm
        ((Finsupp.mapRange.linearEquiv (MonoidAlgebra.coeffLinearEquiv ℚ))
          (Finsupp.single b (MonoidAlgebra.single k a)))))).val = _
  rw [hc,hs,Finsupp.domLCongr_single,Finsupp.supportedEquivFinsupp_symm_single]
  rfl

def coverSupportedFreeIso (q : ℕ) (D : Set (T _⦋q⦌)) :
    Rep.free ℚ G D ≅ Rep.of (coverSupportedRep P q D).toRepresentation :=
  Rep.mkIso (Representation.Equiv.mk (coverSupportedFreeLinearEquiv P q D) (by
    intro g
    apply Finsupp.lhom_ext
    intro b c
    induction c using MonoidAlgebra.induction_linear with
    | zero => simp only [Finsupp.single_zero,map_zero]
    | add x y hx hy => rw [Finsupp.single_add,map_add,map_add,hx,hy]
    | single h a =>
      simp only [LinearMap.comp_apply,Representation.free_single_single]
      apply Subtype.ext
      change (coverSupportedFreeLinearEquiv P q D (Finsupp.single b (MonoidAlgebra.single (g*h) a))).val =
        (equivariantChainRep A q) g (coverSupportedFreeLinearEquiv P q D
          (Finsupp.single b (MonoidAlgebra.single h a))).val
      rw [coverSupportedFreeLinearEquiv_single,coverSupportedFreeLinearEquiv_single,
        equivariantChainRep_single,orbitEquiv_equivariant]))

theorem coverSupportedProjective (q : ℕ) (D : Set (T _⦋q⦌)) :
    Projective (Rep.of (coverSupportedRep P q D).toRepresentation) :=
  Projective.of_iso (coverSupportedFreeIso P q D) inferInstance

def faceSupportCoverDegree (n : ℕ) (z : freeSimplicialChain T n) (q : ℕ) : Rep.{u} ℚ G :=
  Rep.of (coverSupportedRep P q (simplexFaceSupport n z q : Set _)).toRepresentation

def faceSupportCoverBoundary (n : ℕ) (z : freeSimplicialChain T n) (q : ℕ) :
    faceSupportCoverDegree P n z (q+1) ⟶ faceSupportCoverDegree P n z q :=
  Rep.ofHom ⟨{
    toFun := fun c=>⟨freeSimplicialBoundary S q c.val,
      coverSupported_boundary q _ _ (fun i x hx => simplexFaceSupport_face n z q i x hx) c.val c.property⟩
    map_add' := fun x y => Subtype.ext (map_add (freeSimplicialBoundary S q) x.val y.val)
    map_smul' := fun r x => Subtype.ext (map_smul (freeSimplicialBoundary S q) r x.val) }, by
    intro g
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact Rep.hom_comm_apply (equivariantChainBoundary A q) g c.val⟩

def faceSupportCoverChain (n : ℕ) (z : freeSimplicialChain T n) : ChainComplex (Rep.{u} ℚ G) ℕ :=
  ChainComplex.of (faceSupportCoverDegree P n z) (faceSupportCoverBoundary P n z) (by
    intro q
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro c
    apply Subtype.ext
    exact freeSimplicialBoundary_sq_zero S q c.val)

def faceSupportCoverInclusion (n : ℕ) (z : freeSimplicialChain T n) :
    faceSupportCoverChain P n z ⟶ equivariantSimplicialComplex A :=
  ChainComplex.ofHom (fun q=>Rep.ofHom ⟨(coverSupportedRep P q (simplexFaceSupport n z q : Set (T _⦋q⦌))).toSubmodule.subtype,by
    intro g
    rfl⟩) (by
    intro q
    rw [equivariantSimplicialComplex_d]
    simp only [faceSupportCoverChain,ChainComplex.of_d]
    apply Rep.hom_ext
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro c
    rfl)

theorem faceSupportCoverFree (n : ℕ) (z : freeSimplicialChain T n) (q : ℕ) :
    Nonempty (Rep.free ℚ G {x : T _⦋q⦌ // x∈simplexFaceSupport n z q} ≅ (faceSupportCoverChain P n z).X q) :=
  ⟨coverSupportedFreeIso P q (simplexFaceSupport n z q : Set _)⟩

theorem faceSupportCoverProjective (n : ℕ) (z : freeSimplicialChain T n) (q : ℕ) :
    Projective ((faceSupportCoverChain P n z).X q) := by
  change Projective (Rep.of (coverSupportedRep P q (simplexFaceSupport n z q : Set (T _⦋q⦌))).toRepresentation)
  exact coverSupportedProjective P q _

theorem faceSupportCoverZero (n : ℕ) (z : freeSimplicialChain T n) (q : ℕ) (hq : n<q) :
    IsZero ((faceSupportCoverChain P n z).X q) := by
  have h : simplexFaceSupport n z q=∅ := by simp [simplexFaceSupport,not_le.mpr hq]
  have he : (coverSupportedRep P q (simplexFaceSupport n z q : Set (T _⦋q⦌))).toSubmodule=⊥ := by
    change Finsupp.supported ℚ ℚ (f.app (op ⦋q⦌) ⁻¹' (simplexFaceSupport n z q : Set _))=⊥
    simp [h]
  apply (IsZero.iff_id_eq_zero _).mpr
  apply Rep.hom_ext
  apply IntertwiningMap.ext
  apply LinearMap.ext
  intro c
  apply Subtype.ext
  change c.val = (0 : freeSimplicialChain S q)
  let x : freeSimplicialChain S q := c.val
  have hc : x∈(coverSupportedRep P q (simplexFaceSupport n z q : Set (T _⦋q⦌))).toSubmodule := c.property
  rw [he] at hc
  simpa using hc

end Novikov
