module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
public import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.normalization_h1_finite
public import HodgeAtoms.Nodes.«def».stack_layer.special_point_count
import TauCeti.AlgebraicGeometry.Blowup.Modification
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Dense
import TauCeti.AlgebraicGeometry.Normalization.IsIso

/-!
# Stability as the log-canonical inequality

Tau Ceti's `PrestableMap.IsStableMap` asks for positive log-canonical degree of every contracted
vertex of the dual graph of every geometric fibre. The vertices of the dual graph are the
normalizations of the irreducible components of the fibre, so stability is exactly the inequality
`2 g(Ẽ) - 2 + #(special points of Ẽ) > 0` on every contracted component `E`, with `Ẽ` the relative
normalization of `Spec κ(η_E) ⟶ C_s`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- If `f = e ≫ t ≫ g` with `e` an isomorphism and `g` integral, and the normalization along
`t ≫ g` is the source of `g`, then so is the normalization along `f`. -/
private theorem exists_normalization_iso_of_isIso {A B N Y : Scheme.{u}} (f : A ⟶ Y) (e : A ⟶ B)
    [IsIso e] (t : B ⟶ N) (g : N ⟶ Y) [IsIntegralHom g] [QuasiCompact f] [QuasiSeparated f]
    [QuasiCompact (t ≫ g)] [QuasiSeparated (t ≫ g)] (hf : f = e ≫ t ≫ g)
    (h : IsIso ((t ≫ g).normalizationDesc t g rfl)) :
    ∃ ψ : f.normalization ≅ N, ψ.hom ≫ g = f.fromNormalization := by
  set k := t ≫ g
  have H₁ : f = (e ≫ k.toNormalization) ≫ k.fromNormalization := by simp [hf]
  have H₂ : k = (inv e ≫ f.toNormalization) ≫ f.fromNormalization := by simp [hf]
  let hom := f.normalizationDesc _ _ H₁
  let inv' := k.normalizationDesc _ _ H₂
  have hhom : hom ≫ k.fromNormalization = f.fromNormalization := f.normalizationDesc_comp _ _ H₁
  have hinv : inv' ≫ f.fromNormalization = k.fromNormalization := k.normalizationDesc_comp _ _ H₂
  let φ : f.normalization ≅ k.normalization := by
    refine ⟨hom, inv', ?_, ?_⟩
    · refine Scheme.Hom.normalization.hom_ext _ _ _ f.fromNormalization ?_ ?_ ?_
      · simp [hom, inv']
      · rw [Category.assoc, hinv, hhom]
      · simp
    · refine Scheme.Hom.normalization.hom_ext _ _ _ k.fromNormalization ?_ ?_ ?_
      · simp [hom, inv']
      · rw [Category.assoc, hhom, hinv]
      · simp
  refine ⟨φ ≪≫ asIso (k.normalizationDesc t g rfl), ?_⟩
  simp only [Iso.trans_hom, asIso_hom, Category.assoc]
  rw [k.normalizationDesc_comp]
  exact hhom

section Vertex

variable {K : Type u} [Field K] (X : Scheme.{u}) [X.Over (Spec (.of K))]
  [PrestableFamily (X ↘ Spec (.of K))]

/-- A component of the blowup is the closure of its generic point. -/
private theorem closure_genericPoint (v : irreducibleComponents (X.singularLocus K).blowup) :
    closure {v.property.1.genericPoint} = (v : Set (X.singularLocus K).blowup) := by
  have hg := v.property.1.isGenericPoint_genericPoint_closure
  rwa [(isClosed_of_mem_irreducibleComponents _ v.property).closure_eq] at hg

/-- The generic point of a component of the blowup of a prestable curve along its singular
subscheme lies over the smooth locus. -/
private theorem blowupToBase_genericPoint_mem_smoothLocus
    (v : irreducibleComponents (X.singularLocus K).blowup) :
    (X.singularLocus K).blowupToBase v.property.1.genericPoint ∈
      (X ↘ Spec (.of K)).smoothLocus := by
  have hred : GeometricallyReduced (X ↘ Spec (.of K)) :=
    (PrestableFamily.atWorstNodalOfRelativeDimensionOne
      (f := X ↘ Spec (.of K))).geometricallyReduced
  have hd : Dense ((X ↘ Spec (.of K)).smoothLocus : Set X) :=
    (X ↘ Spec (.of K)).dense_smoothLocus_of_geometricallyReduced
  have hint : interior ((X.singularLocus K).support : Set X) = ∅ := by
    rw [X.support_singularLocus_eq_compl_smoothLocus, interior_compl, hd.closure_eq,
      Set.compl_univ]
  have hw := (X.singularLocus K).witness_blowupToBase hint
  have hv : IsOpen (v : Set (X.singularLocus K).blowup) := by
    simpa using (X.blowupComponent v).isOpen
  obtain ⟨b, hbv, hb⟩ := hw.dense_preimage.inter_open_nonempty _ hv v.property.1.nonempty
  have hg : IsGenericPoint v.property.1.genericPoint (v : Set (X.singularLocus K).blowup) :=
    closure_genericPoint X v
  have hmem := (hg.mem_open_set_iff ((X.singularLocus K).blowupToBase ⁻¹ᵁ
    (X.singularLocus K).support.compl).isOpen).2 ⟨b, hbv, hb⟩
  by_contra hn
  exact hmem ((X.mem_support_singularLocus_iff_notMem_smoothLocus (R := K) _).2 hn)

/-- Every component of a prestable curve is the image of a component of the blowup. -/
private theorem exists_image_blowupToBase_eq {E : Set X} (hE : E ∈ irreducibleComponents X) :
    ∃ v : irreducibleComponents (X.singularLocus K).blowup,
      (X.singularLocus K).blowupToBase '' (v : Set _) = E := by
  have := X.isFinite_blowupToBase_singularLocus
    (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := X ↘ Spec (.of K)))
  obtain ⟨b, hb⟩ := (X.surjective_blowupToBase_singularLocus
    (PrestableFamily.atWorstNodalOfRelativeDimensionOne
      (f := X ↘ Spec (.of K)))).surj hE.1.genericPoint
  let v := TauCeti.irreducibleComponentOf b
  have hcl : IsClosed ((X.singularLocus K).blowupToBase '' (v : Set _)) :=
    (X.singularLocus K).blowupToBase.isClosedMap _
      (isClosed_of_mem_irreducibleComponents _ v.property)
  have hirr : IsIrreducible ((X.singularLocus K).blowupToBase '' (v : Set _)) :=
    v.property.1.image _ (Scheme.Hom.continuous _).continuousOn
  have hsub : E ⊆ (X.singularLocus K).blowupToBase '' (v : Set _) := by
    have hg := hE.1.isGenericPoint_genericPoint_closure
    rw [(isClosed_of_mem_irreducibleComponents _ hE).closure_eq] at hg
    rw [← hg.def]
    exact closure_minimal (Set.singleton_subset_iff.2
      ⟨b, TauCeti.mem_irreducibleComponentOf b, hb⟩) hcl
  exact ⟨v, (hE.2 hirr hsub).antisymm hsub⟩

/-- The images of the components of the blowup of a prestable curve are components of the
curve. -/
private theorem image_blowupToBase_mem_irreducibleComponents
    (v : irreducibleComponents (X.singularLocus K).blowup) :
    (X.singularLocus K).blowupToBase '' (v : Set _) ∈ irreducibleComponents X := by
  have hbU := blowupToBase_genericPoint_mem_smoothLocus X v
  obtain ⟨E, hE, hbE⟩ : ∃ E ∈ irreducibleComponents X,
      (X.singularLocus K).blowupToBase v.property.1.genericPoint ∈ E :=
    ⟨_, irreducibleComponent_mem_irreducibleComponents _, mem_irreducibleComponent⟩
  obtain ⟨w, hw⟩ := exists_image_blowupToBase_eq (K := K) X hE
  obtain ⟨c, hcw, hc⟩ := hw ▸ hbE
  have hcb := X.eq_of_blowupToBase_singularLocus_eq_of_mem_smoothLocus hc (hc ▸ hbU)
  subst hcb
  have hsub : (v : Set (X.singularLocus K).blowup) ⊆ w := by
    rw [← closure_genericPoint X v]
    exact closure_minimal (Set.singleton_subset_iff.2 hcw)
      (isClosed_of_mem_irreducibleComponents _ w.property)
  have hvw : (v : Set (X.singularLocus K).blowup) = w :=
    hsub.antisymm (v.property.2 w.property.1 hsub)
  rw [hvw, hw]
  exact hE

/-- The blowup is an isomorphism on residue fields over the smooth locus. -/
private theorem isIso_residueFieldMap_blowupToBase {b : (X.singularLocus K).blowup}
    (hb : (X.singularLocus K).blowupToBase b ∈ (X ↘ Spec (.of K)).smoothLocus) :
    IsIso ((X.singularLocus K).blowupToBase.residueFieldMap b) := by
  set ν := (X.singularLocus K).blowupToBase
  set U := (X ↘ Spec (.of K)).smoothLocus
  have : IsIso (ν ∣_ U) := X.isIso_blowupToBase_singularLocus_restrict_smoothLocus (R := K)
  have hop : IsOpenImmersion ((ν ⁻¹ᵁ U).ι ≫ ν) := by
    rw [← morphismRestrict_ι]; infer_instance
  let b' : (ν ⁻¹ᵁ U).toScheme := ⟨b, hb⟩
  have h₁ : IsIso (((ν ⁻¹ᵁ U).ι ≫ ν).residueFieldMap b') := inferInstance
  have h₂ : IsIso ((ν ⁻¹ᵁ U).ι.residueFieldMap b') := inferInstance
  rw [Scheme.residueFieldMap_comp] at h₁
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ (ν.residueFieldMap ((ν ⁻¹ᵁ U).ι b'))
    ((ν ⁻¹ᵁ U).ι.residueFieldMap b') h₂ h₁

/-- A component of the blowup of a prestable curve is the normalization of its image. -/
private theorem exists_normalization_iso_blowupComponent
    (v : irreducibleComponents (X.singularLocus K).blowup) {η : X}
    (hη : (X.singularLocus K).blowupToBase v.property.1.genericPoint = η) :
    ∃ ψ : (X.fromSpecResidueField η).normalization ≅ (X.blowupComponent v).toScheme,
      ψ.hom ≫ (X.blowupComponent v).ι ≫ (X.singularLocus K).blowupToBase =
        (X.fromSpecResidueField η).fromNormalization := by
  have := X.isFinite_blowupToBase_singularLocus
    (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := X ↘ Spec (.of K)))
  set N := X.blowupComponent v
  set ν := (X.singularLocus K).blowupToBase
  let ζ := genericPoint N.toScheme
  let g := N.ι ≫ ν
  have hζ : N.ι ζ = v.property.1.genericPoint := by
    have h₁ := (genericPoint_spec N.toScheme).image N.ι.continuous
    rw [Set.image_univ, Scheme.Opens.range_ι] at h₁
    have h₂ : closure (N : Set (X.singularLocus K).blowup) = (v : Set _) := by
      rw [Scheme.coe_blowupComponent,
        (isClosed_of_mem_irreducibleComponents _ v.property).closure_eq]
    rw [h₂] at h₁
    exact h₁.eq (closure_genericPoint X v)
  obtain rfl : g ζ = η := by
    rw [← hη, ← hζ, Scheme.Hom.comp_apply]
  have hcl : IsClosedImmersion N.ι := .of_isPreimmersion _ (by
    rw [Scheme.Opens.range_ι]
    exact (X.coe_blowupComponent v).symm ▸ isClosed_of_mem_irreducibleComponents _ v.property)
  have hg : IsIso (g.residueFieldMap ζ) := by
    have : IsIso (ν.residueFieldMap (N.ι ζ)) :=
      isIso_residueFieldMap_blowupToBase X (by
        rw [hζ]; exact blowupToBase_genericPoint_mem_smoothLocus X v)
    have h₂ : IsIso (N.ι.residueFieldMap ζ) := inferInstance
    rw [Scheme.residueFieldMap_comp]
    exact IsIso.comp_isIso' this h₂
  have hres : IsIso (N.toScheme.residue ζ) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    let : Field (N.toScheme.presheaf.stalk ζ) := inferInstanceAs (Field N.toScheme.functionField)
    exact ⟨(N.toScheme.residue ζ).hom.injective, IsLocalRing.residue_surjective⟩
  have hreg : ∀ x : N.toScheme, IsIntegrallyClosed (N.toScheme.presheaf.stalk x) := by
    intro x
    infer_instance
  have hfin : IsIntegralHom g := inferInstance
  refine exists_normalization_iso_of_isIso _
    (inv (Spec.map (g.residueFieldMap ζ)) ≫ Spec.map (N.toScheme.residue ζ))
    (N.toScheme.fromSpecStalk ζ) g ?_
    (isIso_normalizationDesc_fromSpecStalk_genericPoint hreg g)
  rw [Category.assoc, IsIso.eq_inv_comp, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    Scheme.fromSpecResidueField, Category.assoc]

end Vertex

section Count

variable {K : Type u} [Field K] [IsAlgClosed K] {n : ℕ}
  (P : PointedPrestableFamily (Spec (.of K)) n)

/-- The special points of a component of the blowup are its half-edges and markings. -/
private theorem valence_add_numMarkings_eq_ncard (v : P.dualGraph.Vertex) :
    P.dualGraph.valence v + P.dualGraph.numMarkings v =
      {b : (P.total.singularLocus K).blowup |
        b ∈ (P.total.dualGraphVertexEquiv P.markingPoint v : Set _) ∧
        ((P.total.singularLocus K).blowupToBase b ∉ P.toBase.smoothLocus ∨
          ∃ i : Fin n, (P.total.singularLocus K).blowupToBase b ∈
            Set.range (P.marking i))}.ncard := by
  classical
  set ν := (P.total.singularLocus K).blowupToBase
  set w := P.total.dualGraphVertexEquiv P.markingPoint v
  have hrange : ∀ i, Set.range (P.marking i) = {(P.markingPoint i : P.total)} := by
    intro i
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      rw [Subsingleton.elim t default, P.coe_markingPoint]
      exact Set.mem_singleton _
    · rintro rfl
      exact ⟨default, (P.coe_markingPoint i).symm⟩
  have hsurj := (P.total.surjective_blowupToBase_singularLocus (K := K)
    (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := P.total ↘ Spec (.of K)))).surj
  choose pt hpt using fun i : Fin n => hsurj (P.markingPoint i)
  let β : P.dualGraph.Edge × Fin 2 → (P.total.singularLocus K).blowup := fun h =>
    (P.total.branchPointEquiv (P.total.dualGraphEdgeEquiv P.markingPoint h.1) h.2 : _)
  have hβν : ∀ h, ν (β h) = (P.total.dualGraphEdgeEquiv P.markingPoint h.1 : P.total) :=
    fun h => P.total.blowupToBase_branchPointEquiv _ _
  have hβinj : Function.Injective β := by
    rintro ⟨e, i⟩ ⟨e', i'⟩ h
    have he : P.total.dualGraphEdgeEquiv P.markingPoint e =
        P.total.dualGraphEdgeEquiv P.markingPoint e' :=
      Subtype.ext ((hβν (e, i)).symm.trans ((congrArg ν h).trans (hβν (e', i'))))
    obtain rfl := (P.total.dualGraphEdgeEquiv P.markingPoint).injective he
    exact Prod.ext rfl ((P.total.branchPointEquiv _).injective (Subtype.ext h))
  have hptinj : Function.Injective pt := by
    intro i j hij
    by_contra hne
    have h1 : (P.markingPoint i : P.total) = P.markingPoint j := by
      rw [← hpt i, ← hpt j, hij]
    exact Set.disjoint_left.1 (P.pairwise_disjoint_range hne)
      (hrange i ▸ rfl : (P.markingPoint i : P.total) ∈ Set.range (P.marking i))
      (hrange j ▸ h1 : (P.markingPoint i : P.total) ∈ Set.range (P.marking j))
  have hset : {b : (P.total.singularLocus K).blowup | b ∈ (w : Set _) ∧
        (ν b ∉ P.toBase.smoothLocus ∨ ∃ i : Fin n, ν b ∈ Set.range (P.marking i))} =
      β '' {h | P.dualGraph.endpoint h.1 h.2 = v} ∪ pt '' {i | P.dualGraph.marking i = v} := by
    ext b
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image]
    constructor
    · rintro ⟨hb, hb' | ⟨i, hi⟩⟩
      · left
        let x : ↥(((P.total ↘ Spec (.of K)).smoothLocus : Set P.total)ᶜ) := ⟨ν b, hb'⟩
        obtain ⟨e, he⟩ := (P.total.dualGraphEdgeEquiv P.markingPoint).surjective x
        obtain ⟨j, hj⟩ := (P.total.branchPointEquiv
          (P.total.dualGraphEdgeEquiv P.markingPoint e)).surjective ⟨b, by rw [he]; rfl⟩
        have hβ : β (e, j) = b := congrArg Subtype.val hj
        refine ⟨(e, j), ?_, hβ⟩
        apply (P.total.dualGraphVertexEquiv P.markingPoint).injective
        exact (P.total.dualGraphVertexEquiv_endpoint_eq_iff P.markingPoint _ j w).2
          (show β (e, j) ∈ (w : Set _) by rw [hβ]; exact hb)
      · right
        rw [hrange] at hi
        have hbi : b = pt i := P.total.eq_of_blowupToBase_singularLocus_eq_of_mem_smoothLocus
          (hi.trans (hpt i).symm) (by rw [show ν b = _ from hi]; exact (P.markingPoint i).2)
        refine ⟨i, ?_, hbi.symm⟩
        apply (P.total.dualGraphVertexEquiv P.markingPoint).injective
        exact (P.total.dualGraphVertexEquiv_marking_eq_iff P.markingPoint i (hpt i) w).2
          (hbi ▸ hb)
    · rintro (⟨h, hh, rfl⟩ | ⟨i, hi, rfl⟩)
      · refine ⟨?_, Or.inl ?_⟩
        · rw [show w = _ from congrArg _ hh.symm]
          exact P.total.branchPointEquiv_mem_dualGraph_endpoint P.markingPoint h.1 h.2
        · rw [hβν]
          exact (P.total.dualGraphEdgeEquiv P.markingPoint h.1).2
      · refine ⟨?_, Or.inr ⟨i, ?_⟩⟩
        · rw [show w = _ from congrArg _ hi.symm]
          exact P.total.mem_dualGraph_marking P.markingPoint i (hpt i)
        · rw [hrange]
          exact hpt i
  have hdisj : Disjoint (β '' {h | P.dualGraph.endpoint h.1 h.2 = v})
      (pt '' {i | P.dualGraph.marking i = v}) := by
    rw [Set.disjoint_left]
    rintro _ ⟨h, -, rfl⟩ ⟨i, -, hi⟩
    have h1 := hβν h
    rw [← hi, hpt i] at h1
    exact (P.total.dualGraphEdgeEquiv P.markingPoint h.1).2 (h1 ▸ (P.markingPoint i).2)
  rw [hset, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ hβinj, Set.ncard_image_of_injective _ hptinj,
    TauCeti.DualGraph.valence_def, TauCeti.DualGraph.numMarkings_def,
    ← Set.ncard_coe_finset, ← Set.ncard_coe_finset]
  simp

end Count

section Fiber

variable {K : Type u} [Field K] [IsAlgClosed K] {V : Scheme.{u}} {q : V ⟶ Spec (.of K)} {n : ℕ}

/-- The log-canonical degree of a vertex, read on the normalization of its image. -/
private theorem logCanonicalDegree_eq (P : PointedPrestableFamily (Spec (.of K)) n)
    (v : P.dualGraph.Vertex) {η : P.total}
    (hη : (P.total.singularLocus K).blowupToBase
      (P.total.dualGraphVertexEquiv P.markingPoint v).property.1.genericPoint = η) :
    letI : (P.total.fromSpecResidueField η).normalization.Over (Spec (.of K)) :=
      ⟨(P.total.fromSpecResidueField η).fromNormalization ≫ P.toBase⟩
    haveI := finiteDimensional_cohomology_one_normalization_fromSpecResidueField K P.toBase η
    P.dualGraph.logCanonicalDegree v =
      2 * ((P.total.fromSpecResidueField η).normalization.genus K : ℤ) - 2 +
        (specialPointCount P η : ℤ) := by
  obtain ⟨ψ, hψ⟩ := exists_normalization_iso_blowupComponent P.total
    (P.total.dualGraphVertexEquiv P.markingPoint v) hη
  let : (P.total.fromSpecResidueField η).normalization.Over (Spec (.of K)) :=
    ⟨(P.total.fromSpecResidueField η).fromNormalization ≫ P.toBase⟩
  have := finiteDimensional_cohomology_one_normalization_fromSpecResidueField K P.toBase η
  have hover : ψ.hom.IsOver (Spec (.of K)) := ⟨by
    rw [Scheme.blowupComponent_over, reassoc_of% hψ]
    rfl⟩
  have hgenus : (P.total.fromSpecResidueField η).normalization.genus K =
      P.dualGraph.genus v := by
    rw [Scheme.dualGraph_genus]
    exact genus_eq_of_isIso K ψ.hom
  have hcount : specialPointCount P η =
      P.dualGraph.valence v + P.dualGraph.numMarkings v := by
    rw [valence_add_numMarkings_eq_ncard]
    let N := P.total.blowupComponent (P.total.dualGraphVertexEquiv P.markingPoint v)
    have hinj : Function.Injective (ψ.hom ≫ N.ι) := (ψ.hom ≫ N.ι).isEmbedding.injective
    rw [specialPointCount, ← Set.ncard_image_of_injective _ hinj]
    congr 1
    have hpt : ∀ x, (P.total.singularLocus K).blowupToBase ((ψ.hom ≫ N.ι) x) =
        (P.total.fromSpecResidueField η).fromNormalization x := by
      intro x
      rw [← hψ]
      simp only [Scheme.Hom.comp_apply]
      rfl
    ext b
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨?_, by rw [hpt]; exact hx⟩
      rw [← P.total.coe_blowupComponent]
      have : (ψ.hom ≫ N.ι) x = N.ι (ψ.hom x) := Scheme.Hom.comp_apply _ _ _
      rw [this]
      exact (ψ.hom x).2
    · rintro ⟨hb, hb'⟩
      rw [← P.total.coe_blowupComponent] at hb
      let y : N.toScheme := ⟨b, hb⟩
      have hy : (ψ.hom ≫ N.ι) (ψ.inv y) = b := by
        rw [← Scheme.Hom.comp_apply, Iso.inv_hom_id_assoc]
        rfl
      refine ⟨ψ.inv y, ?_, hy⟩
      rw [← hy, hpt] at hb'
      exact hb'
  rw [TauCeti.DualGraph.logCanonicalDegree_def, hgenus, hcount]
  push_cast
  ring

/-- A prestable map over an algebraically closed field is a stable fibre exactly when each
contracted component has positive log-canonical degree on its normalization. -/
private theorem isStableFiber_iff_normalization (F : PrestableMap q n) :
    F.IsStableFiber ↔ ∀ (E : Set F.curve.total) (hE : F.IsContractedComponent E),
      let C := F.curve
      let f := C.total.fromSpecResidueField hE.mem_irreducibleComponents.1.genericPoint
      let ν := f.fromNormalization
      letI : f.normalization.Over (Spec (.of K)) := ⟨ν ≫ C.toBase⟩
      haveI := finiteDimensional_cohomology_one_normalization_fromSpecResidueField K C.toBase
        hE.mem_irreducibleComponents.1.genericPoint
      0 < 2 * (f.normalization.genus K : ℤ) - 2 +
        (specialPointCount C hE.mem_irreducibleComponents.1.genericPoint : ℤ) := by
  have hgen : ∀ (w : irreducibleComponents (F.curve.total.singularLocus K).blowup)
      (E : Set F.curve.total) (hE : E ∈ irreducibleComponents F.curve.total),
      (F.curve.total.singularLocus K).blowupToBase '' (w : Set _) = E →
      (F.curve.total.singularLocus K).blowupToBase w.property.1.genericPoint =
        hE.1.genericPoint := by
    intro w E hE h
    have := F.curve.total.isFinite_blowupToBase_singularLocus
      (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := F.curve.total ↘ Spec (.of K)))
    have h₁ := IsGenericPoint.image (closure_genericPoint (K := K) F.curve.total w)
      (F.curve.total.singularLocus K).blowupToBase.continuous
    have hcl := isClosed_of_mem_irreducibleComponents _ hE
    rw [h, hcl.closure_eq] at h₁
    have h₂ := hE.1.isGenericPoint_genericPoint_closure
    rw [hcl.closure_eq] at h₂
    exact h₁.eq h₂
  rw [PrestableMap.isStableFiber_iff]
  constructor
  · intro h E hE
    obtain ⟨w, hw⟩ := exists_image_blowupToBase_eq (K := K) F.curve.total
      hE.mem_irreducibleComponents
    obtain ⟨v, rfl⟩ := (F.curve.total.dualGraphVertexEquiv F.curve.markingPoint).surjective w
    have hv : F.IsContractedVertex v := by
      rw [PrestableMap.isContractedVertex_iff_image, hw]
      exact hE.subsingleton_image
    have := h v hv
    rwa [logCanonicalDegree_eq F.curve v (hgen _ E hE.mem_irreducibleComponents hw)] at this
  · intro h v hv
    have hE : F.IsContractedComponent ((F.curve.total.singularLocus K).blowupToBase ''
        (F.curve.total.dualGraphVertexEquiv F.curve.markingPoint v : Set _)) :=
      F.isContractedComponent_iff.2
        ⟨image_blowupToBase_mem_irreducibleComponents F.curve.total _,
          (F.isContractedVertex_iff_image v).1 hv⟩
    rw [logCanonicalDegree_eq F.curve v (hgen _ _ hE.mem_irreducibleComponents rfl)]
    exact h _ hE

end Fiber

/-- A prestable map `F` is stable exactly when, for every algebraically closed field `K`, every
geometric point `s : Spec K ⟶ S` and every irreducible component `E` of the fibre `C_s` that
`F_s` contracts, the normalization `ν : Ẽ ⟶ C_s` of `E` (viewed over `K` through `C_s ⟶ Spec K`)
satisfies `2 g(Ẽ) - 2 + #{x ∈ Ẽ | ν x is not in the smooth locus of C_s ⟶ Spec K, or is a marked
point} > 0`, the genus `g(Ẽ) = dim_K H¹(Ẽ, 𝒪_Ẽ)` being defined because `H¹(Ẽ, 𝒪_Ẽ)` is always
finite-dimensional. -/
@[blueprint "def.stack_layer.is_stable_map.iff_log_canonical"]
theorem isStableMap_iff {V S : Scheme.{u}} {q : V ⟶ S} {n : ℕ} (F : PrestableMap q n) :
    PrestableMap.IsStableMap F ↔
      ∀ (K : Type u) [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ S)
        (E : Set (F.pullback s).curve.total) (hE : (F.pullback s).IsContractedComponent E),
        let C := (F.pullback s).curve
        let f := C.total.fromSpecResidueField hE.mem_irreducibleComponents.1.genericPoint
        let ν := f.fromNormalization
        letI : f.normalization.Over (Spec (.of K)) := ⟨ν ≫ C.toBase⟩
        haveI := finiteDimensional_cohomology_one_normalization_fromSpecResidueField K C.toBase
          hE.mem_irreducibleComponents.1.genericPoint
        0 < 2 * (f.normalization.genus K : ℤ) - 2 +
          (specialPointCount C hE.mem_irreducibleComponents.1.genericPoint : ℤ) := by
  rw [PrestableMap.isStableMap_iff]
  exact forall_congr' fun K => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun s => isStableFiber_iff_normalization (F.pullback s)

end HodgeAtoms
