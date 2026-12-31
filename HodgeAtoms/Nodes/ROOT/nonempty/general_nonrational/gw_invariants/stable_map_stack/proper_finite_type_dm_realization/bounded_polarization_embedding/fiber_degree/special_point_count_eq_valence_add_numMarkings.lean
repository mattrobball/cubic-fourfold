module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.special_point_count
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.DualGraph
import TauCeti.AlgebraicGeometry.Blowup.Modification
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Dense
import TauCeti.AlgebraicGeometry.Normalization.IsIso

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The special-point count at the generic point of a component of a pointed prestable curve
over an algebraically closed field equals the valence plus the number of markings of the
corresponding vertex of the dual graph. -/
@[blueprint "special_point_count_eq_valence_add_numMarkings"]
theorem specialPointCount_eq_valence_add_numMarkings
    {K : Type u} [Field K] [IsAlgClosed K] {n : ℕ}
    (P : PointedPrestableFamily (Spec (.of K)) n) (v : P.dualGraph.Vertex) {η : P.total}
    (hη : (P.total.singularLocus K).blowupToBase
      (P.total.dualGraphVertexEquiv P.markingPoint v).property.1.genericPoint = η) :
    specialPointCount P η = P.dualGraph.valence v + P.dualGraph.numMarkings v := by
  classical
  -- If `f = e ≫ t ≫ g` with `e` an isomorphism and `g` integral, and the normalization along
  -- `t ≫ g` is the source of `g`, then so is the normalization along `f`.
  have hiso_of_isIso : ∀ {A B N Y : Scheme.{u}} (f : A ⟶ Y) (e : A ⟶ B) [IsIso e]
      (t : B ⟶ N) (g : N ⟶ Y) [IsIntegralHom g] [QuasiCompact f] [QuasiSeparated f]
      [QuasiCompact (t ≫ g)] [QuasiSeparated (t ≫ g)] (hf : f = e ≫ t ≫ g)
      (h : IsIso ((t ≫ g).normalizationDesc t g rfl)),
      ∃ ψ : f.normalization ≅ N, ψ.hom ≫ g = f.fromNormalization := by
    intro A B N Y f e _ t g _ _ _ _ _ hf h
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
  -- A component of the blowup is the closure of its generic point.
  have hclosure : ∀ w : irreducibleComponents (P.total.singularLocus K).blowup,
      closure {w.property.1.genericPoint} = (w : Set (P.total.singularLocus K).blowup) := by
    intro w
    have hg := w.property.1.isGenericPoint_genericPoint_closure
    rwa [(isClosed_of_mem_irreducibleComponents _ w.property).closure_eq] at hg
  -- The generic point of a component of the blowup lies over the smooth locus.
  have hgen_smooth : ∀ w : irreducibleComponents (P.total.singularLocus K).blowup,
      (P.total.singularLocus K).blowupToBase w.property.1.genericPoint ∈
        (P.total ↘ Spec (.of K)).smoothLocus := by
    intro w
    have hred : GeometricallyReduced (P.total ↘ Spec (.of K)) :=
      (PrestableFamily.atWorstNodalOfRelativeDimensionOne
        (f := P.total ↘ Spec (.of K))).geometricallyReduced
    have hd : Dense ((P.total ↘ Spec (.of K)).smoothLocus : Set P.total) :=
      (P.total ↘ Spec (.of K)).dense_smoothLocus_of_geometricallyReduced
    have hint : interior ((P.total.singularLocus K).support : Set P.total) = ∅ := by
      rw [P.total.support_singularLocus_eq_compl_smoothLocus, interior_compl, hd.closure_eq,
        Set.compl_univ]
    have hw := (P.total.singularLocus K).witness_blowupToBase hint
    have hv : IsOpen (w : Set (P.total.singularLocus K).blowup) := by
      simpa using (P.total.blowupComponent w).isOpen
    obtain ⟨b, hbv, hb⟩ := hw.dense_preimage.inter_open_nonempty _ hv w.property.1.nonempty
    have hg : IsGenericPoint w.property.1.genericPoint (w : Set (P.total.singularLocus K).blowup) :=
      hclosure w
    have hmem := (hg.mem_open_set_iff ((P.total.singularLocus K).blowupToBase ⁻¹ᵁ
      (P.total.singularLocus K).support.compl).isOpen).2 ⟨b, hbv, hb⟩
    by_contra hn
    exact hmem ((P.total.mem_support_singularLocus_iff_notMem_smoothLocus (R := K) _).2 hn)
  -- The blowup is an isomorphism on residue fields over the smooth locus.
  have hiso_res : ∀ {b : (P.total.singularLocus K).blowup},
      (P.total.singularLocus K).blowupToBase b ∈ (P.total ↘ Spec (.of K)).smoothLocus →
      IsIso ((P.total.singularLocus K).blowupToBase.residueFieldMap b) := by
    intro b hb
    set ν := (P.total.singularLocus K).blowupToBase
    set U := (P.total ↘ Spec (.of K)).smoothLocus
    have : IsIso (ν ∣_ U) := P.total.isIso_blowupToBase_singularLocus_restrict_smoothLocus (R := K)
    have hop : IsOpenImmersion ((ν ⁻¹ᵁ U).ι ≫ ν) := by
      rw [← morphismRestrict_ι]; infer_instance
    let b' : (ν ⁻¹ᵁ U).toScheme := ⟨b, hb⟩
    have h₁ : IsIso (((ν ⁻¹ᵁ U).ι ≫ ν).residueFieldMap b') := inferInstance
    have h₂ : IsIso ((ν ⁻¹ᵁ U).ι.residueFieldMap b') := inferInstance
    rw [Scheme.residueFieldMap_comp] at h₁
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ (ν.residueFieldMap ((ν ⁻¹ᵁ U).ι b'))
      ((ν ⁻¹ᵁ U).ι.residueFieldMap b') h₂ h₁
  -- A component of the blowup is the normalization of its image.
  have hexists_iso : ∀ (w : irreducibleComponents (P.total.singularLocus K).blowup) {η : P.total},
      (P.total.singularLocus K).blowupToBase w.property.1.genericPoint = η →
      ∃ ψ : (P.total.fromSpecResidueField η).normalization ≅ (P.total.blowupComponent w).toScheme,
        ψ.hom ≫ (P.total.blowupComponent w).ι ≫ (P.total.singularLocus K).blowupToBase =
          (P.total.fromSpecResidueField η).fromNormalization := by
    intro w η hη
    have := P.total.isFinite_blowupToBase_singularLocus
      (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := P.total ↘ Spec (.of K)))
    set N := P.total.blowupComponent w
    set ν := (P.total.singularLocus K).blowupToBase
    let ζ := genericPoint N.toScheme
    let g := N.ι ≫ ν
    have hζ : N.ι ζ = w.property.1.genericPoint := by
      have h₁ := (genericPoint_spec N.toScheme).image N.ι.continuous
      rw [Set.image_univ, Scheme.Opens.range_ι] at h₁
      have h₂ : closure (N : Set (P.total.singularLocus K).blowup) = (w : Set _) := by
        rw [Scheme.coe_blowupComponent,
          (isClosed_of_mem_irreducibleComponents _ w.property).closure_eq]
      rw [h₂] at h₁
      exact h₁.eq (hclosure w)
    obtain rfl : g ζ = η := by
      rw [← hη, ← hζ, Scheme.Hom.comp_apply]
    have hcl : IsClosedImmersion N.ι := .of_isPreimmersion _ (by
      rw [Scheme.Opens.range_ι]
      exact (P.total.coe_blowupComponent w).symm ▸ isClosed_of_mem_irreducibleComponents _ w.property)
    have hg : IsIso (g.residueFieldMap ζ) := by
      have : IsIso (ν.residueFieldMap (N.ι ζ)) :=
        hiso_res (by rw [hζ]; exact hgen_smooth w)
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
    refine hiso_of_isIso _
      (inv (Spec.map (g.residueFieldMap ζ)) ≫ Spec.map (N.toScheme.residue ζ))
      (N.toScheme.fromSpecStalk ζ) g ?_
      (isIso_normalizationDesc_fromSpecStalk_genericPoint hreg g)
    rw [Category.assoc, IsIso.eq_inv_comp, Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
      Scheme.fromSpecResidueField, Category.assoc]
  -- The special points of a component of the blowup are its half-edges and markings.
  have hvalence : ∀ v : P.dualGraph.Vertex,
      P.dualGraph.valence v + P.dualGraph.numMarkings v =
        {b : (P.total.singularLocus K).blowup |
          b ∈ (P.total.dualGraphVertexEquiv P.markingPoint v : Set _) ∧
          ((P.total.singularLocus K).blowupToBase b ∉ P.toBase.smoothLocus ∨
            ∃ i : Fin n, (P.total.singularLocus K).blowupToBase b ∈
              Set.range (P.marking i))}.ncard := by
    intro v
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
  -- Transport the count along the normalization isomorphism.
  obtain ⟨ψ, hψ⟩ := hexists_iso (P.total.dualGraphVertexEquiv P.markingPoint v) hη
  rw [hvalence v]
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

end HodgeAtoms
