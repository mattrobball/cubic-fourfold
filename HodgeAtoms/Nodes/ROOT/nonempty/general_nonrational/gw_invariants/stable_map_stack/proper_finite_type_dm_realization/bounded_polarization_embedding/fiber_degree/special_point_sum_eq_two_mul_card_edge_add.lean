module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.special_point_count
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.DualGraph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.special_point_count_eq_valence_add_numMarkings
import TauCeti.AlgebraicGeometry.Blowup.Modification
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Dense

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- The vertices of the dual graph of an `n`-pointed prestable curve over an
algebraically closed field are in bijection with its irreducible components, via the
image in the curve of the corresponding blowup component. Also, a component of the
blowup is the closure of its generic point. -/
theorem exists_dualGraphVertex_equiv_irreducibleComponents
    (K : Type u) [Field K] [IsAlgClosed K] (n : ℕ)
    (C : PointedPrestableFamily (Spec (.of K)) n) :
    letI : IsLocallyNoetherian (Spec (.of K)) :=
      inferInstanceAs (IsLocallyNoetherian (Spec (.of K)))
    letI : IsLocallyNoetherian C.total := LocallyOfFiniteType.isLocallyNoetherian C.toBase
    letI : CompactSpace C.total := QuasiCompact.compactSpace_of_compactSpace C.toBase
    letI : IsNoetherian C.total := ⟨⟩
    letI : Finite (irreducibleComponents C.total) :=
      finite_irreducibleComponents_of_isNoetherian
    letI : Fintype (irreducibleComponents C.total) :=
      Fintype.ofFinite (irreducibleComponents C.total)
    ∃ e : C.dualGraph.Vertex ≃ irreducibleComponents C.total,
      (∀ v, (e v : Set C.total) = (C.total.singularLocus K).blowupToBase ''
        ((C.total.dualGraphVertexEquiv C.markingPoint v) :
          Set (C.total.singularLocus K).blowup)) ∧
      (∀ w : irreducibleComponents (C.total.singularLocus K).blowup,
        closure {w.property.1.genericPoint} =
          (w : Set (C.total.singularLocus K).blowup)) := by
  classical
  letI : IsLocallyNoetherian (Spec (.of K)) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of K)))
  letI : IsLocallyNoetherian C.total := LocallyOfFiniteType.isLocallyNoetherian C.toBase
  letI : CompactSpace C.total := QuasiCompact.compactSpace_of_compactSpace C.toBase
  letI : IsNoetherian C.total := ⟨⟩
  letI : Finite (irreducibleComponents C.total) :=
    finite_irreducibleComponents_of_isNoetherian
  letI : Fintype (irreducibleComponents C.total) :=
    Fintype.ofFinite (irreducibleComponents C.total)
  -- A component of the blowup is the closure of its generic point.
  have hclosure : ∀ w : irreducibleComponents (C.total.singularLocus K).blowup,
      closure {w.property.1.genericPoint} = (w : Set (C.total.singularLocus K).blowup) := by
    intro w
    have hg := w.property.1.isGenericPoint_genericPoint_closure
    rwa [(isClosed_of_mem_irreducibleComponents _ w.property).closure_eq] at hg
  -- The generic point of a component of the blowup lies over the smooth locus.
  have hgen_smooth : ∀ w : irreducibleComponents (C.total.singularLocus K).blowup,
      (C.total.singularLocus K).blowupToBase w.property.1.genericPoint ∈
        (C.total ↘ Spec (.of K)).smoothLocus := by
    intro w
    have hred : GeometricallyReduced (C.total ↘ Spec (.of K)) :=
      (PrestableFamily.atWorstNodalOfRelativeDimensionOne
        (f := C.total ↘ Spec (.of K))).geometricallyReduced
    have hd : Dense ((C.total ↘ Spec (.of K)).smoothLocus : Set C.total) :=
      (C.total ↘ Spec (.of K)).dense_smoothLocus_of_geometricallyReduced
    have hint : interior ((C.total.singularLocus K).support : Set C.total) = ∅ := by
      rw [C.total.support_singularLocus_eq_compl_smoothLocus, interior_compl, hd.closure_eq,
        Set.compl_univ]
    have hw := (C.total.singularLocus K).witness_blowupToBase hint
    have hv : IsOpen (w : Set (C.total.singularLocus K).blowup) := by
      simpa using (C.total.blowupComponent w).isOpen
    obtain ⟨b, hbv, hb⟩ := hw.dense_preimage.inter_open_nonempty _ hv w.property.1.nonempty
    have hg : IsGenericPoint w.property.1.genericPoint (w : Set (C.total.singularLocus K).blowup) :=
      hclosure w
    have hmem := (hg.mem_open_set_iff ((C.total.singularLocus K).blowupToBase ⁻¹ᵁ
      (C.total.singularLocus K).support.compl).isOpen).2 ⟨b, hbv, hb⟩
    by_contra hn
    exact hmem ((C.total.mem_support_singularLocus_iff_notMem_smoothLocus (R := K) _).2 hn)
  -- Every component of `C` is the image of a component of the blowup.
  have hexists_image : ∀ {E : Set C.total} (_ : E ∈ irreducibleComponents C.total),
      ∃ w : irreducibleComponents (C.total.singularLocus K).blowup,
        (C.total.singularLocus K).blowupToBase '' (w : Set _) = E := by
    intro E hE
    have := C.total.isFinite_blowupToBase_singularLocus
      (PrestableFamily.atWorstNodalOfRelativeDimensionOne (f := C.total ↘ Spec (.of K)))
    obtain ⟨b, hb⟩ := (C.total.surjective_blowupToBase_singularLocus
      (PrestableFamily.atWorstNodalOfRelativeDimensionOne
        (f := C.total ↘ Spec (.of K)))).surj hE.1.genericPoint
    let w := TauCeti.irreducibleComponentOf b
    have hcl : IsClosed ((C.total.singularLocus K).blowupToBase '' (w : Set _)) :=
      (C.total.singularLocus K).blowupToBase.isClosedMap _
        (isClosed_of_mem_irreducibleComponents _ w.property)
    have hirr : IsIrreducible ((C.total.singularLocus K).blowupToBase '' (w : Set _)) :=
      w.property.1.image _ (Scheme.Hom.continuous _).continuousOn
    have hsub : E ⊆ (C.total.singularLocus K).blowupToBase '' (w : Set _) := by
      have hg := hE.1.isGenericPoint_genericPoint_closure
      rw [(isClosed_of_mem_irreducibleComponents _ hE).closure_eq] at hg
      rw [← hg.def]
      exact closure_minimal (Set.singleton_subset_iff.2
        ⟨b, TauCeti.mem_irreducibleComponentOf b, hb⟩) hcl
    exact ⟨w, (hE.2 hirr hsub).antisymm hsub⟩
  -- Images of blowup components are components of `C`.
  have himage_mem : ∀ w : irreducibleComponents (C.total.singularLocus K).blowup,
      (C.total.singularLocus K).blowupToBase '' (w : Set _) ∈
        irreducibleComponents C.total := by
    intro w
    have hbU := hgen_smooth w
    obtain ⟨E, hE, hbE⟩ : ∃ E ∈ irreducibleComponents C.total,
        (C.total.singularLocus K).blowupToBase w.property.1.genericPoint ∈ E :=
      ⟨_, irreducibleComponent_mem_irreducibleComponents _, mem_irreducibleComponent⟩
    obtain ⟨w', hw'⟩ := hexists_image hE
    obtain ⟨c, hcw', hc⟩ := hw' ▸ hbE
    have hcb := C.total.eq_of_blowupToBase_singularLocus_eq_of_mem_smoothLocus hc (hc ▸ hbU)
    subst hcb
    have hsub : (w : Set (C.total.singularLocus K).blowup) ⊆ w' := by
      rw [← hclosure w]
      exact closure_minimal (Set.singleton_subset_iff.2 hcw')
        (isClosed_of_mem_irreducibleComponents _ w'.property)
    have hvw : (w : Set (C.total.singularLocus K).blowup) = w' :=
      hsub.antisymm (w.property.2 w'.property.1 hsub)
    rw [hvw, hw']
    exact hE
  -- Distinct blowup components have distinct images in `C`.
  have hinj_image : Function.Injective
      (fun w : irreducibleComponents (C.total.singularLocus K).blowup =>
        (C.total.singularLocus K).blowupToBase '' (w : Set _)) := by
    intro w₁ w₂ h
    have h' : (C.total.singularLocus K).blowupToBase '' (w₁ : Set _) =
        (C.total.singularLocus K).blowupToBase '' (w₂ : Set _) := h
    have hmem : (C.total.singularLocus K).blowupToBase w₁.property.1.genericPoint ∈
        (C.total.singularLocus K).blowupToBase '' (w₂ : Set _) := by
      rw [← h']
      exact ⟨w₁.property.1.genericPoint,
        (hclosure w₁).subset (subset_closure (Set.mem_singleton _)), rfl⟩
    obtain ⟨b, hb₂, hb⟩ := hmem
    have hbeq : b = w₁.property.1.genericPoint :=
      C.total.eq_of_blowupToBase_singularLocus_eq_of_mem_smoothLocus hb
        (by rw [hb]; exact hgen_smooth w₁)
    have hsub : (w₁ : Set (C.total.singularLocus K).blowup) ⊆ (w₂ : Set _) := by
      rw [← hclosure w₁]
      exact closure_minimal (Set.singleton_subset_iff.2 (by rw [← hbeq]; exact hb₂))
        (isClosed_of_mem_irreducibleComponents _ w₂.property)
    have hEq : (w₁ : Set (C.total.singularLocus K).blowup) = (w₂ : Set _) :=
      hsub.antisymm (w₁.property.2 w₂.property.1 hsub)
    exact Subtype.ext hEq
  -- The bijection from dual-graph vertices to irreducible components of `C`.
  obtain ⟨e, he_apply⟩ : ∃ e : C.dualGraph.Vertex ≃ irreducibleComponents C.total,
      ∀ v, (e v : Set C.total) = (C.total.singularLocus K).blowupToBase ''
        ((C.total.dualGraphVertexEquiv C.markingPoint v) :
          Set (C.total.singularLocus K).blowup) := by
    choose wOf hwOf using
      (fun D : irreducibleComponents C.total => hexists_image D.property)
    refine ⟨⟨fun v => ⟨(C.total.singularLocus K).blowupToBase ''
        ((C.total.dualGraphVertexEquiv C.markingPoint v) :
          Set (C.total.singularLocus K).blowup), himage_mem _⟩,
      fun D => (C.total.dualGraphVertexEquiv C.markingPoint).symm (wOf D), ?_, ?_⟩,
      fun v => rfl⟩
    · intro v
      have hw : wOf ⟨(C.total.singularLocus K).blowupToBase ''
            ((C.total.dualGraphVertexEquiv C.markingPoint v) :
              Set (C.total.singularLocus K).blowup), himage_mem _⟩ =
          C.total.dualGraphVertexEquiv C.markingPoint v := by
        apply hinj_image
        dsimp only
        rw [hwOf]
      show (C.total.dualGraphVertexEquiv C.markingPoint).symm _ = v
      rw [hw, Equiv.symm_apply_apply]
    · intro D
      apply Subtype.ext
      show (C.total.singularLocus K).blowupToBase ''
          (((C.total.dualGraphVertexEquiv C.markingPoint)
            ((C.total.dualGraphVertexEquiv C.markingPoint).symm (wOf D))) :
            Set (C.total.singularLocus K).blowup) = (D : Set C.total)
      rw [Equiv.apply_symm_apply]
      exact hwOf D
  exact ⟨e, he_apply, hclosure⟩

/-- Over all irreducible components of an `n`-pointed prestable curve over an algebraically
closed field, the special-point counts sum to `2 * #edges + n`, with `#edges` the number of
edges of the dual graph. No genus assumption. -/
@[blueprint "special_point_sum_eq_two_mul_card_edge_add"]
theorem specialPointSum_eq_two_mul_card_edge_add
    (K : Type u) [Field K] [IsAlgClosed K] (n : ℕ)
    (C : PointedPrestableFamily (Spec (.of K)) n) :
    letI : IsLocallyNoetherian (Spec (.of K)) :=
      inferInstanceAs (IsLocallyNoetherian (Spec (.of K)))
    letI : IsLocallyNoetherian C.total := LocallyOfFiniteType.isLocallyNoetherian C.toBase
    letI : CompactSpace C.total := QuasiCompact.compactSpace_of_compactSpace C.toBase
    letI : IsNoetherian C.total := ⟨⟩
    letI : Finite (irreducibleComponents C.total) :=
      finite_irreducibleComponents_of_isNoetherian
    letI : Fintype (irreducibleComponents C.total) :=
      Fintype.ofFinite (irreducibleComponents C.total)
    (∑ v : irreducibleComponents C.total,
      (specialPointCount C v.property.1.genericPoint : ℤ)) =
      2 * (Fintype.card C.dualGraph.Edge : ℤ) + (n : ℤ) := by
  classical
  letI : IsLocallyNoetherian (Spec (.of K)) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of K)))
  letI : IsLocallyNoetherian C.total := LocallyOfFiniteType.isLocallyNoetherian C.toBase
  letI : CompactSpace C.total := QuasiCompact.compactSpace_of_compactSpace C.toBase
  letI : IsNoetherian C.total := ⟨⟩
  letI : Finite (irreducibleComponents C.total) :=
    finite_irreducibleComponents_of_isNoetherian
  letI : Fintype (irreducibleComponents C.total) :=
    Fintype.ofFinite (irreducibleComponents C.total)
  obtain ⟨e, he_apply, hclosure⟩ :=
    exists_dualGraphVertex_equiv_irreducibleComponents K n C
  -- The special-point count at the generic point of `e v` is valence plus markings.
  have hvertex : ∀ v : C.dualGraph.Vertex,
      specialPointCount C (e v).property.1.genericPoint =
        C.dualGraph.valence v + C.dualGraph.numMarkings v := by
    intro v
    apply specialPointCount_eq_valence_add_numMarkings C v
    -- Both points are generic points of the component `e v`, hence equal.
    have hEclosed : IsClosed (e v : Set C.total) :=
      isClosed_of_mem_irreducibleComponents _ (e v).property
    have hg₁ : IsGenericPoint (e v).property.1.genericPoint (e v : Set C.total) := by
      have h := (e v).property.1.isGenericPoint_genericPoint_closure
      rwa [hEclosed.closure_eq] at h
    have hg₂ : IsGenericPoint
        ((C.total.singularLocus K).blowupToBase
          (C.total.dualGraphVertexEquiv C.markingPoint v).property.1.genericPoint)
        (e v : Set C.total) := by
      rw [he_apply v]
      show closure (Set.singleton ((C.total.singularLocus K).blowupToBase
          (C.total.dualGraphVertexEquiv C.markingPoint v).property.1.genericPoint)) =
        (C.total.singularLocus K).blowupToBase ''
          ((C.total.dualGraphVertexEquiv C.markingPoint v) :
            Set (C.total.singularLocus K).blowup)
      apply Set.Subset.antisymm
      · refine closure_minimal (Set.singleton_subset_iff.2
          ⟨(C.total.dualGraphVertexEquiv C.markingPoint v).property.1.genericPoint, ?_, rfl⟩)
          (by rw [← he_apply v]; exact hEclosed)
        · exact (hclosure _).subset (subset_closure (Set.mem_singleton _))
      · have step1 : (C.total.singularLocus K).blowupToBase ''
            ((C.total.dualGraphVertexEquiv C.markingPoint v) :
              Set (C.total.singularLocus K).blowup) =
          (C.total.singularLocus K).blowupToBase ''
            closure {(C.total.dualGraphVertexEquiv C.markingPoint v).property.1.genericPoint} :=
          congrArg (fun s : Set (C.total.singularLocus K).blowup =>
            (C.total.singularLocus K).blowupToBase '' s) (hclosure _).symm
        refine step1.subset.trans
          ((image_closure_subset_closure_image (Scheme.Hom.continuous _)).trans ?_)
        rw [Set.image_singleton]
        exact fun _ hx => hx
    exact hg₂.eq hg₁
  -- Sum over components in `ℕ`, then cast.
  have hℕ : ∑ D : irreducibleComponents C.total,
      specialPointCount C D.property.1.genericPoint =
      2 * Fintype.card C.dualGraph.Edge + n := by
    rw [← Equiv.sum_comp e (fun D => specialPointCount C D.property.1.genericPoint)]
    rw [Finset.sum_congr rfl (s₂ := Finset.univ) (fun v _ => hvertex v),
      Finset.sum_add_distrib, C.dualGraph.sum_valence, C.dualGraph.sum_numMarkings,
      Fintype.card_fin]
  show (∑ D : irreducibleComponents C.total,
      (specialPointCount C D.property.1.genericPoint : ℤ)) =
    2 * (Fintype.card C.dualGraph.Edge : ℤ) + (n : ℤ)
  exact_mod_cast hℕ

end HodgeAtoms
