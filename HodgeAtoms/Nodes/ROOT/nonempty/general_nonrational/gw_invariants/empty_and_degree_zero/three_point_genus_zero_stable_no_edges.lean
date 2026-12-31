module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.special_point_sum_eq_two_mul_card_edge_add
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.DualGraph
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.genus_zero_special_point_sum
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.blowup_cohomology_zero_finrank_eq_card_vertex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.finite_surjection_cohomology_zero_rank
import TauCeti.AlgebraicGeometry.Blowup.Modification
import TauCeti.AlgebraicGeometry.Cohomology.Clopen
import TauCeti.AlgebraicGeometry.Cohomology.Trivial
import TauCeti.AlgebraicGeometry.Curves.Node.Normalization
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import TauCeti.AlgebraicGeometry.IdealSheaf.Conductor.Cohomology
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Locus.Dense
import HodgeAtoms.Nodes.«def».stack_layer.is_stable_map.proper_coherent_finite
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.prestable_blowup_cokernel_finrank

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- A genus-zero three-pointed prestable curve over an algebraically closed field whose
dual graph is stable has no edges: its smooth locus is everything. -/
theorem threePointGenusZeroStable_noEdges
    (K : Type u) [Field K] [IsAlgClosed K]
    (C : PointedPrestableFamily (Spec (.of K)) 3)
    (hGenus : Stack.GenusZero C.toBase)
    (hStable : C.dualGraph.IsStable) :
    IsEmpty C.dualGraph.Edge ∧ (C.total ↘ Spec (.of K)).smoothLocus = ⊤ := by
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
  -- Step 1: the two special-point sums give `#edges + 1 = #vertices`.
  have hEV : Fintype.card C.dualGraph.Edge + 1 = Fintype.card C.dualGraph.Vertex := by
    have h1 : (∑ v : irreducibleComponents C.total,
        (specialPointCount C v.property.1.genericPoint : ℤ)) =
        2 * (Fintype.card (irreducibleComponents C.total) : ℤ) - 2 + (3 : ℤ) :=
      genus_zero_special_point_sum K 3 C hGenus
    have h2 : (∑ v : irreducibleComponents C.total,
        (specialPointCount C v.property.1.genericPoint : ℤ)) =
        2 * (Fintype.card C.dualGraph.Edge : ℤ) + (3 : ℤ) :=
      specialPointSum_eq_two_mul_card_edge_add K 3 C
    obtain ⟨e, -, -⟩ := exists_dualGraphVertex_equiv_irreducibleComponents K 3 C
    have hcard : Fintype.card C.dualGraph.Vertex =
        Fintype.card (irreducibleComponents C.total) :=
      Fintype.card_congr e
    have hcardZ : (Fintype.card C.dualGraph.Vertex : ℤ) =
        (Fintype.card (irreducibleComponents C.total) : ℤ) := by exact_mod_cast hcard
    have hZ : (Fintype.card C.dualGraph.Edge : ℤ) + 1 =
        (Fintype.card C.dualGraph.Vertex : ℤ) := by omega
    exact_mod_cast hZ
  -- Step 2: the sum of the vertex genera is zero, by the Euler characteristic of the blowup.
  have hsumGenus : ∑ v : C.dualGraph.Vertex, C.dualGraph.genus v = 0 := by
    -- The blowup `B` of `C.total` along its singular subscheme, and its finite modification `f`.
    letI : ((C.total.singularLocus K).blowup).Over (Spec (.of K)) :=
      ⟨(C.total.singularLocus K).blowupToBase ≫ C.total ↘ Spec (.of K)⟩
    have hnodal : AtWorstNodalOfRelativeDimensionOne (C.total ↘ Spec (.of K)) :=
      PrestableFamily.atWorstNodalOfRelativeDimensionOne
    haveI : Surjective (C.total.singularLocus K).blowupToBase :=
      C.total.surjective_blowupToBase_singularLocus hnodal
    obtain ⟨-, hredX, -, -, hdimX, hfin, hmod, hdom⟩ :=
      prestableBlowupInstances (K := K) C.total
    haveI : IsFinite (C.total.singularLocus K).blowupToBase := hfin
    haveI : IsModification (C.total.singularLocus K).blowupToBase := hmod
    haveI : IsSchemeTheoreticallyDominant (C.total.singularLocus K).blowupToBase := hdom
    haveI : IsReduced C.total := hredX
    haveI : ((C.total.singularLocus K).blowupToBase).IsOver (Spec (.of K)) := ⟨rfl⟩
    haveI : IsProper (((C.total.singularLocus K).blowup) ↘ Spec (.of K)) :=
      inferInstanceAs (IsProper ((C.total.singularLocus K).blowupToBase ≫ C.toBase))
    haveI : FiniteDimensional K
        (Scheme.Modules.Cohomology
          (InvertibleSheaf.trivial (C.total.singularLocus K).blowup).obj 0) :=
      finiteDimensional_cohomology_of_isProper K _ _ 0
    haveI : FiniteDimensional K
        (Scheme.Modules.Cohomology
          (InvertibleSheaf.trivial (C.total.singularLocus K).blowup).obj 1) :=
      finiteDimensional_cohomology_of_isProper K _ _ 1
    -- `H⁰` of the blowup has dimension `#vertices`.
    have hB0 : Module.finrank K
        (Scheme.Modules.Cohomology
          (InvertibleSheaf.trivial (C.total.singularLocus K).blowup).obj 0) =
        Fintype.card C.dualGraph.Vertex :=
      blowup_cohomology_zero_finrank_eq_card_vertex C
    -- `H¹` of the blowup decomposes over the components as the sum of the vertex genera.
    have hB1 : Module.finrank K
        (Scheme.Modules.Cohomology
          (InvertibleSheaf.trivial (C.total.singularLocus K).blowup).obj 1) =
        ∑ v : C.dualGraph.Vertex, C.dualGraph.genus v := by
      let U : C.dualGraph.Vertex → ((C.total.singularLocus K).blowup).Opens :=
        fun v => C.total.blowupComponent (C.total.dualGraphVertexEquiv C.markingPoint v)
      have hcover : ⨆ v, U v = ⊤ := by
        rw [eq_top_iff]
        intro b _
        rw [TopologicalSpace.Opens.mem_iSup]
        let w := TauCeti.irreducibleComponentOf b
        refine ⟨(C.total.dualGraphVertexEquiv C.markingPoint).symm w, ?_⟩
        change b ∈ (C.total.blowupComponent (K := K) _ :
          Set (C.total.singularLocus K).blowup)
        rw [Scheme.coe_blowupComponent, Equiv.apply_symm_apply]
        exact TauCeti.mem_irreducibleComponentOf b
      have hdisj : Pairwise (Function.onFun Disjoint U) := by
        intro v w hvw
        dsimp only [Function.onFun]
        rw [disjoint_iff]
        ext b
        refine ⟨fun ⟨hbv, hbw⟩ ↦ False.elim ?_, fun h ↦ h.elim⟩
        have hbv' : b ∈ ((C.total.dualGraphVertexEquiv C.markingPoint v) :
            Set (C.total.singularLocus K).blowup) := by
          rw [← Scheme.coe_blowupComponent (K := K)]
          exact hbv
        have hbw' : b ∈ ((C.total.dualGraphVertexEquiv C.markingPoint w) :
            Set (C.total.singularLocus K).blowup) := by
          rw [← Scheme.coe_blowupComponent (K := K)]
          exact hbw
        have hv : TauCeti.irreducibleComponentOf b =
            C.total.dualGraphVertexEquiv C.markingPoint v :=
          irreducibleComponentOf_eq_iff.mpr hbv'
        have hw : TauCeti.irreducibleComponentOf b =
            C.total.dualGraphVertexEquiv C.markingPoint w :=
          irreducibleComponentOf_eq_iff.mpr hbw'
        exact hvw ((C.total.dualGraphVertexEquiv C.markingPoint).injective (hv.symm.trans hw))
      have eTriv : ∀ v : C.dualGraph.Vertex,
          (Scheme.Modules.restrictFunctor (U v).ι).obj
              (InvertibleSheaf.trivial (C.total.singularLocus K).blowup).obj ≅
            (InvertibleSheaf.trivial (U v).toScheme).obj := fun v =>
        (Scheme.Modules.restrictFunctor (U v).ι).mapIso
            (InvertibleSheaf.trivialObjIsoUnit (C.total.singularLocus K).blowup) ≪≫
          Scheme.Modules.restrictUnitIso (U v).ι ≪≫
          (InvertibleSheaf.trivialObjIsoUnit (U v).toScheme).symm
      have hterm : ∀ v : C.dualGraph.Vertex,
          Module.finrank K (Scheme.Modules.Cohomology
            ((Scheme.Modules.restrictFunctor (U v).ι).obj
              (InvertibleSheaf.trivial (C.total.singularLocus K).blowup).obj) 1) =
            C.dualGraph.genus v := by
        intro v
        rw [(Scheme.Modules.cohomologyBaseLinearEquivOfIso K (eTriv v) 1).finrank_eq,
          ← Scheme.genus_def, Scheme.dualGraph_genus]
      have hfd : ∀ v : C.dualGraph.Vertex, FiniteDimensional K
          (Scheme.Modules.Cohomology
            ((Scheme.Modules.restrictFunctor (U v).ι).obj
              (InvertibleSheaf.trivial (C.total.singularLocus K).blowup).obj) 1) := by
        intro v
        let e := Scheme.Modules.cohomologyBaseLinearEquivOfIso K (eTriv v) 1
        have hfin : FiniteDimensional K (Scheme.Modules.Cohomology
            (InvertibleSheaf.trivial (U v).toScheme).obj 1) := inferInstance
        exact Module.Finite.equiv e.symm
      calc Module.finrank K (Scheme.Modules.Cohomology
            (InvertibleSheaf.trivial (C.total.singularLocus K).blowup).obj 1)
          = ∑ v : C.dualGraph.Vertex, Module.finrank K
              (Scheme.Modules.Cohomology
                ((Scheme.Modules.restrictFunctor (U v).ι).obj
                  (InvertibleSheaf.trivial (C.total.singularLocus K).blowup).obj) 1) :=
            @Scheme.Modules.finrank_cohomology_eq_sum_clopenCover _ _ _ U K _ _ hcover hdisj _ 1 hfd
        _ = ∑ v : C.dualGraph.Vertex, C.dualGraph.genus v :=
            Finset.sum_congr rfl fun v _ => hterm v
    -- Euler characteristics: `χ(blowup) = #vertices - ∑ genera` and `χ(C.total) = 1`.
    have hchiB : Scheme.Modules.eulerCharBelow K (C.total.singularLocus K).blowup
        (InvertibleSheaf.trivial (C.total.singularLocus K).blowup).obj 2 =
        (Fintype.card C.dualGraph.Vertex : ℤ) -
          ∑ v : C.dualGraph.Vertex, (C.dualGraph.genus v : ℤ) := by
      rw [Scheme.Modules.eulerCharBelow_two, hB0, hB1, Nat.cast_sum]
    have hchiX : Scheme.Modules.eulerCharBelow K C.total
        (InvertibleSheaf.trivial C.total).obj 2 = 1 := by
      haveI := genusZeroCurve_structure_sheaf_h1_vanishing hGenus
      have h1fin : Module.finrank K
          (Scheme.Modules.Cohomology (InvertibleSheaf.trivial C.total).obj 1) = 0 := by
        letI : Module K (Scheme.Modules.Cohomology
            (SheafOfModules.unit C.total.ringCatSheaf) 1) :=
          Scheme.Modules.cohomologyBaseModule K C.total _ 1
        rw [(Scheme.Modules.trivialCohomologyBaseLinearEquiv K C.total 1).finrank_eq]
        exact Module.finrank_zero_of_subsingleton
      rw [Scheme.Modules.eulerCharBelow_two, genusZeroCurve_structure_sheaf_h0_rank_one, h1fin]
      norm_num
    -- The conductor cokernel has `finrank = #vertices - 1`.
    have hGamma : (Module.finrank K
        Γ((Limits.cokernel
          (SheafOfModules.unitToPushforwardObjUnit
            (C.total.singularLocus K).blowupToBase.toRingCatSheafHom) : C.total.Modules),
          ⊤) : ℤ) =
        (Fintype.card C.dualGraph.Vertex : ℤ) - 1 := by
      have hsurj := finiteSurjection_cohomology_zero_rank hGenus
        (C.total.singularLocus K).blowupToBase
      have hGammaEq : Module.finrank K
          Γ((Limits.cokernel
            (SheafOfModules.unitToPushforwardObjUnit
              (C.total.singularLocus K).blowupToBase.toRingCatSheafHom) : C.total.Modules),
            ⊤) =
          Module.finrank K (Scheme.Modules.Cohomology
            (Limits.cokernel
              (SheafOfModules.unitToPushforwardObjUnit
                (C.total.singularLocus K).blowupToBase.toRingCatSheafHom)) 0) :=
        (Scheme.Modules.cohomologyZeroBaseLinearEquiv K C.total _).symm.finrank_eq
      rw [hGammaEq]
      have hZ : (Module.finrank K (Scheme.Modules.Cohomology
          (Limits.cokernel
            (SheafOfModules.unitToPushforwardObjUnit
              (C.total.singularLocus K).blowupToBase.toRingCatSheafHom)) 0) : ℤ) =
          (Fintype.card C.dualGraph.Vertex : ℤ) - 1 := by
        rw [hB0] at hsurj
        omega
      exact hZ
    -- Compare Euler characteristics along the blowup modification.
    have heuler := Scheme.Modules.eulerCharBelow_trivial_eq_add_of_isModification K hdimX
      (C.total.singularLocus K).blowupToBase
    rw [hchiB, hchiX, hGamma] at heuler
    have hsumZ : (∑ v : C.dualGraph.Vertex, (C.dualGraph.genus v : ℤ)) = 0 := by omega
    rw [← Nat.cast_sum] at hsumZ
    exact_mod_cast hsumZ
  -- Step 3: arithmetic genus zero, then stability bounds the number of edges by zero.
  have hE0 : Fintype.card C.dualGraph.Edge = 0 := by
    have hga := C.dualGraph.arithmeticGenus_add_card_vertex
    rw [hsumGenus] at hga
    have hg0 : C.dualGraph.arithmeticGenus = 0 := by omega
    have hle := hStable.card_edge_le (ι := Fin 3)
    rw [hg0, Fintype.card_fin] at hle
    have hZ : (Fintype.card C.dualGraph.Edge : ℤ) = 0 := by omega
    exact_mod_cast hZ
  have hempty : IsEmpty C.dualGraph.Edge := Fintype.card_eq_zero_iff.mp hE0
  refine ⟨hempty, ?_⟩
  have hempty' : IsEmpty ↥(((C.total ↘ Spec (.of K)).smoothLocus : Set C.total)ᶜ) :=
    (C.total.dualGraphEdgeEquiv C.markingPoint).isEmpty_congr.mp hempty
  rw [eq_top_iff]
  intro x _
  by_contra hx
  exact hempty'.false ⟨x, hx⟩

end HodgeAtoms
