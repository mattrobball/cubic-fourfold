module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.genus_zero
public import HodgeAtoms.Nodes.«def».stack_layer.special_point_count
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.Basic
import TauCeti.AlgebraicGeometry.Curves.PointedPrestable.DualGraph
import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
import TauCeti.AlgebraicGeometry.Curves.Node.Reduced
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.blowup_cohomology_zero_finrank_eq_card_vertex
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.finite_surjection_cohomology_zero_rank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.prestable_blowup_cokernel_finrank
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.special_point_sum_eq_two_mul_card_edge_add

public section

open CategoryTheory AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry

namespace HodgeAtoms

universe u

/-- On a genus-zero `n`-pointed prestable curve over an algebraically closed field, the sum
of the special-point counts over all irreducible components equals `2 * #components - 2 + n`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_degree.genus_zero_special_point_sum"]
theorem genus_zero_special_point_sum
    (K : Type u) [Field K] [IsAlgClosed K] (n : ℕ)
    (C : PointedPrestableFamily (Spec (.of K)) n)
    (hGenus : Stack.GenusZero C.toBase) :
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
      2 * (Fintype.card (irreducibleComponents C.total) : ℤ) - 2 + (n : ℤ) := by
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
  have hnodal := PrestableFamily.atWorstNodalOfRelativeDimensionOne
    (f := C.total ↘ Spec (.of K))
  haveI : IsReduced C.total := hnodal.isReduced
  letI : ((C.total.singularLocus K).blowup).Over (Spec (.of K)) :=
    ⟨(C.total.singularLocus K).blowupToBase ≫ C.total ↘ Spec (.of K)⟩
  haveI : IsFinite (C.total.singularLocus K).blowupToBase :=
    C.total.isFinite_blowupToBase_singularLocus hnodal
  haveI : Surjective (C.total.singularLocus K).blowupToBase :=
    C.total.surjective_blowupToBase_singularLocus hnodal
  haveI : (C.total.singularLocus K).blowupToBase.IsOver (Spec (.of K)) := ⟨rfl⟩
  have hB : Module.finrank K (Scheme.Modules.Cohomology
        (InvertibleSheaf.trivial (C.total.singularLocus K).blowup).obj 0) =
      Fintype.card C.dualGraph.Vertex :=
    blowup_cohomology_zero_finrank_eq_card_vertex C
  have hfin : Module.finrank K (Scheme.Modules.Cohomology
        (InvertibleSheaf.trivial (C.total.singularLocus K).blowup).obj 0) =
      1 + Module.finrank K (Scheme.Modules.Cohomology
        (Limits.cokernel (SheafOfModules.unitToPushforwardObjUnit
          (C.total.singularLocus K).blowupToBase.toRingCatSheafHom)) 0) :=
    finiteSurjection_cohomology_zero_rank (K := K) (X := C.total) hGenus
      (C.total.singularLocus K).blowupToBase
  have hQ : Module.finrank K (Scheme.Modules.Cohomology
        (Limits.cokernel (SheafOfModules.unitToPushforwardObjUnit
          (C.total.singularLocus K).blowupToBase.toRingCatSheafHom)) 0) =
      Module.finrank K Γ(Limits.cokernel (SheafOfModules.unitToPushforwardObjUnit
          (C.total.singularLocus K).blowupToBase.toRingCatSheafHom), ⊤) :=
    Scheme.Modules.finrank_cohomology_zero_eq_finrank_globalSections K _
  have hcond : Fintype.card C.dualGraph.Edge ≤
      Module.finrank K Γ(Limits.cokernel (SheafOfModules.unitToPushforwardObjUnit
          (C.total.singularLocus K).blowupToBase.toRingCatSheafHom), ⊤) :=
    prestableCokernelFinrankGeCardEdges (K := K) C.total C.markingPoint
  have hle := C.dualGraph.card_vertex_le_card_edge_add_one
  have hVE : Fintype.card C.dualGraph.Edge + 1 = Fintype.card C.dualGraph.Vertex := by omega
  obtain ⟨e, -, -⟩ := exists_dualGraphVertex_equiv_irreducibleComponents K n C
  have hcard : Fintype.card C.dualGraph.Vertex =
      Fintype.card (irreducibleComponents C.total) := Fintype.card_congr e
  have hsum : (∑ v : irreducibleComponents C.total,
        (specialPointCount C v.property.1.genericPoint : ℤ)) =
      2 * (Fintype.card C.dualGraph.Edge : ℤ) + (n : ℤ) :=
    specialPointSum_eq_two_mul_card_edge_add K n C
  show (∑ v : irreducibleComponents C.total,
      (specialPointCount C v.property.1.genericPoint : ℤ)) =
    2 * (Fintype.card (irreducibleComponents C.total) : ℤ) - 2 + (n : ℤ)
  omega

end HodgeAtoms
