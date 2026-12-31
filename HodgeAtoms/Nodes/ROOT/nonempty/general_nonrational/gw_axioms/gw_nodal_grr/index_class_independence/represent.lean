module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_ofTrans
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_toEtale
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.represent_models
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.represent_chart
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.index_class_independence.represent_glue
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.proper_pushforward_compat.restrict_scalars_cancel_iso

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A finite locally free module on the small étale site of a Deligne–Mumford stack is
represented by a Cartesian finite locally free module, and its small étale realization is
isomorphic to the given module. -/
theorem exists_represents_of_isFiniteLocallyFree {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X)
    (N : SheafOfModules.{u+1} (ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)))
    (hN : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) N) :
    ∃ E : StackFiniteLocallyFreeModule X,
      Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
        (stackFiniteLocallyFree_toEtale E) ≅ N) := by
  classical
  let L0 := (SheafOfModules.restrictScalars (structureSheafComparison X).inv).obj N
  let M0 := (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj L0
  obtain ⟨eCancel, -⟩ := sheafOfModules_restrictScalars_cancel_iso
    (structureSheafComparison X) N
  have hM0 : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) M0 := by
    haveI : (SheafOfModules.isFiniteLocallyFree
        (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))).IsClosedUnderIsomorphisms :=
      inferInstance
    exact CategoryTheory.ObjectProperty.IsClosedUnderIsomorphisms.of_iso eCancel.symm hN
  obtain ⟨R⟩ := exists_representModels hX M0 hM0
  let θ : M0 ≅ (SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj L0 :=
    Iso.refl M0
  let objFLF : ∀ y : X.toSchPseudofunctor.CoGrothendieck, FiniteLocallyFreeSheaf y.base :=
    fun y => ⟨R.F0 y, R.hF0 y⟩
  let E := stackFiniteLocallyFree_ofTrans (Z := X) objFLF R.tr R.hid R.hcomp
  obtain ⟨eChart, he_add, he_smul, he_bij, he_nat⟩ :=
    chartEval_of_representModels hX L0 M0 hM0 θ R
  have hIso : Nonempty (stackFiniteLocallyFree_toEtale E ≅ L0) :=
    etaleIso_of_chartEval hX E L0 eChart he_add he_smul he_bij he_nat
  obtain ⟨φ⟩ := hIso
  refine ⟨E, ⟨(SheafOfModules.restrictScalars (structureSheafComparison X).hom).mapIso φ ≪≫
    eCancel⟩⟩

end HodgeAtoms.Stack
