module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.cell_map_and_bidual
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_etalePullbackComparison
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.cell_map_and_bidual.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.localized_rankwise_top_chern_cap.carrier_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_pullback_dual_to_etale_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import StacksFrontier.AlgebraicGeometry.Spaces.ChartIdealPowerFactorIso

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

variable {P M F Q : StackInGroupoids.{u}}
    (t : P.toSchPseudofunctor ⟶ M.toSchPseudofunctor) (q : M.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
    (p : P.toSchPseudofunctor ⟶ F.toSchPseudofunctor) (i : F.toSchPseudofunctor ⟶ Q.toSchPseudofunctor)
    (cell : t ≫ q ≅ p ≫ i)

/-- The comparison along an invertible square is invertible on the big site. -/
theorem stackModuleCellMap_isIso (D : StackFiniteLocallyFreeModule Q) :
    IsIso (stackModuleCellMap t q p i cell D) := by
  apply Stacks.SheafOfModules.isIso_of_bijective_val_app
  intro y
  rw [stackModuleCellMap_val_app]
  have : IsIso (squareCellComponent t q p i cell y.unop) := by
    unfold squareCellComponent
    infer_instance
  exact ConcreteCategory.bijective_of_isIso
    (D.carrier.val.presheaf.map (squareCellComponent t q p i cell y.unop).op)

include cell in
/-- Identify a dual coefficient on the mixed space after pullback to the cover
using the corresponding identification on the quotient atlas. -/
theorem dualCoefficient_pullbackSquare
    (hP : IsDeligneMumford P) (hM : IsDeligneMumford M) (hF : IsDeligneMumford F)
    (V : StackFiniteLocallyFreeModule Q)
    (Z : DifferentialStackModules F)
    (e : (SheafOfModules.restrictScalars (structureSheafComparison F).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback i
        (stackFiniteLocallyFree_dual V))) ≅ Z) :
    Nonempty ((dmModulePullback t hM hP).obj
      ((SheafOfModules.restrictScalars (structureSheafComparison M).hom).obj
        (stackFiniteLocallyFree_toEtale
          (stackFiniteLocallyFree_dual (stackFiniteLocallyFree_pullback q V)))) ≅
      (dmModulePullback p hF hP).obj Z) := by
  rw [dmModulePullback_def, dmModulePullback_def]
  let B := stackFiniteLocallyFree_dual V
  let T := Sheaf.modulePullback (structureSheafCommRing M.toSchPseudofunctor)
    (structureSheafCommRing P.toSchPseudofunctor) (inducedEtaleRingedToposMorphism t hM hP)
  let A := Sheaf.modulePullback (structureSheafCommRing F.toSchPseudofunctor)
    (structureSheafCommRing P.toSchPseudofunctor) (inducedEtaleRingedToposMorphism p hF hP)
  obtain ⟨dual⟩ := stackFiniteLocallyFree_pullback_dual_toEtale_iso q V
  have := stackFiniteLocallyFree_etalePullbackComparison_iso t hM hP
    (stackFiniteLocallyFree_pullback q B)
  have := stackFiniteLocallyFree_etalePullbackComparison_iso p hF hP
    (stackFiniteLocallyFree_pullback i B)
  have := stackModuleCellMap_isIso t q p i cell B
  let carrier := stackFiniteLocallyFree_toEtaleIso_of_carrierIso
    (asIso (stackModuleCellMap t q p i cell B))
  exact ⟨T.mapIso ((SheafOfModules.restrictScalars (structureSheafComparison M).hom).mapIso
      dual.symm) ≪≫
    asIso (stackFiniteLocallyFree_etalePullbackComparison t hM hP
      (stackFiniteLocallyFree_pullback q B)) ≪≫
    (SheafOfModules.restrictScalars (structureSheafComparison P).hom).mapIso carrier.symm ≪≫
    (asIso (stackFiniteLocallyFree_etalePullbackComparison p hF hP
      (stackFiniteLocallyFree_pullback i B))).symm ≪≫ A.mapIso e⟩

end HodgeAtoms
