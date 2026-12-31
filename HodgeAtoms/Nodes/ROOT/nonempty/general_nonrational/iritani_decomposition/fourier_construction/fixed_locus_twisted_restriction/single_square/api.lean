module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory
public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.ringedToposSinglePullbackComparisonTwo
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.ringedToposSinglePullbackComparisonCompId
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso.api

import all HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.degree_zero_cell.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.degree_zero_composition.api
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
public noncomputable section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

unseal dmModulePullback in
/-- Degree-zero pullback comparison is natural on modules. -/
theorem bigJFixed_single_natural {X Y : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    {M N : DifferentialStackModules X} (f : M ⟶ N) :
    (dmStackDerivedPullback g hX hY).map ((DerivedCategory.singleFunctor _ 0).map f) ≫
      dmDegreeZeroPullback g hX hY N =
    dmDegreeZeroPullback g hX hY M ≫
      (DerivedCategory.singleFunctor _ 0).map ((dmModulePullback g hX hY).map f) := by
  exact ringedToposSinglePullbackComparison_naturality
    (inducedEtaleRingedToposMorphism g hX hY) 0 f

/-- Degree-zero pullback comparison commutes with a square carrying a specified two-cell. -/
theorem bigJFixed_single_square {W U V X : StackInGroupoids.{u}}
    (q : StackInGroupoids.Hom U X) (a : StackInGroupoids.Hom W U)
    (p : StackInGroupoids.Hom V X) (b : StackInGroupoids.Hom W V)
    (c : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := W.toSchPseudofunctor)
      (G := X.toSchPseudofunctor)) (a.vcomp q) (b.vcomp p))
    (hX : IsDeligneMumford X) (hU : IsDeligneMumford U)
    (hV : IsDeligneMumford V) (hW : IsDeligneMumford W)
    (M : DifferentialStackModules X) {N : DifferentialStackModules W}
    (ψ : (dmModulePullback b hV hW).obj ((dmModulePullback p hX hV).obj M) ⟶ N) :
    (dmDerivedPullbackSquareOfTwoCell q a p b c hX hU hV hW).hom.app (dmDegreeZero M) ≫
      (dmStackDerivedPullback b hV hW).map (dmDegreeZeroPullback p hX hV M) ≫
      dmDegreeZeroPullback b hV hW ((dmModulePullback p hX hV).obj M) ≫
      (DerivedCategory.singleFunctor _ 0).map ψ =
    (dmStackDerivedPullback a hU hW).map (dmDegreeZeroPullback q hX hU M) ≫
      dmDegreeZeroPullback a hU hW ((dmModulePullback q hX hU).obj M) ≫
      (DerivedCategory.singleFunctor _ 0).map
        ((dmModulePullbackComp a q hW hU hX).hom.app M ≫ (etalePullbackTwoIso hX hW c).hom.app M ≫
          (dmModulePullbackComp b p hW hV hX).inv.app M ≫ ψ) := by
  apply (cancel_epi ((dmDerivedPullbackCompIso q a hX hU hW).hom.app (dmDegreeZero M))).mp
  simp only [dmDerivedPullbackSquareOfTwoCell, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [dmDegreeZeroPullback_comp, dmDegreeZeroPullback_two, dmDegreeZeroPullback_comp,
    Iso.inv_hom_id_app_assoc]

end HodgeAtoms
