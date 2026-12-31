module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_bundle_stack_splitting.dual_square
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_cone_comparison.obstruction_bundle_summand.etale_dual
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_pullback_dual_to_etale_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- Pulling back the dual of a bundle realizing a weight module gives a bundle
realizing the dual of the pulled-back module. -/
theorem pullback_dual_weight_realization {X Y : StackInGroupoids.{0}}
    (g : StackInGroupoids.Hom X Y) (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X)
    (B : StackFiniteLocallyFreeModule Y) (M : DifferentialStackModules Y)
    (ε : (SheafOfModules.restrictScalars (structureSheafComparison Y).hom).obj
      (stackFiniteLocallyFree_toEtale B) ≅ M) :
    Nonempty ((SheafOfModules.restrictScalars (structureSheafComparison X).hom).obj
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback g
        (stackFiniteLocallyFree_dual B))) ≅ ((dmModulePullback g hY hX).obj M).dual) := by
  rw [dmModulePullback_def]
  have := stackFiniteLocallyFree_etalePullbackComparison_iso g hY hX B
  let T := Sheaf.modulePullback (structureSheafCommRing Y.toSchPseudofunctor)
    (structureSheafCommRing X.toSchPseudofunctor) (inducedEtaleRingedToposMorphism g hY hX)
  let e := (asIso (stackFiniteLocallyFree_etalePullbackComparison g hY hX B)).symm ≪≫ T.mapIso ε
  obtain ⟨d⟩ := stackFiniteLocallyFree_pullback_dual_toEtale_iso g B
  obtain ⟨b⟩ := stackFiniteLocallyFree_toEtale_dual_iso_of_isDeligneMumford hX
    (stackFiniteLocallyFree_pullback g B)
  exact ⟨(SheafOfModules.restrictScalars (structureSheafComparison X).hom).mapIso d ≪≫
    b ≪≫ SheafOfModules.dualIso.{1} e⟩

end HodgeAtoms
