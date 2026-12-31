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

public noncomputable section

open CategoryTheory CategoryTheory.Sheaf TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u
attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false

local notation "EtaleRing" X:max => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

unseal dmModulePullback in
/-- The degree-zero comparison commutes with a change of map by a 2-isomorphism. -/
theorem dmDegreeZeroPullback_two {X Y : StackInGroupoids.{u}}
    {f g : StackInGroupoids.Hom Y X}
    (c : @Iso _ (Pseudofunctor.StrongTrans.homCategory
      (F := Y.toSchPseudofunctor) (G := X.toSchPseudofunctor)) f g)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (M : DifferentialStackModules X) {N : DifferentialStackModules Y}
    (ψ : (dmModulePullback g hX hY).obj M ⟶ N) :
    (dmEtaleDerivedTwoMorphism hX hY c).hom.app (dmDegreeZero M) ≫
        dmDegreeZeroPullback g hX hY M ≫ (DerivedCategory.singleFunctor _ 0).map ψ =
      dmDegreeZeroPullback f hX hY M ≫
        (DerivedCategory.singleFunctor _ 0).map ((etalePullbackTwoIso hX hY c).hom.app M ≫ ψ) := by
  let F := inducedEtaleRingedToposMorphism f hX hY
  let G := inducedEtaleRingedToposMorphism g hX hY
  have hF := ringedToposTotalLeftPullback_coherence.{u + 1}.2.1
    (R := EtaleRing X) (S := EtaleRing Y) F
  have hG := ringedToposTotalLeftPullback_coherence.{u + 1}.2.1
    (R := EtaleRing X) (S := EtaleRing Y) G
  letI := hF.choose
  letI := hG.choose
  letI := hF.choose_spec
  letI := hG.choose_spec
  rw [etalePullbackTwoIso_eq]
  exact ringedToposSinglePullbackComparison_two (etaleRingedToposTwoCellIso hX hY c) 0 M ψ

end HodgeAtoms
