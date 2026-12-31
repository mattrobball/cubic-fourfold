module
import HodgeAtoms.Nodes.def.chow.virtual_localization.moving_pullback_bundle_stack_splitting.torsor_iso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_inverse
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.point_unit
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_retract

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.character_retract
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition.derivedUnitAction.pullback
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_module_weight_projectors.torus_weight_chart_orthogonality.monomial_pullback
public section
open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
attribute [local instance] smallEtaleHasDerivedCategory
set_option quotPrecheck false
local notation "OnBase" F:max => StackOver.ofSlice (F).val (F).property.1 (F).property.2
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)

open CategoryTheory.MonoidalCategory
/-- Pullback of a character scalar is the same scalar for the composite map. -/
theorem bigJFixed_character_map {S : Scheme.{0}} {X Y : StackInGroupoids.{0}}
    (q : StackInGroupoids.Hom Y X) (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (f : StackInGroupoids.Hom X (schemeStack (splitTorusOver S (ULift.{0} (Fin 1))).X.left))
    (χ : TauCeti.SplitTorus.characterGroup (Fin 1)) (K : D[X]) :
    (dmStackDerivedPullback q hX hY).map (derivedUnitAction (Z := X) (dmMonomialEndo f χ) K) =
      derivedUnitAction (Z := Y) (dmMonomialEndo (q.vcomp f) χ) ((dmStackDerivedPullback q hX hY).obj K) :=
  dmStackDerivedPullback_map_derivedUnitAction q hX hY
    (dmModulePullback_map_dmMonomialEndo q hX hY f χ (𝟙_ _)) K

end HodgeAtoms.Stack
