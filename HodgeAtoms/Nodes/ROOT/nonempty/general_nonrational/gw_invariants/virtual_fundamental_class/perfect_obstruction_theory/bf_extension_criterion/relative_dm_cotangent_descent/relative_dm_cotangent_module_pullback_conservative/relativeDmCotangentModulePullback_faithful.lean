module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_module_pullback_conservative.relativeCotangentAugmentation_moduleInverseImageFaithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_module_pullback_conservative.relativeCotangentAugmentation_geometricFaithful
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_module_pullback_conservative.relativeCotangentAugmentation_scalarExtensionFaithful
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

public section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

/-- The degreewise module pullback along the augmentation of the Čech presentation
of a smooth atlas is faithful. -/
@[blueprint "relative_dm_cotangent_module_pullback_conservative.faithful"]
theorem relativeDmCotangentModulePullback_faithful
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (a : SmoothAtlas X.toSchPseudofunctor) :
    (Sheaf.modulePullback (structureSheafCommRing
      (StackInGroupoids.toSchPseudofunctor X)) _
      (relativeCotangentAugmentation hX.isAlgebraicStack
        (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX)).Faithful := by
  refine ⟨?_⟩
  intro M N f g hfg
  have hB := relativeCotangentAugmentation_moduleInverseImageFaithful
    (relativeCotangentAugmentation hX.isAlgebraicStack
      (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX).geometric
    (relativeCotangentAugmentation_geometricFaithful hX a)
    (structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X))
  have hC := relativeCotangentAugmentation_scalarExtensionFaithful hX a
  have hMI : (Sheaf.moduleInverseImage _ _).map f =
      (Sheaf.moduleInverseImage _ _).map g := hC.map_injective hfg
  exact hB.map_injective hMI

end HodgeAtoms.Stack
