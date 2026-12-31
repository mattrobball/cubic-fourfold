module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.relative_cotangent_descent_object
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.stack_identity_representable
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Sites.Point.Conservative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_cotangent_augmentation_flat.points_conservative
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_module_pullback_conservative.relativeCotangentAugmentation_scalarExtensionStalkwiseFaithful
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

public section

namespace HodgeAtoms.Stack

open CategoryTheory Bicategory TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

universe u

/-- Extension of scalars along the structure-sheaf map of the ringed
augmentation of the Čech presentation of a smooth atlas is faithful. -/
@[blueprint "relative_dm_cotangent_module_pullback_conservative.scalar_extension_faithful"]
theorem relativeCotangentAugmentation_scalarExtensionFaithful
    {X : StackInGroupoids.{u}} (hX : IsDeligneMumford X)
    (a : SmoothAtlas X.toSchPseudofunctor) :
    letI : (PresheafOfModules.pushforward
        ((sheafCompose _ (forget₂ CommRingCat RingCat.{u + 1})).map
          (relativeCotangentAugmentation hX.isAlgebraicStack
            (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX).structureMap ≫
          (Functor.sheafPushforwardContinuousId RingCat.{u + 1} _).inv.app _).hom).IsRightAdjoint :=
        PresheafOfModules.instIsRightAdjointPushforward _
    (SheafOfModules.pullback.{u + 1} (F := 𝟭 _) (J := _) (K := _)
      ((sheafCompose _ (forget₂ CommRingCat RingCat.{u + 1})).map
        (relativeCotangentAugmentation hX.isAlgebraicStack
          (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a hX).structureMap ≫
        (Functor.sheafPushforwardContinuousId RingCat.{u + 1} _).inv.app _)).Faithful := by
  refine ⟨?_⟩
  intro M N f g hfg
  have hP := relativeCotangentAugmentation_points_conservative hX.isAlgebraicStack
    (𝟙 X.toSchPseudofunctor) (stackIdentity_isRepresentable X) a
  haveI : AB5OfSize.{u + 1, u + 1} (AddCommGrpCat.{u + 1}) :=
    inferInstanceAs (AB5 (AddCommGrpCat.{u + 1}))
  have hJF := hP.jointlyFaithful (AddCommGrpCat.{u + 1})
  have hUnder : (SheafOfModules.toSheaf _).map f =
      (SheafOfModules.toSheaf _).map g := by
    apply hJF.map_injective
    intro Φ
    apply relativeCotangentAugmentation_scalarExtensionStalkwiseFaithful hX a Φ.obj
    have h1 := congrArg (fun x =>
      (SheafOfModules.toSheaf _).map x) hfg
    exact congrArg (Φ.obj.sheafFiber (A := AddCommGrpCat.{u + 1})).map h1
  exact Functor.Faithful.map_injective hUnder

end HodgeAtoms.Stack
