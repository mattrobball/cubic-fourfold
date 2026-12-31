module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_dm_morphism_definition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_pullback_reflects_zero.geometric_stalks_detect_zero_module
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.smooth_surjective_pullback_reflects_zero.smooth_surjective_pullback_zero_geometric_stalks
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal

/-!
# Pullback along a smooth surjective morphism of Deligne–Mumford stacks detects zero

New-layer restatement (stacks over all schemes of a universe `u`, no base) of the old
`smoothSurjectivePullbackReflectsZero` (stated there over `Spec ℂ` at universe 0; nothing in it
uses the complex numbers). The module pullback along a ringed-topos morphism is general and is used
as it is.
-/

@[expose] public section

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- For Deligne–Mumford stacks `X'` and `X`, a morphism `g : X' ⟶ X` (no representability
hypothesis) that is smooth and surjective in the atlas sense, and a quasi-coherent module `M` over
the structure sheaf of commutative rings `O_X` of `X_et`, the module pullback along the induced
étale ringed-topos morphism detects zero: if `g^* M = 0` then `M = 0`. -/
@[blueprint "def.stack_layer.users.relative_duality.smooth_surjective_pullback_reflects_zero"]
theorem smoothSurjectivePullbackReflectsZero {X X' : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X') (g : StackInGroupoids.Hom X' X)
    (_hSmoothSurjective : SmoothSurjectiveDMStackHom hX' hX g)
    (M : SheafOfModules.{u + 1} (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
    (_hM : SheafOfModules.isQuasicoherent
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)) M)
    (_hPullbackZero : Limits.IsZero ((Sheaf.modulePullback
      (structureSheafCommRing X.toSchPseudofunctor) (structureSheafCommRing X'.toSchPseudofunctor)
      (inducedEtaleRingedToposMorphism g hX hX')).obj M)) :
    Limits.IsZero M := by
  exact geometricStalks_detectZeroModule M
    (smoothSurjectivePullbackZero_geometricStalks hX hX' g _hSmoothSurjective M _hM _hPullbackZero)

end HodgeAtoms.Stack
