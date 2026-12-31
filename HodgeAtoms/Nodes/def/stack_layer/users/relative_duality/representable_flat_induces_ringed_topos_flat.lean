module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.flat_of_stalk_maps
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.geometric_points_conservative
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_map_flat_at_geometric_point
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.unbounded_flat_k_flat_resolutions
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Restriction

/-!
# A representable flat morphism of Deligne–Mumford stacks gives a flat ringed-topos morphism

New-layer restatement (stacks over all schemes of a universe `u`, no base) of the old
`representableFlat_induces_ringedToposFlat` (stated there over `Spec ℂ` at universe 0; nothing in
it uses the complex numbers). Flatness of a sheaf of modules (exactness of `F ⊗ -`) is the
general notion of the old file `unbounded_flat_k_flat_resolutions` and is used as it is.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- For a morphism `g : X' ⟶ X` of Deligne–Mumford stacks that is representable by algebraic
spaces with flat projections (read on étale presentations), with induced morphism
`φ = (g_et, α_g)` of small étale ringed topoi, the structure sheaf `O_{X'}` is flat as a module
over `g_et⁻¹ O_X`: the unit `O_{X'}`-module, with scalars restricted along the structure map
`α_g : g_et⁻¹ O_X ⟶ O_{X'}`, is a flat `g_et⁻¹ O_X`-module.

The reduction to stalks is adapted from AxiomMath/Stacks,
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleFlatTopos.lean, Apache-2.0. -/
@[blueprint "def.stack_layer.users.relative_duality.representable_flat_induces_ringed_topos_flat"]
theorem representableFlat_induces_ringedToposFlat {X X' : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X' X) (hX : IsDeligneMumford X) (hX' : IsDeligneMumford X')
    (_hflat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) g) :
    let φ := inducedEtaleRingedToposMorphism g hX hX'
    _root_.Flat.{u + 1} ((Sheaf.ringedInverseImage φ.geometric).obj
      (structureSheafCommRing X.toSchPseudofunctor))
      ((SheafOfModules.pushforward
        ((sheafCompose (etaleTopology X'.toSchPseudofunctor)
            (forget₂ CommRingCat RingCat.{u + 1})).map φ.structureMap ≫
          (Functor.sheafPushforwardContinuousId RingCat.{u + 1}
            (etaleTopology X'.toSchPseudofunctor)).inv.app
            (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))).obj
        (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X'.toSchPseudofunctor)))) := by
  dsimp only
  refine flat_of_stalkMap_flat.{u + 1}
    (inducedEtaleRingedToposMorphism g hX hX').structureMap (geometricPoints_conservative (X := X')) ?_
  rintro p ⟨x, ⟨e⟩⟩
  exact structureMap_stalk_flat g hX hX' _hflat p x e

end HodgeAtoms.Stack
