module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.module_pullback_square_mate
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.ringed_topos_morphism.square_base_ring_map
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change

public section

open CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

/-- The conormal base-change ring map of a square of Deligne-Mumford stacks is the base-ring map of
the induced square of etale ringed topoi. -/
theorem dmConormalBaseChangeRingMap_eq_squareBaseRingMap {F X F' X' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (q : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c : (g ≫ i : F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor) ≅ i' ≫ q) :
    dmConormalBaseChangeRingMap hF hX hF' hX' i q g i' c =
      (Sheaf.RingedToposMorphism.squareBaseRingMap
        (inducedEtaleRingedToposMorphism i hX hF) (inducedEtaleRingedToposMorphism i' hX' hF')
        (inducedEtaleRingedToposMorphism q hX hX') (inducedEtaleRingedToposMorphism g hF hF')
        (etaleRingedToposSquareIso hF hX hF' hX' i q g i' c)).1 := by
  rfl

/-- Factorization of the conormal base-change ring map through the structure maps of `i` and `i'`. -/
theorem dmConormalBaseChangeRingMap_square {F X F' X' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c : @CategoryTheory.Iso (F'.toSchPseudofunctor ⟶ X.toSchPseudofunctor)
      Pseudofunctor.StrongTrans.homCategory (g.vcomp i) (i'.vcomp f)) :
    (Sheaf.ringedInverseImage (inducedEtaleRingedToposMorphism g hF hF').geometric).map
        (inducedEtaleRingedToposMorphism i hX hF).structureMap ≫
      (inducedEtaleRingedToposMorphism g hF hF').structureMap =
    dmConormalBaseChangeRingMap hF hX hF' hX' i f g i' c ≫
      (inducedEtaleRingedToposMorphism i' hX' hF').structureMap := by
  rw [dmConormalBaseChangeRingMap_eq_squareBaseRingMap]
  exact (Sheaf.RingedToposMorphism.squareBaseRingMap
    (inducedEtaleRingedToposMorphism i hX hF) (inducedEtaleRingedToposMorphism i' hX' hF')
    (inducedEtaleRingedToposMorphism f hX hX') (inducedEtaleRingedToposMorphism g hF hF')
    (etaleRingedToposSquareIso hF hX hF' hX' i f g i' c)).2

end HodgeAtoms
