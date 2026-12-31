module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.pot_hasRanks_stabilization_partition.pot_piece_open_immersion
public import HodgeAtoms.Nodes.«def».chow.principal_cartier_chow_intersection
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Biproducts
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Monoidal
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.representable_flat_induces_ringed_topos_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_pullback_flat
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

variable {S : Scheme.{u}} {X : StackOver S} {ι : Type}


set_option backward.isDefEq.respectTransparency false in
/-- The module pullback along the inclusion of a piece of a finite clopen partition is
additive and exact. -/
theorem pot_piece_pullback_exactData
    (hX : IsSeparatedDMFiniteType X)
    (partition : ConePresentationPartition X ι)
    (hPiece : ∀ i : ι, IsSeparatedDMFiniteType ((partition.piece i).toStackOver X))
    (i : ι) :
    (Sheaf.modulePullback
        (structureSheafCommRing X.X.toSchPseudofunctor)
        (structureSheafCommRing ((partition.piece i).toStackOver X).X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism ((partition.piece i).inclusionOver X).left hX.1
          (hPiece i).1)).Additive ∧
      PreservesFiniteLimits (Sheaf.modulePullback
        (structureSheafCommRing X.X.toSchPseudofunctor)
        (structureSheafCommRing ((partition.piece i).toStackOver X).X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism ((partition.piece i).inclusionOver X).left hX.1
          (hPiece i).1)) ∧
      PreservesFiniteColimits (Sheaf.modulePullback
        (structureSheafCommRing X.X.toSchPseudofunctor)
        (structureSheafCommRing ((partition.piece i).toStackOver X).X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism ((partition.piece i).inclusionOver X).left hX.1
          (hPiece i).1)) := by
  haveI := hX.1
  haveI := (hPiece i).1
  let φ := inducedEtaleRingedToposMorphism ((partition.piece i).inclusionOver X).left hX.1
    (hPiece i).1
  let α := (sheafCompose (etaleTopology ((partition.piece i).toStackOver X).X.toSchPseudofunctor)
      (forget₂ CommRingCat RingCat.{u + 1})).map φ.structureMap ≫
    (Functor.sheafPushforwardContinuousId RingCat.{u + 1}
      (etaleTopology ((partition.piece i).toStackOver X).X.toSchPseudofunctor)).inv.app
      (ringCatSheaf (structureSheafCommRing ((partition.piece i).toStackOver X).X.toSchPseudofunctor))
  letI : (PresheafOfModules.pushforward.{u + 1} (F := 𝟭 _) α.hom).IsRightAdjoint :=
    Functor.isRightAdjoint_of_leftAdjointObjIsDefined_eq_top
      (PresheafOfModules.pullbackObjIsDefined_eq_top (F := 𝟭 _) α.hom)
  letI := (SheafOfModules.PullbackConstruction.adjunction.{u + 1}
    (F := 𝟭 _) (J := etaleTopology ((partition.piece i).toStackOver X).X.toSchPseudofunctor)
    (K := etaleTopology ((partition.piece i).toStackOver X).X.toSchPseudofunctor) α).isRightAdjoint
  have hflat : IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat)
      ((partition.piece i).inclusionOver X).left :=
    isRepresentableWith_holdsViaSome_of_isRepresentableOpenImmersion
      (pot_piece_openImmersionPresentation _ (partition.isOpen i))
      (fun p _ => inferInstance)
  refine ⟨?_, (Sheaf.modulePullback_preserves_flat _ _ φ).2
    (representableFlat_induces_ringedToposFlat _ _ _ hflat)⟩
  exact Classical.choose (Sheaf.modulePullback_preserves_kflat_and_quasi_iso _ _ φ)

/-- The derived pullback along a piece inclusion is the derived functor of the ordinary
exact module pullback. -/
theorem pot_piece_pullback_derivedIso
    (hX : IsSeparatedDMFiniteType X)
    (partition : ConePresentationPartition X ι)
    (hPiece : ∀ i : ι, IsSeparatedDMFiniteType ((partition.piece i).toStackOver X))
    (i : ι)
    (hAdd : (Sheaf.modulePullback
        (structureSheafCommRing X.X.toSchPseudofunctor)
        (structureSheafCommRing ((partition.piece i).toStackOver X).X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism ((partition.piece i).inclusionOver X).left hX.1
          (hPiece i).1)).Additive)
    (hLim : PreservesFiniteLimits (Sheaf.modulePullback
        (structureSheafCommRing X.X.toSchPseudofunctor)
        (structureSheafCommRing ((partition.piece i).toStackOver X).X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism ((partition.piece i).inclusionOver X).left hX.1
          (hPiece i).1)))
    (hColim : PreservesFiniteColimits (Sheaf.modulePullback
        (structureSheafCommRing X.X.toSchPseudofunctor)
        (structureSheafCommRing ((partition.piece i).toStackOver X).X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism ((partition.piece i).inclusionOver X).left hX.1
          (hPiece i).1))) :
    Nonempty ((Sheaf.modulePullback
        (structureSheafCommRing X.X.toSchPseudofunctor)
        (structureSheafCommRing ((partition.piece i).toStackOver X).X.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism ((partition.piece i).inclusionOver X).left hX.1
          (hPiece i).1)).mapDerivedCategory ≅
      dmStackDerivedPullback ((partition.piece i).inclusionOver X).left hX.1 (hPiece i).1) := by
  haveI := hAdd
  haveI := hLim
  haveI := hColim
  exact ⟨@asIso _ _ _ _ _ (Sheaf.ringedToposTotalLeftPullback_structures
    (structureSheafCommRing X.X.toSchPseudofunctor)
    (structureSheafCommRing ((partition.piece i).toStackOver X).X.toSchPseudofunctor)
    (inducedEtaleRingedToposMorphism ((partition.piece i).inclusionOver X).left hX.1
      (hPiece i).1)).2.2.choose⟩

end HodgeAtoms.Stack
