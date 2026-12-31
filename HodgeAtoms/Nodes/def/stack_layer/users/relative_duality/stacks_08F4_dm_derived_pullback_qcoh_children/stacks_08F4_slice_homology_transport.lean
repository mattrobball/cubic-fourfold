module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.induced_etale_ringed_topos_morphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_total_left_pullback_public.ringedToposTotalLeftPullback
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.section_pair_presheaf_restriction
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.child2.homology_commute

public section
namespace HodgeAtoms.Stack

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

universe u w

/-- Homology commutes with restriction to the slice over an affine chart `V`:
the restriction of `H^i(Lg^* K)` to the slice over `V` is the `i`-th homology
of the derived restriction of `Lg^* K` to the slice. -/
@[blueprint "stacks_08F4_slice_homology_transport"]
theorem stacks08F4SliceHomologyTransport
    {X Y : StackInGroupoids.{u}} (g : StackInGroupoids.Hom Y X)
    (hX : IsDeligneMumford X) (hY : IsDeligneMumford Y)
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor) (hU : IsAffineEtaleObject U)
    (V : AlgebraicSpaceEtaleObject Y.toSchPseudofunctor) (hV : IsAffineEtaleObject V)
    (s : (sectionPairPresheaf g U hX hY).obj (op V))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))]
    [HasDerivedCategory.{w} (SheafOfModules.{u + 1}
      ((TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)).over V))]
    [(SheafOfModules.overFunctor.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) V).Additive]
    [Limits.PreservesFiniteLimits (SheafOfModules.overFunctor.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) V)]
    [Limits.PreservesFiniteColimits (SheafOfModules.overFunctor.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) V)]
    (K : DerivedCategory (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))))
    (i : ℤ) :
    Nonempty ((((HomologicalComplexUpToQuasiIso.homologyFunctor
      (C := SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)))
      (c := ComplexShape.up ℤ) i).obj
      ((Sheaf.ringedToposTotalLeftPullback
        (structureSheafCommRing X.toSchPseudofunctor)
        (structureSheafCommRing Y.toSchPseudofunctor)
        (inducedEtaleRingedToposMorphism g hX hY)).obj K)).over V) ≅
      ((HomologicalComplexUpToQuasiIso.homologyFunctor
        (C := SheafOfModules.{u + 1}
          ((TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)).over V))
        (c := ComplexShape.up ℤ) i).obj
        ((SheafOfModules.overFunctor.{u + 1}
          (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) V).mapDerivedCategory.obj
          ((Sheaf.ringedToposTotalLeftPullback
            (structureSheafCommRing X.toSchPseudofunctor)
            (structureSheafCommRing Y.toSchPseudofunctor)
            (inducedEtaleRingedToposMorphism g hX hY)).obj K)))) := by
  obtain ⟨e, -⟩ := homology_mapDerivedCategory
    (SheafOfModules.overFunctor.{u + 1}
      (TauCeti.SheafOfModules.ringCatSheaf (structureSheafCommRing Y.toSchPseudofunctor)) V) i
  exact ⟨(e.app _).symm⟩

end HodgeAtoms.Stack
