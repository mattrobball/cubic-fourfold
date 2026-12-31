module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.dm_derived_pullback_comparison_public.dmDerivedPullbackIdentityIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms.Stack

universe u

attribute [local instance] _root_.Child1

set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency false

/-- Derived pullback along a bicategorical equivalence of Deligne--Mumford stacks is an
equivalence of derived categories. -/
@[blueprint "dm_derived_pullback_equivalence_is_equivalence"]
theorem dmStackDerivedPullbackIsEquivalenceOfBicategoryEquivalence
    {Q V : StackInGroupoids.{u}}
    (e : Bicategory.Equivalence Q.toSchPseudofunctor V.toSchPseudofunctor)
    (hV : IsDeligneMumford V) (hQ : IsDeligneMumford Q) :
    (dmStackDerivedPullback e.hom hV hQ).IsEquivalence := by
  rw [dmStackDerivedPullback_eq]
  exact CategoryTheory.Equivalence.isEquivalence_functor
    (CategoryTheory.Equivalence.mk
      (Sheaf.ringedToposTotalLeftPullback _ _
        (inducedEtaleRingedToposMorphism e.hom hV hQ))
      (Sheaf.ringedToposTotalLeftPullback _ _
        (inducedEtaleRingedToposMorphism e.inv hQ hV))
      ((dmDerivedPullbackIdentityIso _ hV).symm ≪≫ (Functor.leftUnitor _).symm ≪≫
        (dmEtaleDerivedTriangleComparison e.hom e.inv
          (Pseudofunctor.StrongTrans.id _) e.counit hQ hV hV).symm)
      (dmEtaleDerivedTriangleComparison e.inv e.hom
          (Pseudofunctor.StrongTrans.id _) e.unit.symm hV hQ hQ ≪≫
        (Functor.leftUnitor _) ≪≫ dmDerivedPullbackIdentityIso _ hQ))

end HodgeAtoms.Stack
