module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square_at
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p
@[blueprint "prestable_geometric_stack_fibres"]
def HasPrestableGeometricFibres
    {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S) : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of K))) S)
      , ∃ (C : Scheme.{u})
          (k : StackInGroupoids.Hom (schemeStack C) X)
          (q : C ⟶ Spec (CommRingCat.of K)),
          ∃ _ : Square[(schemeStack C).toSchPseudofunctor;
              k, schemeStackMap q; f, t], PrestableFamily q

end HodgeAtoms
