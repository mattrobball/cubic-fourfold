module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.prestable_geometric_stack_fibres
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.prestable_geometric_stack_fibres

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

local notation "Square[" Y ";" k "," p ";" f "," a "]" =>
  @HodgeAtoms.Stack.TwoCartesianSquareAt _ _ _ _ _ Y f a k p

/-- A geometric-fibre hypothesis supplies a prestable scheme chart at each chosen geometric
point of the base. -/
theorem HasPrestableGeometricFibres.exists_chart
    {X S : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X S}
    (hfibres : HasPrestableGeometricFibres f)
    (K : Type u) [Field K] [IsAlgClosed K]
    (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of K))) S) :
    ∃ (C : Scheme.{u}) (k : StackInGroupoids.Hom (schemeStack C) X)
      (q : C ⟶ Spec (CommRingCat.of K)),
      ∃ _ : Square[(schemeStack C).toSchPseudofunctor; k, schemeStackMap q; f, t],
        PrestableFamily q := hfibres K t

/-- A morphism has prestable geometric fibres when every geometric point has a
prestable scheme chart. -/
theorem hasPrestableGeometricFibres_of_forall {X S : StackInGroupoids.{u}}
    {f : StackInGroupoids.Hom X S}
    (h : ∀ (K : Type u) [Field K] [IsAlgClosed K]
      (t : StackInGroupoids.Hom (schemeStack (Spec (CommRingCat.of K))) S),
      ∃ (C : Scheme.{u}) (k : StackInGroupoids.Hom (schemeStack C) X)
        (q : C ⟶ Spec (CommRingCat.of K)),
        ∃ _ : Square[(schemeStack C).toSchPseudofunctor; k, schemeStackMap q; f, t],
          PrestableFamily q) : HasPrestableGeometricFibres f := h

end HodgeAtoms
