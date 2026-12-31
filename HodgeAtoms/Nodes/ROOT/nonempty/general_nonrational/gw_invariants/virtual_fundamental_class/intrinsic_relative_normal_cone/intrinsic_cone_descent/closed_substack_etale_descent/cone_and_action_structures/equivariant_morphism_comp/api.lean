module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism_comp
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.equivariant_morphism_comp

public section

open CategoryTheory Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Cones

universe u

/-- The underlying morphism of a composite equivariant morphism is the composite. -/
theorem EquivariantMorphism.comp_φ {S : Scheme.{u}} {X Z₁ Z₂ Z₃ : StackInGroupoids.{u}}
    {πZ₁ : Z₁.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πZ₂ : Z₂.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πZ₃ : Z₃.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {πX : X.toSchPseudofunctor ⟶ (HodgeAtoms.Stack.schemeStack S).toSchPseudofunctor}
    {A : PointedContractingA1Action X Z₁ πZ₁ πX}
    {B : PointedContractingA1Action X Z₂ πZ₂ πX}
    {C : PointedContractingA1Action X Z₃ πZ₃ πX}
    (m₁ : EquivariantMorphism A B) (m₂ : EquivariantMorphism B C) :
    (m₁.comp m₂).φ = m₁.φ ≫ m₂.φ :=
  rfl

end HodgeAtoms.Cones
