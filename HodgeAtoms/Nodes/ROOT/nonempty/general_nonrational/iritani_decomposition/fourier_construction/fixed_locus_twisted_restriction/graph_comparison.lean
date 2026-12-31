module
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison.api

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.representable_projection_descent.dm_etale_derived_triangle_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_foundations.dm_pullback_laws
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.value_base_change

public section
open CategoryTheory CategoryTheory.Bicategory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
open Stack
attribute [local instance] smallEtaleHasDerivedCategory
local notation "St" X:arg => StackInGroupoids.toSchPseudofunctor X

/-- Pulling along an identified composite uses the inverse cell followed
by the canonical composition comparison. -/
theorem bigJFixed_graph_comparison {X W Z : StackInGroupoids.{0}}
    (hX : IsDeligneMumford X) (hW : IsDeligneMumford W) (hZ : IsDeligneMumford Z)
    (p : St W ⟶ St X) (w : St Z ⟶ St W) (r : St Z ⟶ St X)
    (u : w ≫ p ≅ r) (K : DerivedCategory (DifferentialStackModules X)) :
    (dmEtaleDerivedTriangleComparison (X := W) (S := X) (T := Z) p w r u hW hX hZ).inv.app K =
    (dmEtaleDerivedTwoMorphism hX hZ u).inv.app K ≫
      (dmDerivedPullbackCompIso p w hX hW hZ).hom.app K := by
  have h := dmEtaleDerivedPullbackCoherence.{0}.choose_spec.choose_spec.2.2.2.2.2.2.2
    hX hW hZ p w
  rw [dmEtaleDerivedTriangleComparison_eq, h]
  rfl
end HodgeAtoms
