module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.map_value
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_triangle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.op_additive_sum

public section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated MonoidalCategory
open CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)

/-- The dual of a finite direct sum of complexes on a Deligne–Mumford stack is the direct sum
of the duals: the inclusions are the duals of the projections and the duals of the inclusions
are the projections. -/
theorem bigJFixed_complexDual_sum {M : StackInGroupoids.{0}} {n : ℕ} (Z : Fin n → D[M]) :
    ∃ e : (⨁ fun j => complexDual (Z j)) ≅ complexDual (⨁ Z),
      (∀ j, biproduct.ι (fun j => complexDual (Z j)) j ≫ e.hom =
        complexDualMap (biproduct.π Z j)) ∧
      ∀ j, e.hom ≫ complexDualMap (biproduct.ι Z j) =
        biproduct.π (fun j => complexDual (Z j)) j := by
  let _ := derivedSheafMonoidalClosedData Ret[M]
  have hadd := (derivedSheaf_dual_triangle Ret[M] (𝟙_ D[M])).1
  exact bigJFixed_op_additive_sum (MonoidalClosed.internalHom.flip.obj (𝟙_ D[M])) Z

end HodgeAtoms.Stack
