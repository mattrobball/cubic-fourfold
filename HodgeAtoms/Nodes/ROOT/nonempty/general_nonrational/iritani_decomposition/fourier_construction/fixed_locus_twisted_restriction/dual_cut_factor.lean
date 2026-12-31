module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.dual_retract_split

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.one_node.dual_form
public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)


/-- Change the two section models and factor their obstruction arrows
through the chosen relative presentations in a restriction square. -/
theorem bigJFixed_dual_cut_factor {Q : StackInGroupoids.{0}} {A B A' B' G G' R : D[Q]}
    (e : A ≅ A') (b : B ≅ B') (l : A ⟶ B)
    {ψ : complexDual A ⟶ G} {ψ' : complexDual B ⟶ G'}
    {c : G ⟶ R} {c' : G' ⟶ R}
    {f : complexDual A' ⟶ R} {g : complexDual B' ⟶ R}
    (h : ψ ≫ c = complexDualMap e.inv ≫ f)
    (h' : ψ' ≫ c' = complexDualMap b.inv ≫ g)
    (hr : complexDualMap (e.inv ≫ l ≫ b.hom) ≫ f = g) :
    complexDualMap l ≫ ψ ≫ c = ψ' ≫ c' := by
  rw [h, h', ← hr, ← Category.assoc, ← complexDualMap_comp,
    ← Category.assoc, ← complexDualMap_comp, Category.assoc, Category.assoc,
    b.hom_inv_id, Category.comp_id]

end HodgeAtoms.Stack
