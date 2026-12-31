module
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.trivial_ext
public import HodgeAtoms.Nodes.def.stack_layer.pointed_torsor_family_evaluation
import all HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_total
import all HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_total_public.schemeActionLabelsMap
import all HodgeAtoms.Nodes.def.stack_layer.stack_action_quotient_total_public.schemeActionPointsMap
public section
open AlgebraicGeometry CategoryTheory Opposite HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false

/-- A loop over a group coordinate acts on the underlying point by that coordinate. -/
theorem unitLabelArrow_section {S : Scheme.{0}} (G : Grp (Over S))
    {Q : Mod (Over S) G.X} {U V : Over S} (e : V = U)
    (g : U ⟶ G.X) (s t : V ⟶ Q.X)
    (m : unitLabel s ⟶ unitLabel t) :
    let b := (yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U)
    ∀ h h', m.base = eqToHom h ≫ (⟨𝟙 (op U), g⟩ : b ⟶ b) ≫ eqToHom h' →
      t = (eqToHom e ≫ g) • s := by
  subst V
  intro b h h' hm
  have he := Discrete.eq_of_hom m.fiber
  rw [hm, eqToHom_refl, Category.id_comp, Category.comp_id] at he
  change g • (𝟙 U ≫ s) = t at he
  rw [eqToHom_refl, Category.id_comp]
  rw [Category.id_comp] at he
  exact he.symm

end HodgeAtoms
