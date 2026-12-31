module

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.abelian_quotient_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.torsor_pushforward
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.torsor_pushforward

@[expose] public section

universe v u
open CategoryTheory Opposite
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A B A' B' : Sheaf J AddCommGrpCat.{max u v}}


/-- The additive action on the balanced-family torsor is translation of families. -/
theorem CategoryTheory.Sheaf.Torsor.balancedTorsor_act
    (P : CategoryTheory.Sheaf.Torsor ((abelianSheafToGrpSheaf J).obj A)) (φ : A ⟶ A')
    (X : C) (a : A'.obj.obj (op X)) (s : (P.balancedTorsor φ).sheaf.obj.obj (op X)) :
    (P.balancedTorsor φ).act X a s = P.balancedTranslation φ X a s := by
  dsimp only [balancedTorsor]
  erw [CategoryTheory.Sheaf.Torsor.ofAdditiveAction_act]

end
