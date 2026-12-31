module


public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.pushforward_properties
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.abelian_quotient_stack_public.ofAdditiveAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.pushforward_translation

@[expose] public section

universe v u
open CategoryTheory Opposite
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A B A' B' : Sheaf J AddCommGrpCat.{max u v}}

/-- `P ∧_φ A'`: the extension of structure group, with its actual sheaf and action. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.torsor_pushforward"]
def CategoryTheory.Sheaf.Torsor.balancedTorsor
    (P : CategoryTheory.Sheaf.Torsor ((CategoryTheory.abelianSheafToGrpSheaf J).obj A)) (φ : A ⟶ A') :
    CategoryTheory.Sheaf.Torsor ((CategoryTheory.abelianSheafToGrpSheaf J).obj A') :=
  let h := CategoryTheory.Sheaf.Torsor.balancedTorsor_properties P φ
  CategoryTheory.Sheaf.Torsor.ofAdditiveAction
    ⟨P.balancedPresheaf φ, h.1⟩ (P.balancedTranslation φ)
    h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2.1 h.2.2.2.2.2.2


end
