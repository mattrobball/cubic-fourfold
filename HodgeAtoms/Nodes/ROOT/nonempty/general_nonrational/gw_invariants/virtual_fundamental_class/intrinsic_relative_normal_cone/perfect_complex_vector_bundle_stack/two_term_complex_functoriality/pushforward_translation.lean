module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.translation_section_laws

@[expose] public section

universe v u
open CategoryTheory Opposite
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A B A' B' : Sheaf J AddCommGrpCat.{max u v}}

/-- Translation on the extension carrier is addition in the target group. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.pushforward_translation"]
def CategoryTheory.Sheaf.Torsor.balancedTranslation (P : CategoryTheory.Sheaf.Torsor ((CategoryTheory.abelianSheafToGrpSheaf J).obj A)) (φ : A ⟶ A') (X : C)
    (a : A'.obj.obj (op X))
    (s : (P.balancedPresheaf φ).obj (op X)) : (P.balancedPresheaf φ).obj (op X) := by
  refine ⟨{ app := fun W => TypeCat.ofHom (fun p => @Add.add (A'.obj.obj (op W.unop.left)) _
              (s.1.app W p) (A'.obj.map W.unop.hom.op a))
            naturality := ?_ }, (P.translation_section_laws φ X a s).2⟩
  intro W W' f
  ext p
  exact (P.translation_section_laws φ X a s).1 f p

end
