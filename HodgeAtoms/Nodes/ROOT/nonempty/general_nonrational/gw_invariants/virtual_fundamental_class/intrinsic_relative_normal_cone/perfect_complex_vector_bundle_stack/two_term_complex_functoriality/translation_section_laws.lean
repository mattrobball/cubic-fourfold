module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.pushforward_presheaf

@[expose] public section

universe v u
open CategoryTheory Opposite
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A B A' B' : Sheaf J AddCommGrpCat.{max u v}}

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.translation_section_laws"]
theorem CategoryTheory.Sheaf.Torsor.translation_section_laws (P : CategoryTheory.Sheaf.Torsor ((CategoryTheory.abelianSheafToGrpSheaf J).obj A)) (φ : A ⟶ A') (X : C)
    (a : A'.obj.obj (op X)) (s : (P.balancedPresheaf φ).obj (op X)) :
    (∀ {W W' : (Over X)ᵒᵖ} (f : W ⟶ W') (p : P.sheaf.obj.obj (op W.unop.left)),
      @Add.add (A'.obj.obj (op W'.unop.left)) _
        (s.1.app W' (P.sheaf.obj.map f.unop.left.op p)) (A'.obj.map W'.unop.hom.op a) =
      A'.obj.map f.unop.left.op (@Add.add (A'.obj.obj (op W.unop.left)) _
        (s.1.app W p) (A'.obj.map W.unop.hom.op a))) ∧
    (∀ (W : Over X) (b : A.obj.obj (op W.left)) (p : P.sheaf.obj.obj (op W.left)),
      @Add.add (A'.obj.obj (op W.left)) _ (s.1.app (op W) (P.act W.left b p))
        (A'.obj.map W.hom.op a) =
      @Add.add (A'.obj.obj (op W.left)) _ (s.1.app (op W) p) (A'.obj.map W.hom.op a) -
        φ.hom.app (op W.left) b) := by
  constructor
  · intro W W' f p
    have hs := ConcreteCategory.congr_hom (s.1.naturality f) p
    change s.1.app W' (P.sheaf.obj.map f.unop.left.op p) = A'.obj.map f.unop.left.op (s.1.app W p) at hs; have ha : A'.obj.map f.unop.left.op (A'.obj.map W.unop.hom.op a) = A'.obj.map W'.unop.hom.op a := by
      change (A'.obj.map W.unop.hom.op ≫ A'.obj.map f.unop.left.op) a = _; rw [← A'.obj.map_comp, ← op_comp, Over.w f.unop]
    rw [hs, ← ha]; exact ((A'.obj.map f.unop.left.op).hom.map_add _ _).symm
  · intro W b p
    rw [s.2 W b p]; exact sub_add_eq_add_sub _ _ _

end
