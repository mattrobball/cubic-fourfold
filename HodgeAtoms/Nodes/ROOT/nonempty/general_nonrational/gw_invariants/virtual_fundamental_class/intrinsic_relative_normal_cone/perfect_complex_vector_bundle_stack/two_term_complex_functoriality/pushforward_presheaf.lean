module


public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.abelian_quotient_stack_public.act
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.CategoryTheory.Sites.SheafHom

@[expose] public section

universe v u
open CategoryTheory Opposite
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
variable {A B A' B' : Sheaf J AddCommGrpCat.{max u v}}

/-- The carrier presheaf of extension of structure group, as a subfunctor of the
existing internal-Hom presheaf. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.two_term_complex_functoriality.pushforward_presheaf"]
def CategoryTheory.Sheaf.Torsor.balancedPresheaf (P : CategoryTheory.Sheaf.Torsor ((CategoryTheory.abelianSheafToGrpSheaf J).obj A)) (φ : A ⟶ A') :
    Cᵒᵖ ⥤ Type (max u v) :=
  (show Subfunctor (presheafHom P.sheaf.obj (A'.obj ⋙ forget AddCommGrpCat)) from
    { obj X := {s | ∀ (W : Over X.unop) (a : A.obj.obj (op W.left))
          (p : P.sheaf.obj.obj (op W.left)),
          s.app (op W) (P.act W.left a p) = @Sub.sub (A'.obj.obj (op W.left)) _ (s.app (op W) p) (φ.hom.app (op W.left) a)}
      map := by
        intro X Y f s hs W a p
        exact hs ((Over.map f.unop).obj W) a p }).toFunctor

end
