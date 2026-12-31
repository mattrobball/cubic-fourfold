module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.flat_pullback_compat.section_divisor_flat_pullback_local_orders.vertical_bridge_chart
import HodgeAtoms.Nodes.«def».stack_layer.presheaf_pseudofunctor_public.hom_eq
import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_two_term_resolution.faces_support

public section
open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms

/-- The composite of a component map into a stack, a fixed inclusion component
identified with another map by an isomorphism, and an evaluation to a scheme
stack is the scheme-stack map of the given scheme morphism, when the second
component agrees with the evaluation on underlying scheme morphisms and the
composite with the evaluation is the given scheme morphism. -/
theorem bigJFixed_point_image {F Y : Scheme.{0}} {Z X : StackInGroupoids.{0}}
    (i : F ⟶ Y) (w : StackInGroupoids.Hom (schemeStack F) Z)
    (inc g : StackInGroupoids.Hom Z X)
    (e : @Iso _ (Pseudofunctor.StrongTrans.homCategory (F := Z.toSchPseudofunctor)
      (G := X.toSchPseudofunctor)) inc g)
    (ev : StackInGroupoids.Hom X (schemeStack Y))
    (f : StackInGroupoids.Hom Z (schemeStack Y))
    (h : ∀ (U : Scheme.{0}) (x : Z.toSchPseudofunctor.obj ⟨op U⟩),
      (((g.vcomp ev).app ⟨op U⟩).toFunctor.obj x).down.as =
        ((f.app ⟨op U⟩).toFunctor.obj x).down.as)
    (k : ∀ (U : Scheme.{0}) (t : U ⟶ F),
      (((w.vcomp f).app ⟨op U⟩).toFunctor.obj ⟨⟨t⟩⟩).down.as = t ≫ i) :
    w.vcomp (inc.vcomp ev) = schemeStackMap i := by
  apply HodgeAtoms.Stack.schemeStackHom_eq_of_obj_eq
  intro U t
  set x := ((w.app ⟨op U⟩).toFunctor.obj ⟨⟨t⟩⟩) with hx
  have h1 : ((ev.app ⟨op U⟩).toFunctor.obj ((inc.app ⟨op U⟩).toFunctor.obj x)).down.as =
      ((ev.app ⟨op U⟩).toFunctor.obj ((g.app ⟨op U⟩).toFunctor.obj x)).down.as :=
    HodgeAtoms.Stack.hom_eq (yoneda.obj Y)
      ((ev.app ⟨op U⟩).toFunctor.map ((e.hom.as.app ⟨op U⟩).toNatTrans.app x))
  have h2 := h U x
  have h3 := k U t
  have h4 : (((schemeStackMap i).app ⟨op U⟩).toFunctor.obj ⟨⟨t⟩⟩).down.as = t ≫ i :=
    HodgeAtoms.schemeStackMap_point_down_as i ⟨op U⟩ ⟨⟨t⟩⟩
  rw [h4]
  change ((ev.app ⟨op U⟩).toFunctor.obj ((inc.app ⟨op U⟩).toFunctor.obj x)).down.as = t ≫ i
  exact h1.trans (h2.trans h3)

end HodgeAtoms
