module

public import HodgeAtoms.Nodes.def.stack_layer.scheme_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_and_extensions
import TauCeti.CategoryTheory.IsomorphismClasses

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite

universe u

/-- A morphism into a scheme stack sends isomorphic objects of the source stack to equal points. -/
theorem schemeStack_point_eq_of_iso_gen
    {X : StackInGroupoids.{u}} {S : Scheme.{u}}
    (F : StackInGroupoids.Hom X (schemeStack S))
    {T : Scheme.{u}} {x y : X.toSchPseudofunctor.obj ⟨op T⟩} (e : x ≅ y) :
    ((F.app ⟨op T⟩).toFunctor.obj x).down.as =
      ((F.app ⟨op T⟩).toFunctor.obj y).down.as := by
  exact Pseudofunctor.ofPresheaf.eq_of_hom
    (P := yoneda.obj S)
    ((F.app ⟨op T⟩).toFunctor.map e.hom)

/-- The class of a lift after changing the target diagram is the class of the object with its
identification composed with the diagram isomorphism. -/
theorem liftClassesChangeDiagram_mk
    {A B : Type*} [Category A] [Category B] (F : A ⥤ B)
    {x y : B} (e : x ≅ y)
    (l : CategoricalPullback F ((Functor.const (Discrete PUnit.{1})).obj x)) :
    liftClassesChangeDiagram F e
        (Quotient.mk (isIsomorphicSetoid (CategoricalPullback F
          ((Functor.const (Discrete PUnit.{1})).obj x))) l) =
      Quotient.mk (isIsomorphicSetoid (CategoricalPullback F
          ((Functor.const (Discrete PUnit.{1})).obj y)))
        ⟨l.fst, l.snd, l.iso ≪≫ e⟩ := by
  dsimp only [liftClassesChangeDiagram]
  exact Functor.isomorphismClasses_map_mk _ _

end HodgeAtoms.Stack
