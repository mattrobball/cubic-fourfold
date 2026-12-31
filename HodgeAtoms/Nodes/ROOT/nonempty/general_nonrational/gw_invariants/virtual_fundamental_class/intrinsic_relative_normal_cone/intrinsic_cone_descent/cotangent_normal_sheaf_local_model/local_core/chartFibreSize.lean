module

public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.quotient_transport_public.conormalQuotientTotal
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.cotangent_normal_sheaf_local_model.local_core.essentiallySmall_fiber_of_iso_over
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.conormal_translation_quotient_is_algebraic
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.small_iso_classes_of_algebraic_stack
import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice_is_stack
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.of_slice_public.ofSlice.api

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open scoped MonObj CartesianMonoidalCategory

namespace HodgeAtoms.Stack.CotangentLocal
universe w

/-- Total comparisons over a faithful functor of sites transport size bounds to
the values of the pseudofunctor on the source site. -/
theorem essentiallySmall_of_total_comparison {D D' K : Type*}
    [Category* D] [Category* D'] [Category* K]
    (P : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat)
    (Q : Pseudofunctor (LocallyDiscrete D'ᵒᵖ) Cat)
    (G : K ⥤ Q.CoGrothendieck) (H : K ⥤ P.CoGrothendieck)
    (T : D ⥤ D') [G.Full] [G.Faithful] [H.IsEquivalence] [T.Faithful]
    (e : G ⋙ Pseudofunctor.CoGrothendieck.forget Q ≅
      H ⋙ Pseudofunctor.CoGrothendieck.forget P ⋙ T)
    (U : D) [EssentiallySmall.{w} (Q.obj ⟨op (T.obj U)⟩)] :
    EssentiallySmall.{w} (P.obj ⟨op U⟩) := by
  let p := Pseudofunctor.CoGrothendieck.forget P
  let q := Pseudofunctor.CoGrothendieck.forget Q
  let L := Functor.Fiber.inducedFunctor (Pseudofunctor.CoGrothendieck.comp_const Q (T.obj U))
  have : EssentiallySmall.{w} (q.Fiber (T.obj U)) :=
    essentiallySmall_of_fully_faithful L.asEquivalence.inverse
  let a : (H.inv ⋙ G) ⋙ q ≅ p ⋙ T :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft H.inv e ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight H.asEquivalence.counitIso _ ≪≫
      Functor.leftUnitor _
  have := essentiallySmall_fiber_of_iso_over.{w} (H.inv ⋙ G) p q T a U
  exact essentiallySmall_of_fully_faithful
    (Functor.Fiber.inducedFunctor (Pseudofunctor.CoGrothendieck.comp_const P U))

set_option backward.isDefEq.respectTransparency false in
/-- The geometric translation quotient has essentially small fibres because the
associated stack is algebraic and the fixed-base fibre embeds fully faithfully. -/
theorem conormalQuotient_fiber_small {U : Scheme.{0}}
    {E H : QuasicoherentSheaf U} (d : E ⟶ H)
    (hH : Scheme.Modules.isFiniteLocallyFree U H.obj) (W : Over U) :
    let A := relativeSpecSymmetricAlgebraAddGrp U
    letI := conormalTranslationGrpObjAdapter H
    letI := conormalTranslationAction d
    EssentiallySmall.{0} ((quotientSlice (A.obj (op H)).X (A.obj (op E)).X).obj ⟨op W⟩) := by
  intro A
  letI := conormalTranslationGrpObjAdapter H
  letI := conormalTranslationAction d
  let G := (A.obj (op H)).X
  let C := (A.obj (op E)).X
  letI : IsAffineHom G.hom :=
    ((relativeSpec U).obj (op ((symmetricAlgebra U).obj H))).prop
  let F := quotientSlice G C
  have hF : ∀ T : (Over U)ᵒᵖ, IsGroupoid (F.obj ⟨T⟩) := by
    intro T
    change IsGroupoid (QuotientStackObj G C T.unop)
    infer_instance
  have hs := quotientSlice_isStack G C
  have halg : IsAlgebraicStack (StackOver.ofSlice F hF hs).X :=
    conormalTranslationQuotient_isAlgebraicStack d hH
  have hsmall : EssentiallySmall.{0}
      ((StackOver.ofSlice F hF hs).X.toSchPseudofunctor.obj ⟨op W.left⟩) :=
    (essentiallySmall_iff _).mpr
      ⟨small_isoClasses_of_isAlgebraicStack halg (op W.left), inferInstance⟩
  obtain ⟨I, ⟨hi⟩⟩ := StackOver.ofSlice_exists_fullyFaithful hF hs W
  have := hi.full
  have := hi.faithful
  exact essentiallySmall_of_fully_faithful I

end HodgeAtoms.Stack.CotangentLocal
