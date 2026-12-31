module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.CategoryTheory.Comma.Over.Basic
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeLift

public section
open CategoryTheory Opposite Bicategory
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack.CotangentLocal

theorem exists_strongTrans_of_eq {B : Type*} [Bicategory B] {F G : B ⥤ᵖ Cat.{1,2}} (h : F = G) :
    ∃ s : F ⟶ G, (∀ a, HEq (s.app a) (𝟙 (F.obj a))) ∧
      ∀ {a b : B} (f : a ⟶ b) (x : F.obj a),
        HEq ((s.naturality f).hom.toNatTrans.app x) (𝟙 ((F.map f).toFunctor.obj x)) := by
  subst h
  refine ⟨𝟙 F, fun _ => HEq.rfl, fun f x => heq_of_eq ?_⟩
  simp
  rfl

/-- Restricting to a slice in two steps agrees with restricting in one step. The
comparison is the identity on fibres and on their restriction maps. -/
theorem exists_sliceRestrictionComparison {C : Type 1} [SmallCategory C] {q q' : C} (j : q' ⟶ q)
    (P : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{1,2}) :
    ∃ s : (Over.map j).op.toPseudofunctor.comp ((Over.forget q).op.toPseudofunctor.comp P) ⟶
      (Over.forget q').op.toPseudofunctor.comp P,
    (∀ V : Over q', (s.app ⟨op V⟩).toFunctor = 𝟭 _) ∧
    ∀ {V W : Over q'} (f : V ⟶ W) (x : P.obj ⟨op W.left⟩),
      HEq ((s.naturality f.op.toLoc).hom.toNatTrans.app x)
        (𝟙 ((P.map f.left.op.toLoc).toFunctor.obj x)) := by
  obtain ⟨s, hs, hn⟩ := exists_strongTrans_of_eq
    (toPseudofunctor_comp_comp_eq (Over.map j).op (Over.forget q).op P)
  exact ⟨s, fun V => congrArg Cat.Hom.toFunctor (eq_of_heq (hs ⟨op V⟩)),
    fun f x => hn f.op.toLoc x⟩

end HodgeAtoms.Stack.CotangentLocal
