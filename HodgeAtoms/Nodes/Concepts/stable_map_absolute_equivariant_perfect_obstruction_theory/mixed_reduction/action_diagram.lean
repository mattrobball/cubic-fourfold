module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.action_section_functor
import StacksFrontier.CategoryTheory.Bicategory.CoGrothendieckInverseImage

public section

open CategoryTheory Opposite
open scoped Bicategory

universe r w z v u

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

/-- A natural comparison of action sections over a prescribed base isomorphism
lifts uniquely componentwise to a comparison of the original diagrams. -/
theorem mixedActionDiagramIso {C : Type u} [Category.{v} C] {G : Cᵒᵖ ⥤ GrpCat.{r}}
    {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{w,z}} {D : Type*} [Category* D]
    (A : CoherentGroupPresheafAction G F)
    (hF : ∀ U : Cᵒᵖ, IsGroupoid (F.obj ⟨U⟩))
    (T U : D ⥤ F.CoGrothendieck)
    (g : T ⋙ Pseudofunctor.CoGrothendieck.forget F ≅ U ⋙ Pseudofunctor.CoGrothendieck.forget F) :
    let J := actionSectionFunctor A hF
    ∀ (k : ∀ x, J.obj (op (U.obj x)) ⟶ J.obj (op (T.obj x))),
      (∀ x, (k x).base ≫ eqToHom (Functor.congr_obj (actionSectionFunctor_forget A hF) (op (T.obj x))) =
        eqToHom (Functor.congr_obj (actionSectionFunctor_forget A hF) (op (U.obj x))) ≫
          G.singleObjSection.toFunctor.map (g.hom.app x).op) →
      (∀ {x y} (f : x ⟶ y), k y ≫ J.map (T.map f).op = J.map (U.map f).op ≫ k x) →
      ∃ j : T ≅ U, ∀ x, (j.hom.app x).base = g.hom.app x := by
  intro J k hk hn
  choose m hm using fun x => (actionSectionFunctor_existsUnique_map A hF
    (z := T.obj x) (z' := U.obj x) (g.hom.app x) (k x) (hk x)).exists
  have ext {a b : F.CoGrothendieck} (l r : a ⟶ b) (hb : l.base = r.base)
      (he : J.map l.op = J.map r.op) : l = r := by
    have hu : (J.map l.op).base ≫ eqToHom (Functor.congr_obj (actionSectionFunctor_forget A hF) (op a)) =
        eqToHom (Functor.congr_obj (actionSectionFunctor_forget A hF) (op b)) ≫
          G.singleObjSection.toFunctor.map l.base.op := by
      have h := Functor.congr_hom (actionSectionFunctor_forget A hF) l.op
      exact (congrArg (· ≫ _) h).trans (by simp; rfl)
    exact (actionSectionFunctor_existsUnique_map A hF l.base (J.map l.op) hu).unique
      ⟨rfl, rfl⟩ ⟨hb.symm, he.symm⟩
  have hi (x) : IsIso (m x) := by
    have := hF (op (T.obj x).base)
    apply Stacks.CategoryTheory.Pseudofunctor.CoGrothendieck.isIso_of_isIso_base_of_isIso_fiber
    · rw [(hm x).1]
      infer_instance
    · infer_instance
  refine ⟨NatIso.ofComponents (fun x => asIso (m x)) ?_, fun x => (hm x).1⟩
  intro x y f
  change T.map f ≫ m y = m x ≫ U.map f
  apply ext
  · change (T.map f).base ≫ (m y).base = (m x).base ≫ (U.map f).base
    rw [(hm y).1, (hm x).1]
    exact g.hom.naturality f
  · rw [op_comp, op_comp, J.map_comp, J.map_comp, (hm y).2, (hm x).2]
    exact hn f
end HodgeAtoms
