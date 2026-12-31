module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeLift
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeLift
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.unitCartesianReverse
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdHelpers
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section
open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
set_option backward.isDefEq.respectTransparency false

/-- A vertical comparison on reversed charts recovers a comparison over
the base on the actual total-category functors. -/
theorem markedChart_vertical {C D : Type*} [Category* C] [Category* D]
    {Z W : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{u,u+1}}
    (hZ : ∀ c, IsGroupoid (Z.obj ⟨c⟩)) (hW : ∀ c, IsGroupoid (W.obj ⟨c⟩))
    (T : Dᵒᵖ ⥤ Z.CoGrothendieck) (J : Dᵒᵖ ⥤ W.CoGrothendieck)
    (e : Z ⟶ W)
    (F : D ⥤ Z.Grothendieck) (H : D ⥤ W.Grothendieck)
    (hT : T.rightOp ⋙ coGrothendieckReverseFunctor Z hZ = F)
    (hJ : J.rightOp ⋙ coGrothendieckReverseFunctor W hW = H)
    (i : F ⋙ Pseudofunctor.Grothendieck.map e ≅ H)
    (hi : ∀ x, ∃ h, (i.hom.app x).base = eqToHom h) :
    ∃ j : J ≅ T ⋙ Pseudofunctor.CoGrothendieck.map e,
      ∀ x, ∃ h, (j.hom.app x).base = eqToHom h := by
  subst F H
  let U := T ⋙ Pseudofunctor.CoGrothendieck.map e
  have rev {x y : Z.CoGrothendieck} (f : x ⟶ y) :
      coGrothRev hW ((Pseudofunctor.CoGrothendieck.map e).map f) =
        (Pseudofunctor.Grothendieck.map e).map (coGrothRev hZ f) := by
    refine grothHom_ext rfl ?_
    dsimp only [coGrothRev]
    simp only [Pseudofunctor.CoGrothendieck.map_map_fiber,
      Pseudofunctor.Grothendieck.map_map_fiber]
    refine heq_of_eq ?_
    rw [groupoidInv_comp, groupoidInv_catHom,
      ← groupoidInv_map (hZ (op x.base)) (hW (op x.base)) ((e.app ⟨op x.base⟩).toFunctor)]
  let m (x : Dᵒᵖ) : J.obj x ⟶ U.obj x := coGrothOfRev hW (i.hom.app x.unop)
  have hm (x) : (coGrothRev hW (m x)) = i.hom.app x.unop := coGrothRev_ofRev hW _
  have hb (x) : ∃ h, (m x).base = eqToHom h := by
    obtain ⟨p, hp⟩ := hi x.unop
    change ∃ h, (i.hom.app x.unop).base.unop = eqToHom h
    rw [hp, eqToHom_unop]
    exact ⟨_, rfl⟩
  have hw : ∀ c, IsGroupoid (W.obj c) := fun c => hW c.as
  have hm' (x) : IsIso (m x) := by
    have : IsIso ((Pseudofunctor.CoGrothendieck.forget W).map (m x)) := by
      obtain ⟨_, hh⟩ := hb x
      change IsIso (m x).base
      rw [hh]
      infer_instance
    exact Functor.IsStronglyCartesian.isIso_of_base_isIso
      (Pseudofunctor.CoGrothendieck.forget W) ((Pseudofunctor.CoGrothendieck.forget W).map (m x)) (m x)
  refine ⟨NatIso.ofComponents (fun x => asIso (m x)) ?_, hb⟩
  intro x y f
  apply coGrothRev_injective hW
  change coGrothRev hW (J.map f ≫ m y) =
    coGrothRev hW (m x ≫ (Pseudofunctor.CoGrothendieck.map e).map (T.map f))
  rw [coGrothRev_comp, coGrothRev_comp, hm, hm, rev]
  exact (i.hom.naturality f.unop).symm

end HodgeAtoms.Stack
