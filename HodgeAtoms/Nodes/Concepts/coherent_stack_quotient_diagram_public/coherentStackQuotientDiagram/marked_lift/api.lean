module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeLift
import all HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeLift
public import HodgeAtoms.Nodes.«def».stack_layer.grothendieck_precomp

public section
open CategoryTheory Opposite
open scoped Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u

/-- The transported cocone has the original chart, over the identity on bases. -/
theorem coconeLift_markedChart {C D E : Type*} [Category C] [Category D] [Category E]
    (proj : E ⥤ D)
    (P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat.{u, u + 1})
    (hP : ∀ U : Dᵒᵖ, IsGroupoid (P.obj ⟨U⟩))
    (L : P.CoGrothendieck ⥤ E)
    (pF : C ⥤ Dᵒᵖ)
    (Q : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1})
    (hQ : ∀ c : C, IsGroupoid (Q.obj ⟨c⟩))
    (Φ : Q.Grothendieckᵒᵖ ⥤ E)
    (q' : (unopUnop C).toPseudofunctor.comp Q ⟶
      (pF.op ⋙ unopUnop D).op.toPseudofunctor.comp P)
    (θ : (Pseudofunctor.CoGrothendieck.map q' ⋙
      coGrothendieckPrecomp (pF.op ⋙ unopUnop D) P) ⋙ L ≅ actionCoGrothendieckReversal Q hQ ⋙ Φ)
    (hθ : ∀ x, ∃ h, proj.map (θ.hom.app x) = eqToHom h) :
    ∃ (J : Q.Grothendieckᵒᵖ ⥤ P.CoGrothendieck) (i : J ⋙ L ≅ Φ),
      J.rightOp ⋙ coGrothendieckReverseFunctor P hP =
        Pseudofunctor.Grothendieck.map (transportOpOpStrongTrans pF Q P q') ⋙
          grothendieckPrecomp pF P ∧
      ∀ x, ∃ h, proj.map (i.hom.app x) = eqToHom h := by
  let V := actionGrothendieckToCoGrothendieck Q hQ
  let R := actionCoGrothendieckReversal Q hQ
  let J := V ⋙ Pseudofunctor.CoGrothendieck.map q' ⋙
    coGrothendieckPrecomp (pF.op ⋙ unopUnop D) P
  have vr : V ⋙ R = 𝟭 _ := actionGrothendieckToCoGrothendieck_comp_reversal Q hQ
  let i : J ⋙ L ≅ Φ := NatIso.ofComponents (fun x => θ.app (V.obj x)) (by
    intro x y f
    have hf : R.map (V.map f) = f := eq_of_heq
      (show HEq ((V ⋙ R).map f) ((𝟭 _).map f) by rw [vr])
    have n := θ.hom.naturality (V.map f)
    change _ = _ ≫ Φ.map (R.map (V.map f)) at n
    rw [hf] at n
    exact n)
  refine ⟨J, i, ?_, fun x => hθ (V.obj x)⟩
  refine CategoryTheory.Functor.ext (coGrothendieckReverse_precomp_obj pF Q P hQ hP q') ?_
  intro x y f
  exact (conj_eqToHom_iff_heq _ _ _ (coGrothendieckReverse_precomp_obj pF Q P hQ hP q' y)).mpr (coGrothendieckReverse_precomp_map pF Q P hQ hP q' f)

end HodgeAtoms.Stack
