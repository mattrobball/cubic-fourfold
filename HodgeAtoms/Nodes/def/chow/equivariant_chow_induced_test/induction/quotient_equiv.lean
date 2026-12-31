module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.slice_equiv.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_map_square
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_mixed_map_public.coherentActionUnderlyingMap.api
import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_slice_map_public.stackActionQuotientMap.api
import HodgeAtoms.Nodes.«def».chow.is_two_cartesian_swap
import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.triangle.natural
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.concreteCoconeEval
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.gw_nodal_grr.virtual_nodal_grr.section_gysin_support
import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Cat

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Transport along equalities of source and target does not change whether the components are
equivalences. -/
private theorem app_isEquivalence_of_cast {B : Type*} [Bicategory B]
    {P P' Q Q' : B ⥤ᵖ Cat.{u, u + 1}} (hP : P = P') (hQ : Q = Q') (w : P ⟶ Q)
    (h : ∀ a, ((hP ▸ hQ ▸ w : P' ⟶ Q').app a).toFunctor.IsEquivalence) (a) :
    (w.app a).toFunctor.IsEquivalence := by
  subst hP hQ
  exact h a

/-- Rebracketing a composite of three arrows along two comparisons. -/
private theorem paste_iso {B : Type*} [Bicategory B] {a b c c' d : B} (f : a ⟶ b) (g : b ⟶ c)
    (h : c ⟶ d) (f' : b ⟶ c') (g' : c' ⟶ d) (l : a ⟶ c') (n : g ≫ h ≅ f' ≫ g')
    (m : f ≫ f' ≅ l) : Nonempty ((f ≫ g) ≫ h ≅ l ≫ g') :=
  ⟨α_ f g h ≪≫ Bicategory.whiskerLeftIso f n ≪≫ (α_ f f' g').symm ≪≫
    Bicategory.whiskerRightIso m g'⟩

variable {S : Scheme.{u}}

/-- An equivariant map inducing an equivalence of quotient stacks has an equivariant inverse. -/
theorem exists_inverse_of_quotient_isFiberwiseEquiv (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X Y : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val) (p : A.action ⟶ D.action)
    (h : (stackActionQuotientMap G X Y A D p).left.IsFiberwiseEquiv) :
    ∃ s : D.action ⟶ A.action, Nonempty (s ≫ p ≅ 𝟙 _) ∧ Nonempty (p ≫ s ≅ 𝟙 _) := by
  obtain ⟨a, t, hs, -⟩ := stackActionQuotientMap_unit_isTwoCartesian G X Y A D p
  have hu := isFiberwiseEquiv_top_of_isTwoCartesian_of_bottom (isTwoCartesian_swap hs) h
  rw [coherentActionUnderlyingMap_eq] at hu
  have h1 := app_isEquivalence_of_ofSliceMap _ _ _ _ _ hu
  have h2 : ∀ x, (p.app x).toFunctor.IsEquivalence := by
    intro x
    exact app_isEquivalence_of_cast A.restrict D.restrict
      ((yonedaGrp.obj G).singleObjSection.toFunctor.toPseudofunctor.whiskerLeft p)
      (fun b => h1 b.as.unop) ⟨x.as.base⟩
  let d := p.equivalenceOfIsEquivalence
  exact ⟨d.inv, ⟨d.counit⟩, ⟨d.unit.symm⟩⟩

/-- Two equivariant maps `i'`, `i` to `G`-stacks `X`, `Y`, both inducing equivalences
from `[E/H]` to the quotient by `G`, are related only by equivalences `X ⟶ Y`. -/
theorem exists_inverse_of_induced {G H : Grp (Over S)}
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (ρ : H ⟶ G) (E X Y : FppfSliceStack S)
    (B : CoherentGroupPresheafAction (yonedaGrp.obj H) E.val)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (D : CoherentGroupPresheafAction (yonedaGrp.obj G) Y.val)
    (i' : B.action ⟶ (A.restrictGroup (yonedaGrp.map ρ)).action)
    (i : B.action ⟶ (D.restrictGroup (yonedaGrp.map ρ)).action) (p : A.action ⟶ D.action)
    (e : Nonempty (i' ≫ CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ)
      (A := A) (A' := D) p ≅ i))
    (hi' : ∀ c, IsTorsorQuotientCoconeEvaluationId G X (stackActionQuotientSliceStack G X A) A c
      (𝟙 _) → StackInGroupoids.Hom.IsFiberwiseEquiv
        ((stackActionQuotientMap H E X B (A.restrictGroup (yonedaGrp.map ρ)) i').left.vcomp
          (stackActionQuotientChangeGroupMap G ρ X A c).left))
    (hi : ∀ c, IsTorsorQuotientCoconeEvaluationId G Y (stackActionQuotientSliceStack G Y D) D c
      (𝟙 _) → StackInGroupoids.Hom.IsFiberwiseEquiv
        ((stackActionQuotientMap H E Y B (D.restrictGroup (yonedaGrp.map ρ)) i).left.vcomp
          (stackActionQuotientChangeGroupMap G ρ Y D c).left)) :
    ∃ s : D.action ⟶ A.action, Nonempty (s ≫ p ≅ 𝟙 _) ∧ Nonempty (p ≫ s ≅ 𝟙 _) := by
  apply exists_inverse_of_quotient_isFiberwiseEquiv G X Y A D p
  obtain ⟨c, hc⟩ := exists_identityEvaluationCocone_concrete G X A
  obtain ⟨d, hd⟩ := exists_identityEvaluationCocone_concrete G Y D
  obtain ⟨n⟩ := changeGroupMap_evaluation_naturality ρ X Y A D p c d hc hd
  obtain ⟨m⟩ := stackActionQuotientMap_comp H E X Y B (A.restrictGroup (yonedaGrp.map ρ))
    (D.restrictGroup (yonedaGrp.map ρ)) i'
    (CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A) (A' := D) p)
  obtain ⟨e⟩ := e
  obtain ⟨m'⟩ := stackActionQuotientMap_congr H E Y B (D.restrictGroup (yonedaGrp.map ρ)) _ _ e
  refine StackInGroupoids.Hom.IsFiberwiseEquiv.of_comp_left (hi' c hc) ?_
  obtain ⟨t⟩ := paste_iso (B := LocallyDiscrete Scheme.{u}ᵒᵖ ⥤ᵖ Cat.{u, u + 1}) _ _ _ _ _ _ n
    (m ≪≫ m')
  exact isFiberwiseEquiv_of_iso t (hi d hd)

end HodgeAtoms.Stack
