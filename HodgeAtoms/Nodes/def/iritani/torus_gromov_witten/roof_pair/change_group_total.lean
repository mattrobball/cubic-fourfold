module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_change_group
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit
public import HodgeAtoms.Nodes.Concepts.action_quotient_underlying_test_marking
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdDefs

import HodgeAtoms.Nodes.«def».chow.equivariant_chow_induced_test.induction.change_group.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_extension
public import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.marked_underlying
public section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry MonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local irreducible] stackActionQuotientSlicePresentation
set_option cleanup.letToHave false

/-- The change-of-group comparison on presentations transported along the specified equalities. -/
theorem changeGroupMap_presentations {S : Scheme.{0}} {G H : Grp (Over S)}
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (ρ : H ⟶ G) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶
      (trivialCoherentAction (yonedaGrp.obj G) (stackActionQuotientSliceStack G X A).val).action)
    (_hc : IsTorsorQuotientCoconeEvaluationId G X (stackActionQuotientSliceStack G X A) A c (𝟙 _))
    (R : CoherentGroupPresheafAction (yonedaGrp.obj H) X.val)
    (_hR : R = A.restrictGroup (yonedaGrp.map ρ))
    (δ : StackOver.Hom (stackActionQuotient H X R) (stackActionQuotient G X A))
    (_hδ : HEq δ (stackActionQuotientChangeGroupMap G ρ X A c))
    (WH : (stackActionQuotient H X R).X.toSchPseudofunctor.CoGrothendieck ⥤ StackActionQuotientTotal H R)
    (_hWH : WH = sliceExtensionTotalComparison (stackActionQuotientSlicePresentation H X R).1 ⋙
      (stackActionQuotientSlicePresentation H X R).2.val.functor)
    (WG : (stackActionQuotient G X A).X.toSchPseudofunctor.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (_hWG : WG = sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X A).1 ⋙
      (stackActionQuotientSlicePresentation G X A).2.val.functor) :
    HasTorsorComparison ρ (X := X) R A WH (Pseudofunctor.CoGrothendieck.map δ.left ⋙ WG) := by
  subst R
  have e := (eq_of_heq _hδ).trans (stackActionQuotientChangeGroupMap_eq G ρ X A c)
  rw [e, _hWH, _hWG]
  exact torsorComparison_extension ρ X (A.restrictGroup (yonedaGrp.map ρ)) A
    (stackActionQuotientSliceStack H X (A.restrictGroup (yonedaGrp.map ρ)))
    (stackActionQuotientSliceStack G X A)
    (torsorQuotientCoconeDescentMap ρ X (stackActionQuotientSliceStack G X A) A c)
    (stackActionQuotientSlicePresentation H X (A.restrictGroup (yonedaGrp.map ρ))).2.val.functor
    (stackActionQuotientSlicePresentation G X A).2.val.functor
    (stackActionQuotientSlicePresentation G X A).2.property (changeGroupMap_slice ρ X A c _hc)

/-- Express the comparison under a composite of two functors before specializing
either presenting category. -/
theorem torsorComparison_marked_comp {S : Scheme.{0}} {G H : Grp (Over S)}
    (ρ : H ⟶ G) (X : FppfSliceStack S)
    (R : CoherentGroupPresheafAction (yonedaGrp.obj H) X.val)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (M N : StackOver S) (δ : StackOver.Hom M N)
    (WH : M.X.toSchPseudofunctor.CoGrothendieck ⥤ StackActionQuotientTotal H R)
    (WG : N.X.toSchPseudofunctor.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (h : HasTorsorComparison ρ (X := X) R A WH (Pseudofunctor.CoGrothendieck.map δ.left ⋙ WG))
    (bH : ∀ x, (WH.obj x).base.base.left ⟶ x.base) (hbH : ∀ x, ∃ h, bH x = eqToHom h)
    (bG : ∀ x, (WG.obj x).base.base.left ⟶ x.base) (hbG : ∀ x, ∃ h, bG x = eqToHom h) :
    let D := Pseudofunctor.CoGrothendieck.map δ.left
    let EH := fun x => (torsorTotalSpace H).obj (WH.obj x).base
    let EG := fun x => (torsorTotalSpace G).obj (WG.obj (D.obj x)).base
    ∃ m : ∀ x, (EH x).X ⟶ (EG x).X,
      (∀ x, (m x).left ≫ (WG.obj (D.obj x)).base.fiber.π.left ≫ bG (D.obj x) =
        (WH.obj x).base.fiber.π.left ≫ bH x) ∧
      (∀ x, (ρ.hom.hom ⊗ₘ m x) ≫ (EG x).mod.smul = (EH x).mod.smul ≫ m x) ∧
      (∀ {x y} (f : x ⟶ y), ((torsorTotalSpace H).map (WH.map f).base).hom ≫ m y =
        m x ≫ ((torsorTotalSpace G).map (WG.map (D.map f)).base).hom) ∧
      (∀ x (V : Over S) (s : V ⟶ (EH x).X),
        Nonempty (coherentEquivariantMap_at H R (EH x) V s (WH.obj x).fiber ≅
          coherentEquivariantMap_at G A (EG x) V (s ≫ m x) (WG.obj (D.obj x)).fiber)) := by
  intro D
  exact torsorComparison_marked ρ X R A WH (D ⋙ WG) h (fun x => x.base)
    bH hbH (fun x => bG (D.obj x)) (fun x => hbG (D.obj x))

/-- The total description of the change of group for an action that is only equal to the
restricted action, and a map equal to the change-of-group map after that identification. The
functors to torsors and the identifications of tests are variables fixed by equations. -/
theorem changeGroupMap_total {S : Scheme.{0}} {G H : Grp (Over S)}
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    [IsAffineHom H.X.hom] [Flat H.X.hom] [LocallyOfFinitePresentation H.X.hom]
    (ρ : H ⟶ G) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶
      (trivialCoherentAction (yonedaGrp.obj G) (stackActionQuotientSliceStack G X A).val).action)
    (_hc : IsTorsorQuotientCoconeEvaluationId G X (stackActionQuotientSliceStack G X A) A c (𝟙 _))
    (R : CoherentGroupPresheafAction (yonedaGrp.obj H) X.val)
    (_hR : R = A.restrictGroup (yonedaGrp.map ρ))
    (δ : StackOver.Hom (stackActionQuotient H X R) (stackActionQuotient G X A))
    (_hδ : HEq δ (stackActionQuotientChangeGroupMap G ρ X A c))
    (WH : (stackActionQuotient H X R).X.toSchPseudofunctor.CoGrothendieck ⥤ StackActionQuotientTotal H R)
    (_hWH : WH = sliceExtensionTotalComparison (stackActionQuotientSlicePresentation H X R).1 ⋙
      (stackActionQuotientSlicePresentation H X R).2.val.functor)
    (WG : (stackActionQuotient G X A).X.toSchPseudofunctor.CoGrothendieck ⥤ StackActionQuotientTotal G A)
    (_hWG : WG = sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X A).1 ⋙
      (stackActionQuotientSlicePresentation G X A).2.val.functor)
    (bH : ∀ x, (WH.obj x).base.base.left ⟶ x.base) (_hbH : ∀ x, ∃ h, bH x = eqToHom h)
    (bG : ∀ x, (WG.obj x).base.base.left ⟶ x.base) (_hbG : ∀ x, ∃ h, bG x = eqToHom h) :
    let D := Pseudofunctor.CoGrothendieck.map δ.left
    let EH := fun x => (torsorTotalSpace H).obj (WH.obj x).base
    let EG := fun x => (torsorTotalSpace G).obj (WG.obj (D.obj x)).base
    ∃ m : ∀ x, (EH x).X ⟶ (EG x).X,
      (∀ x, (m x).left ≫ (WG.obj (D.obj x)).base.fiber.π.left ≫ bG (D.obj x) =
        (WH.obj x).base.fiber.π.left ≫ bH x) ∧
      (∀ x, (ρ.hom.hom ⊗ₘ m x) ≫ (EG x).mod.smul = (EH x).mod.smul ≫ m x) ∧
      (∀ {x y} (f : x ⟶ y), ((torsorTotalSpace H).map (WH.map f).base).hom ≫ m y =
        m x ≫ ((torsorTotalSpace G).map (WG.map (D.map f)).base).hom) ∧
      (∀ x (V : Over S) (s : V ⟶ (EH x).X),
        Nonempty (coherentEquivariantMap_at H R (EH x) V s (WH.obj x).fiber ≅
          coherentEquivariantMap_at G A (EG x) V (s ≫ m x) (WG.obj (D.obj x)).fiber)) := by
  exact torsorComparison_marked_comp ρ X R A (stackActionQuotient H X R) (stackActionQuotient G X A) δ WH WG
    (changeGroupMap_presentations ρ X A c _hc R _hR δ _hδ WH _hWH WG _hWG)
    bH _hbH bG _hbG

end HodgeAtoms.Stack
