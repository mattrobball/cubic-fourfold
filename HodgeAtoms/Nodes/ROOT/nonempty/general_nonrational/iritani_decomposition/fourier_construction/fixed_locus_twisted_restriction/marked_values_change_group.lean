module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_gromov_witten.roof_pair.change_group_total

public noncomputable section
open CategoryTheory AlgebraicGeometry Opposite
open scoped MonObj Bicategory Pseudofunctor.StrongTrans MonoidalCategory

namespace HodgeAtoms.Stack

attribute [local irreducible] stackActionQuotientSlicePresentation

/-- The change-of-group total comparison, quantified over the presentations and
base identifications, so it can be specialized at concrete presentations without
unfolding them. This is `changeGroupMap_total` restated with the group homomorphisms
identified. -/
theorem markedValuesChangeGroupEval {S : Scheme.{0}} {G : Grp (Over S)}
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (ρ : G ⟶ G) (X : FppfSliceStack S)
    (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (c : A.action ⟶
      (trivialCoherentAction (yonedaGrp.obj G) (stackActionQuotientSliceStack G X A).val).action)
    (hc : IsTorsorQuotientCoconeEvaluationId G X (stackActionQuotientSliceStack G X A) A c (𝟙 _))
    (R : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val)
    (hR : R = A.restrictGroup (yonedaGrp.map ρ))
    (δ : StackOver.Hom (stackActionQuotient G X R) (stackActionQuotient G X A))
    (hδ : HEq δ (stackActionQuotientChangeGroupMap G ρ X A c))
    (WH : (stackActionQuotient G X R).X.toSchPseudofunctor.CoGrothendieck ⥤
      StackActionQuotientTotal G R)
    (hWH : WH = sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X R).1 ⋙
      (stackActionQuotientSlicePresentation G X R).2.val.functor)
    (WG : (stackActionQuotient G X A).X.toSchPseudofunctor.CoGrothendieck ⥤
      StackActionQuotientTotal G A)
    (hWG : WG = sliceExtensionTotalComparison (stackActionQuotientSlicePresentation G X A).1 ⋙
      (stackActionQuotientSlicePresentation G X A).2.val.functor)
    (bH : ∀ x, (WH.obj x).base.base.left ⟶ x.base) (hbH : ∀ x, ∃ h, bH x = eqToHom h)
    (bG : ∀ x, (WG.obj x).base.base.left ⟶ x.base) (hbG : ∀ x, ∃ h, bG x = eqToHom h) :
    let D := Pseudofunctor.CoGrothendieck.map δ.left
    let EH := fun x => (torsorTotalSpace G).obj (WH.obj x).base
    let EG := fun x => (torsorTotalSpace G).obj (WG.obj (D.obj x)).base
    ∃ m : ∀ x, (EH x).X ⟶ (EG x).X,
      (∀ x, (m x).left ≫ (WG.obj (D.obj x)).base.fiber.π.left ≫ bG (D.obj x) =
        (WH.obj x).base.fiber.π.left ≫ bH x) ∧
      (∀ x, (ρ.hom.hom ⊗ₘ m x) ≫ (EG x).mod.smul = (EH x).mod.smul ≫ m x) ∧
      (∀ {x y} (f : x ⟶ y), ((torsorTotalSpace G).map (WH.map f).base).hom ≫ m y =
        m x ≫ ((torsorTotalSpace G).map (WG.map (D.map f)).base).hom) ∧
      (∀ x (V : Over S) (s : V ⟶ (EH x).X),
        Nonempty (coherentEquivariantMap_at G R (EH x) V s (WH.obj x).fiber ≅
          coherentEquivariantMap_at G A (EG x) V (s ≫ m x) (WG.obj (D.obj x)).fiber)) :=
  changeGroupMap_total ρ X A c hc R hR δ hδ WH hWH WG hWG bH hbH bG hbG

end HodgeAtoms.Stack
