module
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.unit_chart.api
public section
open AlgebraicGeometry CategoryTheory Opposite HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans
namespace HodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

universe v

/-- Transport a three-arrow factorization between equal category structures. -/
theorem markedStructTriple {C : Type*} (p q : CategoryStruct.{v} C) (hp : p = q)
    {x y z t : C}
    (a : @Quiver.Hom C p.toQuiver x y) (b : @Quiver.Hom C p.toQuiver y z)
    (c : @Quiver.Hom C p.toQuiver z t) (d : @Quiver.Hom C p.toQuiver x t)
    (a' : @Quiver.Hom C q.toQuiver x y) (b' : @Quiver.Hom C q.toQuiver y z)
    (c' : @Quiver.Hom C q.toQuiver z t) (d' : @Quiver.Hom C q.toQuiver x t)
    (ha : HEq a a') (hb : HEq b b') (hc : HEq c c') (hd : HEq d d')
    (w : @CategoryStruct.comp C p x y t a (@CategoryStruct.comp C p y z t b c) = d) :
    @CategoryStruct.comp C q x y t a' (@CategoryStruct.comp C q y z t b' c') = d' := by
  subst q
  rwa [← eq_of_heq ha, ← eq_of_heq hb, ← eq_of_heq hc, ← eq_of_heq hd]

/-- Quotient-chart naturality with composition taken from the total category instance. -/
theorem markedQuotientChartLaw {S : Scheme.{0}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (X : FppfSliceStack S) (A : CoherentGroupPresheafAction (yonedaGrp.obj G) X.val) :
    ∀ Φ : A.action.Grothendieckᵒᵖ ⥤ StackActionQuotientTotal G A,
    ∀ b : ∀ (y : StackActionQuotientTotal G A)
        (k : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)),
        Φ.obj (op (y.fiber.val.obj k)) ⟶ y,
  (∀ {y y' : StackActionQuotientTotal G A} (m : y ⟶ y')
        (k : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)),
        Φ.map (totalFiberApp G m k).op ≫ b y k ≫ m =
          b y' ((schemeActionLabelsMap G ((torsorTotalSpace G).map m.base)).obj k))  →
  (∀ {y y' : StackActionQuotientTotal G A} (m : y ⟶ y')
        (k : SchemeActionLabels G ((torsorTotalSpace G).obj y.base)),
        @CategoryStruct.comp _ (Category.toCategoryStruct (obj := StackActionQuotientTotal G A)) _ _ _ (Φ.map (totalFiberApp G m k).op) (@CategoryStruct.comp _ (Category.toCategoryStruct (obj := StackActionQuotientTotal G A)) _ _ _ (b y k) m) =
          b y' ((schemeActionLabelsMap G ((torsorTotalSpace G).map m.base)).obj k))  := by
  intro Φ b H y y' m k
  exact markedStructTriple (C := StackActionQuotientTotal G A)
    Pseudofunctor.CoGrothendieck.categoryStruct (Category.toCategoryStruct (obj := StackActionQuotientTotal G A)) rfl
    (Φ.map (totalFiberApp G m k).op) (b y k) m (b y' ((schemeActionLabelsMap G ((torsorTotalSpace G).map m.base)).obj k))
    (Φ.map (totalFiberApp G m k).op) (b y k) m (b y' ((schemeActionLabelsMap G ((torsorTotalSpace G).map m.base)).obj k))
    (HEq.refl _) (HEq.refl _) (HEq.refl _) (HEq.refl _) (H m k)
end HodgeAtoms
