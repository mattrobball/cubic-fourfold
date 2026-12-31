module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.graded_cone_chart_identification
import all HodgeAtoms.Nodes.Concepts.graded_cone_chart_identification

/-!
# Introducing the graded chart identification

The graded chart identification follows from its witnesses.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- An equivalence of the total stacks, a graded lift of it to the base change of the action,
the equality of the inverse image with the given subcone, and a chart for the composite with
the equivalence give the graded chart identification. -/
theorem hasGradedConeChartIdentification_of_data {S : Scheme.{u}} {X M : StackOver S}
    {W Ecal Z : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X.X M.X)
    (overBase : (g ≫ M.toBase : X.X.toSchPseudofunctor ⟶
      (schemeStack S).toSchPseudofunctor) ≅ X.toBase)
    (C : PresentationCompatibleClosedSubconeStack X W)
    (image : PresentationCompatibleClosedSubconeStack M Ecal)
    (π : StackInGroupoids.Hom Z X.X) (q : StackInGroupoids.Hom Z W)
    (chart : (t : StackInGroupoids.Hom Z Ecal) →
      (@Iso _ (Pseudofunctor.StrongTrans.homCategory (F := Z.toSchPseudofunctor)
        (G := M.X.toSchPseudofunctor)) (t.vcomp image.p) (π.vcomp g)) → Prop)
    (w : Bicategory.Equivalence W.toSchPseudofunctor Ecal.toSchPseudofunctor)
    (graded : @Cones.EquivariantMorphism S X.X W (twoFibreProductStack image.p g) C.p
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} image.p g) X.toBase C.contractionAction
      (image.contractionAction.pullback g X.toBase overBase))
    (hinv : ClosedSubstack.inverseImage (X := W) (Y := Ecal) image.subcone w.hom = C.subcone)
    (hfst : Nonempty
      (graded.φ ≫ TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} image.p g ≅ w.hom))
    (hchart : ∃ hOver, chart (q.vcomp w.hom) hOver) :
    HasGradedConeChartIdentification g overBase C image π q chart := by
  obtain ⟨hOver, hchart⟩ := hchart
  exact ⟨w, graded, hOver, hinv, hfst, hchart⟩

end HodgeAtoms.Stack
