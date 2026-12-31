module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.graded_cone_chart_identification
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
import all HodgeAtoms.Nodes.Concepts.graded_cone_chart_identification

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TensorProduct Bicategory Order
open Opposite TauCeti.AlgebraicGeometry.Spaces
open scoped Pseudofunctor.StrongTrans Classical Bicategory

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " f ", " g ")" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor A) (G := StackInGroupoids.toSchPseudofunctor B)) f g

/-- Eliminator for the graded cone chart identification: from a realized cone over a
slice model of `X`, extract the equivalence between the ambient of the marked cone and
the dual Picard ambient model, the first-projection compatibility of the marked quotient
chart, the invariance of the subcone and the trivial-torsor chart condition. -/
theorem HasGradedConeChartIdentification.unpack {S : Scheme.{u}} {X M : StackOver S}
    {W Ecal Z : StackInGroupoids.{u}} {g : StackInGroupoids.Hom X.X M.X}
    {overBase : (g ≫ M.toBase : X.X.toSchPseudofunctor ⟶
      (schemeStack S).toSchPseudofunctor) ≅ X.toBase}
    {C : PresentationCompatibleClosedSubconeStack X W}
    {image : PresentationCompatibleClosedSubconeStack M Ecal}
    {π : StackInGroupoids.Hom Z X.X} {q : StackInGroupoids.Hom Z W}
    {chart : (t : StackInGroupoids.Hom Z Ecal) →
      Cell(Z, M.X; t.vcomp image.p, π.vcomp g) → Prop}
    (h : HasGradedConeChartIdentification g overBase C image π q chart) :
    ∃ (w : Bicategory.Equivalence W.toSchPseudofunctor Ecal.toSchPseudofunctor)
      (graded : @Cones.EquivariantMorphism S X.X W (twoFibreProductStack image.p g) C.p
        (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} image.p g) X.toBase C.contractionAction
        (image.contractionAction.pullback g X.toBase overBase))
      (hOver : Cell(Z, M.X; (q.vcomp w.hom).vcomp image.p, π.vcomp g)),
      ClosedSubstack.inverseImage image.subcone w.hom = C.subcone ∧
        Nonempty Cell(W, Ecal; graded.φ.vcomp
          (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} image.p g), w.hom) ∧
        chart (q.vcomp w.hom) hOver := by
  obtain ⟨w, graded, hOver, hInv, hCell, hChart⟩ := h
  exact ⟨w, graded, hOver, hInv, hCell, hChart⟩

/-- The graded chart identification produces an equivalence of the ambient stacks
`W ≌ Ecal` that pulls the subcone of `image` back to the subcone of `C` and is
compatible with the projections to `M.X` composed with `M.toBase` (respectively
`X.X` composed with `X.toBase`). -/
theorem gradedChart_over {S : Scheme.{0}} {X M : StackOver S} {W Ecal Z :
    StackInGroupoids.{0}}
    (g : StackInGroupoids.Hom X.X M.X)
    (overBase : (g ≫ M.toBase : X.X.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ X.toBase)
    (C : PresentationCompatibleClosedSubconeStack X W)
    (image : PresentationCompatibleClosedSubconeStack M Ecal)
    (π : StackInGroupoids.Hom Z X.X) (q : StackInGroupoids.Hom Z W) (chart)
    (h : HasGradedConeChartIdentification g overBase C image π q chart) :
    ∃ w : Bicategory.Equivalence W.toSchPseudofunctor Ecal.toSchPseudofunctor,
      ClosedSubstack.inverseImage (X := W) (Y := Ecal) image.subcone w.hom = C.subcone ∧
      Nonempty (w.hom ≫ (image.p ≫ M.toBase) ≅ C.p ≫ X.toBase) := by
  obtain ⟨w, graded, -, hinv, ⟨i⟩, -⟩ := h
  refine ⟨w, hinv, ⟨?_⟩⟩
  have i' : graded.φ ≫ TauCeti.Stack.twoFiberProduct.fst.{1, 0} image.p g ≅ w.hom := i
  exact Bicategory.whiskerRightIso i'.symm _ ≪≫ (α_ _ _ _) ≪≫
    Bicategory.whiskerLeftIso graded.φ ((α_ _ _ _).symm ≪≫
      Bicategory.whiskerRightIso (TauCeti.Stack.twoFiberProduct.iso image.p g) M.toBase ≪≫
      α_ _ _ _ ≪≫ Bicategory.whiskerLeftIso _ overBase) ≪≫
    (α_ _ _ _).symm ≪≫ Bicategory.whiskerRightIso graded.overX X.toBase

end HodgeAtoms.Stack

