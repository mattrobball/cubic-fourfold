module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.normal_cone.closed_substack_inverse_image
public import HodgeAtoms.Nodes.«def».stack_layer.users.concepts.presentation_compatible_closed_subcone_stack
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.intrinsic_cone_descent.closed_substack_etale_descent.cone_and_action_structures.pointed_contracting_a1_action_pullback

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Cell(" A ", " B "; " f ", " g ")" =>
  @Iso _ (Pseudofunctor.StrongTrans.homCategory
    (F := StackInGroupoids.toSchPseudofunctor A) (G := StackInGroupoids.toSchPseudofunctor B)) f g

/-- For Deligne–Mumford bases X and M and a map g : X → M with specified
isomorphism over S, transport the cone over X to the one over M. The inputs
include a stack Z and specified maps q : Z → W and π : Z → X. The chart
predicate is tested on q followed by the resulting equivalence W ≌ E, with an
isomorphism over M from this map followed by E → M to π followed by g. The same
ambient identification occurs in the pullback of the subcone, the action, and
the chart. -/
@[blueprint "graded_cone_chart_identification"]
def HasGradedConeChartIdentification {S : Scheme.{u}} {X M : StackOver S}
    {W Ecal Z : StackInGroupoids.{u}}
    (g : StackInGroupoids.Hom X.X M.X)
    (overBase : (g ≫ M.toBase : X.X.toSchPseudofunctor ⟶
      (schemeStack S).toSchPseudofunctor) ≅ X.toBase)
    (C : PresentationCompatibleClosedSubconeStack X W)
    (image : PresentationCompatibleClosedSubconeStack M Ecal)
    (π : StackInGroupoids.Hom Z X.X)
    (q : StackInGroupoids.Hom Z W)
    (chart : (t : StackInGroupoids.Hom Z Ecal) →
      Cell(Z, M.X; t.vcomp image.p, π.vcomp g) → Prop) : Prop :=
  ∃ (w : Bicategory.Equivalence W.toSchPseudofunctor Ecal.toSchPseudofunctor)
    (graded : @Cones.EquivariantMorphism S X.X W (twoFibreProductStack image.p g) C.p
      (TauCeti.Stack.twoFiberProduct.snd.{u + 1, u} image.p g) X.toBase C.contractionAction
      (image.contractionAction.pullback g X.toBase overBase))
    (hOver : Cell(Z, M.X; (q.vcomp w.hom).vcomp image.p, π.vcomp g)),
    ClosedSubstack.inverseImage (X := W) (Y := Ecal) image.subcone w.hom = C.subcone ∧
    Nonempty Cell(W, Ecal; graded.φ.vcomp (TauCeti.Stack.twoFiberProduct.fst.{u + 1, u} image.p g), w.hom) ∧
    chart (q.vcomp w.hom) hOver

end HodgeAtoms.Stack
