module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_labelled_evaluation
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import HodgeAtoms.Nodes.«def».chow.scheme_action_equivariant_chow_stack
public import HodgeAtoms.Nodes.«def».stack_layer.coherent_action_restriction_public.restrictGroupHom

public noncomputable section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false in
/-- Pull the actual marking evaluation back to the specified coordinate torus.
Its target is the scheme action with the same change of labels. -/
@[blueprint "stable_map_chow_evaluation"]
def stableMapChowEvaluation (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    [IsAffineHom T.X.hom] [Flat T.X.hom] [LocallyOfFinitePresentation T.X.hom]
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    {r : ℕ} (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T) (i : Fin n) :
    (stableMapEquivariantChowStack Y T hT n β ρ).action.action ⟶
      (schemeActionEquivariantChowStack T Y.over ρ).action.action := by
  letI := private_decl% (degreeStableMapProperty_isClosed Y n β)
  let A := degreeStableMapCoherentAction Y T hT n β
  let target := stackActionQuotient_ofScheme T Y.over
  let B := target.choose_spec.choose
  let e := target.choose_spec.choose_spec.2.1
  let f : A.action ⟶ B.action := (stableMapLabelledEvaluation Y T hT n β i).choose ≫ eqToHom e.symm
  exact CoherentGroupPresheafAction.restrictGroupHom (yonedaGrp.map ρ) (A := A) (A' := B) f

end HodgeAtoms.Stack
