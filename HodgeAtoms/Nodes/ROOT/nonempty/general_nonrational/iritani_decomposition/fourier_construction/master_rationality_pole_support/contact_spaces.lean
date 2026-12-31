module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.contact_chart_id
public import HodgeAtoms.Nodes.Concepts.prestable_marked_cotangent_bundle.arrow_comp

public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open MarkedCurveSections
abbrev contact_spaces (n : ℕ) :
    (markedCurveStack.{0} n).CoGrothendieck ⥤ (Scheme.{0}ᵒᵖ ⥤ Type 0) where
  obj x := (familyOf x.fiber).space.left.obj
  map {x y} f := (familyHom f.fiber).left.hom ≫
    Limits.pullback.fst (familyOf y.fiber).space.hom.hom (AlgSpace.ofScheme.map f.base).hom
  map_id := contact_chart_id
  map_comp := markedLift_arrow_comp

end HodgeAtoms.Stack
