module

public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.CategoryTheory.Groupoid.Discrete
import TauCeti.AlgebraicGeometry.Stack.Basic

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- Read a test in the big flat slice as a scheme over the chart. -/
def normalSheafChartTests {B U : Scheme.{0}}
    (F : LocallyDiscrete (Over B)ᵒᵖ ⥤ᵖ Cat.{0, 1})
    (q : AsSmall.{1} F.CoGrothendieck)
    (sameScheme : (AsSmall.down.obj q).base.left = U) : Over q ⥤ Over U :=
  Over.post (AsSmall.down : AsSmall.{1} F.CoGrothendieck ⥤ F.CoGrothendieck) ⋙
    Over.post (Pseudofunctor.CoGrothendieck.forget F) ⋙
    Over.iteratedSliceForward (AsSmall.down.obj q).base ⋙
    Over.map (eqToHom sameScheme)














end HodgeAtoms.Stack
