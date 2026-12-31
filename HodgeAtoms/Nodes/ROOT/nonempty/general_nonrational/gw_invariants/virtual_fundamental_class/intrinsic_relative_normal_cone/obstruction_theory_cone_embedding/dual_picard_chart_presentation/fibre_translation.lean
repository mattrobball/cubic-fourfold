module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.obstruction_theory_cone_embedding.dual_picard_chart_presentation.fibre_coordinates

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TauCeti.AlgebraicGeometry
open CategoryTheory.CartesianMonoidalCategory
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms.Stack

universe u

/-- A translation from x to y in the absolute quotient fibre. The underlying
torsor map runs contravariantly in the chosen trivializations. -/
def trivialQuotientFibreTranslation {U : Scheme.{u}} (G P : Over U)
    [GrpObj G] [ModObj G P] [Smooth G.hom]
    {C : Over U} (e : C ⟶ P) (T : Over U) (x y : T ⟶ C)
    (g : T ⟶ G) (hg : y ≫ e = lift g (x ≫ e) ≫ γ[G, P]) :
    let Q := quotientSlice G P
    let X := sliceExtension Q
    let ξ := SliceExtension.mk (F := Q) P.hom (trivialQuotientStackObj G P)
    let pt := (X.map e.left.op.toLoc).toFunctor.obj ξ
    (X.map x.left.op.toLoc).toFunctor.obj pt ⟶
      (X.map y.left.op.toLoc).toFunctor.obj pt := by
  intro Q X ξ pt
  exact (trivialQuotientFibreCoordinates G P e x).inv ≫
    (inclFibre (F := Q) T.left T.hom).map
      (trivialQuotientStackObjAtTranslationIso G P T g (y ≫ e) (x ≫ e) hg).inv ≫
    (trivialQuotientFibreCoordinates G P e y).hom

end HodgeAtoms.Stack
