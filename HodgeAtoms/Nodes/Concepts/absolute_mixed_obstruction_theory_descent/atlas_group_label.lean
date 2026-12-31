module
public import HodgeAtoms.Nodes.Concepts.absolute_mixed_obstruction_theory_descent.marked_atlas
public import HodgeAtoms.Nodes.Concepts.good_pair_atlas_route_equality
public import HodgeAtoms.Nodes.«def».stack_layer.stack_action_quotient_unit_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.master_rationality_pole_support.character_line_trivial_action
public import HodgeAtoms.Nodes.def.chow.refined_gysin_flat_helpers.lift_with_cells
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

set_option backward.isDefEq.respectTransparency false

set_option cleanup.letToHave false
section
open Opposite HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open Pseudofunctor.CoGrothendieck (map)
attribute [local irreducible] stackActionQuotientSlicePresentation sliceExtension
  sliceExtensionTotalComparison stackActionQuotientForget
/-- On every test the comparison from the translated object to the original
one has the prescribed right translation as its underlying torsor map. -/
def AtlasGroupLabel {S : Scheme.{0}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (M : StackOver S) (act : DmStackGroupAction (G := G.X) M.X M.toBase)
    {Q : StackInGroupoids.{0}} (A : StackInGroupoids.Hom M.X Q) :
    let F := quotientSlice G.X (Over.mk (𝟙 S))
    let J := sliceExtensionTotalComparison F
    let L := trivialTorsorFunctor G
    let proj := groupSchemeActionProjectionPseudofunctor G.X M
    ∀ (q : Q.toSchPseudofunctor ⟶ sliceExtension F)
      (n : (schemeStack S).toSchPseudofunctor ⟶ sliceExtension F)
      (_E : map n ⋙ J ≅ schemeStackTotalFunctor S ⋙ L)
      (_ : A ≫ q ≅ M.toBase ≫ n)
      (_ : (act.smul ≫ A : (groupSchemeActionProduct G.X M).X.toSchPseudofunctor ⟶
        Q.toSchPseudofunctor) ≅ proj ≫ A), Prop := by
  intro F J L proj q n E β c
  exact ∀ (V : Scheme.{0}) (y : (groupSchemeActionProduct G.X M).X.toSchPseudofunctor.obj ⟨op V⟩),
    let W := LocallyDiscrete.mk (op V)
    let a := (act.smul.app W).toFunctor.obj y
    let b := (proj.app W).toFunctor.obj y
    let u : (schemeStack S).toSchPseudofunctor.CoGrothendieck :=
      ⟨V, (M.toBase.app W).toFunctor.obj a⟩
    let v : (schemeStack S).toSchPseudofunctor.CoGrothendieck :=
      ⟨V, (M.toBase.app W).toFunctor.obj b⟩
    let R := schemeStackTotalFunctor S
    let f := cellAt β.inv W a ≫ (q.app W).toFunctor.map (cellAt c.hom W y) ≫ cellAt β.hom W b
    ∃ (h : (R.obj u).left = V) (d : R.obj u = R.obj v) (g : R.obj u ⟶ G.X),
      g.left = eqToHom h ≫ ((actFst (G := G.X) M.toBase).app W |>.toFunctor.obj y).down.as ∧
      E.inv.app u ≫ J.map ((Pseudofunctor.CoGrothendieck.ι (sliceExtension F) V).map f) ≫ E.hom.app v =
        trivialTorsorRightTranslation G g ≫ L.map (eqToHom d)
end
end HodgeAtoms
