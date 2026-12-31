module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.vertical_pair
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.precomp_comm
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.forget_ext
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_virtual_pullback.precomp_initial
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.trivial_action_eval_iso.api
import HodgeAtoms.Nodes.Concepts.coherent_stack_quotient_diagram_public.coherentStackQuotientDiagram.evaluationIdPrecompHelpers

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option backward.isDefEq.respectTransparency false in
/-- Fibre comparison for a pointed translation and a commuting torsor automorphism. -/
theorem translation_comm_of_torsor_comm
    {S : Scheme.{u}} (G : Grp (Over S))
    [IsAffineHom G.X.hom] [Flat G.X.hom] [LocallyOfFinitePresentation G.X.hom]
    (F : FppfSliceStack S)
    {U : Over S} (q : QuotientStackObj G.X (Over.mk (𝟙 S)) U)
    (s : U ⟶ q.E) (hs : s ≫ q.π = 𝟙 U) (g : U ⟶ G.X)
    (V : CoherentEquivariantMaps G (trivialCoherentAction (yonedaGrp.obj G) F.val) (qMod G q))
    (β : QuotientStackHom q q)
    (hc : torsorModHom G q (pointedTorsorTranslation G q s hs g) ≫ torsorModHom G q β =
      torsorModHom G q β ≫ torsorModHom G q (pointedTorsorTranslation G q s hs g)) :
    let B := trivialCoherentAction (yonedaGrp.obj G) F.val
    let T := coherentEquivariantMapsPrecomp G B (torsorModHom G q (pointedTorsorTranslation G q s hs g))
    let A := coherentEquivariantMapsPrecomp G B (torsorModHom G q β)
    let t := trivialActionSectionTranslateMap G F.property.1 q s hs g V
    ∀ a : V ⟶ A.obj V, ∃ e : T.obj (A.obj V) = A.obj (T.obj V),
      (t ≫ T.map a) ≫ eqToHom e = a ≫ A.map t := by
  let := q.act
  let Q := qMod G q
  let B := trivialCoherentAction (yonedaGrp.obj G) F.val
  let x := torsorModHom G q (pointedTorsorTranslation G q s hs g)
  let y := torsorModHom G q β
  let T := coherentEquivariantMapsPrecomp G B x
  let A := coherentEquivariantMapsPrecomp G B y
  let t : V ⟶ T.obj V := trivialActionSectionTranslateMap G F.property.1 q s hs g V
  let P := schemeActionLabelsMap G x
  let R := schemeActionLabelsMap G y
  let o : SchemeActionLabels G Q :=
    ⟨(yonedaGrp.obj G).singleObjSection.toFunctor.obj (op U), ⟨⟨s⟩⟩⟩
  let ho : IsInitial o := torsorSectionIsInitialLabelledPoint G Q q.π s hs
  have hy : (s ≫ β.u) ≫ q.π = 𝟙 U := by rw [Category.assoc, β.overT, hs]
  let hr : IsInitial (R.obj o) := torsorSectionIsInitialLabelledPoint G Q q.π (s ≫ β.u) hy
  have hxy : x ≫ y = y ≫ x := hc
  have he : R.obj (P.obj o) = P.obj (R.obj o) :=
    (schemeActionLabelsMap_comp_obj G x y o).symm.trans
      ((congrArg (fun z => (schemeActionLabelsMap G z).obj o) hxy).trans
        (schemeActionLabelsMap_comp_obj G y x o))
  have hTA : A ⋙ T = T ⋙ A :=
    precomp_comm_functor G B x y hxy
  let e : T.obj (A.obj V) = A.obj (T.obj V) := Functor.congr_obj hTA V
  let L := grothendieckPrecomp (Grothendieck.forget (deloopedPresheaf (yonedaGrp.obj G))) F.val
  refine fun a => ⟨e, ?_⟩
  apply coherentEquivariantMaps_hom_ext_forget G F q s hs V (A.obj (T.obj V))
  exact precomp_comm_at_initial G B Q x y o ho L V t a e hr he
    (trivialActionSectionTranslateMap_forget G F.property.1 q s hs g V)

end HodgeAtoms.Stack
