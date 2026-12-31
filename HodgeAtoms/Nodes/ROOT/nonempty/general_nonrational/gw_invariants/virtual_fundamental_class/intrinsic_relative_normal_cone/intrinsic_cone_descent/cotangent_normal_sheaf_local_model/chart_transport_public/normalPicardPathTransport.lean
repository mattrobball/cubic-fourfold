module

import HodgeAtoms.Nodes.«def».scalar_induced_total_stack_affine_line_action.data_leaf3.slice_modification_total_naturality
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
import Mathlib.Topology.Sheaves.Presheaf
import TauCeti.AlgebraicGeometry.Stack.Basic
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Bicategory
open TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack











/-- The model of the route through the preceding chart, expressed on the
common Picard test site. -/
def normalPicardPathTransport
    {B D E : Type*} [Category* B] [Category* D] [Category* E]
    {C : Type*} [Category C]
    {ZU ZV N : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat}
    {QU : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat} {QV L P : LocallyDiscrete Dᵒᵖ ⥤ᵖ Cat}
    {g : ZV ⟶ ZU} {αU : ZU ⟶ N} {route : ZV ⟶ N}
    {localMap : QV ⟶ L} {pulledComparison : L ⟶ P}
    {quotientU : ZU.CoGrothendieck ⥤ QU.CoGrothendieck}
    {quotientV : ZV.CoGrothendieck ⥤ QV.CoGrothendieck}
    (normalModel : N.CoGrothendieck ⥤ E) (picardModel : QU.CoGrothendieck ⥤ E)
    {post : L.CoGrothendieck ⥤ QU.CoGrothendieck} (forgetSlice : P.CoGrothendieck ⥤ E)
    (routeProjection : route ≅ g ≫ αU)
    (alphaTransportU : Pseudofunctor.CoGrothendieck.map αU ⋙ normalModel ≅ quotientU ⋙ picardModel)
    (geomTransition : Pseudofunctor.CoGrothendieck.map g ⋙ quotientU ≅
      quotientV ⋙ Pseudofunctor.CoGrothendieck.map localMap ⋙ post)
    (sliceTransport : post ⋙ picardModel ≅
      Pseudofunctor.CoGrothendieck.map pulledComparison ⋙ forgetSlice)
    (z : ZV.CoGrothendieck) :
    normalModel.obj ((Pseudofunctor.CoGrothendieck.map route).obj z) ≅
      forgetSlice.obj ((Pseudofunctor.CoGrothendieck.map (localMap ≫ pulledComparison)).obj
        (quotientV.obj z)) :=
  let x := quotientV.obj z
  let y := (Pseudofunctor.CoGrothendieck.map localMap).obj x
  open Pseudofunctor.CoGrothendieck in
  normalModel.mapIso (totalModificationComponent routeProjection z) ≪≫
    normalModel.mapIso ((mapCompIso g αU).app z) ≪≫
    alphaTransportU.app ((Pseudofunctor.CoGrothendieck.map g).obj z) ≪≫
    picardModel.mapIso (geomTransition.app z) ≪≫ sliceTransport.app y ≪≫
    forgetSlice.mapIso ((mapCompIso localMap pulledComparison).app x).symm




end HodgeAtoms.Stack
