module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import Mathlib.AlgebraicGeometry.FunctionField
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import TauCeti.AlgebraicGeometry.Morphisms.Dominant

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The generic-point chart of `U`, viewed in `X` through `i`, represents the stack point
induced by the generic point of `U`. -/
@[blueprint "dense_open_chart_generic_point_represents"]
theorem denseOpenChartGenericPointRepresents {X : StackInGroupoids.{u}}
    {U : Scheme.{u}} [IsIntegral U]
    (i : StackInGroupoids.Hom (schemeStack U) X) :
    ∀ t : Spec U.functionField,
      StackPoints.ofObj
        ((i.app (.mk (op (Spec U.functionField)))).toFunctor.obj
          (show (schemeStack U).toSchPseudofunctor.obj (.mk (op (Spec U.functionField))) from
            ⟨⟨U.fromSpecStalk (genericPoint U)⟩⟩)) t
      = StackPoints.ofScheme i (genericPoint U) := by
  intro t
  let ξ := StackPoints.ofScheme i (genericPoint U)
  let q := U.fromSpecStalk (genericPoint U)
  let x := (i.app (.mk (op (Spec U.functionField)))).toFunctor.obj
    (show (schemeStack U).toSchPseudofunctor.obj (.mk (op (Spec U.functionField))) from ⟨⟨q⟩⟩)
  change StackPoints.ofObj x t = ξ
  have hqt : q t = genericPoint U :=
    AlgebraicGeometry.eq_genericPoint_of_mem_range_fromSpecStalk ⟨t, rfl⟩
  dsimp [ξ]
  rw [← hqt, StackPoints.ofScheme_eq_ofObj i (q t)]
  apply Quot.sound
  let L := Spec ((Spec U.functionField).residueField t)
  let cL := (Spec U.functionField).fromSpecResidueField t
  let cU := U.fromSpecResidueField (q t)
  let j := Spec.map (q.residueFieldMap t)
  let F := X.toSchPseudofunctor
  let idU : (schemeStack U).toSchPseudofunctor.obj (.mk (op U)) := ⟨⟨𝟙 U⟩⟩
  let y := (i.app (.mk (op U))).toFunctor.obj idU
  have hcomm : cL ≫ q = j ≫ cU := by simp [cL, cU, j]
  let e0 : (F.map (𝟙 L).op.toLoc).toFunctor.obj
      ((F.map cL.op.toLoc).toFunctor.obj x) ≅
      (F.map cL.op.toLoc).toFunctor.obj x :=
    (Cat.Hom.toNatIso (F.mapId (.mk (op L)))).app _
  let e1 : (F.map cL.op.toLoc).toFunctor.obj x ≅
      (F.map cL.op.toLoc).toFunctor.obj
        ((F.map q.op.toLoc).toFunctor.obj y) :=
    (F.map cL.op.toLoc).toFunctor.mapIso
      ((Cat.Hom.toNatIso (i.naturality q.op.toLoc)).app idU)
  let e2 : (F.map cL.op.toLoc).toFunctor.obj
      ((F.map q.op.toLoc).toFunctor.obj y) ≅
      (F.map (cL ≫ q).op.toLoc).toFunctor.obj y :=
    (Cat.Hom.toNatIso (F.mapComp q.op.toLoc cL.op.toLoc)).symm.app _
  let e3 : (F.map (cL ≫ q).op.toLoc).toFunctor.obj y ≅
      (F.map (j ≫ cU).op.toLoc).toFunctor.obj y :=
    eqToIso (by rw [hcomm])
  let e4 : (F.map (j ≫ cU).op.toLoc).toFunctor.obj y ≅
      (F.map j.op.toLoc).toFunctor.obj ((F.map cU.op.toLoc).toFunctor.obj y) :=
    (Cat.Hom.toNatIso (F.mapComp cU.op.toLoc j.op.toLoc)).app _
  refine ⟨L, ⟨(Spec U.functionField).residueField t, Field.toIsField _,
    ⟨Iso.refl _⟩⟩, 𝟙 _, j, ?_⟩
  exact ⟨e0 ≪≫ e1 ≪≫ e2 ≪≫ e3 ≪≫ e4⟩

end HodgeAtoms.Stack
