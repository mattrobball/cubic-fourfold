module


public meta import HodgeAtoms.Blueprint.Attr
meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_object
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import Mathlib.AlgebraicGeometry.Scheme
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_representation.point_trans_public.pointTrans

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Restricting an object along a map from a scheme gives the stack point of the original object at
the image point. -/
@[blueprint "stack_closed_substack_mem_of_reduced_points.point_compatibility"]
theorem stackPoints_ofObj_pointTrans {Y : StackInGroupoids.{u}} {T S : Scheme.{u}}
    (y : Y.toSchPseudofunctor.obj (.mk (op T)))
    (g : (schemeStack T).toSchPseudofunctor.obj (.mk (op S))) (s : S) :
    StackPoints.ofObj
      (((pointTrans Y.toSchPseudofunctor T y).app (.mk (op S))).toFunctor.obj
        g) s = StackPoints.ofObj y (g.down.as.base s) := by
  let f : S ⟶ T := g.down.as
  let L : Scheme.{u} := Spec (S.residueField s)
  let hL : IsSpecOfField L := ⟨S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩
  let k : L ⟶ Spec (T.residueField (f.base s)) := Spec.map (f.residueFieldMap s)
  have hk : k ≫ T.fromSpecResidueField (f.base s) = S.fromSpecResidueField s ≫ f :=
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField f s
  have hkLoc : f.op.toLoc ≫ (S.fromSpecResidueField s).op.toLoc =
      (T.fromSpecResidueField (f.base s)).op.toLoc ≫ k.op.toLoc := by
    simpa using (congrArg (fun a => a.op.toLoc) hk).symm
  unfold StackPoints.ofObj
  refine Quot.sound ⟨L, hL, 𝟙 L, k, ⟨?_⟩⟩
  let F := Y.toSchPseudofunctor
  change (F.map (𝟙 L).op.toLoc).toFunctor.obj
      ((F.map (S.fromSpecResidueField s).op.toLoc).toFunctor.obj
        (((pointTrans F T y).app (.mk (op S))).toFunctor.obj g)) ≅
    (F.map k.op.toLoc).toFunctor.obj
      ((F.map (T.fromSpecResidueField (f.base s)).op.toLoc).toFunctor.obj y)
  have htrans : ((pointTrans F T y).app (.mk (op S))).toFunctor.obj g =
      (F.map f.op.toLoc).toFunctor.obj y := rfl
  rw [htrans]
  exact
    (Cat.Hom.toNatIso (F.mapId (.mk (op L)))).app
        ((F.map (S.fromSpecResidueField s).op.toLoc).toFunctor.obj
          ((F.map f.op.toLoc).toFunctor.obj y)) ≪≫
    (Cat.Hom.toNatIso (F.mapComp f.op.toLoc (S.fromSpecResidueField s).op.toLoc)).symm.app y ≪≫
    eqToIso (congrArg (fun a => (F.map a).toFunctor.obj y) hkLoc) ≪≫
    (Cat.Hom.toNatIso (F.mapComp (T.fromSpecResidueField (f.base s)).op.toLoc k.op.toLoc)).app y

end HodgeAtoms.Stack
