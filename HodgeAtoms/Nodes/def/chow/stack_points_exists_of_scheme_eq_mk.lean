module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
public import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import TauCeti.AlgebraicGeometry.Stack.Yoneda

/-! # Every field-valued point of a stack is a point of a scheme over it -/

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Every field-valued representative of a stack point is the scheme point of the
corresponding chart at (any) point of its field spectrum. -/
@[blueprint "stack_points_exists_of_scheme_eq_mk"]
theorem exists_ofScheme_eq_mk {X : StackInGroupoids.{u}}
    (a : StackFieldPoint X.toSchPseudofunctor) :
    ∃ (t : StackInGroupoids.Hom (schemeStack a.S) X) (s : a.S),
      StackPoints.ofScheme t s = StackPoints.mk a := by
  classical
  obtain ⟨K, hK, ⟨eK⟩⟩ := a.isSpecOfField
  letI := hK.toField
  let t : StackInGroupoids.Hom (schemeStack a.S) X :=
    (StackInGroupoids.yonedaEquiv a.S X).inverse.obj a.x
  refine ⟨t, eK.inv (IsLocalRing.closedPoint K), ?_⟩
  set s : a.S := eK.inv (IsLocalRing.closedPoint K) with hs
  have hy : (t.app ⟨op a.S⟩).toFunctor.obj
        (show ULift.{u + 1} (Discrete (a.S ⟶ a.S)) from ⟨⟨𝟙 a.S⟩⟩) ≅ a.x :=
    (StackInGroupoids.yonedaEquiv a.S X).counitIso.app a.x
  have hmk : StackPoints.ofScheme t s =
      StackPoints.mk ⟨Spec (a.S.residueField s),
        ⟨a.S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
        (X.toSchPseudofunctor.map (a.S.fromSpecResidueField s).op.toLoc).toFunctor.obj
          ((t.app ⟨op a.S⟩).toFunctor.obj
            (show ULift.{u + 1} (Discrete (a.S ⟶ a.S)) from ⟨⟨𝟙 a.S⟩⟩))⟩ := rfl
  rw [hmk]
  apply StackPoints.sound
  apply StackPoints.rel_iff.mpr
  refine ⟨Spec (a.S.residueField s), ⟨a.S.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩,
    𝟙 _, a.S.fromSpecResidueField s, ⟨?_⟩⟩
  exact (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId
      (.mk (op (Spec (a.S.residueField s)))))).app _ ≪≫
    (X.toSchPseudofunctor.map (a.S.fromSpecResidueField s).op.toLoc).toFunctor.mapIso hy

end HodgeAtoms.Stack
