module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks
public import HodgeAtoms.Nodes.«def».chow.stack_points
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points.api.api
import HodgeAtoms.Nodes.«def».chow.stack_points.representative.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_object.api
import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme.api
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.api.realization_bundle
import TauCeti.CategoryTheory.Sites.Descent.Yoneda

/-! # A map on points computed on field-valued representatives -/

public section

open AlgebraicGeometry CategoryTheory Opposite TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

/-- Isomorphic objects over the spectrum of a field define the same point. -/
private theorem stackPoints_mk_eq_of_iso {X : StackInGroupoids.{u}} {T : Scheme.{u}}
    (hT : IsSpecOfField T) {x y : X.toSchPseudofunctor.obj (.mk (op T))} (e : x ≅ y) :
    StackPoints.mk (X := X) ⟨T, hT, x⟩ = StackPoints.mk (X := X) ⟨T, hT, y⟩ := by
  rw [StackPoints.mk_eq_mk]
  exact Relation.EqvGen.rel _ _ (StackPoints.rel_iff.mpr
    ⟨T, hT, 𝟙 T, 𝟙 T, ⟨(X.toSchPseudofunctor.map (𝟙 T).op.toLoc).toFunctor.mapIso e⟩⟩)

/-- A map of point spaces with the scheme-point formula of a morphism of stacks sends the point of
a field-valued object to the point of its image. -/
theorem points_map_apply_mk {X Y : StackInGroupoids.{u}} (φ : StackInGroupoids.Hom X Y)
    (f : dmFiniteTypeProperStacks.points X → dmFiniteTypeProperStacks.points Y)
    (hf : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) X) (s : T),
      f (dmFiniteTypeProperStacks.pointOfScheme X T t s) =
        dmFiniteTypeProperStacks.pointOfScheme Y T (Pseudofunctor.StrongTrans.vcomp t φ) s)
    (T : Scheme.{u}) (hT : IsSpecOfField T) (x : X.toSchPseudofunctor.obj (.mk (op T))) :
    f (StackPoints.mk (X := X) ⟨T, hT, x⟩) =
      StackPoints.mk (X := Y) ⟨T, hT, (φ.app (.mk (op T))).toFunctor.obj x⟩ := by
  obtain ⟨s⟩ : Nonempty T := by
    obtain ⟨κ, hκ, ⟨e⟩⟩ := hT
    have := hκ.toField
    exact ⟨e.inv (Classical.choice (inferInstance : Nonempty (Spec κ)))⟩
  have key (Z : StackInGroupoids.{u}) (y : Z.toSchPseudofunctor.obj (.mk (op T))) :
      StackPoints.ofObj y s = StackPoints.mk (X := Z) ⟨T, hT, y⟩ := by
    have hs : IsSpecOfField (Spec (T.residueField s)) :=
      ⟨T.residueField s, Field.toIsField _, ⟨Iso.refl _⟩⟩
    rw [StackPoints.ofObj_eq_quot_mk]
    refine (StackPoints.mk_eq_quot_mk
      (⟨Spec (T.residueField s), hs,
        (Z.toSchPseudofunctor.map (T.fromSpecResidueField s).op.toLoc).toFunctor.obj y⟩ :
        StackFieldPoint Z.toSchPseudofunctor)).symm.trans ?_
    rw [StackPoints.mk_eq_mk]
    exact Relation.EqvGen.rel _ _ (StackPoints.rel_iff.mpr
      ⟨Spec (T.residueField s), hs, 𝟙 _, T.fromSpecResidueField s,
        ⟨(Cat.Hom.toNatIso (Z.toSchPseudofunctor.mapId
          (.mk (op (Spec (T.residueField s)))))).app _⟩⟩)
  let t : StackInGroupoids.Hom (schemeStack T) X :=
    Pseudofunctor.yonedaPullbackObj.{u + 1} X.toSchPseudofunctor T x
  let y : X.toSchPseudofunctor.obj (.mk (op T)) :=
    (t.app (.mk (op T))).toFunctor.obj (show ULift.{u + 1} (Discrete (T ⟶ T)) from ⟨⟨𝟙 T⟩⟩)
  have e : y ≅ x := (Cat.Hom.toNatIso (X.toSchPseudofunctor.mapId (.mk (op T)))).app x
  have h1 : StackPoints.ofScheme t s = StackPoints.mk (X := X) ⟨T, hT, x⟩ := by
    rw [StackPoints.ofScheme_eq_ofObj]
    exact (key X y).trans (stackPoints_mk_eq_of_iso hT e)
  have h2 : StackPoints.ofScheme (Pseudofunctor.StrongTrans.vcomp t φ) s =
      StackPoints.mk (X := Y) ⟨T, hT, (φ.app (.mk (op T))).toFunctor.obj x⟩ := by
    rw [StackPoints.ofScheme_eq_ofObj]
    exact (key Y ((φ.app (.mk (op T))).toFunctor.obj y)).trans
      (stackPoints_mk_eq_of_iso hT ((φ.app (.mk (op T))).toFunctor.mapIso e))
  have h3 := hf T t s
  rw [dmFiniteTypeProperStacks_pointOfScheme, dmFiniteTypeProperStacks_pointOfScheme] at h3
  rw [← h1, ← h2]
  exact h3

end HodgeAtoms.Stack
