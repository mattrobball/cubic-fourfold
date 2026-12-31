module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.scheme_stack
public import HodgeAtoms.Nodes.«def».stack_layer.spec_of_field
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.proper_cycle_pushforward_functoriality.stack_points_map_continuous
public import HodgeAtoms.Nodes.«def».chow.stack_point_of_scheme
import HodgeAtoms.Nodes.«def».chow.stack_points.api
import HodgeAtoms.Nodes.«def».chow.stack_points_scheme
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.represented_common_open_geometry

public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A point `x` of `|X|` in the range of the points map of `f0 : W0 ⟶ X` lifts through the
atlas `a0 : h_U0 ⟶ W0`, surjective on points, to a field point of `U0`: there are a field
spectrum `κ`, a morphism `z : κ ⟶ U0` and a point `y` of `κ` such that the point of `|W0|`
given by `a0` at `z(y)` maps to `x` under `f0` (Stacks Project, Tag 0DUE, middle part of the
proof). -/
@[blueprint "finite_groupoid_point_lift"]
theorem finiteGroupoid_point_lift (X W0 : StackInGroupoids.{u})
    (U0 : Scheme.{u})
    (a0 : StackInGroupoids.Hom (schemeStack U0) W0)
    (f0 : StackInGroupoids.Hom W0 X)
    (ha0surj : ∀ y : dmFiniteTypeProperStacks.points W0,
      y ∈ Set.range (Classical.choose (stackPoints_map_continuous a0)))
    (x : dmFiniteTypeProperStacks.points X)
    (hx : x ∈ Set.range (Classical.choose (stackPoints_map_continuous f0))) :
    ∃ (κ : Scheme.{u}) (hκ : IsSpecOfField κ) (z : κ ⟶ U0) (y : κ),
      (Classical.choose (stackPoints_map_continuous f0))
        (show dmFiniteTypeProperStacks.points W0 from
          StackPoints.ofScheme a0 (z.base y)) = x := by
  classical
  have hΦf := (Classical.choose_spec (stackPoints_map_continuous f0)).2
  have hΦa := (Classical.choose_spec (stackPoints_map_continuous a0)).2
  obtain ⟨w, hw⟩ := hx
  obtain ⟨u, hu⟩ := ha0surj w
  have hsurj : Function.Surjective (StackPoints.ofScheme
      (Pseudofunctor.StrongTrans.id (schemeStack U0).toSchPseudofunctor)) :=
    (isHomeomorph_stackPointsOfScheme_id U0).surjective
  obtain ⟨s0, hs0⟩ := hsurj u
  refine ⟨Spec (U0.residueField s0),
    ⟨U0.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩,
    U0.fromSpecResidueField s0, Classical.choice (isSpecOfField_subsingleton
      (⟨U0.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩ :
        IsSpecOfField (Spec (U0.residueField s0)))).2, ?_⟩
  have hcy : (U0.fromSpecResidueField s0).base
      (Classical.choice (isSpecOfField_subsingleton
        (⟨U0.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩ :
          IsSpecOfField (Spec (U0.residueField s0)))).2) = s0 :=
    U0.fromSpecResidueField_apply s0 _
  rw [hcy]
  have key : (show dmFiniteTypeProperStacks.points W0 from
        StackPoints.ofScheme a0 s0) =
      (Classical.choose (stackPoints_map_continuous a0))
        (show dmFiniteTypeProperStacks.points (schemeStack U0) from
          StackPoints.ofScheme
            (Pseudofunctor.StrongTrans.id (schemeStack U0).toSchPseudofunctor) s0) := by
    have hS0 : IsSpecOfField (Spec (U0.residueField s0)) :=
      ⟨U0.residueField s0, Field.toIsField _, ⟨Iso.refl _⟩⟩
    have hmk0 : StackPoints.ofScheme a0 s0 = StackPoints.mk
        ⟨Spec (U0.residueField s0), hS0,
          (W0.toSchPseudofunctor.map (U0.fromSpecResidueField s0).op.toLoc).toFunctor.obj
            ((a0.app (.mk (op U0))).toFunctor.obj
              (show ULift.{u + 1} (Discrete (U0 ⟶ U0)) from ⟨⟨𝟙 U0⟩⟩))⟩ := rfl
    have hmkid : StackPoints.ofScheme
          (Pseudofunctor.StrongTrans.id (schemeStack U0).toSchPseudofunctor) s0 =
        StackPoints.mk
          ⟨Spec (U0.residueField s0), hS0,
            ((schemeStack U0).toSchPseudofunctor.map
                (U0.fromSpecResidueField s0).op.toLoc).toFunctor.obj
              (((Pseudofunctor.StrongTrans.id
                    (schemeStack U0).toSchPseudofunctor).app
                  (.mk (op U0))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (U0 ⟶ U0)) from ⟨⟨𝟙 U0⟩⟩))⟩ := rfl
    have hiso : StackPoints.mk
          ⟨Spec (U0.residueField s0), hS0,
            (a0.app ⟨op (Spec (U0.residueField s0))⟩).toFunctor.obj
              (((schemeStack U0).toSchPseudofunctor.map
                  (U0.fromSpecResidueField s0).op.toLoc).toFunctor.obj
                (((Pseudofunctor.StrongTrans.id
                      (schemeStack U0).toSchPseudofunctor).app
                    (.mk (op U0))).toFunctor.obj
                  (show ULift.{u + 1} (Discrete (U0 ⟶ U0)) from ⟨⟨𝟙 U0⟩⟩)))⟩ =
        StackPoints.mk
          ⟨Spec (U0.residueField s0), hS0,
            (W0.toSchPseudofunctor.map (U0.fromSpecResidueField s0).op.toLoc).toFunctor.obj
              ((a0.app (.mk (op U0))).toFunctor.obj
                (show ULift.{u + 1} (Discrete (U0 ⟶ U0)) from ⟨⟨𝟙 U0⟩⟩))⟩ :=
      StackPoints.mk_eq_of_pullback_iso hS0 hS0 hS0 (𝟙 _) (𝟙 _)
        ((Cat.Hom.toNatIso (W0.toSchPseudofunctor.mapId
            (.mk (op (Spec (U0.residueField s0)))))).app _ ≪≫
          (Cat.Hom.toNatIso (a0.naturality
              (U0.fromSpecResidueField s0).op.toLoc)).app _ ≪≫
          (Cat.Hom.toNatIso (W0.toSchPseudofunctor.mapId
            (.mk (op (Spec (U0.residueField s0)))))).symm.app _)
    rw [hmk0, ← hiso, hmkid]
    exact (hΦa ⟨Spec (U0.residueField s0), hS0,
      ((schemeStack U0).toSchPseudofunctor.map
          (U0.fromSpecResidueField s0).op.toLoc).toFunctor.obj
        (((Pseudofunctor.StrongTrans.id
              (schemeStack U0).toSchPseudofunctor).app
            (.mk (op U0))).toFunctor.obj
          (show ULift.{u + 1} (Discrete (U0 ⟶ U0)) from ⟨⟨𝟙 U0⟩⟩))⟩).symm
  rw [key, hs0, hu, hw]

end HodgeAtoms.Stack
