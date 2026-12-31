module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.closed_substack_points_map
import HodgeAtoms.Nodes.«def».stack_layer.users.cycle_pushforward.reduced_image.scheme_case
import HodgeAtoms.Nodes.«def».chow.stack_closed_substack_mem_of_reduced_points.field_case
import HodgeAtoms.Nodes.«def».chow.stack_closed_substack_mem_of_reduced_points.point_compatibility

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- An object over a reduced scheme all of whose points lie in the image of a closed substack is
an object of that closed substack. -/
@[blueprint "stack_closed_substack_mem_of_reduced_points"]
theorem ClosedSubstack.mem_of_isReduced_of_points {Y : StackInGroupoids.{u}}
    (V : ClosedSubstack Y) {T : Scheme.{u}} [IsReduced T]
    (y : Y.toSchPseudofunctor.obj (.mk (op T)))
    (h : ∀ t : T, (show dmFiniteTypeProperStacks.points Y from StackPoints.ofObj y t) ∈
      Set.range V.pointsMap) :
    V.objects.prop (.mk (op T)) y := by
  let q : StackInGroupoids.Hom (schemeStack T) Y :=
    pointTrans Y.toSchPseudofunctor T y
  have hfield : ∀ (S : Scheme.{u}), IsSpecOfField S →
      ∀ g : (schemeStack T).toSchPseudofunctor.obj ⟨op S⟩,
        V.objects.prop ⟨op S⟩ ((q.app ⟨op S⟩).toFunctor.obj g) := by
    intro S hS g
    obtain ⟨K, hK, ⟨eS⟩⟩ := hS
    obtain ⟨I, hI⟩ := @Ideal.exists_maximal K _ hK.nontrivial
    let hS' : IsSpecOfField S := ⟨K, hK, ⟨eS⟩⟩
    let s : S := eS.inv.base ⟨I, hI.isPrime⟩
    let f : S ⟶ T := g.down.as
    let x := (q.app (.mk (op S))).toFunctor.obj g
    apply ClosedSubstack.mem_of_isSpecOfField_of_points V hS' x s
    change StackPoints.ofObj
      (((pointTrans Y.toSchPseudofunctor T y).app (.mk (op S))).toFunctor.obj g) s ∈
      Set.range V.pointsMap
    rw [stackPoints_ofObj_pointTrans y g s]
    exact h (g.down.as.base s)
  have hmem := ClosedSubstack.map_mem_of_isReduced_of_fieldPoints q V hfield
    (LocallyDiscrete.mk (op T))
    (show (schemeStack T).toSchPseudofunctor.obj (LocallyDiscrete.mk (op T)) from
      ⟨⟨𝟙 T⟩⟩)
  let P : Y.toSchPseudofunctor.ObjectProperty := V.objects
  have hiso := V.isClosedUnderIsomorphisms
  have _ := hiso.isClosedUnderIsomorphisms (.mk (op T))
  have hid : (q.app (.mk (op T))).toFunctor.obj
      (show (schemeStack T).toSchPseudofunctor.obj (.mk (op T)) from ⟨⟨𝟙 T⟩⟩) ≅ y :=
    (Cat.Hom.toNatIso (Y.toSchPseudofunctor.mapId (.mk (op T)))).app y
  exact (P.prop (.mk (op T))).prop_iff_of_iso hid |>.mp hmem

end HodgeAtoms.Stack
