module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import Mathlib.CategoryTheory.Sites.Continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.stacks_05ZG_general
import TauCeti.AlgebraicGeometry.Morphisms.Thickening
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.chart_etale_object_data

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

local notation "Charts" => (fun X : AlgSpace =>
  InducedCategory (AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor (ofAlgSpace X)))
    (SchemeChartEtaleObjectData.object (X := StackInGroupoids.toSchPseudofunctor (ofAlgSpace X))))

/-- The categorical part of topological invariance: a nilpotent closed immersion of algebraic
spaces gives equivalent categories of scheme-chart étale objects, with natural structure maps and
Cartesian comparison squares. -/
@[blueprint "algebraic_space_etale_chart_lift_core"]
theorem exists_algebraic_space_etale_chart_lift_core
    {X₀ X : AlgSpace.{u}} (j : X₀ ⟶ X)
    (hj : MorphismProperty.presheaf
      (fun _ _ i => AlgebraicGeometry.IsClosedImmersion i ∧ IsNilpotent (Scheme.Hom.ker i))
      j.hom) :
    let underlying (Z : AlgSpace.{u}) : Charts Z ⥤ AlgSpace.{u} :=
      { obj := fun A => A.object.V
        map := fun i => i.hom.φ
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    ∃ (e : Charts X₀ ≌ Charts X)
      (v : underlying X₀ ⟶ (Functor.const _).obj X₀)
      (v' : underlying X ⟶ (Functor.const _).obj X)
      (c : underlying X₀ ⟶ e.functor ⋙ underlying X),
      (∀ U, (v.app U).hom = homOfStrongTrans U.object.v) ∧
      (∀ W, (v'.app W).hom = homOfStrongTrans W.object.v) ∧
      ∀ U, IsPullback (c.app U) (v.app U) (v'.app (e.functor.obj U)) j := by
  have hle : (fun _ _ i => AlgebraicGeometry.IsClosedImmersion i ∧ IsNilpotent (Scheme.Hom.ker i)) ≤ @TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism := by
    intro X Y i h
    obtain ⟨hci, hnil⟩ := h
    haveI := hci
    have hthick : TauCeti.AlgebraicGeometry.IsThickening i :=
      TauCeti.AlgebraicGeometry.isThickening_of_isNilpotent_ker i hnil
    haveI := hthick
    infer_instance
  have hgen : MorphismProperty.presheaf @TauCeti.AlgebraicGeometry.IsUniversalHomeomorphism j.hom :=
    MorphismProperty.relative_monotone hle j.hom hj
  exact exists_stacks_05ZG_general j hgen

end HodgeAtoms.Stack
