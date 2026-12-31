module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.discrete_hom
public import Mathlib.CategoryTheory.Sites.Continuous
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.algebraic_space_etale_chart_lift_core
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.fixed_source_lifting_obstruction.algebraic_space_etale_chart_lift_continuous
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.scheme_object_site_public.schemeObjectSite

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

local notation "Charts" => (fun X : AlgSpace =>
  InducedCategory (AlgebraicSpaceEtaleObject (StackInGroupoids.toSchPseudofunctor (ofAlgSpace X)))
    (SchemeChartEtaleObjectData.object (X := StackInGroupoids.toSchPseudofunctor (ofAlgSpace X))))

/-- Topological invariance on the small étale sites of scheme charts of algebraic spaces.
A representable nilpotent closed immersion induces a functorial lift inverse to base change.
The comparison squares are Cartesian, and both directions of the equivalence are continuous. -/
@[blueprint "algebraic_space_etale_nilpotent_thickening_lift"]
theorem exists_algebraic_space_etale_nilpotent_thickening_lift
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
      (∀ U, IsPullback (c.app U) (v.app U) (v'.app (e.functor.obj U)) j) ∧
      e.functor.IsContinuous (schemeObjectSite (ofAlgSpace X₀).toSchPseudofunctor)
        (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor) ∧
      e.inverse.IsContinuous (schemeObjectSite (ofAlgSpace X).toSchPseudofunctor)
        (schemeObjectSite (ofAlgSpace X₀).toSchPseudofunctor) := by
  dsimp only
  let underlying (Z : AlgSpace.{u}) : Charts Z ⥤ AlgSpace.{u} :=
    { obj := fun A => A.object.V
      map := fun i => i.hom.φ
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  rcases exists_algebraic_space_etale_chart_lift_core j hj with
    ⟨e, v, v', c, hv, hv', hc⟩
  have h_continuous :=
    algebraic_space_etale_chart_lift_continuous j hj e v v' c hv hv' hc
  exact ⟨e, v, v', c, hv, hv', hc, h_continuous.1, h_continuous.2⟩

end HodgeAtoms.Stack
