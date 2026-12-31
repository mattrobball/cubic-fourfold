module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.quotient_stack.slice
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.quotient_clopen_restriction_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.quotient_clopen_restriction_from_action
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.quotient_clopen_restriction_lift_object
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.CategoryTheory.Bicategory.Modification.Pseudo

public section

open CategoryTheory Limits Opposite AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open HodgeAtoms.Stack
open scoped Bicategory MonObj

namespace HodgeAtoms.HilbertGraph

universe u

/-- A `G`-stable open and closed subscheme `PB` of `P` inherits the action, and a full
sub-pseudofunctor of a pseudofunctor equivalent to `[P/G]` whose objects are those with
equivariant map landing in `PB` is equivalent to `[PB/G]`, compatibly with torsors. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.homological_degree_component.quotient_clopen_restriction"]
theorem quotientSlice_clopenRestriction {S : Scheme.{u}} (G P PB : Over S) [GrpObj G] [ModObj G P]
    (m : PB ⟶ P) [IsOpenImmersion m.left] [IsClosedImmersion m.left]
    (hm : ∀ (T : Over S) (g : T ⟶ G) (l : T ⟶ PB), ∃ l' : T ⟶ PB, l' ≫ m = g • (l ≫ m))
    {K St : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}}
    (inc : K.StrongTrans St)
    (hinc : ∀ T : Over S, Nonempty ((inc.app ⟨op T⟩).toFunctor.FullyFaithful))
    (Θ : St.StrongTrans (quotientSlice G P))
    (hΘ : ∀ T : Over S, (Θ.app ⟨op T⟩).toFunctor.IsEquivalence)
    (hess : ∀ (T : Over S) (x : St.obj ⟨op T⟩),
      (∃ y : K.obj ⟨op T⟩, Nonempty ((inc.app ⟨op T⟩).toFunctor.obj y ≅ x)) ↔
        ∃ l : ((Θ.app ⟨op T⟩).toFunctor.obj x).E ⟶ PB,
          l ≫ m = ((Θ.app ⟨op T⟩).toFunctor.obj x).eps) :
    ∃ a : ModObj G PB, letI := a
      IsModHom G m ∧ ∃ Θ' : K.StrongTrans (quotientSlice G PB),
        (∀ T : Over S, (Θ'.app ⟨op T⟩).toFunctor.IsEquivalence) ∧
        ∀ (T : Over S) (y : K.obj ⟨op T⟩),
          let q' := (Θ'.app ⟨op T⟩).toFunctor.obj y
          let q := (Θ.app ⟨op T⟩).toFunctor.obj ((inc.app ⟨op T⟩).toFunctor.obj y)
          ∃ u : q'.E ≅ q.E,
            letI := q'.act
            letI := q.act
            (u.hom ≫ q.π = q'.π ∧ q'.eps ≫ m = u.hom ≫ q.eps ∧ IsModHom G u.hom) := by
  classical
  letI : Mono m := Over.mono_of_mono_left m
  obtain ⟨a, ha⟩ := quotientClopenRestrictionAction G P PB m hm
  letI := a
  haveI : IsModHom G m := ha
  have hLift : ∀ (T : Over S) (q : QuotientStackObj G P T) (l : q.E ⟶ PB),
      l ≫ m = q.eps →
        ∃ q' : QuotientStackObj G PB T, ∃ u : q'.E ≅ q.E,
          letI := q'.act
          letI := q.act
          (u.hom ≫ q.π = q'.π ∧ q'.eps ≫ m = u.hom ≫ q.eps ∧ IsModHom G u.hom) := by
    intro T q l hl
    exact quotientClopenRestrictionLiftObject G P PB T m q l hl
  exact ⟨a, ha, quotientClopenRestrictionFromAction G P PB m hLift inc hinc Θ hΘ hess⟩

end HodgeAtoms.HilbertGraph
