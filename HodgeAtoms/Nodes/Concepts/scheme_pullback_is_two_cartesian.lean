module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.scheme_stack_cartesian_comparison
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Opposite Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A scheme pullback satisfies the stack Cartesian predicate with its original
two projections. Its fibre comparison is fully faithful and essentially surjective. -/
@[blueprint "scheme_pullback_is_two_cartesian"]
theorem schemePullbackIsTwoCartesian {A B C D : Scheme.{u}}
    {a : A ⟶ B} {b : A ⟶ C} {f : B ⟶ D} {g : C ⟶ D} (h : IsPullback a b f g) :
    IsTwoCartesian (schemeStackMap a) (schemeStackMap b) (schemeStackMap f) (schemeStackMap g) := by
  refine ⟨{ apex := (schemeStack A).toSchPseudofunctor
            fst := schemeStackMap a
            snd := schemeStackMap b
            comm := schemeStackSquareCell f g b a h
            isGroupoidValued_source := (schemeStack B).isGroupoid
            isGroupoidValued_target := (schemeStack D).isGroupoid
            isGroupoidValued_base := (schemeStack C).isGroupoid
            isEquivalence := ?_ }, rfl, HEq.rfl, HEq.rfl⟩
  intro V
  constructor
  · exact ⟨fun _ => Discrete.hom_eq⟩
  · refine ⟨fun {x y} k => ?_⟩
    have hx : x.down.as = y.down.as :=
      h.hom_ext (Discrete.eq_of_hom k.fst) (Discrete.eq_of_hom k.snd)
    exact ⟨Discrete.eqToHom hx, CategoricalPullback.hom_ext Discrete.hom_eq Discrete.hom_eq⟩
  · refine ⟨fun z => ?_⟩
    let p := z.fst.down.as
    let q := z.snd.down.as
    have w : p ≫ f = q ≫ g := Discrete.eq_of_hom z.iso.hom
    let lift := h.lift p q w
    exact ⟨⟨⟨lift⟩⟩, ⟨CategoricalPullback.mkIso
      (eqToIso (ULift.ext (Discrete.ext (h.lift_fst p q w))))
      (eqToIso (ULift.ext (Discrete.ext (h.lift_snd p q w)))) Discrete.hom_eq⟩⟩

end HodgeAtoms.Stack
