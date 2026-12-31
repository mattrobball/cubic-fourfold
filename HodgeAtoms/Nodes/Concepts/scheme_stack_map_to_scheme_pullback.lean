module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_stack_group_action_construction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.scheme_stack_map

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

variable {K : StackInGroupoids.{u}} {S Y T : Scheme.{u}} (y : Y ⟶ S) (t : T ⟶ S)
variable (F : StackInGroupoids.Hom K (schemeStack Y)) (g : StackInGroupoids.Hom K (schemeStack T))
variable (w : F.vcomp (schemeStackMap y) = g.vcomp (schemeStackMap t))

/-- Pair a map to the target and a varying base parameter inside the represented
scheme pullback by applying its universal property at each test object. -/
@[blueprint "scheme_stack_map_to_scheme_pullback"]
def schemeStackMapToSchemePullback : StackInGroupoids.Hom K (schemeStack (pullback y t)) := by
  let pair (V : LocallyDiscrete Scheme.{u}ᵒᵖ) (x : K.toSchPseudofunctor.obj V) :=
    pullback.lift (((F.app V).toFunctor.obj x).down.as) (((g.app V).toFunctor.obj x).down.as)
      (show ((F.app V).toFunctor.obj x).down.as ≫ y = ((g.app V).toFunctor.obj x).down.as ≫ t from
        congrArg (fun A : StackInGroupoids.Hom K (schemeStack S) =>
          ((A.app V).toFunctor.obj x).down.as) w)
  refine schemeStackHomOfPoints pair ?_ ?_
  · intro V x x' k
    apply pullback.hom_ext
    · simp only [pair, pullback.lift_fst]
      exact Discrete.eq_of_hom ((F.app V).toFunctor.map k)
    · simp only [pair, pullback.lift_snd]
      exact Discrete.eq_of_hom ((g.app V).toFunctor.map k)
  · intro V W v x
    apply pullback.hom_ext
    · simp only [pair, Category.assoc, pullback.lift_fst]
      exact Discrete.eq_of_hom ((F.naturality v).hom.toNatTrans.app x)
    · simp only [pair, Category.assoc, pullback.lift_snd]
      exact Discrete.eq_of_hom ((g.naturality v).hom.toNatTrans.app x)

end HodgeAtoms
