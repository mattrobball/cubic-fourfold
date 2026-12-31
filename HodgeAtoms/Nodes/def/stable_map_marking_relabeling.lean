module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization.api.reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting.forgetful_morphism.degree_specialization_public.degreeStableMapProperty_isClosed
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open HodgeAtoms.Stack
open HodgeAtoms.Nodes.def.stack_layer.slice_extension

namespace HodgeAtoms

/-- Reindex the markings of a genus-zero `n`-pointed stable map of class `β` to a smooth
connected projective complex variety `Y` by a permutation `σ : Equiv.Perm (Fin n)`, leaving the
underlying curve and map unchanged. -/
@[blueprint "def.stable_map_marking_relabeling"]
def stableMapMarkingRelabeling
    (Y : SmoothProjectiveComplexVariety) (n : ℕ)
    (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over))
    (σ : Equiv.Perm (Fin n))
    {S : Scheme.{0}}
    (x : (stableMapDMRealization Y n β).X.toSchPseudofunctor.obj (LocallyDiscrete.mk (op S))) :
    (stableMapDMRealization Y n β).X.toSchPseudofunctor.obj (LocallyDiscrete.mk (op S)) :=
  letI := private_decl% (degreeStableMapProperty_isClosed Y n β)
  let relabelSlice
      (y : (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory).obj
        (LocallyDiscrete.mk (op S))) :
      (sliceExtension (degreeStableMapProperty Y n β).fullsubcategory).obj
        (LocallyDiscrete.mk (op S)) :=
    let ξ' : MarkedMapObject Y.structureMap y.1.base.hom n :=
      ⟨⟨y.1.fiber.obj.of.obj.reindex σ.toEmbedding, y.1.fiber.obj.of.property⟩⟩
    ⟨⟨y.1.base, ⟨ξ',
      degreeStableMapProperty_reindex Y n β (T := ⟨op y.1.base⟩)
        y.1.fiber.obj σ y.1.fiber.property⟩⟩, y.2⟩
  relabelSlice x

end HodgeAtoms
