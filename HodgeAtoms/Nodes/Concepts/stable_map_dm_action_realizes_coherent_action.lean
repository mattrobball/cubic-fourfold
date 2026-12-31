module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.dm_action_realizes_coherent_action
public import HodgeAtoms.Nodes.Concepts.stable_map_equivariant_chow_stack
public import Mathlib.CategoryTheory.Monoidal.Mod
public import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_action_public.torusStableMapPostcompositionAction_2
public import HodgeAtoms.Nodes.«def».stack_layer.split_torus_over_spec_iso
public import HodgeAtoms.Nodes.def.stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.def.chow.equivariant_chow_homology_public.toStackOver

import HodgeAtoms.Nodes.Concepts.coherent_action_realization.marked_realization.api
import HodgeAtoms.Nodes.Concepts.coherent_action_realization.restrict_group.api

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped MonObj Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

attribute [local instance] smallEtaleHasDerivedCategory instModObjOverSchemeSpecOfMkId_hodgeAtoms
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false

/-- In the stable-map setting of `stable_map_mixed_obstruction_theory_descent`, the descended
postcomposition group-scheme action of the coordinate split torus on the genus-zero
stable-map stack realizes the coherent slice postcomposition action. -/
@[blueprint "stable_map_dm_action_realizes_coherent_action"]
theorem stableMapDmActionRealizesCoherentAction
    (Y : SmoothProjectiveComplexVariety)
    (T : Grp (Over (Spec (CommRingCat.of ℂ)))) (hT : IsSplitTorusOver T) [ModObj T.X Y.over]
    (r : ℕ) (ρ : TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r)) ⟶ T)
    (n : ℕ) (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)) :
    let S := Spec (CommRingCat.of ℂ)
    let T' := TauCeti.SplitTorus.groupScheme ℂ (ULift (Fin r))
    let hT' : IsSplitTorusOver T' := ⟨ULift (Fin r), inferInstance, ⟨(splitTorusOverSpecIso ℂ _).symm⟩⟩
    letI : ModObj T'.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
    let X := stableMapEquivariantChowStack Y T hT n β ρ
    let M := X.toStackOver
    let act : DmStackGroupAction (G := T'.X) M.X M.toBase :=
      (torusStableMapPostcompositionAction Y T' hT' n β).descendedAction
    DmActionRealizesCoherentAction (X := X.stack) act X.action := by
  intro S T' hT' X M act
  let : ModObj T'.X Y.over := CategoryTheory.Mod.scalarRestriction ρ.hom.hom Y.over
  let := degreeStableMapProperty_isClosed Y n β
  let A := TargetPresheafAction.ofModObj T' Y.over
  have hP : ∀ (U : Over S) (g : (yonedaGrp.obj T').obj (Opposite.op U))
      (ξ : MarkedMapObject Y.over.hom U.hom n),
      (degreeStableMapProperty Y n β).prop ⟨Opposite.op U⟩ ξ →
        (degreeStableMapProperty Y n β).prop ⟨Opposite.op U⟩ ((markedMapPostcompAct A n U g).obj ξ) :=
    fun U g ξ hξ => degreeStableMapProperty_intro
      (torus_postcomp_preserves_degree Y T' hT' n β U g ξ (degreeStableMapProperty_degree hξ))
      ((isStableMap_postcomp_iff ξ.of.obj (A.act U g).hom (A.act_snd U g)).2
        (degreeStableMapProperty_stable hξ))
  have ha : X.action = degreeStableMapCoherentAction Y T' hT' n β :=
    degreeStableMapCoherentAction_restrictGroup Y T hT T' hT' ρ n β
  rw [ha]
  refine restrictMarkedMap_dmActionRealizesCoherentAction T' Y.over A n
    (degreeStableMapProperty Y n β) hP (HilbertGraph.homologicalDegreeComponent_isGroupoid.{0} Y n β)
    (HilbertGraph.homologicalDegreeComponent_isStack.{0} Y n β) act ?_
  rw [← degreeStableMapStrictSliceAction_eq Y T' hT' n β hP]
  exact (torusStableMapPostcompositionAction Y T' hT' n β).smul_is_descent

end HodgeAtoms
