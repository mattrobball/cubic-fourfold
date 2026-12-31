module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.def.stack_layer.stack_in_groupoids_on_site
public import HodgeAtoms.Nodes.def.stack_layer.stack_over.of_slice_public.ofSlice
public import HodgeAtoms.Nodes.def.stack_layer.split_torus_over_scheme
public import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».chart_data_public.DifferentialStackModules
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_quotient_derived_pullback_descent
public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.derived_pullback_homology_comparison
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.flat_projection
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api
public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback

public noncomputable section

open CategoryTheory Limits MonoidalCategory Opposite
open AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image
open scoped Bicategory MonObj Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

set_option warn.classDefReducibility false in
attribute [local instance] HodgeAtoms.Stack.smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

/-- The projection pullback homology comparison for `K` of arbitrary complexity. -/
noncomputable def projectionComparisonIso {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (n : ℤ) :
    (DerivedCategory.homologyFunctor (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) n) ⋙ dmModulePullback (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩) hY (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY) ≅ dmStackDerivedPullback (groupSchemeActionProjectionPseudofunctor (splitTorusOver S (ULift.{u} (Fin r))).X ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩) hY (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY) ⋙ (DerivedCategory.homologyFunctor (DifferentialStackModules (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩).X) n) := by
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
  let Y' : StackOver S := ⟨YOver.X, YOver.toBase⟩
  let hTY := groupSchemeActionProduct_isDeligneMumford T Y' hY
  let P := (groupSchemeActionProduct T.X Y').X
  let act := trivialDmStackGroupAction T Y
  let p := groupSchemeActionProjectionPseudofunctor T.X Y'
  let RY := structureSheafCommRing YOver.X.toSchPseudofunctor
  let RP := structureSheafCommRing P.toSchPseudofunctor
  let φp := inducedEtaleRingedToposMorphism p hY hTY
  have hLim : Limits.PreservesFiniteLimits (Sheaf.modulePullback RY RP φp) :=
    (splitTorus_projection_pullback_exact r Y' hY hTY).1
  have hColim : Limits.PreservesFiniteColimits (Sheaf.modulePullback RY RP φp) :=
    (splitTorus_projection_pullback_exact r Y' hY hTY).2
  haveI := hLim
  haveI := hColim
  rw [dmModulePullback_def]
  exact (HodgeAtoms.Stack.exact_pullback_homology_comparison φp n).choose

/-- The action pullback homology comparison for `K` of arbitrary complexity. -/
noncomputable def actionComparisonIso {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (n : ℤ) :
    (DerivedCategory.homologyFunctor (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X) n) ⋙ dmModulePullback (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y).smul hY (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY) ≅ dmStackDerivedPullback (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y).smul hY (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r))) ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY) ⋙ (DerivedCategory.homologyFunctor (DifferentialStackModules (groupSchemeActionProduct (splitTorusOver S (ULift.{u} (Fin r))).X ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X, (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩).X) n) := by
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
  let Y' : StackOver S := ⟨YOver.X, YOver.toBase⟩
  let hTY := groupSchemeActionProduct_isDeligneMumford T Y' hY
  let P := (groupSchemeActionProduct T.X Y').X
  let act := trivialDmStackGroupAction T Y
  let p := groupSchemeActionProjectionPseudofunctor T.X Y'
  let RY := structureSheafCommRing YOver.X.toSchPseudofunctor
  let RP := structureSheafCommRing P.toSchPseudofunctor
  let φp := inducedEtaleRingedToposMorphism p hY hTY
  let φa := inducedEtaleRingedToposMorphism act.smul hY hTY
  have hsmul : act.smul = p := trivialDmStackGroupAction_smul_eq_proj T Y
  have hLimA : Limits.PreservesFiniteLimits (Sheaf.modulePullback RY RP φa) := by
    have e : φa = φp := congrArg (fun k => inducedEtaleRingedToposMorphism k hY hTY) hsmul
    rw [e]; exact (splitTorus_projection_pullback_exact r Y' hY hTY).1
  have hColimA : Limits.PreservesFiniteColimits (Sheaf.modulePullback RY RP φa) := by
    have e : φa = φp := congrArg (fun k => inducedEtaleRingedToposMorphism k hY hTY) hsmul
    rw [e]; exact (splitTorus_projection_pullback_exact r Y' hY hTY).2
  haveI := hLimA
  haveI := hColimA
  rw [dmModulePullback_def]
  exact (HodgeAtoms.Stack.exact_pullback_homology_comparison φa n).choose


end HodgeAtoms
