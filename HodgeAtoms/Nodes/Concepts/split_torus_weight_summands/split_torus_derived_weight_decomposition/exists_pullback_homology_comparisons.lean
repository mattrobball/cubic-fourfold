module

public meta import HodgeAtoms.Blueprint.Attr

public import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_derived_weight_decomposition
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_curve_index_resolution.derived_pullback_homology_comparison
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.split_torus_projection_formula_public.splitTorusDerivedProjectionIsIso.flat_projection
import HodgeAtoms.Nodes.Concepts.split_torus_weight_summands.trivial_coherent_action_public.trivialDmStackGroupAction.api
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.api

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

/-- The two pullback homology comparisons (projection and action), each satisfying the
derived pullback homology comparison condition. The action comparison is transported
from the projection comparison along the triviality of the action. -/
theorem exists_pullback_homology_comparisons {S : Scheme.{u}} (r : ℕ)
    (Y : StackInGroupoidsOn.{u + 1, u, u, u + 1} (Scheme.fppfTopology.over S))
    (hY : IsDeligneMumford (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)
    (n : ℤ)
    {K : DerivedCategory.{u + 1}
      (DifferentialStackModules (StackOver.ofSlice Y.val Y.property.1 Y.property.2).X)}
    (_desc : EquivariantActionGroupoidDescent S (splitTorusOver S (ULift.{u} (Fin r))).X hY
      (trivialDmStackGroupAction (splitTorusOver S (ULift.{u} (Fin r))) Y) K
      (groupSchemeActionProduct_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (groupSchemeActionProduct
        (splitTorusOver S (ULift.{u} (Fin r))).X
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩).X)
      (groupSchemeActionTriple_isDeligneMumford (splitTorusOver S (ULift.{u} (Fin r)))
        ⟨(StackOver.ofSlice Y.val Y.property.1 Y.property.2).X,
         (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase⟩ hY)
      (HodgeAtoms.Stack.smallEtaleHasDerivedCategory (tripDom (S := S)
        (G := (splitTorusOver S (ULift.{u} (Fin r))).X)
        (StackOver.ofSlice Y.val Y.property.1 Y.property.2).toBase))) :
    let T := splitTorusOver S (ULift.{u} (Fin r))
    let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
    let Y' : StackOver S := ⟨YOver.X, YOver.toBase⟩
    let hTY := groupSchemeActionProduct_isDeligneMumford T Y' hY
    let P := (groupSchemeActionProduct T.X Y').X
    let act := trivialDmStackGroupAction T Y
    let p := groupSchemeActionProjectionPseudofunctor T.X Y'
    let HX := DerivedCategory.homologyFunctor (DifferentialStackModules YOver.X) n
    let HP := DerivedCategory.homologyFunctor (DifferentialStackModules P) n
    ∃ (ep : HX ⋙ dmModulePullback p hY hTY ≅ dmStackDerivedPullback p hY hTY ⋙ HP)
      (ea : HX ⋙ dmModulePullback act.smul hY hTY ≅ dmStackDerivedPullback act.smul hY hTY ⋙ HP),
      HodgeAtoms.Stack.IsDerivedPullbackHomologyComparison.{u + 1} (inducedEtaleRingedToposMorphism p hY hTY) n
        (by simpa only [HX, HP, dmModulePullback, dmStackDerivedPullback] using ep) ∧
      HodgeAtoms.Stack.IsDerivedPullbackHomologyComparison.{u + 1} (inducedEtaleRingedToposMorphism act.smul hY hTY) n
        (by simpa only [HX, HP, dmModulePullback, dmStackDerivedPullback] using ea) := by
  let T := splitTorusOver S (ULift.{u} (Fin r))
  let YOver := StackOver.ofSlice Y.val Y.property.1 Y.property.2
  let Y' : StackOver S := ⟨YOver.X, YOver.toBase⟩
  let hTY := groupSchemeActionProduct_isDeligneMumford T Y' hY
  let P := (groupSchemeActionProduct T.X Y').X
  let act := trivialDmStackGroupAction T Y
  let p := groupSchemeActionProjectionPseudofunctor T.X Y'
  let HX := DerivedCategory.homologyFunctor (DifferentialStackModules YOver.X) n
  let HP := DerivedCategory.homologyFunctor (DifferentialStackModules P) n
  let RY := structureSheafCommRing YOver.X.toSchPseudofunctor
  let RP := structureSheafCommRing P.toSchPseudofunctor
  let φp := inducedEtaleRingedToposMorphism p hY hTY
  let φa := inducedEtaleRingedToposMorphism act.smul hY hTY
  have hsmul : act.smul = p := trivialDmStackGroupAction_smul_eq_proj T Y
  obtain ⟨hLim, hColim⟩ := splitTorus_projection_pullback_exact r Y' hY hTY
  haveI : Limits.PreservesFiniteLimits
      (Sheaf.modulePullback RY RP φp) := hLim
  haveI : Limits.PreservesFiniteColimits
      (Sheaf.modulePullback RY RP φp) := hColim
  haveI : Limits.PreservesFiniteLimits
      (Sheaf.modulePullback RY RP φa) := by
    have e : φa = φp := congrArg (fun k => inducedEtaleRingedToposMorphism k hY hTY) hsmul
    rw [e]; exact hLim
  haveI : Limits.PreservesFiniteColimits
      (Sheaf.modulePullback RY RP φa) := by
    have e : φa = φp := congrArg (fun k => inducedEtaleRingedToposMorphism k hY hTY) hsmul
    rw [e]; exact hColim
  obtain ⟨epRAW, hep⟩ := HodgeAtoms.Stack.exact_pullback_homology_comparison φp n
  obtain ⟨eaRAW, hea⟩ := HodgeAtoms.Stack.exact_pullback_homology_comparison φa n
  let ep : HX ⋙ dmModulePullback p hY hTY ≅ dmStackDerivedPullback p hY hTY ⋙ HP := by
    rw [dmModulePullback_def]; exact epRAW
  let ea : HX ⋙ dmModulePullback act.smul hY hTY ≅ dmStackDerivedPullback act.smul hY hTY ⋙ HP := by
    rw [dmModulePullback_def]; exact eaRAW
  have hep' : HodgeAtoms.Stack.IsDerivedPullbackHomologyComparison.{u + 1} φp n
      (by simpa only [HX, HP, dmModulePullback, dmStackDerivedPullback] using ep) := by
    set X := by simpa only [HX, HP, dmModulePullback, dmStackDerivedPullback] using ep with _hX
    have heq : X = epRAW := by
      rw [_hX]
      apply heq_iff_eq.mp
      simp only [eq_mpr_eq_cast, eq_mp_eq_cast]
      exact (cast_heq _ ep).trans (cast_heq _ epRAW)
    rw [heq]
    exact hep
  have hea' : HodgeAtoms.Stack.IsDerivedPullbackHomologyComparison.{u + 1} φa n
      (by simpa only [HX, HP, dmModulePullback, dmStackDerivedPullback] using ea) := by
    set Y := by simpa only [HX, HP, dmModulePullback, dmStackDerivedPullback] using ea with _hY2
    have heq : Y = eaRAW := by
      rw [_hY2]
      apply heq_iff_eq.mp
      simp only [eq_mpr_eq_cast, eq_mp_eq_cast]
      exact (cast_heq _ ea).trans (cast_heq _ eaRAW)
    rw [heq]
    exact hea
  exact ⟨ep, ea, by convert hep' using 2 <;> rfl, by convert hea' using 2 <;> rfl⟩

end HodgeAtoms
