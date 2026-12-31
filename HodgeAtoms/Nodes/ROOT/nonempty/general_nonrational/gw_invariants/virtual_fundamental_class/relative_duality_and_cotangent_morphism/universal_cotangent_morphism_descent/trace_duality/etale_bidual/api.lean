module

public import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import all HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback
import HodgeAtoms.Nodes.Concepts.dm_stack_action_pullbacks_public.dmModulePullback.comp_etale.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pullback_cotangent_dual
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal.child7_module_braided
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.bidual_pairing

public section

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory MonoidalClosed TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX

set_option backward.isDefEq.respectTransparency false

variable {X Y Z : StackInGroupoids.{u}} (F : StackInGroupoids.Hom X Y)
  (k : StackInGroupoids.Hom Z X)
  (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)

unseal dmModulePullback in
/-- The inverse étale composition comparison is the monoidal composition
map of the canonical module pullback functors. -/
theorem etaleModuleCompIso_inv_isMonoidal :
    letI := modulePullbackMonoidal (Ring[Y]) (Ring[X]) E[F,hY,hX]
    letI := modulePullbackMonoidal (Ring[X]) (Ring[Z]) E[k,hX,hZ]
    letI := modulePullbackMonoidal (Ring[Y]) (Ring[Z]) E[k.vcomp F,hY,hZ]
    NatTrans.IsMonoidal (etaleModuleCompIso F k hY hX hZ).inv := by
  let := modulePullbackMonoidal (Ring[Y]) (Ring[X]) E[F,hY,hX]
  let := modulePullbackMonoidal (Ring[X]) (Ring[Z]) E[k,hX,hZ]
  let := modulePullbackMonoidal (Ring[Y]) (Ring[Z]) E[k.vcomp F,hY,hZ]
  change NatTrans.IsMonoidal (etaleModuleCompIso F k hY hX hZ).symm.hom
  rw [← dmModulePullbackComp_eq_etaleModuleCompIso]
  exact (dmModulePullbackComp_exists k F hZ hX hY).choose_spec.1

/-- The sheaf-level map used in the cotangent comparison is compatible
with arbitrary further étale-topos pullback. -/
theorem etalePullbackBidual_comp (Ω : Mod[Y]) :
    let PF := modulePullback.{u + 1} (Ring[Y]) (Ring[X]) E[F,hY,hX]
    let PK := modulePullback.{u + 1} (Ring[X]) (Ring[Z]) E[k,hX,hZ]
    let PG := modulePullback.{u + 1} (Ring[Y]) (Ring[Z]) E[k.vcomp F,hY,hZ]
    letI : PF.Monoidal := modulePullbackMonoidal _ _ E[F,hY,hX]
    letI : PK.Monoidal := modulePullbackMonoidal _ _ E[k,hX,hZ]
    letI : PG.Monoidal := modulePullbackMonoidal _ _ E[k.vcomp F,hY,hZ]
    let a := (etaleModuleCompIso F k hY hX hZ).inv
    let T := (ihom Ω).obj (𝟙_ (Mod[Y]))
    a.app Ω ≫ (TauCeti.doubleDualMap (PG.obj Ω) ≫
        (pre (monoidalInternalDualComparison PG Ω)).app (𝟙_ (Mod[Z]))) ≫
      (pre (a.app T)).app (𝟙_ (Mod[Z])) =
    PK.map (TauCeti.doubleDualMap (PF.obj Ω) ≫
        (pre (monoidalInternalDualComparison PF Ω)).app (𝟙_ (Mod[X]))) ≫
      monoidalInternalDualComparison PK (PF.obj T) := by
  intro PF PK PG a T
  let : PF.Monoidal := modulePullbackMonoidal _ _ E[F,hY,hX]
  let : PK.Monoidal := modulePullbackMonoidal _ _ E[k,hX,hZ]
  let : PG.Monoidal := modulePullbackMonoidal _ _ E[k.vcomp F,hY,hZ]
  have : NatTrans.IsMonoidal a := etaleModuleCompIso_inv_isMonoidal F k hY hX hZ
  exact pullbackBidual_comp PF PK PG a Ω
    (modulePullbackBraided _ _ E[k,hX,hZ] (PF.obj T) (PF.obj Ω))

end HodgeAtoms
