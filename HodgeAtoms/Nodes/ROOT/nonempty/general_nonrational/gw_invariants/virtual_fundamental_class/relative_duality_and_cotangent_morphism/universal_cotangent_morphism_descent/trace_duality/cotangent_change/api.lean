module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pullback_cotangent_dual
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pullback_cotangent_dual
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.etaleModuleCompIso
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.single_pullback_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.monoidal_internal_dual_comparison
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.pullback_symmetric_monoidal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.single_localization.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.etale_bidual.api

public section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory MonoidalClosed TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

universe u

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ring[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Mod[" X "]" => DifferentialStackModules X
local notation "E[" f "," hS "," hX "]" => inducedEtaleRingedToposMorphism f hS hX
local notation "Single[" X "]" => DerivedCategory.singleFunctor (Mod[X]) 0

set_option backward.isDefEq.respectTransparency false in
/-- The cotangent comparison commutes with arbitrary further derived
pullback, via the canonical degree-zero comparison maps. -/
theorem pullbackCotangentDual_comp
    {X Y Z : StackInGroupoids.{u}} (F : StackInGroupoids.Hom X Y)
    (k : StackInGroupoids.Hom Z X)
    (hY : IsDeligneMumford Y) (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)
    (Ω : Mod[Y]) :
    let PF := modulePullback.{u + 1} (Ring[Y]) (Ring[X]) E[F,hY,hX]
    let PG := modulePullback.{u + 1} (Ring[Y]) (Ring[Z]) E[k.vcomp F,hY,hZ]
    let T := (ihom Ω).obj (𝟙_ (Mod[Y]))
    letI := derivedSheafMonoidalClosedData (Ring[X])
    letI := derivedSheafMonoidalClosedData (Ring[Z])
    let K := ringedToposTotalLeftPullback _ _ E[k,hX,hZ]
    letI : K.Braided := pullback_symmetric_monoidal _ _ E[k,hX,hZ]
    let a := (etaleModuleCompIso F k hY hX hZ).inv
    let pΩ := ringedToposSinglePullbackComparison E[k,hX,hZ] 0 (PF.obj Ω) ≫
      (Single[Z]).map (a.app Ω)
    let pT := ringedToposSinglePullbackComparison E[k,hX,hZ] 0 (PF.obj T) ≫
      (Single[Z]).map (a.app T)
    ∀ (_hΩ : _root_.Flat.{u+1} (Ring[X]) (PF.obj Ω))
      (_hΩ' : _root_.Flat.{u+1} (Ring[Z]) (PG.obj Ω))
      (hT : _root_.Flat.{u+1} (Ring[X]) (PF.obj T))
      (hT' : _root_.Flat.{u+1} (Ring[Z]) (PG.obj T))
      (hD : _root_.Flat.{u+1} (Ring[X]) ((ihom (PF.obj T)).obj (𝟙_ (Mod[X]))))
      (hD' : _root_.Flat.{u+1} (Ring[Z]) ((ihom (PG.obj T)).obj (𝟙_ (Mod[Z])))),
    pΩ ≫ pullbackCotangentDual (k.vcomp F) hY hZ Ω hT' hD' ≫ (pre pT).app (𝟙_ _) =
      K.map (pullbackCotangentDual F hY hX Ω hT hD) ≫
        monoidalInternalDualComparison K ((Single[X]).obj (PF.obj T)) := by
  intro PF PG T K a pΩ pT hΩ hΩ' hT hT' hD hD'
  let : PF.Monoidal := modulePullbackMonoidal _ _ E[F,hY,hX]
  let : PG.Monoidal := modulePullbackMonoidal _ _ E[k.vcomp F,hY,hZ]
  let u : PF.obj Ω ⟶ (ihom (PF.obj T)).obj (𝟙_ (Mod[X])) :=
    TauCeti.doubleDualMap (PF.obj Ω) ≫ (pre (monoidalInternalDualComparison PF Ω)).app _
  let v : PG.obj Ω ⟶ (ihom (PG.obj T)).obj (𝟙_ (Mod[Z])) :=
    TauCeti.doubleDualMap (PG.obj Ω) ≫ (pre (monoidalInternalDualComparison PG Ω)).app _
  exact singleDual_pullback_of_pairing (Ring[X]) (Ring[Z]) E[k,hX,hZ]
    hT hΩ hT' hΩ' hD hD' (a.app T) (a.app Ω) u v (etalePullbackBidual_comp F k hY hX hZ Ω)

end HodgeAtoms.Stack
