module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.source_site_pullbacks
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.stable_map_pushforward
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.smooth_target_tangent_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison.TraceKernel.bundle_projection
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.presentation_independence_affine_clause_chart_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.NodalTraceDescentSystem
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.smooth_target_relative_differential.smooth_comparison.singlePullbackIsIsoOfFiniteLocallyFree

public section
namespace HodgeAtoms.Stack
open CategoryTheory CategoryTheory.Sheaf MonoidalCategory AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

attribute [local instance] HasDerivedCategory.standard _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor
set_option backward.isDefEq.respectTransparency false
local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "Der[" X "]" => DerivedCategory (DifferentialStackModules X)

/-- The pulled tangent satisfies projection on the curve and on every DM base change. -/
theorem traceKernel_tangent_projection
    (Y : SmoothProjectiveComplexVariety)
    {U M : StackInGroupoids.{0}} (π : StackInGroupoids.Hom U M)
    (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hY : IsDeligneMumford (schemeStack Y.scheme))
    (hS : IsDeligneMumford (schemeStack (Spec (.of ℂ))))
    (F : StackInGroupoids.Hom U (schemeStack Y.scheme))
    (hc : hasAffineNodalSchemeCharts π) {tr : SchemeNodalTraceFamily.{0}}
    (system : NodalTraceDescentSystem tr) :
    let Y' := schemeStack Y.scheme
    let Ω := (sheafDifferentialPair
      (inducedEtaleRingedToposMorphism (schemeStackMap Y.structureMap) hS hY).structureMap).1
    let Ω₀ := (DerivedCategory.singleFunctor (DifferentialStackModules Y') 0).obj Ω
    letI := derivedSheafMonoidalClosedData (Ret[Y'])
    let V := (dmStackDerivedPullback F hY hU).obj ((ihom Ω₀).obj (𝟙_ Der[Y']))
    (∀ K : Der[M], (∃ n : ℤ, K.IsLE n) →
      (∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj K).IsQuasicoherent) →
      IsIso ((canonicalProjectionMorphism (Ret[M]) (Ret[U])
        (inducedEtaleRingedToposMorphism π hM hU)).1 V K)) ∧
    ∀ (X : StackInGroupoids.{0}) (g : StackInGroupoids.Hom X M)
      (hX : IsDeligneMumford X) (hD : IsDeligneMumford (twoFibreProductStack π g)),
      let D := twoFibreProductStack π g
      let r : StackInGroupoids.Hom D U := TauCeti.Stack.twoFiberProduct.fst π g
      let t : StackInGroupoids.Hom D X := TauCeti.Stack.twoFiberProduct.snd π g
      ∀ J : Der[X], (∃ n : ℤ, J.IsLE n) →
        (∀ i : ℤ, ((DerivedCategory.homologyFunctor _ i).obj J).IsQuasicoherent) →
        IsIso ((canonicalProjectionMorphism (Ret[X]) (Ret[D])
          (inducedEtaleRingedToposMorphism t hX hD)).1
          ((dmStackDerivedPullback r hU hD).obj V) J) := by
  intro Y' Ω Ω₀ V
  have sm : Smooth Y.structureMap := Y.smooth
  obtain ⟨⟨e⟩, hTY⟩ := smoothTargetTangentSingleAndFiniteLocallyFree Y.structureMap hY hS
  let TY := (ihom Ω).obj (𝟙_ (DifferentialStackModules Y'))
  let closedY := derivedSheafMonoidalClosedData (Ret[Y'])
  let ad := ihom.adjunction Ω₀
  let ad' := letI := (derivedSheafMonoidalClosed (Ret[Y'])).some; ihom.adjunction Ω₀
  let u := (Adjunction.rightAdjointUniq ad ad').app (𝟙_ Der[Y'])
  have pbY := etaleSite_hasPullbacks Y'.toSchPseudofunctor
  have pbU := etaleSite_hasPullbacks U.toSchPseudofunctor
  let φ := inducedEtaleRingedToposMorphism F hY hU
  let N := (modulePullback (Ret[Y']) (Ret[U]) φ).obj TY
  have hN := modulePullback_isFiniteLocallyFree φ TY hTY
  have := singlePullbackIsIsoOfFiniteLocallyFree (Ret[Y']) (Ret[U]) φ TY hTY
  let v : V ≅ (DerivedCategory.singleFunctor _ 0).obj N :=
    (dmStackDerivedPullback F hY hU).mapIso (u ≪≫ e.symm) ≪≫
      asIso (ringedToposSinglePullbackComparison φ 0 TY)
  refine ⟨nodalBundleProjectionIso π hU hM hc N hN V v, ?_⟩
  intro X g hX hD D r t
  let ψ := inducedEtaleRingedToposMorphism r hU hD
  let N' := (modulePullback (Ret[U]) (Ret[D]) ψ).obj N
  have hN' := modulePullback_isFiniteLocallyFree ψ N hN
  have := singlePullbackIsIsoOfFiniteLocallyFree (Ret[U]) (Ret[D]) ψ N hN
  let Lr := dmStackDerivedPullback r hU hD
  let v' : Lr.obj V ≅ (DerivedCategory.singleFunctor _ 0).obj N' :=
    Lr.mapIso v ≪≫ asIso (ringedToposSinglePullbackComparison ψ 0 N)
  exact nodalBundleProjectionIso t hD hX (system.closed π g hU hM hX hc).2 N' hN' (Lr.obj V) v'

end HodgeAtoms.Stack
