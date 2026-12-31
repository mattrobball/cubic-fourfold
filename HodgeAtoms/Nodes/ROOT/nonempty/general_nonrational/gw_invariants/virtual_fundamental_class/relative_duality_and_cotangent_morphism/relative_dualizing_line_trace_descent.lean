module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_trace_on_composite_scheme_tests
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.stable_map_projection_nodal_inputs
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_trace_composite_test_compatibility
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.stable_map_universal_square_with.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.nodal_line_trace_atlas_descent_public.nodalLineTraceAtlasDescent
public import HodgeAtoms.Nodes.«def».stack_layer.proper_stack_hom
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.definition_bundle_public.dmFiniteTypeProperStacks

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack HodgeAtoms.SchemeEtaleZariski
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

/-- Nodal duality descent for scheme-making étale atlases, together with its application to
the tautological stable-map projection and to the pullbacks induced by tests of the fixed
prestable-curve stack. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent"]
theorem relativeDualizingLineTraceDescent :
    (∀ {X S : StackInGroupoids.{u}} (f : StackInGroupoids.Hom X S)
      (hX : IsDeligneMumford X) (hS : IsDeligneMumford S)
      (hXqc : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology X))
      (hSqc : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology S))
      (hXqs : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal X)
      (hSqs : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal S)
      (hproper : IsProperStack f)
      (hflat : IsRepresentableWith (HoldsViaSome @Flat) f)
      (hfp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) f)
      (hAtlas : ∃ A : NodalSchemeChart f,
        IsRepresentableWith (HoldsViaSome @Etale) A.toBase ∧
        IsRepresentableWith (HoldsViaSome @Surjective) A.toBase),
      hasAffineNodalSchemeCharts f ∧
      (∃ tr : SchemeNodalTraceFamily.{u}, IsNormalizedSchemeTraceFamily tr) ∧
      (∀ tr : SchemeNodalTraceFamily.{u}, IsNormalizedSchemeTraceFamily tr →
        Nonempty (NodalTraceDescentSystem tr))) ∧
    (∀ (Y : SmoothProjectiveComplexVariety) (n : ℕ)
      (β : AlgebraicTopology.Singular.IntegralSingularHomology 2 (ComplexPoint Y.over)),
      stableMapUniversalSquareWith Y n β (some (fun {B C} p q =>
        let M := (stableMapDMRealization Y n β).X
        let U := twoFibreProductStack p q
        let π : StackInGroupoids.Hom U M := TauCeti.Stack.twoFiberProduct.fst p q
        ∃ (hU : IsDeligneMumford U) (hM : IsDeligneMumford M),
          @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology U) ∧
          @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology M) ∧
          dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal U ∧
          dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal M ∧
          IsProperStack π ∧ IsRepresentableWith (HoldsViaSome @Flat) π ∧
          IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) π ∧
          (∃ A : NodalSchemeChart π,
            IsRepresentableWith (HoldsViaSome @Etale) A.toBase ∧
            IsRepresentableWith (HoldsViaSome @Surjective) A.toBase) ∧
          ∃ (tr : SchemeNodalTraceFamily.{0}) (D : NodalTraceDescentSystem tr)
            (hc : hasAffineNodalSchemeCharts π),
            IsNormalizedSchemeTraceFamily tr ∧ nodalTraceOnCompositeSchemeTests π p hU hM hc D))) := by
  constructor
  · exact nodalLineTraceAtlasDescent
  · intro Y n β
    have geometry := stableMapProjectionNodalInputs Y n β
    rw [stableMapUniversalSquareWith_eq] at geometry ⊢
    obtain ⟨p₀, forget, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, bCurve, ib, ip, iq,
      incM, incB, incC, hM, hB, hC, faithful, representable, flat, homSpace, comparison,
      hBalg, hU, hM', hUqc, hMqc, hUqs, hMqs, hproper, hflat, hfp, hAtlas⟩ := geometry
    refine ⟨p₀, forget, hBG, hBS, hCG, hCS, iM, iB, iC, p, q, bCurve, ib, ip, iq,
      incM, incB, incC, hM, hB, hC, faithful, representable, flat, homSpace, comparison, ?_⟩
    refine ⟨hU, hM', hUqc, hMqc, hUqs, hMqs, hproper, hflat, hfp, hAtlas, ?_⟩
    obtain ⟨hc, ⟨tr, hNorm⟩, hSystems⟩ :=
      nodalLineTraceAtlasDescent _ hU hM' hUqc hMqc hUqs hMqs hproper hflat hfp hAtlas
    obtain ⟨D⟩ := hSystems tr hNorm
    exact ⟨tr, D, hc, hNorm,
      nodalTraceCompositeTestCompatibility _ _ hU hM' hBalg hc D⟩

end HodgeAtoms
