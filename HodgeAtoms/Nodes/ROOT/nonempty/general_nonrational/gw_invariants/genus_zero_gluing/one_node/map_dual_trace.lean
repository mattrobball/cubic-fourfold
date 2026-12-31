module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.nodal_duality_on_composite_scheme_tests
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.pullback_cotangent_trace_duality
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.universal_curve_evaluations_and_forgetting
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_derived_module_equivalence
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.perfect_dual_etale_fppf_comparison.etale_locally_perfect
public import TauCeti.AlgebraicGeometry.Stack.TwoFiberProduct
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.etale_trace_unfold.api
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.trace_iso_transport
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.scheme_trace_vector_bundle_duality_public.traceDualityMorphism
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.closed_monoidal_trace_bijective.api
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.universal_cotangent_morphism_composite_public.etaleDerivedTensorUnitIso

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_duality_vector_bundle.representable_nodal_duality_descent.api
import HodgeAtoms.Nodes.«def».stack_layer.representable_with.api

public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory MonoidalClosed
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "D[" X "]" => DerivedCategory (DifferentialStackModules X)
local notation "S0[" X "]" => DerivedCategory.singleFunctor (DifferentialStackModules X) 0
local notation "S1[" X "]" => DerivedCategory.singleFunctor (DifferentialStackModules X) (-1)

/-- Postcomposing the trace in a trace-duality morphism postcomposes its value by the internal
homomorphism map. -/
theorem traceDualityMorphism_comp_trace {A B : Type*} [Category A] [Category B]
    [MonoidalCategory A] [MonoidalCategory B] [BraidedCategory B] [MonoidalClosed B]
    {L : B ⥤ A} {R : A ⥤ B} (adj : L ⊣ R) [L.OplaxMonoidal] {X T E : A} {U U' : B}
    (ev : T ⊗ X ⟶ E) (tr : R.obj E ⟶ U) (a : U ⟶ U') :
    HodgeAtoms.traceDualityMorphism adj ev (tr ≫ a) =
      HodgeAtoms.traceDualityMorphism adj ev tr ≫ (ihom (R.obj X)).map a := by
  apply ((ihom.adjunction (R.obj X)).homEquiv (R.obj T) U').symm.injective
  rw [HodgeAtoms.traceDualityMorphism_uncurry, Adjunction.homEquiv_naturality_right_symm,
    HodgeAtoms.traceDualityMorphism_uncurry]
  simp only [Category.assoc]

/-- For a proper flat family of nodal curves and a finite locally free coefficient `V`, the
trace-duality morphism for `V` against the descended nodal trace, composed with the tensor-unit
comparison, is an isomorphism. -/
theorem exists_dual_traceDuality_isIso {U M : StackInGroupoids.{0}}
    (π : StackInGroupoids.Hom U M) (hU : IsDeligneMumford U) (hM : IsDeligneMumford M)
    (hcompactU : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology U))
    (hcompactM : @CompactSpace _ (dmFiniteTypeProperStacks.pointsTopology M))
    (hdiagU : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal U)
    (hdiagM : dmFiniteTypeProperStacks.HasQuasiCompactAndQuasiSeparatedDiagonal M)
    (hproper : IsProperStack π)
    (hflat : IsRepresentableWith (HoldsViaSome @Flat) π)
    (hfp : IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) π)
    (hchart : ∃ V : NodalSchemeChart π,
      IsRepresentableWith (HoldsViaSome @Etale) V.toBase ∧
      IsRepresentableWith (HoldsViaSome @Surjective) V.toBase)
    (tr : SchemeNodalTraceFamily.{0}) (hnorm : IsNormalizedSchemeTraceFamily tr)
    (system : NodalTraceDescentSystem tr) (hc : hasAffineNodalSchemeCharts π)
    {Vmod : DifferentialStackModules U}
    (hfinVmod : SheafOfModules.isFiniteLocallyFree
      (TauCeti.SheafOfModules.ringCatSheaf (Ret[U])) Vmod)
    {V : D[U]} (eV : V ≅ (S0[U]).obj Vmod) :
    letI := derivedSheafMonoidalClosedData (Ret[M])
    letI := derivedSheafMonoidalClosedData (Ret[U])
    letI : (CategoryTheory.Sheaf.ringedToposTotalLeftPullback (Ret[M]) (Ret[U])
        (inducedEtaleRingedToposMorphism π hM hU)).Braided :=
      pullback_symmetric_monoidal (Ret[M]) (Ret[U]) (inducedEtaleRingedToposMorphism π hM hU)
    IsIso (HodgeAtoms.traceDualityMorphism
      (derivedPullbackDirectImageAdjunction _ _
        (inducedEtaleRingedToposMorphism π hM hU)).derivedAdj
      (traceEvalPair V ((S1[U]).obj (system.descent π hU hM hc).data.line))
      ((system.descent π hU hM hc).data.trace ≫ (etaleDerivedTensorUnitIso M).inv)) := by
  letI := derivedSheafMonoidalClosedData (Ret[M])
  letI := derivedSheafMonoidalClosedData (Ret[U])
  letI : (CategoryTheory.Sheaf.ringedToposTotalLeftPullback (Ret[M]) (Ret[U])
      (inducedEtaleRingedToposMorphism π hM hU)).Braided :=
    pullback_symmetric_monoidal (Ret[M]) (Ret[U]) (inducedEtaleRingedToposMorphism π hM hU)
  obtain ⟨W,het,hsurj⟩ := hchart
  have hf : IsRepresentableWith (fun _ _ _ => True) π := by
    obtain ⟨h₁,h₂,H⟩ := (isRepresentableWith_iff _).mp hflat
    refine (isRepresentableWith_iff _).mpr ⟨h₁,h₂,fun T t => ?_⟩
    obtain ⟨R,_⟩ := H T t
    exact ⟨R,trivial⟩
  have h2 : IsIso (etaleNodalTraceDuality π hU hM ((S0[U]).obj Vmod)
      ((S1[U]).obj (system.descent π hU hM hc).data.line)
      (system.descent π hU hM hc).data.trace) :=
    nodalBundleTraceChart hU hM hf W het hsurj tr hnorm (system.descent π hU hM hc).data Vmod hfinVmod
  have h3 : IsIso (etaleNodalTraceDuality π hU hM V
      ((S1[U]).obj (system.descent π hU hM hc).data.line)
      (system.descent π hU hM hc).data.trace) :=
    etaleNodalTraceDuality_isIso_of_iso π hU hM eV _ _ h2
  rw [etaleNodalTraceDuality_eq_traceDualityMorphism] at h3
  haveI := h3
  rw [traceDualityMorphism_comp_trace]
  infer_instance

end HodgeAtoms.Stack
