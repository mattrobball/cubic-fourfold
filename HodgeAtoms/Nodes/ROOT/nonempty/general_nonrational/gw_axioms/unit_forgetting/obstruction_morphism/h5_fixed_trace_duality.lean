module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.obstruction_morphism.h5_fixed_arrows
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.trace_duality.descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.universal_cotangent_morphism_descent.square.trace_iso_transport
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.etale_trace_unfold.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.virtual_class_unique.pullback_shift_single
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.local_presentation_identification_theta.theta_square3.module_pullback_preserves_finite_locally_free
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.obstruction_group_identification.nodal_scheme_charts_proper_flat_fp

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf MonoidalCategory
open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance] smallEtaleHasDerivedCategory _root_.Child1
attribute [local instance] derived_monoidal_structure derived_symmetric_monoidal_tensor

local notation "Ret[" X "]" => structureSheafCommRing (StackInGroupoids.toSchPseudofunctor X)
local notation "D[" X "]" =>
  DerivedCategory (DifferentialStackModules X)


local notation "Mod[" X "]" => DifferentialStackModules X
local notation "Oet[" X "]" => ringCatSheaf (Ret[X])


/-- The properties needed for the affine trace theorem follow on the same charts. -/
theorem forgettingNodalProperties {P M : StackInGroupoids.{0}} (p : StackInGroupoids.Hom P M)
    (hP : IsDeligneMumford P) (hM : IsDeligneMumford M) (hc : hasAffineNodalSchemeCharts p) :
    IsProperStack p ∧ IsRepresentableWith (HoldsViaSome @AlgebraicGeometry.Flat) p ∧
      IsRepresentableWith (HoldsViaSome @LocallyOfFinitePresentation) p := by
  obtain ⟨hp,h⟩ := nodalSchemeCharts_proper_flat_fp p hP hM hc
  refine ⟨hp, ⟨h.1,h.2.1, fun T t => ?_⟩, ⟨h.1,h.2.1, fun T t => ?_⟩⟩
  · obtain ⟨R,E,hf⟩ := h.2.2 T t
    exact ⟨R,E,hf.1⟩
  · obtain ⟨R,E,hf⟩ := h.2.2 T t
    exact ⟨R,E,hf.2⟩

/-- Duality for the specified affine trace on a single vector bundle up to isomorphism. -/
theorem forgettingFixedTraceDuality {P M : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom P M)
    (base : StackInGroupoids.Hom M (schemeStack (Spec (CommRingCat.of ℂ))))
    (hP : IsDeligneMumford P) (hM : IsDeligneMumford M)
    (hc : hasAffineNodalSchemeCharts p)
    {tr : SchemeNodalTraceFamily.{0}} (ht : IsNormalizedSchemeTraceFamily tr)
    (system : NodalTraceDescentSystem tr)
    (V : Mod[P]) (hV : SheafOfModules.isFiniteLocallyFree (Oet[P]) V)
    (A : D[P]) (e : A ≅ (DerivedCategory.singleFunctor (Mod[P]) 0).obj V) :
    let D' := (system.descent p hP hM hc).data
    let K := (DerivedCategory.singleFunctor (Mod[P]) (-1)).obj D'.line
    let ap : dmStackDerivedPullback p hM hP ⊣ unboundedTotalDirectImage (inducedEtaleRingedToposMorphism p hM hP) := (derivedPullbackDirectImageAdjunction (Ret[M]) (Ret[P])
        (inducedEtaleRingedToposMorphism p hM hP)).derivedAdj
    letI := derivedSheafMonoidalClosedData (Ret[M])
    letI := derivedSheafMonoidalClosedData (Ret[P])
    letI : (dmStackDerivedPullback p hM hP).Braided :=
      pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism p hM hP)
    IsIso (traceDualityMorphism ap (traceEvalPair A K) D'.trace) := by
  intro D' K ap
  obtain ⟨hp,hf,hl⟩ := forgettingNodalProperties p hP hM hc
  have h := HodgeAtoms.nodalSingleTrace_isIso_of_affineCharts p base hP hM hp hf hl hc tr ht system V hV
  have hi := HodgeAtoms.etaleNodalTraceDuality_isIso_of_iso p hP hM e K D'.trace h
  rw [etaleNodalTraceDuality_eq_traceDualityMorphism] at hi
  exact hi

/-- Duality for the specified affine trace on a pulled single vector bundle. -/
theorem forgettingPullbackTraceDuality {P M Q : StackInGroupoids.{0}}
    (p : StackInGroupoids.Hom P M)
    (base : StackInGroupoids.Hom M (schemeStack (Spec (CommRingCat.of ℂ))))
    (hP : IsDeligneMumford P) (hM : IsDeligneMumford M)
    (hc : hasAffineNodalSchemeCharts p)
    {tr : SchemeNodalTraceFamily.{0}} (ht : IsNormalizedSchemeTraceFamily tr)
    (system : NodalTraceDescentSystem tr)
    (ρ : StackInGroupoids.Hom P Q) (hQ : IsDeligneMumford Q)
    (V : Mod[Q]) (hV : SheafOfModules.isFiniteLocallyFree (Oet[Q]) V) :
    let A := (dmStackDerivedPullback ρ hQ hP).obj ((DerivedCategory.singleFunctor (Mod[Q]) 0).obj V)
    let D' := (system.descent p hP hM hc).data
    let K := (DerivedCategory.singleFunctor (Mod[P]) (-1)).obj D'.line
    let ap : dmStackDerivedPullback p hM hP ⊣ unboundedTotalDirectImage (inducedEtaleRingedToposMorphism p hM hP) := (derivedPullbackDirectImageAdjunction (Ret[M]) (Ret[P])
        (inducedEtaleRingedToposMorphism p hM hP)).derivedAdj
    letI := derivedSheafMonoidalClosedData (Ret[M])
    letI := derivedSheafMonoidalClosedData (Ret[P])
    letI : (dmStackDerivedPullback p hM hP).Braided :=
      pullback_symmetric_monoidal _ _ (inducedEtaleRingedToposMorphism p hM hP)
    IsIso (traceDualityMorphism ap (traceEvalPair A K) D'.trace) := by
  obtain ⟨e⟩ := dmStackDerivedPullback_single_iso ρ hQ hP V hV 0
  have hW := HodgeAtoms.modulePullback_preserves_isFiniteLocallyFree (Ret[Q]) (Ret[P])
    (inducedEtaleRingedToposMorphism ρ hQ hP) V hV
  exact forgettingFixedTraceDuality p base hP hM hc ht system _ hW _ e

end HodgeAtoms.Stack
