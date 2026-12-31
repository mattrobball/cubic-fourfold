module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.witness_bundle
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_excess_top_chern.cone_chart_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.rational_chow_zero_section_gysin.api

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

/-- A normalized cone in the same bundle giving the same virtual class has the same fundamental Chow class in the degree used by deformation specialization. -/
theorem coneSpecialization_coneClass
    {K : Type} [Field K] {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (hE : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀)
    (D : ClosedSubstack hE.V₁.total)
    (h : behrendFantechiVirtualClass hX hB p E hE =
      coneChartZeroSectionClass X hX r₁ hE.M₁ hE.V₁ hE.bundle_geometry.1
        hE.bundle_geometry.2.1 hE.bundle_geometry.2.2.1 D (b + (r₀ : ℤ) - r₁)) :
    let V : StackOver (Spec (CommRingCat.of K)) := ⟨hE.V₁.total, hE.V₁.proj.vcomp X.toBase⟩
    let C : ClosedSubstack V.X := cast (congrArg (fun Y => ClosedSubstack (StackOver.X Y))
      hE.bundleEq) (hE.presentation.cone.subcone.inverseImage hE.presentation.quotient.left)
    ∀ d : ℤ, d = b + (r₀ : ℤ) →
      closedSubstackFundamentalChowClass V hE.bundle_geometry.1 C d =
        closedSubstackFundamentalChowClass V hE.bundle_geometry.1 D d := by
  intro V C d hd
  rw [behrendFantechiVirtualClass_eq_coneChart hX hB p E hE hE.bundle_geometry.1
      hE.bundle_geometry.2.1 hE.bundle_geometry.2.2.1, coneChartZeroSectionClass_eq,
      coneChartZeroSectionClass_eq, rationalChowZeroSectionGysin_def] at h
  rw [show d = b + (r₀ : ℤ) - r₁ + r₁ by omega]
  exact LinearEquiv.injective _ h

end HodgeAtoms.Stack
