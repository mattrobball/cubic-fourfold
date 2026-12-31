module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.witness_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.rational_chow_zero_section_gysin.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_excess_top_chern.cone_chart_api.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

/-- Recognize a virtual class on the original marked presentation without
transporting its cone to a different total space. -/
theorem bigJFixed_bundle_cycle {K : Type} [Field K]
    {X B : StackOver (Spec (CommRingCat.of K))} {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (H : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀) :
    let a := b + (r₀ : ℤ) - r₁
    let G := H.presentation
    ∀ α : rationalChowGroup X.X a,
      α = behrendFantechiVirtualClass hX hB p E H ↔
      rationalChowFlatPullback G.bundleDM hX G.projection G.projectionFlat r₁ G.projectionDim a α =
        closedSubstackFundamentalChowClass G.bundle G.bundleDM
          (G.cone.subcone.inverseImage G.quotient.left) (a + r₁) := by
  intro a G α
  let V : StackOver (Spec (CommRingCat.of K)) := ⟨H.V₁.total, H.V₁.proj.vcomp X.toBase⟩
  let π : StackOver.Hom V X := Over.homMk H.V₁.proj rfl
  obtain ⟨hV, hf, hd, _⟩ := H.bundle_geometry hX hB p E
  have transport (U : StackOver (Spec (CommRingCat.of K))) (hU : IsSeparatedDMFiniteType U)
      (j : StackOver.Hom U X) (fj : IsFlatMorphismDMStacks j.left)
      (dj : IsPureRelativeDimensionDMStacks j.left r₁)
      (C : ClosedSubstack U.X) (e : U = V) (ej : e ▸ j = π) :
      (rationalChowFlatPullback hU hX j fj r₁ dj a α =
        closedSubstackFundamentalChowClass U hU C (a + r₁)) ↔
      (rationalChowFlatPullback hV hX π hf r₁ hd a α =
        closedSubstackFundamentalChowClass V hV
          (cast (congrArg (fun Z : StackOver (Spec (CommRingCat.of K)) => ClosedSubstack Z.X) e) C)
          (a + r₁)) := by
    subst U
    change j = π at ej
    subst j
    rfl
  rw [transport _ _ _ _ _ _ H.bundleEq H.projectionEq,
    behrendFantechiVirtualClass_eq_coneChart hX hB p E H hV hf hd,
    coneChartZeroSectionClass_eq, rationalChowZeroSectionGysin_def]
  exact (LinearEquiv.ofBijective (rationalChowFlatPullback hV hX π hf r₁ hd a)
    (rationalChowVectorBundleHomotopy X hX r₁ H.M₁ H.V₁ hV hf hd a)).eq_symm_apply

end HodgeAtoms
