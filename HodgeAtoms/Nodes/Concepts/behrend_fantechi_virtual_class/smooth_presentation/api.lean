module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.stack_top_is_closed_substack
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_flat_base_change.witness_bundle
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.smooth_virtual_class.behrend_fantechi_smooth_ordinary
import HodgeAtoms.Nodes.«def».chow.virtual_localization.moving_pullback_excess_top_chern.cone_chart_api.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence.assembly_helpers

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

local notation "S" => Spec (CommRingCat.of ℂ)

set_option backward.isDefEq.respectTransparency false in
theorem smoothPresentation_inverseCone_eq_fundamental
    {X B : StackOver S} {b : ℤ} {r₁ r₀ : ℕ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (H : BehrendFantechiConeWitness hX hB p E r₁ r₀)
    (k : ℤ) (hk : k = b + (r₀ : ℤ) - r₁)
    (smoothX : SmoothAlgebraicStackOfDimension X k) :
    let G := H.presentation
    ∀ h : Function.Bijective (rationalChowFlatPullback G.bundleDM hX G.projection
        G.projectionFlat r₁ G.projectionDim k),
      (Equiv.ofBijective _ h).symm
          (closedSubstackFundamentalChowClass G.bundle G.bundleDM
            (G.cone.subcone.inverseImage G.quotient.left) (k + r₁)) =
        closedSubstackFundamentalChowClass X hX (top_isClosedSubstack X.X).choose k := by
  subst k
  intro G h
  let d := b + (r₀ : ℤ) - r₁
  let V : StackOver S := ⟨H.V₁.total, H.V₁.proj.vcomp X.toBase⟩
  let π : StackOver.Hom V X := Over.homMk H.V₁.proj rfl
  obtain ⟨hV, hf, hr, -⟩ := BehrendFantechiConeWitness.bundle_geometry hX hB p E H
  have aux (W : StackOver S) (hW : IsSeparatedDMFiniteType W)
      (q : StackOver.Hom W X) (hq : IsFlatMorphismDMStacks q.left)
      (hd : IsPureRelativeDimensionDMStacks q.left r₁) (C : ClosedSubstack W.X)
      (e : W = V) (eq : e ▸ q = π) :
      rationalChowFlatPullback hW hX q hq r₁ hd d
        (coneChartZeroSectionClass X hX r₁ H.M₁ H.V₁ hV hf hr
          (cast (congrArg (fun Y : StackOver S => ClosedSubstack Y.X) e) C) d) =
        closedSubstackFundamentalChowClass W hW C (d + r₁) := by
    subst W
    change q = π at eq
    subst q
    rw [coneChartZeroSectionClass_eq]
    exact rationalChowFlatPullback_rationalChowZeroSectionGysin X hX r₁ H.M₁ H.V₁ hV hf hr d _
  refine Eq.trans ?_ (behrendFantechi_smoothOrdinary hX hB p r₁ r₀ E H smoothX)
  rw [behrendFantechiVirtualClass_eq_coneChart hX hB p E H hV hf hr]
  apply (Equiv.ofBijective _ h).symm_apply_eq.mpr
  exact (aux G.bundle G.bundleDM G.projection G.projectionFlat G.projectionDim
    (G.cone.subcone.inverseImage G.quotient.left) H.bundleEq H.projectionEq).symm

end HodgeAtoms.Stack
