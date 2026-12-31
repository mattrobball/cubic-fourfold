module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.behrend_fantechi_virtual_class
public import HodgeAtoms.Nodes.def.ordinary_fundamental_class_of_smooth_dm_stack_in_rational_chow
import HodgeAtoms.Nodes.Concepts.bf_virtual_class_smooth_expected_dimension
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex

@[expose] public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

/-- On a smooth stack of the expected dimension, the relative Behrend–Fantechi class is the
ordinary fundamental class. -/
@[blueprint "smooth_virtual_class_bf_smooth_ordinary"]
theorem behrendFantechi_smoothOrdinary
    {X B : StackOver (Spec (CommRingCat.of ℂ))} {b : ℤ}
    (hX : IsSeparatedDMFiniteType X) (hB : SmoothAlgebraicStackOfDimension B b)
    (p : StackOver.Hom X B) (r₁ r₀ : ℕ)
    (E : RelativePerfectObstructionTheory p.left hX.1 hB.1)
    (witness : BehrendFantechiConeWitness (E := E) hX hB p r₁ r₀)
    (smoothX : SmoothAlgebraicStackOfDimension X (b + (r₀ : ℤ) - r₁)) :
    behrendFantechiVirtualClass hX hB p E witness =
      ordinaryFundamentalClass X (b + (r₀ : ℤ) - r₁) hX.1 hX.2.1 hX.2.2 smoothX := by
  have hFund := behrendFantechiVirtualClass_smoothExpectedDimension hX hB p E witness smoothX
  rcases hFund with ⟨W, hIso, _, hEq⟩
  rw [hEq]
  unfold ordinaryFundamentalClass
  have hW : W = Classical.choose (top_isClosedSubstack X.X) := by
    suffices h : W.objects.prop =
        (Classical.choose (top_isClosedSubstack X.X)).objects.prop from
      ClosedSubstack.ext (congrArg Pseudofunctor.ObjectProperty.mk h)
    rw [Classical.choose_spec (top_isClosedSubstack X.X)]
    funext T
    ext x
    constructor
    · intro _
      trivial
    · intro _
      have hInv := IsIso.inv_hom_id (ClosedSubstack.inclusionOver X W).left
      let g := inv (ClosedSubstack.inclusionOver X W).left
      let y := (g.app T).toFunctor.obj x
      have hy : ((ClosedSubstack.inclusionOver X W).left.app T).toFunctor.obj y = x := by
        have h1 := congrArg (fun f => (f.app T).toFunctor.obj x) hInv
        exact h1
      change y.obj = x at hy
      rw [← hy]
      exact y.property
  rw [hW]

end HodgeAtoms.Stack
