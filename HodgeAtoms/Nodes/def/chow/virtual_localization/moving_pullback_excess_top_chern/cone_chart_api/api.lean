module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence_public.coneChartZeroSectionClass
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.cone_zero_section_presentation_independence_public.coneChartZeroSectionClass

public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Unfolding equation for `coneChartZeroSectionClass`. -/
theorem coneChartZeroSectionClass_eq {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (M : StackFiniteLocallyFreeModule X.X)
    (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r M)
    (hV : IsDeligneMumford (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ :
      StackOver (Spec (CommRingCat.of K))).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack ⟨bundle.total, bundle.proj.vcomp X.toBase⟩)
    (hf : IsFlatMorphismDMStacks (Over.homMk bundle.proj rfl : StackOver.Hom
      (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ :
        StackOver (Spec (CommRingCat.of K))) X).left)
    (hr : IsPureRelativeDimensionDMStacks (Over.homMk bundle.proj rfl : StackOver.Hom
      (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ :
        StackOver (Spec (CommRingCat.of K))) X).left r)
    (CG : ClosedSubstack bundle.total) (k : ℤ) :
    coneChartZeroSectionClass X hX r M bundle hV hf hr CG k =
      rationalChowZeroSectionGysin X hX r M bundle hV hf hr k
        (closedSubstackFundamentalChowClass (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ :
          StackOver (Spec (CommRingCat.of K))) hV CG (k + (r : ℤ))) := by
  unfold coneChartZeroSectionClass
  rfl

end HodgeAtoms.Stack
