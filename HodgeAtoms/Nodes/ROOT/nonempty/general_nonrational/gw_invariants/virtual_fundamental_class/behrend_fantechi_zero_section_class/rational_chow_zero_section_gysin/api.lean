module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.rational_chow_zero_section_gysin
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.rational_chow_zero_section_gysin
public section
open CategoryTheory AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans
namespace HodgeAtoms.Stack
universe u
theorem rationalChowZeroSectionGysin_def {K : Type u} [Field K] (X : StackOver (Spec (CommRingCat.of K))) (hX : IsDeligneMumford X.X ∧ dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X) (r : ℕ) (E : StackFiniteLocallyFreeModule X.X) (bundle : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E) (hV : IsDeligneMumford (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))).X ∧ dmFiniteTypeProperStacks.IsSeparatedStack ⟨bundle.total, bundle.proj.vcomp X.toBase⟩ ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack ⟨bundle.total, bundle.proj.vcomp X.toBase⟩) (hf : IsFlatMorphismDMStacks (Over.homMk bundle.proj rfl : StackOver.Hom (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))) X).left) (hr : IsPureRelativeDimensionDMStacks (Over.homMk bundle.proj rfl : StackOver.Hom (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ : StackOver (Spec (CommRingCat.of K))) X).left r) (d : ℤ) :
    rationalChowZeroSectionGysin X hX r E bundle hV hf hr d = (LinearEquiv.ofBijective (rationalChowFlatPullback hV hX (Over.homMk bundle.proj rfl) hf r hr d) (private_decl% (rationalChowVectorBundleHomotopy X hX r E bundle hV hf hr d))).symm.toLinearMap := by rfl
end HodgeAtoms.Stack
