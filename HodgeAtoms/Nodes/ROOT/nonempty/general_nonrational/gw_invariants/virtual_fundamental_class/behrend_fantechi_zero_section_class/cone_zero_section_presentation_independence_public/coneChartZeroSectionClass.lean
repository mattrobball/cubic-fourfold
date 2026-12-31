module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.closed_substack_fundamental_chow_class
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.rational_chow_zero_section_gysin
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import TauCeti.AlgebraicGeometry.Modules.GradedAlgebra.Sections

namespace HodgeAtoms.Stack

open TauCeti.AlgebraicGeometry

universe u


end HodgeAtoms.Stack

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry Bicategory Pseudofunctor
open scoped Bicategory Pseudofunctor.StrongTrans BigOperators
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

local notation "B" => Spec (CommRingCat.of ℂ)



/-- The zero-section Gysin of the fundamental class of `CG` on the total space of `bundle`. -/
def coneChartZeroSectionClass {K : Type u} [Field K]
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
    (CG : ClosedSubstack bundle.total) (k : ℤ) : rationalChowGroup X.X k :=
  rationalChowZeroSectionGysin X hX r M bundle hV hf hr k
    (closedSubstackFundamentalChowClass (⟨bundle.total, bundle.proj.vcomp X.toBase⟩ :
      StackOver (Spec (CommRingCat.of K)))
      hV CG (k + (r : ℤ)))


section







end



section





end

end HodgeAtoms.Stack
