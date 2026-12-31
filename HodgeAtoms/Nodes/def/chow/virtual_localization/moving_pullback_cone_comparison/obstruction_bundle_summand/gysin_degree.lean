module

public import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.rational_chow_zero_section_gysin
import HodgeAtoms.Nodes.«def».chow.deformation_specialization_exists_public.rationalChowReindex.api

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A family of classes indexed by the degree is compatible with changing the degree. -/
theorem rationalChowReindex_family {X : StackInGroupoids.{u}} (F : ∀ a : ℤ, rationalChowGroup X a)
    {a b : ℤ} (h : a = b) : rationalChowReindex h (F a) = F b := by
  subst h
  exact rationalChowReindex_rfl _

/-- The Gysin map of a zero section, applied to a family of classes indexed by the degree, is
compatible with changing the degree. -/
theorem rationalChowZeroSectionGysin_family {K : Type u} [Field K]
    (X : StackOver (Spec (CommRingCat.of K)))
    (hX : IsDeligneMumford X.X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack X ∧ dmFiniteTypeProperStacks.IsFiniteTypeStack X)
    (r : ℕ) (E : StackFiniteLocallyFreeModule X.X)
    (V : AlgebraicVectorBundleTotalSpaceZeroSection X.X hX.1 r E)
    (hV : IsDeligneMumford (⟨V.total, V.proj.vcomp X.toBase⟩ : StackOver _).X ∧
      dmFiniteTypeProperStacks.IsSeparatedStack (⟨V.total, V.proj.vcomp X.toBase⟩ : StackOver _) ∧
      dmFiniteTypeProperStacks.IsFiniteTypeStack (⟨V.total, V.proj.vcomp X.toBase⟩ : StackOver _))
    (hf : IsFlatMorphismDMStacks V.proj) (hr : IsPureRelativeDimensionDMStacks V.proj r)
    (F : ∀ a : ℤ, rationalChowGroup V.total a) {d d' : ℤ} (h : d = d') :
    rationalChowReindex h (rationalChowZeroSectionGysin X hX r E V hV hf hr d (F (d + r))) =
      rationalChowZeroSectionGysin X hX r E V hV hf hr d' (F (d' + r)) := by
  subst h
  exact rationalChowReindex_rfl _

end HodgeAtoms.Stack
