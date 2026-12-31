module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.bidegree_koszul_module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_koszul_zero_scheme
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.pair_dimension
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.regular_section_of_finite_zeros
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_global_section
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme_public.standardProjectivePair_isProper
public import StacksFrontier.AlgebraicGeometry.RegularSectionSequence.Basic
public import StacksFrontier.AlgebraicGeometry.Chow.ChernClassOfSection.Induction
public import StacksFrontier.AlgebraicGeometry.Chow.Vocabulary

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms

/-- The geometric heart of the incidence Bézout count: the four coefficients of
`F(s·Mu + t·Nv)` assemble into one global section of the Koszul module
`O(3,0) ⊞ O(2,1) ⊞ O(1,2) ⊞ O(0,3)` whose zero scheme is the incidence zero scheme, at whose
points the section is a regular sequence of length 4, and `P^a × P^b` has delta-dimension at
most 4 over `Spec ℂ`. -/
@[blueprint "HodgeAtoms.incidence_koszul_section"]
theorem incidence_koszul_section (a b : ℕ) (hab : a + b = 4)
    (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (M : Matrix (Fin (a + 1)) (Fin 6) ℂ) (N : Matrix (Fin (b + 1)) (Fin 6) ℂ)
    (hfin : Finite (incidenceZeroIdeal a b F hhom M N).subscheme) :
    let W := pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
    letI : W.Over (Spec (.of ℂ)) := ⟨pullback.fst _ _ ≫ (standardProjectiveO1 a).1.hom⟩
    haveI : IsProper (W ↘ Spec (.of ℂ)) := standardProjectivePair_isProper a b
    let p := W ↘ Spec (.of ℂ)
    ∃ s : Γ(bidegreeKoszulModule a b, ⊤),
      Stacks.RegularSectionSequence.zeroScheme W (bidegreeKoszulModule a b) s =
          incidenceZeroIdeal a b F hhom M N ∧
      Stacks.Chow.IsRegularSequenceOnZeroScheme (Stacks.Chow.fieldChowSituation ℂ) p
        (bidegreeKoszulModule a b) s 4 0 ∧
      Stacks.Chow.schemeDeltaDimension (Stacks.Chow.fieldChowSituation ℂ) p ≤
        ((4 : ℤ) : EInt) := by
  classical
  let W := pullback (standardProjectiveO1 a).1.hom (standardProjectiveO1 b).1.hom
  let : W.Over (Spec (.of ℂ)) := ⟨pullback.fst _ _ ≫ (standardProjectiveO1 a).1.hom⟩
  have hproper : IsProper (W ↘ Spec (.of ℂ)) := standardProjectivePair_isProper a b
  let p := W ↘ Spec (.of ℂ)
  let s := incidenceKoszulSection a b F hhom M N
  refine ⟨s, incidenceKoszulSection_zeroScheme_eq a b F hhom M N, ?_, ?_⟩
  · have hlf : LocallyOfFiniteType p := inferInstance
    have hSm : SmoothOfRelativeDimension 4 p := by
      change SmoothOfRelativeDimension 4 (projPairToBase a b)
      exact pairSmooth a b hab
    have hrank : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank
        (bidegreeKoszulModule a b) 4 := bidegreeKoszulModule_rank_four a b
    refine HodgeAtoms.regSeq (d := 4) (q := p) (E := bidegreeKoszulModule a b) (s := s) ?_ 0
    rw [incidenceKoszulSection_zeroScheme_eq a b F hhom M N]
    exact hfin
  · have hlf : LocallyOfFiniteType p := inferInstance
    have hSm : SmoothOfRelativeDimension 4 p := by
      change SmoothOfRelativeDimension 4 (projPairToBase a b)
      exact pairSmooth a b hab
    exact HodgeAtoms.deltaDim 4 p

end HodgeAtoms
