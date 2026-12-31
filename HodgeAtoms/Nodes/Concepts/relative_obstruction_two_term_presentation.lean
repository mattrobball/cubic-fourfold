module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_two_term_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- The two bundle terms, differential and marking taken directly from the
cochain resolution of a relative obstruction theory. -/
@[blueprint "relative_obstruction_two_term_presentation"]
noncomputable def RelativePerfectObstructionTheory.twoTermPresentation
    {X B : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X B}
    {hX : IsDeligneMumford X} {hB : IsAlgebraicStack B}
    (E : RelativePerfectObstructionTheory f hX hB) :
    GlobalTwoTermPresentation X hX (DerivedCategory.Q.obj E.resolution) := by
  classical
  let K := E.resolution
  letI : K.IsStrictlyGE (-1) := E.boundedBelow
  letI : K.IsStrictlyLE 0 := E.boundedAbove
  let d := K.d (-1) 0
  let step : (ComplexShape.up ℤ).Rel (-1) 0 := by decide
  let distinct : (-1 : ℤ) ≠ 0 := by decide
  let D := HomologicalComplex.double d step
  let atDegree (i : ℤ) : D.X i ≅ K.X i := by
    by_cases hi : i = -1
    · subst i
      exact HomologicalComplex.doubleXIso₀ d step
    by_cases hz : i = 0
    · subst i
      exact HomologicalComplex.doubleXIso₁ d step distinct
    refine (HomologicalComplex.isZero_double_X d step i hi hz).iso ?_
    by_cases h : i < -1
    · exact K.isZero_of_isStrictlyGE (-1) i h
    · exact K.isZero_of_isStrictlyLE 0 i (by omega)
  refine
    { neg := K.X (-1)
      zero := K.X 0
      differential := d
      neg_locallyFree := E.finiteLocallyFreeMinusOne
      zero_locallyFree := E.finiteLocallyFreeZero
      iso := DerivedCategory.Q.mapIso
        (HomologicalComplex.Hom.isoOfComponents (C₁ := D) (C₂ := K) atDegree ?_) }
  intro i j hij
  change i + 1 = j at hij
  by_cases hi : i = -1
  · subst i
    have hj : j = 0 := by omega
    subst j
    simp [atDegree, D, HomologicalComplex.double_d d step distinct, d]
  by_cases hz : i = 0
  · exact (K.isZero_of_isStrictlyLE 0 j (by omega)).eq_of_tgt _ _
  · exact (HomologicalComplex.isZero_double_X d step i hi hz).eq_of_src _ _

end HodgeAtoms.Stack
