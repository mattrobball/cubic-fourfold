module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.behrend_fantechi_zero_section_class.global_two_term_presentation
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory

public noncomputable section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

attribute [local instance] smallEtaleHasDerivedCategory

/-- Package a full obstruction arrow using the specified two-term resolution
and its marking in the derived category. -/
@[blueprint "relative_obstruction_theory_of_two_term_morphism"]
def relativeObstructionTheoryOfTwoTermMorphism
    {X B : StackInGroupoids.{u}} {f : StackInGroupoids.Hom X B}
    (hX : IsDeligneMumford X) (hB : IsAlgebraicStack B)
    (A : RelativeDmCotangentPresentation f)
    {E : DerivedCategory (SheafOfModules.{u + 1} (TauCeti.SheafOfModules.ringCatSheaf
      (structureSheafCommRing X.toSchPseudofunctor)))}
    (P : GlobalTwoTermPresentation X hX E)
    (φ : E ⟶ A.cotangentObject hX hB)
    [IsIso ((DerivedCategory.homologyFunctor _ 0).map φ)]
    [Epi ((DerivedCategory.homologyFunctor _ (-1)).map φ)] :
    RelativePerfectObstructionTheory f hX hB where
  presentation := A
  resolution := HomologicalComplex.double (c := ComplexShape.up ℤ)
    (i₀ := -1) (i₁ := 0) P.differential (by decide)
  boundedBelow := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro k hk
    apply HomologicalComplex.isZero_double_X
    all_goals omega
  boundedAbove := by
    rw [CochainComplex.isStrictlyLE_iff]
    intro k hk
    apply HomologicalComplex.isZero_double_X
    all_goals omega
  finiteLocallyFreeMinusOne := by simpa [HomologicalComplex.double] using P.neg_locallyFree
  finiteLocallyFreeZero := by simpa [HomologicalComplex.double] using P.zero_locallyFree
  morphism := P.iso.hom ≫ φ
  isoH0 := by rw [Functor.map_comp]; infer_instance
  epiHMinus1 := by rw [Functor.map_comp]; infer_instance

end HodgeAtoms.Stack
