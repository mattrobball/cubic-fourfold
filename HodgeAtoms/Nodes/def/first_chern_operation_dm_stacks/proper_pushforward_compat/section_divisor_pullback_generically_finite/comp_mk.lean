module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.normalization_rational_section_pullback_ne_zero
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack.IntegralSubstack
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Two successive rational-section pullbacks of a represented section are represented by
successively pulling back its representative. -/
theorem rationalSectionPullback_comp_mk
    {A B C : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom B A) (g : StackInGroupoids.Hom C B)
    (hA : IsDeligneMumford A) (hB : IsDeligneMumford B) (hC : IsDeligneMumford C)
    (F : SheafOfModules.{u + 1} (structureSheaf A.toSchPseudofunctor))
    (fPts : dmFiniteTypeProperStacks.points B → dmFiniteTypeProperStacks.points A)
    (hf : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology B)
      (dmFiniteTypeProperStacks.pointsTopology A) fPts)
    (hfEq : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) B) (x : T),
      fPts (dmFiniteTypeProperStacks.pointOfScheme B T t x) =
        dmFiniteTypeProperStacks.pointOfScheme A T (t.vcomp f) x)
    (hfDense : ∀ S : Set (dmFiniteTypeProperStacks.points A),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology A) S →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology A) S →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology B) (fPts ⁻¹' S))
    (gPts : dmFiniteTypeProperStacks.points C → dmFiniteTypeProperStacks.points B)
    (hg : @Continuous _ _ (dmFiniteTypeProperStacks.pointsTopology C)
      (dmFiniteTypeProperStacks.pointsTopology B) gPts)
    (hgEq : ∀ (T : Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) C) (x : T),
      gPts (dmFiniteTypeProperStacks.pointOfScheme C T t x) =
        dmFiniteTypeProperStacks.pointOfScheme B T (t.vcomp g) x)
    (hgDense : ∀ S : Set (dmFiniteTypeProperStacks.points B),
      @IsOpen _ (dmFiniteTypeProperStacks.pointsTopology B) S →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology B) S →
      @Dense _ (dmFiniteTypeProperStacks.pointsTopology C) (gPts ⁻¹' S))
    (r : rationalSectionRepresentative A F) :
    let M := rationalSectionPullbackTarget f hB hA F
    let r₁ := rationalSectionRepresentative.pullback f hB hA F fPts hf hfEq hfDense r
    rationalSectionPullback g hC hB M gPts hg hgEq hgDense
        (rationalSectionPullback f hB hA F fPts hf hfEq hfDense (rationalSection.mk r)) =
      rationalSection.mk (rationalSectionRepresentative.pullback g hC hB M
        gPts hg hgEq hgDense r₁) := by
  intro M r₁
  have h₁ := rationalSectionPullback_quotMk f hB hA F fPts hf hfEq hfDense r
  have h₂ := rationalSectionPullback_quotMk g hC hB M gPts hg hgEq hgDense r₁
  exact (congrArg (fun s : rationalSection B M =>
    rationalSectionPullback g hC hB M gPts hg hgEq hgDense s) h₁).trans h₂

end HodgeAtoms.Stack
