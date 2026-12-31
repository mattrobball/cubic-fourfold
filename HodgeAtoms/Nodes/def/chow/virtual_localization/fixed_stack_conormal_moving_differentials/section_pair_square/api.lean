module

public import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.section_pair_square
import all HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_stack_conormal_moving_differentials.section_pair_square

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

set_option backward.isDefEq.respectTransparency false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Section pairs along the sides of a square match when the composite of `σ` and `τ`, with its
2-isomorphism followed by `c`, is the composite of `σ'` and `τ'`. -/
theorem isSectionPairSquare_iff {F X F' X' : StackInGroupoids.{u}}
    (hF : IsDeligneMumford F) (hX : IsDeligneMumford X)
    (hF' : IsDeligneMumford F') (hX' : IsDeligneMumford X')
    (i : StackInGroupoids.Hom F X) (f : StackInGroupoids.Hom X' X)
    (g : StackInGroupoids.Hom F' F) (i' : StackInGroupoids.Hom F' X')
    (c : Cell(F', X; g.vcomp i, i'.vcomp f))
    {V : AlgebraicSpaceEtaleObject X.toSchPseudofunctor}
    {U : AlgebraicSpaceEtaleObject F.toSchPseudofunctor}
    {V' : AlgebraicSpaceEtaleObject X'.toSchPseudofunctor}
    {W : AlgebraicSpaceEtaleObject F'.toSchPseudofunctor}
    (σ : (sectionPairPresheaf i V hX hF).obj (op U))
    (τ : (sectionPairPresheaf g U hF hF').obj (op W))
    (σ' : (sectionPairPresheaf f V hX hX').obj (op V'))
    (τ' : (sectionPairPresheaf i' V' hX' hF').obj (op W)) :
    IsSectionPairSquare hF hX hF' hX' i f g i' c σ τ σ' τ' ↔
      (⟨(etaleCompositeSectionPair i g hX hF hF' V U W σ τ).1,
          (etaleCompositeSectionPair i g hX hF hF' V U W σ τ).2 ≪≫
            Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) W.v c⟩ :
          (sectionPairPresheaf (i'.vcomp f) V hX hF').obj (op W)) =
        etaleCompositeSectionPair f i' hX hX' hF' V V' W σ' τ' :=
  Iff.rfl

end HodgeAtoms
