module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.degree_zero_compat
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.cotangent_augmentation.api
import HodgeAtoms.Nodes.«def».chow.virtual_localization.fixed_cone_in_moving_bundle.augmentation_square
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.fixed.degree_zero_compat.api

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b
local notation "hSch" => schemeStack_isDeligneMumford

/-- A map through the truncated cotangent complex of `X` is compatible with descent if it is
equivariant for the truncated pullbacks and the comparisons of cotangent complexes for the
projection and the action are isomorphisms. -/
theorem DifferentialsDescend.of_truncated_cotangent {S : Scheme.{u}} (X : StackOver S)
    (hX : IsDeligneMumford X.X) {TX B : StackInGroupoids.{u}}
    (hTX : IsDeligneMumford TX) (hB : IsDeligneMumford B) (t' : StackInGroupoids.Hom TX B)
    (p a : StackInGroupoids.Hom TX X.X) (bp ba : StackInGroupoids.Hom B (schemeStack S))
    (cp : Cell(TX, schemeStack S; p.vcomp X.toBase, t'.vcomp bp))
    (ca : Cell(TX, schemeStack S; a.vcomp X.toBase, t'.vcomp ba))
    (A : RelativeDmCotangentPresentation X.toBase) (C : RelativeDmCotangentPresentation t')
    (hp : IsIso (RelativeDmCotangentDescent hX hTX (hSch S).isAlgebraicStack hB.isAlgebraicStack
      X.toBase t' p bp cp A C).val)
    (ha : IsIso (RelativeDmCotangentDescent hX hTX (hSch S).isAlgebraicStack hB.isAlgebraicStack
      X.toBase t' a ba ca A C).val)
    {K : DerivedCategory (DifferentialStackModules X.X)}
    (φ : K ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj
      (A.cotangentObject hX (hSch S).isAlgebraicStack))
    (β : (dmStackDerivedPullback p hX hTX).obj
        (A.cotangentObject hX (hSch S).isAlgebraicStack) ⟶
      (dmStackDerivedPullback a hX hTX).obj
        (A.cotangentObject hX (hSch S).isAlgebraicStack))
    (ho : β ≫ (RelativeDmCotangentDescent hX hTX (hSch S).isAlgebraicStack
        hB.isAlgebraicStack X.toBase t' a ba ca A C).val =
      (RelativeDmCotangentDescent hX hTX (hSch S).isAlgebraicStack hB.isAlgebraicStack
        X.toBase t' p bp cp A C).val)
    (δ : (dmStackDerivedPullback p hX hTX).obj K ≅ (dmStackDerivedPullback a hX hTX).obj K)
    (hφ : dmTruncatedPullback p hX hTX φ ≫
        (DerivedCategory.TStructure.t.truncGE (-1)).map β =
      δ.hom ≫ dmTruncatedPullback a hX hTX φ) :
    DifferentialsDescend hX hTX hB p a X.toBase t'
      (φ ≫ (existsUnique_dmTruncation_desc (dmCotangentToDifferentials (X := X) hX
        A)).exists.choose) δ := by
  obtain ⟨e, he⟩ := exists_cotangentAugmentation hTX hB t' C
  obtain ⟨x, hx, hxs, hxi⟩ := he X hX p bp cp A
  obtain ⟨y, hy, hys, hyi⟩ := he X hX a ba ca A
  let aug := (existsUnique_dmTruncation_desc (dmCotangentToDifferentials (X := X) hX
    A)).exists.choose
  have haug : (DerivedCategory.TStructure.t.truncGEπ (-1)).app
        (A.cotangentObject hX (schemeStack_isDeligneMumford S).isAlgebraicStack) ≫ aug =
      dmCotangentToDifferentials (X := X) hX A :=
    (existsUnique_dmTruncation_desc (dmCotangentToDifferentials (X := X) hX
      A)).exists.choose_spec
  have h2 : (dmStackDerivedPullback p hX hTX).map
        ((DerivedCategory.TStructure.t.truncGEπ (-1)).app
        (A.cotangentObject hX (schemeStack_isDeligneMumford S).isAlgebraicStack) ≫ aug) ≫
      (dmDegreeZeroPullback p hX hTX _ ≫ (DerivedCategory.singleFunctor _ 0).map x) =
      β ≫ (dmStackDerivedPullback a hX hTX).map
        ((DerivedCategory.TStructure.t.truncGEπ (-1)).app
        (A.cotangentObject hX (schemeStack_isDeligneMumford S).isAlgebraicStack) ≫ aug) ≫
      (dmDegreeZeroPullback a hX hTX _ ≫ (DerivedCategory.singleFunctor _ 0).map y) := by
    rw [haug, ← hxs, ← ho, Category.assoc β _ e, hys]
  refine DifferentialsDescend.exists_intro hX hTX hB p a X.toBase t'
    (φ ≫ (existsUnique_dmTruncation_desc (dmCotangentToDifferentials (X := X) hX
      A)).exists.choose) δ ⟨x, y, hxi hp, hyi ha, hx, hy, ?_⟩
  have hsq := dmTruncatedPullback_augmentation_square p a hX hTX φ aug δ.hom β
    (dmDegreeZeroPullback p hX hTX _ ≫ (DerivedCategory.singleFunctor _ 0).map x)
    (dmDegreeZeroPullback a hX hTX _ ≫ (DerivedCategory.singleFunctor _ 0).map y) hφ h2
  exact hsq

end HodgeAtoms
