module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroTestCotangentPullback
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.squareZeroTestCotangentPullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDmOfSquare.cotangentPullbackToDm_sourceModel
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.square_zero_obstruction_models_public.cotangentPullbackToDmOfSquare.cotangentPullbackToDmOfSquare_eq

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

set_option quotPrecheck false in
local notation "Rep" T:max => (schemeStack T).toSchPseudofunctor
set_option quotPrecheck false in
local notation "SchemeDM" T:max =>
  (show IsDeligneMumford (schemeStack T) from
    algebraicSpace_isDeligneMumford (AlgSpace.ofScheme.obj T))
local notation "EtaleRing" T:max => ringCatSheaf (structureSheafCommRing (Rep T))

set_option backward.isDefEq.respectTransparency false in
/-- The pullback object of the test comparison is the derived pullback of the
cotangent object of `p`, and its map is the descended comparison of the square. -/
theorem squareZeroTestCotangentPullback_exists_iso
    {X S : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (hXdm : IsDeligneMumford X)
    (hS : IsAlgebraicStack S) {T : Scheme.{u}} (p : StackInGroupoids.Hom X S)
    (g : Rep T ⟶ X.toSchPseudofunctor)
    (A : RelativeDmCotangentPresentation p) (C : RelativeDmCotangentPresentation (g ≫ p))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1}
      (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))]
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing T))] :
    ∃ e : (dmStackDerivedPullback g hXdm (SchemeDM T)).obj (A.cotangentObject hXdm hS) ≅
        (squareZeroTestCotangentPullback hX hS p g A C).1,
      e.hom ≫ (squareZeroTestCotangentPullback hX hS p g A C).2 =
        (RelativeDmCotangentDescent hXdm (SchemeDM T) hS hS p (g ≫ p) g
          (𝟙 S.toSchPseudofunctor)
          (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g ≫ p)).symm A C).val := by
  let H := relativeDmCotangentCommonRefinement A C g (𝟙 S.toSchPseudofunctor)
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g ≫ p)).symm
  let P := H.choose_spec.1.some
  let Q := H.choose_spec.2.choose
  let : AlgebraicGeometry.Flat Q.baseMap := H.choose_spec.2.choose_spec.1
  obtain ⟨e₀, he₀⟩ := P.cotangentPullbackToDm_sourceModel hXdm (SchemeDM T) hS hS
  have : IsIso (Q.cotangentMap (SchemeDM T) (SchemeDM T) hS hS) :=
    relativeDmCotangentRefinement_isIso Q H.choose_spec.2.choose_spec.2 (SchemeDM T) hS
  have hcomp : (RelativeDmCotangentDescent hXdm (SchemeDM T) hS hS p (g ≫ p) g
      (𝟙 S.toSchPseudofunctor)
      (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g ≫ p)).symm A C).val =
      P.cotangentMap hXdm (SchemeDM T) hS hS ≫
        inv ((dmDerivedPullbackIdentityIso (schemeStack T) (SchemeDM T)).inv.app
          (C.cotangentObject (SchemeDM T) hS) ≫
          Q.cotangentMap (SchemeDM T) (SchemeDM T) hS hS) := by
    dsimp only [RelativeDmCotangentDescent]
  have key : ∀ (s : Σ K : DerivedCategory (SheafOfModules.{u + 1} (EtaleRing T)),
        K ⟶ C.cotangentObject (SchemeDM T) hS),
      s = ⟨(P.cotangentPullbackToDm hX (SchemeDM T) hS hS).1,
        (P.cotangentPullbackToDm hX (SchemeDM T) hS hS).2 ≫
          inv ((dmDerivedPullbackIdentityIso (schemeStack T) (SchemeDM T)).inv.app
            (C.cotangentObject (SchemeDM T) hS) ≫
            Q.cotangentMap (SchemeDM T) (SchemeDM T) hS hS)⟩ →
      ∃ e : (dmStackDerivedPullback g hXdm (SchemeDM T)).obj (A.cotangentObject hXdm hS) ≅ s.1,
        e.hom ≫ s.2 = (RelativeDmCotangentDescent hXdm (SchemeDM T) hS hS p (g ≫ p) g
          (𝟙 S.toSchPseudofunctor)
          (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g ≫ p)).symm A C).val := by
    rintro s rfl
    refine ⟨e₀, ?_⟩
    rw [hcomp]
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) he₀)
  exact key _ (cotangentPullbackToDmOfSquare_eq hX hS (SchemeDM T) hS p (g ≫ p) g
    (𝟙 S.toSchPseudofunctor)
    (Bicategory.rightUnitor (B := SchPseudofunctor.{u}) (g ≫ p)).symm A C)

/-- The direct obstruction class vanishes when the descended comparison of the
relative cotangent complexes of the lifting square vanishes. -/
theorem squareZeroObstructionClass_eq_zero_of_descent_eq_zero
    {X S : StackInGroupoids.{u}} (hX : IsAlgebraicStack X) (hS : IsAlgebraicStack S)
    {T T' : Scheme.{u}} [IsAffine T] (i : T ⟶ T')
    (hi : HodgeAtoms.Nodes.«def».c.square_zero_thickening.IsSquareZeroThickening i)
    (p : StackInGroupoids.Hom X S)
    (g : Rep T ⟶ X.toSchPseudofunctor) (h' : Rep T' ⟶ S.toSchPseudofunctor)
    (γ : g ≫ p ≅ schemeStackMap i ≫ h')
    (A : RelativeDmCotangentPresentation p)
    (C : RelativeDmCotangentPresentation (g ≫ p))
    (B : RelativeDmCotangentPresentation (X := schemeStack T) (S := schemeStack T')
      (schemeStackMap i))
    [HasDerivedCategory.{u + 1} (SheafOfModules.{u + 1} (EtaleRing T))]
    (h : (RelativeDmCotangentDescent (SchemeDM T) (SchemeDM T) hS
      (SchemeDM T').isAlgebraicStack (g ≫ p) (schemeStackMap i) (𝟙 (Rep T)) h'
      (Bicategory.leftUnitor (B := SchPseudofunctor.{u}) (g ≫ p) ≪≫ γ) C B).val = 0) :
    squareZeroObstructionClass hX hS i hi p g h' γ A C B = 0 := by
  have h2 : (squareZeroCotangentComparison hX hS i p g h' γ A C B).2 = 0 := by
    unfold squareZeroCotangentComparison
    dsimp only
    rw [h, comp_zero, comp_zero]
  unfold squareZeroObstructionClass
  dsimp only
  rw [h2]
  exact zero_comp

end HodgeAtoms.Stack
