module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.stack_effective_cartier_divisor.canonical_section
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.stack_effective_cartier_divisor.canonical_section.api
import StacksFrontier.AlgebraicGeometry.SectionRingProjTwistIso.TensorCancel
import StacksFrontier.CategoryTheory.Monoidal.DualConjugatePseudofunctor
import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual

public section

open CategoryTheory MonoidalCategory MonoidalClosed TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe u

/-- The zero locus of the canonical section is `D`: the transpose `O(D)^∨ ⟶ O_X^∨ = O_X` of `s_D`
is, under the canonical biduality isomorphism `I_D ≅ O(D)^∨` (the double dual of the invertible
ideal sheaf `I_D`; the Deligne–Mumford hypothesis gives an étale atlas, so the small étale site
captures `I_D` and `O(D)`), the inclusion of the ideal sheaf `I_D ⟶ O_X`. -/
@[blueprint "stack_effective_cartier_divisor_canonical_section_zero_locus"]
theorem StackEffectiveCartierDivisor.canonicalSection_zeroLocus {X : StackInGroupoids.{u}}
    (hX : IsDeligneMumford X) (D : StackEffectiveCartierDivisor X hX) :
    letI := etaleSite_hasPullbacks X.toSchPseudofunctor
    ∃ e : D.ideal ≅ (StackEffectiveCartierDivisor.lineBundle hX D).dual,
      e.hom ≫ (pre (StackEffectiveCartierDivisor.canonicalSection hX D)).app
          (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) =
        D.inclusion ≫ curry (λ_ _).hom := by
  letI := etaleSite_hasPullbacks X.toSchPseudofunctor
  haveI : TauCeti.SheafOfModules.IsInvertible D.ideal := D.isInvertible_ideal
  haveI hev := SheafOfModules.isIso_evaluation_dual_of_isInvertible D.ideal
  haveI hevdual := SheafOfModules.isIso_evaluation_dual_of_isInvertible D.ideal.dual
  have hψ : IsIso (D.ideal.dual ◁ Stacks.CategoryTheory.MonoidalClosed.closedBidualityApp
      (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
      D.ideal) := by
    haveI hcomp : IsIso ((D.ideal.dual ◁ Stacks.CategoryTheory.MonoidalClosed.closedBidualityApp
        (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
        D.ideal) ≫ (ihom.ev D.ideal.dual).app
        (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))) := by
      rw [← uncurry_eq, Stacks.CategoryTheory.MonoidalClosed.uncurry_closedBidualityApp]
      infer_instance
    exact IsIso.of_isIso_comp_right _ ((ihom.ev D.ideal.dual).app
      (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))))
  haveI hb : IsIso (Stacks.CategoryTheory.MonoidalClosed.closedBidualityApp
      (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
      D.ideal) :=
    Stacks.InvertibleTensorCancel.isIso_of_isIso_whiskerLeft
      (asIso ((ihom.ev D.ideal).app
        (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))))) _ hψ
  refine ⟨@asIso _ _ _ _ _ hb, ?_⟩
  apply uncurry_injective
  have hs : StackEffectiveCartierDivisor.canonicalSection hX D =
      curry ((ρ_ D.ideal).hom ≫ D.inclusion) :=
    StackEffectiveCartierDivisor.canonicalSection_eq_curry hX D
  have h1 : (@asIso _ _ _ _ _ hb).hom =
      Stacks.CategoryTheory.MonoidalClosed.closedBidualityApp
        (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
        D.ideal :=
    @asIso_hom _ _ _ _ _ hb
  have h2 : uncurry (Stacks.CategoryTheory.MonoidalClosed.closedBidualityApp
        (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
        D.ideal ≫ (pre (StackEffectiveCartierDivisor.canonicalSection hX D)).app
          (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))) =
      (StackEffectiveCartierDivisor.canonicalSection hX D ▷ D.ideal) ≫
        uncurry (Stacks.CategoryTheory.MonoidalClosed.closedBidualityApp
          (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
          D.ideal) :=
    uncurry_pre_app _ _ _
  have h3 : uncurry (Stacks.CategoryTheory.MonoidalClosed.closedBidualityApp
        (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
        D.ideal) =
      (β_ D.ideal.dual D.ideal).hom ≫ (ihom.ev D.ideal).app
        (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :=
    Stacks.CategoryTheory.MonoidalClosed.uncurry_closedBidualityApp _ _
  have h4 : (StackEffectiveCartierDivisor.canonicalSection hX D ▷ D.ideal) ≫
        (β_ D.ideal.dual D.ideal).hom =
      (β_ (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
          D.ideal).hom ≫
        (D.ideal ◁ StackEffectiveCartierDivisor.canonicalSection hX D) :=
    BraidedCategory.braiding_naturality_left _ _
  have h5 : (D.ideal ◁ StackEffectiveCartierDivisor.canonicalSection hX D) ≫
        (ihom.ev D.ideal).app
          (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) =
      (ρ_ D.ideal).hom ≫ D.inclusion :=
    (uncurry_eq _).symm.trans ((congrArg uncurry hs).trans (uncurry_curry _))
  have h6 : uncurry (D.inclusion ≫ curry (λ_ (SheafOfModules.unit (ringCatSheaf
        (structureSheafCommRing X.toSchPseudofunctor)))).hom) =
      ((SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) ◁
        D.inclusion) ≫
        (λ_ (SheafOfModules.unit (ringCatSheaf
          (structureSheafCommRing X.toSchPseudofunctor)))).hom := by
    rw [uncurry_eq, whiskerLeft_comp, Category.assoc, ← uncurry_eq, uncurry_curry]
    exact rfl
  have hfinal : (β_ (𝟙_ _) D.ideal).hom ≫ ((ρ_ D.ideal).hom ≫ D.inclusion) =
      ((𝟙_ _) ◁ D.inclusion) ≫
        (λ_ (SheafOfModules.unit (ringCatSheaf
          (structureSheafCommRing X.toSchPseudofunctor)))).hom := by
    simp only [braiding_tensorUnit_left, Iso.inv_hom_id_assoc, Category.assoc,
      MonoidalCategory.leftUnitor_naturality]
  calc uncurry ((@asIso _ _ _ _ _ hb).hom ≫
        (pre (StackEffectiveCartierDivisor.canonicalSection hX D)).app
          (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))))
      = uncurry (Stacks.CategoryTheory.MonoidalClosed.closedBidualityApp
          (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
          D.ideal ≫ (pre (StackEffectiveCartierDivisor.canonicalSection hX D)).app
            (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))) :=
        congrArg uncurry (congrArg (· ≫ (pre (StackEffectiveCartierDivisor.canonicalSection hX D)).app
          (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))) h1)
    _ = (StackEffectiveCartierDivisor.canonicalSection hX D ▷ D.ideal) ≫
          uncurry (Stacks.CategoryTheory.MonoidalClosed.closedBidualityApp
            (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
            D.ideal) := h2
    _ = (StackEffectiveCartierDivisor.canonicalSection hX D ▷ D.ideal) ≫
          ((β_ D.ideal.dual D.ideal).hom ≫ (ihom.ev D.ideal).app
            (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))) :=
        congrArg _ h3
    _ = ((StackEffectiveCartierDivisor.canonicalSection hX D ▷ D.ideal) ≫
          (β_ D.ideal.dual D.ideal).hom) ≫ (ihom.ev D.ideal).app
            (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :=
        (Category.assoc _ _ _).symm
    _ = ((β_ (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
            D.ideal).hom ≫
          (D.ideal ◁ StackEffectiveCartierDivisor.canonicalSection hX D)) ≫
          (ihom.ev D.ideal).app
            (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) :=
        congrArg (· ≫ _) h4
    _ = (β_ (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
          D.ideal).hom ≫
          ((D.ideal ◁ StackEffectiveCartierDivisor.canonicalSection hX D) ≫
            (ihom.ev D.ideal).app
              (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))) :=
        Category.assoc _ _ _
    _ = (β_ (SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor)))
          D.ideal).hom ≫ ((ρ_ D.ideal).hom ≫ D.inclusion) :=
        congrArg _ h5
    _ = ((SheafOfModules.unit (ringCatSheaf (structureSheafCommRing X.toSchPseudofunctor))) ◁
          D.inclusion) ≫
          (λ_ (SheafOfModules.unit (ringCatSheaf
            (structureSheafCommRing X.toSchPseudofunctor)))).hom := hfinal
    _ = uncurry (D.inclusion ≫ curry (λ_ (SheafOfModules.unit (ringCatSheaf
          (structureSheafCommRing X.toSchPseudofunctor)))).hom) := h6.symm

end HodgeAtoms.Stack
