module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.equivariant_perfect_obstruction_theory_public.E
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.padding_square
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.rank_stabilization.transported_equivariance
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.repack.api
import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.double.api
import HodgeAtoms.Nodes.Concepts.relative_obstruction_two_term_presentation.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
open HodgeAtoms.Stack
open TauCeti.SheafOfModules (ringCatSheaf)
open scoped MonObj Pseudofunctor.StrongTrans Bicategory

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
attribute [local instance] Abelian.hasFiniteBiproducts
attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

set_option backward.isDefEq.respectTransparency false

/-- Adding a linearized finite locally free bundle `F` as an identity summand `𝟙 F` to an
equivariant perfect obstruction theory yields an equivalent equivariant perfect obstruction
theory with the same cotangent presentation, compatible equivariant derived isomorphism, and
resolution terms padded by `F`. -/
theorem equivariantPOT_pad_bundle
    {S : Scheme.{u}} {G : Over S} [GrpObj G]
    {X Y : StackOver S} {f : StackInGroupoids.Hom X.X Y.X}
    {actX : DmStackGroupAction (G := G) X.X X.toBase}
    {actY : DmStackGroupAction (G := G) Y.X Y.toBase}
    (m : EquivariantDmStackMorphism X.X Y.X X.toBase Y.toBase f actX actY)
    (hX : IsDeligneMumford X.X) (hY : IsAlgebraicStack Y.X)
    (hGX : IsDeligneMumford (groupSchemeActionProduct G X).X)
    (hGY : IsAlgebraicStack (groupSchemeActionProduct G Y).X) (hFlat : Flat G.hom)
    (E : EquivariantPerfectObstructionTheory (X := X) (Y := Y) m hX hY hGX hGY hFlat)
    (F : DifferentialStackModules X.X)
    (hNeg : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
      (E.underlying.twoTermPresentation.neg ⊞ F))
    (hZero : SheafOfModules.isFiniteLocallyFree
      (ringCatSheaf (structureSheafCommRing X.X.toSchPseudofunctor))
      (E.underlying.twoTermPresentation.zero ⊞ F))
    (linF : DmStackModuleLinearization S G hX actX hGX E.linearization.hTriple F) :
    ∃ (E' : EquivariantPerfectObstructionTheory (X := X) (Y := Y) m hX hY hGX hGY hFlat)
      (e : E'.E ≅ E.E) (marked : E'.underlying.presentation = E.underlying.presentation),
      IsEquivariantDerivedHom hX actX E'.sourceDescent E.sourceDescent e.hom ∧
      E'.underlying.morphism ≫ eqToHom (congrArg (fun P : RelativeDmCotangentPresentation f =>
        P.cotangentObject hX hY) marked) = e.hom ≫ E.underlying.morphism ∧
      Nonempty (E'.underlying.resolution.X (-1) ≅ E.underlying.resolution.X (-1) ⊞ F) ∧
      Nonempty (E'.underlying.resolution.X 0 ≅ E.underlying.resolution.X 0 ⊞ F) := by
  obtain ⟨P', lin', hs', hn, hz⟩ := exists_padded_linearization hX actX E.sourceDescent
    E.underlying.twoTermPresentation E.linearization E.presentationSquare F hNeg hZero linF
  have : IsIso ((DerivedCategory.homologyFunctor _ 0).map E.underlying.morphism) :=
    E.underlying.isoH0
  have : Epi ((DerivedCategory.homologyFunctor _ (-1)).map E.underlying.morphism) :=
    E.underlying.epiHMinus1
  obtain ⟨E0, hA, j, hj, hP⟩ := twoTermPresentation_of_double hX hY E.underlying.presentation P'
    E.underlying.morphism
  obtain ⟨D', hD', hjeq, hcomp⟩ :=
    exists_equivariant_transportedDescent hX actX E.sourceDescent j
  obtain ⟨lin₀, hs₀⟩ := exists_linearization_of_presentation_eq hX actX E.sourceDescent hP lin' hs'
  have hs₁ := presentationSquare_remark hX actX E.sourceDescent D' j E0.twoTermPresentation lin₀
    hD' hs₀
  have hequiv : ∀ {A₁ A₂ : RelativeDmCotangentPresentation f} (hA : A₁ = A₂)
      (φ₁ : DerivedCategory.Q.obj E0.resolution ⟶ A₁.cotangentObject hX hY)
      (φ₂ : DerivedCategory.Q.obj E.underlying.resolution ⟶ A₂.cotangentObject hX hY),
      φ₁ ≫ eqToHom (congrArg (fun a : RelativeDmCotangentPresentation f =>
        a.cotangentObject hX hY) hA) = j.hom ≫ φ₂ →
      (∀ B : RelativeDmCotangentPresentation m.onProduct,
        IsEquivariantDerivedHom hX actX E.sourceDescent
          (dmCotangentActionDescent m hX hY hGX hGY A₂ B hFlat E.linearization.hTriple) φ₂) →
      ∀ B : RelativeDmCotangentPresentation m.onProduct,
        IsEquivariantDerivedHom hX actX D'
          (dmCotangentActionDescent m hX hY hGX hGY A₁ B hFlat lin₀.hTriple) φ₁ := by
    rintro A₁ _ rfl φ₁ φ₂ hφ h₂ B
    rw [eqToHom_refl, Category.comp_id] at hφ
    rw [hφ]
    exact hcomp _ φ₂ (h₂ B)
  refine ⟨{ underlying := E0
            linearization := ⟨lin₀.hTriple, lin₀.linNeg, lin₀.linZero, lin₀.lin_differential⟩
            sourceDescent := D'
            presentationSquare := hs₁
            equivariant := hequiv hA E0.morphism E.underlying.morphism hj E.equivariant },
    j, hA, hjeq, hj, ⟨?_⟩, ⟨?_⟩⟩
  · exact eqToIso ((twoTermPresentation_neg E0).symm.trans ((congrArg (fun p => p.neg) hP).trans hn))
      ≪≫ biprod.mapIso (eqToIso (twoTermPresentation_neg E.underlying)) (Iso.refl F)
  · exact eqToIso ((twoTermPresentation_zero E0).symm.trans
      ((congrArg (fun p => p.zero) hP).trans hz)) ≪≫
      biprod.mapIso (eqToIso (twoTermPresentation_zero E.underlying)) (Iso.refl F)

end HodgeAtoms
