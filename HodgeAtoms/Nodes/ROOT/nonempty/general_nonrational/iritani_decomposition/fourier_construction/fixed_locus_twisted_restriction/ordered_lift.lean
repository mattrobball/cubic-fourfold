module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.ordered_theory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.fourier_construction.fixed_locus_twisted_restriction.restricted_evaluation.api
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.cotangent

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms
open Stack
set_option backward.isDefEq.respectTransparency false
local notation "S" => Spec (CommRingCat.of ℂ)
local notation "Laur" => LaurentPolynomial ℂ

/-- A split ordering cover carries a compatible obstruction theory, and evaluating
its virtual class by pushforward uses exactly the prescribed fixed functional. -/
theorem bigJFixed_orderedLift {B Z : StackOver S}
    (hB : IsSeparatedDMFiniteType B) (hZ : IsSeparatedDMFiniteType Z)
    (p : StackOver.Hom B Z) (I : Type) [Fintype I] {U : Scheme.{0}}
    (u : StackInGroupoids.Hom (schemeStack U) Z.X)
    (hu : IsRepresentableWith (HoldsViaSome @Etale) u)
    (hs : IsRepresentableWith (HoldsViaSome @Surjective) u)
    (R : SpaceRep p.left u)
    (hR : Nonempty (Over.mk (yoneda.map (Sigma.desc fun _ : I => 𝟙 U)) ≅ Over.mk R.toBase)) :
    let A : StackOver S := ⟨schemeStack S, 𝟙 (schemeStack S).toSchPseudofunctor⟩
    let out (T : StackOver S) : StackOver.Hom T A := StackOver.Hom.mk' T.toBase (fun _ _ => rfl)
    ∀ (hA : SmoothAlgebraicStackOfDimension A 0) {r₁ r₀ : ℕ}
      (E : RelativePerfectObstructionTheory (out Z).left hZ.1 hA.1)
      (_hE : BehrendFantechiConeWitness (E := E) hZ hA (out Z) r₁ r₀)
      (v : rationalChowGroup Z.X (0 + (r₀ : ℤ) - r₁) →ₗ[ℚ] Laur),
      ∃ (c : (p.left ≫ (out Z).left : B.X.toSchPseudofunctor ⟶ A.X.toSchPseudofunctor) ≅
          (out B).left ≫ (𝟙 A.X : StackInGroupoids.Hom A.X A.X))
        (E' : RelativePerfectObstructionTheory (out B).left hB.1 hA.1),
        E.IsBaseChangeCompatible E' p.left (𝟙 A.X) c ∧
        ∃ (hE' : BehrendFantechiConeWitness (E := E') hB hA (out B) r₁ r₀)
          (_hp : IsProperMorphismDMStacks hB hZ p) (ordered : Laur),
          ∀ h : IsProperMorphismDMStacks hB hZ p,
            ordered = v (chowProperPushforward ℂ (0 + (r₀ : ℤ) - r₁) hB hZ p h
              (behrendFantechiVirtualClass hB hA (out B) E' hE')) := by
  intro A out hA r₁ r₀ E hE v
  have hp := (bigJFixed_flags_of_fintype hB hZ p I u hu hs R hR).1
  obtain ⟨P⟩ := nonempty_relativeDmCotangentPresentation B hB.1
  let c : (p.left ≫ (out Z).left : B.X.toSchPseudofunctor ⟶ A.X.toSchPseudofunctor) ≅
      (out B).left ≫ (𝟙 A.X : StackInGroupoids.Hom A.X A.X) :=
    (eqToIso (show (p.left ≫ (out Z).left : B.X.toSchPseudofunctor ⟶ A.X.toSchPseudofunctor) =
      (out B).left from Over.w p)) ≪≫ eqToIso (Category.comp_id (obj := StackInGroupoids) (out B).left).symm
  obtain ⟨E', _, hc, _, ⟨hE'⟩⟩ := bigJFixed_ordered_theory (out Z) (out B) p I u hu hs R hR c
    hZ hB hA E hE P
  exact ⟨c,E',hc,hE',hp, v (chowProperPushforward ℂ _ hB hZ p hp
    (behrendFantechiVirtualClass hB hA (out B) E' hE')), fun _ => rfl⟩

end HodgeAtoms
