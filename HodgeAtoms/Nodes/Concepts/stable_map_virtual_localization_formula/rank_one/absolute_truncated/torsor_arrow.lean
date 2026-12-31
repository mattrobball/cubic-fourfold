module

public import HodgeAtoms.Nodes.Concepts.dm_derived_pullback_square_of_two_cell
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.Pullback
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.truncated_equivariant_obstruction_theory_public.dmTruncation
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.lifted_cell
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.restricted_arrow
import HodgeAtoms.Nodes.Concepts.stable_map_virtual_localization_formula.rank_one.absolute_truncated.restricted_cotangent

/-!
# The restricted cover and its obstruction arrow
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry HodgeAtoms.Stack
open scoped Bicategory Pseudofunctor.StrongTrans MonObj

namespace HodgeAtoms

universe u

attribute [local instance] smallEtaleHasDerivedCategory
set_option backward.isDefEq.respectTransparency false
set_option cleanup.letToHave false
set_option quotPrecheck false

local notation "Cell(" A ", " B "; " a ", " b ")" =>
  @CategoryTheory.Iso (StackInGroupoids.toSchPseudofunctor A ⟶ StackInGroupoids.toSchPseudofunctor B)
    (Pseudofunctor.StrongTrans.homCategory) a b

/-- Let the obstruction arrow of `E`, pulled back to a cover `P` of `Y`, be the pullback of a truncated
arrow `φ` on `X`. Restrict `E` along an étale map `Y' ⟶ Y` over an equivalence of the bases, and the
cover along an étale map `P' ⟶ P` such that `P' ⟶ X` factors through `i : Z ⟶ X`. Then the torsor lifts
to the new base, its square with `P'` has an invertible comparison of cotangent complexes, and the
obstruction arrow of the restriction is the pullback of the restriction of `φ` to `Z`. -/
theorem exists_restrictedTorsorArrow
    {Y B Y' B' P P' : StackInGroupoids.{u}} {V : Scheme.{u}}
    {f : StackInGroupoids.Hom Y B} {f' : StackInGroupoids.Hom Y' B'}
    {hY : IsDeligneMumford Y} {hY' : IsDeligneMumford Y'}
    (hP : IsDeligneMumford P) (hP' : IsDeligneMumford P')
    {hB : IsAlgebraicStack B} {hB' : IsAlgebraicStack B'} (hU : IsAlgebraicStack (schemeStack V))
    {ν : StackInGroupoids.Hom Y' Y} {l : StackInGroupoids.Hom B' B}
    {e : (ν ≫ f : Y'.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ f' ≫ l}
    (q : StackInGroupoids.Hom P Y) (u : StackInGroupoids.Hom P (schemeStack V))
    (b : StackInGroupoids.Hom (schemeStack V) B)
    (c : (q ≫ f : P.toSchPseudofunctor ⟶ B.toSchPseudofunctor) ≅ u ≫ b)
    (q' : StackInGroupoids.Hom P' Y') (κ : StackInGroupoids.Hom P' P)
    (u' : StackInGroupoids.Hom P' (schemeStack V)) (hu : κ.vcomp u = u')
    (cq : Cell(P', Y; q'.vcomp ν, κ.vcomp q))
    (hν : IsRepresentableWith (HoldsViaSome @Etale) ν)
    (hκ : IsRepresentableWith (HoldsViaSome @Etale) κ) (hl : l.IsFiberwiseEquiv)
    (E : RelativePerfectObstructionTheory f hY hB)
    (E' : RelativePerfectObstructionTheory f' hY' hB') (pull : E.Pullback E' ν l e)
    (C : RelativeDmCotangentPresentation u) (C' : RelativeDmCotangentPresentation (u'))
    -- the arrow on `X` and its restriction to `Z`
    {S : Scheme.{u}} {X Z : StackInGroupoids.{u}} {x : StackInGroupoids.Hom X (schemeStack S)}
    {z : StackInGroupoids.Hom Z (schemeStack S)} (hX : IsDeligneMumford X) (hZ : IsDeligneMumford Z)
    (hS : IsAlgebraicStack (schemeStack S))
    (CX : RelativeDmCotangentPresentation x) (CZ : RelativeDmCotangentPresentation z)
    (i : StackInGroupoids.Hom Z X)
    (ci : (i ≫ x : Z.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅
      z ≫ 𝟙 (schemeStack S).toSchPseudofunctor)
    (p : StackInGroupoids.Hom P X) (t : StackInGroupoids.Hom (schemeStack V) (schemeStack S))
    (cx : (p ≫ x : P.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ u ≫ t)
    (p' : StackInGroupoids.Hom P' Z) (cp : Cell(P', X; κ.vcomp p, p'.vcomp i))
    (cz : (p' ≫ z : P'.toSchPseudofunctor ⟶ (schemeStack S).toSchPseudofunctor) ≅ u' ≫ t)
    {K : DerivedCategory (DifferentialStackModules X)}
    (φ : K ⟶ (DerivedCategory.TStructure.t.truncGE (-1)).obj (CX.cotangentObject hX hS))
    (j : (dmStackDerivedPullback q hY hP).obj (DerivedCategory.Q.obj E.resolution) ≅
      (dmStackDerivedPullback p hX hP).obj K)
    (hj : (dmStackDerivedPullback q hY hP).map E.morphism ≫
        (RelativeDmCotangentDescent hY hP hB hU f u q b c E.presentation C).val ≫
        (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ =
      j.hom ≫ dmTruncatedPullback p hX hP φ ≫ (DerivedCategory.TStructure.t.truncGE (-1)).map
        (RelativeDmCotangentDescent hX hP hS hU x u p t cx CX C).val)
    (hiso : IsIso (RelativeDmCotangentDescent hY hP hB hU f u q b c E.presentation C).val) :
    ∃ (b' : StackInGroupoids.Hom (schemeStack V) B')
      (_ : Nonempty (Cell(schemeStack V, B; b'.vcomp l, b)))
      (c' : (q' ≫ f' : P'.toSchPseudofunctor ⟶ B'.toSchPseudofunctor) ≅ u' ≫ b'),
      IsIso (RelativeDmCotangentDescent hY' hP' hB' hU f' u' q' b' c' E'.presentation C').val ∧
    (dmStackDerivedPullback q' hY' hP').map E'.morphism ≫
        (RelativeDmCotangentDescent hY' hP' hB' hU f' (u') q' b' c' E'.presentation C').val ≫
        (DerivedCategory.TStructure.t.truncGEπ (-1)).app _ =
      ((dmStackDerivedPullback q' hY' hP').mapIso pull.comparison.symm ≪≫
        (dmDerivedPullbackSquareOfTwoCell ν q' q κ cq hY hY' hP hP').app
          (DerivedCategory.Q.obj E.resolution) ≪≫
        (dmStackDerivedPullback κ hP hP').mapIso j ≪≫
        (dmDerivedPullbackSquareOfTwoCell p κ i p' cp hX hP hZ hP').app K).hom ≫
      dmTruncatedPullback p' hZ hP'
        (dmTruncatedPullback i hX hZ φ ≫ (DerivedCategory.TStructure.t.truncGE (-1)).map
          (RelativeDmCotangentDescent hX hZ hS hS x z i (𝟙 (schemeStack S).toSchPseudofunctor) ci
            CX CZ).val) ≫
      (DerivedCategory.TStructure.t.truncGE (-1)).map
        (RelativeDmCotangentDescent hZ hP' hS hU z (u') p' t cz CZ C').val := by
  subst hu
  obtain ⟨b', β, c', h⟩ := exists_liftedCell l hl b f' q' (κ.vcomp u)
    (Bicategory.associator (B := SchPseudofunctor.{u}) q' f' l ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q' e.symm ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) q' ν f).symm ≪≫
      Bicategory.whiskerRightIso (B := SchPseudofunctor.{u}) cq f ≪≫
      Bicategory.associator (B := SchPseudofunctor.{u}) κ q f ≪≫
      Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) κ c ≪≫
      (Bicategory.associator (B := SchPseudofunctor.{u}) κ u b).symm)
  have aux : ∀ {a₁ a₂ a₃ a₄ a₅ : P'.toSchPseudofunctor ⟶ B.toSchPseudofunctor} (x₁ : a₁ ≅ a₂)
      (x₂ : a₃ ≅ a₂) (x₃ : a₄ ≅ a₃) (y : a₁ ≅ a₅) (w : a₄ ≅ a₅),
      y = x₁ ≪≫ x₂.symm ≪≫ x₃.symm ≪≫ w → w = x₃ ≪≫ x₂ ≪≫ x₁.symm ≪≫ y := by
    intro a₁ a₂ a₃ a₄ a₅ x₁ x₂ x₃ y w hy
    rw [hy]
    ext
    simp
  have hc := aux _ (Bicategory.whiskerLeftIso (B := SchPseudofunctor.{u}) q' e) _ _ _ h
  exact ⟨b', ⟨β⟩, c',
    isIso_restrictedTorsorCotangent hP hP' hU q u b c q' κ b' β c' cq hc hν hκ hl E.presentation
      E'.presentation C C' hiso,
    restrictedTorsorArrow_eq hP hP' hU q u b c q' κ b' β c' cq hc E E' pull C C' hX hZ hS CX CZ i ci
      p t cx p' cp cz φ j hj⟩

end HodgeAtoms
