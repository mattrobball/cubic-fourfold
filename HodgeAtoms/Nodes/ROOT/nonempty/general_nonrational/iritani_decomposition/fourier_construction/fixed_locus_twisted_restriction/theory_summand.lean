module

public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.RelativePerfectObstructionTheory
public import HodgeAtoms.Nodes.«def».stack_layer.relative_perfect_obstruction_theory_public.smallEtaleHasDerivedCategory
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.bf_extension_criterion.relative_dm_cotangent_descent.relative_dm_cotangent_pasting

public noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry DerivedCategory
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

attribute [local instance] smallEtaleHasDerivedCategory

/-- A summand of a relative obstruction theory. The theory `E` of `X` over `A`,
pulled back along `π : Y ⟶ X`, maps to the theory `G` of `Y` over `D`, over a
map of the bases, and the map commutes with the two arrows to the cotangent
complexes. -/
structure TheorySummand {X A Y D : StackInGroupoids.{0}}
    {hX : IsDeligneMumford X} {hA : IsAlgebraicStack A}
    {hY : IsDeligneMumford Y} {hD : IsAlgebraicStack D}
    {i : X.toSchPseudofunctor ⟶ A.toSchPseudofunctor}
    {k : Y.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    (E : RelativePerfectObstructionTheory i hX hA)
    (G : RelativePerfectObstructionTheory k hY hD)
    (π : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor) where
  /-- The map of the bases. -/
  base : D.toSchPseudofunctor ⟶ A.toSchPseudofunctor
  /-- The square of the two theories commutes. -/
  cell : π ≫ i ≅ k ≫ base
  /-- The map from the pulled back theory. -/
  arrow : (dmStackDerivedPullback π hX hY).obj (Q.obj E.resolution) ⟶ Q.obj G.resolution
  arrow_morphism : arrow ≫ G.morphism =
    (dmStackDerivedPullback π hX hY).map E.morphism ≫
      (RelativeDmCotangentDescent hX hY hA hD i k π base cell E.presentation G.presentation).val

/-- Every theory is a summand of itself, along the identity. -/
def TheorySummand.refl {X A : StackInGroupoids.{0}}
    {hX : IsDeligneMumford X} {hA : IsAlgebraicStack A}
    {i : X.toSchPseudofunctor ⟶ A.toSchPseudofunctor}
    (E : RelativePerfectObstructionTheory i hX hA) :
    TheorySummand E E (𝟙 X.toSchPseudofunctor) where
  base := 𝟙 A.toSchPseudofunctor
  cell := (Bicategory.leftUnitor (a := X.toSchPseudofunctor) (b := A.toSchPseudofunctor) i).trans
    (Bicategory.rightUnitor (a := X.toSchPseudofunctor) (b := A.toSchPseudofunctor) i).symm
  arrow := (dmDerivedPullbackIdentityIso X hX).hom.app (Q.obj E.resolution)
  arrow_morphism := by
    have h := (relativeDmCotangent_pasting hX hX hX hA hA hA
      (𝟙 X.toSchPseudofunctor) (𝟙 A.toSchPseudofunctor)
      (𝟙 X.toSchPseudofunctor) (𝟙 A.toSchPseudofunctor)
      ((Bicategory.leftUnitor (a := X.toSchPseudofunctor) (b := A.toSchPseudofunctor) i).trans
        (Bicategory.rightUnitor (a := X.toSchPseudofunctor) (b := A.toSchPseudofunctor) i).symm)
      ((Bicategory.leftUnitor (a := X.toSchPseudofunctor) (b := A.toSchPseudofunctor) i).trans
        (Bicategory.rightUnitor (a := X.toSchPseudofunctor) (b := A.toSchPseudofunctor) i).symm)
      E.presentation E.presentation E.presentation).1
    have nat := (dmDerivedPullbackIdentityIso X hX).hom.naturality E.morphism
    exact nat.symm.trans (congrArg (fun z => _ ≫ z) h.symm)

/-- Summands compose: a summand of `G` along `π` and a summand of `G'`
along `x` give a summand of `G'` along the composite. -/
def TheorySummand.comp {X A Y D P D' : StackInGroupoids.{0}}
    {hX : IsDeligneMumford X} {hA : IsAlgebraicStack A}
    {hY : IsDeligneMumford Y} {hD : IsAlgebraicStack D}
    {hP : IsDeligneMumford P} {hD' : IsAlgebraicStack D'}
    {i : X.toSchPseudofunctor ⟶ A.toSchPseudofunctor}
    {k : Y.toSchPseudofunctor ⟶ D.toSchPseudofunctor}
    {k' : P.toSchPseudofunctor ⟶ D'.toSchPseudofunctor}
    {E : RelativePerfectObstructionTheory i hX hA}
    {G : RelativePerfectObstructionTheory k hY hD}
    {G' : RelativePerfectObstructionTheory k' hP hD'}
    {π : Y.toSchPseudofunctor ⟶ X.toSchPseudofunctor}
    {x : P.toSchPseudofunctor ⟶ Y.toSchPseudofunctor}
    (S : TheorySummand E G π) (T : TheorySummand G G' x) :
    TheorySummand E G' (x ≫ π) where
  base := T.base ≫ S.base
  cell := (Bicategory.associator (a := P.toSchPseudofunctor) (b := Y.toSchPseudofunctor)
      (c := X.toSchPseudofunctor) (d := A.toSchPseudofunctor) x π i).trans
    ((Bicategory.whiskerLeftIso (a := P.toSchPseudofunctor) (b := Y.toSchPseudofunctor)
      (c := A.toSchPseudofunctor) x S.cell).trans
    ((Bicategory.associator (a := P.toSchPseudofunctor) (b := Y.toSchPseudofunctor)
      (c := D.toSchPseudofunctor) (d := A.toSchPseudofunctor) x k S.base).symm.trans
    ((Bicategory.whiskerRightIso (a := P.toSchPseudofunctor) (b := D.toSchPseudofunctor)
      (c := A.toSchPseudofunctor) T.cell S.base).trans
    (Bicategory.associator (a := P.toSchPseudofunctor) (b := D'.toSchPseudofunctor)
      (c := D.toSchPseudofunctor) (d := A.toSchPseudofunctor) k' T.base S.base))))
  arrow := (dmDerivedPullbackCompIso π x hX hY hP).hom.app (Q.obj E.resolution) ≫
    (dmStackDerivedPullback x hY hP).map S.arrow ≫ T.arrow
  arrow_morphism := by
    have paste := (relativeDmCotangent_pasting hX hY hP hA hD hD' π S.base x T.base S.cell T.cell
      E.presentation G.presentation G'.presentation).2.1
    have nat := (dmDerivedPullbackCompIso π x hX hY hP).hom.naturality E.morphism
    have h1 : (dmStackDerivedPullback x hY hP).map S.arrow ≫ T.arrow ≫ G'.morphism =
        (dmStackDerivedPullback x hY hP).map ((dmStackDerivedPullback π hX hY).map E.morphism) ≫
          (dmStackDerivedPullback x hY hP).map (RelativeDmCotangentDescent hX hY hA hD i k π
            S.base S.cell E.presentation G.presentation).val ≫
          (RelativeDmCotangentDescent hY hP hD hD' k k' x T.base T.cell
            G.presentation G'.presentation).val := by
      rw [T.arrow_morphism, ← Category.assoc, ← Functor.map_comp, S.arrow_morphism,
        Functor.map_comp, Category.assoc]
    rw [Category.assoc, Category.assoc, h1]
    refine Eq.trans ?_ (congrArg
      (fun z => (dmStackDerivedPullback (x ≫ π) hX hP).map E.morphism ≫ z) paste.symm)
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (fun z => z ≫ _) nat.symm).trans (Category.assoc _ _ _))

end HodgeAtoms.Stack
