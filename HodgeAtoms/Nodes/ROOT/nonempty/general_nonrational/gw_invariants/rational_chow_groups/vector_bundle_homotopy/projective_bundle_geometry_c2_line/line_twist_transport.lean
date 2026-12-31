module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stack_tautological_line_subbundle
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_tautological_line_subbundle.stackFiniteLocallyFree_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_projective_bundle_public.stackProjectiveBundleStack

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open TauCeti.AlgebraicGeometry
open scoped MonoidalCategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- A factorization of a morphism through a tensor product transports along equalities of the
objects involved. -/
theorem exists_iso_whiskerRight_of_heq {X : Scheme.{u}}
    {M M' N N' A A' B B' : FiniteLocallyFreeSheaf X}
    (hM : M = M') (hN : N = N') (hA : A = A') (hB : B = B')
    (i : M ⟶ A ⊗ B) (i' : N ⟶ A)
    (h : ∀ (j : M' ⟶ A' ⊗ B') (_ : HEq j.hom i.hom) (j' : N' ⟶ A') (_ : HEq j'.hom i'.hom),
      ∃ k : M' ≅ N' ⊗ B', j = k.hom ≫ j' ▷ B') :
    ∃ k : M ≅ N ⊗ B, i = k.hom ≫ i' ▷ B := by
  subst hM hN hA hB
  exact h i HEq.rfl i' HEq.rfl

/-- The pullback of a module along the projection of `P(F)`, at a test point. -/
theorem stackFiniteLocallyFree_pullback_proj_pullback {S : Scheme.{u}} (Y : StackOver S)
    (hY : IsDeligneMumford Y.X) (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
    (q : StackInGroupoids.Hom (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X Y.X)
    (hq : q = (stackProjectiveBundleProj Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).left)
    (G : StackFiniteLocallyFreeModule Y.X)
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    (stackFiniteLocallyFree_pullback q G).pullback y =
      G.pullback (stackProjTestPoint Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y) := by
  subst hq
  rfl

/-- The tautological line of `P(F)` pulled back along a map `e`, at a test point `z`, is the
tautological line at the image of `z`. -/
theorem tautologicalLineModule_pullback_pullback {S : Scheme.{u}} (Y : StackOver S)
    (hY : IsDeligneMumford Y.X) (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
    {Z : StackInGroupoids.{u}}
    (e : StackInGroupoids.Hom Z (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X)
    (z : Z.toSchPseudofunctor.CoGrothendieck) :
    (stackFiniteLocallyFree_pullback e (tautologicalLineModule Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF))).pullback z =
      tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)
        ((Pseudofunctor.CoGrothendieck.map e).obj z) :=
  rfl

/-- The tautological line of `P(F)` at a test point. -/
theorem tautologicalLineModule_pullback {S : Scheme.{u}} (Y : StackOver S)
    (hY : IsDeligneMumford Y.X) (F : StackFiniteLocallyFreeModule Y.X) {ρ : ℕ}
    (hF : ∀ (x : Y.X.toSchPseudofunctor.CoGrothendieck) (t : x.base), (F.pullback x).rank t = ρ)
    (y : (stackProjectiveBundleStack Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).X.toSchPseudofunctor.CoGrothendieck) :
    (tautologicalLineModule Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF)).pullback y =
      tautologicalLineObj Y hY (stackFiniteLocallyFree_toEtale F)
        (stackFiniteLocallyFree_toEtale_hasRank hY F ρ hF) y :=
  rfl

end HodgeAtoms.Stack
