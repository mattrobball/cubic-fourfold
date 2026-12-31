module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Sites.Abelian

public section

universe u v uA vA

open CategoryTheory CategoryTheory.Limits

namespace HodgeAtoms.Stack

/-- Degreewise pullback of integer-indexed cochain complexes of sheaves along the slice site
restriction `J.overPullback A X`, with respect to the zero-morphism structures induced by the
abelian instances on `Sheaf J A` and `Sheaf (J.over X) A`. -/
@[blueprint "over_pullback_cochain_complex"]
def overPullbackCochainComplex {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) (X : C) (A : Type uA) [Category.{vA} A]
    [Preadditive A]
    [Abelian (Sheaf J A)] [Abelian (Sheaf (J.over X) A)] :
    @CochainComplex (Sheaf J A) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf J A)).toPreadditive) ℤ _ _ ⥤
      @CochainComplex (Sheaf (J.over X) A) _
        (@Preadditive.preadditiveHasZeroMorphisms _ _
          (inferInstance : Abelian (Sheaf (J.over X) A)).toPreadditive) ℤ _ _ := by
  let zJ : HasZeroMorphisms (Sheaf J A) :=
    @Preadditive.preadditiveHasZeroMorphisms _ _
      (inferInstance : Abelian (Sheaf J A)).toPreadditive
  let zX : HasZeroMorphisms (Sheaf (J.over X) A) :=
    @Preadditive.preadditiveHasZeroMorphisms _ _
      (inferInstance : Abelian (Sheaf (J.over X) A)).toPreadditive
  let R := GrothendieckTopology.overPullback J A X
  let defaultJ : HasZeroMorphisms (Sheaf J A) :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ inferInstance
  let defaultX : HasZeroMorphisms (Sheaf (J.over X) A) :=
    @Preadditive.preadditiveHasZeroMorphisms _ _ inferInstance
  have hZero : @Functor.PreservesZeroMorphisms _ _ _ _ zJ zX R := by
    have aux : ∀ (a a' : HasZeroMorphisms (Sheaf J A))
        (b b' : HasZeroMorphisms (Sheaf (J.over X) A)),
        @Functor.PreservesZeroMorphisms _ _ _ _ a b R →
        @Functor.PreservesZeroMorphisms _ _ _ _ a' b' R := by
      intro a a' b b' h
      obtain rfl : a = a' := Subsingleton.elim _ _
      obtain rfl : b = b' := Subsingleton.elim _ _
      exact h
    exact aux defaultJ zJ defaultX zX ⟨fun _ _ => rfl⟩
  exact @Functor.mapHomologicalComplex ℤ _ _ _ _ zJ zX R hZero (.up ℤ)

end HodgeAtoms.Stack
