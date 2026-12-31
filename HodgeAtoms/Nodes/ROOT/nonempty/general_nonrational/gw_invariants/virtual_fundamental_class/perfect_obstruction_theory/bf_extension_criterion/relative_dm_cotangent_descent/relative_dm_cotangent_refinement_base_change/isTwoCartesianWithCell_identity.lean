module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change
public import HodgeAtoms.Nodes.«def».chow.virtual_localization.equivariant_conormal_differential.base_change.api
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.groupoid_valued
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Equivalence

public noncomputable section

open CategoryTheory Bicategory TauCeti.AlgebraicGeometry HodgeAtoms.Stack Limits
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms

set_option linter.style.haveILetI false in
/-- The identity square on a stack morphism `f : X → S` is 2-Cartesian: the apex is `X`,
the projections are identities, and the comparison cell is the unitors of `f`. Fibrewise the
categorical pullback of `f` along `id_S` recovers the fibre of `X`. -/
@[blueprint "isTwoCartesianWithCell_identity"]
theorem isTwoCartesianWithCell_identity {X S : StackInGroupoids.{u}}
    (f : StackInGroupoids.Hom X S) :
    let e : (𝟙 X.toSchPseudofunctor) ≫ f ≅ f ≫ (𝟙 S.toSchPseudofunctor) :=
      (Bicategory.leftUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).trans
        (Bicategory.rightUnitor (a := X.toSchPseudofunctor) (b := S.toSchPseudofunctor) f).symm
    IsTwoCartesianWithCell f (𝟙 S.toSchPseudofunctor) (𝟙 X.toSchPseudofunctor) f e := by
  intro e
  let sq : TwoCartesianSquare f (𝟙 S.toSchPseudofunctor) :=
  { isGroupoidValued_source := X.isGroupoid
    isGroupoidValued_target := S.isGroupoid
    isGroupoidValued_base := S.isGroupoid
    apex := X.toSchPseudofunctor
    fst := 𝟙 X.toSchPseudofunctor
    snd := f
    comm := e
    isEquivalence := fun b => by
      let Fb := (f.app ⟨b⟩).toFunctor
      let idS := ((𝟙 S.toSchPseudofunctor :
          S.toSchPseudofunctor ⟶ S.toSchPseudofunctor).app ⟨b⟩).toFunctor
      let idX := ((𝟙 X.toSchPseudofunctor :
          X.toSchPseudofunctor ⟶ X.toSchPseudofunctor).app ⟨b⟩).toFunctor
      have hS : idS = 𝟭 ↑(S.toSchPseudofunctor.obj ⟨b⟩) := by
        change ((Pseudofunctor.StrongTrans.id S.toSchPseudofunctor).app ⟨b⟩).toFunctor = 𝟭 _
        exact Cat.Hom.id_toFunctor
      have hX : idX = 𝟭 ↑(X.toSchPseudofunctor.obj ⟨b⟩) := by
        change ((Pseudofunctor.StrongTrans.id X.toSchPseudofunctor).app ⟨b⟩).toFunctor = 𝟭 _
        exact Cat.Hom.id_toFunctor
      letI : idS.IsEquivalence := by
        rw [hS]
        infer_instance
      letI : (CategoricalPullback.π₁ Fb idS).IsEquivalence :=
        CategoricalPullback.isEquivalence_π₁ Fb idS
      -- Comparison functor Ψ satisfies Ψ ⋙ π₁ = idX ≅ 𝟭, hence is an equivalence
      -- (same route as isEquivalence_toFunctorToCategoricalPullback_idLeft).
      have key : ∀ Ψ : ↑(X.toSchPseudofunctor.obj ⟨b⟩) ⥤ CategoricalPullback Fb idS,
          Ψ ⋙ CategoricalPullback.π₁ Fb idS = idX → Ψ.IsEquivalence := by
        intro Ψ hΨ
        letI : (Ψ ⋙ CategoricalPullback.π₁ Fb idS).IsEquivalence := by
          rw [hΨ, hX]
          infer_instance
        exact Functor.isEquivalence_of_comp_right Ψ (CategoricalPullback.π₁ Fb idS)
      exact key _ rfl }
  exact IsTwoCartesianWithCell.of_square sq rfl HEq.rfl HEq.rfl HEq.rfl

end HodgeAtoms
