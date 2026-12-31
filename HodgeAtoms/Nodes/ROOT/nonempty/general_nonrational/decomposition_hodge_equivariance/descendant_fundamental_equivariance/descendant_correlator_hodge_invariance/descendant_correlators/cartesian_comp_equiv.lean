module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.dm_realization.v1.two_cartesian_square
public import HodgeAtoms.Nodes.«def».stack_layer.groupoid_valued
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import TauCeti.AlgebraicGeometry.Stack.StackInGroupoids
public import HodgeAtoms.Nodes.«def».chow.two_cartesian_stack_square
import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Categorical.Equivalence

public noncomputable section

open CategoryTheory Bicategory TauCeti.AlgebraicGeometry Limits
open scoped Bicategory Pseudofunctor.StrongTrans

universe u

namespace HodgeAtoms.Stack

set_option linter.style.haveILetI false in
/-- The square with top the identity of `U`, left `π`, right `π` followed by an
equivalence `s`, and bottom `s` is 2-Cartesian: fibrewise the categorical pullback
of `π ≫ s` along the equivalence `s` recovers the fibre of `U`. -/
@[blueprint "HodgeAtoms.Stack.isTwoCartesian_id_comp_equiv"]
theorem isTwoCartesian_id_comp_equiv
    {U M : TauCeti.AlgebraicGeometry.StackInGroupoids.{u}}
    (π : StackInGroupoids.Hom U M) (s : StackInGroupoids.Hom M M)
    [∀ a, (s.app a).toFunctor.IsEquivalence] :
    IsTwoCartesian (𝟙 U.toSchPseudofunctor) π (Pseudofunctor.StrongTrans.vcomp π s) s := by
  let sq : TwoCartesianSquare (Pseudofunctor.StrongTrans.vcomp π s) s :=
  { isGroupoidValued_source := U.isGroupoid
    isGroupoidValued_target := M.isGroupoid
    isGroupoidValued_base := M.isGroupoid
    apex := U.toSchPseudofunctor
    fst := 𝟙 U.toSchPseudofunctor
    snd := π
    comm := Bicategory.leftUnitor (a := U.toSchPseudofunctor)
      (b := M.toSchPseudofunctor) (Pseudofunctor.StrongTrans.vcomp π s)
    isEquivalence := fun b => by
      let Fb := ((Pseudofunctor.StrongTrans.vcomp π s).app ⟨b⟩).toFunctor
      let Gb := (s.app ⟨b⟩).toFunctor
      let idU := ((𝟙 U.toSchPseudofunctor :
          U.toSchPseudofunctor ⟶ U.toSchPseudofunctor).app ⟨b⟩).toFunctor
      have hU : idU = 𝟭 ↑(U.toSchPseudofunctor.obj ⟨b⟩) := by
        change ((Pseudofunctor.StrongTrans.id U.toSchPseudofunctor).app ⟨b⟩).toFunctor = 𝟭 _
        exact Cat.Hom.id_toFunctor
      letI : Gb.IsEquivalence :=
        inferInstanceAs ((s.app ⟨b⟩).toFunctor.IsEquivalence)
      letI : (CategoricalPullback.π₁ Fb Gb).IsEquivalence :=
        CategoricalPullback.isEquivalence_π₁ Fb Gb
      have key : ∀ Ψ : ↑(U.toSchPseudofunctor.obj ⟨b⟩) ⥤ CategoricalPullback Fb Gb,
          Ψ ⋙ CategoricalPullback.π₁ Fb Gb = idU → Ψ.IsEquivalence := by
        intro Ψ hΨ
        letI : (Ψ ⋙ CategoricalPullback.π₁ Fb Gb).IsEquivalence := by
          rw [hΨ, hU]
          infer_instance
        exact Functor.isEquivalence_of_comp_right Ψ (CategoricalPullback.π₁ Fb Gb)
      exact key _ rfl }
  exact ⟨sq, rfl, HEq.rfl, HEq.rfl⟩

end HodgeAtoms.Stack
