module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_scheme_basechange_nat
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_fst_scheme_basechange_pb
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.chart_fibre_product_public.chartFibreFst

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- Pulling the projection of a chart fibre product back to a scheme gives an algebraic space.
The representing space is the base change supplied by the second chart. -/
@[blueprint "chart_fibre_fst_scheme_basechange"]
theorem chartFibreFst_schemeBaseChange
    {X : SchPseudofunctor.{u}}
    {P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop}
    (U₁ U₂ : AlgebraicSpaceEtaleObject X P) :
    ∀ (T : Scheme.{u}) (t : yoneda.obj T ⟶ U₁.V.obj),
      ∃ (Z : AlgSpace.{u})
        (k : AlgSpace.toPresheaf.obj Z ⟶ chartFibrePresheaf U₁ U₂)
        (q : AlgSpace.toPresheaf.obj Z ⟶ yoneda.obj T),
        IsPullback k q (chartFibreFst U₁ U₂) t := by
  intro T t
  classical
  -- The second chart `v₂` is representable by algebraic spaces: apply it to `t ≫ v₁`.
  obtain ⟨R, -⟩ := U₂.isEtale.2.2 T
    (HodgeAtoms.Stack.ofPresheafHom t ≫ U₁.v)
  let F : R.space ⟶ chartFibrePresheaf U₁ U₂ :=
    { app := fun b => TypeCat.ofHom fun x =>
        (⟨Discrete.mk (t.app b (R.toBase.app b x)),
          Discrete.mk (pt (U₂.V.obj)
            ((R.equiv b).obj
              (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).fst),
          ((R.equiv b).obj
            (show ULift.{u + 1} (Discrete (R.space.obj b)) from ⟨⟨x⟩⟩)).iso.symm⟩ :
          CategoricalPullback
            (CategoryTheory.ULift.upFunctor ⋙ (U₁.v.app ⟨b⟩).toFunctor)
            (CategoryTheory.ULift.upFunctor ⋙ (U₂.v.app ⟨b⟩).toFunctor))
      naturality := by
        intro b b' w
        ext x
        exact chartFibreFst_schemeBaseChangeNat U₁ U₂ T t R w x }
  refine ⟨⟨R.space, R.isAlgebraicSpace⟩, F, R.toBase, ?_⟩
  exact chartFibreFst_schemeBaseChangePb U₁ U₂ T t R F (fun b x => rfl)

end HodgeAtoms.Stack
