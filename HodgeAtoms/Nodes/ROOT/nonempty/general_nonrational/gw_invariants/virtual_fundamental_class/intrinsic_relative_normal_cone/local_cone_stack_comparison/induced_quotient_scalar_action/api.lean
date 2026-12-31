module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.induced_quotient_scalar_action
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.induced_quotient_scalar_action
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.induced_quotient_scalar_action.clauses

public section

open CategoryTheory Bicategory AlgebraicGeometry Opposite MonoidalCategory
open TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

local notation "PB" T:arg => Scheme.Modules.pullback (Over.hom T)
local notation "LinearForms" M:arg O:arg =>
  Pseudofunctor.presheafHom (Scheme.Modules.pseudofunctor.comp Bicategory.Adj.forget₁) M O

theorem IsInducedQuotientScalarAction_of {S : Scheme.{u}}
    {Q₁ : LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u + 1, u + 1}}
    [∀ T, LocallySmall.{u} (Q₁.obj T)]
    {A₁ B₁ : Sheaf (Scheme.fppfTopology.over S) AddCommGrpCat.{u}}
    {d₁ : A₁ ⟶ B₁}
    (ι : Q₁ ⟶ abelianQuotientStack (Scheme.fppfTopology.over S) A₁ B₁ d₁)
    {M N : S.Modules}
    (e₁ : A₁.obj ⋙ forget AddCommGrpCat ≅ LinearForms M (𝟙_ (Scheme.Modules S)))
    (e₂ : B₁.obj ⋙ forget AddCommGrpCat ≅ LinearForms N (𝟙_ (Scheme.Modules S)))
    [∀ T : Over S, HasWeakSheafify ((Scheme.fppfTopology.over S).over T) (Type u)]
    [∀ T : Over S, ((Scheme.fppfTopology.over S).over T).WEqualsLocallyBijective (Type u)]
    (isGroupoid₁ : ∀ T : (Over S)ᵒᵖ, IsGroupoid ((Pseudofunctor.shrinkHoms Q₁ :
      LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}).obj ⟨T⟩))
    (isStack₁ : (Pseudofunctor.shrinkHoms Q₁ :
      LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1}).IsStack (Scheme.fppfTopology.over S))
    (act₁ : Cones.PointedContractingA1Action (schemeStack S)
      (StackOver.ofSlice (Pseudofunctor.shrinkHoms Q₁) isGroupoid₁ isStack₁).X
      (StackOver.ofSlice (Pseudofunctor.shrinkHoms Q₁) isGroupoid₁ isStack₁).toBase
      (HodgeAtoms.schemeStackMap (𝟙 S)))
    (a : ∀ T : Over S, Γ(T.left, ⊤) →
      (((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).obj A₁ ⟶
        ((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).obj A₁)) (b : ∀ T : Over S, Γ(T.left, ⊤) →
      (((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).obj B₁ ⟶
        ((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).obj B₁)) (comm : ∀ T r, ((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).map d₁ ≫ b T r =
      a T r ≫ ((Scheme.fppfTopology.over S).overPullback AddCommGrpCat.{u} T).map d₁)
    (hSc : IsInducedQuotientScalarActionScales e₁ e₂ a b)
    (s : ∀ T : Over S, Γ(T.left, ⊤) → Q₁.obj ⟨op T⟩ ⥤ Q₁.obj ⟨op T⟩) (hs : ∀ T r, s T r ⋙ (ι.app ⟨op T⟩).toFunctor =
      (ι.app ⟨op T⟩).toFunctor ⋙ QuotientObject.pushforward (a T r) (b T r) (comm T r))
    (compare : IsInducedQuotientScalarActionCompare act₁ (fun T => ShrinkHoms.functor (Q₁.obj ⟨op T⟩) ⋙ inclFibre (F := (Pseudofunctor.shrinkHoms Q₁ :
      LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})) T.left T.hom) s)
    (hUnit : IsInducedQuotientScalarActionUnit ι act₁
          (fun T => ShrinkHoms.functor (Q₁.obj ⟨op T⟩) ⋙ inclFibre (F := (Pseudofunctor.shrinkHoms Q₁ :
      LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})) T.left T.hom)
          a b comm s hs compare)
    (hMul : IsInducedQuotientScalarActionMul ι act₁
          (fun T => ShrinkHoms.functor (Q₁.obj ⟨op T⟩) ⋙ inclFibre (F := (Pseudofunctor.shrinkHoms Q₁ :
      LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})) T.left T.hom)
          a b comm s hs compare)
    (hZero : IsInducedQuotientScalarActionZero ι isGroupoid₁ isStack₁ act₁ a b comm s hs compare)
    (hRestrict : IsInducedQuotientScalarActionRestrict ι act₁
          (fun T => ShrinkHoms.functor (Q₁.obj ⟨op T⟩) ⋙ inclFibre (F := (Pseudofunctor.shrinkHoms Q₁ :
      LocallyDiscrete (Over S)ᵒᵖ ⥤ᵖ Cat.{u, u + 1})) T.left T.hom)
          a b comm s hs compare) :
    IsInducedQuotientScalarAction ι e₁ e₂ isGroupoid₁ isStack₁ act₁ := by
  delta IsInducedQuotientScalarAction
  refine ⟨a, b, comm, hSc, s, hs, compare, ?_, ?_, ?_, ?_⟩
  · with_reducible exact hUnit
  · with_reducible exact hMul
  · with_reducible exact hZero
  · with_reducible exact hRestrict

end HodgeAtoms.Stack
