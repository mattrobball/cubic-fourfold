module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import StacksFrontier.CategoryTheory.Sites.Modules.Colimits
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.Algebra.Homology.Bifunctor.TwoTermSupport
public import TauCeti.Algebra.Homology.TotalComplex.Product

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory MonoidalCategory
open TauCeti.SheafOfModules (ringCatSheaf)

/-- The single-row comparison is natural in the single-term degree: for an object `V` of
`A = SheafOfModules (ringCatSheaf R)` and an integer `j`, the functor sending `M` to
`S.obj (T.obj M)` is `S ⋙ T`, and the row comparison followed by the single-term comparison
gives a natural isomorphism from `S ⋙ T` to `tensorLeft V ⋙ S`. -/
theorem flatSingleRowTensorIso.{u, w} {C : Type u} [SmallCategory C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{u})]
    [HasWeakSheafify J AddCommGrpCat.{u}]
    [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
    (R : Sheaf J CommRingCat.{u})
    [HasDerivedCategory.{w} (SheafOfModules.{u} (ringCatSheaf R))]
    (V : SheafOfModules.{u} (ringCatSheaf R)) (j : ℤ) :
    let A := SheafOfModules.{u} (ringCatSheaf R)
    let K := (CochainComplex.singleFunctor A 0).obj V
    let S := CochainComplex.singleFunctor A j
    let T := (MonoidalCategory.curriedTensor A).map₂CochainComplex.obj K
    ∃ e : S ⋙ T ≅ MonoidalCategory.tensorLeft V ⋙ S,
      ∀ M, e.app M =
        ((MonoidalCategory.curriedTensor A).mapBifunctorSingleRowZeroNatIso V).app (S.obj M) ≪≫
          (HomologicalComplex.singleMapHomologicalComplex (MonoidalCategory.tensorLeft V)
            (ComplexShape.up ℤ) j).app M := by
  intro A K S T
  let row : T ≅ (MonoidalCategory.tensorLeft V).mapHomologicalComplex (ComplexShape.up ℤ) :=
    (MonoidalCategory.curriedTensor A).mapBifunctorSingleRowZeroNatIso V
  let e0 : S ⋙ (MonoidalCategory.tensorLeft V).mapHomologicalComplex (ComplexShape.up ℤ) ≅
      MonoidalCategory.tensorLeft V ⋙ S :=
    HomologicalComplex.singleMapHomologicalComplex (MonoidalCategory.tensorLeft V)
      (ComplexShape.up ℤ) j
  let e : S ⋙ T ≅ MonoidalCategory.tensorLeft V ⋙ S :=
    Functor.isoWhiskerLeft S row ≪≫ e0
  refine ⟨e, ?_⟩
  intro M
  apply Iso.ext
  rfl

end HodgeAtoms.Stack
