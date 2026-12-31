module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.BifunctorShift
import StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
import StacksFrontier.CategoryTheory.Triangulated.Localization.Pretriangulated

public section

open CategoryTheory
open Stacks.SheafOfModules.Tensor.Reduction

namespace HodgeAtoms.Stack

/-- A functor induced on the derived category by totalizing an additive
bifunctor against a fixed complex preserves distinguished triangles. -/
theorem derivedTensorLeft_triangulated_of_complex
    {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    (F : A ⥤ A ⥤ A) [F.Additive] [∀ X, (F.obj X).Additive]
    [∀ K M : CochainComplex A ℤ, K.HasMapBifunctor M F]
    (K : CochainComplex A ℤ) (D : DerivedCategory A ⥤ DerivedCategory A)
    (e : DerivedCategory.Q ⋙ D ≅ F.map₂CochainComplex.obj K ⋙ DerivedCategory.Q) :
    ∃ _ : D.CommShift ℤ, D.IsTriangulated := by
  let q := HomotopyCategory.quotient A (ComplexShape.up ℤ)
  let Q := DerivedCategory.Qh (C := A)
  let W := HomotopyCategory.quasiIso A (ComplexShape.up ℤ)
  let w := HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ)
  let P := bifunctorPhi F K
  let G := F.map₂CochainComplex.obj K
  let c := DerivedCategory.quotientCompQhIso A
  let t : q ⋙ (Q ⋙ D) ≅ q ⋙ (P ⋙ Q) :=
    (Functor.associator q Q D).symm ≪≫ Functor.isoWhiskerRight c D ≪≫ e ≪≫
      Functor.isoWhiskerLeft G c.symm ≪≫ (Functor.associator G q Q).symm ≪≫
      Functor.isoWhiskerRight (bifunctorPhiFactors F K).symm Q ≪≫ Functor.associator q P Q
  let : Localization.Lifting Q W (P ⋙ Q) D :=
    ⟨Localization.liftNatIso q w _ _ (Q ⋙ D) (P ⋙ Q) t⟩
  let : P.CommShift ℤ := bifunctorXi F K
  have : P.IsTriangulated := bifunctorPhi_isTriangulated F K
  exact ⟨Functor.commShiftOfLocalization Q W ℤ (P ⋙ Q) D,
    Stacks.CategoryTheory.Functor.isTriangulated_of_localization Q W (P ⋙ Q) D⟩

end HodgeAtoms.Stack
