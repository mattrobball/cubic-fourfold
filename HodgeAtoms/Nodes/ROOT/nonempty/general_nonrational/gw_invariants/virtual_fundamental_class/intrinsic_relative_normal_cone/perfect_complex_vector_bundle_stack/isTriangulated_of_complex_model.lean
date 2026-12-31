module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Algebra.Homology.InternalHomComplex.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.CategoryTheory.Triangulated.Opposite.Functor
public import Mathlib.CategoryTheory.Shift.Localization
import StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.DerivedHomSourceTriangulated
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.perfect_complex_vector_bundle_stack.internal_hom_complex_degreewise_split

public noncomputable section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open CategoryTheory.Pretriangulated
open CategoryTheory.Pretriangulated.Opposite
open scoped CategoryTheory.Pretriangulated.Opposite

universe v u w

namespace HodgeAtoms

/-- Let `A` be an abelian closed monoidal category with countable products and a chosen derived
category, `I` a cochain complex in `A`, and `D` a contravariant functor from the derived
category to itself. If `D` composed with the localization `Q` is isomorphic to the localization
of the contravariant internal Hom complex into `I`, then some choice of shift-compatibility on
`D` makes it a triangulated functor. -/
theorem exists_commShift_isTriangulated_of_complex_model
    {A : Type u} [Category.{v} A] [Abelian A]
    [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalClosed A]
    [HasCountableProducts A] [HasDerivedCategory.{w} A]
    (I : CochainComplex A ℤ)
    (D : (DerivedCategory A)ᵒᵖ ⥤ DerivedCategory A)
    (e : (TauCeti.internalHomComplexFunctor A).flip.obj I ⋙ DerivedCategory.Q ≅
      DerivedCategory.Q.op ⋙ D) :
    ∃ _ : D.CommShift ℤ, D.IsTriangulated := by
  let G := (TauCeti.internalHomComplexFunctor A).flip.obj I
  letI : G.CommShift ℤ := internalHomComplexFlipCommShift (C := A) I
  let W : MorphismProperty (CochainComplex A ℤ)ᵒᵖ :=
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ)).op
  let L : (CochainComplex A ℤ)ᵒᵖ ⥤ (DerivedCategory A)ᵒᵖ :=
    (DerivedCategory.Q (C := A)).op
  haveI : L.IsLocalization W := inferInstance
  letI : Localization.Lifting L W (G ⋙ DerivedCategory.Q) D := ⟨e.symm⟩
  letI : D.CommShift ℤ :=
    Functor.commShiftOfLocalization L W ℤ (G ⋙ DerivedCategory.Q) D
  haveI hcompat :
      NatTrans.CommShift
        (Localization.Lifting.iso L W (G ⋙ DerivedCategory.Q) D).hom ℤ :=
    NatTrans.commShift_iso_hom_of_localization L W ℤ (G ⋙ DerivedCategory.Q) D
  refine ⟨inferInstance, ?_⟩
  refine ⟨fun T hT => ?_⟩
  obtain ⟨T₀, hT₀, ⟨eT⟩⟩ := (Pretriangulated.mem_distTriang_op_iff' T).1 hT
  obtain ⟨S, σ, ⟨e₀⟩⟩ :=
    Stacks.Homology.DegreewiseSplitTriangle.exists_iso_Q_mapTriangle_triangleOfDegreewiseSplit
      T₀ hT₀
  let Tds := CochainComplex.triangleOfDegreewiseSplit S σ
  refine Pretriangulated.isomorphic_distinguished _
    (Stacks.Homology.DegreewiseSplitTriangle.Q_mapTriangle_triangleOfDegreewiseSplit_distinguished
      (internalHomComplexDegreewiseSplitShortComplex S I)
      (internalHomComplexDegreewiseSplitting S σ I)) _ ?_
  exact D.mapTriangle.mapIso
      (eT ≪≫ (Pretriangulated.triangleOpEquivalence (DerivedCategory A)).functor.mapIso
          (Iso.op e₀.symm) ≪≫
        Stacks.CategoryTheory.OppositeShift.opTriangleMapTriangleIso DerivedCategory.Q Tds) ≪≫
    ((CategoryTheory.Functor.mapTriangleCompIso DerivedCategory.Q.op D).app _).symm ≪≫
    (CategoryTheory.Functor.mapTriangleIso
      (Localization.Lifting.iso L W (G ⋙ DerivedCategory.Q) D)).app _ ≪≫
    (CategoryTheory.Functor.mapTriangleCompIso G DerivedCategory.Q).app _ ≪≫
    DerivedCategory.Q.mapTriangle.mapIso
      (internalHomComplexDegreewiseSplitTriangleIso S σ I)

end HodgeAtoms
