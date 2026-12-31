module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Basic
public import TauCeti.AlgebraicGeometry.Sites.Big.Sheaf.Pullback
public import HodgeAtoms.Nodes.«def».picard_stack_scalar_compatible_morphism
import HodgeAtoms.Nodes.«def».stack_layer.slice_extension.total_proj
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
import TauCeti.AlgebraicGeometry.AlgebraicSpace.Basic
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Limits
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.«def».stack_layer.slice_extension
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack





universe u


set_option cleanup.letToHave false in
/-- A fibrewise Picard equivalence intertwining all the structure-sheaf scalar operations. -/
def hasLinearPicardEquivalence
    {D : Type*} [Category* D] {J : GrothendieckTopology D} {O : Sheaf J CommRingCat}
    {P Q : Pseudofunctor (LocallyDiscrete Dᵒᵖ) Cat}
    (L : StructureSheafLinearPicardStack J O P) (M : StructureSheafLinearPicardStack J O Q) : Prop :=
  ∃ picardModel : PicardStackMorphism P Q
    (fun z => L.monoidal z.as.unop)
    (fun z => M.monoidal z.as.unop)
    (fun z => L.symmetric z.as.unop)
    (fun z => M.symmetric z.as.unop)
    (fun f => L.restrictionMonoidal f)
    (fun f => M.restrictionMonoidal f),
  (∀ z : D,
    (picardModel.toStrongTrans.app ⟨op z⟩).toFunctor.IsEquivalence) ∧
  (∃ scalarModel : PicardStackScalarCompatibility L M picardModel,
    (∀ (z : D) (s : O.obj.obj (op z)),
      letI := L.monoidal z
      letI := M.monoidal z
      letI := L.symmetric z
      letI := M.symmetric z
      letI := picardModel.braided ⟨op z⟩
      letI := L.scalarMonoidal z s
      letI := M.scalarMonoidal z s
      CategoryTheory.NatTrans.IsMonoidal ((scalarModel.scalarIso z s).hom)) ∧
    ∀ (z : D) (s t : O.obj.obj (op z))
      (x : P.obj ⟨op z⟩),
      letI := L.monoidal z
      letI : CategoryTheory.MonoidalCategory (Q.obj ⟨op z⟩) :=
        M.monoidal z
      letI := L.symmetric z
      letI := M.symmetric z
      let G := (picardModel.toStrongTrans.app ⟨op z⟩).toFunctor
      letI := picardModel.braided ⟨op z⟩
      (scalarModel.scalarIso z (s + t)).hom.app x ≫
          (M.scalarAdd z s t).hom.app (G.obj x) =
        G.map ((L.scalarAdd z s t).hom.app x) ≫
          CategoryTheory.Functor.OplaxMonoidal.δ G _ _ ≫
          CategoryTheory.MonoidalCategory.tensorHom
            ((scalarModel.scalarIso z s).hom.app x)
            ((scalarModel.scalarIso z t).hom.app x))




end HodgeAtoms.Stack
