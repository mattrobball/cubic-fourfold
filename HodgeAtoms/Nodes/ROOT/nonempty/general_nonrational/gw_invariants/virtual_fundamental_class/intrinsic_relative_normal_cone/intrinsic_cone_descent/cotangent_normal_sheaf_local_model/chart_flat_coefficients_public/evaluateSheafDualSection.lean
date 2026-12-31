module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.RingTheory.PicardGroup
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Dual
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory

public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry
open TauCeti.SheafOfModules (ringCatSheaf)
open CategoryTheory.Bicategory HodgeAtoms.SchemeEtaleZariski
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe w

section

variable {C : Type w} [SmallCategory C] (J : GrothendieckTopology C)
  [HasWeakSheafify J (Type w)]
  {U : C} [HasWeakSheafify (J.over U) (Type w)]


end







/-- Evaluate a section of the internal dual against a module section using
the canonical sheafification map on pure tensors. -/
def evaluateSheafDualSection {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
    [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    (R : Sheaf J CommRingCat.{w})
    (M : SheafOfModules.{w} (ringCatSheaf R)) (W : C)
    (s : M.val.obj (op W)) (x : (SheafOfModules.dual M).val.obj (op W)) :
    (ringCatSheaf R).obj.obj (op W) := by
  letI : CommRing ((ringCatSheaf R).obj.obj (op W)) :=
    inferInstanceAs (CommRing (R.obj.obj (op W)))
  let D := SheafOfModules.dual M
  letI := TauCeti.SheafOfModules.forgetLaxMonoidal R
  let pureTensor := Functor.LaxMonoidal.μ (SheafOfModules.forget (ringCatSheaf R)) M D
  let z : (M.val ⊗ D.val).obj (op W) :=
    TensorProduct.tmul ((ringCatSheaf R).obj.obj (op W)) s x
  let ev : M ⊗ D ⟶ 𝟙_ _ := (ihom.ev M).app (𝟙_ _)
  exact ev.val.app (op W) (pureTensor.app (op W) z)



end HodgeAtoms.Stack
