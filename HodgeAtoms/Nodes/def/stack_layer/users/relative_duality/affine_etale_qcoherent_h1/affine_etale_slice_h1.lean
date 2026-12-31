module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.Over
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.h1_vanish_of_sections_lift_has_ext
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_slice_sections_lift
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.affine_etale_qcoherent_h1.slice_w_equals_locally_bijective
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardExact
import StacksFrontier.CategoryTheory.Sites.FunctorialInjectiveEmbeddings

public section

open CategoryTheory Opposite AlgebraicGeometry Limits
open TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory

attribute [local instance] HasExt.standard

namespace HodgeAtoms.Stack

universe u

/-- Degree-one vanishing on the affine étale slice, via the sections-lift criterion. -/
@[blueprint "def.stack_layer.users.relative_duality.affine_etale_qcoherent_h1.affine_etale_slice_h1"]
theorem affineEtaleSliceH1 (X : SchPseudofunctor.{u})
    (U : AlgebraicSpaceEtaleObject X)
    (M : SheafOfModules.{u + 1} (structureSheaf X))
    (A : Scheme.{u}) (hA : IsAffine A)
    (e : U.V ≅ AlgSpace.ofScheme.obj A)
    (hM : (M.over U).IsQuasicoherent) :
    Subsingleton (Sheaf.H ((SheafOfModules.toSheaf _).obj (M.over U)) 1) := by
  let J := (etaleTopology X).over U
  let R := (structureSheaf X).over U
  have hSF : HasSheafify J AddCommGrpCat.{u + 1} :=
    @Stacks.CategoryTheory.GrothendieckTopology.hasSheafify_addCommGrpCat.{u + 1, u + 1, u + 1}
      (Over U) _ J inferInstance
  have hW : J.WEqualsLocallyBijective AddCommGrpCat.{u + 1} :=
    slice_w_equals_locally_bijective X U
  have hG : HasGlobalSectionsFunctor J AddCommGrpCat.{u + 1} :=
    hasGlobalSectionsFunctor_of_hasTerminal J _
  have hInj : EnoughInjectives (Sheaf J AddCommGrpCat.{u + 1}) :=
    Stacks.CategoryTheory.Sheaf.enoughInjectives_addCommGrpCat J
  refine h1VanishOfSectionsLiftHasExt.{u + 1, u + 1, 0} J R (M.over U)
    Over.mkIdTerminal ?_
  · intro P Q p _ hpKer s
    exact affineEtaleSliceSectionsLift X U M A hA e hM p hpKer s

end HodgeAtoms.Stack
