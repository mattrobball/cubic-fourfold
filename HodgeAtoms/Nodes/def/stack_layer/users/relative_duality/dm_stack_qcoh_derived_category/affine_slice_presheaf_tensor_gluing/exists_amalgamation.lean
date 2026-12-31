module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_etale_object
public import TauCeti.AlgebraicGeometry.AlgebraicSpace.Category
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.LocallyDiscrete
public import TauCeti.CategoryTheory.Bicategory.NaturalTransformation.Pseudo
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLEGT
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Oka.Algebra.Category.ModuleCat.Sheaf.LocallySurjective
import TauCeti.RingTheory.Flat.EffectiveDescent
import TauCeti.RingTheory.RingHom.FaithfullyFlat
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Flat.IsBaseChange
import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_presented_sections_cartesian_base_change.associated_sections
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback

public section

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- On the slice of `X_et` over an object `U`, every compatible family of sections of the restriction to affine objects of the tensor presheaf of an `O_U(T)`-module, along the pullback of an étale covering sieve of an affine object, has an amalgamation. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.affine_slice_presheaf_tensor_gluing_exists_amalgamation"]
theorem affineSlice_presheafTensor_gluing_existsAmalgamation (X : StackInGroupoids.{u})
    (U : AlgebraicSpaceEtaleObject X.toSchPseudofunctor)
    (M : ModuleCat.{u + 1} (((structureSheaf X.toSchPseudofunctor).over U).obj.obj (op (Over.mk (𝟙 U))))) :
    ∀ (W : Over U) (hW : IsAffineEtaleObject W.left) (S : Sieve W),
      S ∈ ((etaleTopology X.toSchPseudofunctor).over U) W →
      ∀ (x : Presieve.FamilyOfElements
          ((ObjectProperty.ι (fun W : Over U => IsAffineEtaleObject W.left)).op ⋙
          ((PresheafOfModules.constFunctor
          (Cocone.mk (((structureSheaf X.toSchPseudofunctor).over U).obj.obj (op (Over.mk (𝟙 U))))
            (𝟙 ((Functor.const (Over U)ᵒᵖ).obj (((structureSheaf X.toSchPseudofunctor).over U).obj.obj (op (Over.mk (𝟙 U))))))) ⋙
        PresheafOfModules.pullback.{u + 1} (F := 𝟭 (Over U))
          ((constantPresheafAdj RingCat.{u + 1} Over.mkIdTerminal).counit.app
            ((structureSheaf X.toSchPseudofunctor).over U).obj) :
          ModuleCat.{u + 1} (((structureSheaf X.toSchPseudofunctor).over U).obj.obj (op (Over.mk (𝟙 U)))) ⥤
            PresheafOfModules ((structureSheaf X.toSchPseudofunctor).over U).obj).obj M).presheaf ⋙ forget Ab)
          (Sieve.functorPullback
          (F := ObjectProperty.ι (fun W : Over U => IsAffineEtaleObject W.left))
          (X := ⟨W, hW⟩) S : Presieve ⟨W, hW⟩)),
        x.Compatible → ∃ t, x.IsAmalgamation t := by
  exact affineSlice_tensorPresheaf_gluing_existsAmalgamation X.toSchPseudofunctor U M

end HodgeAtoms.Stack
