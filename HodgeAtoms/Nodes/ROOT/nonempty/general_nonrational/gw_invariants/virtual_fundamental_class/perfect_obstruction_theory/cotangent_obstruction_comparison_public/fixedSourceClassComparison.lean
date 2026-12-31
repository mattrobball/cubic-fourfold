module

public meta import HodgeAtoms.Blueprint.Attr

import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.derived_symmetric_monoidal_tensor
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.proper_direct_image_upper_bound.Child1
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image.has_right_derived
import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.structure_ring_sheaf_public.chartRealizationStructureRingPresheaf_isSheaf
public import Mathlib.AlgebraicTopology.ModelCategory.Opposite
public import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.Enriched.Opposite
public import Mathlib.CategoryTheory.Galois.FullSubcategory
public import Mathlib.CategoryTheory.Galois.IsFundamentalgroup
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Presentable.Presheaf
public import Mathlib.CategoryTheory.Shift.CommShiftTwo
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.Data.FinEnum
public import Mathlib.Data.FunLike.Fintype
public import Mathlib.ModelTheory.Basic
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
public import Mathlib.Topology.Category.LightProfinite.Basic
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.Preadditive

public noncomputable section

namespace HodgeAtoms.Stack

open CategoryTheory CategoryTheory.Sheaf AlgebraicGeometry MonoidalCategory MonoidalClosed
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory Pseudofunctor.StrongTrans

attribute [local instance] _root_.Child1 derived_monoidal_structure derived_symmetric_monoidal_tensor

open CategoryTheory.Limits CategoryTheory.Abelian Opposite
open TauCeti.SheafOfModules (ringCatSheaf)
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.unbounded_total_direct_image





set_option quotPrecheck false

local notation "Et" X => schemeObjectSite (ofAlgSpace X).toSchPseudofunctor
local notation "O" X => (⟨_, chartRealizationStructureRingPresheaf_isSheaf X⟩ :
  Sheaf (Et X) RingCat)





/-- The étale cohomology of the fixed-source coefficient sheaf, evaluated on the
canonical cotangent obstruction and on the difference of two lifts. -/
def fixedSourceClassComparison {Lift : Type*} {A₀ A₁ : Type*}
    {H₀ H₁ : Type*} [AddGroup H₀] (obstruction : A₁)
    (difference : Lift → Lift → A₀) (toH₀ : A₀ → H₀) (toH₁ : A₁ → H₁)
    (ob : H₁) {FixedLift : Type*} (evaluate : Lift ≃ FixedLift)
    (torsor : Nonempty FixedLift → AddTorsor H₀ FixedLift) : Prop :=
  toH₁ obstruction = ob ∧
    ∀ x y : Lift,
      letI := torsor ⟨evaluate y⟩
      toH₀ (difference x y) +ᵥ evaluate y = evaluate x

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512







































end HodgeAtoms.Stack
