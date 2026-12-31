module

public meta import HodgeAtoms.Blueprint.Attr

import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Pushforward
public import TauCeti.CategoryTheory.Sites.SheafCohomology.Pullback
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.dmTensorCoefficientOnSchemeCharts
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.perfect_obstruction_theory.cotangent_obstruction_comparison_public.restrictEtaleCohomologyToSchemeCharts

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




/-- Transport the derived module cohomology through a comparison of the two coefficients. -/
def dmCohomClassInFixedSource
    {Y T P : StackInGroupoids.{u}} (hY : IsDeligneMumford Y)
    (hT : IsDeligneMumford T) (hP : IsDeligneMumford P)
    (f : StackInGroupoids.Hom P Y) (π : StackInGroupoids.Hom P T)
    (X : AlgSpace.{u}) (v : StackInGroupoids.Hom (ofAlgSpace X) P)
    (A : DifferentialStackModules Y) (J : DifferentialStackModules T)
    {F : Sheaf (Et X) AddCommGrpCat.{u + 1}}
    (e : (SheafOfModules.toSheaf (O X)).obj
      (dmTensorCoefficientOnSchemeCharts hY hT hP f π X v A J) ≅ F)
    (n : ℕ) (x : dmCohomGroup hY hT hP f π A J n) :
    letI : HasExt.{u + 1} (Sheaf (Et X) AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
    Sheaf.H F n := by
  letI : HasExt.{u + 1} (Sheaf (Et X) AddCommGrpCat.{u + 1}) := hasExt_of_enoughInjectives _
  exact Sheaf.H.map e.hom n (dmCohomGroupToSchemeCharts hY hT hP f π X v A J n x)


set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512







































end HodgeAtoms.Stack
