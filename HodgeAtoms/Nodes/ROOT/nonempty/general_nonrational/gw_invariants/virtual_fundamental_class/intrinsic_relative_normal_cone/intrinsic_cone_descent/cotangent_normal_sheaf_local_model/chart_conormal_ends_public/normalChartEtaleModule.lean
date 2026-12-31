module


public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.native_zariski_module_lift
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_operations_compatibility.etale_zariski_ringed_topos_morphism
public import TauCeti.AlgebraicGeometry.IdealSheaf.Module
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback
public import HodgeAtoms.Nodes.«def».stack_layer.stack_over.hom_public.stackInGroupoidsCategory
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Limits.Shapes.Preorder.HasIterationOfShape
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.Data.Int.Interval
public import TauCeti.Algebra.Homology.EssentiallySmall
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.CommRingCat
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits Opposite TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Spaces (AlgSpace)
open TauCeti.SheafOfModules (ringCatSheaf)

namespace HodgeAtoms.Stack

universe w

section

variable {C : Type w} [SmallCategory C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat RingCat.{w})]
  [HasWeakSheafify J AddCommGrpCat.{w}] [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  {A B : Sheaf J CommRingCat.{w}} (φ : A ⟶ B)
  [HasDerivedCategory.{w} (SheafOfModules.{w} (ringCatSheaf B))]


end

universe u

open HodgeAtoms.SchemeEtaleZariski MonoidalCategory

local notation "EtaleRing" P:arg =>
  structureSheafCommRing (StackInGroupoids.toSchPseudofunctor (schemeStack P))

/-- The realization of a native scheme module on the small étale ringed topos. -/
abbrev normalChartEtaleModule (U : Scheme.{u}) :=
  nativeZariskiModuleLift U ⋙
    Sheaf.modulePullback.{u+1} _ (EtaleRing U) (etaleZariskiRingedToposMorphism U)







end HodgeAtoms.Stack
