module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import Mathlib.Topology.Sheaves.Abelian
public import TauCeti.AlgebraicGeometry.Modules.Localization
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

@[expose] public noncomputable section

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





theorem chartTransportModuleObj {E : Type*} [Category* E]
    {U V : Scheme.{0}} (e : U = V) (F : QuasicoherentSheaf U ⥤ E)
    (N : QuasicoherentSheaf V) :
    (e ▸ F : QuasicoherentSheaf V ⥤ E).obj N = F.obj (e.symm ▸ N) := by
  cases e
  rfl





end HodgeAtoms.Stack
