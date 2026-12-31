module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import TauCeti.CategoryTheory.ObjectProperty.FullSubcategory
public import TauCeti.CategoryTheory.Sites.Limits
public import TauCeti.CategoryTheory.Sites.Whiskering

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

/-- The relative representable embeds in the restriction of the absolute representable
by forgetting the condition on arrows over the chart. -/
def chartSliceYonedaProjection (B : Over U) :
    (presheafToSheaf (J.over U) (Type w)).obj (yoneda.obj B) ⟶
      (J.overPullback (Type w) U).obj ((presheafToSheaf J (Type w)).obj (yoneda.obj B.left)) :=
  (sheafificationAdjunction (J.over U) (Type w)).homEquiv _ _ |>.symm
    (yonedaEquiv.symm ((toSheafify J (yoneda.obj B.left)).app (op B.left) (𝟙 B.left)))

end










end HodgeAtoms.Stack
