module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.ringed_topos_module_pullback.module_direct_image_adjunction_public.moduleDirectImage_comp_underlying
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.representable_morphism_cotangent_complex.ringed_topos_pullback_sections
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_site_category
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Filtered
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.CartesianClosed
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Exactness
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


/-- Translate a section of the direct image into a section on the corresponding
flat test using the specified comparison of representable sheaves. -/
def chartFlatModuleSection
    {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
    (R : Sheaf J CommRingCat.{w}) (T : Sheaf K CommRingCat.{w})
    (v : Sheaf.RingedToposMorphism R T) (B : C) (W : D)
    (relative : v.geometric.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj B)) ≅
      (presheafToSheaf K (Type w)).obj (yoneda.obj W))
    (M : SheafOfModules.{w} (TauCeti.SheafOfModules.ringCatSheaf T))
    (x : ((Sheaf.moduleDirectImage v).obj M).val.obj (op B)) :
    M.val.obj (op W) :=
  let M₀ := ((SheafOfModules.toSheaf (TauCeti.SheafOfModules.ringCatSheaf T)) ⋙
    sheafCompose K (forget AddCommGrpCat.{w})).obj M
  let d := eqToIso (Sheaf.moduleDirectImage_comp_underlying v)
  let s := (toSheafify K (yoneda.obj W)).app (op W) (𝟙 W)
  evaluateDirectImageSection (F := M₀) v.geometric (relative.inv.hom.app (op W) s)
    ((d.hom.app M).hom.app (op B) x)








end HodgeAtoms.Stack
