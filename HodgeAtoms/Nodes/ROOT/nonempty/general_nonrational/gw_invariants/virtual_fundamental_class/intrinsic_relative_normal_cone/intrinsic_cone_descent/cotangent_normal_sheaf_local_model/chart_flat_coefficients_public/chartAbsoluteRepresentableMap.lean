module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.TensorProduct.Closed
public import TauCeti.AlgebraicGeometry.Sites.Big.Module
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.bounded_above_qc_projection_formula.derived_tensor_direct_image.scheme_etale_zariski_equivalence.zariski_lifted_structure_sheaf
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_cotangent_flat_base_change.dm_stack_derived_pullback.sheaf_valued_site_morphism.geometric_morphism_data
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

universe w t s

section

variable {C : Type w} [SmallCategory C] (J : GrothendieckTopology C)
  [HasWeakSheafify J (Type w)]
  {U : C} [HasWeakSheafify (J.over U) (Type w)]


end



/-- The map on absolute chart representables is adjunct under `v.L ⊣ v.R` of
the map obtained by transporting the identity section back along `d.inv` and then
using the sheafification adjunction and Yoneda equivalence. Here `v.R` maps
sheaves on `K` to sheaves on `J`, so that its restriction along `p` has the
same source as the restriction along `q` in `d`. -/
def chartAbsoluteRepresentableMap
    {A : Type t} [Category.{s} A] {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
    (p : A ⥤ C) (q : A ⥤ D) (v : GeometricMorphism J K)
    (d : v.R ⋙ sheafToPresheaf J (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
    (a : A) :
    v.L.obj ((presheafToSheaf J (Type w)).obj (yoneda.obj (p.obj a))) ⟶
      (presheafToSheaf K (Type w)).obj (yoneda.obj (q.obj a)) :=
  let NB := yoneda.obj (p.obj a)
  let NW := yoneda.obj (q.obj a)
  let YB := (presheafToSheaf J (Type w)).obj NB
  let YW := (presheafToSheaf K (Type w)).obj NW
  let s := ((sheafificationAdjunction K (Type w)).unit.app NW).app (op (q.obj a)) (𝟙 (q.obj a))
  (v.adj.homEquiv YB YW).symm
    ((sheafificationAdjunction J (Type w)).homEquiv NB (v.R.obj YW) |>.symm
      (yonedaEquiv.symm ((d.inv.app YW).app (op a) s)))

/-- Unfolding equation for `chartAbsoluteRepresentableMap`: it is the adjunct, under
`v.L ⊣ v.R`, of the sheafification transpose of the Yoneda transpose of the unit
section transported back along `d.inv`. -/
theorem chartAbsoluteRepresentableMap_eq
    {A : Type t} [Category.{s} A] {C D : Type w} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}
    [HasWeakSheafify J (Type w)] [HasWeakSheafify K (Type w)]
    (p : A ⥤ C) (q : A ⥤ D) (v : GeometricMorphism J K)
    (d : v.R ⋙ sheafToPresheaf J (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj p.op ≅
      sheafToPresheaf K (Type w) ⋙ (Functor.whiskeringLeft _ _ _).obj q.op)
    (a : A) :
    chartAbsoluteRepresentableMap p q v d a =
      (v.adj.homEquiv ((presheafToSheaf J (Type w)).obj (yoneda.obj (p.obj a)))
          ((presheafToSheaf K (Type w)).obj (yoneda.obj (q.obj a)))).symm
        (((sheafificationAdjunction J (Type w)).homEquiv (yoneda.obj (p.obj a))
            (v.R.obj ((presheafToSheaf K (Type w)).obj (yoneda.obj (q.obj a))))).symm
          (yonedaEquiv.symm
            ((d.inv.app ((presheafToSheaf K (Type w)).obj (yoneda.obj (q.obj a)))).app
              (op a) (((sheafificationAdjunction K (Type w)).unit.app
                (yoneda.obj (q.obj a))).app (op (q.obj a)) (𝟙 (q.obj a)))))) := by
  rfl







end HodgeAtoms.Stack
