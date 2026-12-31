module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.obstruction_theory.comparison_functor
public import HodgeAtoms.Nodes.«def».stack_layer.represented_global_sections_evaluation
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.structure_sheaf_comm_ring
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.equivariant_qcoh_derived_category_public.schemeStack_isDeligneMumford
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf_is_sheaf
import Mathlib.CategoryTheory.Sites.Sheafification

public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces

namespace HodgeAtoms.Stack

universe u

/-- The étale object of the scheme stack of `T` given by an étale chart `u : U ⟶ T`. An `abbrev`
because it only names the object of the comparison functor. -/
@[blueprint "scheme_etale_obj"]
abbrev schemeEtaleObj (T : Scheme.{u}) {U : Scheme.{u}} (u : U ⟶ T) [Etale u] :
    AlgebraicSpaceEtaleObject (schemeStack T).toSchPseudofunctor :=
  ((schemeEtaleComparisonFunctor T).obj (Scheme.Etale.mk u)).object

/-- Global functions on an étale chart `u : U ⟶ T` are the sections of the structure sheaf of the
scheme stack of `T` at the étale object of that chart. -/
@[blueprint "scheme_etale_ring_equiv"]
def schemeEtaleRingEquiv (T : Scheme.{u}) {U : Scheme.{u}} (u : U ⟶ T) [Etale u] :
    Γ(U, ⊤) ≃+*
      (structureSheafCommRing (schemeStack T).toSchPseudofunctor).obj.obj
        (op (schemeEtaleObj T u)) := by
  let hT := schemeStack_isDeligneMumford T
  let Y := (schemeStack T).toSchPseudofunctor
  let K := etaleTopology Y
  have hcB : Presheaf.IsSheaf K (structurePresheaf Y) :=
    Presheaf.isSheaf_of_isSheaf_comp K _ (forget₂ CommRingCat.{u + 1} RingCat.{u + 1})
      (structurePresheaf_isSheaf (schemeStack T))
  let icB := CategoryTheory.isoSheafify K hcB
  let V := schemeEtaleObj T u
  exact (representedGlobalSectionsEvaluation U).symm.trans
    { toFun := (icB.hom.app (op V)).hom
      invFun := (icB.inv.app (op V)).hom
      left_inv := fun s => ConcreteCategory.congr_hom
        (NatTrans.congr_app icB.hom_inv_id (op V)) s
      right_inv := fun s => ConcreteCategory.congr_hom
        (NatTrans.congr_app icB.inv_hom_id (op V)) s
      map_mul' := map_mul (icB.hom.app (op V)).hom
      map_add' := map_add (icB.hom.app (op V)).hom }

/-- The value of `schemeEtaleRingEquiv`: the inverse of represented evaluation, followed by the
sheafification unit. -/
@[blueprint "scheme_etale_ring_equiv_apply"]
theorem schemeEtaleRingEquiv_apply (T : Scheme.{u}) {U : Scheme.{u}} (u : U ⟶ T) [Etale u]
    (r : Γ(U, ⊤)) :
    schemeEtaleRingEquiv T u r =
      (toSheafify (etaleTopology (schemeStack T).toSchPseudofunctor)
          (structurePresheaf (schemeStack T).toSchPseudofunctor)).app
        (op (schemeEtaleObj T u))
        ((representedGlobalSectionsEvaluation U).symm r) := by
  rfl

end HodgeAtoms.Stack
