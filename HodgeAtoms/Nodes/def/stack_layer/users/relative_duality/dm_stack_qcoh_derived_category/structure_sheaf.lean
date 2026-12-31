module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.etale_topology
public import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map
import HodgeAtoms.Nodes.«def».stack_layer.global_functions_map.api

/-!
# The structure presheaf and structure sheaf of the chart site

Split out of `dm_stack_qcoh_derived_category.lean` (moved verbatim; names and statements unchanged)
so that its users do not rebuild when the lemmas there change.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry Pretriangulated
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Spaces
open scoped Bicategory ZeroObject Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

attribute [local instance] CategoryTheory.uliftCategory

/-- The presheaf of rings `(V, v) ↦ Γ(V, O_V)` on the chart category, with restriction along a morphism
`(φ, α)` given by pullback of global functions along `φ`. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_presheaf"]
def structurePresheaf (X : SchPseudofunctor.{u})
    (P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop := @Etale) :
    (AlgebraicSpaceEtaleObject X P)ᵒᵖ ⥤ CommRingCat.{u + 1} where
  obj U := CommRingCat.of (globalFunctions U.unop.V.obj)
  map f := CommRingCat.ofHom (globalFunctionsMap (EtaleSiteHom.φ f.unop).hom)
  map_id _ := by
    apply CommRingCat.hom_ext
    exact globalFunctionsMap_id _
  map_comp _ _ := by
    apply CommRingCat.hom_ext
    exact (globalFunctionsMap_comp _ _).symm

/-- The structure sheaf `O_X` of the chart site: the sheaf of rings associated with
`(V, v) ↦ Γ(V, O_V)`. -/
@[blueprint "chart_structure_sheaf"]
def chartStructureSheaf (X : SchPseudofunctor.{u}) (P : ∀ ⦃A B : Scheme.{u}⦄, (A ⟶ B) → Prop) :
    Sheaf (chartEtaleTopology X P) RingCat.{u + 1} :=
  (presheafToSheaf (chartEtaleTopology X P) RingCat.{u + 1}).obj
    (structurePresheaf X P ⋙ forget₂ CommRingCat RingCat)

/-- The structure sheaf on the small étale site. -/
@[blueprint "def.stack_layer.users.relative_duality.dm_stack_qcoh_derived_category.structure_sheaf"]
def structureSheaf (X : SchPseudofunctor.{u}) : Sheaf (etaleTopology X) RingCat.{u + 1} :=
  (presheafToSheaf (etaleTopology X) RingCat.{u + 1}).obj
    (structurePresheaf X ⋙ forget₂ CommRingCat RingCat)

end HodgeAtoms.Stack
