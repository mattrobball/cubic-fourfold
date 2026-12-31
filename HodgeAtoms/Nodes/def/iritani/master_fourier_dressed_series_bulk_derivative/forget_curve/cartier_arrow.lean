module

public import HodgeAtoms.Nodes.def.first_chern_operation_dm_stacks.rational_section_pullback
public import HodgeAtoms.Nodes.def.stack_layer.users.relative_duality.structure_sheaf_comparison
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_rational_flat_pullback
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.to_etale_iso_of_carrier_iso
public import HodgeAtoms.Nodes.«def».locally_free_section_zero_substack.stack_finite_locally_free_pullback_comp_iso
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.vector_bundle_homotopy.chern_class_operations.qchern3_part2.stack_finite_locally_free_to_etale_pullback_iso
public import Mathlib.CategoryTheory.Comma.Arrow

public noncomputable section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

set_option backward.isDefEq.respectTransparency false

/-- A morphism between the two pulled-back representing carriers determines an arrow between the mixed étale lines, isomorphic as an arrow after changing both presentations. -/
theorem markedLift_toEtale_arrow
    {A B H K X Y : StackInGroupoids.{0}}
    (q : StackInGroupoids.Hom A B) (r : StackInGroupoids.Hom A H)
    (t : StackInGroupoids.Hom B K)
    (a : StackInGroupoids.Hom H X) (b : StackInGroupoids.Hom K Y)
    (hA : IsDeligneMumford A) (hB : IsDeligneMumford B)
    (J : StackFiniteLocallyFreeModule H) (I : StackFiniteLocallyFreeModule K)
    (U : StackFiniteLocallyFreeModule X) (V : StackFiniteLocallyFreeModule Y)
    (e : J.carrier ≅ (stackFiniteLocallyFree_pullback a U).carrier)
    (d : I.carrier ≅ (stackFiniteLocallyFree_pullback b V).carrier)
    (φ : (stackFiniteLocallyFree_pullback ((q.vcomp t).vcomp b) V).carrier ⟶
      (stackFiniteLocallyFree_pullback (r.vcomp a) U).carrier) :
    let C := SheafOfModules.restrictScalars.{1} (structureSheafComparison A).hom
    let P := rationalSectionPullbackTarget q hA hB
      (stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback t I))
    let M := stackFiniteLocallyFree_toEtale (stackFiniteLocallyFree_pullback r J)
    ∃ f : C.obj P ⟶ C.obj M,
      Nonempty (Arrow.mk f ≅ Arrow.mk (C.map (stackFiniteLocallyFree_toEtaleMap φ))) := by
  intro C P M
  obtain ⟨eq⟩ := stackFiniteLocallyFree_toEtale_pullback_iso q hB hA
    (stackFiniteLocallyFree_pullback t I)
  let left := C.mapIso (eq ≪≫ stackFiniteLocallyFree_toEtaleIso_of_carrierIso
    (stackFiniteLocallyFree_pullbackCompIso q t I ≪≫
      stackFiniteLocallyFree_pullbackCarrierIso (q.vcomp t) d ≪≫
      stackFiniteLocallyFree_pullbackCompIso (q.vcomp t) b V))
  let right := C.mapIso (stackFiniteLocallyFree_toEtaleIso_of_carrierIso
    (stackFiniteLocallyFree_pullbackCarrierIso r e ≪≫ stackFiniteLocallyFree_pullbackCompIso r a U))
  let g := C.map (stackFiniteLocallyFree_toEtaleMap φ)
  refine ⟨left.hom ≫ g ≫ right.inv, ⟨Arrow.isoMk' _ g left right ?_⟩⟩
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

end HodgeAtoms.Stack
