module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.Concepts.stable_map_postcomposition_fibers_public.locallyDiscrete_pseudofunctor_ext
public import TauCeti.CategoryTheory.Bicategory.Functor.LocallyDiscrete

public section

open CategoryTheory Opposite
open scoped Bicategory

namespace HodgeAtoms.Stack

universe u

section OppositeReindex

/-- Precomposition with the double-opposite functor and its inverse changes no
category-valued pseudofunctor. -/
theorem toPseudofunctor_opOp_comp_unopUnop {C : Type*} [Category C]
    (F : LocallyDiscrete C ⥤ᵖ Cat.{u, u + 1}) :
    ((opOp C).toPseudofunctor.comp ((unopUnop C).toPseudofunctor.comp F)) = F := by
  refine HodgeAtoms.locallyDiscrete_pseudofunctor_ext (funext fun _ => rfl) (fun _ => HEq.rfl)
    (fun a => ?_) (fun f g => ?_)
  · have h1 := Pseudofunctor.toPseudofunctor_comp_comp_mapId (opOp C) (unopUnop C) F a
    have h2 := Pseudofunctor.toPseudofunctor_id_comp_mapId F a
    exact (heq_of_eq (congrArg Iso.hom h1.symm)).trans (heq_of_eq (congrArg Iso.hom h2))
  · have h1 := Pseudofunctor.toPseudofunctor_comp_comp_mapComp (opOp C) (unopUnop C) F f g
    have h2 := Pseudofunctor.toPseudofunctor_id_comp_mapComp F f g
    exact (heq_of_eq (congrArg Iso.hom h1.symm)).trans (heq_of_eq (congrArg Iso.hom h2))

end OppositeReindex

end HodgeAtoms.Stack
