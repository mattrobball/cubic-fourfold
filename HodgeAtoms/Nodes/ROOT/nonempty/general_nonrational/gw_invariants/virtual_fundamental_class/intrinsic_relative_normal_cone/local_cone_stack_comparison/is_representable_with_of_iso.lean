module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.intrinsic_relative_normal_cone.local_cone_stack_comparison.is_representable_with_of_iso.space_rep_iso

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open scoped Bicategory Pseudofunctor.StrongTrans

namespace HodgeAtoms.Stack

universe u

/-- Isomorphic strong transformations between pseudofunctors on schemes induce equivalent
2-fibre products, so a representation transports with the same projection to the base. -/
@[blueprint "is_representable_with_of_iso"]
theorem isRepresentableWith_of_iso {P : BaseHomProperty.{u}} {F G : SchPseudofunctor.{u}}
    {f g : F ⟶ G} (e : f ≅ g)
    (hf : IsRepresentableWith P f) : IsRepresentableWith P g := by
  rcases hf with ⟨hF, hG, hR⟩
  refine ⟨hF, hG, fun T t => ?_⟩
  obtain ⟨R, hP⟩ := hR T t
  exact SpaceRep.iso_congr e R hP

end HodgeAtoms.Stack
