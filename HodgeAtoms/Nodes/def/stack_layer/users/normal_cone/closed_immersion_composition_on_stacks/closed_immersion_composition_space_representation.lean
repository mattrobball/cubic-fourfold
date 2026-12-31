module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.stack_closed_immersion
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_uc.composite_representation_of_representable

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- The fibre of a composite of closed immersions over a scheme is represented by an
algebraic space. -/
@[blueprint "closed_immersion_composition_space_representation"]
theorem closedImmersionCompositionSpaceRepExists {A B D : StackInGroupoids.{u}}
    (i : StackInGroupoids.Hom A B) (j : StackInGroupoids.Hom B D)
    (hi : IsClosedImmersion i) (hj : IsClosedImmersion j)
    (T : AlgebraicGeometry.Scheme.{u}) (t : StackInGroupoids.Hom (schemeStack T) D) :
    Nonempty (SpaceRep (Pseudofunctor.StrongTrans.vcomp i j) t) := by
  obtain ⟨R, -⟩ := hj.2.2 T t
  have hfre : IsRepresentableWith (fun _ _ _ => True) i :=
    ⟨hi.1, hi.2.1, fun _ _ => ⟨(hi.2.2 _ _).choose, trivial⟩⟩
  exact compositeRepresentation_of_representable i j hfre T t R

end HodgeAtoms.Stack
