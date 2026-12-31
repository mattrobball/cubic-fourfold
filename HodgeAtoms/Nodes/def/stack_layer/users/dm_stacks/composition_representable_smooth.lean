module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.representable_with
public import HodgeAtoms.Nodes.«def».stack_layer.holds_via_some_etale_presentation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.rational_chow_groups.pushforward_descends.proper_composition.is_proper_stack_comp_uc.composite_representation_of_representable
import HodgeAtoms.Nodes.«def».stack_layer.users.dm_stacks.composite_projection_smooth_smooth
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-! # Composites of representable smooth morphisms are smooth -/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- If `f` and `g` are both representable by algebraic spaces with smooth projections, then the
composite `f ≫ g` is representable by algebraic spaces with smooth projections: the composite is
representable by algebraic spaces (`compositeRepresentation_of_representable`, which needs only
representability of `f`), and the projection of that representation is smooth on some étale
presentation (`compositeProjectionSmoothSmooth`). -/
@[blueprint "def.stack_layer.users.dm_stacks.composition_representable_smooth"]
theorem compositionRepresentableSmooth {A B C : SchPseudofunctor.{u}}
    (f : A.StrongTrans B) (g : B.StrongTrans C)
    (hf : IsRepresentableWith (HoldsViaSome @Smooth) f)
    (hg : IsRepresentableWith (HoldsViaSome @Smooth) g) :
    IsRepresentableWith (HoldsViaSome @Smooth) (f.vcomp g) := by
  refine ⟨hf.1, hg.2.1, ?_⟩
  intro T t
  obtain ⟨R, hR⟩ := hg.2.2 T t
  have hfre : IsRepresentableWith (fun _ _ _ => True) f :=
    ⟨hf.1, hf.2.1, fun _ _ => ⟨(hf.2.2 _ _).choose, trivial⟩⟩
  obtain ⟨Q⟩ := compositeRepresentation_of_representable f g hfre T t R
  exact ⟨Q, compositeProjectionSmoothSmooth f g hf T t R hR Q⟩

end HodgeAtoms.Stack
