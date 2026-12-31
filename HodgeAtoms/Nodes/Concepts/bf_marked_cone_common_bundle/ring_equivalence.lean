module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.bf_marked_cone_common_bundle.module_transport

public section

open CategoryTheory Opposite

namespace HodgeAtoms.Stack

variable {C D : Type 1} [SmallCategory C] [SmallCategory D]
    {J : GrothendieckTopology C} {K : GrothendieckTopology D}

/-- Pushforward of modules along a dense site equivalence is an equivalence
when the structure presheaves are identified by the given isomorphism. -/
theorem markedRingEquivalence (F : D ⥤ C) [F.IsEquivalence] [F.IsDenseSubsite K J]
    (R : Sheaf J RingCat.{1}) (S : Sheaf K RingCat.{1}) (a : S.obj ≅ F.op ⋙ R.obj) :
    (SheafOfModules.pushforward.{1} (F := F) (R := R) (S := S) ⟨a.hom⟩).IsEquivalence :=
  modulePushforward_isEquivalence_of_ring_eq F S R a

end HodgeAtoms.Stack
