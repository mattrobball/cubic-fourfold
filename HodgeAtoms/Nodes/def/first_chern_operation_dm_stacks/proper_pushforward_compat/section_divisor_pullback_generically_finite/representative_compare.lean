module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_map_iso
import HodgeAtoms.Nodes.«def».first_chern_operation_dm_stacks.rational_section_pullback_tensor_power.of_pointwise

public section

open CategoryTheory Opposite TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- If two maps of rational sections are represented on dense opens by compatible families,
then they agree after transport along the given sheaf isomorphism. -/
theorem rationalSection_compare_of_representatives
    {A C : StackInGroupoids.{u}}
    {F : SheafOfModules.{u + 1} (structureSheaf A.toSchPseudofunctor)}
    {E G : SheafOfModules.{u + 1} (structureSheaf C.toSchPseudofunctor)}
    (ι : E ≅ G)
    (L : rationalSection A F → rationalSection C G)
    (R : rationalSection A F → rationalSection C E)
    (a : rationalSectionRepresentative A F → rationalSectionRepresentative C G)
    (b : rationalSectionRepresentative A F → rationalSectionRepresentative C E)
    (hL : ∀ r, L (rationalSection.mk r) = rationalSection.mk (a r))
    (hR : ∀ r, R (rationalSection.mk r) = rationalSection.mk (b r))
    (hdom : ∀ r, (b r).1.1 ⊆ (a r).1.1)
    (hpt : ∀ r (W : (denseOpenEtaleSubcategory C (b r).1)ᵒᵖ),
      (a r).2.1 (op ⟨W.unop.1, fun T g x => hdom r (W.unop.2 T g x)⟩) =
        (ι.hom.val.app (op W.unop.1)).hom ((b r).2.1 (op W.unop)))
    (s : rationalSection A F) : L s = rationalSectionMapIso ι (R s) := by
  refine rationalSection.inductionOn s (fun r => ?_)
  exact (hL r).trans ((rationalSection_mk_eq_mapIso_mk_of_pointwise ι
    (a r) (b r) (hdom r) (hpt r)).trans (congrArg (rationalSectionMapIso ι) (hR r)).symm)

end HodgeAtoms.Stack
