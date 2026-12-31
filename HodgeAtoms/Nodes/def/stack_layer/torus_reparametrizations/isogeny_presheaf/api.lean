module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations
public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.TorusReparametrizations
import all HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations_public.TorusReparametrizations

public import HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api
import all HodgeAtoms.Nodes.«def».stack_layer.torus_reparametrizations.api

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace HodgeAtoms.TorusReparametrizations

universe u

variable {S : Scheme.{u}} {T T' : Grp (Over S)}

/-- For the reparametrization from an isogeny, the composite of the inverse presheaf
isomorphism with the map to the target presheaf is the map induced by the isogeny,
transported along the identification of the source group scheme with the domain of the
isogeny. -/
theorem ofIsogeny_presheafIso_inv_overTarget (ρ : T' ⟶ T) (hS : IsSplitTorusOver T')
    (hI : TauCeti.GroupScheme.IsIsogeny ρ) :
    (ofIsogeny ρ hS hI).presheafIso.inv ≫ (ofIsogeny ρ hS hI).overTarget =
      cast (congrArg (fun H => yonedaGrp.obj H ⟶ yonedaGrp.obj T)
        (source_ofIsogeny ρ hS hI).symm) (yonedaGrp.map ρ) := by
  have key : ∀ (H : Grp (Over S)) (ρ' : H ⟶ T) (hS' : IsSplitTorusOver H)
      (hI' : TauCeti.GroupScheme.IsIsogeny ρ') (i : TorusReparametrizations T)
      (h : i.source = H) (hi : i = ofIsogeny ρ' hS' hI'),
      i.presheafIso.inv ≫ i.overTarget =
        cast (congrArg (fun H' => yonedaGrp.obj H' ⟶ yonedaGrp.obj T) h.symm)
          (yonedaGrp.map ρ') := by
    intro H ρ' hS' hI' i h hi
    subst hi
    cases h
    rfl
  exact key _ _ _ _ _ (source_ofIsogeny ρ hS hI) rfl

end HodgeAtoms.TorusReparametrizations
