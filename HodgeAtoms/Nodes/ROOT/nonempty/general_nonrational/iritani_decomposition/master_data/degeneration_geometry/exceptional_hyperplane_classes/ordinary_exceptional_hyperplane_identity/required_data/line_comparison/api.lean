module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.ordinary_exceptional_hyperplane_identity.required_data.line_comparison
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.degeneration_geometry.exceptional_hyperplane_classes.ordinary_exceptional_hyperplane_identity.required_data.line_comparison

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- Public form of the private descent lemma in `line_comparison`: a quotient
`qI` from the pullback of an ideal sheaf to its inverse-image ideal sheaf,
compatible with the inclusions into the structure sheaves, followed by an
isomorphism, equals any given epimorphism to an invertible sheaf. -/
theorem existsPullbackIdealQuotientIso
    {X B : Scheme.{u}} (b : B ⟶ X) (I : X.IdealSheafData)
    (hIqc : I.toModules.IsQuasicoherent)
    (hCart : (I.comap b).IsEffectiveCartier)
    (qI : (Scheme.Modules.pullback b).obj I.toModules ⟶ (I.comap b).sheaf)
    (hqI : qI ≫ (I.comap b).sheafι =
      (Scheme.Modules.pullback b).map
        ((Scheme.Modules.fullyFaithfulToPresheafOfModules.preimage I.toSubmodule.ι :
          I.toModules ⟶ SheafOfModules.unit X.ringCatSheaf)) ≫
        (Scheme.Modules.pullbackObjUnitIso b).hom)
    (L : B.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible B L]
    (f : (Scheme.Modules.pullback b).obj I.toModules ⟶ L) [Epi f] :
    ∃ β : (I.comap b).sheaf ≅ L, qI ≫ β.hom = f :=
  existsPullbackIdealQuotientIsoOfEpi b I hIqc hCart qI hqI L f

end HodgeAtoms
