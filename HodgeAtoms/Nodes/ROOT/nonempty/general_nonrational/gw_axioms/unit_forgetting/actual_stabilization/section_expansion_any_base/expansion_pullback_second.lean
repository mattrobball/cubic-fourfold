module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf_pullback
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_pullback_second.api

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- Flat pullback of the expansion sheaf respects the map from the second summand. -/
theorem expansionSheafPullbackIso_second {X Y : Scheme.{u}} (f : Y ⟶ X) [Flat f]
    (I J : X.IdealSheafData) [I.sheaf.IsFinitePresentation] [J.sheaf.IsFinitePresentation] :
    (Scheme.Modules.pullback f).map (biprod.inr ≫ cokernel.π (expansionSheafMap X I J) ≫
        eqToHom (expansionSheaf_def X I J).symm) ≫ (expansionSheafPullbackIso f I J).hom =
      (idealDualPullbackIso f J).hom ≫ biprod.inr ≫
        cokernel.π (expansionSheafMap Y (I.comap f) (J.comap f)) ≫
          eqToHom (expansionSheaf_def Y (I.comap f) (J.comap f)).symm := by
  let F := Scheme.Modules.pullback f
  have : F.IsLeftAdjoint := ⟨_, ⟨Scheme.Modules.pullbackPushforwardAdjunction f⟩⟩
  have : PreservesBinaryBiproducts F :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  have : F.Additive := Functor.additive_of_preservesBinaryBiproducts F
  rw [expansionSheafPullbackIso_hom]
  dsimp only
  simp only [Functor.map_comp, Category.assoc]
  rw [map_eqToHom_symm_comp_eqToHom (Scheme.Modules.pullback f) (expansionSheaf_def X I J)]
  rw [map_cokernel_pi_iso_comp]
  rw [cokernel_pi_mapIso_hom]
  simp only [Iso.trans_hom, biprod.mapIso_hom, Category.assoc]
  rw [map_inr_mapBiprod]
  rw [biprod_inr_map_comp]

end HodgeAtoms.Stack

