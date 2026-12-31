module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_axioms.unit_forgetting.actual_stabilization.section_expansion_any_base.expansion_sheaf_pullback

public section

open CategoryTheory AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open Limits

/-- Flat pullback commutes with taking the dual ideal modulo its canonical section. -/
noncomputable def idealResidue_pullbackIso {Y X : Scheme.{u}} (f : Y ⟶ X) [Flat f]
    (I : X.IdealSheafData) [I.sheaf.IsFinitePresentation] :
    (Scheme.Modules.pullback f).obj (cokernel (C := X.Modules) (idealDualSection I)) ≅
      cokernel (C := Y.Modules) (idealDualSection (I.comap f)) := by
  let F := Scheme.Modules.pullback f
  have : F.IsLeftAdjoint := ⟨_, ⟨Scheme.Modules.pullbackPushforwardAdjunction f⟩⟩
  have : PreservesBinaryBiproducts F :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts F
  have : F.Additive := Functor.additive_of_preservesBinaryBiproducts F
  exact (PreservesCokernel.iso F (idealDualSection I)).trans
    (cokernel.mapIso (F.map (idealDualSection I)) (idealDualSection (I.comap f))
      (Scheme.Modules.pullbackObjUnitIso f) (idealDualPullbackIso f I)
      (idealDualSection_pullback f I))

end HodgeAtoms.Stack
