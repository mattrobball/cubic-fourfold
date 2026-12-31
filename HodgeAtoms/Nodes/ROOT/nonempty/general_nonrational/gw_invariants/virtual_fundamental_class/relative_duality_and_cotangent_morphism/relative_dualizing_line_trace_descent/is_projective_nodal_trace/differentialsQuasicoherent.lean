module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.virtual_fundamental_class.relative_duality_and_cotangent_morphism.relative_dualizing_line_trace_descent.is_projective_nodal_trace.koszulChart
import HodgeAtoms.Nodes.change.«6113a417b8fdb56890825452».scheme_quasicoherent
import StacksFrontier.AlgebraicGeometry.Duality.DerivedAmplitude.UpperBounds
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry
open Scheme.Modules (pullback pullbackExteriorPowerComparison)

namespace HodgeAtoms

universe u

/-- The sheaf of relative differentials of a morphism of schemes, as the sheaf associated with the
presheaf of differentials, is quasi-coherent. -/
theorem sheafifiedRelativeDifferentials_isQuasicoherent {P S : Scheme.{u}} (p : P ⟶ S) :
    (((PresheafOfModules.sheafification (𝟙 P.ringCatSheaf.obj)).obj
      (PresheafOfModulesOfCommRing.DifferentialsConstruction.relativeDifferentials'
        (((TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat p.base).homEquiv
          S.sheaf P.sheaf).symm ⟨p.c⟩).hom)) : P.Modules).IsQuasicoherent := by
  exact schemeDifferentialPair_isQuasicoherent p

/-- An exterior power of the pullback of a quasi-coherent module is quasi-coherent if the same
exterior power of the module is isomorphic to a quasi-coherent module. -/
theorem exteriorPower_pullback_isQuasicoherent {C P : Scheme.{u}} (i : C ⟶ P) (n : ℕ)
    (Ω T : P.Modules) (h : Ω.IsQuasicoherent) (hT : T.IsQuasicoherent)
    (e : (SheafOfModules.exteriorPower P.sheaf n).obj Ω ≅ T) :
    ((SheafOfModules.exteriorPower C.sheaf n).obj ((pullback i).obj Ω)).IsQuasicoherent := by
  have h1 : ((pullback i).obj T).IsQuasicoherent := inferInstance
  have h2 : IsIso ((pullbackExteriorPowerComparison i n).app Ω) := inferInstance
  exact Stacks.AlgebraicGeometry.isQuasicoherent_of_iso _ _ _
    ((pullback i).mapIso e.symm ≪≫ asIso ((pullbackExteriorPowerComparison i n).app Ω)) h1

end HodgeAtoms
