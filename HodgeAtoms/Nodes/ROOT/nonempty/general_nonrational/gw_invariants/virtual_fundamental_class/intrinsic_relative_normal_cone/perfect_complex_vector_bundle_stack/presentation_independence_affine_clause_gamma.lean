module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.VectorBundle.FiniteLocallyFree
import TauCeti.AlgebraicGeometry.VectorBundle.Quasicoherent
import StacksFrontier.AlgebraicGeometry.Duality.CompactlySupportedCohomology.ProperPushforwardAffine

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

theorem zariskiGamma_bijective (W : Scheme.{0}) [IsAffine W] :
    ∀ M N : FiniteLocallyFreeSheaf W, Function.Bijective
      (fun f : M ⟶ N => ((Scheme.Modules.isFiniteLocallyFree W).ι ⋙
        Scheme.Modules.toPresheafOfModules W ⋙
        PresheafOfModules.evaluation W.ringCatSheaf.obj (op ⊤)).map f) := by
  intro M N
  exact ((Functor.FullyFaithful.ofFullyFaithful (FiniteLocallyFreeSheaf.toQuasicoherent W)).comp
    (Stacks.AlgebraicGeometry.fullyFaithfulModuleGlobalSectionsQcoh W)).map_bijective M N

end HodgeAtoms.Stack
