module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology
public import TauCeti.Topology.Homotopy.SerreFibration.Connected
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.source_trivialization
import TauCeti.Topology.Homotopy.SerreFibration.FiberBundle

public section

open CategoryTheory
open scoped Topology Topology.Homotopy

namespace HodgeAtoms

/-- The projection `(E_ι × E_κ × Y)/(ℂˣ)^ι → (E_ι × Y)/(ℂˣ)^ι` forgetting `E_κ` is a Serre
fibration. -/
@[blueprint "torus_borel_roof_source_serre"]
theorem torusBorelRoofSource_mem_serreFibrations {ι κ Y : Type} [Finite ι] [Finite κ]
    [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y] [ContinuousSMul (ι → ℂˣ) Y]
    (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (hφ : Continuous φ) (n : ℕ) :
    letI : MulAction (ι → ℂˣ) (TorusVectors κ n × Y) :=
      @Prod.mulAction _ _ _ _ (MulAction.compHom _ φ) inferInstance
    TauCeti.TopCat.serreFibrations
      (TopCat.ofHom ⟨TauCeti.BalancedProduct.mapRight (G := ι → ℂˣ) (E := TorusVectors ι n)
        (Prod.snd : TorusVectors κ n × Y → Y) (fun _ _ => rfl),
        TauCeti.BalancedProduct.continuous_mapRight _ (fun _ _ => rfl) continuous_snd⟩ :
      TopCat.of (TauCeti.BalancedProduct (ι → ℂˣ) (TorusVectors ι n) (TorusVectors κ n × Y)) ⟶
        TopCat.of (TauCeti.BalancedProduct (ι → ℂˣ) (TorusVectors ι n) Y)) :=
  TauCeti.TopCat.mem_serreFibrations_of_exists_trivialization (F := TorusVectors κ n)
    (torusBorelRoofSource_exists_trivialization φ hφ n)

end HodgeAtoms
