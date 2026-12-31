module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology
public import TauCeti.Topology.Homotopy.SerreFibration.Connected
import HodgeAtoms.Nodes.«def».iritani.seidel_space.low_degree_sphere
import HodgeAtoms.Nodes.«def».iritani.torus_borel_cohomology.pullback.source_trivialization
import TauCeti.AlgebraicTopology.Sphere.HomotopyGroup
import TauCeti.Topology.Homotopy.HomotopyGroup.Homeomorph
import TauCeti.Topology.Homotopy.HomotopyGroup.Product

public section

open CategoryTheory
open scoped Topology Topology.Homotopy

namespace HodgeAtoms

local notation "𝔼[" n "]" => (Units.nonZeroSubMul ℂ (Fin (n + 1) → ℂ) : Type)

/-- The fibres of the projection `(E_ι × E_κ × Y)/(ℂˣ)^ι → (E_ι × Y)/(ℂˣ)^ι` are nonempty and
have trivial homotopy groups in degrees at most `2n`: they are copies of `E_κ`. -/
@[blueprint "torus_borel_roof_source_fibres"]
theorem torusBorelRoofSource_fiber_connected {ι κ Y : Type} [Finite ι] [Finite κ]
    [TopologicalSpace Y] [MulAction (ι → ℂˣ) Y] [ContinuousSMul (ι → ℂˣ) Y]
    (φ : (ι → ℂˣ) →* (κ → ℂˣ)) (hφ : Continuous φ) (n : ℕ) :
    letI : MulAction (ι → ℂˣ) (TorusVectors κ n × Y) :=
      @Prod.mulAction _ _ _ _ (MulAction.compHom _ φ) inferInstance
    ∀ b, Nonempty ((TopCat.ofHom ⟨TauCeti.BalancedProduct.mapRight (G := ι → ℂˣ) (E := TorusVectors ι n)
        (Prod.snd : TorusVectors κ n × Y → Y) (fun _ _ => rfl),
        TauCeti.BalancedProduct.continuous_mapRight _ (fun _ _ => rfl) continuous_snd⟩ :
      TopCat.of (TauCeti.BalancedProduct (ι → ℂˣ) (TorusVectors ι n) (TorusVectors κ n × Y)) ⟶
        TopCat.of (TauCeti.BalancedProduct (ι → ℂˣ) (TorusVectors ι n) Y)).fiber b) ∧
      ∀ (e : (TopCat.ofHom ⟨TauCeti.BalancedProduct.mapRight (G := ι → ℂˣ) (E := TorusVectors ι n)
        (Prod.snd : TorusVectors κ n × Y → Y) (fun _ _ => rfl),
        TauCeti.BalancedProduct.continuous_mapRight _ (fun _ _ => rfl) continuous_snd⟩ :
      TopCat.of (TauCeti.BalancedProduct (ι → ℂˣ) (TorusVectors ι n) (TorusVectors κ n × Y)) ⟶
        TopCat.of (TauCeti.BalancedProduct (ι → ℂˣ) (TorusVectors ι n) Y)).fiber b) k, k < 2 * n + 1 →
        Subsingleton (π_ k ((TopCat.ofHom ⟨TauCeti.BalancedProduct.mapRight (G := ι → ℂˣ) (E := TorusVectors ι n)
        (Prod.snd : TorusVectors κ n × Y → Y) (fun _ _ => rfl),
        TauCeti.BalancedProduct.continuous_mapRight _ (fun _ _ => rfl) continuous_snd⟩ :
      TopCat.of (TauCeti.BalancedProduct (ι → ℂˣ) (TorusVectors ι n) (TorusVectors κ n × Y)) ⟶
        TopCat.of (TauCeti.BalancedProduct (ι → ℂˣ) (TorusVectors ι n) Y)).fiber b) e) := by
  intro b
  let : MulAction (ι → ℂˣ) (TorusVectors κ n) := MulAction.compHom _ φ
  obtain ⟨e, hb⟩ := torusBorelRoofSource_exists_trivialization (κ := κ) φ hφ n b
  let h := e.preimageSingletonHomeomorph hb
  have hne : Nonempty (TorusVectors κ n) :=
    ⟨fun _ => ⟨Pi.single 0 1, fun h => by simpa using congrFun h 0⟩⟩
  refine ⟨⟨h.symm hne.some⟩, fun x k hk => ?_⟩
  have : ∀ i, Subsingleton (π_ k 𝔼[n] (h x i)) := fun i => puncturedSpace_subsingleton_pi n k hk _
  have : Subsingleton (π_ k (TorusVectors κ n) (h x)) :=
    HomotopyGroup.subsingleton_pi (Z := fun _ : κ => 𝔼[n])
  exact (HomotopyGroup.homeomorphEquiv h x).subsingleton

end HodgeAtoms
