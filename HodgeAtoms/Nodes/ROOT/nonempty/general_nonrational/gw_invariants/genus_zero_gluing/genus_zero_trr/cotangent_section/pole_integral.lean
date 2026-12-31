module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Curves.Prestable
import StacksFrontier.AlgebraicGeometry.Properties.NormalConnectedIntegral

public section
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- A prestable side over a field that is smooth at the attaching section and everywhere
off that section is integral. -/
@[blueprint "HodgeAtoms.integral_of_single_node_side"]
theorem integral_of_single_node_side {K : Type} [Field K] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of K)) [PrestableFamily p] (w : Spec (.of K) ⟶ X)
    (_hw : w ≫ p = 𝟙 _) (hs : Set.range w ⊆ p.smoothLocus)
    (ho : ∀ x, x ∉ Set.range w → x ∈ p.smoothLocus) : IsIntegral X := by
  have : Smooth p := Scheme.Hom.smoothLocus_eq_top_iff.mp (by
    apply top_unique
    intro x _
    by_cases hx : x ∈ Set.range w
    · exact hs hx
    · exact ho x hx)
  have : ConnectedSpace X := GeometricallyConnected.connectedSpace_of_subsingleton p
  exact Stacks.AlgebraicGeometry.isIntegral_of_smooth_of_connectedSpace p

end HodgeAtoms
