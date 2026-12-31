module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.stack_family
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.stack_family

public section
open AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- Test cross vanishing on a neighborhood of each point by choosing a normalized pole. -/
theorem crossVanishing_iff {T : Scheme.{0}} {s : ℕ} (P : PointedPrestableFamily T (s + 3))
    (hk : (2 : Fin (s + 3)) ≠ 0) :
    crossVanishing P ↔ ∀ t : T, ∃ (B : T.Opens) (_ : t ∈ B) (F : NormalPole P 0 1 B), F.at hk = 0 :=
  Iff.rfl

end HodgeAtoms
