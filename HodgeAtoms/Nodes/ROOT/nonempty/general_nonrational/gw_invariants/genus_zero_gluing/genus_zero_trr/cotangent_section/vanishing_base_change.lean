module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.stack_family
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.stack_family.api
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.genus_zero_gluing.genus_zero_trr.cotangent_section.normal_pole_compare

public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TauCeti.AlgebraicGeometry
namespace HodgeAtoms

/-- Vanishing of the normalized cross function persists on any base change. -/
theorem crossVanishing_baseChange {S T : Scheme.{0}} {s : ℕ}
    {P : PointedPrestableFamily S (s+3)} {Q : PointedPrestableFamily T (s+3)}
    {g : T ⟶ S} {φ : Q.total ⟶ P.total} (sq : IsPullback φ Q.toBase P.toBase g)
    (hm : ∀ m, Q.marking m ≫ φ = g ≫ P.marking m) (h : crossVanishing P) : crossVanishing Q := by
  have h20 : (2 : Fin (s + 3)) ≠ 0 := by
    intro h
    have hh : 2 % (s + 3) = 0 % (s + 3) := congrArg Fin.val h
    rw [Nat.mod_eq_of_lt (by omega), Nat.zero_mod] at hh
    contradiction
  apply (crossVanishing_iff Q h20).mpr
  intro t
  obtain ⟨B, ht, F, hF⟩ := (crossVanishing_iff P h20).mp h (g t)
  obtain ⟨G, _, _, _, he⟩ := NormalPole.exists_baseChange (P := P) (P' := Q) sq hm F
    (B' := g ⁻¹ᵁ B) le_rfl
  exact ⟨_, ht, G, by rw [he h20, hF, map_zero]⟩

end HodgeAtoms
