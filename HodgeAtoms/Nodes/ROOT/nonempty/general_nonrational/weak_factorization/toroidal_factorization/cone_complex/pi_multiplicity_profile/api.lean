module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.exists_unique_minimal_cell_cone
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile_public.exists_isMax_globalCone
import all HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile_public.exists_isMax_globalCone

/-!
# API for the π-multiplicity profile of a cobordism
-/

public section

namespace HodgeAtoms

universe u

namespace ConeComplex.Cobordism

variable {K : ConeComplex.{u}} {B : K.Cobordism}

/-- The minimal representative of a global cone represents it. -/
theorem GlobalCone.toGlobal_minimalCellCone (g : B.GlobalCone) :
    g.minimalCellCone.toGlobal = g :=
  (existsUnique_minimalCellCone g).choose_spec.1.1

/-- The minimal representative of a global cone is fully supported. -/
theorem GlobalCone.isFullySupported_minimalCellCone (g : B.GlobalCone) :
    g.minimalCellCone.IsFullySupported :=
  (existsUnique_minimalCellCone g).choose_spec.1.2

/-- A fully supported representative of a global cone is the minimal one. -/
theorem GlobalCone.eq_minimalCellCone {g : B.GlobalCone} {x : B.CellCone} (hx : x.toGlobal = g)
    (hfull : x.IsFullySupported) : x = g.minimalCellCone :=
  (existsUnique_minimalCellCone g).choose_spec.2 x ⟨hx, hfull⟩

/-- The profile of a global cone is computed in the fan over its minimal supporting cell. -/
theorem GlobalCone.piProfile_def (g : B.GlobalCone) :
    g.piProfile = conePiProfile (K.cellLattice g.minimalCellCone.cell) g.minimalCellCone.cone
      (B.isSimplicial _ _ g.minimalCellCone.mem) := by rfl

/-- A cobordism without global cones has profile zero. -/
theorem piMultiplicityProfile_of_isEmpty [IsEmpty B.GlobalCone] :
    B.piMultiplicityProfile = toLex (toLex (0, toLex (0, toLex (0, 0))), 0) :=
  dite_eq_right (not_nonempty_iff.2 inferInstance)

open Classical in
/-- The profile of a cobordism with global cones. -/
theorem piMultiplicityProfile_of_nonempty (h : Nonempty B.GlobalCone) :
    B.piMultiplicityProfile =
      (let M : Finset B.GlobalCone := (Set.toFinite {g : B.GlobalCone | IsMax g}).toFinset
      let g := M.sup' ((Set.toFinite _).toFinset_nonempty.2 (exists_isMax_globalCone h))
        GlobalCone.piProfile
      toLex (g, (M.filter fun x => x.piProfile = g).card)) :=
  dite_eq_left h

/-- The order on profiles is a well-order. -/
theorem piMultiplicityProfile_wellFounded :
    WellFounded ((· < ·) : (ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ) ×ₗ ℕ → (ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ) ×ₗ ℕ → Prop) :=
  wellFounded_lt

end ConeComplex.Cobordism

end HodgeAtoms
