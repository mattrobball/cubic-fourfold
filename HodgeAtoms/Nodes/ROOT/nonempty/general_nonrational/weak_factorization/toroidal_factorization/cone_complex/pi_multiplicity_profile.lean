module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.cone_pi_profile
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.exists_unique_minimal_cell_cone
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone_order_public.IsCellFace
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile_public.exists_isMax_globalCone

/-!
# The π-multiplicity profile of a cobordism

The profile of a simplicial cobordism over a regular cone complex: the lexicographic maximum of
the profiles of its maximal global cones, with the number of maximal global cones attaining it
(Abramovich, Matsuki, Rashid, Definition 5.2).
-/

public section

namespace HodgeAtoms

universe u

namespace ConeComplex.Cobordism

variable {K : ConeComplex.{u}} {B : K.Cobordism}

/-- The fully supported representative of a global cone: its representative over its minimal
supporting cell. -/
noncomputable def GlobalCone.minimalCellCone (g : B.GlobalCone) : B.CellCone :=
  (existsUnique_minimalCellCone g).choose

/-- The π-multiplicity profile of a global cone, computed in the fan over its minimal supporting
cell. -/
noncomputable def GlobalCone.piProfile (g : B.GlobalCone) : ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ :=
  conePiProfile (K.cellLattice g.minimalCellCone.cell) g.minimalCellCone.cone
    (B.isSimplicial _ _ g.minimalCellCone.mem)


variable (B)

open Classical in
/-- The π-multiplicity profile of a cobordism: the pair of the lexicographic maximum of the
profiles of the maximal global cones and the number of maximal global cones attaining it, in
`ℕ⁴ × ℕ` with the lexicographic order. It is `((0, 0, 0, 0), 0)` if there are no global cones. -/
@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile"]
noncomputable def piMultiplicityProfile : (ℕ ×ₗ ℕ ×ₗ ℕ ×ₗ ℕ) ×ₗ ℕ :=
  if h : Nonempty B.GlobalCone then
    let M : Finset B.GlobalCone := (Set.toFinite {g : B.GlobalCone | IsMax g}).toFinset
    let g := M.sup' ((Set.toFinite _).toFinset_nonempty.2 (exists_isMax_globalCone h))
      GlobalCone.piProfile
    toLex (g, (M.filter fun x => x.piProfile = g).card)
  else toLex (toLex (0, toLex (0, toLex (0, 0))), 0)

end ConeComplex.Cobordism

end HodgeAtoms
