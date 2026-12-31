module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.Basic
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.toroidal_factorization.cone_complex.pi_multiplicity_profile.global_cone_order_public.IsCellFace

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



/-- If a cobordism has a global cone, it has a maximal global cone. -/
theorem exists_isMax_globalCone (h : Nonempty B.GlobalCone) :
    {g : B.GlobalCone | IsMax g}.Nonempty := by
  obtain ⟨g, hg⟩ := Set.finite_univ.exists_maximal (Set.univ_nonempty (α := B.GlobalCone))
  exact ⟨g, fun x hx => hg.2 (Set.mem_univ x) hx⟩



end ConeComplex.Cobordism

end HodgeAtoms
