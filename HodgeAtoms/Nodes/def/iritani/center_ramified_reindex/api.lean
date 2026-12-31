module

public import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex
import all HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index
public import HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex_public.centerAmplitudePower
import all HodgeAtoms.Nodes.«def».iritani.center_ramified_reindex_public.centerAmplitudePower

public noncomputable section

open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_curve_lattice.grading_and_scalar_roots.ramification_index

namespace HodgeAtoms

/-- The defining equation of `centerRamifiedReindex`. -/
theorem centerRamifiedReindex_def {L V : Type*} [Zero V] (r : ℕ) (hr : 2 ≤ r) (shift : ℤ)
    (f : L × ℤ → V)  :
    centerRamifiedReindex r hr shift f =
    Function.extend (fun x : L × ℤ => (x.1, shift +
      (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ) / ((r : ℤ) - 1) * x.2)) f 0 := by
  rfl

/-- The defining equation of `centerAmplitudePower`. -/
theorem centerAmplitudePower_def (r : ℕ) (hr : 2 ≤ r)  :
    centerAmplitudePower r hr =
    ((r : ℤ) * (ramificationIndex (r : ℤ) (by exact_mod_cast hr) : ℤ)) / (2 * ((r : ℤ) - 1)) := by
  rfl

end HodgeAtoms
