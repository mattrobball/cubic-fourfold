module

public meta import HodgeAtoms.Blueprint.Attr

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent.qc_finite_type_is_coherent_module
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Noetherian
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Presentation

/-!
# Coherence on a locally Noetherian scheme

On a locally Noetherian scheme, coherence is equivalent to quasi-coherence and finite type.
-/

public section

universe u

open AlgebraicGeometry

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.weak_factorization.blowup_steps.finite_type_ideal.locally_noetherian_qc_module_iff_coherent"]
theorem locally_noetherian_qc_module_iff_coherent
    {X : Scheme.{u}} [IsLocallyNoetherian X] (F : X.Modules) :
    (SheafOfModules.IsCoherent F) ↔ F.IsQuasicoherent ∧ F.IsFiniteType := by
  constructor
  · intro hF
    letI : SheafOfModules.IsCoherent F := hF
    exact ⟨SheafOfModules.IsCoherent.isQuasicoherent F, hF.1⟩
  · rintro ⟨hqc, hft⟩
    exact @qc_finite_type_is_coherent_module X ‹IsLocallyNoetherian X› F hqc hft

end HodgeAtoms
