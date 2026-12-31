module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.extended_quantum_modules.pairing_extension.required_data.degreewise_completion_topology
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.laurent_quantum_modules.center_laurent_quantum_module.laurent_cone_bulk_generators

@[expose] public section

open CategoryTheory

namespace HodgeAtoms

open BlowupCoefficientRings

set_option cleanup.letToHave false in
/-- The algebra `T` is the degreewise completion of the given data, and `τ`, `z`, `a`, `Q`, `b`
are its completion topology and coordinates carried across that equality. -/
noncomputable def LaurentConeBulkCoordinatesOn
    (degA : ℤ) (laur : LaurentGradedCompletionData ℂ 2 degA)
    (C : Type) [AddCommMonoid C] (degC : C →+ ℤ) (wt : C →+ ℝ)
    (d : {a : ℕ // 0 < a} → ℕ)
    (data : @ConeBulkCompletionData ℂ inferInstance laur.1 laur.2.1
      laur.2.2.1 laur.2.2.2.1 C inferInstance degC wt d)
    (T : AlgCat.{0} ℂ) (τ : TopologicalSpace T) (z a : T) (Q : C → T)
    (b : {k : ℕ // 0 < k} → T) : Prop :=
  let G := laurentConeBulkGenerators degA laur C degC wt d data
  (degreewiseBulkCoordinateCompletion data.quotData : AlgCat.{0} ℂ) = T ∧
    HEq τ (degreewiseCompletionTopology data.quotData) ∧
    HEq z G.1 ∧ HEq a G.2.1 ∧ HEq Q G.2.2.1 ∧ HEq b G.2.2.2


end HodgeAtoms
