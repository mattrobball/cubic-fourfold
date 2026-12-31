module

public meta import HodgeAtoms.Blueprint.Attr
public import Hironaka.Scheme.Resolution.Basic
public import Hironaka.Scheme.FiniteType
public import Hironaka.Scheme.BlowUpSequence.Projective
public import Mathlib.Basic.Complex.Basic

public section

open CategoryTheory

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.hironaka_resolution_residual_bridge.complex_spec_identity_resolution"]
theorem hironakaComplexSpecIdentityResolution
    (k : ℕ) (X : AlgebraicGeometry.AlgScheme ℂ)
    (_hXspec : X = AlgebraicGeometry.AlgScheme.of
      (AlgebraicGeometry.Spec (CommRingCat.of ℂ)))
    (_hk0 : k = 0) :
    AlgebraicGeometry.Scheme.BlowUpSequence.IsResolution (X := X)
      (AlgebraicGeometry.Scheme.BlowUpSequence.nil X.left) := by
  cases _hXspec
  refine ⟨?_, ?_, ?_⟩
  · change AlgebraicGeometry.Smooth (𝟙 _ ≫ 𝟙 _)
    simp only [Category.id_comp]
    infer_instance
  · exact AlgebraicGeometry.Scheme.BlowUpSequence.isProjective_composite _
  · refine ⟨⊤, dense_univ, ?_⟩
    change IsIso ((𝟙 (AlgebraicGeometry.Spec (CommRingCat.of ℂ))) ∣_ ⊤)
    infer_instance

end HodgeAtoms
