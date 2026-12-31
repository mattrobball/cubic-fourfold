module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.section_effective_cartier
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.noetherian_dim_one_cohomology_vanishes
public import HodgeConjecture.Mathlib.Topology.KrullDimension
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.Basic.Complex.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.LineBundle.Basic

public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg"]
theorem «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg»
    (X : Scheme.{0}) [X.Over (Spec (.of ℂ))]
    [IsIntegral X] [IsProper (X ↘ Spec (.of ℂ))] [QuasiCompact (X ↘ Spec (.of ℂ))]
    (hcurve : topologicalKrullDim X = 1)
    (L : X.Modules) [TauCeti.AlgebraicGeometry.SheafOfModules.isInvertible X L]
    (s : L.sections) (hs : s.val (Opposite.op ⊤) ≠ 0)
    (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ Scheme.Modules.eulerCharBelow ℂ X L n -
      Scheme.Modules.eulerCharBelow ℂ X (SheafOfModules.unit X.ringCatSheaf) n := by
  have hnoeth : TopologicalSpace.NoetherianSpace X := by
    have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of ℂ))
    have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of ℂ))
    have : IsNoetherian X := {}
    infer_instance
  have hcurve' : Order.krullDim (X : Type) = (1 : WithBot ℕ∞) :=
    (topologicalKrullDim_eq_krullDim X).symm.trans hcurve
  obtain ⟨-, D, hD, e, -⟩ :=
    «ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.section_effective_cartier»
      X (X ↘ Spec (.of ℂ)) hcurve' L s hs
  have h2 := HodgeAtoms.effective_cartier_degree_nonneg X hcurve D hD
  dsimp only at h2
  rw [Scheme.Modules.eulerCharBelow_congr ℂ e 2] at h2
  have hstable : ∀ (M : X.Modules) (m : ℕ),
      Scheme.Modules.eulerCharBelow ℂ X M (m + 2) = Scheme.Modules.eulerCharBelow ℂ X M 2 := by
    intro M m
    induction m with
    | zero => simp
    | succ m ih =>
      have hsub : Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology M (m + 2)) :=
        HodgeAtoms.noetherian_dim_one_cohomology_vanishes X (le_of_eq hcurve)
          ((SheafOfModules.toSheaf X.ringCatSheaf).obj M) (m + 2) (by omega)
      rw [show m + 1 + 2 = (m + 2) + 1 by omega, Scheme.Modules.eulerCharBelow_succ, ih,
        Module.finrank_zero_of_subsingleton]
      simp
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact h2.trans_eq
    (congrArg₂ (· - ·) (hstable L m).symm (hstable (SheafOfModules.unit X.ringCatSheaf) m).symm)

end
