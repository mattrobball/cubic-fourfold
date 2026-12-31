module

public meta import HodgeAtoms.Blueprint.Attr

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.Basic.Complex.Basic
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
import Mathlib.AlgebraicGeometry.QuasiAffine
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace Scheme.Modules
open Module (finrank)
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.effective_degree_nonneg.nonzero_section_degree_nonneg.effective_cartier_degree_nonneg.euler_difference_is_divisor_length.euler_additive"]
theorem euler_additive
    (X : Scheme) [X.Over (Spec (.of ℂ))]
    [IsProper (X ↘ Spec (.of ℂ))]
    (hdim : topologicalKrullDim X ≤ 1) :
    (∀ (F : X.Modules), (SheafOfModules.IsCoherent F) →
      (∀ j : ℕ, FiniteDimensional ℂ (Cohomology F j)) ∧
        (∀ j : ℕ, 2 ≤ j → Subsingleton (Cohomology F j))) ∧
    (∀ (S : ShortComplex X.Modules), S.ShortExact →
      (SheafOfModules.IsCoherent S.X₁) → SheafOfModules.IsCoherent S.X₂ → SheafOfModules.IsCoherent S.X₃ →
      ((finrank ℂ (Cohomology S.X₂ 0) : ℤ) -
          (finrank ℂ (Cohomology S.X₂ 1) : ℤ) =
        ((finrank ℂ (Cohomology S.X₁ 0) : ℤ) -
            (finrank ℂ (Cohomology S.X₁ 1) : ℤ)) +
          ((finrank ℂ (Cohomology S.X₃ 0) : ℤ) -
            (finrank ℂ (Cohomology S.X₃ 1) : ℤ)))) := by
  have : IsLocallyNoetherian (Spec (.of ℂ)) := inferInstance
  have : IsLocallyNoetherian X :=
    LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of ℂ))
  have : CompactSpace X :=
    (quasiCompact_iff_compactSpace (X ↘ Spec (.of ℂ))).mp inferInstance
  have : AlgebraicGeometry.IsNoetherian X := by
    constructor
  have : NoetherianSpace X := IsNoetherian.noetherianSpace
  have hfinite_to_tau (F : X.Modules) (hF : SheafOfModules.IsCoherent F) (j : ℕ) :
      FiniteDimensional ℂ (Cohomology F j) := by
    exact (HodgeAtoms.proper_curve_cohomology ℂ X (X ↘ Spec (.of ℂ)) hdim F hF).1 j
  constructor
  · intro F hF
    have hvanish :=
      (HodgeAtoms.proper_curve_cohomology ℂ X (X ↘ Spec (.of ℂ)) hdim F hF).2
    constructor
    · exact hfinite_to_tau F hF
    · intro j hj
      exact hvanish j (by omega)
  · intro S hS hF₁ hF₂ hF₃
    have h₁ (i : ℕ) : FiniteDimensional ℂ (Cohomology S.X₁ i) :=
      hfinite_to_tau S.X₁ hF₁ i
    have h₂ (i : ℕ) : FiniteDimensional ℂ (Cohomology S.X₂ i) :=
      hfinite_to_tau S.X₂ hF₂ i
    have h₃ (i : ℕ) : FiniteDimensional ℂ (Cohomology S.X₃ i) :=
      hfinite_to_tau S.X₃ hF₃ i
    have hvanish₁ :=
      (HodgeAtoms.proper_curve_cohomology ℂ X (X ↘ Spec (.of ℂ))
        hdim S.X₁ hF₁).2
    have hvanish₂ :=
      (HodgeAtoms.proper_curve_cohomology ℂ X (X ↘ Spec (.of ℂ))
        hdim S.X₂ hF₂).2
    have hvanish₃ :=
      (HodgeAtoms.proper_curve_cohomology ℂ X (X ↘ Spec (.of ℂ))
        hdim S.X₃ hF₃).2
    have hadd := Scheme.Modules.eulerCharBelow_eq_add ℂ hS 2
      (fun i _ hi => h₁ i)
      (fun i _ => h₂ i)
      (hvanish₁ 2 (by omega))
    -- Tau Ceti's eulerCharBelow 2 is the full Euler characteristic when
    -- cohomology is finite below 2 and vanishes from degree 2 onward.
    have hfullEuler (M : X.Modules)
        (hfinite : ∀ i : ℕ, FiniteDimensional ℂ (Cohomology M i))
        (hvanish : ∀ i : ℕ, 2 ≤ i → Subsingleton (Cohomology M i)) :
        Scheme.Modules.eulerCharBelow ℂ X M 2 =
          (finrank ℂ (Cohomology M 0) : ℤ) -
            (finrank ℂ (Cohomology M 1) : ℤ) := by
      have _hfinite0 := hfinite 0
      have _hfinite1 := hfinite 1
      have _hvanish2 := hvanish 2 (by omega)
      rw [Scheme.Modules.eulerCharBelow_two]
    have hfull₁ := hfullEuler S.X₁ h₁ hvanish₁
    have hfull₂ := hfullEuler S.X₂ h₂ hvanish₂
    have hfull₃ := hfullEuler S.X₃ h₃ hvanish₃
    rw [hfull₁, hfull₂, hfull₃] at hadd
    exact hadd

end HodgeAtoms


