module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import HodgeAtoms.Nodes.def.ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_classChild1.api

@[expose] public section

open CategoryTheory
open scoped Manifold ContDiff

namespace HodgeAtoms

/-- On a finite-dimensional Hausdorff sigma-compact smooth real manifold modelled on a real
normed space `E` (no complex structure assumed), `HodgeAtoms.deRhamClassMap` -- the class map
of node `def.ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.child1`,
defined on `TauCeti.complexClosedForms` over `𝓘(ℝ, E)` -- factors through Tau Ceti's closed-form
de Rham class `TauCeti.complexDeRhamCohomology.mk` followed by `HodgeAtoms.complexDeRhamComparison`,
compatibly with the wedge of closed forms. -/
@[blueprint "ROOT.very_general_noether_lefschetz.hodge_lattice_criterion.square_in_hodge.cup_type_additive.de_rham_multiplicative.cup_eq.class_map_factorization"]
theorem deRhamClassMapFactorizedWedge
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [SigmaCompactSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℝ, E) ∞ Y]
    (k l : ℕ)
    (alpha : TauCeti.complexClosedForms (𝓘(ℝ, E)) Y k)
    (beta : TauCeti.complexClosedForms (𝓘(ℝ, E)) Y l)
    (hclosed : TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) alpha.1 beta.1 ∈
      TauCeti.complexClosedForms (𝓘(ℝ, E)) Y (k + l)) :
      HodgeAtoms.deRhamClassMap (E := E) Y k alpha =
          HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y k
            (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, E) k alpha) ∧
      HodgeAtoms.deRhamClassMap (E := E) Y l beta =
          HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y l
            (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, E) l beta) ∧
      HodgeAtoms.deRhamClassMap (E := E) Y (k + l)
          ⟨TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) alpha.1 beta.1, hclosed⟩ =
          HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y (k + l)
            (TauCeti.complexDeRhamCohomology.mk 𝓘(ℝ, E) (k + l)
              ⟨TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) alpha.1 beta.1, hclosed⟩) ∧
      ((⟨TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ) alpha.1 beta.1, hclosed⟩ :
          TauCeti.complexClosedForms (𝓘(ℝ, E)) Y (k + l)) :
        TauCeti.SmoothForm (𝓘(ℝ, E)) Y ℂ (k + l)) =
          TauCeti.SmoothForm.wedgeWith (ContinuousLinearMap.mul ℝ ℂ)
            (alpha : TauCeti.SmoothForm (𝓘(ℝ, E)) Y ℂ k)
            (beta : TauCeti.SmoothForm (𝓘(ℝ, E)) Y ℂ l) := by
  exact ⟨by rw [HodgeAtoms.deRhamClassMap_eq]; rfl, by rw [HodgeAtoms.deRhamClassMap_eq]; rfl,
    by rw [HodgeAtoms.deRhamClassMap_eq]; rfl, rfl⟩

end HodgeAtoms
