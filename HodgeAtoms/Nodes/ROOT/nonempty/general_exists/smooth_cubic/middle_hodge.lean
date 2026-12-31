module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_exists.smooth_cubic.kahler_form
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_cohomology.middle_hodge_number
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.comparison_bijective
import SymplecticGeometry.Geometry.Manifold.DeRham.Kahler.HodgeNumbers

public section

open AlgebraicGeometry CategoryTheory TauCeti
open scoped Manifold ContDiff

namespace HodgeAtoms.SmoothCubicEquation

variable (F : SmoothCubicEquation)

/-- The Hodge number `h^{3,1}` of a smooth cubic fourfold is `1`. -/
@[blueprint "nl_middle_hodge"]
theorem finrank_hodge_three_one :
    Module.finrank ℂ ((deRhamClass (E := Fin 4 → ℂ) F.Points).2 3 1) = 1 :=
  middleHodgeNumber F.form F.ne_zero F.mem_homogeneous F.smooth

/-- The Hodge number `h^{1,3}` of a smooth cubic fourfold is `1`. -/
theorem finrank_hodge_one_three :
    Module.finrank ℂ ((deRhamClass (E := Fin 4 → ℂ) F.Points).2 1 3) = 1 := by
  have hinj := ((integrationComparison_bijective (E := Fin 4 → ℂ) F.Points).1 4).1
  have h (p q : ℕ) (hpq : p + q = 4)
      (V : Submodule ℂ (complexDeRhamCohomology 𝓘(ℝ, Fin 4 → ℂ) F.Points 4))
      (hV : V = complexDeRhamCohomology.hodgePiece
        (SmoothAlmostComplexStructure.ofComplexManifold (Fin 4 → ℂ) F.Points) 4 p q) :
      Module.finrank ℂ (V.map (complexDeRhamComparison 𝓘(ℝ, Fin 4 → ℂ) F.Points 4)) =
        Module.finrank ℂ V :=
    (Submodule.equivMapOfInjective _ hinj V).finrank_eq.symm
  have h31 := F.finrank_hodge_three_one
  rw [deRhamClass_snd_eq_map_hodgePiece] at h31 ⊢
  refine (h 1 3 rfl _ rfl).trans ?_
  refine (complexDeRhamCohomology.finrank_hodgePiece_symm _ 4 1 3).trans ?_
  exact (h 3 1 rfl _ rfl).symm.trans h31

/-- On a smooth cubic fourfold the Hodge pieces of types `(3,1)` and `(1,3)` meet only in zero. -/
theorem disjoint_hodge_three_one_one_three :
    Disjoint ((deRhamClass (E := Fin 4 → ℂ) F.Points).2 3 1)
      ((deRhamClass (E := Fin 4 → ℂ) F.Points).2 1 3) := by
  have : SecondCountableTopology F.Points :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin 4 → ℂ) F.Points
  have h := (kahlerCohomologyHodgeDecomposition (E := Fin 4 → ℂ) F.kahlerForm
    F.isKahler_kahlerForm 4).submodule_iSupIndep.pairwiseDisjoint
  exact h (i := ⟨(3, 1), by simp⟩) (j := ⟨(1, 3), by simp⟩) (by simp)

end HodgeAtoms.SmoothCubicEquation
