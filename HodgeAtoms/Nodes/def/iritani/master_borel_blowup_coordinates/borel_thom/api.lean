module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates.borel_thom
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_thom_class
public import TauCeti.Topology.VectorBundle.Orientation.ThomClass
import all HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates.borel_thom

public noncomputable section

open CategoryTheory Bundle

namespace HodgeAtoms

/-- Unfolding equation for `borelWeightOneThomClass`. -/
theorem borelWeightOneThomClass_eq (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ) :
    borelWeightOneThomClass Y s =
      ((singularRelativeCoefficientChange (Int.castRingHom ℂ)
          (TauCeti.thomPair ℂ
            (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber))).1.2
              (Module.finrank ℝ ℂ)).hom
        ((show Module.finrank ℝ ℂ = 1 + 1 by simp [Complex.finrank_real_complex]) ▸
          ((weightOneOrientation s).pullback (finiteModelProjectiveProjection Y s)).thomClass
            (show Module.finrank ℝ ℂ = 1 + 1 by simp [Complex.finrank_real_complex])) := by
  rfl

end HodgeAtoms
