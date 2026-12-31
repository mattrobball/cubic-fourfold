module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates.borel_orientation
public import TauCeti.Topology.VectorBundle.Orientation.Complex.Basic
import all HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates.borel_orientation

public noncomputable section

open CategoryTheory Bundle Filter
open scoped Topology

namespace HodgeAtoms

/-- The orientation used for the degree-two weight-one parameter is the canonical complex
orientation of the weight-one line bundle, reindexed to `Fin 2`. -/
theorem weightOneOrientation_eq_complex (s : ℕ) :
    weightOneOrientation s =
      (TauCeti.VectorBundleOrientation.complex ℂ (weightOneLineBundle s).Fiber).reindex
        (finCongr (by simp : 2 * Module.finrank ℂ ℂ = 2)) := by
  apply TauCeti.VectorBundleOrientation.ext
  intro b
  rw [TauCeti.VectorBundleOrientation.reindex_apply]
  unfold weightOneOrientation
  rw [TauCeti.VectorBundleOrientation.coe_ofEventually]
  rw [TauCeti.VectorBundleOrientation.complex_apply]
  rw [← Orientation.reindex_trans]
  rfl

end HodgeAtoms
