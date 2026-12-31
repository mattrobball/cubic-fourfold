module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».iritani.master_borel_blowup_coordinates.borel_orientation
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.finite_model_projection_public.finiteModelProjectiveProjection
import TauCeti.Topology.VectorBundle.Pullback
import TauCeti.Topology.VectorBundle.RestrictScalars
public import TauCeti.Topology.VectorBundle.EulerClass
public import TauCeti.Topology.VectorBundle.Thom.Isomorphism
import TauCeti.Topology.VectorBundle.Thom.Gysin
import TauCeti.Topology.VectorBundle.Thom.Homology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.master_data.equivariant_restriction_maps.kirwan_map_x_tilde.kunneth_map_bijective.finite_projective_cohomology_kunneth.topological_power_gysin_thom_transfer

public noncomputable section

open CategoryTheory Bundle

namespace HodgeAtoms

instance (s : ℕ) (b : TauCeti.ComplexProjectiveSpace s) :
    NormedAddCommGroup ((weightOneLineBundle s).Fiber b) :=
  inferInstanceAs (NormedAddCommGroup ℂ)

instance (s : ℕ) (b : TauCeti.ComplexProjectiveSpace s) :
    NormedSpace ℝ ((weightOneLineBundle s).Fiber b) :=
  inferInstanceAs (NormedSpace ℝ ℂ)

instance (s : ℕ) (b : TauCeti.ComplexProjectiveSpace s) :
    NormedSpace ℂ ((weightOneLineBundle s).Fiber b) :=
  inferInstanceAs (NormedSpace ℂ ℂ)

instance (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y] [ContinuousSMul ℂˣ Y] (s : ℕ) :
    VectorBundle ℝ ℂ
      (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber) :=
  VectorBundle.restrictScalars ℝ ℂ ℂ _

/-- The Thom class over ℂ of the pullback of the weight-one line bundle to the
`s`-th finite Borel model of `Y`. -/
noncomputable def borelWeightOneThomClass (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ) :
    (TauCeti.thomPair ℂ
      (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)).singularCohomology
        (ModuleCat.of ℂ ℂ) ℂ (ModuleCat.of ℂ ℂ) (Module.finrank ℝ ℂ) :=
  ((singularRelativeCoefficientChange (Int.castRingHom ℂ)
      (TauCeti.thomPair ℂ
        (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber))).1.2
          (Module.finrank ℝ ℂ)).hom
    ((show Module.finrank ℝ ℂ = 1 + 1 by simp [Complex.finrank_real_complex]) ▸
      ((weightOneOrientation s).pullback (finiteModelProjectiveProjection Y s)).thomClass
        (show Module.finrank ℝ ℂ = 1 + 1 by simp [Complex.finrank_real_complex]))

/-- The Thom class above is a Thom class. -/
theorem isThomClass_borelWeightOneThomClass (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s : ℕ) :
    TauCeti.IsThomClass ℂ
      (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)
      (borelWeightOneThomClass Y s) :=
  isThomClass_singularRelativeCoefficientChange_thomClass
    ((weightOneOrientation s).pullback (finiteModelProjectiveProjection Y s))
    (show Module.finrank ℝ ℂ = 1 + 1 by simp [Complex.finrank_real_complex])
    (Int.castRingHom ℂ)

/-- The Thom map of the class above is bijective in every degree. -/
theorem bijective_borelWeightOneThomMap (Y : Type) [TopologicalSpace Y] [MulAction ℂˣ Y]
    [ContinuousSMul ℂˣ Y] (s p : ℕ) :
    Function.Bijective (TauCeti.thomMap ℂ
      (⇑(finiteModelProjectiveProjection Y s) *ᵖ (weightOneLineBundle s).Fiber)
      (ModuleCat.of ℂ ℂ) (Module.finrank ℝ ℂ) p (p + Module.finrank ℝ ℂ) rfl
      (borelWeightOneThomClass Y s)) :=
  TauCeti.bijective_thomMap_of_field _ _ _ rfl (isThomClass_borelWeightOneThomClass Y s)

end HodgeAtoms
