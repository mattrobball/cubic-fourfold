module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_ideal_specialization.coordinate_chart_ideal.nonzero_coeff
import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.fiber_ideal_specialization.coordinate_chart_ideal.pullback_chart_ideal
import HodgeAtoms.Nodes.ROOT.low_degree_hodge_classes.low_degree_hodge_dimensions.cotangent_sheaf_cohomology.euler_and_conormal_sequences.fixed_cubic_conormal_sequence.chart_quotient.ideal_sections
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.SplitEpi
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface_public.universal_hypersurface

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits
attribute [local instance] MvPolynomial.gradedAlgebra

/-- On each standard coordinate chart of projective five-space, the pullback of the universal cubic ideal at the point represented by a nonzero cubic F agrees with the ideal of the Proj of its quotient by F. -/
@[blueprint "def.cubic_fourfold.fiber_identification.fiber_ideal_specialization.coordinate_chart_ideal"]
lemma cubicFiber_coordinateChartIdeal
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (b : Spec (CommRingCat.of ℂ) ⟶
      «def.parameter_space_of_cubics.projective_space_of_forms».left)
    (hb : HodgeAtoms.IsCubicFormPoint F hhom b) (i : Fin 6) :
    (let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
     let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
       (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
     let U := «def.parameter_space_of_cubics.universal_hypersurface»
     let iU : U.left ⟶ pullback PV.hom P5.hom := by
       unfold U «def.parameter_space_of_cubics.universal_hypersurface»
       exact Scheme.IdealSheafData.subschemeι _
     let g : P5.left ⟶ pullback PV.hom P5.hom :=
       ((⟨b, hb.1⟩ : SplitEpi PV.hom).pullback P5.hom).section_
     let iF := HodgeAtoms.cubicHypersurfaceInclusion F hF hhom
     let W : P5.left.affineOpens := ⟨Proj.basicOpen
       (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X i),
       Proj.isAffineOpen_basicOpen _ _ (MvPolynomial.isHomogeneous_X _ _) Nat.one_pos⟩
     ((iU.ker).comap g).ideal W = iF.ker.ideal W) := by
  dsimp only
  simp only [id_eq]
  obtain ⟨k0, hk0⟩ := cubicFiber_nonzero_coeff F hF hhom
  have hL0 := cubicFiber_pullback_chart_ideal F hF hhom b hb k0 hk0 i
  dsimp only at hL0
  simp only [id_eq] at hL0
  haveI := HodgeAtoms.cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  have hker := Scheme.Hom.ker_apply (HodgeAtoms.cubicHypersurfaceInclusion F hF hhom)
    ⟨Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) (MvPolynomial.X i),
      Proj.isAffineOpen_basicOpen _ _ (MvPolynomial.isHomogeneous_X _ _) Nat.one_pos⟩
  have hquot := HodgeAtoms.chart_quotient_ideal_sections F hF hhom i
  have hR := hker.trans hquot
  exact hL0.trans hR.symm

end
