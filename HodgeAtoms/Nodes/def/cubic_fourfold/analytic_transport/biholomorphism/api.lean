module

public import Hironaka.Algebra.Proj.BaseChange
import all HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.universal_hypersurface.api
import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface.relative_proj.old_form
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.projectiveAffineCoords
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.universalAmbientProjection
public import HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.universalCubicFiber_smoothOfRelativeDimension
import all HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.IsCubicFormPoint
import all HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.projectiveAffineCoords
import all HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.universalAmbientProjection
import all HodgeAtoms.Nodes.«def».cubic_fourfold.analytic_transport.biholomorphism_public.universalCubicFiber_smoothOfRelativeDimension

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- Both projective projections of the universal cubic give the same map to Spec ℂ. -/
theorem universalAmbientProjection_comp_projToSpec :
    universalAmbientProjection ≫ Proj.projToSpec (Fin 6) ℂ =
      «def.parameter_space_of_cubics.universal_hypersurface».hom ≫
        «def.parameter_space_of_cubics.projective_space_of_forms».hom := by
  let PV := «def.parameter_space_of_cubics.projective_space_of_forms»
  let P5 := relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
    (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ)
  have hP5 : P5 = Over.mk (Proj.projToSpec (Fin 6) ℂ) :=
    relativeProjOverComplex_eq_toSpecZero _ _
  have homCongr {A B : Over (Spec (.of ℂ))} (h : A = B) : HEq A.hom B.hom := by
    cases h
    rfl
  have hBase : P5.hom = Proj.projToSpec (Fin 6) ℂ := eq_of_heq (homCongr hP5)
  have hProduct : pullback.snd PV.hom P5.hom ≫ Proj.projToSpec (Fin 6) ℂ =
      pullback.fst PV.hom P5.hom ≫ PV.hom := by
    rw [← hBase]
    exact pullback.condition.symm
  have h := universalHypersurface_hom_eq
  dsimp only at h
  rw [h]
  unfold universalAmbientProjection
  dsimp only [id]
  refine (Category.assoc _ (pullback.snd PV.hom P5.hom) _).trans ?_
  refine (congrArg (fun f => _ ≫ f) hProduct).trans ?_
  exact (Category.assoc _ (pullback.fst PV.hom P5.hom) _).symm

end HodgeAtoms
