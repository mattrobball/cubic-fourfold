module

public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.universal_incidence_family.gluing
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_zero_scheme_public.standardProjectivePair_isProper
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Noetherian
public import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.FinitePresentation

public section

open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open scoped TensorProduct

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

/-- The universal ambient space `W` is proper over the parameter space. -/
theorem univAmbientToBase_isProper (a b : ℕ) :
    IsProper (univAmbientToBase a b) := by
  haveI : IsProper (projPairToBase a b) := standardProjectivePair_isProper a b
  change IsProper (pullback.snd (projPairToBase a b)
    (Spec.map (CommRingCat.ofHom (algebraMap ℂ (paramRing a b)))))
  infer_instance

/-- The parameter space is locally Noetherian. -/
theorem paramBase_isLocallyNoetherian (a b : ℕ) :
    IsLocallyNoetherian (paramBase a b) := by
  change IsLocallyNoetherian (Spec (CommRingCat.of (paramRing a b)))
  rw [isLocallyNoetherian_Spec]
  infer_instance

/-- The universal ambient space `W` is locally Noetherian. -/
theorem univAmbient_isLocallyNoetherian (a b : ℕ) :
    IsLocallyNoetherian (univAmbient a b) := by
  haveI : IsProper (univAmbientToBase a b) := univAmbientToBase_isProper a b
  haveI : LocallyOfFiniteType (univAmbientToBase a b) := inferInstance
  haveI : IsLocallyNoetherian (paramBase a b) := paramBase_isLocallyNoetherian a b
  exact LocallyOfFiniteType.isLocallyNoetherian (univAmbientToBase a b)

/-- The universal ambient space is locally of finite presentation over the parameter space. -/
theorem univAmbientToBase_locallyOfFinitePresentation (a b : ℕ) :
    LocallyOfFinitePresentation (univAmbientToBase a b) := by
  haveI : IsProper (univAmbientToBase a b) := univAmbientToBase_isProper a b
  haveI : LocallyOfFiniteType (univAmbientToBase a b) := inferInstance
  haveI : IsLocallyNoetherian (paramBase a b) := paramBase_isLocallyNoetherian a b
  exact (LocallyOfFinitePresentation.iff_locallyOfFiniteType).mpr inferInstance

/-- The universal incidence subscheme is proper over the parameter space. -/
theorem universalIncidence_subscheme_isProper
    (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) :
    IsProper ((universalIncidenceIdeal a b F hhom).subschemeι ≫ univAmbientToBase a b) := by
  haveI : IsProper (univAmbientToBase a b) := univAmbientToBase_isProper a b
  haveI : IsProper (universalIncidenceIdeal a b F hhom).subschemeι := by
    infer_instance
  exact (IsProper.comp_iff).mpr inferInstance

/-- The universal incidence subscheme is locally of finite presentation over the parameter
space. -/
theorem universalIncidence_subscheme_locallyOfFinitePresentation
    (a b : ℕ) (F : MvPolynomial (Fin 6) ℂ)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3) :
    LocallyOfFinitePresentation
      ((universalIncidenceIdeal a b F hhom).subschemeι ≫ univAmbientToBase a b) := by
  haveI : LocallyOfFinitePresentation (univAmbientToBase a b) :=
    univAmbientToBase_locallyOfFinitePresentation a b
  haveI : IsLocallyNoetherian (univAmbient a b) := univAmbient_isLocallyNoetherian a b
  haveI : LocallyOfFinitePresentation (universalIncidenceIdeal a b F hhom).subschemeι :=
    (AlgebraicGeometry.Scheme.IdealSheafData.locallyOfFinitePresentation_subschemeι_iff
      (universalIncidenceIdeal a b F hhom)).mpr (fun U => by
        haveI hN : IsNoetherianRing Γ(univAmbient a b, U.val) :=
          IsLocallyNoetherian.component_noetherian U
        exact Ideal.fg_of_isNoetherianRing _)
  exact (AlgebraicGeometry.locallyOfFinitePresentation_comp
    (universalIncidenceIdeal a b F hhom).subschemeι (univAmbientToBase a b))

end

end HodgeAtoms

end
