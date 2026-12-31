module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.Cohomology.LongExactSequence
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.Basic.Complex.Basic
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Presentation
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpectrum
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Noetherian

public section

open AlgebraicGeometry CategoryTheory Limits
open TauCeti.AlgebraicGeometry.Scheme.Modules

namespace HodgeAtoms

attribute [local instance] MvPolynomial.gradedAlgebra

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.structure_sequence_euler.projective_coherent_cohomology_finite_dimensional_and_vanishing.vanishing_above_dimension"]
theorem projective_scheme_coherent_cohomology_vanishes_above_dimension
    {X : Scheme} (f : X ⟶ Spec (CommRingCat.of ℂ)) [IsProjective f]
    (d : ℕ) (hd : d ≤ 2) (hdim : topologicalKrullDim X = d)
    (F : X.Modules) (hF : SheafOfModules.IsCoherent F) (i : ℕ) (hi : d < i) :
    let _ : X.Over (Spec (CommRingCat.of ℂ)) := ⟨f⟩
    Subsingleton (Cohomology F i) := by
  intro _
  let _ := hd
  have : SheafOfModules.IsCoherent F := hF
  have : F.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent F
  have : IsProper f := inferInstance
  have : AlgebraicGeometry.IsNoetherian X := TauCeti.AlgebraicGeometry.isNoetherian_of_finiteType f
  obtain ⟨P⟩ := ‹IsProjective f›.nonempty_presentation
  have : IsClosedImmersion P.immersion := P.isClosedImmersion
  have : IsAffineHom P.immersion := inferInstance
  have : IsAffine (⊤_ Scheme.{0}) :=
    isAffine_of_isAffineHom (terminalIsTerminal.uniqueUpToIso specULiftZIsTerminal).hom
  have : IsAffineHom (terminal.from (Spec (CommRingCat.of ℂ))) := inferInstance
  let q : ProjectiveSpace (Fin (P.ambientDimension + 1)) (Spec (CommRingCat.of ℂ)) ⟶
      Proj (MvPolynomial.homogeneousSubmodule (Fin (P.ambientDimension + 1)) (ULift.{0} ℤ)) :=
    pullback.snd (terminal.from (Spec (CommRingCat.of ℂ)))
      (terminal.from (Proj (MvPolynomial.homogeneousSubmodule (Fin (P.ambientDimension + 1)) (ULift.{0} ℤ))))
  have : IsAffineHom q :=
    isAffineHom_isStableUnderBaseChange.of_isPullback (IsPullback.of_hasPullback _ _) inferInstance
  have : IsAffineHom (P.immersion ≫ q) := inferInstance
  exact (P.immersion ≫ q).subsingleton_cohomology_of_topologicalKrullDim_lt_of_isAffineHom_to_proj F
    (by rw [hdim]; exact_mod_cast hi)

@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.structure_sequence_euler.projective_coherent_cohomology_finite_dimensional_and_vanishing"]
theorem projective_scheme_coherent_cohomology_finite_dimensional_and_vanishing
    {X : Scheme.{0}} (f : X ⟶ Spec (.of ℂ)) [IsProjective f]
    (d : ℕ) (hd : d ≤ 2) (hdim : topologicalKrullDim X = d)
    (F : X.Modules) (hF : SheafOfModules.IsCoherent F) :
    let _ : X.Over (Spec (.of ℂ)) := ⟨f⟩
    ∀ i : ℕ,
      FiniteDimensional ℂ (Cohomology F i) ∧
        (d < i → ∀ z : Cohomology F i, z = 0) := by
  intro _ i
  have : SheafOfModules.IsCoherent F := hF
  have : F.IsFinitePresentation := SheafOfModules.IsCoherent.isFinitePresentation F
  have : IsProper (X ↘ Spec (.of ℂ)) := inferInstanceAs (IsProper f)
  constructor
  · exact Scheme.Modules.finite_cohomology_of_isProper ℂ F i
  · intro hi z
    have hvan : Subsingleton (Cohomology F i) :=
      projective_scheme_coherent_cohomology_vanishes_above_dimension
        (f := f) d hd hdim F hF i hi
    exact hvan.elim z 0

end HodgeAtoms
