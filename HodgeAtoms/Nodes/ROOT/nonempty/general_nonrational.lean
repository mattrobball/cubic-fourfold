module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general
public import Mathlib.AlgebraicGeometry.Birational.Birational
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.rational_fourfolds_property
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_fails_property
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurface_smoothOfRelativeDimension_four
import Mathlib.Algebra.Category.Ring.FilteredColimitsLocal
import Mathlib.AlgebraicGeometry.LimitsOver

@[expose] public section

open AlgebraicGeometry CategoryTheory

namespace HodgeAtoms

/-- A smooth cubic fourfold `X = V(F) ⊆ ℙ⁵_ℂ` whose rational Hodge classes in each degree `2a`,
`0 ≤ a ≤ 4`, are exactly the rational multiples of the `a`-th power of the hyperplane class is
not birational over `ℂ` to projective four-space. -/
@[blueprint "ROOT.nonempty.general_nonrational"]
theorem generalNonrational
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    letI : SmoothOfRelativeDimension 4 ((«def.cubic_fourfold» F hF hhom hsmooth).2.1).hom :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
    noetherLefschetzGeneral F hF hhom hsmooth →
      ¬ Scheme.BirationalOver ((«def.cubic_fourfold» F hF hhom hsmooth).2.1).hom
        (ProjectiveSpace.toBase (Fin 5) (Spec (CommRingCat.of ℂ))) := by
  have : SmoothOfRelativeDimension 4 ((«def.cubic_fourfold» F hF hhom hsmooth).2.1).hom :=
    cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
  intro hNL hBir
  let Yoh := («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
  let V : SmoothProjectiveComplexVariety :=
    { scheme := Yoh.left
      isIntegral := (cubicHypersurface_isIntegral F hF hhom hsmooth).1
      structureMap := Yoh.hom
      smooth := hsmooth
      projective := cubicHypersurface_isProjective F hF hhom hsmooth }
  have hdim : topologicalKrullDim V.scheme = 4 := by
    have : Nonempty V.scheme := V.isIntegral.nonempty
    have : SmoothOfRelativeDimension 4 V.structureMap :=
      cubicHypersurface_smoothOfRelativeDimension_four F hF hhom hsmooth
    exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension V.structureMap
  have hTriple : TripleRootProperty V :=
    rationalFourfoldsProperty V hdim hBir
  have hNL2 := hNL 2 (by decide)
  have hIsoEq :
      let X := («def.cubic_fourfold» F hF hhom hsmooth).2.1
      have : AlgebraicGeometry.Smooth X.hom := hsmooth
      have : IsProjective X.hom :=
        cubicHypersurface_isProjective F hF hhom hsmooth
      actualComplexPointSingularCohomologyULiftIso X ℚ (2 * 2) =
        (HomologicalComplex.homologyFunctor (ModuleCat ℚ) (ComplexShape.up ℕ) (2 * 2)).mapIso
          (singularCochainULiftIso ℚ (TopCat.of (ComplexPoint X))).1 := by
    let X := («def.cubic_fourfold» F hF hhom hsmooth).2.1
    have : AlgebraicGeometry.Smooth X.hom := hsmooth
    have : IsProjective X.hom :=
      cubicHypersurface_isProjective F hF hhom hsmooth
    apply Iso.ext
    unfold actualComplexPointSingularCohomologyULiftIso singularCochainULiftIso
    dsimp only [Functor.mapIso_hom]
    congr 1
  refine cubicFailsProperty F hF hhom hsmooth ?_ hTriple
  dsimp only
  rw [hIsoEq]
  exact hNL2

end HodgeAtoms
