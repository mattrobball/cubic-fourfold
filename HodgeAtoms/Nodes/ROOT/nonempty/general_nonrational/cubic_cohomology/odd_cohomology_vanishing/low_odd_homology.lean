module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».cubic_fourfold
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_cohomology.odd_cohomology_vanishing.low_odd_homology_relative_vanishing
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_cohomology.odd_cohomology_vanishing.low_odd_homology_les
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Basic
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points_compact_topology_public.complex_points_compact_topology

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

/-- For a smooth cubic hypersurface `X = V(F)` in complex projective 5-space, the rational singular
homology `H_k(X(C), ℚ)` of its analytic complex-point space vanishes for odd `k < 4`. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_cohomology.odd_cohomology_vanishing.low_odd_homology"]
theorem cubicFourfold_lowOddRationalHomology
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let X := («def.cubic_fourfold» F hF hhom hsmooth).2.1
    let Xtop := AlgebraicGeometry.complexAnalytification.obj X
    ∀ k : ℕ, Odd k → k < 4 →
      IsZero (AlgebraicTopology.Singular.Homology ℚ Xtop k) := by
  intro X Xtop k hkodd hklt
  have hamb := TauCeti.ComplexProjectiveSpace.isZero_singularHomology_of_odd
    (n := 5) (ModuleCat.of ℚ ℚ) hkodd
  have hrel := cubicFourfold_relativeHomologyVanishes F hF hhom hsmooth (k + 1) (by omega)
  have key : IsZero (AlgebraicTopology.Singular.Homology ℚ
      (HodgeAtoms.cubicFourfoldComplexPoints F hF hhom) k) :=
    cubicFourfold_lowOddOfRelativeAndAmbient F hF hhom k hrel hamb
  obtain ⟨_, _, _, _, _, ⟨e⟩⟩ :=
    «def.ROOT.nonempty.noether_lefschetz_general.complex_points_compact_topology» F hF hhom hsmooth
  exact key.of_iso (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) k).obj
    (ModuleCat.of ℚ ℚ)).mapIso (TopCat.isoOfHomeo e)).symm

end HodgeAtoms
