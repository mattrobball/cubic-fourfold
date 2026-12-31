module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points.zero_locus
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import TauCeti.AlgebraicTopology.Cellular.ComplexProjective.Basic
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison
import TauCeti.AlgebraicTopology.Singular.Relative
import TauCeti.Topology.ComplexProjectiveSpace.Projectivization
import Mathlib.Topology.Sheaves.Presheaf

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

/-- In the long exact sequence of the pair `(P^5, X)` for a cubic `F`, vanishing of the relative
group in degree `k + 1` together with vanishing of `H_k(P^5; ℚ)` implies vanishing of
`H_k(X; ℚ)` of the projective zero-locus space. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_cohomology.odd_cohomology_vanishing.low_odd_homology_les"]
theorem cubicFourfold_lowOddOfRelativeAndAmbient
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (k : ℕ)
    (hrel : letI : TopologicalSpace (Projectivization ℂ (Fin 6 → ℂ)) :=
        TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance
      IsZero (AlgebraicTopology.Singular.RelativeHomology ℚ
        (TopPair.ofSubset (X := TopCat.of (Projectivization ℂ (Fin 6 → ℂ)))
          (TauCeti.complexProjectiveZeroLocus fun _ : Fin 1 => F)) (k + 1)))
    (hamb : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) k).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of (TauCeti.ComplexProjectiveSpace 5)))) :
    IsZero (AlgebraicTopology.Singular.Homology ℚ
      (HodgeAtoms.cubicFourfoldComplexPoints F hF hhom) k) := by
  let P : TopPair :=
    TopPair.ofSubset (X := TopCat.of (Projectivization ℂ (Fin 6 → ℂ)))
      (TauCeti.complexProjectiveZeroLocus fun _ : Fin 1 => F)
  have hrel' : IsZero (AlgebraicTopology.Singular.RelativeHomology ℚ P (k + 1)) := hrel
  have hrelTC : IsZero (P.singularHomology (ModuleCat.of ℚ ℚ) (k + 1)) :=
    hrel'.of_iso (HodgeAtoms.relativeHomologyTauCetiIso ℚ P (k + 1)).symm
  have hAmb : IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) k).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of (Projectivization ℂ (Fin 6 → ℂ)))) :=
    hamb.of_iso
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℚ) k).obj
        (ModuleCat.of ℚ ℚ)).mapIso
          (TopCat.isoOfHomeo
            (TauCeti.ComplexProjectiveSpace.homeomorphProjectivization 5))).symm
  have hexact := P.singularHomology_exact_subspace (ModuleCat.of ℚ ℚ) (k + 1) k
  have hsub : IsZero ((TopPair.toSSetPair.obj P).left.homology (ModuleCat.of ℚ ℚ) k) :=
    hexact.isZero_X₂ (hrelTC.eq_of_src _ 0) (hAmb.eq_of_tgt _ 0)
  exact hsub

end HodgeAtoms
