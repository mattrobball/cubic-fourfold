module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».parameter_space_of_cubics.cubic_hypersurface
public import HodgeConjecture.Definitions.AlgebraicTopology.Singular.Cohomology
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.Projectivization.ZeroLocus
import SymplecticGeometry.Geometry.Manifold.Projectivization.Hypersurface.Lefschetz
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
import HodgeAtoms.Nodes.«def».relative_homology_tau_ceti_comparison
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.complex_points_analytic_manifold.projective_chart_jacobian
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_cohomology.odd_cohomology_vanishing.cubic_smooth_hypersurface

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open MvPolynomial Projectivization TauCeti SymplecticGeometry

namespace HodgeAtoms

/-- For a nonzero homogeneous cubic `F` defining a scheme smooth over `ℂ`, let `X = V(F)`
be its projective zero set. Give projective 5-space the quotient topology from the nonzero
vectors and give `X` the subspace topology. Then `H_j(P^5(ℂ), X; ℚ)` vanishes for `j < 5`.
This is the relative rational homology consequence of Voisin II, Theorem 1.23, obtained
using the degree-three Veronese embedding as in §1.2.3. -/
@[blueprint "ROOT.nonempty.general_nonrational.cubic_cohomology.odd_cohomology_vanishing.low_odd_homology_relative_vanishing"]
theorem cubicFourfold_relativeHomologyVanishes
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2)
    (j : ℕ) (hj : j < 5) :
    letI : TopologicalSpace (Projectivization ℂ (Fin 6 → ℂ)) :=
      TopologicalSpace.coinduced (Projectivization.mk' ℂ) inferInstance
    IsZero (AlgebraicTopology.Singular.RelativeHomology ℚ
      (TopPair.ofSubset (X := TopCat.of (Projectivization ℂ (Fin 6 → ℂ)))
        (TauCeti.complexProjectiveZeroLocus fun _ : Fin 1 => F)) j) := by
  let Xsph : SmoothProjectiveHypersurface 4 3 :=
    cubicSmoothHypersurface F hF hhom hsmooth
  have : NeZero (3 : ℕ) := ⟨by decide⟩
  have hzero : IsZero
      ((TopPair.ofSubset (X := TopCat.of Xsph.veroneseImage)
        {y : Xsph.veroneseImage |
          (y : Projectivization ℂ (Fin (veroneseDim 6 3 - 1 + 1) → ℂ)) ∉
            affineOpen 0}).singularHomology (ModuleCat.of ℚ ℚ) j) := by
    obtain ⟨W, hAW, hW_nhds, e, he⟩ := Xsph.exists_homotopyEquiv_nhds
    have hW : ∀ m, m = j ∨ m + 1 = j →
        IsIso (SSet.homologyMap (TopCat.toSSet.map
          (TopCat.ofHom (ContinuousMap.inclusion hAW))) (ModuleCat.of ℚ ℚ) m) := by
      intro m _hm
      have hIso := e.isIso_homologyMap (ModuleCat.of ℚ ℚ) m
      rw [he] at hIso
      exact hIso
    exact isZero_singularHomology_notMem_affineOpen
      Xsph.isClosed_veroneseImage 0 Xsph.veroneseAffine_def.symm
      (Xsph.contMDiff_coe_veroneseAffine (↑(⊤ : ℕ∞)))
      Xsph.injective_mfderiv_coe_veroneseAffine
      (ModuleCat.of ℚ ℚ) hW hW_nhds
      (by simpa [Module.finrank_fin_fun] using hj)
  have hloc : complexProjectiveZeroLocus (fun _ : Fin 1 ↦ F) =
      complexProjectiveZeroLocus (fun _ : Unit ↦ F) := by
    ext L
    simp only [mem_complexProjectiveZeroLocus]
    constructor
    · intro h i v hv
      exact h 0 v hv
    · intro h i v hv
      exact h () v hv
  have hcarrier : complexProjectiveZeroLocus (fun _ : Fin 1 ↦ F) = Xsph.carrier := by
    rw [hloc, ← cubicSmoothHypersurface_carrier F hF hhom hsmooth]
  let sectionSet : Set Xsph.veroneseImage :=
    {y : Xsph.veroneseImage |
      (y : Projectivization ℂ (Fin (veroneseDim 6 3 - 1 + 1) → ℂ)) ∉ affineOpen 0}
  have hpre : Xsph.carrier = Xsph.veroneseHomeomorph ⁻¹' sectionSet := by
    ext x
    simp only [Set.mem_preimage, sectionSet, Set.mem_ofPred_eq,
      SmoothProjectiveHypersurface.coe_veroneseHomeomorph_apply,
      SmoothProjectiveHypersurface.veroneseMap_mem_affineOpen_iff, not_not]
  have hpre' : complexProjectiveZeroLocus (fun _ : Fin 1 ↦ F) =
      Xsph.veroneseHomeomorph ⁻¹' sectionSet := hcarrier.trans hpre
  let PX := TopPair.ofSubset (X := TopCat.of (Projectivization ℂ (Fin 6 → ℂ)))
    (complexProjectiveZeroLocus fun _ : Fin 1 ↦ F)
  let PY := TopPair.ofSubset (X := TopCat.of Xsph.veroneseImage) sectionSet
  let eSub := Xsph.veroneseHomeomorph.sets hpre'
  let ePair : PX ≅ PY :=
    MorphismProperty.Arrow.isoMk (TopCat.isoOfHomeo eSub)
      (TopCat.isoOfHomeo Xsph.veroneseHomeomorph) (by
        ext x
        rfl)
  have hsing : IsZero (PX.singularHomology (ModuleCat.of ℚ ℚ) j) := by
    have hPY : IsZero (PY.singularHomology (ModuleCat.of ℚ ℚ) j) := by
      simpa [PY, sectionSet] using hzero
    exact hPY.of_iso (TopPair.singularHomologyMapIso (ModuleCat.of ℚ ℚ) ePair j)
  have hgoal : IsZero (AlgebraicTopology.Singular.RelativeHomology ℚ PX j) :=
    hsing.of_iso (relativeHomologyTauCetiIso ℚ PX j)
  change IsZero (AlgebraicTopology.Singular.RelativeHomology ℚ PX j)
  exact hgoal

end HodgeAtoms
