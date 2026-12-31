module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import Other.AlgebraicGeometry.ComplexPoint.Basic
public import HodgeAtoms.Nodes.«def».cubic_fourfold.fiber_identification.cubic_inclusion_structure
import HodgeAtoms.Nodes.change.«692f59023d3c3189d030da61».neighborhood_retract
import HodgeAtoms.Nodes.change.«692f59023d3c3189d030da61».veronese_section
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.ClosedImmersion
import TauCeti.AlgebraicTopology.Cohomology.Relative
import TauCeti.Geometry.Manifold.Projectivization.Lefschetz
import HodgeConjecture.Lemmas.AlgebraicGeometry.ComplexPoint.Projective
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hyperplane_class.restricted_serre_bundle_public.cubicHypersurfaceInclusion_isClosedImmersion

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
open scoped LinearAlgebra.Projectivization Topology

attribute [local instance] MvPolynomial.gradedAlgebra

namespace HodgeAtoms

/-- For every smooth complex hypersurface `X` of degree 3 in `P⁵_ℂ`, the inclusion
`i : X(ℂ) → P⁵(ℂ)` induces an isomorphism `i* : H²(P⁵(ℂ), ℤ) → H²(X(ℂ), ℤ)` in
integral singular cohomology. -/
@[blueprint "change.692f59023d3c3189d030da61"]
theorem «change.692f59023d3c3189d030da61»
    (F : MvPolynomial (Fin 6) ℂ) (hF : F ≠ 0)
    (hhom : F ∈ MvPolynomial.homogeneousSubmodule (Fin 6) ℂ 3)
    (hsmooth : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).2) :
    let X := complexAnalytification.obj
      («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
    let P5 := complexAnalytification.obj
      (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
    let i : X ⟶ P5 := complexAnalytification.map
      (Over.homMk (cubicHypersurfaceInclusion F hF hhom)
        (cubicHypersurfaceInclusion_comp_structure F hF hhom))
    IsIso ((TauCeti.singularCohomologyFunctor (ModuleCat.of ℤ ℤ) ℤ (ModuleCat.of ℤ ℤ) 2).map i.op) := by
  dsimp only
  let X := complexAnalytification.obj
    («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1
  let P5 := complexAnalytification.obj
    (relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
      (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ))
  let iOver : («def.parameter_space_of_cubics.cubic_hypersurface» F hF hhom).1 ⟶
      relativeProjOverComplex (MvPolynomial (Fin 6) ℂ)
        (MvPolynomial.homogeneousSubmodule (Fin 6) ℂ) :=
    Over.homMk (cubicHypersurfaceInclusion F hF hhom)
      (cubicHypersurfaceInclusion_comp_structure F hF hhom)
  let i : X ⟶ P5 := complexAnalytification.map iOver
  have : IsClosedImmersion iOver.left := cubicHypersurfaceInclusion_isClosedImmersion F hF hhom
  have hi : Topology.IsEmbedding i :=
    (ComplexPoint.isClosedEmbedding_map_of_closedImmersion iOver).isEmbedding
  let P := TopPair.of i hi
  let Z := ModuleCat.of ℤ ℤ
  obtain ⟨S, j, hS, ⟨pairIso⟩, charts, hManifold, hSmooth, hImmersion⟩ :=
    cubicAnalyticVeroneseSection F hF hhom hi
  let A : Set S := {x : S | (x : ℙ ℂ (Fin (55 + 1) → ℂ)) ∉ Projectivization.affineOpen j}
  let Q := TopPair.ofSubset (X := TopCat.of S) A
  change P ≅ Q at pairIso
  obtain ⟨W, hAW, hOpen, retract, hInclusion⟩ :=
    cubicAnalyticNeighborhoodRetract F hF hhom hsmooth (Y := TopCat.of S) A hi pairIso
  have hNeighborhood : W ∈ 𝓝ˢ A := hOpen.mem_nhdsSet.mpr hAW
  have hInclusionHomology (m : ℕ) :
      IsIso (SSet.homologyMap (TopCat.toSSet.map
        (TopCat.ofHom (ContinuousMap.inclusion hAW))) Z m) := by
    rw [← hInclusion]
    exact retract.isIso_homologyMap Z m
  let _ := charts
  have := hManifold
  have hHom (k : ℕ) (hk : k ≤ 3) : IsZero (P.singularHomology Z k) := by
    have hDim : k < Module.finrank ℂ (Fin 5 → ℂ) := by
      rw [Module.finrank_fin_fun]
      omega
    have hZero : IsZero (Q.singularHomology Z k) :=
      TauCeti.isZero_singularHomology_notMem_affineOpen hS j rfl hSmooth hImmersion Z
        (hAW := hAW) (fun m _ ↦ hInclusionHomology m) hNeighborhood hDim
    rw [← TopPair.singularHomologyFunctor_obj Q Z k] at hZero
    rw [← TopPair.singularHomologyFunctor_obj P Z k]
    exact hZero.of_iso ((TopPair.singularHomologyFunctor Z k).mapIso pairIso)
  have h2 : IsZero (P.singularCohomology Z ℤ Z 2) :=
    P.isZero_singularCohomology_of_isZero_singularHomology Z Z 2
      (fun k hk ↦ hHom k (by omega))
  have h3 : IsZero (P.singularCohomology Z ℤ Z 3) :=
    P.isZero_singularCohomology_of_isZero_singularHomology Z Z 3 hHom
  change IsIso (TopCat.singularCohomologyMap (R := Z) (k := ℤ) (M := Z) P.map 2)
  have hMono := (P.singularCohomology_exact_space Z ℤ Z 2).mono_g (h2.eq_of_src _ _)
  have hEpi := (P.singularCohomology_exact_subspace Z ℤ Z 2 3).epi_f (h3.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

end HodgeAtoms
