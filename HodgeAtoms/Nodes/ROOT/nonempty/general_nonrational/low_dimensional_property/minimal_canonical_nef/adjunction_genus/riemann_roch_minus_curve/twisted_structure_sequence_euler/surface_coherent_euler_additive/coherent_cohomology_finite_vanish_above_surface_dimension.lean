module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.integral_curve_euler_bound.proper_curve_cohomology.proper_coherent_cohomology_finite.projective_coherent_cohomology_finite
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import Oka.Algebra.Category.ModuleCat.Sheaf.Coherent.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.Module.Base
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.structure_sequence_euler.projective_coherent_cohomology_finite_dimensional_and_vanishing.vanishing_above_dimension.cover
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RelativeDimension
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpectrum
import Oka.Algebra.Category.ModuleCat.Sheaf.Colimits

public section

open AlgebraicGeometry CategoryTheory
open scoped BigOperators

namespace HodgeAtoms

/-- Coherent cohomology of a smooth connected projective complex surface is
finite-dimensional in every nonnegative degree and zero above degree two. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.twisted_structure_sequence_euler.surface_coherent_euler_additive.coherent_cohomology_finite_vanish_above_surface_dimension"]
theorem surface_coherent_cohomology_finite_vanish_above_surface_dimension
    (S : SmoothProjectiveComplexVariety)
    [SmoothOfRelativeDimension 2 S.structureMap]
    (F : S.scheme.Modules) (hF : SheafOfModules.IsCoherent F) :
    letI : S.scheme.Over (Spec (.of ℂ)) := ⟨S.structureMap⟩
    (∀ q : ℕ, FiniteDimensional ℂ (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q)) ∧
    (∀ q : ℕ, 2 < q → Subsingleton (TauCeti.AlgebraicGeometry.Scheme.Modules.Cohomology F q)) := by
  have hdim : topologicalKrullDim S.scheme = 2 := by
    exact TauCeti.AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension S.structureMap
  have hdim_le : topologicalKrullDim S.scheme ≤ 2 := by
    rw [hdim]
  obtain ⟨N, ι, hι, hbase, ℓ, hℓ, hℓ_aff, hℓ_cover⟩ :=
    projective_hyperplane_affine_cover S.scheme S.structureMap 2 (by omega) hdim
  letI : IsClosedImmersion ι := hι
  letI : GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) :=
    MvPolynomial.gradedAlgebra
  let U : Fin (2 + 1) → S.scheme.Opens :=
    fun j => ι ⁻¹ᵁ Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ) (ℓ j)
  have hU_aff : ∀ j, IsAffineOpen (U j) := hℓ_aff
  have hU : TopologicalSpace.IsOpenCover U := by
    change (⨆ j, U j) = ⊤
    exact hℓ_cover
  constructor
  · intro q
    rw [← hbase]
    exact projective_coherent_cohomology_finite ℂ N S.scheme ι F hF q
  · intro q hq
    haveI : SheafOfModules.IsCoherent F := hF
    letI : F.IsQuasicoherent := SheafOfModules.IsCoherent.isQuasicoherent F
    haveI : IsSeparated (Limits.terminal.from S.scheme) := by
      rw [← Limits.terminal.comp_from S.structureMap]
      infer_instance
    haveI : IsAffineHom (Limits.pullback.diagonal (Limits.terminal.from S.scheme)) := inferInstance
    have hUcover : Finset.univ.sup U = ⊤ := by
      change (⨆ j, U j) = ⊤ at hU
      simpa only [Finset.sup_eq_iSup, Finset.mem_univ, iSup_true] using hU
    exact Scheme.Modules.subsingleton_cohomology_of_isAffineOpen_of_card_le F
      Finset.univ_nonempty U (fun j _ => hU_aff j) hUcover q (by simp; omega)

end HodgeAtoms
