module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.compatible
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.fundamental_class
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.point_resolution
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.smooth_section
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.cubic_small_quantum_matrix.line_exists.chern_nonzero.grassmannian_integration.flag_pushforward.projective_space_top_intersection.chow_degree_comparison.chern_cap_cycle_class.nonzero_sections
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.poincare_pairing.integration.integral_complex_fundamental_class_public.integral_complex_fundamental_class

public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Chow
open scoped Classical

namespace HodgeAtoms

variable (Z : Over (Spec (CommRingCat.of ℂ)))
  [AlgebraicGeometry.IsIntegral Z.left] [IsLocallyNoetherian Z.left] [IsProjective Z.hom]
  [LocallyOfFiniteType (Z.left ↘ Spec (CommRingCat.of ℂ))]

/-- The smooth case: both `M` and `L ⊗ M` have sections for a suitable `M`, and compatibility
cancels. -/
private theorem chernCapCompatible_genericPoint (k : ℕ)
    [SmoothOfRelativeDimension (k + 1) Z.hom] [ConnectedSpace Z.left]
    [T2Space (ComplexPoint Z)] [SecondCountableTopology (ComplexPoint Z)]
    (L : InvertibleSheaf Z.left)
    (hξ : genericPoint Z.left ∈ pointsOfDimension Z.left ((k + 1 : ℕ) : ℤ)) :
    ChernCapCompatible Z (k + 1) L k
      (cycleClass ⟨Function.locallyFinsuppWithin.single (genericPoint Z.left) (1 : ℤ),
        HodgeAtoms.Chow.single_mem_cyclesOfDimension hξ⟩) := by
  obtain ⟨M, ⟨s, hs⟩, ⟨t, ht⟩⟩ := exists_twist_nonzero_sections Z.left ‹IsProjective Z.hom› L
  exact ChernCapCompatible.of_tensor
    (chernCapCompatible_genericPoint_of_section k Z (L.tensorProduct M) t ht hξ)
    (chernCapCompatible_genericPoint_of_section k Z M s hs hξ)

/-- On a smooth projective complex variety, the rational cycle class turns the divisor operator of
a line bundle into the cap product with its first Chern class, on every Chow class. -/
theorem chernCapCompatible_all (d m : ℕ) [SmoothOfRelativeDimension d Z.hom]
    [T2Space (ComplexPoint Z)] [SecondCountableTopology (ComplexPoint Z)]
    (L : InvertibleSheaf Z.left) (a : ChowGroup Z.left ((m + 1 : ℕ) : ℤ)) :
    ChernCapCompatible Z d L m a := by
  have : AlgebraicGeometry.IsNoetherian Z.left := AlgebraicGeometry.isNoetherian_of_isProjective Z
  refine ChernCapCompatible.of_points (fun x hx => ?_) a
  obtain ⟨V, W, i, r, _, hWi, _, _, _, _, _, hWp, hWs, hWc, _, hpt, hres⟩ :=
    exists_resolution_over_point Z (m + 1) x hx
  have : IsLocallyNoetherian W.left := LocallyOfFiniteType.isLocallyNoetherian W.hom
  have : LocallyOfFiniteType (W.left ↘ Spec (CommRingCat.of ℂ)) :=
    inferInstanceAs (LocallyOfFiniteType W.hom)
  have horient := analytic_manifold_orientation_fundamental_class (m + 1) W
  have : T2Space (ComplexPoint W) := horient.1.2.2.1
  have : SecondCountableTopology (ComplexPoint W) := horient.1.2.2.2.1
  have : IsProper (r ≫ i).left := isProper_left_of_isProjective (r ≫ i)
  have hξ := genericPoint_mem_pointsOfDimension_of_smooth W (m + 1)
  rw [← chowMap_point (r ≫ i) hξ hx hpt hres]
  exact ChernCapCompatible.map (e := m + 1) (r ≫ i)
    (chernCapCompatible_genericPoint W m _ hξ)

end HodgeAtoms
