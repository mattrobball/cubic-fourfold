module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.dolbeault_cohomology.projected_differential_laws.degree_vanishing
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.smooth_form_type_pq.pointwise_type_pieces
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api

@[expose] public section

open scoped Manifold ContDiff

namespace HodgeAtoms

/-- Hodge components vanish above the complex dimension. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_product_hodge_equivariance.hodge_invariance_of_quantum_correlators.poincare_pairing_hodge_circle_invariance.real_form_invariance.weight_orthogonality.hodge_component_pairing_orthogonality.hodge_vanish_above"]
theorem hodgeVanishAbove
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] [FiniteDimensional ℝ E]
    (Y : Type) [TopologicalSpace Y] [T2Space Y] [SigmaCompactSpace Y] [ChartedSpace E Y]
    [IsManifold 𝓘(ℂ, E) ω Y] [IsManifold 𝓘(ℝ, E) ∞ Y]
    (n a b : ℕ) (hn : Module.finrank ℂ E = n) (h : a > n ∨ b > n) :
    (HodgeAtoms.deRhamClass (E := E) Y).2 a b = ⊥ := by
  classical
  refine (Submodule.eq_bot_iff _).2 ?_
  intro c hc
  rw [HodgeAtoms.deRhamClass_snd_eq_map_hodgePiece] at hc
  rcases hc with ⟨α, hα, rfl⟩
  let J := TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E Y
  rcases (TauCeti.complexDeRhamCohomology.mem_hodgePiece_iff J rfl α).mp hα with ⟨φ, hφtype, rfl⟩
  have hφ0 : φ = 0 := by
    apply Subtype.ext
    apply Subtype.ext
    funext y
    have hφy := hφtype.apply y
    rw [TauCeti.SmoothAlmostComplexStructure.toEndomorphism_ofComplexManifold] at hφy
    have hmem := (HodgeAtoms.isOfType_iff_mem_complexTypeEigenspace E a b (φ.val.val y)).1 hφy
    have hpoint := HodgeAtoms.pointwiseTypePieces_eq_bot_of_excess_degree E n a b hn h
    rw [hpoint] at hmem
    have hzero : (φ.val.val y).toAlternatingMap = 0 := (Submodule.mem_bot ℂ).mp hmem
    ext v
    exact congrArg (fun f => f v) hzero
  rw [hφ0, map_zero]
  exact (HodgeAtoms.complexDeRhamComparison 𝓘(ℝ, E) Y (a + b)).map_zero

end HodgeAtoms
