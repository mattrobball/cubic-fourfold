module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization
public import HodgeAtoms.Nodes.def.concept.very_ample_line_bundle
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.polarization_total_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.polarization_component_degree
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.positive_tree_cohomology
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.positive_tree_very_ample
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms

/-- On a geometric genus-zero stable-map fibre, the stable-map polarization has the expected
cohomology and its complete linear system is an embedding. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology"]
theorem fiberCohomology
    {K : Type u} [Field K] [IsAlgClosed K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] (n d e : ℕ)
    (P : PointedPrestableFamily (Spec (.of K)) n)
    (f : P.total ⟶ Y)
    (hf : f ≫ (Y ↘ Spec (.of K)) = P.toBase) (H : InvertibleSheaf Y)
    (hH : IsVeryAmple K Y H)
    (hdegree : PrestableMap.degree K ⟨P, f, hf⟩ (LineBundleClass.mk H) = (d : ℤ))
    (hformula : e + 2 = 3 * d + n)
    (he : 1 ≤ e)
    (hgenus : Stack.GenusZero P.toBase)
    (hstable : PrestableMap.IsStableMap ⟨P, f, hf⟩) :
    Subsingleton (Scheme.Modules.Cohomology (stableMapPolarization P f H).obj 1) ∧
      Module.finrank K (Scheme.Modules.Cohomology (stableMapPolarization P f H).obj 0) = e + 1 ∧
      IsVeryAmple K P.total (stableMapPolarization P f H) := by
  have hdeg := stableMapPolarization_eulerDegree_eq n d e P f hf H hdegree hformula hgenus
  have hpos := stableMapPolarization_componentDegree_pos n P f hf H hH hgenus hstable
  have : PrestableFamily (P.total ↘ Spec (.of K)) := P.prestableFamily
  obtain ⟨h1, h0⟩ := genusZeroCurve_cohomology_of_componentDegree_pos (K := K) (X := P.total)
    hgenus (stableMapPolarization P f H) hpos
  refine ⟨h1, ?_, genusZeroCurve_isVeryAmple_of_componentDegree_pos (K := K) (X := P.total)
    hgenus (stableMapPolarization P f H) hpos⟩
  rw [hdeg] at h0
  exact_mod_cast h0

end HodgeAtoms
