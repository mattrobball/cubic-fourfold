module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.def.concept.stable_map_polarization
public import HodgeAtoms.Nodes.def.concept.very_ample_line_bundle
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Basic
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Stable.Descent
public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import Mathlib.AlgebraicGeometry.Normalization
public import HodgeAtoms.Nodes.def.stack_layer.genus_zero
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.stable_map_polarization_component_degree_formula
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.very_ample_component_map_degree_dichotomy
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.stable_contracted_component_log_degree
public import TauCeti.AlgebraicGeometry.Curves.StableMaps.Degree
public import TauCeti.RingTheory.Nagata

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

universe u

namespace HodgeAtoms

/-- On a genus-zero stable map over an algebraically closed field, with `H` very ample on the
target, the stable-map polarization has degree at least one on the normalization of every
irreducible component. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.bounded_polarization_embedding.fiber_cohomology.polarization_component_degree"]
theorem stableMapPolarization_componentDegree_pos
    {K : Type u} [Field K] [IsAlgClosed K] {Y : Scheme.{u}}
    [Y.Over (Spec (.of K))] (n : ℕ)
    (P : PointedPrestableFamily (Spec (.of K)) n)
    (f : P.total ⟶ Y)
    (hf : f ≫ (Y ↘ Spec (.of K)) = P.toBase) (H : InvertibleSheaf Y)
    (hH : IsVeryAmple K Y H)
    (hgenus : Stack.GenusZero P.toBase)
    (hstable : PrestableMap.IsStableMap ⟨P, f, hf⟩)
    (v : Set P.total) (hv : v ∈ irreducibleComponents P.total) :
    let g := P.total.fromSpecResidueField hv.1.genericPoint
    let ν := g.fromNormalization
    letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ P.toBase⟩
    1 ≤ InvertibleSheaf.eulerDegree K
      ((InvertibleSheaf.pullback ν).obj (stableMapPolarization P f H)) := by
  classical
  dsimp only
  let g := P.total.fromSpecResidueField hv.1.genericPoint
  let ν := g.fromNormalization
  letI : g.normalization.Over (Spec (.of K)) := ⟨ν ≫ P.toBase⟩
  let s_v := {x : g.normalization | ν x ∉ P.toBase.smoothLocus ∨
    ∃ j : Fin n, ν x ∈ Set.range (P.marking j)}.ncard
  let d_v := InvertibleSheaf.eulerDegree K
    ((InvertibleSheaf.pullback (ν ≫ f)).obj H)
  let a_v := InvertibleSheaf.eulerDegree K
    ((InvertibleSheaf.pullback ν).obj (stableMapPolarization P f H))
  have hformula : a_v = -2 + (s_v : ℤ) + 3 * d_v :=
    stableMapPolarization_componentDegree_formula n P f H hgenus v hv
  have hdegree := veryAmple_componentMap_degree_dichotomy n P f hf H hH v hv
  change 1 ≤ a_v
  rcases hdegree with ⟨hcontracted, hd0⟩ | ⟨hnotcontracted, hdpos⟩
  · change d_v = 0 at hd0
    have hlog := stableContractedComponent_logDegree_pos
      n P f hf hgenus hstable v hv hcontracted
    change 1 ≤ -2 + (s_v : ℤ) at hlog
    rw [hformula, hd0]
    omega
  · change 1 ≤ d_v at hdpos
    have hs : 0 ≤ (s_v : ℤ) := Int.natCast_nonneg _
    rw [hformula]
    omega

end HodgeAtoms
