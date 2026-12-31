module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.zariski.glue
public import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.stable_map_descent_glue
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.stable_map_stack.proper_finite_type_dm_realization.stable_map_effective_descent.stable_map_stack_is_prestack
import TauCeti.AlgebraicGeometry.Sites.Fpqc
import TauCeti.CategoryTheory.Sites.Descent.IsPrestack
import TauCeti.CategoryTheory.Sites.Over.Basic

import HodgeAtoms.Nodes.Concepts.stable_map_absolute_equivariant_perfect_obstruction_theory.zariski.refine
import Mathlib.CategoryTheory.Sites.Descent.Precoverage

public section
open CategoryTheory AlgebraicGeometry HodgeAtoms.Stack HodgeAtoms.HilbertGraph
namespace HodgeAtoms

/-- Stable maps to an arbitrary relative target form a stack for the
Zariski topology. No global projective embedding of the target is required. -/
theorem stableMapSliceIsStack_zariski {B Y : Scheme.{0}} (sY : Y ⟶ B) (n : ℕ) :
    (stableMapSlicePseudofunctor sY n).IsStack (Scheme.zariskiTopology.over B) := by
  have hle := GrothendieckTopology.over_mono Scheme.zariskiTopology_le_fppfTopology B
  have := stableMapSliceIsPrestack sY n
  refine { toIsPrestack := Pseudofunctor.IsPrestack.of_le hle, essSurj_of_sieve := ?_ }
  intro S R₀ hR₀
  obtain ⟨R, hR, hr, hop⟩ := zariskiOpenSieveRefinement R₀ hR₀
  have hp : (stableMapSlicePseudofunctor sY n).IsPrestack (Scheme.zariskiTopology.over B) :=
    Pseudofunctor.IsPrestack.of_le hle
  have hcover : Sieve.ofArrows (fun i : R.arrows.category => i.obj.left)
      (fun i => i.obj.hom) ∈ Scheme.zariskiTopology.over B S := by
    rwa [Sieve.ofArrows_category]
  have hff := Pseudofunctor.fullyFaithfulToDescentData
    (F := stableMapSlicePseudofunctor sY n) (X := fun i : R.arrows.category => i.obj.left)
    (fun i => i.obj.hom) hcover
  have := hff.full
  have := hff.faithful
  suffices hh : ((stableMapSlicePseudofunctor sY n).toDescentData
      (fun i : R.arrows.category => i.obj.hom)).EssSurj by
    have he : ((stableMapSlicePseudofunctor sY n).toDescentData
        (fun i : R.arrows.category => i.obj.hom)).IsEquivalence := {}
    exact (Pseudofunctor.DescentData.isEquivalence_toDescentData_of_sieve_le
      (F := stableMapSlicePseudofunctor sY n)
      (X := fun i : R₀.arrows.category => i.obj.left) (f := fun i => i.obj.hom)
      (X' := fun i : R.arrows.category => i.obj.left) (f' := fun i => i.obj.hom)
      hcover (by rw [Sieve.ofArrows_category, Sieve.ofArrows_category]; exact hr)).essSurj
  constructor
  intro D
  obtain ⟨C, π, A, hsq, hA⟩ := zariskiCartesianCocone R hop
    (fun i => (D.obj i).obj.of.obj.curve.total)
    (fun i => (D.obj i).obj.of.obj.curve.toBase)
    (fun u => stableMapDescentCurveMap sY n D u)
    (fun u => stableMapDescentCurveMap_isPullback sY n D u)
    (fun u v => stableMapDescentCurveMap_comp sY n D u v)
  obtain ⟨ξ, e, _⟩ := stableMapDescentGlue sY n R (hle S hR) D π A hsq hA
  exact ⟨ξ, e⟩

end HodgeAtoms
