module

public meta import HodgeAtoms.Blueprint.Attr
public import HodgeConjecture.Definitions.AlgebraicGeometry.Hodge.Filtration
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.hodge_filtered_de_rham_complex.api

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.ComplexPoint

namespace HodgeAtoms

attribute [local instance] analyticHasDerivedCategory

/-- Hypercohomology of `F^p Ω^•` vanishes in degrees `n < p`: the source `ℤ[0]` is `≤ 0` and the
shifted target `F^p Ω^•[n]` is `≥ p - n ≥ 1` for the canonical t-structure. -/
private lemma filteredDeRhamHypercohomology_subsingleton
    (X : CategoryTheory.Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral X.left] [Smooth X.hom] (p n : ℤ) (hnp : n < p) :
    Subsingleton (FilteredDeRhamHypercohomology X p n) := by
  have : (constantIntegerSheafComplexInt X).IsStrictlyLE 0 :=
    CochainComplex.isStrictlyLE_of_iso (constantIntegerSheafComplexIntIsoSingleULift X).symm 0
  have : (hodgeFilteredDeRhamComplex X p).IsStrictlyGE p :=
    hodgeFilteredDeRhamComplex_isStrictlyGE X p
  have : DerivedCategory.TStructure.t.IsGE
      ((DerivedCategory.Q.obj (hodgeFilteredDeRhamComplex X p))⟦n⟧) (p - n) :=
    DerivedCategory.TStructure.t.isGE_shift _ p n (p - n) (by lia)
  refine (CategoryTheory.Localization.SmallShiftedHom.equiv (analyticQuasiIsomorphisms X)
    DerivedCategory.Q).subsingleton_congr.mpr ⟨fun f g => ?_⟩
  rw [DerivedCategory.TStructure.t.zero f 0 (p - n) (by lia),
    DerivedCategory.TStructure.t.zero g 0 (p - n) (by lia)]

/-- For integers `n < p`, the Hodge filtration `F^p` in degree `n` vanishes, since the truncated
holomorphic de Rham complex has no terms in degrees below `p`. -/
@[blueprint "hodge_filtration_above_degree_eq_bot"]
theorem hodgeFiltration_above_degree_eq_bot
    (X : CategoryTheory.Over (Spec (CommRingCat.of ℂ)))
    [IsIntegral X.left] [Smooth X.hom] (p n : ℤ) (hnp : n < p) :
    hodgeFiltrationComplexSubmodule X p n = ⊥ := by
  have := filteredDeRhamHypercohomology_subsingleton X p n hnp
  rw [eq_bot_iff]
  intro α hα
  obtain ⟨β, rfl⟩ : α ∈ (filteredToDeRhamCohomology X p n).range := hα
  rw [Submodule.mem_bot, Subsingleton.elim β 0, map_zero]

end HodgeAtoms
