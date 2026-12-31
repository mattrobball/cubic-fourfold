module
public meta import HodgeAtoms.Blueprint.Attr
public import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle
import HodgeAtoms.Nodes.«def».chow.closed_subscheme_cycle_comp
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.line_counts.incidence_correlator_count.bidegree_projection.charts
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Basic.Complex.Basic
public import TauCeti.AlgebraicGeometry.Chow.ClosedImmersion
public import TauCeti.AlgebraicGeometry.Chow.Basic

/-!
# The cycle of a closed immersion from an integral scheme

If `j : W ⟶ X` is a closed immersion into a locally Noetherian scheme and `W` is an integral
scheme locally of finite type over `ℂ` of dimension `d`, then the `d`-cycle `[W]_d` read in
`X` is the single point cycle at the image of the generic point of `W`.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TauCeti.AlgebraicGeometry.Chow

namespace HodgeAtoms.Chow

open scoped Classical in
/-- The cycle `[W]_d` of a closed immersion `j : W ⟶ X` from an integral scheme `W` locally of
finite type over `ℂ` of dimension `d` is the single-point cycle at `j (genericPoint W)`. -/
theorem closedSubschemeCycle_eq_single_genericPoint
    {X W : Scheme.{0}} [IsLocallyNoetherian X] [AlgebraicGeometry.IsIntegral W]
    [IsLocallyNoetherian W]
    [W.Over (Spec (CommRingCat.of ℂ))] [LocallyOfFiniteType (W ↘ Spec (CommRingCat.of ℂ))]
    (j : W ⟶ X) [IsClosedImmersion j] (d : ℕ)
    (hd : topologicalKrullDim W = (d : WithBot ℕ∞)) :
    closedSubschemeCycle j (d : ℤ) =
      ⟨Function.locallyFinsuppWithin.single (j (genericPoint W)) (1 : ℤ),
        single_mem_cyclesOfDimension (by
          rw [mem_pointsOfDimension]
          refine ⟨d, ?_, rfl⟩
          rw [Scheme.Hom.height_apply_eq_height j (genericPoint W)]
          have hco : Order.coheight (genericPoint W) = 0 :=
            Order.coheight_eq_zero.mpr fun y _ => genericPoint_specializes y
          have hsum := TauCeti.AlgebraicGeometry.coheight_add_height_eq_topologicalKrullDim
            ℂ (genericPoint W)
          simp only [hco, WithBot.coe_zero, zero_add, hd] at hsum
          exact WithBot.coe_injective hsum) 1⟩ := by
  classical
  have hcomp : closedSubschemeCycle j (d : ℤ) =
      cyclesPushforward j (closedSubschemeCycle (𝟙 W) (d : ℤ)) := by
    simpa only [Category.id_comp] using closedSubschemeCycle_comp (𝟙 W) j (d : ℤ)
  rw [hcomp, HodgeAtoms.BidegProj.hFundSingle d hd]
  apply Subtype.ext
  ext x
  by_cases hx : x ∈ Set.range j
  · obtain ⟨y, rfl⟩ := hx
    rw [cyclesPushforward_apply]
    change Function.locallyFinsuppWithin.single (genericPoint W) (1 : ℤ) y =
      Function.locallyFinsuppWithin.single (j (genericPoint W)) (1 : ℤ) (j y)
    simp only [Function.locallyFinsuppWithin.single_apply,
      j.isClosedEmbedding.injective.eq_iff]
  · rw [cyclesPushforward_apply_of_notMem_range _ hx]
    have hne : x ≠ j (genericPoint W) := fun h => hx ⟨genericPoint W, h.symm⟩
    simp [Function.locallyFinsuppWithin.single_apply, hne]

end HodgeAtoms.Chow
