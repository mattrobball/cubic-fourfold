module
public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».chow.flat_pullback_fibre_dimension
public import HodgeConjecture.Definitions.AlgebraicGeometry.Cycle.Support
public import TauCeti.AlgebraicGeometry.Chow.Basic
import HodgeAtoms.Nodes.«def».chow.flat_pullback_div_component_dominates
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.Topology.Sober
import HodgeAtoms.Nodes.«def».chow.first_chern_cap_cycles_public.genericPoint_cycleComponent_mem_pointsOfDimension
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.CategoryTheory.Countable
public import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension
public section

open AlgebraicGeometry CategoryTheory TauCeti.AlgebraicGeometry.Chow

universe u

namespace HodgeAtoms.Chow

/-- The reduced closed subscheme attached to a generic point of the source has the expected
dimension under a flat morphism of pure relative dimension. -/
@[blueprint "flat_pullback_div_component_dimension"]
theorem cycleComponent_genericPoint_mem_pointsOfDimension (k : Type u) [Field k]
    {X W : Scheme.{u}} [X.Over (Spec (.of k))] [W.Over (Spec (.of k))]
    [IsIntegral W]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (W ↘ Spec (.of k))]
    (f : X ⟶ W) [f.IsOver (Spec (.of k))] [Flat f] (r : ℕ)
    [TauCeti.AlgebraicGeometry.PureRelativeDimension r f] {n : ℤ}
    (hW : genericPoint W ∈ pointsOfDimension W (n + 1))
    (η : {x : X // x ∈ genericPoints X}) :
    genericPoint (cycleComponent X η.1) ∈
      pointsOfDimension (cycleComponent X η.1) (n + r + 1) := by
  have hW' : ∃ n₀ : ℕ, Order.height (genericPoint W) = n₀ ∧ (n₀ : ℤ) = n + 1 := by
    have h := mem_pointsOfDimension.mp hW
    exact h
  obtain ⟨n₀, hn₀h, hn₀i⟩ := hW'
  have hmax : ∀ x' : X, f x' = f η.1 → x' ⤳ η.1 → x' = η.1 := by
    intro x' _ hsp
    have h := TauCeti.mem_genericPoints_iff.mp η.2 x' hsp
    exact h
  have hheight : Order.height η.1 = Order.height (f η.1) + r :=
    height_eq_height_add_of_maximal_in_fiber k f r η.1 hmax
  have hdom : IsDominant (cycleComponentι X η.1 ≫ f) :=
    cycleComponentι_comp_flat_isDominant f η
  have hgen : (cycleComponentι X η.1 ≫ f) (genericPoint (cycleComponent X η.1))
      = genericPoint W :=
    Scheme.Hom.genericPoint_eq_of_isDominant (cycleComponentι X η.1 ≫ f)
  have hι : cycleComponentι X η.1 (genericPoint (cycleComponent X η.1)) = η.1 :=
    Scheme.IdealSheafData.subschemeι_genericPoint_vanishingIdeal_closure_singleton η.1
  have hfη : f η.1 = genericPoint W := by
    rw [← hι]
    exact hgen
  have hηmem : η.1 ∈ pointsOfDimension X (n + r + 1) := by
    rw [mem_pointsOfDimension]
    refine ⟨n₀ + r, ?_, ?_⟩
    · rw [hheight, hfη, hn₀h]
      simp
    · push_cast
      omega
  exact genericPoint_cycleComponent_mem_pointsOfDimension hηmem

end HodgeAtoms.Chow
