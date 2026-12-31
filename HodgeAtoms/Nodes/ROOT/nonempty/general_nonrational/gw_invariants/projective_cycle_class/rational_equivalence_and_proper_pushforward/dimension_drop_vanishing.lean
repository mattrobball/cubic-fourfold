module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Topology.GDelta.MetrizableSpace

/-!
# Dimension-drop vanishing

The first sentence is the projective homology bound: rational singular homology of
`W(C)` vanishes above degree `2 * d`. The second sentence is functoriality of the
same singular chain complex that `rationalChainModel` compares with the explicit
rational chains: a continuous map that factors through the closed inclusion
`W(C) -> X'(C)` pushes a class of degree `2 * k` with `k > d` to zero.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

/-- Rational singular homology of a reduced projective complex scheme of dimension
`d` vanishes in every degree `n > 2 * d`. Consequently, if `W` is a closed
subvariety of a complex projective variety `X'` and a continuous map
`h : T -> X'(C)` factors as the closed inclusion after a map `g : T -> W(C)`,
then `h_* a = 0` for every class `a` in degree `2 * k` with `k > d`. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing"]
theorem dimensionDropVanishing
    (W : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsReduced W.left] [IsProjective W.hom]
    (d : ℕ) (hd : topologicalKrullDim W.left = d) :
    let S := (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
      (ModuleCat.of ℚ (ULift ℚ))
    (∀ n : ℕ, 2 * d < n →
      IsZero ((S.obj (TopCat.of (ComplexPoint W))).homology n)) ∧
    ∀ (X' : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsReduced X'.left] [IsProjective X'.hom]
      (i : W ⟶ X') [IsClosedImmersion i.left] (T : Type) [TopologicalSpace T]
      (g : C(T, ComplexPoint W)) (k : ℕ) (_hk : d < k)
      (a : (S.obj (TopCat.of T)).homology (2 * k)),
      HomologicalComplex.homologyMap
        (S.map (TopCat.ofHom ((Point.continuousMap i).comp g))) (2 * k) a = 0 := by
  intro S
  refine ⟨projectiveHomologyBound W d hd, ?_⟩
  intro X' _ _ i _ T _ g k _hk a
  have hdeg : 2 * d < 2 * k := Nat.mul_lt_mul_of_pos_left _hk (by decide : 0 < 2)
  have hW : IsZero ((S.obj (TopCat.of (ComplexPoint W))).homology (2 * k)) :=
    projectiveHomologyBound W d hd (2 * k) hdeg
  rw [TopCat.ofHom_comp, Functor.map_comp, HomologicalComplex.homologyMap_comp]
  rw [hW.eq_zero_of_tgt
    (HomologicalComplex.homologyMap (S.map (TopCat.ofHom g)) (2 * k)), zero_comp]
  simp [ModuleCat.hom_zero]

end HodgeAtoms
