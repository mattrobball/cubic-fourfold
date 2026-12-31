module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.api.properNumericalCurvePushforward_mk
public import HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward_public.properNumericalCurvePushforward

public section

open AlgebraicGeometry CategoryTheory
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing
open HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.numerical_curve_classes.cycle_group_and_degree_pairing.one_cycle_pairing.one_cycle_group
open HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward (properNumericalCurvePushforward)

namespace HodgeAtoms.BlowupCoefficientRings

@[blueprint "blowup_strict_fiber_pushforward_comp"]
theorem properNumericalCurvePushforward_comp_apply
    {K : Type*} [Field K] {V W U : Scheme}
    {v : V ⟶ Spec (CommRingCat.of K)}
    {w : W ⟶ Spec (CommRingCat.of K)}
    {u : U ⟶ Spec (CommRingCat.of K)}
    [IsProper v] [IsProper w] [IsProper u]
    (f : V ⟶ W) [IsProper f] (hfw : f ≫ w = v)
    (g : W ⟶ U) [IsProper g] (hgu : g ≫ u = w)
    (c : oneCycleGroup V ⧸ ⨅ L : TauCeti.AlgebraicGeometry.InvertibleSheaf V,
      (oneCyclePairing v L).ker) :
    properNumericalCurvePushforward g hgu
        (properNumericalCurvePushforward f hfw c) =
      properNumericalCurvePushforward (f ≫ g)
        (by simp [Category.assoc, hgu, hfw]) c := by
  refine QuotientAddGroup.induction_on c ?_
  intro z
  rw [HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.properNumericalCurvePushforward_mk
    (f := f) hfw z]
  rw [HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.properNumericalCurvePushforward_mk
    (f := g) hgu]
  rw [HodgeAtoms.Nodes.«def».proper_numerical_curve_pushforward.properNumericalCurvePushforward_mk
    (f := f ≫ g)
    (hbase := by simp [Category.assoc, hgu, hfw])]
  apply congrArg QuotientAddGroup.mk
  apply Subtype.ext
  dsimp only
  symm
  refine AlgebraicGeometry.AlgebraicCycle.map_comp f
    (fun x : V => Order.height x) (fun y : W => Order.height y)
    g (fun z : U => Order.height z) z.1 ?_
  intro x
  have hfx : Order.height (f x) ≤ Order.height x :=
    SpecializingMap.height_apply_le_height f.isClosedMap.specializingMap x
  have hgfx : Order.height (g (f x)) ≤ Order.height (f x) :=
    SpecializingMap.height_apply_le_height g.isClosedMap.specializingMap (f x)
  dsimp only [AlgebraicCycle.mapCoeff]
  by_cases hcomp : Order.height x = Order.height (g (f x))
  · have hxf : Order.height x = Order.height (f x) :=
      le_antisymm (hcomp ▸ hgfx) hfx
    have hfg : Order.height (f x) = Order.height (g (f x)) := hxf.symm.trans hcomp
    simp only [Scheme.Hom.comp_apply, hcomp, hfg, ↓reduceIte,
      Scheme.Hom.residueDegree_comp]
  · by_cases hxf : Order.height x = Order.height (f x)
    · have hfg : Order.height (f x) ≠ Order.height (g (f x)) := fun h =>
        hcomp (hxf.trans h)
      simp only [Scheme.Hom.comp_apply, hxf, hfg, ↓reduceIte, zero_mul]
    · simp only [Scheme.Hom.comp_apply, hcomp, hxf, ↓reduceIte, mul_zero]

end HodgeAtoms.BlowupCoefficientRings
