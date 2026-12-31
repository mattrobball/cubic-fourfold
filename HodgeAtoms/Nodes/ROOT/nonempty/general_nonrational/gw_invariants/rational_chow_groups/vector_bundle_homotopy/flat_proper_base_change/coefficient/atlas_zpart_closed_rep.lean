module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.Length
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Rank
import HodgeConjecture.Definitions.AlgebraicGeometry.Stratification.Basic
import HodgeConjecture.Lemmas.AlgebraicGeometry.Stratification.Basic
import StacksFrontier.AlgebraicGeometry.FundamentalGroup.AlgebraicClosureBaseChange
import StacksFrontier.AlgebraicGeometry.Morphisms.FibreDimension.FibreRankSemicontinuity
import StacksFrontier.AlgebraicGeometry.Chow.ZeroCyclesIsolatedPoint
import StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.EmbeddedResolution.CartierInverseImageCounterexamples
import StacksFrontier.RingTheory.Length.RingEquiv
import Hironaka.Scheme.Smooth.ExceptionalBaseChange
import TauCeti.AlgebraicGeometry.Morphisms.ClosedImmersion.Basic

public section

open CategoryTheory Opposite AlgebraicGeometry TauCeti.AlgebraicGeometry _root_.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

open Classical in
/-- The reduced closed part of the scheme-theoretic fibre of a finite
morphism over a point, cut out by the points assigned to one component:
the fibre is finite over the residue field, hence discrete, so that
subset of points is closed; the reduced closed subscheme on it has the
same residue degrees and field stalks (local length `1`). Step of
`stack_flat_proper_atlas_residue_degree_eq`. -/
@[blueprint "stack_flat_proper_atlas_zpart_closed_rep"]
theorem atlasChartZPartClosedRep {A C : Scheme.{u}} (a : A) (f : C ⟶ A)
    (hf : IsFinite f) {α : Type (u + 1)} (branch : f.fiber a → α) (Z : α)
    [Fintype (f.fiber a)] :
    ∃ (RZ : Scheme.{u}) (j : RZ ⟶ f.fiber a)
        (πZ : RZ ⟶ Spec (CommRingCat.of (A.residueField a))),
      AlgebraicGeometry.IsClosedImmersion j ∧ πZ = j ≫ (f.fiberToSpecResidueField a) ∧
      IsFinite πZ ∧
      (∀ y : RZ, branch (j.base y) = Z) ∧
      (∀ x : f.fiber a, branch x = Z → ∃ y : RZ, j.base y = x) ∧
      (∀ y : RZ, πZ.residueDegree y =
        (f.fiberToSpecResidueField a).residueDegree (j.base y)) ∧
      (∀ y : RZ, ((Module.length (RZ.presheaf.stalk y)
            (RZ.presheaf.stalk y)).toNat : ℚ) = 1) := by
  classical
  haveI : IsFinite f := hf
  haveI hfin : IsFinite (f.fiberToSpecResidueField a) :=
    Stacks.AlgebraicGeometry.isFinite_fiberToSpecResidueField f a
  haveI : DiscreteTopology (f.fiber a) :=
    Stacks.AlgebraicGeometry.discreteTopology_of_isFinite_over_field (A.residueField a)
      (f.fiberToSpecResidueField a)
  let S : TopologicalSpace.Closeds (f.fiber a) := ⟨{x | branch x = Z}, isClosed_discrete _⟩
  have hrange : Set.range (AlgebraicGeometry.reducedClosedSubschemeι S).base =
      {x | branch x = Z} := AlgebraicGeometry.range_reducedClosedSubschemeι S
  haveI hπfin : IsFinite (AlgebraicGeometry.reducedClosedSubschemeι S ≫
      (f.fiberToSpecResidueField a)) := by infer_instance
  have hpts : ∀ y : AlgebraicGeometry.reducedClosedSubscheme S,
      branch ((AlgebraicGeometry.reducedClosedSubschemeι S).base y) = Z := by
    intro y
    have hy : (AlgebraicGeometry.reducedClosedSubschemeι S).base y ∈
        {x | branch x = Z} := by
      rw [← hrange]; exact ⟨y, rfl⟩
    exact hy
  have hsurj : ∀ x : f.fiber a, branch x = Z →
      ∃ y : AlgebraicGeometry.reducedClosedSubscheme S,
        (AlgebraicGeometry.reducedClosedSubschemeι S).base y = x := by
    intro x hx
    have hxS : x ∈ Set.range (AlgebraicGeometry.reducedClosedSubschemeι S).base := by
      rw [hrange]; exact hx
    exact hxS
  have hresdeg : ∀ y : AlgebraicGeometry.reducedClosedSubscheme S,
      (AlgebraicGeometry.reducedClosedSubschemeι S ≫
          (f.fiberToSpecResidueField a)).residueDegree y =
        (f.fiberToSpecResidueField a).residueDegree
          ((AlgebraicGeometry.reducedClosedSubschemeι S).base y) := by
    intro y
    rw [Scheme.Hom.residueDegree_comp,
      Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks
        (AlgebraicGeometry.reducedClosedSubschemeι S) y, mul_one]
  have hlen1 : ∀ y : AlgebraicGeometry.reducedClosedSubscheme S,
      ((Module.length ((AlgebraicGeometry.reducedClosedSubscheme S).presheaf.stalk y)
          ((AlgebraicGeometry.reducedClosedSubscheme S).presheaf.stalk y)).toNat : ℚ) = 1 := by
    intro y
    have hy : branch ((AlgebraicGeometry.reducedClosedSubschemeι S).base y) = Z := hpts y
    have hstalk : Stacks.AlgebraicGeometry.IdealSheafData.stalk
        (AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal S)
        ((AlgebraicGeometry.reducedClosedSubschemeι S).base y) =
        IsLocalRing.maximalIdeal
          ((f.fiber a).presheaf.stalk
            ((AlgebraicGeometry.reducedClosedSubschemeι S).base y)) := by
      apply Stacks.ResolutionOfSurfaces.stalk_vanishingIdeal_of_inter_eq_singleton S hy
        ⟨{(AlgebraicGeometry.reducedClosedSubschemeι S).base y}, isOpen_discrete _⟩
        (by simp)
      ext z
      simp only [TopologicalSpace.Opens.coe_mk, Set.mem_inter_iff, Set.mem_singleton_iff]
      constructor
      · intro h; exact h.1
      · intro h; exact ⟨h, h ▸ hy⟩
    have hfield := Stacks.AlgebraicGeometry.Scheme.IdealSheafData.isField_stalk_subscheme_of_stalk_eq_maximalIdeal
      (AlgebraicGeometry.Scheme.IdealSheafData.vanishingIdeal S) y hstalk
    letI : Field ((AlgebraicGeometry.reducedClosedSubscheme S).presheaf.stalk y) :=
      hfield.toField
    have hleny : Module.length ((AlgebraicGeometry.reducedClosedSubscheme S).presheaf.stalk y)
        ((AlgebraicGeometry.reducedClosedSubscheme S).presheaf.stalk y) = 1 :=
      Module.length_eq_one _ _
    exact_mod_cast congrArg ENat.toNat hleny
  exact ⟨AlgebraicGeometry.reducedClosedSubscheme S,
    AlgebraicGeometry.reducedClosedSubschemeι S,
    AlgebraicGeometry.reducedClosedSubschemeι S ≫ (f.fiberToSpecResidueField a),
    inferInstance, rfl, hπfin, hpts, hsurj, hresdeg, hlen1⟩

end HodgeAtoms.Stack
