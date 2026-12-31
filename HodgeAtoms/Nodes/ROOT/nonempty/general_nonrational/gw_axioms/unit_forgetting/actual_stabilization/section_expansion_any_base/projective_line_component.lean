module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.IrreducibleComponent
public import Mathlib.Topology.KrullDimension
import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Pullback.Carrier
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersectionLeadingTerm
import StacksFrontier.AlgebraicGeometry.Divisors.ClosedSubschemeDimensionDrop
import StacksFrontier.AlgebraicGeometry.Morphism.KerChart
import StacksFrontier.AlgebraicGeometry.ComponentDegreeReduction.IrreducibleComponentStalk
import Hironaka.Resolution.Algebraic.Kol07.Thm36.ReducedComponents

public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace HodgeAtoms.Stack

universe u

/-- A projective line fibre in a reduced Noetherian curve is an entire
irreducible component with its induced scheme structure. -/
theorem projectiveLine_fibre_component {K : Type u} [Field K] {X Y : Scheme.{u}}
    [IsNoetherian X] [IsReduced X] (hdim : topologicalKrullDim X = 1)
    (r : X ⟶ Y) (g : Y ⟶ Spec (.of K)) (δ : Spec (.of K) ⟶ Y)
    (hδ : δ ≫ g = 𝟙 _) [IsClosedImmersion δ]
    (j : projectiveLine K ⟶ X)
    (hp : IsPullback j (projectiveLine K ↘ Spec (.of K)) r δ) :
    let E := r ⁻¹' ({δ (IsLocalRing.closedPoint K)} : Set Y)
    ∃ hE : E ∈ irreducibleComponents X,
      let e := X.irreducibleComponentι E hE
      (∃ u : X.irreducibleComponent E hE ≅ projectiveLine K,
        u.hom ≫ (projectiveLine K ↘ Spec (.of K)) = e ≫ r ≫ g) ∧
      e ≫ r = e ≫ r ≫ g ≫ δ := by
  have : IsClosedImmersion j :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) hp.flip inferInstance
  have hr : Set.range δ = {δ (IsLocalRing.closedPoint K)} :=
    Set.range_eq_singleton fun x => congrArg δ (Subsingleton.elim x _)
  have hj : Set.range j = r ⁻¹' ({δ (IsLocalRing.closedPoint K)} : Set Y) := by
    rw [Scheme.Pullback.range_fst_of_isPullback hp, hr]
  have hdimj : topologicalKrullDim (Set.range j) = 1 :=
    (Stacks.Divisors.topologicalKrullDim_eq_range_of_isClosedImmersion j).symm.trans
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one K)
  have hirr : IsIrreducible (Set.range j) := by
    rw [← Set.image_univ]
    exact (IrreducibleSpace.isIrreducible_univ _).image j j.continuous.continuousOn
  have hE : r ⁻¹' ({δ (IsLocalRing.closedPoint K)} : Set Y) ∈ irreducibleComponents X := by
    rw [← hj]
    exact Stacks.AlgebraicGeometry.mem_irreducibleComponents_of_topologicalKrullDim_eq
      hirr j.isClosedEmbedding.isClosed_range
      (by rw [hdimj]; exact WithBot.coe_lt_coe.mpr ENat.one_lt_top) (hdimj.trans hdim.symm)
  let E := r ⁻¹' ({δ (IsLocalRing.closedPoint K)} : Set Y)
  let e := X.irreducibleComponentι E hE
  have : IsIntegral (X.irreducibleComponent E hE) :=
    Hironaka.Resolution.isIntegral_irreducibleComponent_of_isReduced E hE
  have he : Set.range e = E := Stacks.AlgebraicGeometry.range_irreducibleComponentι X E hE
  have hker : j.ker = e.ker := by
    rw [j.ker_eq_vanishingIdeal_closure_range, e.ker_eq_vanishingIdeal_closure_range, he, hj]
  let u := Stacks.AlgebraicGeometry.KerChart.isoOfKerEq j e hker
  have hu : u.hom ≫ j = e := Stacks.AlgebraicGeometry.KerChart.isoOfKerEq_hom_comp j e hker
  have heq : e ≫ r = u.hom ≫ (projectiveLine K ↘ Spec (.of K)) ≫ δ := by
    rw [← hu, Category.assoc, hp.w]
  have hb : e ≫ r ≫ g = u.hom ≫ (projectiveLine K ↘ Spec (.of K)) := by
    rw [← Category.assoc, heq, Category.assoc, Category.assoc, hδ, Category.comp_id]
  refine ⟨hE, ⟨u, hb.symm⟩, ?_⟩
  change e ≫ r = e ≫ r ≫ g ≫ δ
  rw [← Category.assoc r, ← Category.assoc e, hb, Category.assoc, ← heq]

end HodgeAtoms.Stack
