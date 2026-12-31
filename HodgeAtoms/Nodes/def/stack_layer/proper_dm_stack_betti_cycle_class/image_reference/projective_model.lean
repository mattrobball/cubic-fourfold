module

public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Topology.KrullDimension.Basic
public import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersections.ChowDegree
public import HodgeConjecture.Definitions.AlgebraicGeometry.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Birational.Birational
import TauCeti.AlgebraicGeometry.Scheme.Normal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.projective_resolution_of_integral_variety
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.iritani_decomposition.initial_data.blowup_cohomology_basis.ordinary_blowup_cohomology_splitting.rational_to_complex_operation_compatibility.exceptional_divisor_submanifold.closed_immersion_submanifold.jacobian_manifold_charts.proper_compactness_cover_descent.proper_quasi_projective_is_projective

public section

open AlgebraicGeometry CategoryTheory Opposite

namespace HodgeAtoms.Stack

/-- A proper integral scheme over `ℂ` has a projective integral model dominating it,
birational (same generic point and same dimension) over it. -/
theorem projectiveModel (W : AlgebraicGeometry.Scheme.{0})
    (g : W ⟶ AlgebraicGeometry.Spec (CommRingCat.of ℂ))
    [AlgebraicGeometry.IsIntegral W] [AlgebraicGeometry.IsProper g] :
    ∃ (T : AlgebraicGeometry.Scheme.{0}) (_ : AlgebraicGeometry.IsIntegral T)
      (r : T ⟶ W),
      AlgebraicGeometry.IsProjective (r ≫ g) ∧
        AlgebraicGeometry.IsProper r ∧ r (genericPoint T) = genericPoint W ∧
        topologicalKrullDim T = topologicalKrullDim W := by
  obtain ⟨Y, π, n, j, U, hYint, hπproper, hπsurj, hjimm, hcomm, hUne, hiso⟩ :=
    Stacks.AlgebraicGeometry.exists_integral_chowModification ℂ g
  haveI : AlgebraicGeometry.IsIntegral Y := hYint
  haveI : AlgebraicGeometry.IsProper π := hπproper
  haveI : Surjective π := hπsurj
  haveI : IsIso (π ∣_ U) := hiso
  have hdimY : topologicalKrullDim Y = topologicalKrullDim W :=
    Stacks.AlgebraicGeometry.topologicalKrullDim_eq_of_isIso_morphismRestrict ℂ g π U hUne
  have hYproj : AlgebraicGeometry.IsProjective (π ≫ g) := by
    have hproper : AlgebraicGeometry.IsProper (π ≫ g) := inferInstance
    refine proper_quasi_projective_is_projective (Over.mk (π ≫ g)) hproper n j hjimm ?_
    exact hcomm.symm
  have hk : ∃ k : ℕ, topologicalKrullDim Y = (k : WithBot ℕ∞) := by
    haveI : AlgebraicGeometry.LocallyOfFiniteType (π ≫ g) := inferInstance
    have hlt : topologicalKrullDim Y < ⊤ :=
      Stacks.AlgebraicGeometry.topologicalKrullDim_lt_top_of_isIntegral ℂ (π ≫ g) (𝟙 Y)
    have hheight : (Order.height (genericPoint Y) : WithBot ℕ∞) = topologicalKrullDim Y :=
      IsGenericPoint.height_eq_topologicalKrullDim (genericPoint_spec Y)
    have hlt2 : Order.height (genericPoint Y) < ⊤ := by
      rw [← hheight] at hlt
      exact WithBot.coe_lt_coe.mp (by simpa using hlt)
    cases hgt : Order.height (genericPoint Y) with
    | top => exact absurd hgt (ne_of_lt hlt2)
    | coe k =>
      refine ⟨k, ?_⟩
      rw [← hheight, hgt]
      simp
  obtain ⟨k, hk⟩ := hk
  obtain ⟨T, r, hTvar, -, -, hTdimk, hproj, hpartial, -⟩ :=
    projective_resolution_of_integral_variety Y (π ≫ g) ⟨hYint, hYproj⟩ k hk
  haveI : AlgebraicGeometry.IsIntegral T := hTvar.1
  have hrgen : r (genericPoint T) = genericPoint Y := by
    obtain ⟨p, hp⟩ := hpartial
    have hrdense : DenseRange r := by
      intro x
      have hx : x ∈ closure (Set.range p.target.ι.base) := by
        rw [Scheme.Opens.range_ι, p.dense_target.closure_eq]
        exact Set.mem_univ x
      refine closure_mono ?_ hx
      rintro y ⟨t, rfl⟩
      have hsurj : Function.Surjective p.iso.hom := by
        intro t
        refine ⟨p.iso.inv t, ?_⟩
        have h1 : p.iso.hom (p.iso.inv t) = t := by
          have h2 : (p.iso.inv ≫ p.iso.hom) t = t := by
            rw [CategoryTheory.Iso.inv_hom_id]
            rfl
          exact h2
        exact h1
      obtain ⟨s, hs⟩ := hsurj t
      refine ⟨p.source.ι s, ?_⟩
      have h2 : p.target.ι (p.iso.hom s) = r (p.source.ι s) := by
        change (p.iso.hom ≫ p.target.ι) s = (p.source.ι ≫ r) s
        rw [hp]
      rw [hs] at h2
      exact h2.symm
    have h1 : IsGenericPoint (r (genericPoint T)) Set.univ := by
      have h := (genericPoint_spec T).image r.continuous
      rwa [Set.image_univ, hrdense.closure_range] at h
    exact ((genericPoint_spec Y).eq h1).symm
  have hπgen : π (genericPoint Y) = genericPoint W := by
    have hπdense : DenseRange π := by
      intro x
      obtain ⟨y, hy⟩ := Scheme.Hom.surjective π x
      exact subset_closure ⟨y, hy⟩
    have h1 : IsGenericPoint (π (genericPoint Y)) Set.univ := by
      have h := (genericPoint_spec Y).image π.continuous
      rwa [Set.image_univ, hπdense.closure_range] at h
    exact ((genericPoint_spec W).eq h1).symm
  refine ⟨T, hTvar.1, r ≫ π, ?_, by haveI := hproj; infer_instance, ?_, ?_⟩
  · rw [Category.assoc]
    exact hTvar.2
  · exact (congrArg π hrgen).trans hπgen
  · rw [hTdimk, ← hk, hdimY]

end HodgeAtoms.Stack
