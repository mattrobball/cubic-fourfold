module

public meta import HodgeAtoms.Blueprint.Attr
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.finite_triangulation
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.geometric_complex_triangulation
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic
public import HodgeConjecture.Definitions.AlgebraicGeometry.ComplexPoint.Basic
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.ModelTheory.Basic
public import Mathlib.Topology.Instances.ENat

/-!
# Homology above the dimension of a projective variety

The finite triangulation of `W(ℂ)` is a Tau Ceti simplicial realization, whose CW
structure has one `n`-cell for each face with `n + 1` vertices
(`AbstractSimplicialComplex.realizationCWComplex`). The dimension bound leaves no cells in
degrees above `2 d`, so singular homology vanishes there
(`TauCeti.isZero_singularHomology_of_isEmpty_cell`); the triangulation homeomorphism
transports this to the rational singular chain complex used by `rationalChainModel`.
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace HodgeAtoms

/-- The rational singular homology of a reduced projective complex scheme of
dimension `d` is zero in every degree greater than `2 * d`. The singular chain
complex here is exactly the complex `D` in `Nodes.rationalChainModel`, whose
homology is identified there with the explicit rational cycles modulo boundaries. -/
@[blueprint "ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound"]
theorem projectiveHomologyBound
    (W : Over (Spec (CommRingCat.of ℂ))) [AlgebraicGeometry.IsReduced W.left] [IsProjective W.hom]
    (d : ℕ) (hd : topologicalKrullDim W.left = d) (n : ℕ) (hn : 2 * d < n) :
    IsZero ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
      (ModuleCat.of ℚ (ULift ℚ))).obj (TopCat.of (ComplexPoint W))).homology n) := by
  classical
  obtain ⟨N, K, hK, hcard, ⟨e⟩⟩ := finiteTriangulation W d hd
  obtain ⟨L, -, hLfin, hLcard, f, -⟩ :=
    exists_realization_homeomorph_geometricSimplicialComplex K hK
  let : LinearOrder ↥K.vertices := linearOrderOfSTO WellOrderingRel
  let := AbstractSimplicialComplex.realizationCWComplex L
  have := AbstractSimplicialComplex.finite_realizationCWComplex L
  have : IsEmpty (Topology.RelCWComplex.cell
      (Set.univ : Set (AbstractSimplicialComplex.Realization L)) n) := ⟨fun c => by
    obtain ⟨s, hs, hsc⟩ := hLcard (AbstractSimplicialComplex.realizationCellEquiv L n c).1
    have h1 := (AbstractSimplicialComplex.realizationCellEquiv L n c).2
    have h2 := hcard s hs
    omega⟩
  have hZ := TauCeti.isZero_singularHomology_of_isEmpty_cell
    (Set.univ : Set (AbstractSimplicialComplex.Realization L))
    (ModuleCat.of ℚ (ULift.{0} ℚ) : ModuleCat.{0} ℚ) n
  let S := (AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{0} ℚ)).obj
    (ModuleCat.of ℚ (ULift.{0} ℚ))
  let g : ComplexPoint W ≃ₜ (Set.univ : Set (AbstractSimplicialComplex.Realization L)) :=
    e.symm.trans (f.symm.trans (Homeomorph.Set.univ _).symm)
  exact hZ.of_iso (HomologicalComplex.homologyMapIso (S.mapIso (TopCat.isoOfHomeo g)) n)

end HodgeAtoms
