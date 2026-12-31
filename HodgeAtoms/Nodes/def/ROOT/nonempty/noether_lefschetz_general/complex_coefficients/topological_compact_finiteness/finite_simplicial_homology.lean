module

public meta import HodgeAtoms.Blueprint.Attr
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.gw_invariants.projective_cycle_class.rational_equivalence_and_proper_pushforward.dimension_drop_vanishing.projective_homology_bound.geometric_complex_triangulation
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.CWComplex.EulerCharacteristic

public section

open CategoryTheory

universe u

/-- The rational singular homology of a finite geometric simplicial complex,
including the empty complex, is finite dimensional in every natural degree. -/
@[blueprint "def.ROOT.nonempty.noether_lefschetz_general.complex_coefficients.topological_compact_finiteness.finite_simplicial_homology"]
theorem HodgeAtoms.finiteDimensional_singularHomology_of_finiteSimplicialComplex_topological
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (K : Geometry.SimplicialComplex ℝ E)
    (hK : K.faces.Finite) (n : ℕ) :
    FiniteDimensional ℚ
      ((((AlgebraicTopology.singularChainComplexFunctor (ModuleCat.{u} ℚ)).obj
        (ModuleCat.of ℚ (ULift.{u} ℚ))).obj (TopCat.of K.space)).homology n) := by
  classical
  obtain ⟨L, _, hL, _, e, _⟩ := exists_realization_homeomorph_geometricSimplicialComplex K hK
  let : LinearOrder ↥K.vertices := linearOrderOfSTO WellOrderingRel
  let := AbstractSimplicialComplex.realizationCWComplex L
  let := AbstractSimplicialComplex.finite_realizationCWComplex L
  let C : Set (AbstractSimplicialComplex.Realization L) := Set.univ
  have : Finite (Topology.RelCWComplex.cell C n) :=
    Topology.RelCWComplex.FiniteType.finite_cell (C := C) n
  let R : ModuleCat.{u} ℚ := ModuleCat.of ℚ (ULift.{u} ℚ)
  have : Module.Finite ℚ R :=
    Module.Finite.equiv (ULift.moduleEquiv : ULift.{u} ℚ ≃ₗ[ℚ] ℚ).symm
  have := TauCeti.finite_singularHomology_of_cwComplex C R n
  let H := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} ℚ) n).obj R
  let g : C ≃ₜ K.space := (Homeomorph.Set.univ _).trans e
  let i : TopCat.of C ≅ TopCat.of K.space := TopCat.isoOfHomeo g
  exact Module.Finite.equiv (H.mapIso i).toLinearEquiv
