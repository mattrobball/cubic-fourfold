module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import TauCeti.Geometry.Manifold.DeRham.ComplexCoefficients
public import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Data.Finset.NatAntidiagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.kahler_native_hodge_antidiagonal_internal
import TauCeti.Algebra.DirectSum.Internal
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.comparison_bijective.child1
import HodgeAtoms.Nodes.«def».ROOT.nonempty.noether_lefschetz_general.hodge_component.de_rham_class.api

@[expose] public section

open scoped Manifold ContDiff TauCeti.ComplexManifold

open TauCeti

namespace HodgeAtoms

/-- On a compact Kähler manifold, the Hodge subspaces give an internal direct sum decomposition
of each complex singular cohomology group. The exterior derivative is
`TauCeti.complexMextDerivₗ`. -/
@[blueprint "ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition"]
theorem kahlerCohomologyHodgeDecomposition
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) X)
    (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E X)) (k : ℕ) :
    let cohomology (j : ℕ) :=
      (TauCeti.singularCohomologyFunctor (ModuleCat.of ℂ ℂ) ℂ
        (ModuleCat.of ℂ ℂ) j).obj (Opposite.op (TopCat.of X))
    let hodge := HodgeAtoms.deRhamClass (E := E) X
    let components : ↥(Finset.antidiagonal k) → Submodule ℂ (cohomology k) := fun i =>
      (Finset.mem_antidiagonal.mp i.property) ▸ hodge.2 i.val.1 i.val.2
    DirectSum.IsInternal components := by
  intro cohomology hodge components
  let J := SmoothAlmostComplexStructure.ofComplexManifold E X
  let P : ↥(Finset.antidiagonal k) → Submodule ℂ (complexDeRhamCohomology 𝓘(ℝ, E) X k) :=
    fun i => complexDeRhamCohomology.hodgePiece J k i.val.1 i.val.2
  let f (j : ℕ) : complexDeRhamCohomology 𝓘(ℝ, E) X j →ₗ[ℂ] cohomology j :=
    complexDeRhamComparison 𝓘(ℝ, E) X j
  have hf : Function.Bijective (f k) := by
    exact integrationComparison_bijective_degrees (E := E) X k
  have hP : DirectSum.IsInternal P := kahlerNativeHodgeAntidiagonalInternal σ hσ k
  have hmap : DirectSum.IsInternal (fun i => (P i).map (f k)) :=
    hP.map_linearEquiv (LinearEquiv.ofBijective (f k) hf)
  suffices hp : (fun i => (P i).map (f k)) = components by
    rw [← hp]
    exact hmap
  funext i
  have piece (p q j : ℕ) (hdeg : p + q = j) :
      (complexDeRhamCohomology.hodgePiece J j p q).map (f j) =
        hdeg ▸ hodge.2 p q := by
    subst j
    exact (HodgeAtoms.deRhamClass_snd_eq_map_hodgePiece (E := E) X p q).symm
  exact piece i.val.1 i.val.2 k (Finset.mem_antidiagonal.mp i.property)

end HodgeAtoms
