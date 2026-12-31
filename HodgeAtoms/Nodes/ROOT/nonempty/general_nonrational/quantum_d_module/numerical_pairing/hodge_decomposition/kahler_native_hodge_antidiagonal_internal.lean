module
public meta import HodgeAtoms.Blueprint.Attr
public import TauCeti.Geometry.Symplectic.Manifold.Kahler
public import SymplecticGeometry.Geometry.Manifold.DeRham.Kahler.Decomposition
public import Mathlib.Data.Finset.NatAntidiagonal
import HodgeAtoms.Nodes.ROOT.nonempty.general_nonrational.quantum_d_module.numerical_pairing.hodge_decomposition.hodge_antidiagonal_internal_of_support
import SymplecticGeometry.Geometry.Manifold.DeRham.Kahler.HodgeNumbers
import SymplecticGeometry.Geometry.Manifold.Complex.Integrable

public section

open scoped Manifold ContDiff TauCeti.ComplexManifold
open TauCeti

namespace HodgeAtoms

/-- The native de Rham Hodge pieces of a compact Kähler manifold form an internal
direct sum over the natural bidegrees of a fixed total degree. -/
@[blueprint "kahler_native_hodge_antidiagonal_internal"]
theorem kahlerNativeHodgeAntidiagonalInternal
    {E X : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]
    [T2Space X] [SecondCountableTopology X] [CompactSpace X]
    (σ : TauCeti.SmoothTwoForm 𝓘(ℝ, E) X)
    (hσ : σ.IsKahler (TauCeti.SmoothAlmostComplexStructure.ofComplexManifold E X)) (k : ℕ) :
    DirectSum.IsInternal fun i : ↥(Finset.antidiagonal k) =>
      complexDeRhamCohomology.hodgePiece (SmoothAlmostComplexStructure.ofComplexManifold E X)
        k i.val.1 i.val.2 := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E X
  let pieces : ℤ → Submodule ℂ (complexDeRhamCohomology 𝓘(ℝ, E) X k) := fun p =>
    complexDeRhamCohomology.hodgePiece J k p.toNat ((k : ℤ) - p).toNat
  have hJ : J.IsIntegrable := SmoothAlmostComplexStructure.isIntegrable_ofComplexManifold
  have hNative : DirectSum.IsInternal pieces :=
    (complexDeRhamCohomology.isHodgeDecomposition_hodgePiece_of_compatible
      hσ.isClosed hσ.compatible hJ k).isInternal
  have h := hodgeAntidiagonalInternalOfSupport (k := k) (P := pieces) hNative
    (fun p hp => complexDeRhamCohomology.hodgePiece_toNat_eq_bot J hp)
  have hpq (i : ↥(Finset.antidiagonal k)) :
      ((k : ℤ) - (i.val.1 : ℤ)).toNat = i.val.2 := by
    have hi := Finset.mem_antidiagonal.mp i.property
    omega
  simpa only [pieces, Int.toNat_natCast, hpq] using h

end HodgeAtoms
