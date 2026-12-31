module

public meta import HodgeAtoms.Blueprint.Attr
public import Other.AlgebraicGeometry.SmoothProjectiveVariety
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.Invertible.Basic
public import StacksFrontier.AlgebraicGeometry.Duality.ProperOverField.SerreDualityLocallyFree
import TauCeti.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree
import StacksFrontier.AlgebraicGeometry.Morphisms.CohenMacaulay.SyntomicFibres
import StacksFrontier.AlgebraicGeometry.Morphisms.SmoothMorphisms.Basic
import StacksFrontier.AlgebraicGeometry.ProjectiveBundle.Proper

public section
open CategoryTheory TopologicalSpace AlgebraicGeometry Scheme.Modules
namespace HodgeAtoms

/-- The finrank equality of the Stacks Serre pairing on a smooth projective complex surface:
for an invertible sheaf `M` and integers `i + j = 2`, the `i`-th Stacks cohomology group of
`ω_S ⊗ M^∨` and the `j`-th of `M` have the same complex dimension. -/
@[blueprint "ROOT.nonempty.general_nonrational.low_dimensional_property.minimal_canonical_nef.adjunction_genus.riemann_roch_minus_curve.serre_duality_euler.surface_line_bundle_serre_duality.stacks_finrank"]
theorem surfaceLineBundleStacksFinrank
    (S : AlgebraicGeometry.SmoothProjectiveComplexVariety)
    [AlgebraicGeometry.SmoothOfRelativeDimension 2 S.structureMap]
    (hSdim : topologicalKrullDim S.scheme = 2)
    (M : S.scheme.Modules)
    [TauCeti.SheafOfModules.IsInvertible M]
    (i j : ℤ) (hij : i + j = 2) :
    Module.finrank ℂ (Stacks.Duality.sheafCohomology S.structureMap
      (Stacks.Duality.tensorModule (Stacks.Duality.dualizingModule S.structureMap)
        (Stacks.Duality.dualModule M)) i) =
    Module.finrank ℂ (Stacks.Duality.sheafCohomology S.structureMap M j) := by
  have hCM : Stacks.AlgebraicGeometry.IsCohenMacaulay S.scheme :=
    Stacks.AlgebraicGeometry.isCohenMacaulay_of_syntomic_over_field S.structureMap
      (Stacks.AlgebraicGeometry.syntomic_of_smooth S.structureMap)
  have hequi : Stacks.TopologicalSpace.Equidimensional S.scheme :=
    Stacks.TopologicalSpace.Equidimensional.of_preirreducibleSpace S.scheme
  have hFLF : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree M := by
    obtain ⟨qM, hqM⟩ := TauCeti.SheafOfModules.IsInvertible.exists_isInvertible (M := M)
    refine ⟨⟨qM, hqM.isLocallyFreeData, ?_⟩⟩
    refine ⟨fun i => ?_⟩
    haveI : Subsingleton (qM.generators i).I := hqM.basisSubsingleton i
    exact ⟨Finite.of_subsingleton⟩
  haveI : Stacks.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree M := hFLF
  have hqc : M.IsQuasicoherent := inferInstance
  have hft : Stacks.FiniteLocallyFree.IsFiniteLocallyFree (R := S.scheme.ringCatSheaf) M :=
    ⟨hFLF.exists_isFiniteLocallyFreeData⟩
  have hfin : M.IsFiniteType :=
    (Stacks.FiniteLocallyFree.isLocallyFree_isFiniteType_isFinitePresentation M).2.1
  have hcohM : (Stacks.Root.SheafOfModules.IsCoherent M) :=
    Stacks.AlgebraicGeometry.CoherentOfFiniteType.isCoherent_of_isQuasicoherent_of_isFiniteType M
  haveI : (Stacks.Root.SheafOfModules.IsCoherent M) := hcohM
  have hd2 : topologicalKrullDim S.scheme = ((2 : ℕ) : ℕ∞) := by
    exact_mod_cast hSdim
  have hij' : i + j = ((2 : ℕ) : ℤ) := by
    exact_mod_cast hij
  have hfd : FiniteDimensional ℂ (Stacks.Duality.sheafCohomology S.structureMap M j) :=
    Stacks.Duality.finiteDimensional_sheafCohomology S.structureMap M j
  haveI hfdI : FiniteDimensional ℂ (Stacks.Duality.sheafCohomology S.structureMap M j) := hfd
  haveI hperfI := Stacks.Duality.serrePairing_isPerfPair S.structureMap hCM hequi 2
    hd2 M hFLF i j hij'
  have h1 := (Stacks.Duality.serrePairing S.structureMap hCM hequi 2
    hd2 M i j hij').toPerfPair.finrank_eq
  have h2 : Module.finrank ℂ (Module.Dual ℂ
      (Stacks.Duality.sheafCohomology S.structureMap M j)) =
      Module.finrank ℂ (Stacks.Duality.sheafCohomology S.structureMap M j) := by
    simp
  exact h1.trans h2

end HodgeAtoms

end
